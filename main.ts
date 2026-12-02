import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const EMPTY = 1;
const FILLED = 2;

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const parseClue = (s) => {
    const t = s.trim();
    return t === '0' || t === '' ? [] : t.split(/\s+/).map(Number);
  };
  const rows = [];
  for (let y = 0; y < height; y++) rows.push(parseClue(lines[1 + y]));
  const cols = [];
  for (let x = 0; x < width; x++) cols.push(parseClue(lines[1 + height + x]));
  return { width, height, rows, cols };
}

function formatSolution(width, height, grid) {
  const lines = new Array(height);
  for (let y = 0; y < height; y++) {
    let row = '';
    const base = y * width;
    for (let x = 0; x < width; x++) {
      row += grid[base + x] === FILLED ? '#' : '.';
    }
    lines[y] = row;
  }
  return lines.join('\n') + '\n';
}

class LineSolver {
  constructor(maxLen, maxClues) {
    const L1 = maxLen + 1;
    const K1 = maxClues + 1;
    this.line = new Int8Array(maxLen);
    this.prefEmpty = new Int32Array(L1);
    this.prefFilled = new Int32Array(L1);
    this.fwd = new Float64Array(K1 * L1);
    this.bwd = new Float64Array(K1 * L1);
    this.canFillDiff = new Int32Array(L1);
    this.outLine = new Int8Array(maxLen);
    this.changedPos = new Int32Array(maxLen);
    this.logR = new Float64Array(maxLen);
    this.prefLogR = new Float64Array(L1);
    this.lastCount = 0;
  }

  /**
   * Exact line solver using forward/backward DP over blocks.
   * Returns -1 on contradiction, or number of newly deduced cells (>= 0).
   */
  solve(L, c) {
    const k = c.length;
    const line = this.line;

    if (k === 0) {
      let changed = 0;
      for (let i = 0; i < L; i++) {
        if (line[i] === FILLED) {
          this.lastCount = 0;
          return -1;
        }
        if (line[i] === UNKNOWN) {
          this.outLine[i] = EMPTY;
          this.changedPos[changed++] = i;
        }
      }
      this.lastCount = 1;
      return changed;
    }

    const prefEmpty = this.prefEmpty;
    const prefFilled = this.prefFilled;
    prefEmpty[0] = 0;
    prefFilled[0] = 0;
    for (let i = 0; i < L; i++) {
      const v = line[i];
      prefEmpty[i + 1] = prefEmpty[i] + (v === EMPTY ? 1 : 0);
      prefFilled[i + 1] = prefFilled[i] + (v === FILLED ? 1 : 0);
    }

    const stride = L + 1;
    const fwd = this.fwd;
    const bwd = this.bwd;

    for (let i = 0; i <= L; i++) {
      fwd[i] = prefFilled[i] === 0 ? 1 : 0;
    }

    for (let j = 0; j < k; j++) {
      const len = c[j];
      const curOff = (j + 1) * stride;
      const prevOff = j * stride;
      fwd[curOff] = 0;
      for (let i = 1; i <= L; i++) {
        let ways = 0;
        if (line[i - 1] !== FILLED) {
          ways += fwd[curOff + i - 1];
        }
        const s = i - len;
        if (s >= 0 && prefEmpty[i] === prefEmpty[s]) {
          if (j === 0) {
            ways += fwd[prevOff + s];
          } else if (s >= 1 && line[s - 1] !== FILLED) {
            ways += fwd[prevOff + s - 1];
          }
        }
        fwd[curOff + i] = ways;
      }
    }

    const total = fwd[k * stride + L];
    this.lastCount = total;
    if (total === 0) return -1;

    const totalFilled = prefFilled[L];
    const kOff = k * stride;
    for (let i = 0; i <= L; i++) {
      bwd[kOff + i] = prefFilled[i] === totalFilled ? 1 : 0;
    }

    for (let j = k - 1; j >= 0; j--) {
      const len = c[j];
      const curOff = j * stride;
      const nextOff = (j + 1) * stride;
      bwd[curOff + L] = 0;
      for (let i = L - 1; i >= 0; i--) {
        let ways = 0;
        if (line[i] !== FILLED) {
          ways += bwd[curOff + i + 1];
        }
        const e = i + len;
        if (e <= L && prefEmpty[e] === prefEmpty[i]) {
          if (j === k - 1) {
            ways += bwd[nextOff + e];
          } else if (e < L && line[e] !== FILLED) {
            ways += bwd[nextOff + e + 1];
          }
        }
        bwd[curOff + i] = ways;
      }
    }

    const canFillDiff = this.canFillDiff;
    canFillDiff.fill(0, 0, L + 1);

    for (let j = 0; j < k; j++) {
      const len = c[j];
      const prevOff = j * stride;
      const nextOff = (j + 1) * stride;
      const maxS = L - len;
      for (let s = 0; s <= maxS; s++) {
        const e = s + len;
        if (prefEmpty[e] !== prefEmpty[s]) continue;
        const leftOk =
          j === 0
            ? fwd[prevOff + s] > 0
            : s >= 1 && line[s - 1] !== FILLED && fwd[prevOff + s - 1] > 0;
        if (!leftOk) continue;
        const rightOk =
          j === k - 1
            ? bwd[nextOff + e] > 0
            : e < L && line[e] !== FILLED && bwd[nextOff + e + 1] > 0;
        if (rightOk) {
          canFillDiff[s]++;
          canFillDiff[e]--;
        }
      }
    }

    let fillAcc = 0;
    let changed = 0;
    for (let x = 0; x < L; x++) {
      fillAcc += canFillDiff[x];
      if (line[x] !== UNKNOWN) continue;
      const canFill = fillAcc > 0;
      let canEmpty = false;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * stride + x] > 0 && bwd[j * stride + x + 1] > 0) {
          canEmpty = true;
          break;
        }
      }
      if (!canFill && !canEmpty) {
        this.lastCount = 0;
        return -1;
      }
      if (canFill && !canEmpty) {
        this.outLine[x] = FILLED;
        this.changedPos[changed++] = x;
      } else if (!canFill && canEmpty) {
        this.outLine[x] = EMPTY;
        this.changedPos[changed++] = x;
      }
    }

    return changed;
  }

  /**
   * Enumerate all consistent placements of this.line[0..L-1] with clue c,
   * up to maxPlacements, using backward DP pruning for zero dead ends.
   */
  enumerate(L, c, maxPlacements) {
    const k = c.length;
    const line = this.line;
    const results = [];

    if (k === 0) {
      const p = new Int8Array(L);
      for (let i = 0; i < L; i++) {
        if (line[i] === FILLED) return results;
        p[i] = EMPTY;
      }
      results.push(p);
      return results;
    }

    const prefEmpty = this.prefEmpty;
    const prefFilled = this.prefFilled;
    prefEmpty[0] = 0;
    prefFilled[0] = 0;
    for (let i = 0; i < L; i++) {
      const v = line[i];
      prefEmpty[i + 1] = prefEmpty[i] + (v === EMPTY ? 1 : 0);
      prefFilled[i + 1] = prefFilled[i] + (v === FILLED ? 1 : 0);
    }

    const stride = L + 1;
    const bwd = this.bwd;
    const totalFilled = prefFilled[L];
    const kOff = k * stride;
    for (let i = 0; i <= L; i++) {
      bwd[kOff + i] = prefFilled[i] === totalFilled ? 1 : 0;
    }

    for (let j = k - 1; j >= 0; j--) {
      const len = c[j];
      const curOff = j * stride;
      const nextOff = (j + 1) * stride;
      bwd[curOff + L] = 0;
      for (let i = L - 1; i >= 0; i--) {
        let ways = 0;
        if (line[i] !== FILLED) {
          ways += bwd[curOff + i + 1];
        }
        const e = i + len;
        if (e <= L && prefEmpty[e] === prefEmpty[i]) {
          if (j === k - 1) {
            ways += bwd[nextOff + e];
          } else if (e < L && line[e] !== FILLED) {
            ways += bwd[nextOff + e + 1];
          }
        }
        bwd[curOff + i] = ways;
      }
    }

    if (bwd[0] === 0) return results;

    const buf = new Int8Array(L);
    const dfs = (j, pos) => {
      if (results.length >= maxPlacements) return;
      if (j === k) {
        if (bwd[kOff + pos] > 0) {
          for (let i = pos; i < L; i++) buf[i] = EMPTY;
          results.push(buf.slice());
        }
        return;
      }
      const len = c[j];
      const nextOff = (j + 1) * stride;
      const maxS = L - len;
      for (let s = pos; s <= maxS; s++) {
        if (s > pos && line[s - 1] === FILLED) break;
        const e = s + len;
        if (prefEmpty[e] !== prefEmpty[s]) continue;
        if (j === k - 1) {
          if (bwd[nextOff + e] === 0) continue;
        } else {
          if (e >= L || line[e] === FILLED || bwd[nextOff + e + 1] === 0) continue;
        }
        for (let i = pos; i < s; i++) buf[i] = EMPTY;
        for (let i = s; i < e; i++) buf[i] = FILLED;
        if (j < k - 1) {
          buf[e] = EMPTY;
          dfs(j + 1, e + 1);
        } else {
          dfs(j + 1, e);
        }
        if (results.length >= maxPlacements) return;
      }
    };

    dfs(0, 0);
    return results;
  }

  /**
   * Compute marginal probabilities P(cell x is FILLED) under odds ratios r[0..L-1]
   * using log-sum-exp forward/backward DP over blocks.
   */
  marginals(L, c, r, outProb) {
    const k = c.length;
    if (k === 0) {
      outProb.fill(0, 0, L);
      return;
    }
    const logR = this.logR;
    const prefLogR = this.prefLogR;
    prefLogR[0] = 0;
    for (let i = 0; i < L; i++) {
      const lr = r[i] <= 1e-12 ? -27.6 : r[i] >= 1e12 ? 27.6 : Math.log(r[i]);
      logR[i] = lr;
      prefLogR[i + 1] = prefLogR[i] + lr;
    }

    const stride = L + 1;
    const fwd = this.fwd;
    const bwd = this.bwd;
    const size = (k + 1) * stride;
    fwd.fill(-Infinity, 0, size);
    bwd.fill(-Infinity, 0, size);

    for (let i = 0; i <= L; i++) fwd[i] = 0;
    for (let j = 0; j < k; j++) {
      const len = c[j];
      const curOff = (j + 1) * stride;
      const prevOff = j * stride;
      for (let i = 1; i <= L; i++) {
        let val = fwd[curOff + i - 1];
        const s = i - len;
        if (s >= 0) {
          const blockW = prefLogR[i] - prefLogR[s];
          const cand =
            j === 0
              ? fwd[prevOff + s] + blockW
              : s >= 1
                ? fwd[prevOff + s - 1] + blockW
                : -Infinity;
          if (cand > val) {
            val = val === -Infinity ? cand : cand + Math.log1p(Math.exp(val - cand));
          } else if (cand !== -Infinity) {
            val = val + Math.log1p(Math.exp(cand - val));
          }
        }
        fwd[curOff + i] = val;
      }
    }

    const logZ = fwd[k * stride + L];
    const kOff = k * stride;
    for (let i = 0; i <= L; i++) bwd[kOff + i] = 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = c[j];
      const curOff = j * stride;
      const nextOff = (j + 1) * stride;
      for (let i = L - 1; i >= 0; i--) {
        let val = bwd[curOff + i + 1];
        const e = i + len;
        if (e <= L) {
          const blockW = prefLogR[e] - prefLogR[i];
          const cand =
            j === k - 1
              ? bwd[nextOff + e] + blockW
              : e < L
                ? bwd[nextOff + e + 1] + blockW
                : -Infinity;
          if (cand > val) {
            val = val === -Infinity ? cand : cand + Math.log1p(Math.exp(val - cand));
          } else if (cand !== -Infinity) {
            val = val + Math.log1p(Math.exp(cand - val));
          }
        }
        bwd[curOff + i] = val;
      }
    }

    for (let x = 0; x < L; x++) {
      let logEmpty = -Infinity;
      for (let j = 0; j <= k; j++) {
        const term = fwd[j * stride + x] + bwd[j * stride + x + 1];
        if (term > logEmpty) {
          logEmpty = logEmpty === -Infinity ? term : term + Math.log1p(Math.exp(logEmpty - term));
        } else if (term !== -Infinity) {
          logEmpty = logEmpty + Math.log1p(Math.exp(term - logEmpty));
        }
      }
      const pEmpty = Math.exp(logEmpty - logZ);
      outProb[x] = pEmpty >= 1 ? 0 : pEmpty <= 0 ? 1 : 1 - pEmpty;
    }
  }
}

function solvePuzzle(puzzle, workBudget) {
  const { width: W, height: H, rows, cols } = puzzle;
  const N = W * H;
  const numLines = H + W;
  const maxLen = Math.max(W, H);
  let maxClues = 0;
  for (let y = 0; y < H; y++) if (rows[y].length > maxClues) maxClues = rows[y].length;
  for (let x = 0; x < W; x++) if (cols[x].length > maxClues) maxClues = cols[x].length;

  const ls = new LineSolver(maxLen, maxClues);
  const queue = new Int32Array(numLines * 2 + 16);
  const inQueue = new Uint8Array(numLines);
  const rBuf = new Float64Array(maxLen);
  const pBuf = new Float64Array(maxLen);

  let work = 0;
  let bestGrid = new Int8Array(N);
  let bestSolved = -1;

  function loadLine(lineIdx, grid) {
    if (lineIdx < H) {
      const base = lineIdx * W;
      for (let x = 0; x < W; x++) ls.line[x] = grid[base + x];
      return W;
    } else {
      const x = lineIdx - H;
      for (let y = 0; y < H; y++) ls.line[y] = grid[y * W + x];
      return H;
    }
  }

  function clueOf(lineIdx) {
    return lineIdx < H ? rows[lineIdx] : cols[lineIdx - H];
  }

  function propagate(grid, counts, initialLines) {
    let head = 0;
    let tail = 0;
    inQueue.fill(0);
    for (let i = 0; i < initialLines.length; i++) {
      const li = initialLines[i];
      if (!inQueue[li]) {
        inQueue[li] = 1;
        queue[tail++] = li;
        if (tail === queue.length) tail = 0;
      }
    }

    while (head !== tail) {
      const li = queue[head++];
      if (head === queue.length) head = 0;
      inQueue[li] = 0;

      const L = loadLine(li, grid);
      const clue = clueOf(li);
      work += L * (clue.length + 1);
      const changed = ls.solve(L, clue);
      if (changed < 0) return false;
      counts[li] = ls.lastCount;

      if (changed > 0) {
        if (li < H) {
          const base = li * W;
          for (let i = 0; i < changed; i++) {
            const x = ls.changedPos[i];
            grid[base + x] = ls.outLine[x];
            const colIdx = H + x;
            if (!inQueue[colIdx]) {
              inQueue[colIdx] = 1;
              queue[tail++] = colIdx;
              if (tail === queue.length) tail = 0;
            }
          }
        } else {
          const x = li - H;
          for (let i = 0; i < changed; i++) {
            const y = ls.changedPos[i];
            grid[y * W + x] = ls.outLine[y];
            if (!inQueue[y]) {
              inQueue[y] = 1;
              queue[tail++] = y;
              if (tail === queue.length) tail = 0;
            }
          }
        }
      }
    }
    return true;
  }

  function countSolved(grid) {
    let s = 0;
    for (let i = 0; i < N; i++) if (grid[i] !== UNKNOWN) s++;
    return s;
  }

  function updateBest(grid) {
    const s = countSolved(grid);
    if (s > bestSolved) {
      bestSolved = s;
      bestGrid.set(grid);
    }
    return s === N;
  }

  function runBP(grid, iters) {
    const mRow = new Float64Array(N);
    const mCol = new Float64Array(N);
    for (let i = 0; i < N; i++) {
      if (grid[i] === FILLED) {
        mRow[i] = 1 - 1e-9;
        mCol[i] = 1 - 1e-9;
      } else if (grid[i] === EMPTY) {
        mRow[i] = 1e-9;
        mCol[i] = 1e-9;
      } else {
        mRow[i] = 0.5;
        mCol[i] = 0.5;
      }
    }

    for (let iter = 0; iter < iters; iter++) {
      for (let y = 0; y < H; y++) {
        for (let x = 0; x < W; x++) {
          const idx = y * W + x;
          if (grid[idx] === FILLED) rBuf[x] = 1e9;
          else if (grid[idx] === EMPTY) rBuf[x] = 1e-9;
          else {
            const qc = Math.max(1e-6, Math.min(1 - 1e-6, mCol[idx]));
            rBuf[x] = qc / (1 - qc);
          }
        }
        ls.marginals(W, rows[y], rBuf, pBuf);
        work += W * (rows[y].length + 1);
        for (let x = 0; x < W; x++) {
          const idx = y * W + x;
          if (grid[idx] !== UNKNOWN) continue;
          const pmc = Math.max(1e-6, Math.min(1 - 1e-6, pBuf[x]));
          const extR = (pmc / (1 - pmc)) / rBuf[x];
          const extP = extR / (1 + extR);
          mRow[idx] = 0.5 * mRow[idx] + 0.5 * extP;
        }
      }
      for (let x = 0; x < W; x++) {
        for (let y = 0; y < H; y++) {
          const idx = y * W + x;
          if (grid[idx] === FILLED) rBuf[y] = 1e9;
          else if (grid[idx] === EMPTY) rBuf[y] = 1e-9;
          else {
            const qc = Math.max(1e-6, Math.min(1 - 1e-6, mRow[idx]));
            rBuf[y] = qc / (1 - qc);
          }
        }
        ls.marginals(H, cols[x], rBuf, pBuf);
        work += H * (cols[x].length + 1);
        for (let y = 0; y < H; y++) {
          const idx = y * W + x;
          if (grid[idx] !== UNKNOWN) continue;
          const pmc = Math.max(1e-6, Math.min(1 - 1e-6, pBuf[y]));
          const extR = (pmc / (1 - pmc)) / rBuf[y];
          const extP = extR / (1 + extR);
          mCol[idx] = 0.5 * mCol[idx] + 0.5 * extP;
        }
      }
    }

    const post = new Float64Array(N);
    for (let i = 0; i < N; i++) {
      if (grid[i] === FILLED) post[i] = 1;
      else if (grid[i] === EMPTY) post[i] = 0;
      else {
        const o1 = mRow[i] / (1 - mRow[i]);
        const o2 = mCol[i] / (1 - mCol[i]);
        post[i] = (o1 * o2) / (1 + o1 * o2);
      }
    }
    return post;
  }

  function probe(grid, counts, maxProbes) {
    const candidates = [];
    for (let y = 0; y < H; y++) {
      const rc = counts[y];
      if (rc <= 1) continue;
      const base = y * W;
      for (let x = 0; x < W; x++) {
        if (grid[base + x] !== UNKNOWN) continue;
        const cc = counts[H + x];
        if (cc <= 1) continue;
        const score = rc < cc ? rc : cc;
        candidates.push({ idx: base + x, y, x, score, tie: rc + cc });
      }
    }
    candidates.sort((a, b) => a.score - b.score || a.tie - b.tie || a.idx - b.idx);

    const limit = Math.min(candidates.length, maxProbes);
    let anyProgress = false;

    for (let i = 0; i < limit; i++) {
      if (work >= workBudget) break;
      const { idx, y, x } = candidates[i];
      if (grid[idx] !== UNKNOWN) continue;

      const g1 = grid.slice();
      const c1 = counts.slice();
      g1[idx] = FILLED;
      const ok1 = propagate(g1, c1, [y, H + x]);

      const g2 = grid.slice();
      const c2 = counts.slice();
      g2[idx] = EMPTY;
      const ok2 = propagate(g2, c2, [y, H + x]);

      if (!ok1 && !ok2) return -1;
      if (!ok1) {
        grid.set(g2);
        counts.set(c2);
        anyProgress = true;
        continue;
      }
      if (!ok2) {
        grid.set(g1);
        counts.set(c1);
        anyProgress = true;
        continue;
      }

      const dirty = [];
      for (let p = 0; p < N; p++) {
        if (grid[p] === UNKNOWN && g1[p] !== UNKNOWN && g1[p] === g2[p]) {
          grid[p] = g1[p];
          const py = (p / W) | 0;
          const px = p - py * W;
          dirty.push(py, H + px);
          anyProgress = true;
        }
      }
      if (dirty.length > 0) {
        if (!propagate(grid, counts, dirty)) return -1;
      }
    }
    return anyProgress ? 1 : 0;
  }

  function runDFS(grid, counts, post, subBudget) {
    const startWork = work;
    const limitWork = Math.min(workBudget, startWork + subBudget);

    function dfs(g, c, depth) {
      if (work >= limitWork) return false;

      let bestLine = -1;
      let minCount = Infinity;
      for (let li = 0; li < numLines; li++) {
        const cnt = c[li];
        if (cnt > 1 && cnt < minCount) {
          minCount = cnt;
          bestLine = li;
        }
      }
      if (bestLine === -1) return updateBest(g);

      if (minCount > 12 && depth <= 3) {
        const res = probe(g, c, depth === 0 ? 60 : 25);
        if (res < 0) return false;
        if (res > 0) {
          if (updateBest(g)) return true;
          return dfs(g, c, depth);
        }
      }

      bestLine = -1;
      minCount = Infinity;
      for (let li = 0; li < numLines; li++) {
        const cnt = c[li];
        if (cnt > 1 && cnt < minCount) {
          minCount = cnt;
          bestLine = li;
        }
      }
      if (bestLine === -1) return updateBest(g);

      const L = loadLine(bestLine, g);
      const clue = clueOf(bestLine);
      const placements = ls.enumerate(L, clue, 2048);

      if (post && placements.length > 1) {
        const scored = placements.map((pl, idx) => {
          let ll = 0;
          if (bestLine < H) {
            const base = bestLine * W;
            for (let x = 0; x < W; x++) {
              if (g[base + x] === UNKNOWN) {
                const p = Math.max(1e-6, Math.min(1 - 1e-6, post[base + x]));
                ll += Math.log(pl[x] === FILLED ? p : 1 - p);
              }
            }
          } else {
            const x = bestLine - H;
            for (let y = 0; y < H; y++) {
              if (g[y * W + x] === UNKNOWN) {
                const p = Math.max(1e-6, Math.min(1 - 1e-6, post[y * W + x]));
                ll += Math.log(pl[y] === FILLED ? p : 1 - p);
              }
            }
          }
          return { pl, ll, idx };
        });
        scored.sort((a, b) => b.ll - a.ll || a.idx - b.idx);
        for (let i = 0; i < scored.length; i++) placements[i] = scored[i].pl;
      }

      for (let pIdx = 0; pIdx < placements.length; pIdx++) {
        if (work >= limitWork) return false;
        const pl = placements[pIdx];
        const nextG = g.slice();
        const nextC = c.slice();
        const dirty = [];

        if (bestLine < H) {
          const base = bestLine * W;
          for (let x = 0; x < W; x++) {
            if (nextG[base + x] === UNKNOWN) {
              nextG[base + x] = pl[x];
              dirty.push(H + x);
            }
          }
        } else {
          const x = bestLine - H;
          for (let y = 0; y < H; y++) {
            if (nextG[y * W + x] === UNKNOWN) {
              nextG[y * W + x] = pl[y];
              dirty.push(y);
            }
          }
        }
        nextC[bestLine] = 1;

        if (propagate(nextG, nextC, dirty)) {
          if (updateBest(nextG)) return true;
          if (dfs(nextG, nextC, depth + 1)) return true;
        }
      }
      return false;
    }

    return dfs(grid, counts, 0);
  }

  const rootGrid = new Int8Array(N);
  const rootCounts = new Float64Array(numLines);
  const allLines = new Array(numLines);
  for (let i = 0; i < numLines; i++) allLines[i] = i;

  if (!propagate(rootGrid, rootCounts, allLines)) {
    return bestGrid;
  }
  if (updateBest(rootGrid)) return rootGrid;

  let rootMinC = Infinity;
  for (let li = 0; li < numLines; li++) {
    if (rootCounts[li] > 1 && rootCounts[li] < rootMinC) rootMinC = rootCounts[li];
  }

  // Easy/medium puzzles: exact line-placement DFS directly
  if (rootMinC <= 64) {
    if (runDFS(rootGrid.slice(), rootCounts.slice(), null, workBudget)) {
      return bestGrid;
    }
  }

  // Hard puzzles: run BP once to get posteriors, try fast 0.49 threshold first,
  // then iterative BP decimation, then stricter thresholds.
  const rootPost = runBP(rootGrid, 35);

  const tryThreshold = (thresh, post, dfsBudgetFrac) => {
    if (work >= workBudget) return false;
    const g = rootGrid.slice();
    const c = rootCounts.slice();
    const dirtySet = new Set();
    let fixed = 0;
    for (let i = 0; i < N; i++) {
      if (g[i] === UNKNOWN && Math.abs(post[i] - 0.5) >= thresh) {
        g[i] = post[i] >= 0.5 ? FILLED : EMPTY;
        const y = (i / W) | 0;
        const x = i - y * W;
        dirtySet.add(y);
        dirtySet.add(H + x);
        fixed++;
      }
    }
    if (fixed === 0 || !propagate(g, c, [...dirtySet])) return false;
    if (updateBest(g)) return true;
    let unk = 0;
    for (let i = 0; i < N; i++) if (g[i] === UNKNOWN) unk++;
    if (unk > 250 && work < workBudget) {
      const post2 = runBP(g, 20);
      const dirty2 = new Set();
      let fixed2 = 0;
      for (let i = 0; i < N; i++) {
        if (g[i] === UNKNOWN && Math.abs(post2[i] - 0.5) >= 0.495) {
          g[i] = post2[i] >= 0.5 ? FILLED : EMPTY;
          const y = (i / W) | 0;
          const x = i - y * W;
          dirty2.add(y);
          dirty2.add(H + x);
          fixed2++;
        }
      }
      if (fixed2 > 0) {
        if (!propagate(g, c, [...dirty2])) return false;
        if (updateBest(g)) return true;
      }
    }
    return runDFS(g, c, post, Math.floor(workBudget * dfsBudgetFrac));
  };

  if (tryThreshold(0.49, rootPost, 0.08)) return bestGrid;

  const decimSchedules = [
    { frac: 0.15, iters: 15, dfsFrac: 0.25 },
    { frac: 0.06, iters: 25, dfsFrac: 0.35 },
  ];
  for (const sched of decimSchedules) {
    if (work >= workBudget) break;
    let g = rootGrid.slice();
    let c = rootCounts.slice();
    let lastPost = rootPost;
    let ok = true;
    for (let round = 0; round < 40; round++) {
      if (work >= workBudget) break;
      let minC = Infinity;
      let unk = 0;
      for (let i = 0; i < N; i++) if (g[i] === UNKNOWN) unk++;
      for (let li = 0; li < numLines; li++) if (c[li] > 1 && c[li] < minC) minC = c[li];
      if (unk === 0 || minC <= 16) break;

      lastPost = runBP(g, sched.iters);
      const cands = [];
      for (let i = 0; i < N; i++) {
        if (g[i] === UNKNOWN) {
          cands.push({ i, conf: Math.abs(lastPost[i] - 0.5), val: lastPost[i] >= 0.5 ? FILLED : EMPTY });
        }
      }
      cands.sort((a, b) => b.conf - a.conf || a.i - b.i);

      let step = Math.max(1, Math.min(cands.length, Math.ceil(cands.length * sched.frac)));
      let stepped = false;
      while (step >= 1) {
        const gNext = g.slice();
        const cNext = c.slice();
        const dirtySet = new Set();
        for (let j = 0; j < step; j++) {
          const { i, val } = cands[j];
          gNext[i] = val;
          const y = (i / W) | 0;
          const x = i - y * W;
          dirtySet.add(y);
          dirtySet.add(H + x);
        }
        if (propagate(gNext, cNext, [...dirtySet])) {
          g = gNext;
          c = cNext;
          stepped = true;
          break;
        }
        step = Math.floor(step / 2);
      }
      if (!stepped) { ok = false; break; }
      if (updateBest(g)) return bestGrid;
    }
    if (ok && runDFS(g, c, lastPost, Math.floor(workBudget * sched.dfsFrac))) {
      return bestGrid;
    }
  }

  if (tryThreshold(0.498, rootPost, 0.15)) return bestGrid;

  // Fallback: BP-guided DFS directly from root
  if (work < workBudget) {
    runDFS(rootGrid.slice(), rootCounts.slice(), rootPost, workBudget - work);
  }

  return bestGrid;
}

function main() {
  const inputDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';

  const entries = readdirSync(inputDir, { withFileTypes: true })
    .filter((d) => d.isDirectory())
    .map((d) => d.name)
    .sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));

  for (const id of entries) {
    const puzzleText = readFileSync(join(inputDir, id, 'puzzle.txt'), 'utf8');
    const puzzle = parsePuzzle(puzzleText);
    const area = puzzle.width * puzzle.height;
    const workBudget = Math.max(5_000_000, area * 25_000);
    const grid = solvePuzzle(puzzle, workBudget);
    const outSubdir = join(outputDir, id);
    mkdirSync(outSubdir, { recursive: true });
    writeFileSync(join(outSubdir, 'solution.txt'), formatSolution(puzzle.width, puzzle.height, grid), 'utf8');
  }
}

main();
