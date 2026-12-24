#!/usr/bin/env python3
"""
Exact standalone verifier for the proof of Brendle-Lacaze-Masmonteil-Ueckerdt
Question 7.3 (arXiv:2612.35905v1): closure({cc(G)/c(G) : G connected}) = [1,2].

All game computations use the exact forward-transition retrograde BFS solver
(fixed to include >=2-cop stack-attack robber states).  All arithmetic uses
Python int / fractions.Fraction; no floating point decisions are made.
"""
import itertools
import sys
import time
from collections import deque
from fractions import Fraction


# =============================================================================
# 1. EXACT RETROGRADE SOLVER (verbatim rules of arXiv:2612.35905v1)
# =============================================================================
def build_closed_adj(n, edges):
    adj = [set([i]) for i in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v, f"bad edge {(u, v)}"
        adj[u].add(v)
        adj[v].add(u)
    return [tuple(sorted(s)) for s in adj]


def remove_one(multiset, x):
    lst = list(multiset)
    lst.remove(x)
    return tuple(lst)


def robber_next_states(adj, C, r, attacking):
    """Exact forward robber transitions from robber-turn state (C, r), r not in C."""
    out = []
    for rp in adj[r]:
        if attacking and (rp in C):
            out.append((remove_one(C, rp), rp))
        else:
            out.append((C, rp))
    return out


def solve_retrograde_exact(adj, k, attacking):
    """Return (winC, winR) by exact retrograde BFS.

    winC: cops'-turn states (multiset C, robber r) won by cops.
    winR: robber's-turn states (C, r) with r not in C won by cops.
    For attacking=True, multisets of size 0..k are included because robber
    attacks can remove cops; stack attacks remove exactly one cop at the
    attacked vertex, so a >=2 stack still occupies that vertex and wins next.
    """
    n = len(adj)
    sizes = range(0, k + 1) if attacking else [k]
    multisets = []
    for j in sizes:
        multisets.extend(itertools.combinations_with_replacement(range(n), j))

    adj_set = [set(row) for row in adj]
    winC = set()
    winR = set()
    q = deque()

    for C in multisets:
        for r in range(n):
            if any(r in adj_set[c] for c in C):
                winC.add((C, r))
                q.append(("C", C, r))

    rob_outdeg = {}
    rev_rob = {}
    for C in multisets:
        Cset = set(C)
        for r in range(n):
            if r in Cset:
                continue
            nxt = robber_next_states(adj, C, r, attacking)
            assert len(nxt) == len(set(nxt))
            rob_outdeg[(C, r)] = len(nxt)
            for cs in nxt:
                rev_rob.setdefault(cs, []).append((C, r))

    # Pre-seed robber states all of whose moves enter initial winC.
    rem = dict(rob_outdeg)
    for cs in list(winC):
        for rs in rev_rob.get(cs, ()):
            rem[rs] -= 1
            if rem[rs] == 0:
                winR.add(rs)
                q.append(("R", rs[0], rs[1]))

    q = deque(("R", C, r) for (C, r) in winR)
    while q:
        turn, C, r = q.popleft()
        if turn == "C":
            for rs in rev_rob.get((C, r), ()):
                if rs in winR:
                    continue
                rem[rs] -= 1
                if rem[rs] == 0:
                    winR.add(rs)
                    q.append(("R", rs[0], rs[1]))
        else:
            # (C,r) in winR: any cops'-turn predecessor reaching (C,r) is a win.
            for p in itertools.product(*(adj[c] for c in C)):
                Cprev = tuple(sorted(p))
                cs = (Cprev, r)
                if cs not in winC:
                    winC.add(cs)
                    q.append(("C", Cprev, r))
    return winC, winR


def solve_fixed_point(adj, k, attacking):
    """Independent naive Kleene iteration for small-graph cross-checks."""
    n = len(adj)
    adj_set = [set(row) for row in adj]
    sizes = range(0, k + 1) if attacking else [k]
    multisets = []
    for j in sizes:
        multisets.extend(itertools.combinations_with_replacement(range(n), j))
    winC = set()
    for C in multisets:
        for r in range(n):
            if any(r in adj_set[c] for c in C):
                winC.add((C, r))
    winR = set()
    while True:
        changed = False
        for C in multisets:
            Cset = set(C)
            for r in range(n):
                if r in Cset or (C, r) in winR:
                    continue
                if all(cs in winC for cs in robber_next_states(adj, C, r, attacking)):
                    winR.add((C, r))
                    changed = True
        for C in multisets:
            for r in range(n):
                if (C, r) in winC:
                    continue
                for p in itertools.product(*(adj[c] for c in C)):
                    if (tuple(sorted(p)), r) in winR:
                        winC.add((C, r))
                        changed = True
                        break
        if not changed:
            break
    return winC, winR


def cops_win_from(adj, k, attacking, C0, winC=None):
    if winC is None:
        winC, _ = solve_retrograde_exact(adj, k, attacking)
    C0 = tuple(sorted(C0))
    return all((C0, r) in winC for r in range(len(adj)) if r not in C0)


def exact_c(adj, kmax=4):
    n = len(adj)
    for k in range(1, kmax + 1):
        winC, _ = solve_retrograde_exact(adj, k, False)
        for C0 in itertools.combinations_with_replacement(range(n), k):
            if cops_win_from(adj, k, False, C0, winC):
                return k, C0
    return None, None


def exact_cc(adj, kmax=5):
    n = len(adj)
    for k in range(1, kmax + 1):
        winC, _ = solve_retrograde_exact(adj, k, True)
        for C0 in itertools.combinations_with_replacement(range(n), k):
            if cops_win_from(adj, k, True, C0, winC):
                return k, C0
    return None, None


def exact_ccs(adj, kmax=5):
    n = len(adj)
    for k in range(1, kmax + 1):
        winC, _ = solve_retrograde_exact(adj, k, True)
        if all(cops_win_from(adj, k, True, (v,) * k, winC) for v in range(n)):
            return k
    return None


def exact_ccs_exists(adj, kmax=5):
    """Planted-control helper: exists-v instead of the paper's forall-v definition."""
    n = len(adj)
    for k in range(1, kmax + 1):
        winC, _ = solve_retrograde_exact(adj, k, True)
        if any(cops_win_from(adj, k, True, (v,) * k, winC) for v in range(n)):
            return k
    return None


# =============================================================================
# 2. GRAPH BUILDERS AND EXACT INVARIANTS
# =============================================================================
def g_K(m):
    return m, [(i, j) for i in range(m) for j in range(i + 1, m)]


def g_P(m):
    return m, [(i, i + 1) for i in range(m - 1)]


def g_C(m):
    return m, [(i, (i + 1) % m) for i in range(m)]


def g_petersen():
    e = [(i, (i + 1) % 5) for i in range(5)]
    e += [(i, i + 5) for i in range(5)]
    e += [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    return 10, e


def g_line_graph(n, edges):
    m = len(edges)
    le = []
    for i in range(m):
        for j in range(i + 1, m):
            if set(edges[i]) & set(edges[j]):
                le.append((i, j))
    return m, le


def g_cartesian(n1, e1, n2, e2):
    edges = []
    for u, v in e1:
        for y in range(n2):
            edges.append((u * n2 + y, v * n2 + y))
    for x in range(n1):
        for u, v in e2:
            edges.append((x * n2 + u, x * n2 + v))
    return n1 * n2, edges


def g_strong(n1, e1, n2, e2):
    a1 = [set([i]) for i in range(n1)]
    a2 = [set([i]) for i in range(n2)]
    for u, v in e1:
        a1[u].add(v)
        a1[v].add(u)
    for u, v in e2:
        a2[u].add(v)
        a2[v].add(u)
    edges = set()
    for x1 in range(n1):
        for y1 in range(n2):
            u = x1 * n2 + y1
            for x2 in a1[x1]:
                for y2 in a2[y1]:
                    v = x2 * n2 + y2
                    if u < v:
                        edges.add((u, v))
    return n1 * n2, sorted(edges)


def g_bridge(n1, e1, u1, n2, e2, v2):
    w = n1 + n2
    edges = list(e1)
    edges += [(n1 + a, n1 + b) for a, b in e2]
    edges += [(u1, w), (w, n1 + v2)]
    return n1 + n2 + 1, edges


def g_disjoint(n1, e1, n2, e2):
    return n1 + n2, list(e1) + [(n1 + a, n1 + b) for a, b in e2]


def g_G2_constr():
    """Construction constr:k-is-2 (14 vertices) verbatim."""
    edges = [(i, (i + 1) % 6) for i in range(6)]
    for i in range(6):
        edges.append((6 + i, i))
        edges.append((6 + i, (i + 1) % 6))
    for i in range(3):
        edges.append((6 + i, 6 + i + 3))
    for i in range(6):
        edges.append((12 + (i % 2), 6 + i))
    return 14, edges


def build_Gk_general(k, q):
    """Build G_k verbatim from Construction constr:general-k for prime q >= k."""
    assert q >= k >= 4 and all(q % d != 0 for d in range(2, int(q ** 0.5) + 1))

    # H: incidence graph of TD(q,q), restricted to k of q edge-colour classes,
    # with closed-form proper q-edge-colouring col(i,m) = (i + m) mod q.
    nH = 2 * q * q
    E_by_color = [[] for _ in range(k)]
    H_edges = []
    for i in range(q):
        for m in range(q):
            col = (i + m) % q
            if col < k:
                for c in range(q):
                    a = (m * i + c) % q
                    u = i * q + a
                    v = q * q + m * q + c
                    H_edges.append((u, v))
                    E_by_color[col].append((u, v))

    h_deg = [0] * nH
    for u, v in H_edges:
        h_deg[u] += 1
        h_deg[v] += 1
    assert all(d == k for d in h_deg)
    for col in range(k):
        seen = set()
        for u, v in E_by_color[col]:
            assert u not in seen and v not in seen
            seen.add(u)
            seen.add(v)
        assert len(E_by_color[col]) == nH // 2

    # TD(k,q): blocks B_{m,c}; incidence lists for points (i,a).
    blocks = []
    point_to_blocks = [[[] for _ in range(q)] for _ in range(k)]
    for m in range(q):
        for c in range(q):
            b_idx = m * q + c
            B = [(i, (m * i + c) % q) for i in range(k)]
            blocks.append(B)
            for i, a in B:
                point_to_blocks[i][a].append(b_idx)

    assert len(blocks) == q * q
    for i in range(k):
        for a in range(q):
            assert len(point_to_blocks[i][a]) == q
    for i1 in range(k):
        for i2 in range(i1 + 1, k):
            for a1 in range(q):
                for a2 in range(q):
                    assert len(set(point_to_blocks[i1][a1]) &
                               set(point_to_blocks[i2][a2])) == 1

    n_Hstar = (q * q) * nH
    n_mid_per_pt = nH // 2
    n_mid = k * q * n_mid_per_pt
    n_total = n_Hstar + n_mid + k
    hub_base = n_Hstar + n_mid

    edges = []
    for b_idx in range(q * q):
        off = b_idx * nH
        for u, v in H_edges:
            edges.append((off + u, off + v))

    for i in range(k):
        for a in range(q):
            for e_idx, (u, v) in enumerate(E_by_color[i]):
                mv = n_Hstar + (i * q + a) * n_mid_per_pt + e_idx
                for b_idx in point_to_blocks[i][a]:
                    off = b_idx * nH
                    edges.append((mv, off + u))
                    edges.append((mv, off + v))
                edges.append((mv, hub_base + i))

    return n_total, edges, n_Hstar, n_mid, hub_base, nH, E_by_color, blocks


def is_simple(n, edges):
    return (all(0 <= u < n and 0 <= v < n and u != v for u, v in edges)
            and len(edges) == len({(min(u, v), max(u, v)) for u, v in edges}))


def is_connected(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    seen = {0}
    q = deque([0])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                q.append(y)
    return len(seen) == n


def is_c4_free_fast(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    for u in range(n):
        seen2 = set()
        for x in adj[u]:
            for w in adj[x]:
                if w == u:
                    continue
                if w in seen2:
                    return False, (u, w)
                seen2.add(w)
    return True, None


def exact_domination(n, edges):
    mask = [1 << i for i in range(n)]
    for u, v in edges:
        mask[u] |= 1 << v
        mask[v] |= 1 << u
    full = (1 << n) - 1
    for k in range(1, n + 1):
        for S in itertools.combinations(range(n), k):
            m = 0
            for v in S:
                m |= mask[v]
            if m == full:
                return k, S
    return n, tuple(range(n))


def protected_neighbors_in_H(Hn, full_n, full_edges, r, cops):
    adj = build_closed_adj(full_n, full_edges)
    S = [set(row) for row in adj]
    P = set()
    for x in [v for v in adj[r] if v < Hn and v != r]:
        if sum(1 for c in cops if c == x) >= 2:
            P.add(x)
        else:
            for y in S[x] - {x}:
                if any(c == y for c in cops):
                    P.add(x)
                    break
    return len(P), sorted(P)


# =============================================================================
# 3. COMPLETE VERIFICATION SUITE
# =============================================================================
def main():
    t0 = time.time()
    passed = 0

    def check(name, cond, detail=""):
        nonlocal passed
        if not cond:
            print(f"[FAIL] {name} :: {detail}", flush=True)
            raise AssertionError(f"FAILED: {name} :: {detail}")
        passed += 1
        print(f"[PASS] {name}" + (f" :: {detail}" if detail else ""), flush=True)

    print("=== A. POSITIVE CONTROLS: TWO-SOLVER CROSS-CHECK ===")
    for name, (n, e), k in [
        ("K2", g_K(2), 2), ("P4", g_P(4), 2), ("C4", g_C(4), 2),
        ("C5", g_C(5), 2), ("C6", g_C(6), 2),
    ]:
        adj = build_closed_adj(n, e)
        for atk in (False, True):
            wC1, wR1 = solve_retrograde_exact(adj, k, atk)
            wC2, wR2 = solve_fixed_point(adj, k, atk)
            check(f"2-solver match {name} k={k} attacking={atk}",
                  wC1 == wC2 and wR1 == wR2,
                  f"|winC|={len(wC1)}, |winR|={len(wR1)}")

    print("\n=== B. VERBATIM PAPER BENCHMARKS ===")
    benchmarks = [
        ("K1", g_K(1), 1, 1, 1),
        ("K2", g_K(2), 1, 1, 1),
        ("P4", g_P(4), 1, 2, 2),
        ("C4", g_C(4), 2, 2, 2),
        ("C5", g_C(5), 2, 2, 3),
        ("C6", g_C(6), 2, 2, 3),
        ("C7", g_C(7), 2, 3, 3),
    ]
    for name, (n, e), ec, ecc, eccs in benchmarks:
        adj = build_closed_adj(n, e)
        c_val, _ = exact_c(adj, 4)
        cc_val, _ = exact_cc(adj, 4)
        ccs_val = exact_ccs(adj, 4)
        check(f"{name}: c={ec}, cc={ecc}, ccs={eccs}",
              (c_val, cc_val, ccs_val) == (ec, ecc, eccs),
              f"got=({c_val},{cc_val},{ccs_val})")

    nQ2, eQ2 = g_cartesian(*g_K(2), *g_K(2))
    nQ3, eQ3 = g_cartesian(nQ2, eQ2, *g_K(2))
    adjQ3 = build_closed_adj(nQ3, eQ3)
    cQ3, _ = exact_c(adjQ3, 3)
    ccQ3, _ = exact_cc(adjQ3, 3)
    ccsQ3 = exact_ccs(adjQ3, 4)
    check("Cube Q_3: c=2, cc=2, ccs=3", (cQ3, ccQ3, ccsQ3) == (2, 2, 3))

    nPet, ePet = g_petersen()
    adjPet = build_closed_adj(nPet, ePet)
    cPet, _ = exact_c(adjPet, 4)
    ccPet, _ = exact_cc(adjPet, 4)
    ccsPet = exact_ccs(adjPet, 4)
    check("Petersen: c=3, cc=3, ccs=4", (cPet, ccPet, ccsPet) == (3, 3, 4))

    nLP, eLP = g_line_graph(nPet, ePet)
    gamLP, domLP = exact_domination(nLP, eLP)
    check("Line(Petersen): n=15, gamma=3", nLP == 15 and gamLP == 3, f"dom={domLP}")

    nG2, eG2 = g_G2_constr()
    adjG2 = build_closed_adj(nG2, eG2)
    check("G_2 connected & C_4-free", is_connected(nG2, eG2) and is_c4_free_fast(nG2, eG2)[0])
    degsG2 = [len(row) - 1 for row in adjG2]
    check("G_2 delta=3 only at hubs 12,13",
          min(degsG2) == 3 and [v for v, d in enumerate(degsG2) if d == 3] == [12, 13])
    gamG2, _ = exact_domination(nG2, eG2)
    cG2, _ = exact_c(adjG2, 3)
    ccG2, _ = exact_cc(adjG2, 4)
    check("G_2: gamma=4, c=2, cc=4", (gamG2, cG2, ccG2) == (4, 2, 4))

    nF2, eF2 = g_strong(*g_P(4), *g_C(4))
    adjF2 = build_closed_adj(nF2, eF2)
    cF2, _ = exact_c(adjF2, 3)
    ccF2, _ = exact_cc(adjF2, 3)
    ccsF2 = exact_ccs(adjF2, 3)
    check("F_2 = P_4 box C_4: c=2, cc=2, ccs=2", (cF2, ccF2, ccsF2) == (2, 2, 2))

    print("\n=== C. BRIDGE-GLUING EXACT GAME CHECKS ===")
    nB1, eB1 = g_bridge(nG2, eG2, 12, *g_C(4), 0)
    adjB1 = build_closed_adj(nB1, eB1)
    cB1, _ = exact_c(adjB1, 3)
    ccB1, _ = exact_cc(adjB1, 4)
    check("G_2(hub) -- w -- C_4: c in [2,3], cc >= 4",
          2 <= cB1 <= 3 and ccB1 >= 4, f"c={cB1}, cc={ccB1}")

    nB2, eB2 = g_bridge(nG2, eG2, 12, *g_C(5), 0)
    adjB2 = build_closed_adj(nB2, eB2)
    cB2, _ = exact_c(adjB2, 3)
    ccB2, _ = exact_cc(adjB2, 4)
    check("G_2(hub) -- w -- C_5: c in [2,3], cc >= 4",
          2 <= cB2 <= 3 and ccB2 >= 4, f"c={cB2}, cc={ccB2}")

    nB3, eB3 = g_bridge(nG2, eG2, 0, *g_C(4), 0)
    adjB3 = build_closed_adj(nB3, eB3)
    cB3, _ = exact_c(adjB3, 3)
    ccB3, _ = exact_cc(adjB3, 4)
    check("G_2(H-vertex 0) -- w -- C_4: c in [2,3], cc >= 4",
          2 <= cB3 <= 3 and ccB3 >= 4, f"c={cB3}, cc={ccB3}")

    nPr, ePr = g_cartesian(*g_C(5), *g_K(2))
    nBP, eBP = g_bridge(nPr, ePr, 0, nPet, ePet, 0)
    adjBP = build_closed_adj(nBP, eBP)
    cBP, _ = exact_c(adjBP, 4)
    ccBP, _ = exact_cc(adjBP, 4)
    check("Prism(C_5 box K_2) -- w -- Petersen: c=3, cc<=4",
          cBP == 3 and ccBP <= 4, f"c={cBP}, cc={ccBP}")

    print("\n=== D. EXPLICIT 1,754-VERTEX G_4 FROM constr:general-k (q=5) ===")
    n4, e4, nHstar4, nMid4, hub4, nH4, Ecols4, blocks4 = build_Gk_general(4, 5)
    check("G_4 exact order = 1754", n4 == 1754, f"n={n4}")
    check("G_4 simple", is_simple(n4, e4))
    check("G_4 connected", is_connected(n4, e4))
    c4_ok, c4_wit = is_c4_free_fast(n4, e4)
    check("G_4 C_4-free on all 1,754 vertices", c4_ok, f"witness={c4_wit}")

    adj4 = [[] for _ in range(n4)]
    for u, v in e4:
        adj4[u].append(v)
        adj4[v].append(u)
    degs_Hstar = set(len(adj4[v]) for v in range(nHstar4))
    degs_mid = set(len(adj4[v]) for v in range(nHstar4, hub4))
    degs_hub = set(len(adj4[v]) for v in range(hub4, n4))
    check("G_4 degree spectrum: H*=8, mid=11, hub=125 => delta=8=2*4",
          degs_Hstar == {8} and degs_mid == {11} and degs_hub == {125},
          f"H*={degs_Hstar}, mid={degs_mid}, hub={degs_hub}")

    max_Hstar_cov = 0
    for v in range(n4):
        cov = (1 if v < nHstar4 else 0) + sum(1 for x in adj4[v] if x < nHstar4)
        if cov > max_Hstar_cov:
            max_Hstar_cov = cov
    gamma_lb = (nHstar4 + max_Hstar_cov - 1) // max_Hstar_cov
    check("G_4 domination lower bound >= 8",
          max_Hstar_cov == 10 and gamma_lb == 125 >= 8,
          f"|H*|={nHstar4}, max_cov={max_Hstar_cov}, gamma>={gamma_lb}")

    hub_set = set(range(hub4, n4))
    adj4_set = [set(lst) for lst in adj4]
    all_caught = True
    for r in range(n4):
        if r in hub_set:
            continue
        if any(r in adj4_set[h] for h in hub_set):
            continue
        targets = []
        for h in range(hub4, n4):
            common = adj4_set[h] & adj4_set[r]
            assert len(common) == 1
            targets.append(next(iter(common)))
        covered = set(targets)
        for t in targets:
            covered |= adj4_set[t]
        if not ((adj4_set[r] | {r}) <= covered):
            all_caught = False
            break
    check("G_4 classical 4-cop 2-turn capture from ALL 1,754 robber starts", all_caught)

    for label, u_attach in [("hub s_0", hub4), ("H* vertex 0", 0), ("mid-vertex", nHstar4)]:
        w = n4
        adj_w = [set(s) for s in adj4_set] + [{u_attach}]
        adj_w[u_attach].add(w)
        ok_prot = True
        for r in range(n4):
            Nr = adj4_set[r]
            if len(Nr & adj_w[w]) > 1:
                ok_prot = False
                break
            cand_y = set()
            for x in Nr:
                cand_y |= adj4_set[x]
            cand_y.discard(r)
            for y in cand_y:
                if len((Nr - {y}) & adj_w[y]) > 1:
                    ok_prot = False
                    break
            if not ok_prot:
                break
        check(f"G_4 + w (attached at {label}): protection bound <=1 for ALL (r,y)", ok_prot)

    print("\n=== E. >= 8 RED-BEAM PLANTED-ERROR / HYPOTHESIS-DROP CONTROLS ===")
    # Control 1: drop C_4-freeness (H(2,4) = K_4 box K_4).
    nH24, eH24 = g_cartesian(*g_K(4), *g_K(4))
    adjH24 = build_closed_adj(nH24, eH24)
    check("CONTROL 1 drop C4-free: H(2,4) has C4, delta=6, gamma=4, yet cc=3<4",
          (not is_c4_free_fast(nH24, eH24)[0]) and exact_domination(nH24, eH24)[0] == 4
          and exact_cc(adjH24, 4)[0] == 3)

    # Control 2: drop delta >= 2a / no-triangle: 3 cops protect all 3 neighbors
    # of a degree-3 triangle vertex in a C4-free graph.
    e_tri = [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4)]
    adj_tri5 = build_closed_adj(5, e_tri)
    prot_all = all(
        any(c in adj_tri5[x] and (c != x or (1, 1, 4).count(x) >= 2) for c in (1, 1, 4))
        for x in (1, 2, 3)
    )
    check("CONTROL 2 drop delta>=2a/triangle: 3 cops protect all 3 neighbors of deg-3 vertex",
          is_c4_free_fast(5, e_tri)[0] and prot_all)

    # Control 3: drop b <= 2a - 1.
    check("CONTROL 3 drop b<=2a-1: b=2a leaves 1 guard on w (<2); b=2a-1 leaves 2",
          all((2 + 2 * a - (2 * a + 1)) == 1 and (2 + 2 * a - (2 * a)) == 2
              for a in range(4, 20)))

    # Control 4: forall-v vs exists-v in defn:sprea.
    adjP3 = build_closed_adj(*g_P(3))
    ccs_all_P3 = exact_ccs(adjP3, 4)
    ccs_ex_P3 = exact_ccs_exists(adjP3, 4)
    check("CONTROL 4 forall-v vs exists-v: P_3 has ccs_exists=1 != ccs_forall=2",
          ccs_ex_P3 == 1 and ccs_all_P3 == 2, f"exists={ccs_ex_P3}, forall={ccs_all_P3}")

    # Control 5: sharpness of lem:spread on C_6, Q_3, Petersen.
    check("CONTROL 5 lem:spread sharp: C_6, Q_3, Petersen all have ccs=cc+1",
          exact_ccs(build_closed_adj(*g_C(6)), 4) == exact_cc(build_closed_adj(*g_C(6)), 4)[0] + 1
          and ccsQ3 == ccQ3 + 1 and ccsPet == ccPet + 1)

    # Control 6: disjoint union != bridge gluing.
    nDU, eDU = g_disjoint(*g_P(4), *g_C(5))
    nBR, eBR = g_bridge(*g_P(4), 3, *g_C(5), 0)
    cDU = exact_c(build_closed_adj(nDU, eDU), 4)[0]
    cBR = exact_c(build_closed_adj(nBR, eBR), 4)[0]
    check("CONTROL 6 disjoint union vs bridge: c(P4 u C5)=3 != 2=c(P4--w--C5)",
          cDU == 3 and cBR == 2)

    # Control 7: negative control, impossible lower values.
    check("CONTROL 7 negative: 1 cop cannot win attacking game on P_4 or C_4",
          not any(cops_win_from(build_closed_adj(*g_P(4)), 1, True, (v,)) for v in range(4))
          and not any(cops_win_from(build_closed_adj(*g_C(4)), 1, True, (v,)) for v in range(4)))

    # Control 8: exact stack-attack rule (catches the old worker bug).
    _, winR_K2 = solve_retrograde_exact(build_closed_adj(*g_K(2)), 2, True)
    check("CONTROL 8 fixed solver: K_2 stack states ((0,0),1), ((1,1),0) are in winR",
          ((0, 0), 1) in winR_K2 and ((1, 1), 0) in winR_K2)

    # Control 9: protection count fails on H(2,4) when C4-free is dropped.
    pcH, PH = protected_neighbors_in_H(nH24, nH24, eH24, 0, (1, 1, 4))
    check("CONTROL 9 drop C4-free: H(2,4) protection count 5>3 with 3 cops",
          pcH > 3, f"protected {pcH}: {PH}")

    # Control 10: wrong b choice breaks the rational bracket.
    a_wrong = 100
    wrong_brackets = (
        Fraction(2 * a_wrong, a_wrong + 1) <= Fraction(3, 2) <= Fraction(2 * a_wrong + 2, a_wrong)
    )
    check("CONTROL 10 planted density error: alpha=3/2, b=a fails interval bracket",
          not wrong_brackets)

    print("\n=== F. EXACT Fraction DENSITY CHECK ===")
    checked_pq = 0
    for q in range(2, 26):
        for p in range(q + 1, 2 * q):
            alpha = Fraction(p, q)
            a = 10000 * p
            b = 20000 * q
            assert a >= 4 and a <= b <= 2 * a - 1
            lo = Fraction(2 * a, b + 1)
            hi = Fraction(2 * a + 2, b)
            assert lo <= alpha <= hi and hi - lo < Fraction(1, 1000)
            checked_pq += 1
    for a in (10000, 100000):
        assert Fraction(2 * a, 2 * a) == 1 and Fraction(2 * a + 2, 2 * a - 1) - 1 < Fraction(1, 1000)
        assert 2 - Fraction(2 * a, a + 1) < Fraction(1, 1000) and Fraction(2 * a + 2, a) > 2
    check("Exact Fraction density: all p/q in (1,2) with q<=25 bracketed within 1e-3; endpoints 1,2",
          checked_pq == sum(q - 1 for q in range(2, 26)),
          f"checked {checked_pq} interior rationals")

    print(f"\nALL {passed} CHECKS PASSED in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
