# Density of `cc(G)/c(G)` in `[1, 2]` — A Complete Proof of Question 7.3

**Status:** `COMPLETE_CLOSURE` — Question 7.3 of F. Brendle, A. Lacaze-Masmonteil, and T. Ueckerdt, *The game of Cops and Attacking Robbers: when the cops need backup*, [`arXiv:2612.35905v1`](https://arxiv.org/abs/2612.35905v1) (Dec 21, 2026), is true: the set of ratios `cc(G)/c(G)` over finite connected graphs is dense in `[1, 2]`.

---

## Main Theorem

For every finite connected graph `G`, `c(G)` is the ordinary cop number, `cc(G)` is the cop number in Cops and Attacking Robbers, and `ccs(G)` is the spreading `cc`-number. By `obs:obvious`,
```math
1 \le \frac{cc(G)}{c(G)} \le 2.
```
Let
```math
A=\left\{\frac{cc(G)}{c(G)} \;\middle|\; G \text{ connected}\right\},\qquad \overline{A}=\mathrm{closure}(A).
```
Then
```math
\overline{A}=[1,2].
```
Hence Question 7.3 is answered **YES**. Question 7.1 is not addressed here.

---

## Construction

For integers `a >= 4` and `a <= b <= 2a - 1`, define
```math
F_b := G_{b-1}\boxtimes C_4,
\qquad
G(a,b):=G_a +_{u-w-v} F_b,
```
where `G_k` is the graph of `thm:main2` (for `k >= 4` constructed in `constr:general-k` and `prop:general-k`; for `k = 3` in `constr:k-is-3` and `prop:k-is-3`) and `+_{u-w-v}` glues `u in V(G_a)` and `v in V(F_b)` through one new cut vertex `w`.

The proof establishes
```math
b \le c(G(a,b)) \le b+1,
\qquad
2a \le cc(G(a,b)) \le 2a+2.
```
Therefore
```math
\frac{2a}{b+1}\le \frac{cc(G(a,b))}{c(G(a,b))}\le \frac{2a+2}{b},
```
and letting `a -> infinity` with `b/a -> 2/alpha` (with endpoint choices `b = 2a-1` for `alpha = 1` and `b = a` for `alpha = 2`) yields closure `[1, 2]`.

---

## Proof Architecture

1. **Blocks `G_a` and `F_b`.** For `a >= 4`, `prop:general-k` gives `c(G_a)=a`, `cc(G_a)=2a`, `C_4`-freeness, `delta(G_a) >= 2a`, and `gamma(G_a) >= 2a`. At `b = 4`, `thm:main2` supplies `G_3` via `constr:k-is-3` / `prop:k-is-3`. For `b >= 4`, `thm:strongprod` and `thm:prodatk` give `c(F_b)=cc(F_b)=b`, and `lem:spread` gives `ccs(F_b) <= b+1`.
2. **Classical cop number.** A reflexive retraction `G(a,b) -> F_b` gives `c(G(a,b)) >= b`; one permanent guard on `w` plus a winning strategy on the appropriate block gives `c(G(a,b)) <= b+1`.
3. **Attacking lower bound.** The robber stays in `G_a`. Since `C_4` is not a subgraph of `G_a`, a stack of `m` cops on a vertex `y` protects at most `m` vertices of `N_{G_a}(r)` (at most one non-`y` neighbor, plus `y` itself only when `m >= 2`); cops on `w` protect at most `u`, and cops in `F_b` protect none. Since `delta(G_a) >= 2a`, fewer than `2a` cops cannot cover the neighborhood of the robber.
4. **Attacking upper bound.** Start all `2a+2` cops on `w`. If the robber is in `G_a`, keep two guards on `w` and move `2a` cops in pairs to the hubs of `G_a`, then execute the paired classical winning strategy. If the robber is in `F_b`, send `b+1 <= 2a` cops from `w` to `v`, leaving `2a-b+1 >= 2` guards on `w`; a single robber turn leaves a position from which the `b+1` cops on `v` execute `ccs(F_b) <= b+1`. Hence `cc(G(a,b)) <= 2a+2`.

---

## Verification & Formalization Artifacts

| File | Description |
| :--- | :--- |
| [`PROOF.md`](PROOF.md) | Complete proof of Question 7.3 with both referee exposition polishes; strict GFM math hygiene with fenced math blocks. |
| [`lean/BrendleDenseRatios.lean`](lean/BrendleDenseRatios.lean) | Standalone zero-Mathlib **Lean 4.37.1** formalization of density arithmetic, `C_4` game check, and conditional assembly (`set_option autoImplicit false`, **11 theorems**, `0` warnings, `0` sorrys, `0` custom axioms, `0` `native_decide`): explicit cleared-denominator rational density over `Int`; finite `decide` verification of `ccs(C_4)=2` (two cops capture from every start, including `0`, within two moves; one cop evades forever); general bridge-protection bound `<= 1`; stack-attack survival; and conditional assembly from `thm:main2`, `prop:general-k`, `thm:strongprod`, `thm:prodatk` passed as hypotheses. |
| [`verify/verify_brendle.py`](verify/verify_brendle.py) | Exact standalone Python verifier (`49` checks, `~19 s`): fixed forward-transition retrograde BFS solver (including `>= 2`-cop stack attacks), two-solver cross-check, all benchmark graphs (`K_1, K_2, P_4, C_4..C_7, Q_3`, Petersen, Line(Petersen), `G_2`, `F_2`), bridge-gluing examples, explicit **1,754-vertex `G_4`** from `constr:general-k` with `q = 5` (simple, connected, `C_4`-free, degree spectrum `{8,11,125}`, classical 4-cop capture from all 1,754 starts, exhaustive protection bound `<= 1`), exact `Fraction` density checks for all `p/q in (1,2)` with `q <= 25`, and **10 planted-error / hypothesis-drop controls**. |
| [`verify/audit_lean.py`](verify/audit_lean.py) | Deterministic Lean audit: strict warnings, `autoImplicit false`, forbidden-token scan, and exhaustive `#print axioms` over every public theorem. |
| [`verify/replay.sh`](verify/replay.sh) | One-command deterministic replay: exact Python verifier + Lean audit/type-check; exits `0` iff all checks pass. |

### Scope of Lean 4 Formalization

- **Formally kernel-checked in Lean 4 (`lean/BrendleDenseRatios.lean`, zero Mathlib):** proves the cleared-denominator rational density theorem over `Int` for every rational `p/q` in `[1, 2]` and precision `E >= 1` (`denseA`, `denseB`, `dense_witnesses`), the exact finite `decide` verification of `ccs(C_4) = 2` (`c4_two_cops_all_starts`, `c4_one_cop_evades_all_starts`, `ccs_C4_eq_two`), the `C_4`-free common-neighbor uniqueness lemma (`bridge_protection_count_le_one`), the arithmetic lemmas `stack_attack_survival` and `bridge_guard_count_ge_two`, and the conditional assembly theorem `abstract_density_assembly` over an abstract `GraphData` record given `thm:main2`, `prop:general-k`, `thm:strongprod`, `thm:prodatk`, `obs:obvious`, `lem:spread`, and the bridge bounds as explicit hypotheses.
- **Proved in prose / verified computationally outside Lean 4:** Lean 4 does **not** define general finite graphs, the games of Cops and Robbers or Cops and Attacking Robbers, `c(G)`, `cc(G)`, `ccs(G)`, strong products `G \boxtimes H`, the bridge-gluing graph `G(a,b) = G_a +_{u-w-v} F_b`, the retraction / paired-cop / spreading-cop strategies proving `b <= c(G(a,b)) <= b+1` and `2a <= cc(G(a,b)) <= 2a+2`, or the cited source-paper theorems (`thm:main2`, `prop:general-k`, `thm:strongprod`, `thm:prodatk`, `obs:obvious`, `lem:spread`). Those game-theoretic proofs are carried out in [`PROOF.md`](PROOF.md), and finite game values, the explicit 1,754-vertex `G_4` block, and 10 Red-Beam controls are checked in [`verify/verify_brendle.py`](verify/verify_brendle.py).

### Quick Replay

```bash
bash verify/replay.sh
```

Manual Lean audit (Lean 4.37.1 on `PATH`):

```bash
lean --version
python3 -B verify/audit_lean.py lean/BrendleDenseRatios.lean --strict-warnings --require-autoimplicit-false
```

---

## Author & Transparent AI Disclosure

- **Sole human author:** Pranav Bijwe (MIT License).
- **AI assistance:** The proof, core formalization, and verification package were produced in an experimental multi-agent workflow. **Gemini 4 Neon** contributed orchestration, the 2-edge bridge-gluing construction `G(a,b)=G_a+_{u-w-v}F_b`, an isolated 5-Gate Blind Skeptical Referee audit, the explicit 1,754-vertex `G_4` verification, and the retrograde-BFS bug catch. **DeepSeek** contributed exact proof drafting, standalone Lean 4 core formalization, and verification packaging. The density arithmetic, `C_4` game check, and conditional assembly are machine-checked by the standalone Lean 4.37.1 file (with paper-level bridge inputs passed explicitly as hypotheses), and finite graph instances are checked by the exact Python verifier.

## License

MIT License — see [`LICENSE`](LICENSE).
