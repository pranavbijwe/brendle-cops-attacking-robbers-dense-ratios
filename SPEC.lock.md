# SPEC.lock — Brendle–Lacaze-Masmonteil–Ueckerdt Question 7.3

- **Primary source:** F. Brendle, A. Lacaze-Masmonteil, and T. Ueckerdt, *The game of Cops and Attacking Robbers: when the cops need backup*, `arXiv:2612.35905v1` (Dec 21, 2026), Section 7, Question 7.3.
- **Exact question:** Let `A = { cc(G) / c(G) : G connected }`, `B = [1, 2]`, and let `\bar{A}` be the closure of `A`. Is `\bar{A} = B`?
- **Graph class:** finite, simple, connected graphs.
- **Invariants:** `c(G)` is the ordinary cop number; `cc(G)` is the cop number for Cops and Attacking Robbers; `ccs(G)` is the spreading `cc`-number (all cops start on one vertex).
- **Game convention:** cops place first, then the robber places on an unoccupied vertex; cops move first. On the robber's turn, the robber may move to a closed neighbor; if the destination contains cops, the robber may eliminate at most one cop there. Cops win if a cop occupies the robber's vertex after a cops' turn.
- **Source bounds used:** `obs:obvious` gives `c(G) <= cc(G) <= min{gamma(G), 2 c(G)}`, hence `1 <= cc(G)/c(G) <= 2`; `lem:spread` gives `cc(G) <= ccs(G) <= cc(G) + 1`.
- **Target theorem:** `\bar{A} = [1, 2]` (Question 7.3 answered YES). Question 7.1 is not addressed.
