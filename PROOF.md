# Complete Proof of Question 7.3: Ratios $cc(G)/c(G)$ Are Dense in $[1, 2]$

**Source:** F. Brendle, A. Lacaze-Masmonteil, and T. Ueckerdt, *The game of Cops and Attacking Robbers: when the cops need backup*, `arXiv:2612.35905v1` (Dec 21, 2026), Section 7, Question 7.3.

All graphs in this proof are finite, simple, and connected. Here $c(G)$ is the ordinary cop number, $cc(G)$ is the cop number for Cops and Attacking Robbers, and $ccs(G)$ is the spreading $cc$-number (all cops start on one vertex). By `obs:obvious`,

```math
c(G)\le cc(G)\le \min\{\gamma(G),\,2c(G)\},
```

so every realized ratio lies in $[1, 2]$. We prove that the closure of the set of realized ratios is all of $[1, 2]$. The proof answers Question 7.3 in the affirmative and does not address Question 7.1.

## 1. Building blocks

### Block $G_a$ (`prop:general-k`, `thm:main2`)

For every integer $a \ge 4$, Construction `constr:general-k` together with `prop:general-k` gives a connected simple graph $G_a$ with all of the following properties:

- $c(G_a) = a$ and $cc(G_a) = 2a$;
- $C_4 \not\subseteq G_a$;
- $\delta(G_a) \ge 2a$;
- $\gamma(G_a) \ge 2a$.

We also use `thm:main2`, which supplies a graph $G_k$ with $c(G_k) = k$ and $cc(G_k) = 2k$ for every $k \in \mathbb{N}$, including $k = 3$; the case $k = 3$ is constructed explicitly in `constr:k-is-3` and verified in `prop:k-is-3`. This is needed below at $b = 4$, where $G_{b-1} = G_3$.

### Block $F_b$ with $c(F_b) = cc(F_b) = b$

Let $C_4 = 0\text{-}1\text{-}2\text{-}3\text{-}0$. Directly,

```math
c(C_4)=2,\qquad cc(C_4)=2,\qquad ccs(C_4)=2.
```

Indeed $cc(C_4) \ge c(C_4) = 2$. For $ccs(C_4) \le 2$, two cops start on $0$. On their first move one cop moves to $1$, so the cops occupy $\{0, 1\}$, a dominating edge of $C_4$. If the robber is on $1$, he is captured immediately. If the robber is on $2$, then on his turn he can attack $1$ (the cop on $0$ moves to $1$ and captures), move to $3$ (the cop on $0$ moves to $3$ and captures), or stay (the cop on $1$ moves to $2$ and captures); the case in which the robber is on $3$ is symmetric. Hence $ccs(C_4) = 2$.

For every integer $b \ge 4$, put

```math
F_b := G_{b-1}\boxtimes C_4 .
```

Since $b \ge 4$, we have $b - 1 \ge 3$; `thm:main2` supplies $G_{b-1}$ even when $b = 4$ (where $G_3$ comes from `constr:k-is-3` and `prop:k-is-3`). By `thm:strongprod`,

```math
c(F_b)=c(G_{b-1})+c(C_4)-1=(b-1)+2-1=b.
```

Because $c(C_4) = 2 \ge 2$ and $ccs(C_4) = 2$, `thm:prodatk` gives

```math
cc(F_b)\le ccs(F_b)\le c(G_{b-1})+ccs(C_4)-1=(b-1)+2-1=b.
```

Always $cc \ge c$ by `obs:obvious`; therefore $cc(F_b) = b$. Finally, `lem:spread` gives

```math
ccs(F_b)\le cc(F_b)+1=b+1.
```

Thus, for every $b \ge 4$,

```math
c(F_b)=cc(F_b)=b,\qquad ccs(F_b)\le b+1. \tag{1}
```

## 2. The bridge-glued graph $G(a, b)$

For integers $a \ge 4$ and $a \le b \le 2a - 1$, define $G(a, b)$ by taking a copy of $G_a$ and a copy of $F_b$, adding one new vertex $w$, and adding the two edges $u\text{-}w$ and $w\text{-}v$, where $u \in V(G_a)$ and $v \in V(F_b)$. The graph $G(a, b)$ is connected and simple, and $w$ is a cut vertex with $N(w) = \{u, v\}$.

### (i) Cop-number bounds: $b \le c(G(a, b)) \le b + 1$

**Lower bound.** Suppose $k < b$ cops play the ordinary game on $G(a, b)$. Let

```math
\pi\colon V(G(a,b))\to V(F_b)
```

fix every vertex of $F_b$, map $w$ to $v$, and map every vertex of $G_a$ to $v$. Every edge of $G(a, b)$ maps to an edge or a vertex of $F_b$, so the projected positions $\pi(C_i)$ form a legal $k$-cop play on $F_b$ (cops may stay). Since $k < c(F_b) = b$, the robber has an evasion strategy on $F_b$ against the projected cops; choose the corresponding starting vertex inside $V(F_b)$. Whenever the robber is at $r \in V(F_b)$ outside the closed $F_b$-neighborhood of every projected cop, no actual cop on $G_a$ or on $w$ is adjacent to or on $r$ (such cops project to $v$, and $r \notin N_{F_b}[v]$; there are no edges between $G_a$ and $F_b$), and no cop in $F_b$ lies in $N_{F_b}[r]$. Thus the same robber moves are legal in $G(a, b)$, giving $c(G(a, b)) \ge b$.

**Upper bound.** Let $S_F$ be a winning starting position of $b$ cops on $F_b$. Place one cop permanently on $w$ and the other $b$ cops on $S_F$. The robber cannot start on $w$ because it is occupied.

- If the robber starts in $F_b$, the cop on $w$ stays there forever; the robber cannot pass through $w$ without landing on that cop and being captured. The $b$ cops in $F_b$ execute their winning strategy on $F_b$.
- If the robber starts in $G_a$, the cop on $w$ again confines the robber to $G_a$. The $b$ cops in $F_b$ walk through $v\text{-}w\text{-}u$ into $G_a$ until $a$ of them reach a winning starting position $S_G$ for $a = c(G_a)$ cops on $G_a$ (if the robber occupies a chosen target, the moving cop captures there; otherwise the finite walk reaches $S_G$). Then those $a$ cops execute their ordinary winning strategy on $G_a$; the extra $b - a$ cops may co-locate with any one of them. The cop on $w$ never moves.

Hence $b \le c(G(a, b)) \le b + 1$.

### (ii) Attacking cop-number lower bound: $cc(G(a, b)) \ge 2a$

Assume $k < 2a$ and suppose $k$ cops play Cops and Attacking Robbers on $G(a, b)$. The robber stays in $G_a$.

For a robber at $r \in V(G_a)$ at the start of his turn, with no cop on $r$, a vertex $x \in N_{G(a,b)}(r)$ is **protected** if either some cop sits on a vertex $y \in N_{G(a,b)}[x]$ with $y \ne x$, or at least two cops sit on $x$. If the robber moves to an unprotected $x \in N_{G_a}(r)$, then he is not captured on the cops' next turn; if exactly one cop sits on $x$, the robber attacks and removes it.

**Initial position.** The closed neighborhoods in $G(a, b)$ of the $k$ cops cannot cover $V(G_a)$. Indeed, a cop in $F_b$ covers no vertex of $G_a$; a cop on $w$ covers only $u$ in $G_a$; a cop in $G_a$ covers its closed neighborhood in $G_a$. If all of $G_a$ were covered, taking the cops lying in $G_a$ and, if some cop lies on $w$, also the vertex $u$ would give a dominating set of $G_a$ of size at most $k < 2a \le \gamma(G_a)$, a contradiction. Hence the robber can initially choose $r \in V(G_a)$ outside the closed neighborhood of every cop.

**Inductive step.** Suppose the robber is at $r \in V(G_a)$ at the start of his turn and no cop occupies $r$. Count the vertices of $N_{G_a}(r)$ protected by the $k$ cops:

- A group of $m$ cops on a vertex $y \in V(G_a)$ protects at most one vertex $x \ne y$ of $N_{G_a}(r)$ adjacent to $y$: two distinct such vertices $x, x'$ together with $r, y$ would form a 4-cycle in $G_a$, contradicting $C_4 \not\subseteq G_a$. The group protects $y$ itself only when $m \ge 2$. Hence this group protects at most $m$ vertices of $N_{G_a}(r)$.
- A group of $m \ge 1$ cops on $w$ protects at most the single vertex $u \in V(G_a)$, and only when $u \in N_{G_a}(r)$, hence at most $m$ vertices.
- Cops in $F_b$ have no edge to $G_a$ and are at distance at least two from $G_a$, so they protect no vertex of $N_{G_a}(r)$.

Thus all $k$ cops together protect at most $k$ vertices of $N_{G_a}(r)$. But

```math
|N_{G_a}(r)|=\deg_{G_a}(r)\ge\delta(G_a)\ge 2a>k.
```

Therefore an unprotected $x \in N_{G_a}(r)$ exists. The robber moves to $x$, attacking the unique cop there if one is present. By construction no cop remains in $N_{G(a,b)}[x]$; hence the cops cannot capture on their next turn, and the induction continues forever. Thus no fewer than $2a$ cops win, so

```math
cc(G(a,b))\ge 2a.
```

### (iii) Attacking cop-number upper bound: $cc(G(a, b)) \le 2a + 2$

Put all $2a + 2$ cops initially on $w$; hence the robber cannot start on $w$.

**Robber starts in** $G_a$. Keep two cops on $w$. For $a \ge 4$, the proof of `prop:general-k` exhibits a classical $a$-cop winning strategy on $G_a$ starting with one cop on each hub $s_1, \dots, s_a$. Duplicating each cop gives $2a$ cops paired on $s_1, \dots, s_a$ that win the attacking game: each pair moves as a unit, and if the robber attacks a pair, at most one cop is eliminated and the surviving cop on the same vertex captures on the next cops' turn. The remaining $2a$ cops on $w$ can be moved as a single attack-proof stack through $u$ inside $G_a$, dropping one pair at each hub until the last pair arrives at the last hub; the moving stack always has at least two cops. The two cops left on $w$ confine the robber to $G_a$. Once all pairs are on the hubs, they execute the paired winning strategy and capture the robber.

**Robber starts in** $F_b$. Here $b \le 2a - 1$, so $b + 1 \le 2a$. Move $b + 1$ cops together from $w$ to $v$ in one turn. This leaves

```math
(2a+2)-(b+1)=2a-b+1\ge2
```

guards on $w$ (because $b \le 2a - 1$). If the robber is on $v$, he is captured immediately. Otherwise the robber is at some $r_0 \in V(F_b) \setminus \{v\}$. Since $w$ is adjacent only to $u$ and $v$, the robber cannot reach $w$ on this single turn. On that robber turn:

- attacking the group on $v$ eliminates at most one of the $b + 1 \ge 5$ cops there, and the surviving cops on $v$ capture on the next cops' turn;
- moving to or staying at any $r_1 \in V(F_b) \setminus \{v\}$ leaves all $b + 1$ cops on $v$ and the robber at $r_1$ at the start of the next cops' turn.

In the second case, the position at the start of the next cops' turn is exactly the opening position of a $ccs(F_b)$-winning strategy with all $b + 1$ cops starting on $v$. Since $ccs(F_b) \le b + 1$ by `(1)`, those $b + 1$ cops now capture the robber in $F_b$. The $2a - b + 1 \ge 2$ guards on $w$ ensure the robber remains confined to $F_b$ (an attack on $w$ eliminates at most one guard, and the other captures on the next cops' turn).

Thus in both cases the cops win, so

```math
cc(G(a,b))\le 2a+2.
```

Combining (ii) and (iii),

```math
2a\le cc(G(a,b))\le 2a+2.
```

## 3. Density conclusion

For every integer $a \ge 4$ and every integer $b$ with $a \le b \le 2a - 1$, the graph $G(a, b)$ is connected and satisfies

```math
b\le c(G(a,b))\le b+1,\qquad 2a\le cc(G(a,b))\le2a+2.
```

Therefore

```math
\frac{2a}{b+1}\le\frac{cc(G(a,b))}{c(G(a,b))}\le\frac{2a+2}{b}. \tag{2}
```

For every connected graph $G$, `obs:obvious` gives $1 \le cc(G)/c(G) \le 2$; hence the closure of the realized ratios is contained in $[1, 2]$.

For the reverse inclusion, let $\alpha \in (1, 2)$. Choose a sequence $a_n \to \infty$ and integers $b_n$ with $a_n \le b_n \le 2a_n - 1$ and $b_n / a_n \to 2/\alpha$ (possible because $1 < 2/\alpha < 2$). Both bounds in `(2)` then tend to $\alpha$:

```math
\frac{2a_n}{b_n+1}=\frac{2}{b_n/a_n+1/a_n}\longrightarrow\alpha,
\qquad
\frac{2a_n+2}{b_n}=\frac{2+2/a_n}{b_n/a_n}\longrightarrow\alpha.
```

Hence $\alpha$ lies in the closure of the realized ratios. For $\alpha = 1$, take $b = 2a - 1$: both bounds in `(2)` tend to $1$, namely $2a/(2a) = 1$ and $(2a + 2)/(2a - 1) \to 1$. For $\alpha = 2$, take $b = a$: the lower bound $2a/(a + 1) \to 2$, while $cc/c \le 2$ forces the realized ratios to tend to $2$. Therefore the closure of the realized ratios is exactly $[1, 2]$.

**Answer to Question 7.3: YES.** Infinitely many connected graphs $G(a, b)$ with $a \ge 4$ and $a \le b \le 2a - 1$ have ratios whose closure is all of $[1, 2]$; the approximation error from any $\alpha \in [1, 2]$ is $O(1/a)$.
