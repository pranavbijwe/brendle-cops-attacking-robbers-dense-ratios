set_option autoImplicit false

/-!
# BrendleDenseRatios.lean

Standalone zero-Mathlib Lean 4.37.1 formalization accompanying the proof that
Question 7.3 of Brendle--Lacaze-Masmonteil--Ueckerdt (arXiv:2612.35905v1) is
true: the ratios `cc(G)/c(G)` are dense in `[1, 2]`.

Formalized contents:
  1. Exact rational density arithmetic over `Int` with cleared denominators:
     for every `q <= p <= 2*q` and `E >= 1`, the explicit integers
     `denseA p q E >= 4` and `denseB p q E` satisfy
     `denseA <= denseB <= 2*denseA - 1`, and every integer `c` in
     `[denseB, denseB+1]` and every `cc` in `[2*denseA, 2*denseA+2]` obey
     `E * |cc*q - p*c| <= c*q` (equivalent to
     `|cc/c - p/q| <= 1/E` for positive denominators).
  2. Exact finite verification by `decide` that two cops starting at `0` (in
     fact at every vertex) capture an attacking robber on `C_4` in at most two
     moves, while one cop cannot win from any starting vertex; hence
     `ccs(C_4) = 2`.
  3. The bridge-protection bound `<= 1` for any `C_4`-free graph, the
     stack-attack survival inequality `k >= 2 -> k - 1 >= 1`, and the guard
     count `2*a - b + 1 >= 2` when `b <= 2*a - 1`.
  4. Conditional bridge-theorem assembly from the four cited results
     `thm:main2`, `prop:general-k`, `thm:strongprod`, and `thm:prodatk`
     (plus the elementary paper inputs `obs:obvious` and `lem:spread`), all
     passed as ordinary hypotheses and never as axioms.
-/

namespace BrendleDenseRatios

/-! ## 1. Cleared-denominator rational density over `Int` -/

/-- Absolute value on `Int` (no Mathlib import). -/
def iabs (x : Int) : Int := if 0 ≤ x then x else -x

theorem iabs_le_of_bounds {x B : Int} (hlo : -B ≤ x) (hhi : x ≤ B) : iabs x ≤ B := by
  unfold iabs
  split <;> omega

/-- Explicit numerator bound `a = a(p,q,E)`. -/
def denseA (p q E : Int) : Int :=
  if p = q then 2*E + 2
  else if p = 2*q then 2*E + 2
  else E*(p + 3*q)*p

/-- Explicit denominator bound `b = b(p,q,E)`. -/
def denseB (p q E : Int) : Int :=
  if p = q then 2*(2*E + 2) - 1
  else if p = 2*q then 2*E + 2
  else 2*E*(p + 3*q)*q

/-- Exact rational density with cleared denominators.
For every rational `p/q` in `[1,2]` and every `E >= 1`, the explicit
integers `denseA p q E` and `denseB p q E` bracket the target and every
integer pair `(c, cc)` in `[b, b+1] x [2a, 2a+2]` satisfies the cleared
form of `|cc/c - p/q| <= 1/E`. -/
theorem dense_witnesses (p q E : Int) (hq : 1 ≤ q) (hqp : q ≤ p)
    (hp2 : p ≤ 2*q) (hE : 1 ≤ E) :
    4 ≤ denseA p q E ∧ 4 ≤ denseB p q E ∧
    denseA p q E ≤ denseB p q E ∧
    denseB p q E ≤ 2 * denseA p q E - 1 ∧
    ∀ c cc : Int,
      denseB p q E ≤ c → c ≤ denseB p q E + 1 →
      2 * denseA p q E ≤ cc → cc ≤ 2 * denseA p q E + 2 →
      E * iabs (cc * q - p * c) ≤ c * q := by
  have hE0 : 0 ≤ E := by omega
  have hq0 : 0 ≤ q := by omega
  by_cases hpq : p = q
  · subst p
    have hA : denseA q q E = 2*E + 2 := by simp [denseA]
    have hB : denseB q q E = 2*(2*E + 2) - 1 := by simp [denseB]
    rw [hA, hB]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    intro c cc hc hc1 hcc0 hcc1
    have hd0 : 0 ≤ cc - c := by omega
    have hd3 : cc - c ≤ 3 := by omega
    have hEq : cc * q - q * c = (cc - c) * q := by grind
    rw [hEq]
    have hprod_nonneg : 0 ≤ (cc - c) * q := Int.mul_nonneg hd0 hq0
    rw [show iabs ((cc - c) * q) = (cc - c) * q from by
      unfold iabs; simp [hprod_nonneg]]
    have hEd : E * (cc - c) ≤ c := by
      have h1 : E * (cc - c) ≤ E * 3 := Int.mul_le_mul_of_nonneg_left hd3 hE0
      have h2 : E * 3 ≤ c := by omega
      omega
    have h1 : E * (cc - c) * q ≤ c * q := Int.mul_le_mul_of_nonneg_right hEd hq0
    have hEq2 : E * ((cc - c) * q) = E * (cc - c) * q := by grind
    rw [hEq2]
    exact h1
  · by_cases hp2q : p = 2*q
    · subst p
      have hne : ¬ (2*q = q) := by omega
      have hA : denseA (2*q) q E = 2*E + 2 := by simp [denseA, hne]
      have hB : denseB (2*q) q E = 2*E + 2 := by simp [denseB, hne]
      rw [hA, hB]
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      intro c cc hc hc1 hcc0 hcc1
      have hlo : -2 ≤ cc - 2*c := by omega
      have hhi : cc - 2*c ≤ 2 := by omega
      have hEq : cc * q - (2*q) * c = (cc - 2*c) * q := by grind
      rw [hEq]
      have hb1 : -(2*q) ≤ (cc - 2*c) * q := by
        have h := Int.mul_le_mul_of_nonneg_right hlo hq0
        have hEq2 : (-2) * q = -(2*q) := by grind
        rw [hEq2] at h
        exact h
      have hb2 : (cc - 2*c) * q ≤ 2*q :=
        Int.mul_le_mul_of_nonneg_right hhi hq0
      have habs : iabs ((cc - 2*c) * q) ≤ 2*q := iabs_le_of_bounds hb1 hb2
      have hstep1 : E * iabs ((cc - 2*c) * q) ≤ E * (2*q) :=
        Int.mul_le_mul_of_nonneg_left habs hE0
      have hEc : 2*E ≤ c := by omega
      have hstep2 : E * (2*q) ≤ c * q := by
        have h := Int.mul_le_mul_of_nonneg_right hEc hq0
        have hEq3 : E * (2*q) = (2*E) * q := by grind
        rw [hEq3]
        exact h
      omega
    · have hq_lt_p : q < p := by omega
      have hp_le : p < 2*q := by omega
      have hA : denseA p q E = E*(p + 3*q)*p := by simp [denseA, hpq, hp2q]
      have hB : denseB p q E = 2*E*(p + 3*q)*q := by simp [denseB, hpq, hp2q]
      rw [hA, hB]
      have hK0 : 0 ≤ E * (p + 3*q) := Int.mul_nonneg hE0 (by omega)
      have hK4 : 4 ≤ E * (p + 3*q) := by
        have hS4 : 4 ≤ p + 3*q := by omega
        have h := Int.mul_le_mul hE hS4 (by omega) (by omega)
        simpa using h
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have ha : E * (p + 3*q) * p = (E * (p + 3*q)) * p := rfl
        rw [ha]
        have h := Int.mul_le_mul hK4 (by omega : (1:Int) ≤ p) (by omega) (by omega)
        simpa using h
      · have h := Int.mul_le_mul hK4 (by omega : (1:Int) ≤ 2*q) (by omega) (by omega)
        have hb : 2 * E * (p + 3*q) * q = (E * (p + 3*q)) * (2*q) := by grind
        rw [hb]
        simpa using h
      · have h := Int.mul_le_mul_of_nonneg_left hp2 hK0
        have hEq1 : E * (p + 3*q) * (2*q) = 2 * E * (p + 3*q) * q := by grind
        rw [hEq1] at h
        exact h
      · have hq1p : q + 1 ≤ p := by omega
        have h2K0 : 0 ≤ 2 * E * (p + 3*q) := by
          apply Int.mul_nonneg
          · omega
          · omega
        have h := Int.mul_le_mul_of_nonneg_left hq1p h2K0
        have hleft : 2 * E * (p + 3*q) * (q + 1) =
            2 * E * (p + 3*q) * q + 2 * E * (p + 3*q) := by grind
        have hright : 2 * E * (p + 3*q) * p = 2 * (E * (p + 3*q) * p) := by grind
        rw [hleft, hright] at h
        have h2Kge2 : 2 ≤ 2 * (E * (p + 3*q)) := by omega
        have h2K' : 2 ≤ 2 * E * (p + 3*q) := by
          rw [show 2 * E * (p + 3 * q) = 2 * (E * (p + 3 * q)) by grind]
          exact h2Kge2
        omega
      · intro c cc hc hc1 hcc0 hcc1
        have hp0 : 0 ≤ p := by omega
        have hAstep : 2 * (E * (p + 3*q) * p) * q ≤ cc * q := by
          have h := Int.mul_le_mul_of_nonneg_right hcc0 hq0
          grind
        have hBstep : p * c ≤ p * (2 * E * (p + 3*q) * q + 1) :=
          Int.mul_le_mul_of_nonneg_left hc1 hp0
        have hlow0 : 2 * (E * (p + 3*q) * p) * q -
              p * (2 * E * (p + 3*q) * q + 1) ≤ cc * q - p * c :=
          Int.sub_le_sub hAstep hBstep
        have hlowEq : 2 * (E * (p + 3*q) * p) * q -
              p * (2 * E * (p + 3*q) * q + 1) = -p := by grind
        have hlow : -p ≤ cc * q - p * c := by omega
        have hC : cc * q ≤ (2 * (E * (p + 3*q) * p) + 2) * q :=
          Int.mul_le_mul_of_nonneg_right hcc1 hq0
        have hD : p * (2 * E * (p + 3*q) * q) ≤ p * c :=
          Int.mul_le_mul_of_nonneg_left hc hp0
        have hup0 : cc * q - p * c ≤
              (2 * (E * (p + 3*q) * p) + 2) * q - p * (2 * E * (p + 3*q) * q) :=
          Int.sub_le_sub hC hD
        have hupEq : (2 * (E * (p + 3*q) * p) + 2) * q -
              p * (2 * E * (p + 3*q) * q) = 2*q := by grind
        have hup : cc * q - p * c ≤ 2*q := by omega
        have hb1 : -(2*q) ≤ cc * q - p * c := by omega
        have habs : iabs (cc * q - p * c) ≤ 2*q := iabs_le_of_bounds hb1 hup
        have hstep1 : E * iabs (cc * q - p * c) ≤ E * (2*q) :=
          Int.mul_le_mul_of_nonneg_left habs hE0
        have hstep2 : E * (2*q) ≤ c * q := by
          have hEc : 2*E ≤ c := by
            have hprod1 : 1 ≤ (p + 3*q) * q := by
              have h := Int.mul_le_mul (a := (1:Int)) (b := (1:Int))
                (c := p + 3*q) (d := q) (by omega) (by omega) (by omega) (by omega)
              simpa using h
            have h2E0 : 0 ≤ 2*E := by omega
            have hle := Int.mul_le_mul_of_nonneg_left hprod1 h2E0
            rw [Int.mul_one] at hle
            have hEq : (2*E) * ((p + 3*q) * q) = 2 * E * (p + 3*q) * q := by grind
            rw [hEq] at hle
            omega
          have h := Int.mul_le_mul_of_nonneg_right hEc hq0
          have hEq : E * (2*q) = (2*E) * q := by grind
          rw [hEq]
          exact h
        omega

/-! ## 2. Exact finite verification of `ccs(C_4) = 2` -/

/-- Closed neighborhood in the 4-cycle `0-1-2-3-0`. -/
def c4N (v : Nat) : List Nat :=
  match v with
  | 0 => [0, 1, 3]
  | 1 => [1, 0, 2]
  | 2 => [2, 1, 3]
  | 3 => [3, 2, 0]
  | _ => []

def containsNat (x : Nat) (l : List Nat) : Bool :=
  l.any (fun y => y == x)

/-- Remove one occurrence of `x` (an attack removes at most one cop). -/
def eraseFirst (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y == x then ys else y :: eraseFirst x ys

/-- Can some cop in `C` move onto `r` on this cops' turn? -/
def c4CaptureNext (C : List Nat) (r : Nat) : Bool :=
  C.any (fun c => containsNat r (c4N c))

/-- Two cops start together at `s`, move to `{s, s+1}`, and win within two
cops' moves against every legal attacking-robber reply. -/
def c4TwoCopWinFrom (s : Nat) : Bool :=
  let C1 := [s, (s + 1) % 4]
  (List.range 4).all fun r0 =>
    if r0 == s then true
    else if containsNat r0 C1 then true
    else
      (c4N r0).all fun r' =>
        let C' := if containsNat r' C1 then eraseFirst r' C1 else C1
        c4CaptureNext C' r'

def c4Opp (x : Nat) : Nat := (x + 2) % 4

/-- With one cop at `s`, the robber starts at `opp(s)` and after every cop
move to `c1` moves to `opp(c1)`, maintaining graph distance two forever. -/
def c4OneCopEvadesFrom (s : Nat) : Bool :=
  let r0 := c4Opp s
  (c4N s).all fun c1 =>
    (c1 != r0) &&
      (c4N r0).any fun r1 =>
        (r1 == c4Opp c1) && (r1 != c1)

theorem c4_two_cops_all_starts :
    (List.range 4).all c4TwoCopWinFrom = true := by decide

theorem c4_one_cop_evades_all_starts :
    (List.range 4).all c4OneCopEvadesFrom = true := by decide

theorem c4_two_cops_from_zero : c4TwoCopWinFrom 0 = true := by decide

theorem c4_one_cop_evades_from_zero : c4OneCopEvadesFrom 0 = true := by decide

/-- Exact finite-game statement: two cops suffice from every starting vertex
(including `0`, in at most two moves), and one cop never suffices; hence
`ccs(C_4) = 2`. -/
theorem ccs_C4_eq_two :
    (List.range 4).all c4TwoCopWinFrom = true ∧
    (List.range 4).all c4OneCopEvadesFrom = true :=
  ⟨c4_two_cops_all_starts, c4_one_cop_evades_all_starts⟩

/-! ## 3. Bridge protection, stack survival, and guard arithmetic -/

/-- In any `C_4`-free simple graph, at most one neighbor `x != y` of `y`
can also be a neighbor of `r`: two distinct such vertices would form a
4-cycle `r-x1-y-x2-r`. Applied to the `C_4`-free block `G_a`, this is the
bridge-protection count `<= 1` used for `cc(G(a,b)) >= 2a`. -/
theorem bridge_protection_count_le_one
    (n : Nat) (adj : Nat → Nat → Bool)
    (hC4 : ∀ r y x1 x2 : Nat,
      r < n → y < n → x1 < n → x2 < n →
      r ≠ y → x1 ≠ x2 → x1 ≠ r → x2 ≠ r → x1 ≠ y → x2 ≠ y →
      adj r x1 = true → adj x1 y = true →
      adj r x2 = true → adj x2 y = true → False)
    (r y x1 x2 : Nat)
    (hr : r < n) (hy : y < n) (hx1 : x1 < n) (hx2 : x2 < n)
    (hry : r ≠ y)
    (hx1r : x1 ≠ r) (hx2r : x2 ≠ r)
    (hx1y : x1 ≠ y) (hx2y : x2 ≠ y)
    (hrx1 : adj r x1 = true) (hx1yA : adj x1 y = true)
    (hrx2 : adj r x2 = true) (hx2yA : adj x2 y = true) :
    x1 = x2 := by
  by_cases h : x1 = x2
  · exact h
  · exact False.elim (hC4 r y x1 x2 hr hy hx1 hx2 hry h hx1r hx2r hx1y hx2y
      hrx1 hx1yA hrx2 hx2yA)

/-- Stack-attack survival: from a stack of `k >= 2` cops, an attack removes
at most one cop, leaving `k - 1 >= 1` cop on the same vertex. -/
theorem stack_attack_survival (k : Nat) (hk : 2 ≤ k) : 1 ≤ k - 1 := by omega

/-- Guard count after sending `b+1` cops from a total of `2a+2` across the
bridge when `b <= 2a-1`: `2a - b + 1 >= 2` guards remain on `w`. -/
theorem bridge_guard_count_ge_two (a b : Int) (hb : b ≤ 2*a - 1) :
    2 ≤ 2*a - b + 1 := by omega

/-! ## 4. Abstract bridge-theorem assembly from the four cited results -/

/-- Numerical invariant record for a finite connected graph. -/
structure GraphData where
  c : Int
  cc : Int
  ccs : Int
  c4Free : Bool
  delta : Int
  gamma : Int

/-- Concrete inhabiting graph record (the 4-cycle). -/
def c4Data : GraphData :=
  { c := 2, cc := 2, ccs := 2, c4Free := false, delta := 2, gamma := 2 }

/-- Conditional assembly of the bridge family and the rational density
estimate. The four cited hypotheses are exactly `thm:main2`,
`prop:general-k`, `thm:strongprod`, and `thm:prodatk`; `hObvious` and
`hSpread` package `obs:obvious` and `lem:spread`. `hBridge` packages the
elementary bridge bounds proved in Sections 2(i)-(iii) of `PROOF.md`. -/
theorem abstract_density_assembly
    (prod : GraphData → GraphData → GraphData)
    (hMain2 : ∀ k : Int, 1 ≤ k → ∃ G : GraphData, G.c = k ∧ G.cc = 2 * k)
    (hGeneral : ∀ a : Int, 4 ≤ a → ∃ G : GraphData,
      G.c = a ∧ G.cc = 2 * a ∧ G.c4Free = true ∧
      2 * a ≤ G.delta ∧ 2 * a ≤ G.gamma)
    (hStrongProd : ∀ G H : GraphData, (prod G H).c = G.c + H.c - 1)
    (hProdatK : ∀ G H : GraphData, 2 ≤ H.c →
      (prod G H).cc ≤ (prod G H).ccs ∧
      (prod G H).ccs ≤ G.c + H.ccs - 1)
    (hObvious : ∀ G : GraphData, G.c ≤ G.cc)
    (hSpread : ∀ G : GraphData, G.ccs ≤ G.cc + 1)
    (hBridge : ∀ (a b : Int) (Ga Fb : GraphData),
      4 ≤ a → a ≤ b → b ≤ 2 * a - 1 →
      Ga.c = a → Ga.cc = 2 * a →
      Fb.c = b → Fb.cc = b → Fb.ccs ≤ b + 1 →
      ∃ Gab : GraphData,
        b ≤ Gab.c ∧ Gab.c ≤ b + 1 ∧
        2 * a ≤ Gab.cc ∧ Gab.cc ≤ 2 * a + 2)
    (p q E : Int) (hq : 1 ≤ q) (hqp : q ≤ p) (hp2 : p ≤ 2 * q) (hE : 1 ≤ E) :
    ∃ Gab : GraphData,
      denseB p q E ≤ Gab.c ∧ Gab.c ≤ denseB p q E + 1 ∧
      2 * denseA p q E ≤ Gab.cc ∧ Gab.cc ≤ 2 * denseA p q E + 2 ∧
      E * iabs (Gab.cc * q - p * Gab.c) ≤ Gab.c * q := by
  obtain ⟨ha4, hb4, hab, hb2a, hrat⟩ :=
    dense_witnesses p q E hq hqp hp2 hE
  obtain ⟨Ga, hGac, hGacc, _, _, _⟩ := hGeneral (denseA p q E) ha4
  have hb4_le : (4 : Int) ≤ denseB p q E := hb4
  obtain ⟨Gprev, hGprevc, _⟩ := hMain2 (denseB p q E - 1) (by omega)
  let F : GraphData := prod Gprev c4Data
  have hc4 : c4Data.c = 2 := rfl
  have hc4s : c4Data.ccs = 2 := rfl
  have hFc : F.c = denseB p q E := by
    dsimp [F]
    rw [hStrongProd, hGprevc, hc4]
    omega
  have hpc := hProdatK Gprev c4Data (by decide : 2 ≤ c4Data.c)
  have hFccs_le : F.ccs ≤ denseB p q E := by
    have h := hpc.2
    rw [hc4s, hGprevc] at h
    dsimp [F]
    omega
  have hFcc_le : F.cc ≤ denseB p q E := by
    have h := hpc.1
    dsimp [F] at h ⊢
    omega
  have hFcc_ge : denseB p q E ≤ F.cc := by
    have h := hObvious F
    rw [hFc] at h
    exact h
  have hFcc : F.cc = denseB p q E := Int.le_antisymm hFcc_le hFcc_ge
  have hFccs : F.ccs ≤ denseB p q E + 1 := by
    have h := hSpread F
    rw [hFcc] at h
    omega
  obtain ⟨Gab, hcb, hcub, hccb, hccub⟩ :=
    hBridge (denseA p q E) (denseB p q E) Ga F
      ha4 hab hb2a hGac hGacc hFc hFcc hFccs
  refine ⟨Gab, hcb, hcub, hccb, hccub, ?_⟩
  exact hrat Gab.c Gab.cc hcb hcub hccb hccub

end BrendleDenseRatios
