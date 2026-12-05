import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1
import Mathlib

/-!
# Height boxes from descent: the upper rank bound at analytic order at least two

The parent step asks, at analytic order `r ≥ 2`, for a height box with fewer than
`B ^ (r + 1)` rational points. This file proves the bridge from descent to that count and
leaves two arithmetic inputs.

* `descent_growth` (proved here, no finite generation assumed): if `E(ℚ)` is covered by
  fewer than `n ^ k` cosets of `n E(ℚ)` for some `n ≥ 2`, then for every `C` some box of
  logarithmic x-height at most `C * B ^ 2` holds fewer than `B ^ k` rational points.
  The proof builds a canonical height by Tate's limit from the approximate parallelogram
  law, shows it is a quadratic polynomial along every line, deduces the quasi triangle
  inequality `ĥ(x - y) ≤ (1 + 1/p) ĥ(x) + (1 + p) ĥ(y)`, and iterates the descent
  recursion `N(V) ≤ |R| * N(λ V)` around the fixed point of the affine height map.
* `not_indep_of_cover`, `cover_of_not_indep` (proved here): such a cover with `k = r + 1`
  exists for some prime `n` exactly when no `r + 1` rational points are independent.

The two hypotheses are the parity of the rank and a descent certificate with one unit of
slack. Each is implied by the rank equality and neither implies it alone.

Credits. The approximate parallelogram law and the box lemma come from the parent
reduction by @samuelkahessay. The finite-fibre argument for the x-coordinate is adapted
from the merged rational Mordell-Weil proof by @nijv (Michael Stoll and Mathlib
contributors, Apache-2.0). Finiteness of torsion is Mathlib's
`AddCommGroup.finite_torsion_of_descent'` (Michael Stoll).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1

open Filter Topology Module Height

/-- Sublevel counts of a Northcott function are monotone. -/
theorem ncard_mono {X : Type*} {g : X → ℝ} (hfin : ∀ U : ℝ, {x | g x ≤ U}.Finite) {U V : ℝ}
    (hUV : U ≤ V) : {x | g x ≤ U}.ncard ≤ {x | g x ≤ V}.ncard :=
  Set.ncard_le_ncard (fun _ hx => le_trans hx hUV) (hfin V)

section Canonical

variable {A : Type*} [AddCommGroup A]

/-- Tate's limit: a nonnegative function satisfying the approximate parallelogram law is
within a bounded distance of a nonnegative function satisfying the exact law. -/
theorem exists_canonical (h : A → ℝ) {c : ℝ} (hn : ∀ x, 0 ≤ h x)
    (hp : ∀ x y, |h (x + y) + h (x - y) - 2 * (h x + h y)| ≤ c) :
    ∃ g : A → ℝ, (∀ x, 0 ≤ g x) ∧ (∀ x y, g (x + y) + g (x - y) = 2 * (g x + g y)) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ x, |g x - h x| ≤ D := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hp 0 0)
  set d : ℝ := c + h 0 with hd
  have hd0 : 0 ≤ d := add_nonneg hc (hn 0)
  have dbl (x : A) : |h (2 • x) - 4 * h x| ≤ d := by
    have e := hp x x
    rw [sub_self, ← two_nsmul] at e
    have e2 := abs_le.mp e
    have h0 := hn 0
    rw [abs_le]
    constructor <;> linarith
  let a : A → ℕ → ℝ := fun x j => h (2 ^ j • x) / 4 ^ j
  have step (x : A) (j : ℕ) : dist (a x j) (a x (j + 1)) ≤ d / 4 * (1 / 4) ^ j := by
    have e := dbl (2 ^ j • x)
    rw [smul_smul, ← pow_succ'] at e
    have p4 : (0 : ℝ) < 4 ^ j := by positivity
    have key : a x j - a x (j + 1) =
        -(h (2 ^ (j + 1) • x) - 4 * h (2 ^ j • x)) / 4 ^ (j + 1) := by
      simp only [a]
      rw [pow_succ]
      field_simp
      ring
    rw [Real.dist_eq, key, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (j + 1))]
    rw [div_le_iff₀ (by positivity)]
    calc |h (2 ^ (j + 1) • x) - 4 * h (2 ^ j • x)| ≤ d := e
      _ = d / 4 * (1 / 4) ^ j * 4 ^ (j + 1) := by
        rw [pow_succ, one_div, inv_pow]
        field_simp
  have cau (x : A) : CauchySeq (a x) :=
    cauchySeq_of_le_geometric (1 / 4) (d / 4) (by norm_num) (step x)
  choose g hg using fun x => cauchySeq_tendsto_of_complete (cau x)
  refine ⟨g, fun x => ?_, fun x y => ?_, d / 3, by positivity, fun x => ?_⟩
  · exact ge_of_tendsto' (hg x) fun j => div_nonneg (hn _) (by positivity)
  · have lim : Tendsto (fun j => a (x + y) j + a (x - y) j - 2 * (a x j + a y j)) atTop
        (𝓝 (g (x + y) + g (x - y) - 2 * (g x + g y))) :=
      ((hg (x + y)).add (hg (x - y))).sub (((hg x).add (hg y)).const_mul 2)
    have small : Tendsto (fun j => a (x + y) j + a (x - y) j - 2 * (a x j + a y j)) atTop
        (𝓝 0) := by
      apply squeeze_zero_norm (a := fun j : ℕ => c * (1 / 4) ^ j)
      · intro j
        have e := hp (2 ^ j • x) (2 ^ j • y)
        rw [← smul_add, ← smul_sub] at e
        have p4 : (0 : ℝ) < 4 ^ j := by positivity
        have key : a (x + y) j + a (x - y) j - 2 * (a x j + a y j) =
            (h (2 ^ j • (x + y)) + h (2 ^ j • (x - y)) - 2 * (h (2 ^ j • x) + h (2 ^ j • y)))
              / 4 ^ j := by
          simp only [a]
          field_simp
        rw [Real.norm_eq_abs, key, abs_div, abs_of_pos p4, div_le_iff₀ p4]
        calc _ ≤ c := e
          _ = c * (1 / 4) ^ j * 4 ^ j := by
            rw [one_div, inv_pow]
            field_simp
      · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 : ℝ) / 4 < 1)).const_mul c
        simpa using this
    have := tendsto_nhds_unique lim small
    linarith
  · have e := dist_le_of_le_geometric_of_tendsto₀ (1 / 4) (d / 4) (by norm_num) (step x) (hg x)
    have a0 : a x 0 = h x := by simp [a]
    rw [a0, Real.dist_eq] at e
    rw [abs_sub_comm]
    calc |h x - g x| ≤ d / 4 / (1 - 1 / 4) := e
      _ = d / 3 := by ring

theorem canonical_zero {g : A → ℝ}
    (hq : ∀ x y, g (x + y) + g (x - y) = 2 * (g x + g y)) : g 0 = 0 := by
  have := hq 0 0
  simp at this
  linarith

/-- Along a line the canonical height is a quadratic polynomial. -/
theorem canonical_line {g : A → ℝ}
    (hq : ∀ x y, g (x + y) + g (x - y) = 2 * (g x + g y)) (x y : A) (t : ℕ) :
    g (x + t • y) = g x + t * (g (x + y) - g x - g y) + (t : ℝ) ^ 2 * g y := by
  induction t using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more t ih0 ih1 =>
    have e := hq (x + (t + 1) • y) y
    have e1 : x + (t + 1) • y + y = x + (t + 1 + 1) • y := by
      rw [add_assoc, ← succ_nsmul]
    have e2 : x + (t + 1) • y - y = x + t • y := by
      rw [succ_nsmul]; abel
    rw [e1, e2, ih0, ih1] at e
    push_cast at e ⊢
    linarith

theorem canonical_nsmul {g : A → ℝ}
    (hq : ∀ x y, g (x + y) + g (x - y) = 2 * (g x + g y)) (y : A) (t : ℕ) :
    g (t • y) = (t : ℝ) ^ 2 * g y := by
  have := canonical_line hq 0 y t
  simp only [zero_add, canonical_zero hq] at this
  linarith

/-- A quasi triangle inequality with an arbitrarily small loss on the first argument. -/
theorem canonical_sub_le {g : A → ℝ}
    (hq : ∀ x y, g (x + y) + g (x - y) = 2 * (g x + g y)) (hn : ∀ x, 0 ≤ g x)
    (x y : A) {p : ℕ} (hp : 0 < p) :
    g (x - y) ≤ (1 + 1 / (p : ℝ)) * g x + (1 + (p : ℝ)) * g y := by
  have e := canonical_line hq x y p
  have pos := hn (x + p • y)
  have par := hq x y
  have pp : (0 : ℝ) < p := by exact_mod_cast hp
  set b := g (x + y) - g x - g y with hb
  have hb' : -b ≤ g x / p + p * g y := by
    rw [e] at pos
    have : 0 ≤ g x / p + b + p * g y := by
      have h2 : g x / p + b + p * g y = (g x + p * b + (p : ℝ) ^ 2 * g y) / p := by
        field_simp
      rw [h2]
      exact div_nonneg pos pp.le
    linarith
  have : g (x - y) = g x - b + g y := by rw [hb]; linarith
  rw [this]
  have : (1 + 1 / (p : ℝ)) * g x = g x + g x / p := by ring
  rw [this]
  linarith

/-- One descent step: a point is a representative plus `n` times a point whose canonical
height is smaller by the factor `(1 + 1/p) / n ^ 2`, up to an additive constant. -/
theorem descent_point {g : A → ℝ}
    (hq : ∀ x y, g (x + y) + g (x - y) = 2 * (g x + g y)) (hn : ∀ x, 0 ≤ g x)
    {n p : ℕ} (hp : 0 < p) (R : Finset A)
    (hR : ∀ P : A, ∃ Q ∈ R, ∃ S : A, P = Q + n • S) {M : ℝ} (hM : ∀ Q ∈ R, g Q ≤ M)
    (hn0 : 0 < n) (P : A) :
    ∃ Q ∈ R, ∃ S : A, P = Q + n • S ∧
      g S ≤ (1 + 1 / (p : ℝ)) / (n : ℝ) ^ 2 * g P + (1 + (p : ℝ)) * M / (n : ℝ) ^ 2 := by
  obtain ⟨Q, hQ, S, rfl⟩ := hR P
  refine ⟨Q, hQ, S, rfl, ?_⟩
  have e1 := canonical_nsmul hq S n
  have e2 := canonical_sub_le hq hn (Q + n • S) Q hp
  rw [add_sub_cancel_left, e1] at e2
  have n2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have pp : (0 : ℝ) ≤ 1 + (p : ℝ) := by positivity
  have e3 : (1 + (p : ℝ)) * g Q ≤ (1 + (p : ℝ)) * M := mul_le_mul_of_nonneg_left (hM Q hQ) pp
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ n2]
  linarith

/-- The counting form of one descent step, centred at the fixed point `Ks` of the affine map. -/
theorem count_step {g : A → ℝ} (hfin : ∀ U : ℝ, {x | g x ≤ U}.Finite)
    {n : ℕ} (R : Finset A) {lam K Ks : ℝ} (hlam : 0 ≤ lam) (hKs : lam * Ks + K = Ks)
    (hstep : ∀ P : A, ∃ Q ∈ R, ∃ S : A, P = Q + n • S ∧ g S ≤ lam * g P + K) (V : ℝ) :
    {x | g x ≤ V + Ks}.ncard ≤ R.card * {x | g x ≤ lam * V + Ks}.ncard := by
  have sub : {x | g x ≤ V + Ks} ⊆
      (fun q : A × A => q.1 + n • q.2) '' ((R : Set A) ×ˢ {x | g x ≤ lam * V + Ks}) := by
    intro P hP
    obtain ⟨Q, hQ, S, rfl, hS⟩ := hstep P
    refine ⟨(Q, S), ⟨hQ, ?_⟩, rfl⟩
    have hP' : g (Q + n • S) ≤ V + Ks := hP
    have : lam * g (Q + n • S) ≤ lam * (V + Ks) := mul_le_mul_of_nonneg_left hP' hlam
    show g S ≤ lam * V + Ks
    linarith
  have fin : ((R : Set A) ×ˢ {x | g x ≤ lam * V + Ks}).Finite :=
    R.finite_toSet.prod (hfin _)
  calc {x | g x ≤ V + Ks}.ncard
      ≤ ((fun q : A × A => q.1 + n • q.2) ''
          ((R : Set A) ×ˢ {x | g x ≤ lam * V + Ks})).ncard :=
        Set.ncard_le_ncard sub (fin.image _)
    _ ≤ ((R : Set A) ×ˢ {x | g x ≤ lam * V + Ks}).ncard := Set.ncard_image_le fin
    _ = R.card * {x | g x ≤ lam * V + Ks}.ncard := by
        rw [Set.ncard_prod, Set.ncard_coe_finset]

theorem count_iter {g : A → ℝ} (hfin : ∀ U : ℝ, {x | g x ≤ U}.Finite)
    {n : ℕ} (R : Finset A) {lam K Ks : ℝ} (hlam : 0 ≤ lam) (hKs : lam * Ks + K = Ks)
    (hstep : ∀ P : A, ∃ Q ∈ R, ∃ S : A, P = Q + n • S ∧ g S ≤ lam * g P + K) (i : ℕ) :
    ∀ V : ℝ, {x | g x ≤ V + Ks}.ncard ≤ R.card ^ i * {x | g x ≤ lam ^ i * V + Ks}.ncard := by
  induction i with
  | zero => intro V; simp
  | succ i ih =>
    intro V
    have e1 := count_step hfin R hlam hKs hstep V
    have e2 := ih (lam * V)
    have e3 : lam ^ i * (lam * V) = lam ^ (i + 1) * V := by ring
    rw [e3] at e2
    calc {x | g x ≤ V + Ks}.ncard ≤ R.card * {x | g x ≤ lam * V + Ks}.ncard := e1
      _ ≤ R.card * (R.card ^ i * {x | g x ≤ lam ^ (i + 1) * V + Ks}.ncard) :=
        Nat.mul_le_mul_left _ e2
      _ = R.card ^ (i + 1) * {x | g x ≤ lam ^ (i + 1) * V + Ks}.ncard := by
        rw [pow_succ]
        ring

/-- The macro step: `p` descent steps scale the height exactly by `ν ^ 2`, with no loss. -/
theorem count_macro {g : A → ℝ} (hfin : ∀ U : ℝ, {x | g x ≤ U}.Finite)
    {n : ℕ} (R : Finset A) {lam K Ks : ℝ} (hlam : 0 ≤ lam) (hKs : lam * Ks + K = Ks)
    (hstep : ∀ P : A, ∃ Q ∈ R, ∃ S : A, P = Q + n • S ∧ g S ≤ lam * g P + K)
    {p ν : ℕ} (hν : 0 < ν) (hlp : lam ^ p ≤ 1 / (ν : ℝ) ^ 2) (j : ℕ) :
    ∀ V : ℝ, 0 ≤ V → {x | g x ≤ V + Ks}.ncard ≤
      (R.card ^ p) ^ j * {x | g x ≤ V / (ν : ℝ) ^ (2 * j) + Ks}.ncard := by
  have νpos : (0 : ℝ) < (ν : ℝ) ^ 2 := by positivity
  induction j with
  | zero => intro V _; simp
  | succ j ih =>
    intro V hV
    have e1 := count_iter hfin R hlam hKs hstep p V
    have le1 : lam ^ p * V + Ks ≤ V / (ν : ℝ) ^ 2 + Ks := by
      have : lam ^ p * V ≤ 1 / (ν : ℝ) ^ 2 * V := mul_le_mul_of_nonneg_right hlp hV
      have e : 1 / (ν : ℝ) ^ 2 * V = V / (ν : ℝ) ^ 2 := by ring
      linarith
    have e2 := ncard_mono hfin le1
    have e3 := ih (V / (ν : ℝ) ^ 2) (div_nonneg hV νpos.le)
    have e4 : V / (ν : ℝ) ^ 2 / (ν : ℝ) ^ (2 * j) = V / (ν : ℝ) ^ (2 * (j + 1)) := by
      rw [div_div, ← pow_add]
      congr 2
      ring
    rw [e4] at e3
    calc {x | g x ≤ V + Ks}.ncard
        ≤ R.card ^ p * {x | g x ≤ lam ^ p * V + Ks}.ncard := e1
      _ ≤ R.card ^ p * {x | g x ≤ V / (ν : ℝ) ^ 2 + Ks}.ncard := Nat.mul_le_mul_left _ e2
      _ ≤ R.card ^ p * ((R.card ^ p) ^ j *
            {x | g x ≤ V / (ν : ℝ) ^ (2 * (j + 1)) + Ks}.ncard) := Nat.mul_le_mul_left _ e3
      _ = (R.card ^ p) ^ (j + 1) * {x | g x ≤ V / (ν : ℝ) ^ (2 * (j + 1)) + Ks}.ncard := by
        rw [pow_succ (R.card ^ p) j]
        ring

end Canonical

/-- Elementary choice of the number of steps: `p` with `m ^ p < (n ^ (p - 1)) ^ k`. -/
theorem exists_params {m n k : ℕ} (hm : 0 < m) (hmk : m < n ^ k) :
    ∃ p : ℕ, 0 < p ∧ m ^ p < (n ^ (p - 1)) ^ k := by
  have mpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hmk' : (m : ℝ) < (n : ℝ) ^ k := by exact_mod_cast hmk
  have hnk : (0 : ℝ) < (n : ℝ) ^ k := by linarith
  have hx : (1 : ℝ) < (n : ℝ) ^ k / m := by
    rw [one_lt_div mpos]
    exact hmk'
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt ((n : ℝ) ^ k) hx
  have p0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with rfl | h
    · simp only [pow_zero] at hp
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    · exact h
  refine ⟨p, p0, ?_⟩
  rw [div_pow, lt_div_iff₀ (by positivity)] at hp
  have key : (m : ℝ) ^ p * (n : ℝ) ^ k < ((n : ℝ) ^ (p - 1)) ^ k * (n : ℝ) ^ k := by
    have e : ((n : ℝ) ^ (p - 1)) ^ k * (n : ℝ) ^ k = ((n : ℝ) ^ k) ^ p := by
      rw [← pow_mul, ← pow_add, ← pow_mul]
      congr 1
      have : p - 1 + 1 = p := Nat.sub_add_cancel p0
      calc (p - 1) * k + k = (p - 1 + 1) * k := by ring
        _ = k * p := by rw [this]; ring
    rw [e]
    linarith [mul_comm ((n : ℝ) ^ k) ((m : ℝ) ^ p)]
  have := lt_of_mul_lt_mul_right key hnk.le
  exact_mod_cast this

/-- `(1 + 1/p) ^ p ≤ n ^ 2` once `n ≥ 2`. -/
theorem one_add_inv_pow_le {n p : ℕ} (hn2 : 2 ≤ n) (hp : 0 < p) :
    (1 + 1 / (p : ℝ)) ^ p ≤ (n : ℝ) ^ 2 := by
  have pp : (0 : ℝ) < p := by exact_mod_cast hp
  have e1 : 1 + 1 / (p : ℝ) ≤ Real.exp (1 / (p : ℝ)) := by
    have := Real.add_one_le_exp (1 / (p : ℝ))
    linarith
  have e2 : (1 + 1 / (p : ℝ)) ^ p ≤ Real.exp (1 / (p : ℝ)) ^ p :=
    pow_le_pow_left₀ (by positivity) e1 p
  have e3 : Real.exp (1 / (p : ℝ)) ^ p = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  have e4 : Real.exp 1 < 4 := by
    have := Real.exp_one_lt_d9
    linarith
  have e5 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    nlinarith
  linarith

/-- **Descent-growth lemma**, abstract form. A nonnegative Northcott height with the
approximate parallelogram law, together with a finite cover of `A / nA` by fewer than
`n ^ k` cosets, leaves fewer than `B ^ k` points in some height box of radius `C * B ^ 2`. -/
theorem growth {A : Type*} [AddCommGroup A] (h : A → ℝ) {c : ℝ}
    (hn : ∀ x, 0 ≤ h x)
    (hp : ∀ x y, |h (x + y) + h (x - y) - 2 * (h x + h y)| ≤ c)
    (hfin : ∀ T : ℝ, {x | h x ≤ T}.Finite)
    {n k : ℕ} (hn2 : 2 ≤ n) (R : Finset A)
    (hR : ∀ P : A, ∃ Q ∈ R, ∃ S : A, P = Q + n • S) (hcard : R.card < n ^ k)
    (C : ℝ) (hC : 0 < C) :
    ∃ B : ℕ, 0 < B ∧ ∀ S : Finset A, (∀ P ∈ S, h P ≤ C * (B : ℝ) ^ 2) → S.card < B ^ k := by
  obtain ⟨g, g0, gq, D, hD0, hD⟩ := exists_canonical h hn hp
  have gfin : ∀ U : ℝ, {x | g x ≤ U}.Finite := fun U =>
    (hfin (U + D)).subset fun x hx => by
      have e := (abs_le.mp (hD x)).1
      have hx' : g x ≤ U := hx
      show h x ≤ U + D
      linarith
  have hm : 0 < R.card := by
    obtain ⟨Q, hQ, -⟩ := hR 0
    exact Finset.card_pos.mpr ⟨Q, hQ⟩
  obtain ⟨p, p0, hpk⟩ := exists_params hm hcard
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ Q ∈ R, g Q ≤ M :=
    ⟨∑ Q ∈ R, g Q, Finset.sum_nonneg fun Q _ => g0 Q,
      fun Q hQ => Finset.single_le_sum (fun Q _ => g0 Q) hQ⟩
  have n0 : 0 < n := by omega
  have nR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have n2pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have pR : (1 : ℝ) ≤ p := by exact_mod_cast p0
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = (1 + 1 / (p : ℝ)) / (n : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (1 + (p : ℝ)) * M / (n : ℝ) ^ 2 := ⟨_, rfl⟩
  have lam0 : 0 ≤ lam := by rw [hlam]; positivity
  have lam_half : lam ≤ 1 / 2 := by
    rw [hlam, div_le_iff₀ n2pos]
    have : 1 / (p : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact pR
    nlinarith
  have K0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨Ks, hKs⟩ : ∃ Ks : ℝ, Ks = K / (1 - lam) := ⟨_, rfl⟩
  have hfix : lam * Ks + K = Ks := by
    rw [hKs]
    field_simp [show (1 - lam) ≠ 0 by linarith]
    ring
  have hstep : ∀ P : A, ∃ Q ∈ R, ∃ S : A, P = Q + n • S ∧ g S ≤ lam * g P + K := by
    intro P
    rw [hlam, hK]
    exact descent_point gq g0 p0 R hR hM n0 P
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ, ν = n ^ (p - 1) := ⟨_, rfl⟩
  have ν0 : 0 < ν := by rw [hν]; positivity
  have hlp : lam ^ p ≤ 1 / (ν : ℝ) ^ 2 := by
    rw [hlam, div_pow, hν]
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have e := one_add_inv_pow_le hn2 p0
    have e2 : ((n : ℝ) ^ 2) ^ p = (n : ℝ) ^ 2 * ((n : ℝ) ^ (p - 1)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      omega
    rw [e2]
    exact mul_le_mul_of_nonneg_right e (by positivity)
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, N0 = {x | g x ≤ C + D + Ks}.ncard := ⟨_, rfl⟩
  have Mpos : 0 < R.card ^ p := by positivity
  rw [← hν] at hpk
  have hx : (1 : ℝ) < ((ν ^ k : ℕ) : ℝ) / ((R.card ^ p : ℕ) : ℝ) := by
    rw [one_lt_div (by exact_mod_cast Mpos)]
    exact_mod_cast hpk
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (N0 : ℝ) hx
  refine ⟨ν ^ j, by positivity, fun S hS => ?_⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = C * (ν : ℝ) ^ (2 * j) + D := ⟨_, rfl⟩
  have V0 : 0 ≤ V := by rw [hV]; positivity
  have sub : (S : Set A) ⊆ {x | g x ≤ V + Ks} := by
    intro P hP
    have e1 := hS P hP
    have e2 := (abs_le.mp (hD P)).2
    have e3 : C * ((ν ^ j : ℕ) : ℝ) ^ 2 = C * (ν : ℝ) ^ (2 * j) := by
      push_cast
      rw [← pow_mul, mul_comm j 2]
    have Ks0 : 0 ≤ Ks := by rw [hKs]; exact div_nonneg K0 (by linarith)
    show g P ≤ V + Ks
    rw [hV]
    linarith
  have c1 : S.card ≤ {x | g x ≤ V + Ks}.ncard := by
    rw [← Set.ncard_coe_finset S]
    exact Set.ncard_le_ncard sub (gfin _)
  have c2 := count_macro gfin R lam0 hfix hstep ν0 hlp j V V0
  have c3 : {x | g x ≤ V / (ν : ℝ) ^ (2 * j) + Ks}.ncard ≤ N0 := by
    rw [hN0]
    apply ncard_mono gfin
    have νj : (0 : ℝ) < (ν : ℝ) ^ (2 * j) := by positivity
    have e1 : V / (ν : ℝ) ^ (2 * j) = C + D / (ν : ℝ) ^ (2 * j) := by
      rw [hV, add_div, mul_div_assoc, div_self νj.ne', mul_one]
    have e2 : D / (ν : ℝ) ^ (2 * j) ≤ D :=
      div_le_self hD0 (one_le_pow₀ (by exact_mod_cast ν0))
    linarith
  have c4 : S.card ≤ (R.card ^ p) ^ j * N0 := c1.trans (c2.trans (Nat.mul_le_mul_left _ c3))
  have c5 : (R.card ^ p) ^ j * N0 < (ν ^ k) ^ j := by
    rw [div_pow, lt_div_iff₀ (by positivity)] at hj
    have : (((R.card ^ p) ^ j * N0 : ℕ) : ℝ) < (((ν ^ k) ^ j : ℕ) : ℝ) := by
      push_cast
      push_cast at hj
      linarith [mul_comm ((N0 : ℝ)) (((R.card : ℝ) ^ p) ^ j)]
    exact_mod_cast this
  calc S.card ≤ (R.card ^ p) ^ j * N0 := c4
    _ < (ν ^ k) ^ j := c5
    _ = (ν ^ j) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]

/-- In an abelian group with finite torsion and no `r + 1` independent elements, some prime
`p` has at most `p ^ r` classes modulo `p`, hence a cover by fewer than `p ^ (r + 1)` cosets. -/
theorem exists_cover_of_not_indep {A : Type*} [AddCommGroup A]
    (hfin : Finite (AddCommGroup.torsion A)) {r : ℕ}
    (hr : ¬ ∃ v : Fin (r + 1) → A, LinearIndependent ℤ v) :
    ∃ p : ℕ, 2 ≤ p ∧ ∃ R : Finset A,
      (∀ P : A, ∃ Q ∈ R, ∃ S : A, P = Q + p • S) ∧ R.card < p ^ (r + 1) := by
  classical
  obtain ⟨p, hpt, hp⟩ := Nat.exists_infinite_primes (Nat.card (AddCommGroup.torsion A) + 1)
  have fact : Fact p.Prime := ⟨hp⟩
  have tor : ∀ y : A, p • y = 0 → y = 0 := by
    intro y hy
    have hfo : IsOfFinAddOrder y := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p, hp.pos, hy⟩
    have hd : addOrderOf y ∣ p := addOrderOf_dvd_of_nsmul_eq_zero hy
    rcases (Nat.dvd_prime hp).mp hd with h1 | h1
    · exact AddMonoid.addOrderOf_eq_one_iff.mp h1
    · exfalso
      have e : addOrderOf (⟨y, hfo⟩ : AddCommGroup.torsion A) = p := by
        rw [← h1]
        exact (AddSubgroup.addOrderOf_coe (⟨y, hfo⟩ : AddCommGroup.torsion A)).symm
      have dv := addOrderOf_dvd_natCard (⟨y, hfo⟩ : AddCommGroup.torsion A)
      rw [e] at dv
      have := Nat.le_of_dvd Nat.card_pos dv
      omega
  have noind : ¬ ∃ w : Fin (r + 1) → ModN A p, LinearIndependent (ZMod p) w := by
    rintro ⟨w, hw⟩
    choose x hx using fun i =>
      (LinearMap.range (LinearMap.lsmul ℤ A p)).mkQ_surjective (w i)
    have desc : ∀ N : ℕ, ∀ c : Fin (r + 1) → ℤ, ∑ i, c i • x i = 0 →
        ∀ i, (c i).natAbs = N → c i = 0 := by
      intro N
      induction N using Nat.strong_induction_on with
      | h N ih =>
        intro c hc i hN
        by_contra ne
        have dv : ∀ j, (p : ℤ) ∣ c j := by
          have e := congrArg (LinearMap.range (LinearMap.lsmul ℤ A p)).mkQ hc
          simp only [map_sum, map_zsmul, map_zero, hx] at e
          have e' : ∑ j, ((c j : ℤ) : ZMod p) • w j = 0 := by
            simpa [Int.cast_smul_eq_zsmul] using e
          intro j
          have := Fintype.linearIndependent_iff.mp hw _ e' j
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd (c j) p).mp this
        choose b hb using dv
        have rel : ∑ j, b j • x j = 0 := by
          apply tor
          rw [Finset.smul_sum]
          have : ∀ j, p • b j • x j = c j • x j := by
            intro j
            rw [hb j, mul_smul, natCast_zsmul]
          simpa [this] using hc
        have hpos : 0 < (b i).natAbs :=
          Int.natAbs_pos.mpr fun z => ne (by rw [hb i, z, mul_zero])
        have hlt : (b i).natAbs < N := by
          have he := congrArg Int.natAbs (hb i)
          rw [Int.natAbs_mul, Int.natAbs_natCast, hN] at he
          have := hp.two_le
          nlinarith
        exact ne (by rw [hb i, ih _ hlt b rel i rfl, mul_zero])
    obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.mp (fun h => hr ⟨x, h⟩)
    exact hi (desc _ c hc i rfl)
  have rk : Module.rank (ZMod p) (ModN A p) ≤ (r : Cardinal) := by
    by_contra! h
    have : ((r + 1 : ℕ) : Cardinal) ≤ Module.rank (ZMod p) (ModN A p) := by
      simpa using h
    exact noind (natCast_le_rank_iff.mp this)
  have modfin : Module.Finite (ZMod p) (ModN A p) :=
    Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt rk (Cardinal.natCast_lt_aleph0))
  have setfin : Finite (ModN A p) := Module.finite_of_finite (ZMod p)
  have card : Nat.card (ModN A p) ≤ p ^ r := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    exact Nat.pow_le_pow_right hp.pos (Module.finrank_le_of_rank_le rk)
  have fint : Fintype (ModN A p) := Fintype.ofFinite _
  refine ⟨p, hp.two_le, (Finset.univ : Finset (ModN A p)).image Quotient.out, ?_, ?_⟩
  · intro P
    refine ⟨Quotient.out ((LinearMap.range (LinearMap.lsmul ℤ A p)).mkQ P),
      Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have e : (LinearMap.range (LinearMap.lsmul ℤ A p)).mkQ
        (Quotient.out ((LinearMap.range (LinearMap.lsmul ℤ A p)).mkQ P)) =
        (LinearMap.range (LinearMap.lsmul ℤ A p)).mkQ P := Quotient.out_eq _
    have e2 : P - Quotient.out ((LinearMap.range (LinearMap.lsmul ℤ A p)).mkQ P) ∈
        LinearMap.range (LinearMap.lsmul ℤ A p) := by
      rw [← Submodule.Quotient.eq]
      exact e.symm
    obtain ⟨S, hS⟩ := e2
    refine ⟨S, ?_⟩
    rw [LinearMap.lsmul_apply, natCast_zsmul] at hS
    rw [hS]
    abel
  · calc ((Finset.univ : Finset (ModN A p)).image Quotient.out).card
        ≤ Fintype.card (ModN A p) := Finset.card_image_le
      _ = Nat.card (ModN A p) := Nat.card_eq_fintype_card.symm
      _ ≤ p ^ r := card
      _ < p ^ (r + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self r)

section Rational

variable {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}

theorem finite_preimage_xRep (x : F) : {P : W.Point | P.xRep = ![x, 1]}.Finite := by
  rcases Set.eq_empty_or_nonempty {P : W.Point | P.xRep = ![x, 1]} with h | h
  · exact h ▸ Set.finite_empty
  obtain ⟨Q, hQ⟩ := h
  have hQ' : Q.xRep = ![x, 1] := hQ
  have sub : {P : W.Point | P.xRep = ![x, 1]} ⊆ {Q, -Q} := by
    intro P hP
    have hP' : P.xRep = ![x, 1] := hP
    have e : P.xRep = Q.xRep := hP'.trans hQ'.symm
    rcases WeierstrassCurve.Affine.Point.xRep_eq_xRep_iff.mp e with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
  exact (Set.toFinite {Q, -Q}).subset sub

theorem finite_preimage_xRep0 (x : F) : {P : W.Point | P.xRep 0 = x}.Finite := by
  have sub : {P : W.Point | P.xRep 0 = x} ⊆ {P | P.xRep = ![x, 1]} ∪ {0} := by
    intro P hP
    match P with
    | 0 => simp
    | .some x' y h => simp_all [WeierstrassCurve.Affine.Point.xRep_some]
  exact ((finite_preimage_xRep x).union (Set.finite_singleton 0)).subset sub

variable [AdmissibleAbsValues F]

theorem logHeight_xRep (P : W.Point) : logHeight P.xRep = logHeight₁ (P.xRep 0) := by
  match P with
  | 0 => simp [WeierstrassCurve.Affine.Point.xRep]
  | .some .. => simpa using (logHeight₁_eq_logHeight _).symm

/-- Northcott for the naive height of the x-coordinate. -/
theorem finite_logHeight_le (north : Northcott (logHeight₁ (K := F))) (B : ℝ) :
    {P : W.Point | logHeight P.xRep ≤ B}.Finite := by
  have e : {P : W.Point | logHeight P.xRep ≤ B} =
      (fun P : W.Point => P.xRep 0) ⁻¹' {x : F | logHeight₁ x ≤ B} := by
    ext P
    simp [logHeight_xRep]
  rw [e]
  exact (Northcott.finite_le (h := logHeight₁ (K := F)) B).preimage'
    fun x _ => finite_preimage_xRep0 x

end Rational

/-- **Descent-growth lemma** on rational points. A cover of `E(ℚ)` by fewer than `n ^ k`
cosets of `n E(ℚ)` leaves fewer than `B ^ k` rational points in some box of logarithmic
x-height at most `C * B ^ 2`, for every `C`. No finite generation is assumed. -/
theorem descent_growth (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] {n k : ℕ} (hn2 : 2 ≤ n)
    (R : Finset E.Point) (hR : ∀ P : E.Point, ∃ Q ∈ R, ∃ S : E.Point, P = Q + n • S)
    (hcard : R.card < n ^ k) (C : ℝ) (hC : 0 < C) :
    ∃ B : ℕ, 0 < B ∧ ∀ S : Finset E.Point,
      (∀ P ∈ S, Height.logHeight P.xRep ≤ C * (B : ℝ) ^ 2) → S.card < B ^ k := by
  obtain ⟨c, hc⟩ := WeierstrassCurve.Affine.approx_parallelogram_law E
  exact growth (fun P : E.Point => Height.logHeight P.xRep)
    (fun P => Height.logHeight_nonneg P.xRep) hc
    (fun T => finite_logHeight_le inferInstance T) hn2 R hR hcard C hC

/-- A cover by fewer than `n ^ k` cosets excludes `k` independent rational points. -/
theorem not_indep_of_cover (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] {n k : ℕ}
    (hn2 : 2 ≤ n) (R : Finset E.Point)
    (hR : ∀ P : E.Point, ∃ Q ∈ R, ∃ S : E.Point, P = Q + n • S) (hcard : R.card < n ^ k) :
    ¬ ∃ v : Fin k → E.Point, LinearIndependent ℤ v := by
  rintro ⟨v, hv⟩
  obtain ⟨c, hc⟩ := WeierstrassCurve.Affine.approx_parallelogram_law E
  have par (P Q : E.Point) : Height.logHeight (P + Q).xRep + Height.logHeight (P - Q).xRep ≤
      2 * (Height.logHeight P.xRep + Height.logHeight Q.xRep) + c := by
    have e := (abs_le.mp (hc P Q)).2
    linarith
  obtain ⟨C, hC, box⟩ :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1.independent_boxes
      (fun P : E.Point => Height.logHeight P.xRep) par v hv
      (fun P => Height.logHeight_nonneg P.xRep)
  obtain ⟨B, hB, bound⟩ := descent_growth E hn2 R hR hcard C hC
  obtain ⟨S, size, hS⟩ := box B hB
  exact (bound S hS).ne size

/-- Conversely, if no `r + 1` rational points are independent, some prime `p` admits a cover
by fewer than `p ^ (r + 1)` cosets of `p E(ℚ)`. -/
theorem cover_of_not_indep (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] {r : ℕ}
    (hr : ¬ ∃ v : Fin (r + 1) → E.Point, LinearIndependent ℤ v) :
    ∃ p : ℕ, 2 ≤ p ∧ ∃ R : Finset E.Point,
      (∀ P : E.Point, ∃ Q ∈ R, ∃ S : E.Point, P = Q + p • S) ∧ R.card < p ^ (r + 1) := by
  obtain ⟨c, hc⟩ := WeierstrassCurve.Affine.approx_parallelogram_law E
  have north : Northcott (fun P : E.Point => Height.logHeight P.xRep) :=
    ⟨fun B => finite_logHeight_le inferInstance B⟩
  have tors : Finite (AddCommGroup.torsion E.Point) :=
    AddCommGroup.finite_torsion_of_descent' (h := fun P : E.Point => Height.logHeight P.xRep) hc
  exact exists_cover_of_not_indep tors hr

/-- Parity of the rank at analytic order at least two: the rank and the order of vanishing
have the same parity. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 2 ≤ r → meromorphicOrderAt L 1 = r →
    Module.finrank ℤ E.Point % 2 = r % 2

/-- A descent certificate with one unit of slack: for some `n ≥ 2`, the rational points are
covered by fewer than `n ^ (r + 2)` cosets of `n E(ℚ)`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 2 ≤ r → meromorphicOrderAt L 1 = r →
    ∃ n : ℕ, 2 ≤ n ∧ ∃ R : Finset E.Point,
      (∀ P : E.Point, ∃ Q ∈ R, ∃ S : E.Point, P = Q + n • S) ∧ R.card < n ^ (r + 2)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1.H2 := by
  intro parity slack E _ L r hL hr order C hC
  obtain ⟨n, hn2, R, hR, hcard⟩ := slack E L r hL hr order
  have no2 := not_indep_of_cover E hn2 R hR hcard
  have par := parity E L r hL hr order
  have no1 : ¬ ∃ v : Fin (r + 1) → E.Point, LinearIndependent ℤ v := by
    rintro ⟨v, hv⟩
    have lo : ((r + 1 : ℕ) : Cardinal) ≤ Module.rank ℤ E.Point :=
      natCast_le_rank_iff.mpr ⟨v, hv⟩
    have hi : Module.rank ℤ E.Point < ((r + 2 : ℕ) : Cardinal) := by
      by_contra! h
      exact no2 (natCast_le_rank_iff.mp h)
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp (hi.trans (Cardinal.natCast_lt_aleph0))
    rw [hm] at lo hi
    have lo' : r + 1 ≤ m := by exact_mod_cast lo
    have hi' : m < r + 2 := by exact_mod_cast hi
    have fr : Module.finrank ℤ E.Point = m := by simp [Module.finrank, hm]
    rw [fr] at par
    omega
  obtain ⟨p, hp2, R', hR', hcard'⟩ := cover_of_not_indep E no1
  exact descent_growth E hp2 R' hR' hcard' C hC

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1
