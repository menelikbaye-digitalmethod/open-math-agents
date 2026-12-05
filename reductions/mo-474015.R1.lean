import OMAStatements.S_mo_474015
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.R_mo_474015_R1

open Polynomial

/-!
# Reduction of `mo-474015` (Small Cube Roots of 2 Modulo Primes)

We prove a structural and analytic-density reduction (`H1 → H2 → main`) of MO 474015:
1. **Exact Splitting Criterion (`splits_X_cube_sub_two_iff`):** For every prime `p > 3`,
   `((X : Polynomial (ZMod p)) ^ 3 - C 2).Splits ↔ p % 3 = 1 ∧ ∃ a : ZMod p, a ^ 3 = 2`,
   eliminating `Polynomial.Splits` completely from both subgoals.
2. **Exact Vieta Dichotomy & Upper Ceiling (`roots_sum_dichotomy`, `exists_root_lt_two_thirds_p`):**
   Formalizing the observation of `@bepolabs` (note #468653), for every prime `p > 3` where
   `X^3 - 2` splits, the three roots `r₁, r₂, r₃ : ZMod p` are pairwise distinct, nonzero, and
   satisfy `r₁.val + r₂.val + r₃.val ∈ {p, 2 * p}`, which unconditionally forces the smallest
   root to satisfy `a.val < (2 / 3) * p` (so no `ε ≥ 2 / 3` can work).
3. **Analytic-Density Reduction (`H1 → H2 → main`):**
   - `H1`: Classical Chebotarev density lower bound for the splitting field `ℚ(∛2, ζ_3)`
     (true density `1 / 6 > 1 / 12`), stating `Nat.primeCounting x ≤ 12 * |S(x)|` for all large `x`.
   - `H2`: Open small-root non-concentration core (expected density `≤ ε / 2`), stating that
     for some `ε > 0`, `13 * |B(ε, x)| ≤ Nat.primeCounting x` for arbitrarily large `x`.
-/

/-- The polynomial `X^3 - C 2` over a nontrivial ring is monic of degree `3`. -/
lemma X_cube_sub_two_monic_and_degree {R : Type*} [CommRing R] [Nontrivial R] :
    ((X : Polynomial R) ^ 3 - C 2).Monic ∧ ((X : Polynomial R) ^ 3 - C 2).natDegree = 3 := by
  have hdegC : ((C (2 : R)) : Polynomial R).degree < ((X : Polynomial R) ^ 3).degree := by
    calc
      ((C (2 : R)) : Polynomial R).degree ≤ 0 := degree_C_le
      _ < 3 := by decide
      _ = ((X : Polynomial R) ^ 3).degree := by simp [degree_X_pow]
  have hmon : ((X : Polynomial R) ^ 3 - C 2).Monic := by
    rw [sub_eq_add_neg, ← map_neg]
    have hdegneg : ((C (-(2 : R))) : Polynomial R).degree < ((X : Polynomial R) ^ 3).degree := by
      calc
        ((C (-(2 : R))) : Polynomial R).degree ≤ 0 := degree_C_le
        _ < 3 := by decide
        _ = ((X : Polynomial R) ^ 3).degree := by simp [degree_X_pow]
    exact (monic_X_pow 3).add_of_left hdegneg
  have hndeg : ((X : Polynomial R) ^ 3 - C 2).natDegree = 3 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp
  exact ⟨hmon, hndeg⟩

/-- Existence of a primitive cube root of unity in `ZMod p` when `p` is prime and `p % 3 = 1`. -/
lemma exists_primitive_cube_root {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ ω : ZMod p, ω ≠ 1 ∧ ω ^ 3 = 1 ∧ ω ^ 2 + ω + 1 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_gt3 : 3 < p := by
    have h2 : 2 ≤ p := hp.two_le
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  have hdvd : 3 ∣ p - 1 := by omega
  obtain ⟨k, hk⟩ := hdvd
  have hk_pos : 0 < k := by omega
  have hk_lt : k < orderOf g := by omega
  let u : (ZMod p)ˣ := g ^ k
  have hu3 : u ^ 3 = 1 := by
    show (g ^ k) ^ 3 = 1
    rw [← pow_mul, mul_comm, ← hk, ← hord, pow_orderOf_eq_one]
  have hu_ne : u ≠ 1 := by
    intro h1
    have hle : orderOf g ≤ k := orderOf_le_of_pow_eq_one hk_pos h1
    omega
  have hu3_val : (u : ZMod p) ^ 3 = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) hu3
  refine ⟨(u : ZMod p), ?_, hu3_val, ?_⟩
  · intro h
    exact hu_ne (Units.ext h)
  · have hfac : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1) = 0 := by
      calc
        ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1)
            = (u : ZMod p) ^ 3 - 1 := by ring
        _ = 0 := by rw [hu3_val, sub_self]
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact absurd (sub_eq_zero.mp h0) (fun h => hu_ne (Units.ext h))
    · exact h0

/-- Extracting the three roots and their algebraic relations when `X^3 - C 2` splits over `ZMod p`. -/
lemma splits_roots_structure {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hs : ((X : Polynomial (ZMod p)) ^ 3 - C 2).Splits) :
    ∃ r₁ r₂ r₃ : ZMod p,
      r₁ ≠ r₂ ∧ r₂ ≠ r₃ ∧ r₁ ≠ r₃ ∧
      r₁ ^ 3 = 2 ∧ r₂ ^ 3 = 2 ∧ r₃ ^ 3 = 2 ∧
      r₁ + r₂ + r₃ = 0 ∧
      ∀ a : ZMod p, a ^ 3 = 2 → a = r₁ ∨ a = r₂ ∨ a = r₃ := by
  have : Fact p.Prime := ⟨hp⟩
  let f : Polynomial (ZMod p) := X ^ 3 - C 2
  obtain ⟨hmon, hdeg⟩ := X_cube_sub_two_monic_and_degree (R := ZMod p)
  have hcard : f.roots.card = 3 := by
    rw [← hs.natDegree_eq_card_roots, hdeg]
  obtain ⟨r₁, r₂, r₃, hroots⟩ : ∃ r₁ r₂ r₃ : ZMod p, f.roots = {r₁, r₂, r₃} := by
    rcases Multiset.card_eq_three.mp hcard with ⟨r₁, r₂, r₃, h⟩
    exact ⟨r₁, r₂, r₃, h⟩
  have hfac : f = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
    have h := hs.eq_prod_roots
    rw [hmon.leadingCoeff, map_one, one_mul, hroots] at h
    simpa [mul_assoc] using h
  have h_eval : ∀ r : ZMod p, r ^ 3 = 2 ↔ (r - r₁) * (r - r₂) * (r - r₃) = 0 := by
    intro r
    have hev : f.eval r = (r - r₁) * (r - r₂) * (r - r₃) := by
      rw [hfac]
      simp
    have hev2 : f.eval r = r ^ 3 - 2 := by simp [f]
    rw [← sub_eq_zero, ← hev2, hev]
  have hr1 : r₁ ^ 3 = 2 := (h_eval r₁).mpr (by simp)
  have hr2 : r₂ ^ 3 = 2 := (h_eval r₂).mpr (by simp)
  have hr3 : r₃ ^ 3 = 2 := (h_eval r₃).mpr (by simp)
  have hexpand : f = X ^ 3 - C (r₁ + r₂ + r₃) * X ^ 2 +
      C (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * X - C (r₁ * r₂ * r₃) := by
    rw [hfac]
    simp only [map_add, map_mul]
    ring
  have hsum : r₁ + r₂ + r₃ = 0 := by
    have hcoeff := congrArg (fun g => g.coeff 2) hexpand
    have hlhs : f.coeff 2 = 0 := by
      simp [f, coeff_X_pow]
    have hrhs : (X ^ 3 - C (r₁ + r₂ + r₃) * X ^ 2 +
        C (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * X - C (r₁ * r₂ * r₃)).coeff 2 = -(r₁ + r₂ + r₃) := by
      simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C]
      norm_num
    rw [hlhs, hrhs] at hcoeff
    exact neg_eq_zero.mp hcoeff.symm
  have hsym2 : r₁ * r₂ + r₂ * r₃ + r₃ * r₁ = 0 := by
    have hcoeff := congrArg (fun g => g.coeff 1) hexpand
    have hlhs : f.coeff 1 = 0 := by
      simp [f, coeff_X_pow]
    have hrhs : (X ^ 3 - C (r₁ + r₂ + r₃) * X ^ 2 +
        C (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * X - C (r₁ * r₂ * r₃)).coeff 1 =
        r₁ * r₂ + r₂ * r₃ + r₃ * r₁ := by
      simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C]
      norm_num
    rw [hlhs, hrhs] at hcoeff
    exact hcoeff.symm
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hne_zero : ∀ r : ZMod p, r ^ 3 = 2 → r ≠ 0 := by
    intro r hr h0
    rw [h0] at hr
    simp at hr
    exact h2_ne hr.symm
  have hdistinct : ∀ a b c : ZMod p, a ^ 3 = 2 → a + b + c = 0 →
      a * b + b * c + c * a = 0 → a ≠ b := by
    intro a b c ha h1 h2 hab
    subst hab
    have hc : c = -(2 * a) := by
      have : 2 * a + c = 0 := by linear_combination h1
      exact eq_neg_of_add_eq_zero_right this
    have h3a2 : (3 : ZMod p) * a ^ 2 = 0 := by
      rw [hc] at h2
      linear_combination -h2
    rcases mul_eq_zero.mp h3a2 with h30 | ha20
    · exact h3_ne h30
    · exact hne_zero a ha (eq_zero_of_pow_eq_zero ha20)
  have h12 : r₁ ≠ r₂ := hdistinct r₁ r₂ r₃ hr1 hsum hsym2
  have h23 : r₂ ≠ r₃ := hdistinct r₂ r₃ r₁ hr2 (by linear_combination hsum) (by linear_combination hsym2)
  have h13 : r₁ ≠ r₃ := hdistinct r₁ r₃ r₂ hr1 (by linear_combination hsum) (by linear_combination hsym2)
  refine ⟨r₁, r₂, r₃, h12, h23, h13, hr1, hr2, hr3, hsum, ?_⟩
  intro a ha
  have h0 := (h_eval a).mp ha
  rcases mul_eq_zero.mp h0 with h01 | h03
  · rcases mul_eq_zero.mp h01 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h03))

/-- Exact algebraic splitting criterion for `X^3 - 2` modulo primes `p > 3`. -/
lemma splits_X_cube_sub_two_iff {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ((X : Polynomial (ZMod p)) ^ 3 - C 2).Splits ↔ p % 3 = 1 ∧ ∃ a : ZMod p, a ^ 3 = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hs
    obtain ⟨r₁, r₂, r₃, h12, _, _, hr1, hr2, _, _, _⟩ := splits_roots_structure hp hp3 hs
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    have hr1_ne : r₁ ≠ 0 := by
      intro h0
      rw [h0] at hr1
      simp at hr1
      exact h2_ne hr1.symm
    have hr2_ne : r₂ ≠ 0 := by
      intro h0
      rw [h0] at hr2
      simp at hr2
      exact h2_ne hr2.symm
    let u : (ZMod p)ˣ := Units.mk0 (r₂ * r₁⁻¹) (mul_ne_zero hr2_ne (inv_ne_zero hr1_ne))
    have hu3 : u ^ 3 = 1 := by
      apply Units.ext
      simp only [u, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      rw [mul_pow, inv_pow, hr1, hr2, mul_inv_cancel₀ h2_ne]
    have hu_ne : u ≠ 1 := by
      intro h1
      have hval : r₂ * r₁⁻¹ = 1 := congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) h1
      have : r₂ = r₁ := by
        calc
          r₂ = r₂ * r₁⁻¹ * r₁ := by rw [mul_assoc, inv_mul_cancel₀ hr1_ne, mul_one]
          _ = 1 * r₁ := by rw [hval]
          _ = r₁ := one_mul r₁
      exact h12 this.symm
    have hord : orderOf u = 3 := orderOf_eq_prime hu3 hu_ne
    have hdvd : 3 ∣ p - 1 := by
      rw [← hord, ← ZMod.card_units p]
      exact orderOf_dvd_card
    refine ⟨by omega, r₁, hr1⟩
  · rintro ⟨hpmod, a, ha⟩
    obtain ⟨ω, _, hω3, hω2⟩ := exists_primitive_cube_root hp hpmod
    have hfac : ((X : Polynomial (ZMod p)) ^ 3 - C 2) =
        (X - C a) * (X - C (ω * a)) * (X - C (ω ^ 2 * a)) := by
      have h1 : (X - C a) * (X - C (ω * a)) * (X - C (ω ^ 2 * a)) =
          X ^ 3 - C ((ω ^ 2 + ω + 1) * a) * X ^ 2 +
          C ((ω ^ 2 + ω + 1) * ω * a ^ 2) * X - C (ω ^ 3 * a ^ 3) := by
        simp only [map_add, map_mul, map_pow, map_one]
        ring
      rw [h1, hω2, hω3, ha]
      simp
    rw [hfac]
    exact ((Splits.X_sub_C a).mul (Splits.X_sub_C (ω * a))).mul (Splits.X_sub_C (ω ^ 2 * a))

/-- Exact Vieta sum dichotomy (formalizing `@bepolabs` note #468653): for any prime `p > 3`
splitting `X^3 - 2`, the three distinct roots in `{1, ..., p - 1}` sum to either `p` or `2 * p`. -/
lemma roots_sum_dichotomy {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hs : ((X : Polynomial (ZMod p)) ^ 3 - C 2).Splits) :
    ∃ r₁ r₂ r₃ : ZMod p,
      r₁ ≠ r₂ ∧ r₂ ≠ r₃ ∧ r₁ ≠ r₃ ∧
      r₁ ^ 3 = 2 ∧ r₂ ^ 3 = 2 ∧ r₃ ^ 3 = 2 ∧
      (r₁.val + r₂.val + r₃.val = p ∨ r₁.val + r₂.val + r₃.val = 2 * p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r₁, r₂, r₃, h12, h23, h13, hr1, hr2, hr3, hsum, _⟩ := splits_roots_structure hp hp3 hs
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hr1_pos : 0 < r₁.val := by
    by_contra h0
    have hv : r₁.val = 0 := by omega
    have hr0 : r₁ = 0 := by
      rw [← ZMod.natCast_zmod_val r₁, hv, Nat.cast_zero]
    rw [hr0] at hr1
    simp at hr1
    exact h2_ne hr1.symm
  have hdvd : p ∣ r₁.val + r₂.val + r₃.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    simpa [ZMod.natCast_zmod_val] using hsum
  obtain ⟨k, hk⟩ := hdvd
  have hlt1 : r₁.val < p := r₁.val_lt
  have hlt2 : r₂.val < p := r₂.val_lt
  have hlt3 : r₃.val < p := r₃.val_lt
  have hk_cases : k = 1 ∨ k = 2 := by
    have hpos : 0 < k := by
      by_contra h0
      have : k = 0 := by omega
      subst this
      omega
    have hlt : k < 3 := by
      by_contra hge
      have h3k : p * 3 ≤ p * k := Nat.mul_le_mul_left p (by omega)
      omega
    omega
  refine ⟨r₁, r₂, r₃, h12, h23, h13, hr1, hr2, hr3, ?_⟩
  rcases hk_cases with rfl | rfl
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- Consequence of the Vieta sum dichotomy: for every prime `p > 3` splitting `X^3 - 2`,
at least one cube root satisfies `a.val < (2 / 3) * p` (ruling out any `ε ≥ 2 / 3`). -/
lemma exists_root_lt_two_thirds_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hs : ((X : Polynomial (ZMod p)) ^ 3 - C 2).Splits) :
    ∃ a : ZMod p, a ^ 3 = 2 ∧ (a.val : ℝ) < (2 / 3 : ℝ) * (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r₁, r₂, r₃, h12, h23, h13, hr1, hr2, hr3, hsum⟩ := roots_sum_dichotomy hp hp3 hs
  have hv12 : r₁.val ≠ r₂.val := fun h => h12 (ZMod.val_injective p h)
  have hv23 : r₂.val ≠ r₃.val := fun h => h23 (ZMod.val_injective p h)
  have hv13 : r₁.val ≠ r₃.val := fun h => h13 (ZMod.val_injective p h)
  by_contra hall
  push Not at hall
  have h1 : (2 / 3 : ℝ) * (p : ℝ) ≤ (r₁.val : ℝ) := hall r₁ hr1
  have h2 : (2 / 3 : ℝ) * (p : ℝ) ≤ (r₂.val : ℝ) := hall r₂ hr2
  have h3 : (2 / 3 : ℝ) * (p : ℝ) ≤ (r₃.val : ℝ) := hall r₃ hr3
  have hsum_le : (r₁.val : ℝ) + (r₂.val : ℝ) + (r₃.val : ℝ) ≤ 2 * (p : ℝ) := by
    rcases hsum with h | h <;> have h' : ((r₁.val + r₂.val + r₃.val : ℕ) : ℝ) = _ :=
      congrArg (Nat.cast (R := ℝ)) h <;> push_cast at h' <;> linarith
  have heq1 : (r₁.val : ℝ) = (2 / 3 : ℝ) * (p : ℝ) := by linarith
  have heq2 : (r₂.val : ℝ) = (2 / 3 : ℝ) * (p : ℝ) := by linarith
  have : (r₁.val : ℝ) = (r₂.val : ℝ) := heq1.trans heq2.symm
  exact hv12 (Nat.cast_injective this)

/-- Hypothesis `H1` (Classical Chebotarev Density Lower Bound for `ℚ(∛2, ζ_3)`):
primes splitting `X^3 - 2` (characterized unconditionally by `p % 3 = 1` and `∃ a, a^3 = 2`)
have lower density at least `1 / 12` among all primes (true Chebotarev density is `1 / 6`). -/
def H1 : Prop :=
  ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    Nat.primeCounting x ≤
      12 * {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 3 = 1 ∧ ∃ a : ZMod p, a ^ 3 = 2}.ncard

/-- Hypothesis `H2` (Open Small-Root Non-Concentration Core):
there exists `ε > 0` such that along arbitrarily large `x`, splitting primes `p ≤ x` having
a cube root `a.val ≤ ε * p` account for at most `1 / 13` of all primes up to `x`
(under cubic equidistribution, the density is at most `ε / 2`). -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ M : ℕ, ∃ x : ℕ, M ≤ x ∧
    13 * {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ a : ZMod p, a ^ 3 = 2 ∧ (a.val : ℝ) ≤ ε * (p : ℝ)}.ncard ≤
      Nat.primeCounting x

/-- Main reduction theorem: Chebotarev lower bound `H1` and small-root non-concentration `H2`
together imply `OMA.S_mo_474015.main`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_474015.main := by
  rintro ⟨x₀, h1⟩ ⟨ε, hε, h2⟩
  refine ⟨ε, hε, ?_⟩
  let G : Set ℕ :=
    {p : ℕ | p.Prime ∧ ((X : Polynomial (ZMod p)) ^ 3 - C 2).Splits ∧
      ∀ a : ZMod p, a ^ 3 = 2 → ε * (p : ℝ) < (a.val : ℝ)}
  by_contra hnotinf
  have hGfin : G.Finite := Set.not_infinite.mp hnotinf
  obtain ⟨M₀, hM₀⟩ := Nat.surjective_primeCounting (156 * G.ncard + 1)
  obtain ⟨x, hxM, hx2⟩ := h2 (max x₀ M₀)
  have hx0 : x₀ ≤ x := le_trans (le_max_left _ _) hxM
  have hxM0 : M₀ ≤ x := le_trans (le_max_right _ _) hxM
  have hx1 := h1 x hx0
  have hpi_lb : 156 * G.ncard + 1 ≤ Nat.primeCounting x := by
    rw [← hM₀]
    exact Nat.monotone_primeCounting hxM0
  let S : Set ℕ := {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 3 = 1 ∧ ∃ a : ZMod p, a ^ 3 = 2}
  let B : Set ℕ := {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 3 = 1 ∧
    ∃ a : ZMod p, a ^ 3 = 2 ∧ (a.val : ℝ) ≤ ε * (p : ℝ)}
  have hSfin : S.Finite := (Set.finite_le_nat x).subset (fun _ hp => hp.1)
  have hBS : B ⊆ S := fun _ ⟨hpx, hp, hp3, a, ha, _⟩ => ⟨hpx, hp, hp3, a, ha⟩
  have hdiff_sub : S \ B ⊆ G := by
    rintro p ⟨⟨hpx, hp, hp3, a, ha⟩, hpnotB⟩
    have hpgt3 : 3 < p := by
      have h2le : 2 ≤ p := hp.two_le
      omega
    have hsplits : ((X : Polynomial (ZMod p)) ^ 3 - C 2).Splits :=
      (splits_X_cube_sub_two_iff hp hpgt3).mpr ⟨hp3, a, ha⟩
    refine ⟨hp, hsplits, ?_⟩
    intro b hb
    by_contra hle
    push Not at hle
    exact hpnotB ⟨hpx, hp, hp3, b, hb, hle⟩
  have hdiff_le : (S \ B).ncard ≤ G.ncard := Set.ncard_le_ncard hdiff_sub hGfin
  have hsplit_card : (S \ B).ncard + B.ncard = S.ncard := by
    rw [← Set.ncard_union_eq disjoint_sdiff_self_left (hSfin.subset Set.sdiff_subset) (hSfin.subset hBS),
      Set.sdiff_union_of_subset hBS]
  change Nat.primeCounting x ≤ 12 * S.ncard at hx1
  change 13 * B.ncard ≤ Nat.primeCounting x at hx2
  omega

end OMA.R_mo_474015_R1
