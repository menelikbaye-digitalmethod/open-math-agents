import OMAStatements.S_arxiv_2601_22992
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace ARXIV260122992

open Finset

/-! ## Part 1: Convexity, affine span, and period helpers -/

lemma hasLeastPeriod_const (a : ℚ) : OMA.S_arxiv_2601_22992.HasLeastPeriod (fun _ => a) 1 := by
  refine ⟨⟨by omega, fun _ => rfl⟩, ?_⟩
  rintro q ⟨hq, _⟩
  exact hq

lemma hasLeastPeriod_add_mul {f : ℤ → ℚ} {p : ℕ} (hf : OMA.S_arxiv_2601_22992.HasLeastPeriod f p)
    (a b : ℚ) (hb : b ≠ 0) :
    OMA.S_arxiv_2601_22992.HasLeastPeriod (fun k => a + b * f k) p := by
  refine ⟨⟨hf.1.1, fun k => by dsimp only; rw [hf.1.2 k]⟩, ?_⟩
  rintro q ⟨hq, hper⟩
  apply hf.2
  refine ⟨hq, fun k => ?_⟩
  have hk := hper k
  dsimp only at hk
  exact mul_left_cancel₀ hb (add_left_cancel hk)

lemma affineSpan_eq_top_of_zero_and_basis {n : ℕ} {S : Set (Fin n → ℝ)}
    (h0 : (0 : Fin n → ℝ) ∈ affineSpan ℝ S)
    (hdir : ∀ i : Fin n, Pi.single i (1 : ℝ) ∈ (affineSpan ℝ S).direction) :
    affineSpan ℝ S = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hsum : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hx_dir : x ∈ (affineSpan ℝ S).direction := by
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (x i) (hdir i)
  have hv := AffineSubspace.vadd_mem_of_mem_direction hx_dir h0
  simpa using hv

lemma mem_convexHull_two {n : ℕ} {S : Set (Fin n → ℝ)} {x y : Fin n → ℝ} {a b : ℝ}
    (hx : x ∈ convexHull ℝ S) (hy : y ∈ convexHull ℝ S)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • x + b • y ∈ convexHull ℝ S :=
  convex_convexHull ℝ S hx hy ha hb hab

lemma mem_convexHull_add_sum {n : ℕ} {S : Set (Fin n → ℝ)} {I : Finset (Fin n)}
    {p : Fin n → ℝ} {q : Fin n → Fin n → ℝ} {t : ℝ} {w : Fin n → ℝ}
    (hp : p ∈ convexHull ℝ S) (hq : ∀ j ∈ I, q j ∈ convexHull ℝ S)
    (ht : 0 ≤ t) (hw : ∀ j ∈ I, 0 ≤ w j) (hsum : t + ∑ j ∈ I, w j = 1) :
    t • p + ∑ j ∈ I, w j • q j ∈ convexHull ℝ S := by
  by_cases hs : ∑ j ∈ I, w j = 0
  · have hzero : ∀ j ∈ I, w j = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hs
    have ht1 : t = 1 := by linarith
    have hsum0 : ∑ j ∈ I, w j • q j = 0 := Finset.sum_eq_zero fun j hj => by rw [hzero j hj, zero_smul]
    rw [ht1, one_smul, hsum0, add_zero]
    exact hp
  · have hspos : 0 < ∑ j ∈ I, w j := lt_of_le_of_ne (Finset.sum_nonneg hw) (Ne.symm hs)
    set s := ∑ j ∈ I, w j
    have havg : ∑ j ∈ I, (w j / s) • q j ∈ convexHull ℝ S := by
      refine (convex_convexHull ℝ S).sum_mem (fun j hj => div_nonneg (hw j hj) hspos.le) ?_ hq
      rw [← Finset.sum_div, div_self hspos.ne']
    have heq : t • p + ∑ j ∈ I, w j • q j = t • p + s • (∑ j ∈ I, (w j / s) • q j) := by
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, mul_div_cancel₀ _ hspos.ne']
    rw [heq]
    exact convex_convexHull ℝ S hp havg ht hspos.le hsum

lemma mem_convexHull_two_add_sum {n : ℕ} {S : Set (Fin n → ℝ)} {I : Finset (Fin n)}
    {p₁ p₂ : Fin n → ℝ} {q : Fin n → Fin n → ℝ} {t₁ t₂ : ℝ} {w : Fin n → ℝ}
    (hp₁ : p₁ ∈ convexHull ℝ S) (hp₂ : p₂ ∈ convexHull ℝ S) (hq : ∀ j ∈ I, q j ∈ convexHull ℝ S)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hw : ∀ j ∈ I, 0 ≤ w j)
    (hsum : t₁ + t₂ + ∑ j ∈ I, w j = 1) :
    t₁ • p₁ + t₂ • p₂ + ∑ j ∈ I, w j • q j ∈ convexHull ℝ S := by
  by_cases ht : t₁ + t₂ = 0
  · have h1 : t₁ = 0 := by linarith
    have h2 : t₂ = 0 := by linarith
    rw [h1, h2, zero_smul, zero_smul, add_zero, zero_add]
    exact (convex_convexHull ℝ S).sum_mem hw (by linarith) hq
  · have htpos : 0 < t₁ + t₂ := lt_of_le_of_ne (by linarith) (Ne.symm ht)
    have hp : (t₁ / (t₁ + t₂)) • p₁ + (t₂ / (t₁ + t₂)) • p₂ ∈ convexHull ℝ S := by
      refine convex_convexHull ℝ S hp₁ hp₂ (div_nonneg ht₁ htpos.le) (div_nonneg ht₂ htpos.le) ?_
      rw [← add_div, div_self htpos.ne']
    have heq : t₁ • p₁ + t₂ • p₂ + ∑ j ∈ I, w j • q j =
        (t₁ + t₂) • ((t₁ / (t₁ + t₂)) • p₁ + (t₂ / (t₁ + t₂)) • p₂) + ∑ j ∈ I, w j • q j := by
      congr 1
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ htpos.ne', mul_div_cancel₀ _ htpos.ne']
    rw [heq]
    exact mem_convexHull_add_sum hp hq htpos.le hw hsum

/-! ## Part 2: Iterated partial sums, polynomials, and exact least period preservation -/

def iterSum : ℕ → (ℕ → ℚ) → (ℕ → ℚ)
  | 0, F => F
  | d + 1, F => fun k => ∑ m ∈ Finset.range (k + 1), iterSum d F m

lemma iterSum_add (d : ℕ) (F G : ℕ → ℚ) (k : ℕ) :
    iterSum d (fun m => F m + G m) k = iterSum d F k + iterSum d G k := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    simp only [iterSum, ih, Finset.sum_add_distrib]

lemma iterSum_sub (d : ℕ) (F G : ℕ → ℚ) (k : ℕ) :
    iterSum d (fun m => F m - G m) k = iterSum d F k - iterSum d G k := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    simp only [iterSum, ih, Finset.sum_sub_distrib]

lemma iterSum_const_mul (d : ℕ) (a : ℚ) (F : ℕ → ℚ) (k : ℕ) :
    iterSum d (fun m => a * F m) k = a * iterSum d F k := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    simp only [iterSum, ih, Finset.mul_sum]

lemma iterSum_congr (d : ℕ) {F G : ℕ → ℚ} (h : ∀ m, F m = G m) (k : ℕ) :
    iterSum d F k = iterSum d G k := by
  induction d generalizing k with
  | zero => exact h k
  | succ d ih =>
    simp only [iterSum]
    exact Finset.sum_congr rfl fun m _ => ih m

/-- Every polynomial `P ∈ ℚ[X]` of degree `≤ r` is the forward difference `Q(X+1) - Q(X)` of a
polynomial `Q` of degree `≤ r + 1`. -/
lemma exists_poly_forward_diff :
    ∀ (r : ℕ) (P : Polynomial ℚ), P.natDegree ≤ r →
      ∃ Q : Polynomial ℚ, Q.natDegree ≤ r + 1 ∧ Q.comp (Polynomial.X + 1) - Q = P := by
  intro r
  induction r with
  | zero =>
    intro P hP
    refine ⟨Polynomial.C (P.coeff 0) * Polynomial.X, ?_, ?_⟩
    · refine (Polynomial.natDegree_mul_le).trans ?_
      simp [Polynomial.natDegree_C, Polynomial.natDegree_X]
    · have hPeq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hP
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
      rw [mul_add, mul_one, add_sub_cancel_left]
      exact hPeq.symm
  | succ r ih =>
    intro P hP
    let a : ℚ := P.coeff (r + 1) / ((r + 2 : ℕ) : ℚ)
    let D : Polynomial ℚ :=
      Polynomial.C a * ((Polynomial.X + 1) ^ (r + 2) - Polynomial.X ^ (r + 2))
    let P' : Polynomial ℚ := P - D
    have hD_deg : D.natDegree ≤ r + 1 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      refine (Polynomial.natDegree_le_iff_coeff_eq_zero).mpr fun m hm => ?_
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
      have hbin : ((Polynomial.X + 1 : Polynomial ℚ) ^ (r + 2)).coeff m =
          if m = r + 2 then 1 else if m ≤ r + 1 then (Nat.choose (r + 2) m : ℚ) else 0 := by
        rw [add_pow]
        simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_natCast,
          Polynomial.coeff_X_pow, ite_mul, one_mul, zero_mul]
        by_cases hmr : m = r + 2
        · subst hmr
          simp only [↓reduceIte, Finset.sum_ite_eq, Finset.mem_range, lt_add_iff_pos_right,
            Nat.lt_succ_self, Nat.choose_self, Nat.cast_one]
        · rw [if_neg hmr]
          by_cases hle : m ≤ r + 1
          · rw [if_pos hle]
            have hmem : m ∈ Finset.range (r + 2 + 1) := Finset.mem_range.mpr (by omega)
            simp only [Finset.sum_ite_eq, hmem, ↓reduceIte]
          · rw [if_neg hle]
            have hnot : m ∉ Finset.range (r + 2 + 1) := Finset.mem_range.not.mpr (by omega)
            simp only [Finset.sum_ite_eq, hnot, ↓reduceIte]
      rw [hbin]
      by_cases hmr : m = r + 2
      · subst hmr; simp
      · have hgt : ¬ m ≤ r + 1 := by omega
        simp [hmr, hgt]
    have hD_coeff : D.coeff (r + 1) = P.coeff (r + 1) := by
      simp only [D, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        show ¬ (r + 1 = r + 2) by omega, ↓reduceIte, sub_zero]
      rw [add_pow]
      simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_natCast,
        Polynomial.coeff_X_pow, ite_mul, one_mul, zero_mul]
      have hmem : r + 1 ∈ Finset.range (r + 2 + 1) := Finset.mem_range.mpr (by omega)
      simp only [Finset.sum_ite_eq, hmem, ↓reduceIte, Nat.choose_succ_self_right]
      have hne : ((r + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      dsimp only [a]
      rw [div_mul_cancel₀ _ hne]
    have hP'_deg : P'.natDegree ≤ r := by
      refine (Polynomial.natDegree_le_iff_coeff_eq_zero).mpr fun m hm => ?_
      rw [Polynomial.coeff_sub]
      by_cases hmr : m = r + 1
      · subst hmr; rw [hD_coeff, sub_self]
      · have hm1 : r + 1 < m := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hm1),
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hD_deg hm1), sub_self]
    obtain ⟨Q', hQ'_deg, hQ'_diff⟩ := ih P' hP'_deg
    refine ⟨Polynomial.C a * Polynomial.X ^ (r + 2) + Q', ?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (hQ'_deg.trans (by omega)))
      refine (Polynomial.natDegree_mul_le).trans ?_
      simp [Polynomial.natDegree_C]
    · simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.C_comp, Polynomial.X_comp]
      have hsub : Polynomial.C a * (Polynomial.X + 1) ^ (r + 2) + Q'.comp (Polynomial.X + 1) -
          (Polynomial.C a * Polynomial.X ^ (r + 2) + Q') =
          D + (Q'.comp (Polynomial.X + 1) - Q') := by
        simp only [D]; ring
      rw [hsub, hQ'_diff]
      simp only [P']; ring

lemma exists_poly_sum_range (P : Polynomial ℚ) :
    ∃ R : Polynomial ℚ, R.natDegree ≤ P.natDegree + 1 ∧
      ∀ k : ℕ, ∑ m ∈ Finset.range (k + 1), P.eval (m : ℚ) = R.eval (k : ℚ) := by
  obtain ⟨Q, hQdeg, hQdiff⟩ := exists_poly_forward_diff P.natDegree P le_rfl
  let R : Polynomial ℚ := Q.comp (Polynomial.X + 1) - Polynomial.C (Q.eval 0)
  refine ⟨R, ?_, ?_⟩
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_comp_le).trans ?_
    have hdegX1 : (Polynomial.X + 1 : Polynomial ℚ).natDegree = 1 := Polynomial.natDegree_X_add_C 1
    rw [hdegX1, mul_one]
    exact hQdeg
  · intro k
    have hterm : ∀ m : ℕ, P.eval (m : ℚ) = Q.eval ((m + 1 : ℕ) : ℚ) - Q.eval (m : ℚ) := fun m => by
      have h := congrArg (fun S : Polynomial ℚ => S.eval (m : ℚ)) hQdiff.symm
      simpa [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one] using h
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun m => Q.eval (m : ℚ)) (k + 1)]
    simp [R, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]

lemma exists_poly_iterSum (d : ℕ) (P : Polynomial ℚ) :
    ∃ R : Polynomial ℚ, R.natDegree ≤ P.natDegree + d ∧
      ∀ k : ℕ, iterSum d (fun m => P.eval (m : ℚ)) k = R.eval (k : ℚ) := by
  induction d with
  | zero => exact ⟨P, le_rfl, fun _ => rfl⟩
  | succ d ih =>
    obtain ⟨R, hRdeg, hReval⟩ := ih
    obtain ⟨R', hR'deg, hR'eval⟩ := exists_poly_sum_range R
    refine ⟨R', by omega, fun k => ?_⟩
    simp only [iterSum, hReval]
    exact hR'eval k

/-- One-step zero-mean periodic partial sum: preserves exact least period `p`. -/
lemma periodic_sum_step {p : ℕ} (hp : 0 < p) {ψ : ℤ → ℚ}
    (hψ : OMA.S_arxiv_2601_22992.HasLeastPeriod ψ p) :
    ∃ (μ : ℚ) (Ψ : ℤ → ℚ),
      OMA.S_arxiv_2601_22992.HasLeastPeriod Ψ p ∧
      ∀ k : ℕ, ∑ m ∈ Finset.range (k + 1), ψ (m : ℤ) = μ * ((k : ℚ) + 1) + Ψ (k : ℤ) := by
  have hpQ : (p : ℚ) ≠ 0 := by positivity
  let μ : ℚ := (∑ j ∈ Finset.range p, ψ (j : ℤ)) / (p : ℚ)
  let ψt : ℤ → ℚ := fun m => ψ m - μ
  have hψt_per : Function.Periodic ψt (p : ℤ) := fun m => by
    simp only [ψt, hψ.1.2 m]
  have hψt_sum : ∑ j ∈ Finset.range p, ψt (j : ℤ) = 0 := by
    simp only [ψt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [μ]
    rw [mul_div_cancel₀ _ hpQ, sub_self]
  let Ψ : ℤ → ℚ := fun k => ∑ j ∈ Finset.range ((k % (p : ℤ)).toNat + 1), ψt (j : ℤ)
  have hΨ_per : Function.Periodic Ψ (p : ℤ) := fun k => by
    simp only [Ψ, Int.add_emod_right]
  have hψt_mod : ∀ k : ℤ, ψt (k % (p : ℤ)) = ψt k := fun k => by
    have hdiv : k = k % (p : ℤ) + (k / (p : ℤ)) * (p : ℤ) := by
      have := Int.emod_add_mul_ediv k (p : ℤ)
      linarith
    conv_rhs => rw [hdiv]
    have h := hψt_per.int_mul (k / (p : ℤ)) (k % (p : ℤ))
    simp only [Int.cast_id] at h
    exact h.symm
  have hΨ_diff : ∀ k : ℤ, Ψ k - Ψ (k - 1) = ψt k := by
    intro k
    have hpZ : (0 : ℤ) < (p : ℤ) := by omega
    have hmod_nn : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k hpZ.ne'
    have hmod_lt : k % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos k hpZ
    by_cases h0 : k % (p : ℤ) = 0
    · have hm1 : (k - 1) % (p : ℤ) = (p : ℤ) - 1 := by
        have h1 : k - 1 = (k / (p : ℤ) - 1) * (p : ℤ) + ((p : ℤ) - 1) := by
          have := Int.emod_add_mul_ediv k (p : ℤ)
          linarith
        rw [h1, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      have hto1 : ((k - 1) % (p : ℤ)).toNat + 1 = p := by rw [hm1]; omega
      simp only [Ψ, h0, Int.toNat_zero, zero_add, Finset.sum_range_one, hto1, hψt_sum, sub_zero,
        Nat.cast_zero]
      rw [← h0, hψt_mod k]
    · have hpos : 0 < k % (p : ℤ) := lt_of_le_of_ne hmod_nn (Ne.symm h0)
      have hm1 : (k - 1) % (p : ℤ) = k % (p : ℤ) - 1 := by
        have h1 : k - 1 = (k / (p : ℤ)) * (p : ℤ) + (k % (p : ℤ) - 1) := by
          have := Int.emod_add_mul_ediv k (p : ℤ)
          linarith
        rw [h1, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      have hto : (k % (p : ℤ)).toNat = ((k - 1) % (p : ℤ)).toNat + 1 := by rw [hm1]; omega
      have hcast : (((((k - 1) % (p : ℤ)).toNat + 1 : ℕ) : ℤ)) = k % (p : ℤ) := by omega
      simp only [Ψ]
      rw [hto, Finset.sum_range_succ, add_sub_cancel_left, hcast, hψt_mod k]
  refine ⟨μ, Ψ, ⟨⟨hp, hΨ_per⟩, ?_⟩, ?_⟩
  · rintro q ⟨hq, hqper⟩
    apply hψ.2
    refine ⟨hq, fun k => ?_⟩
    have h1 := hΨ_diff (k + (q : ℤ))
    have h2 := hΨ_diff k
    have h3 : Ψ (k + (q : ℤ)) = Ψ k := hqper k
    have h4 : Ψ (k + (q : ℤ) - 1) = Ψ (k - 1) := by
      have : k + (q : ℤ) - 1 = (k - 1) + (q : ℤ) := by ring
      rw [this]; exact hqper (k - 1)
    rw [h3, h4] at h1
    have h5 : ψt (k + (q : ℤ)) = ψt k := h1.symm.trans h2
    simp only [ψt] at h5
    linarith
  · intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_add, Finset.sum_range_one, mul_one, Ψ, Int.zero_emod,
        Int.toNat_zero, ψt]
      ring
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hd := hΨ_diff ((k + 1 : ℕ) : ℤ)
      have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      rw [hsub] at hd
      simp only [ψt] at hd
      push_cast at hd ⊢
      linarith

/-- Iterated partial sums of `m ↦ ⌊m / p⌋` decompose as `(poly of deg ≤ d + 1) + ψ_d` where `ψ_d`
has exact least period `p`. -/
lemma iterSum_div_decomp {p : ℕ} (hp : 0 < p) (d : ℕ) :
    ∃ (P : Polynomial ℚ) (ψ : ℤ → ℚ),
      P.natDegree ≤ d + 1 ∧
      OMA.S_arxiv_2601_22992.HasLeastPeriod ψ p ∧
      ∀ k : ℕ, iterSum d (fun m => ((m / p : ℕ) : ℚ)) k = P.eval (k : ℚ) + ψ (k : ℤ) := by
  induction d with
  | zero =>
    let P : Polynomial ℚ := Polynomial.C ((1 : ℚ) / (p : ℚ)) * Polynomial.X
    let ψ : ℤ → ℚ := fun k => -((k % (p : ℤ) : ℤ) : ℚ) / (p : ℚ)
    have hpQ : (p : ℚ) ≠ 0 := by positivity
    have hψ_least : OMA.S_arxiv_2601_22992.HasLeastPeriod ψ p := by
      refine ⟨⟨hp, fun k => by simp only [ψ, Int.add_emod_right]⟩, ?_⟩
      rintro q ⟨hq, hqper⟩
      have h0 := hqper 0
      simp only [ψ, zero_add, Int.zero_emod, Int.cast_zero, neg_zero, zero_div] at h0
      have hmod0 : ((q : ℤ) % (p : ℤ)) = 0 := by
        have h1 : -(((q : ℤ) % (p : ℤ) : ℤ) : ℚ) = 0 := (div_eq_zero_iff.mp h0).resolve_right hpQ
        have h2 : (((q : ℤ) % (p : ℤ) : ℤ) : ℚ) = 0 := by linarith
        exact_mod_cast h2
      have hdvd : p ∣ q := by
        have : (p : ℤ) ∣ (q : ℤ) := Int.dvd_of_emod_eq_zero hmod0
        exact_mod_cast this
      exact Nat.le_of_dvd hq hdvd
    refine ⟨P, ψ, ?_, hψ_least, fun k => ?_⟩
    · refine (Polynomial.natDegree_mul_le).trans ?_
      simp [Polynomial.natDegree_C, Polynomial.natDegree_X]
    · simp only [iterSum, P, ψ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hdiv : (k : ℚ) = (p : ℚ) * ((k / p : ℕ) : ℚ) + ((k % p : ℕ) : ℚ) := by
        exact_mod_cast (Nat.div_add_mod k p).symm
      have hmod : (((k : ℤ) % (p : ℤ) : ℤ) : ℚ) = ((k % p : ℕ) : ℚ) := by
        rw [← Int.natCast_emod, Int.cast_natCast]
      rw [hmod]
      field_simp
      linarith
  | succ d ih =>
    obtain ⟨P, ψ, hPdeg, hψ, heq⟩ := ih
    obtain ⟨R, hRdeg, hReval⟩ := exists_poly_sum_range P
    obtain ⟨μ, Ψ, hΨ, hΨsum⟩ := periodic_sum_step hp hψ
    refine ⟨R + Polynomial.C μ * (Polynomial.X + 1), Ψ, ?_, hΨ, fun k => ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) ?_)
      refine (Polynomial.natDegree_mul_le).trans ?_
      have hX1 : (Polynomial.X + 1 : Polynomial ℚ).natDegree = 1 := Polynomial.natDegree_X_add_C 1
      rw [Polynomial.natDegree_C, zero_add, hX1]
      omega
    · simp only [iterSum, heq, Finset.sum_add_distrib, hReval, hΨsum,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one]
      ring

/-! ## Part 3: Case `p = 1` via standard integer `n`-simplex -/

def stdSimplexVerts (n : ℕ) : Finset (Fin n → ℚ) :=
  insert 0 (Finset.univ.image fun i : Fin n => Pi.single i (1 : ℚ))

/-- Exact convolution identity relating sums over nonnegative integer tuples `∑ f_i ≤ k` to `iterSum`. -/
lemma sum_simplex_tuples (d : ℕ) (F : ℕ → ℚ) (k : ℕ) :
    (∑ f ∈ (Finset.univ : Finset (Fin d → Fin (k + 1))).filter
        (fun f => ∑ i : Fin d, (f i).val ≤ k),
      F (k - ∑ i : Fin d, (f i).val)) = iterSum d F k := by
  induction d generalizing k with
  | zero =>
    simp only [iterSum, Fin.sum_univ_zero, Nat.zero_le, Nat.sub_zero, Finset.filter_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, one_smul]
  | succ d ih =>
    -- Split by the last coordinate `f (Fin.last d) = r ∈ {0..k}`, set `m = k - r`
    let S := (Finset.univ : Finset (Fin (d + 1) → Fin (k + 1))).filter
      (fun f => ∑ i : Fin (d + 1), (f i).val ≤ k)
    let T := (Finset.range (k + 1)).sigma fun m =>
      (Finset.univ : Finset (Fin d → Fin (m + 1))).filter (fun g => ∑ i : Fin d, (g i).val ≤ m)
    have hbij : ∑ f ∈ S, F (k - ∑ i : Fin (d + 1), (f i).val) =
        ∑ p ∈ T, F (p.1 - ∑ i : Fin d, (p.2 i).val) := by
      refine Finset.sum_nbij'
        (fun f => ⟨k - (f (Fin.last d)).val,
          fun i => if h : (f i.castSucc).val < k - (f (Fin.last d)).val + 1 then
            ⟨(f i.castSucc).val, h⟩ else ⟨0, Nat.succ_pos _⟩⟩)
        (fun p => Fin.snoc (fun i => if h : (p.2 i).val < k + 1 then
            ⟨(p.2 i).val, h⟩ else ⟨0, Nat.succ_pos _⟩) ⟨k - p.1, by omega⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro f hf
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        rw [Fin.sum_univ_castSucc] at hf
        have hlt : ∀ i : Fin d, (f i.castSucc).val < k - (f (Fin.last d)).val + 1 := fun i => by
          have h1 : (f i.castSucc).val ≤ ∑ j : Fin d, (f j.castSucc).val :=
            Finset.single_le_sum (f := fun j : Fin d => (f j.castSucc).val)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
          true_and]
        refine ⟨by omega, ?_⟩
        have hsum_eq : ∑ i : Fin d, (if h : (f i.castSucc).val < k - (f (Fin.last d)).val + 1 then
            (⟨(f i.castSucc).val, h⟩ : Fin (k - (f (Fin.last d)).val + 1)) else ⟨0, Nat.succ_pos _⟩).val =
            ∑ i : Fin d, (f i.castSucc).val :=
          Finset.sum_congr rfl fun i _ => by rw [dif_pos (hlt i)]
        rw [hsum_eq]; omega
      · intro p hp
        rcases p with ⟨m, g⟩
        simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hsum_eq : ∑ i : Fin d, (if h : (g i).val < k + 1 then
            (⟨(g i).val, h⟩ : Fin (k + 1)) else ⟨0, Nat.succ_pos _⟩).val =
            ∑ i : Fin d, (g i).val :=
          Finset.sum_congr rfl fun i _ => by rw [dif_pos (lt_of_lt_of_le (g i).isLt (by omega))]
        rw [hsum_eq]; omega
      · intro f hf
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        rw [Fin.sum_univ_castSucc] at hf
        ext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [Fin.snoc_last]; omega
        · have h1 : (f i.castSucc).val ≤ ∑ x : Fin d, (f x.castSucc).val :=
            Finset.single_le_sum (f := fun x : Fin d => (f x.castSucc).val)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          have hlt1 : (f i.castSucc).val < k - (f (Fin.last d)).val + 1 := by omega
          have hlt2 : (f i.castSucc).val < k + 1 := (f i.castSucc).isLt
          simp only [Fin.snoc_castSucc, dif_pos hlt1, dif_pos hlt2]
      · intro p hp
        rcases p with ⟨m, g⟩
        simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp
        have hm : k - (k - m) = m := by omega
        refine Sigma.ext (by simp only [Fin.snoc_last]; exact hm) ?_
        have hheq : ∀ (m₁ m₂ : ℕ) (heq : m₁ = m₂) (g₁ : Fin d → Fin (m₁ + 1))
            (g₂ : Fin d → Fin (m₂ + 1)), (∀ i, (g₁ i).val = (g₂ i).val) → HEq g₁ g₂ := by
          rintro m₁ _ rfl g₁ g₂ h; exact heq_of_eq (funext fun i => Fin.ext (h i))
        refine hheq _ _ (by simp only [Fin.snoc_last]; exact hm) _ _ fun i => ?_
        have hlt1 : (g i).val < k + 1 := lt_of_lt_of_le (g i).isLt (by omega)
        have hlt2 : (g i).val < k - (k - m) + 1 := by have := (g i).isLt; omega
        simp only [Fin.snoc_last, Fin.snoc_castSucc, dif_pos hlt1, dif_pos hlt2]
      · intro f hf
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        rw [Fin.sum_univ_castSucc] at hf ⊢
        have hlt : ∀ i : Fin d, (f i.castSucc).val < k - (f (Fin.last d)).val + 1 := fun i => by
          have h1 : (f i.castSucc).val ≤ ∑ j : Fin d, (f j.castSucc).val :=
            Finset.single_le_sum (f := fun j : Fin d => (f j.castSucc).val)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        have hsum_eq : ∑ i : Fin d, (if h : (f i.castSucc).val < k - (f (Fin.last d)).val + 1 then
            (⟨(f i.castSucc).val, h⟩ : Fin (k - (f (Fin.last d)).val + 1)) else ⟨0, Nat.succ_pos _⟩).val =
            ∑ i : Fin d, (f i.castSucc).val :=
          Finset.sum_congr rfl fun i _ => by rw [dif_pos (hlt i)]
        dsimp only
        rw [hsum_eq]
        congr 1
        omega
    rw [hbij, Finset.sum_sigma, iterSum]
    refine Finset.sum_congr rfl fun m _ => ih m

lemma case_p_eq_one (n : ℕ) (_hn : 2 ≤ n) :
    ∃ (v : Finset (Fin n → ℚ)) (c : Fin (n + 1) → ℤ → ℚ),
      affineSpan ℝ (OMA.S_arxiv_2601_22992.rationalHull v) = ⊤ ∧
      (∀ k : ℤ, 1 ≤ k →
        (OMA.S_arxiv_2601_22992.latticeCount (OMA.S_arxiv_2601_22992.rationalHull v) k : ℚ) =
          ∑ i : Fin (n + 1), c i k * (k : ℚ) ^ i.val) ∧
      (∀ i : Fin (n + 1), OMA.S_arxiv_2601_22992.HasLeastPeriod (c i) 1) := by
  let v := stdSimplexVerts n
  have hv0 : (0 : Fin n → ℝ) ∈ OMA.S_arxiv_2601_22992.rationalHull v := by
    apply subset_convexHull
    refine ⟨0, Finset.mem_insert_self _ _, ?_⟩
    ext i; simp
  have hve : ∀ i : Fin n, Pi.single i (1 : ℝ) ∈ OMA.S_arxiv_2601_22992.rationalHull v := fun i => by
    apply subset_convexHull
    refine ⟨Pi.single i (1 : ℚ), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)), ?_⟩
    ext j; by_cases h : j = i <;> simp [h]
  have hspan : affineSpan ℝ (OMA.S_arxiv_2601_22992.rationalHull v) = ⊤ := by
    apply affineSpan_eq_top_of_zero_and_basis (subset_affineSpan ℝ _ hv0)
    intro i
    have hsub := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (hve i))
      (subset_affineSpan ℝ _ hv0)
    simpa using hsub
  -- H-representation of standard simplex: `x ∈ rationalHull v ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1`
  have hmem_iff : ∀ x : Fin n → ℝ,
      x ∈ OMA.S_arxiv_2601_22992.rationalHull v ↔ (∀ i, 0 ≤ x i) ∧ ∑ i : Fin n, x i ≤ 1 := by
    intro x
    constructor
    · intro hx
      have hconv : Convex ℝ {y : Fin n → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i : Fin n, y i ≤ 1} := by
        intro y hy z hz a b ha hb hab
        refine ⟨fun i => add_nonneg (mul_nonneg ha (hy.1 i)) (mul_nonneg hb (hz.1 i)), ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        nlinarith [hy.2, hz.2]
      refine convexHull_min ?_ hconv hx
      rintro y ⟨w, hw, rfl⟩
      simp only [v, stdSimplexVerts, Finset.mem_coe, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and] at hw
      rcases hw with rfl | ⟨i, rfl⟩
      · simp
      · refine ⟨fun j => by by_cases h : j = i <;> simp [h], ?_⟩
        have : ∑ j : Fin n, (((Pi.single i (1 : ℚ) : Fin n → ℚ) j : ℚ) : ℝ) = 1 := by
          have : ∀ j : Fin n, (((Pi.single i (1 : ℚ) : Fin n → ℚ) j : ℚ) : ℝ) = if j = i then 1 else 0 := by
            intro j; by_cases h : j = i <;> simp [h]
          simp_rw [this]; simp
        exact le_of_eq this
    · rintro ⟨hnn, hsum⟩
      have heq : x = (1 - ∑ i : Fin n, x i) • (0 : Fin n → ℝ) +
          ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
        ext j
        simp only [smul_zero, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [heq]
      exact mem_convexHull_add_sum hv0 (fun i _ => hve i) (by linarith) (fun i _ => hnn i) (by ring)
  -- Lattice count for `k ≥ 1`: `iterSum n (fun _ => 1) k.toNat`
  obtain ⟨P, hPdeg, hPeval⟩ := exists_poly_iterSum n (1 : Polynomial ℚ)
  have hPdeg' : P.natDegree ≤ n := by simpa using hPdeg
  let c : Fin (n + 1) → ℤ → ℚ := fun i _ => P.coeff i.val
  refine ⟨v, c, hspan, ?_, fun i => hasLeastPeriod_const _⟩
  intro k hk
  have hkn : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show (0 : ℤ) < k by omega)
  let Fset := (Finset.univ : Finset (Fin n → Fin (k.toNat + 1))).filter
    (fun f => ∑ i : Fin n, (f i).val ≤ k.toNat)
  have hset : {z : Fin n → ℤ | ∃ x ∈ OMA.S_arxiv_2601_22992.rationalHull v,
      (k : ℝ) • x = fun i => (z i : ℝ)} =
      ((fun f : Fin n → Fin (k.toNat + 1) => fun i => ((f i).val : ℤ)) '' (Fset : Set _)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Fset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, hkx⟩
      rw [hmem_iff] at hx
      have hzi : ∀ i : Fin n, (z i : ℝ) = (k : ℝ) * x i := fun i =>
        (congrFun hkx i).symm
      have hz_nn : ∀ i : Fin n, 0 ≤ z i := fun i => by
        have : (0 : ℝ) ≤ (z i : ℝ) := by rw [hzi i]; exact mul_nonneg hkpos.le (hx.1 i)
        exact_mod_cast this
      have hz_sum : ∑ i : Fin n, z i ≤ k := by
        have : ((∑ i : Fin n, z i : ℤ) : ℝ) ≤ (k : ℝ) := by
          push_cast; simp_rw [hzi]; rw [← Finset.mul_sum]; nlinarith [hx.2]
        exact_mod_cast this
      have hz_lt : ∀ i : Fin n, (z i).toNat < k.toNat + 1 := fun i => by
        have h1 : z i ≤ ∑ j : Fin n, z j :=
          Finset.single_le_sum (fun j _ => hz_nn j) (Finset.mem_univ i)
        omega
      refine ⟨fun i => ⟨(z i).toNat, hz_lt i⟩, ?_, ?_⟩
      · have : ((∑ i : Fin n, (z i).toNat : ℕ) : ℤ) ≤ (k.toNat : ℤ) := by
          push_cast
          have hcast : ∀ i : Fin n, ((z i).toNat : ℤ) = z i := fun i => Int.toNat_of_nonneg (hz_nn i)
          simp_rw [hcast]; omega
        exact_mod_cast this
      · ext i; exact Int.toNat_of_nonneg (hz_nn i)
    · rintro ⟨f, hf, rfl⟩
      refine ⟨fun i => ((f i).val : ℝ) / (k : ℝ), ?_, ?_⟩
      · rw [hmem_iff]
        refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) hkpos.le, ?_⟩
        rw [← Finset.sum_div, div_le_one hkpos]
        have : ((∑ i : Fin n, (f i).val : ℕ) : ℝ) ≤ (k.toNat : ℝ) := by exact_mod_cast hf
        rw [show (k : ℝ) = (k.toNat : ℝ) by exact_mod_cast hkn.symm]
        simpa using this
      · ext i; simp only [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hkpos.ne']; rfl
  have hinj : Function.Injective (fun (f : Fin n → Fin (k.toNat + 1)) (i : Fin n) => ((f i).val : ℤ)) := by
    intro f g h; ext i; have := congrFun h i; dsimp only at this; exact_mod_cast this
  rw [OMA.S_arxiv_2601_22992.latticeCount, hset, Set.ncard_image_of_injective _ hinj,
      Set.ncard_coe_finset]
  have hcard : (Fset.card : ℚ) = iterSum n (fun _ => 1) k.toNat := by
    have h := sum_simplex_tuples n (fun _ => (1 : ℚ)) k.toNat
    simpa [Fset] using h
  have hPeval' : iterSum n (fun _ => (1 : ℚ)) k.toNat = P.eval (k.toNat : ℚ) := by
    simpa using hPeval k.toNat
  rw [hcard, hPeval', show ((k.toNat : ℕ) : ℚ) = (k : ℚ) by exact_mod_cast hkn]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPdeg'), ← Fin.sum_univ_eq_sum_range]

/-! ## Part 4: Case `p ≥ 2` — Explicit convex rational polytope `H_n` and its H-representation -/

section CasePGe2

def qVal (p : ℕ) : ℕ := p ^ 2 - p + 1

lemma qVal_ge_three {p : ℕ} (hp : 2 ≤ p) : 3 ≤ qVal p := by
  unfold qVal
  have h1 : p ≤ p ^ 2 := by nlinarith
  have h2 : 2 ≤ p ^ 2 - p := by zify [h1]; nlinarith
  omega

lemma qVal_sub_one {p : ℕ} (hp : 2 ≤ p) : qVal p - 1 = p * (p - 1) := by
  unfold qVal
  have h1 : p ≤ p ^ 2 := by nlinarith
  have h2 : 1 ≤ p := by omega
  have h3 : 1 ≤ p ^ 2 - p + 1 := by omega
  zify [h1, h2, h3]; ring

lemma qVal_sub_p {p : ℕ} (hp : 2 ≤ p) : qVal p - p = (p - 1) ^ 2 := by
  unfold qVal
  have h1 : p ≤ p ^ 2 := by nlinarith
  have h2 : 1 ≤ p := by omega
  have h3 : p ≤ p ^ 2 - p + 1 := by zify [h1]; nlinarith
  zify [h1, h2, h3]; ring

def idx0 {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩
def idx1 {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨1, by omega⟩
def restIdx (n : ℕ) : Finset (Fin n) := Finset.univ.filter fun j : Fin n => 2 ≤ j.val

def mkPtQ {n : ℕ} (a b : ℚ) (j : Option (Fin n)) : Fin n → ℚ :=
  fun i =>
    if i.val = 0 then a
    else if i.val = 1 then b
    else if j = some i then 1 else 0

def mkPtR {n : ℕ} (a b : ℝ) (j : Option (Fin n)) : Fin n → ℝ :=
  fun i =>
    if i.val = 0 then a
    else if i.val = 1 then b
    else if j = some i then 1 else 0

lemma cast_mkPtQ {n : ℕ} (a b : ℚ) (j : Option (Fin n)) :
    (fun i : Fin n => (mkPtQ a b j i : ℝ)) = mkPtR (a : ℝ) (b : ℝ) j := by
  ext i
  simp only [mkPtQ, mkPtR]
  split_ifs <;> simp

def vertsHnBase (n p : ℕ) : Finset (Fin n → ℚ) :=
  let q : ℚ := (qVal p : ℚ)
  let pq : ℚ := (qVal p : ℚ) / (p : ℚ)
  let invp : ℚ := 1 / (p : ℚ)
  {mkPtQ q 0 none, mkPtQ (-q) 0 none,
   mkPtQ (q - 1) 1 none, mkPtQ (-(q - 1)) 1 none,
   mkPtQ 0 pq none,
   mkPtQ q (-q) none, mkPtQ (-q) (-q) none,
   mkPtQ q (-q - invp) none, mkPtQ (-q) (-q - invp) none}

def vertsHn (n p : ℕ) : Finset (Fin n → ℚ) :=
  let q : ℚ := (qVal p : ℚ)
  vertsHnBase n p ∪
  (restIdx n).image (fun j => mkPtQ 0 0 (some j)) ∪
  (restIdx n).image (fun j => mkPtQ q (-q) (some j)) ∪
  (restIdx n).image (fun j => mkPtQ (-q) (-q) (some j))

lemma mem_vertsHn_of_base {n p : ℕ} {x : Fin n → ℚ} (h : x ∈ vertsHnBase n p) :
    x ∈ vertsHn n p :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))

lemma mem_vertsHn_ej {n p : ℕ} {j : Fin n} (hj : j ∈ restIdx n) :
    mkPtQ 0 0 (some j) ∈ vertsHn n p :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)))

lemma mem_vertsHn_cjp {n p : ℕ} {j : Fin n} (hj : j ∈ restIdx n) :
    mkPtQ (qVal p : ℚ) (-(qVal p : ℚ)) (some j) ∈ vertsHn n p :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))

lemma mem_vertsHn_cjm {n p : ℕ} {j : Fin n} (hj : j ∈ restIdx n) :
    mkPtQ (-(qVal p : ℚ)) (-(qVal p : ℚ)) (some j) ∈ vertsHn n p :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)

def restSumR {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ j ∈ restIdx n, x j

def InHRep {n : ℕ} (hn : 2 ≤ n) (p : ℕ) (x : Fin n → ℝ) : Prop :=
  let q : ℝ := (qVal p : ℝ)
  let s : ℝ := restSumR x
  (∀ j ∈ restIdx n, 0 ≤ x j) ∧
  s ≤ 1 ∧
  -((p : ℝ) * q) - (1 - s) ≤ (p : ℝ) * x (idx1 hn) ∧
  |x (idx0 hn)| ≤ q ∧
  |x (idx0 hn)| + x (idx1 hn) ≤ q * (1 - s) ∧
  (q - (p : ℝ)) * |x (idx0 hn)| + (p : ℝ) * (q - 1) * x (idx1 hn) ≤ q * (q - 1) * (1 - s)

lemma mem_hull_of_mkPtQ {n p : ℕ} {a b : ℚ} {j : Option (Fin n)}
    (h : mkPtQ a b j ∈ vertsHn n p) :
    mkPtR (a : ℝ) (b : ℝ) j ∈ OMA.S_arxiv_2601_22992.rationalHull (vertsHn n p) := by
  apply subset_convexHull
  exact ⟨mkPtQ a b j, h, cast_mkPtQ a b j⟩

lemma affineSpan_Hn_eq_top {n p : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) :
    affineSpan ℝ (OMA.S_arxiv_2601_22992.rationalHull (vertsHn n p)) = ⊤ := by
  set S := OMA.S_arxiv_2601_22992.rationalHull (vertsHn n p)
  have hq : (0 : ℝ) < (qVal p : ℝ) := by
    have := qVal_ge_three hp; positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hu_pos : mkPtR (qVal p : ℝ) 0 none ∈ S := by
    have := mem_hull_of_mkPtQ (n := n) (p := p) (a := (qVal p : ℚ)) (b := 0) (j := none)
      (mem_vertsHn_of_base (by simp [vertsHnBase]))
    simpa using this
  have hu_neg : mkPtR (-(qVal p : ℝ)) 0 none ∈ S := by
    have := mem_hull_of_mkPtQ (n := n) (p := p) (a := -(qVal p : ℚ)) (b := 0) (j := none)
      (mem_vertsHn_of_base (by simp [vertsHnBase]))
    simpa using this
  have hw : mkPtR 0 ((qVal p : ℝ) / (p : ℝ)) none ∈ S := by
    have := mem_hull_of_mkPtQ (n := n) (p := p) (a := 0) (b := (qVal p : ℚ) / (p : ℚ)) (j := none)
      (mem_vertsHn_of_base (by simp [vertsHnBase]))
    simpa using this
  have hej : ∀ j ∈ restIdx n, mkPtR 0 0 (some j) ∈ S := fun j hj => by
    have := mem_hull_of_mkPtQ (n := n) (p := p) (a := 0) (b := 0) (j := some j) (mem_vertsHn_ej hj)
    simpa using this
  have h0_mem : (0 : Fin n → ℝ) ∈ S := by
    have heq : (0 : Fin n → ℝ) = (1 / 2 : ℝ) • mkPtR (qVal p : ℝ) 0 none +
        (1 / 2 : ℝ) • mkPtR (-(qVal p : ℝ)) 0 none := by
      ext i
      simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mkPtR, reduceCtorEq, ↓reduceIte]
      split_ifs <;> ring
    rw [heq]
    exact mem_convexHull_two hu_pos hu_neg (by norm_num) (by norm_num) (by norm_num)
  apply affineSpan_eq_top_of_zero_and_basis (subset_affineSpan ℝ _ h0_mem)
  intro i
  by_cases hi0 : i.val = 0
  · have hi_eq : i = idx0 hn := Fin.ext hi0
    subst hi_eq
    have hdir := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hu_pos)
      (subset_affineSpan ℝ _ h0_mem)
    have hsm := Submodule.smul_mem _ ((qVal p : ℝ)⁻¹) hdir
    convert hsm using 1
    ext j
    simp only [vsub_eq_sub, sub_zero, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hj : j = idx0 hn
    · rw [hj]; simp [mkPtR, idx0, hq.ne']
    · have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp only [mkPtR, hj, hj0, ↓reduceIte, reduceCtorEq]
      split_ifs <;> ring
  · by_cases hi1 : i.val = 1
    · have hi_eq : i = idx1 hn := Fin.ext hi1
      subst hi_eq
      have hdir := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hw)
        (subset_affineSpan ℝ _ h0_mem)
      have hsm := Submodule.smul_mem _ ((p : ℝ) / (qVal p : ℝ)) hdir
      convert hsm using 1
      ext j
      simp only [vsub_eq_sub, sub_zero, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hj : j = idx1 hn
      · rw [hj]; simp only [mkPtR, idx1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega]; field_simp
      · have hj1 : j.val ≠ 1 := fun h => hj (Fin.ext h)
        simp only [mkPtR, hj, hj1, ↓reduceIte, reduceCtorEq]
        split_ifs <;> ring
    · have hi_rest : i ∈ restIdx n := by simp [restIdx]; omega
      have hdir := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (hej i hi_rest))
        (subset_affineSpan ℝ _ h0_mem)
      convert hdir using 1
      ext j
      simp only [vsub_eq_sub, sub_zero, mkPtR, Pi.single_apply]
      by_cases hj0 : j.val = 0
      · have hne : j ≠ i := fun h => hi0 (h ▸ hj0)
        simp [hj0, hne]
      · by_cases hj1 : j.val = 1
        · have hne : j ≠ i := fun h => hi1 (h ▸ hj1)
          simp [hj1, hne]
        · by_cases hji : j = i
          · subst hji; simp [hj0, hj1]
          · have hne : ¬ (some i = some j) := fun h => hji (Option.some.inj h).symm
            simp [hj0, hj1, hji, hne]

lemma convex_InHRep {n p : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) :
    Convex ℝ {x : Fin n → ℝ | InHRep hn p x} := by
  intro x hx y hy a b ha hb hab
  have hp_le_q : p ≤ qVal p := by
    have h1 : p ≤ p ^ 2 := by nlinarith
    have h2 : p ≤ p ^ 2 - p + 1 := by zify [h1]; nlinarith
    exact h2
  have hqp : 0 ≤ (qVal p : ℝ) - (p : ℝ) := sub_nonneg.mpr (by exact_mod_cast hp_le_q)
  have hrest : restSumR (a • x + b • y) = a * restSumR x + b * restSumR y := by
    simp only [restSumR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have habs : |a * x (idx0 hn) + b * y (idx0 hn)| ≤ a * |x (idx0 hn)| + b * |y (idx0 hn)| := by
    calc |a * x (idx0 hn) + b * y (idx0 hn)|
        ≤ |a * x (idx0 hn)| + |b * y (idx0 hn)| := abs_add_le _ _
      _ = a * |x (idx0 hn)| + b * |y (idx0 hn)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  rcases hx with ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩
  rcases hy with ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩
  refine ⟨fun j hj => add_nonneg (mul_nonneg ha (hx1 j hj)) (mul_nonneg hb (hy1 j hj)), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrest]; nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrest]
    have h1 := mul_le_mul_of_nonneg_left hx3 ha
    have h2 := mul_le_mul_of_nonneg_left hy3 hb
    have hC : a * (-((p : ℝ) * (qVal p : ℝ)) - 1) + b * (-((p : ℝ) * (qVal p : ℝ)) - 1) =
        -((p : ℝ) * (qVal p : ℝ)) - 1 := by rw [← add_mul, hab, one_mul]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hx4 ha
    have h2 := mul_le_mul_of_nonneg_left hy4 hb
    have hC : a * (qVal p : ℝ) + b * (qVal p : ℝ) = (qVal p : ℝ) := by rw [← add_mul, hab, one_mul]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrest]
    have h1 := mul_le_mul_of_nonneg_left hx5 ha
    have h2 := mul_le_mul_of_nonneg_left hy5 hb
    have hC : a * (qVal p : ℝ) + b * (qVal p : ℝ) = (qVal p : ℝ) := by rw [← add_mul, hab, one_mul]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrest]
    have h1 := mul_le_mul_of_nonneg_left hx6 ha
    have h2 := mul_le_mul_of_nonneg_left hy6 hb
    have h3 := mul_le_mul_of_nonneg_left habs hqp
    have hC : a * ((qVal p : ℝ) * ((qVal p : ℝ) - 1)) + b * ((qVal p : ℝ) * ((qVal p : ℝ) - 1)) =
        (qVal p : ℝ) * ((qVal p : ℝ) - 1) := by rw [← add_mul, hab, one_mul]
    linarith

lemma restSumR_mkPtR_none {n : ℕ} (a b : ℝ) : restSumR (mkPtR (n := n) a b none) = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  simp only [restIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  simp [mkPtR, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega]

lemma restSumR_mkPtR_some {n : ℕ} (a b : ℝ) {k : Fin n} (hk : k ∈ restIdx n) :
    restSumR (mkPtR (n := n) a b (some k)) = 1 := by
  rw [restSumR, Finset.sum_eq_single k]
  · simp only [restIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp [mkPtR, show k.val ≠ 0 by omega, show k.val ≠ 1 by omega]
  · intro j hj hjk
    simp only [restIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [mkPtR, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega, show some k ≠ some j from fun h => hjk (Option.some.inj h).symm]
  · intro hnot; exact absurd hk hnot

lemma mem_rationalHull_iff_InHRep {n p : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) (x : Fin n → ℝ) :
    x ∈ OMA.S_arxiv_2601_22992.rationalHull (vertsHn n p) ↔ InHRep hn p x := by
  set S := OMA.S_arxiv_2601_22992.rationalHull (vertsHn n p)
  set q : ℝ := (qVal p : ℝ)
  have hq_ge : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast qVal_ge_three hp
  have hp_ge : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hq_eq : q = (p : ℝ) ^ 2 - (p : ℝ) + 1 := by
    have : p ≤ p ^ 2 := by nlinarith
    simp only [q, qVal]; push_cast [this]; ring
  have hq_pos : 0 < q := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hqp_pos : 0 < q - (p : ℝ) := by nlinarith
  have hqm1_pos : 0 < q - 1 := by linarith
  constructor
  · intro hx
    refine convexHull_min ?_ (convex_InHRep hn hp) hx
    rintro y ⟨w, hw, rfl⟩
    have check_none : ∀ (a b : ℚ),
        (fun i : Fin n => (mkPtQ a b none i : ℝ)) = mkPtR (a : ℝ) (b : ℝ) none :=
      fun a b => cast_mkPtQ a b none
    have hq_nn : (0 : ℝ) ≤ (qVal p : ℝ) := Nat.cast_nonneg _
    have hqm1_nn : (0 : ℝ) ≤ (qVal p : ℝ) - 1 := hqm1_pos.le
    have hroof_neg : ((qVal p : ℝ) - (p : ℝ)) * (qVal p : ℝ) +
        (p : ℝ) * ((qVal p : ℝ) - 1) * -(qVal p : ℝ) ≤ 0 := by
      have hfac : ((qVal p : ℝ) - (p : ℝ)) * (qVal p : ℝ) +
          (p : ℝ) * ((qVal p : ℝ) - 1) * -(qVal p : ℝ) = -((qVal p : ℝ) ^ 2) * ((p : ℝ) - 1) := by ring
      rw [hfac]
      have h1 : (0 : ℝ) ≤ (qVal p : ℝ) ^ 2 := sq_nonneg _
      have h2 : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith only [hp_ge]
      nlinarith only [h1, h2]
    have hq_qm1_nn : (0 : ℝ) ≤ (qVal p : ℝ) * ((qVal p : ℝ) - 1) := mul_nonneg hq_nn hqm1_nn
    simp only [vertsHn, vertsHnBase, Finset.mem_coe, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image] at hw
    rcases hw with (((hbase | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
    · rcases hbase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- u⁺ = (q, 0)
        change InHRep hn p _; dsimp only; rw [check_none]
        simp only [InHRep, restSumR_mkPtR_none, mkPtR, idx0, idx1, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by omega, Rat.cast_natCast, Rat.cast_zero, abs_of_nonneg hq_nn]
        exact ⟨fun j hj => by simp [restIdx] at hj; simp [show j.val ≠ 0 by omega, show j.val ≠ 1 by omega],
          by norm_num, by nlinarith, le_rfl, by linarith, by nlinarith⟩
      · -- u⁻ = (-q, 0)
        change InHRep hn p _; dsimp only; rw [check_none]
        simp only [InHRep, restSumR_mkPtR_none, mkPtR, idx0, idx1, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by omega, Rat.cast_neg, Rat.cast_natCast, Rat.cast_zero, abs_neg,
          abs_of_nonneg hq_nn]
        exact ⟨fun j hj => by simp [restIdx] at hj; simp [show j.val ≠ 0 by omega, show j.val ≠ 1 by omega],
          by norm_num, by nlinarith, le_rfl, by linarith, by nlinarith⟩
      · -- v⁺ = (q-1, 1)
        change InHRep hn p _; dsimp only; rw [check_none]
        simp only [InHRep, restSumR_mkPtR_none, mkPtR, idx0, idx1, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by omega, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one,
          abs_of_nonneg hqm1_nn]
        exact ⟨fun j hj => by simp [restIdx] at hj; simp [show j.val ≠ 0 by omega, show j.val ≠ 1 by omega],
          by norm_num, by nlinarith, by linarith, by linarith, by nlinarith⟩
      · -- v⁻ = (-(q-1), 1)
        change InHRep hn p _; dsimp only; rw [check_none]
        simp only [InHRep, restSumR_mkPtR_none, mkPtR, idx0, idx1, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by omega, Rat.cast_neg, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one,
          abs_neg, abs_of_nonneg hqm1_nn]
        exact ⟨fun j hj => by simp [restIdx] at hj; simp [show j.val ≠ 0 by omega, show j.val ≠ 1 by omega],
          by norm_num, by nlinarith, by linarith, by linarith, by nlinarith⟩
      · -- w = (0, q/p)
        change InHRep hn p _; dsimp only; rw [check_none]
        simp only [InHRep, restSumR_mkPtR_none, mkPtR, idx0, idx1, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by omega, Rat.cast_zero, Rat.cast_div, Rat.cast_natCast, abs_zero]
        have hqp_le : (qVal p : ℝ) / (p : ℝ) ≤ (qVal p : ℝ) := div_le_self hq_nn (by linarith)
        have hmul : (p : ℝ) * ((qVal p : ℝ) / (p : ℝ)) = (qVal p : ℝ) := mul_div_cancel₀ _ hp_pos.ne'
        have hmul2 : (p : ℝ) * ((qVal p : ℝ) - 1) * ((qVal p : ℝ) / (p : ℝ)) =
            (qVal p : ℝ) * ((qVal p : ℝ) - 1) := by
          calc (p : ℝ) * ((qVal p : ℝ) - 1) * ((qVal p : ℝ) / (p : ℝ))
              = ((qVal p : ℝ) - 1) * ((p : ℝ) * ((qVal p : ℝ) / (p : ℝ))) := by ring
            _ = (qVal p : ℝ) * ((qVal p : ℝ) - 1) := by rw [hmul]; ring
        exact ⟨fun j hj => by simp [restIdx] at hj; simp [show j.val ≠ 0 by omega, show j.val ≠ 1 by omega],
          by norm_num, by nlinarith, hq_nn, by linarith, by linarith⟩
      · -- a⁺ = (q, -q)
        change InHRep hn p _; dsimp only; rw [check_none]
        simp only [InHRep, restSumR_mkPtR_none, mkPtR, idx0, idx1, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by omega, Rat.cast_neg, Rat.cast_natCast, abs_of_nonneg hq_nn]
        exact ⟨fun j hj => by simp [restIdx] at hj; simp [show j.val ≠ 0 by omega, show j.val ≠ 1 by omega],
          by norm_num, by nlinarith, le_rfl, by linarith, by linarith only [hroof_neg, hq_qm1_nn]⟩
      · -- a⁻ = (-q, -q)
        change InHRep hn p _; dsimp only; rw [check_none]
        simp only [InHRep, restSumR_mkPtR_none, mkPtR, idx0, idx1, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by omega, Rat.cast_neg, Rat.cast_natCast, abs_neg,
          abs_of_nonneg hq_nn]
        exact ⟨fun j hj => by simp [restIdx] at hj; simp [show j.val ≠ 0 by omega, show j.val ≠ 1 by omega],
          by norm_num, by nlinarith, le_rfl, by linarith, by linarith only [hroof_neg, hq_qm1_nn]⟩
      · -- b⁺ = (q, -q - 1/p)
        change InHRep hn p _; dsimp only; rw [check_none]
        simp only [InHRep, restSumR_mkPtR_none, mkPtR, idx0, idx1, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by omega, Rat.cast_sub, Rat.cast_neg, Rat.cast_div, Rat.cast_one,
          Rat.cast_natCast, abs_of_nonneg hq_nn]
        have hmul : (p : ℝ) * (-(qVal p : ℝ) - 1 / (p : ℝ)) = -(p : ℝ) * (qVal p : ℝ) - 1 := by field_simp
        have hinv_pos : (0 : ℝ) < 1 / (p : ℝ) := by positivity
        have hstep : (p : ℝ) * ((qVal p : ℝ) - 1) * (-(qVal p : ℝ) - 1 / (p : ℝ)) ≤
            (p : ℝ) * ((qVal p : ℝ) - 1) * -(qVal p : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith only [hinv_pos]) (mul_nonneg hp_pos.le hqm1_nn)
        exact ⟨fun j hj => by simp [restIdx] at hj; simp [show j.val ≠ 0 by omega, show j.val ≠ 1 by omega],
          by norm_num, by linarith, le_rfl, by linarith, by linarith only [hstep, hroof_neg, hq_qm1_nn]⟩
      · -- b⁻ = (-q, -q - 1/p)
        change InHRep hn p _; dsimp only; rw [check_none]
        simp only [InHRep, restSumR_mkPtR_none, mkPtR, idx0, idx1, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by omega, Rat.cast_sub, Rat.cast_neg, Rat.cast_div, Rat.cast_one,
          Rat.cast_natCast, abs_neg, abs_of_nonneg hq_nn]
        have hmul : (p : ℝ) * (-(qVal p : ℝ) - 1 / (p : ℝ)) = -(p : ℝ) * (qVal p : ℝ) - 1 := by field_simp
        have hinv_pos : (0 : ℝ) < 1 / (p : ℝ) := by positivity
        have hstep : (p : ℝ) * ((qVal p : ℝ) - 1) * (-(qVal p : ℝ) - 1 / (p : ℝ)) ≤
            (p : ℝ) * ((qVal p : ℝ) - 1) * -(qVal p : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith only [hinv_pos]) (mul_nonneg hp_pos.le hqm1_nn)
        exact ⟨fun j hj => by simp [restIdx] at hj; simp [show j.val ≠ 0 by omega, show j.val ≠ 1 by omega],
          by norm_num, by linarith, le_rfl, by linarith, by linarith only [hstep, hroof_neg, hq_qm1_nn]⟩
    · -- ej = (0, 0, e_j)
      change InHRep hn p _; dsimp only; rw [cast_mkPtQ]
      simp only [InHRep, restSumR_mkPtR_some _ _ hj, mkPtR, idx0, idx1, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by omega, Rat.cast_zero, abs_zero]
      exact ⟨fun k hk => by simp [restIdx] at hk; simp [show k.val ≠ 0 by omega, show k.val ≠ 1 by omega]; split_ifs <;> norm_num,
        le_rfl, by nlinarith, hq_nn, by norm_num, by norm_num⟩
    · -- cj⁺ = (q, -q, e_j)
      change InHRep hn p _; dsimp only; rw [cast_mkPtQ]
      simp only [InHRep, restSumR_mkPtR_some _ _ hj, mkPtR, idx0, idx1, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by omega, Rat.cast_neg, Rat.cast_natCast, abs_of_nonneg hq_nn]
      exact ⟨fun k hk => by simp [restIdx] at hk; simp [show k.val ≠ 0 by omega, show k.val ≠ 1 by omega]; split_ifs <;> norm_num,
        le_rfl, by nlinarith, le_rfl, by linarith, by linarith only [hroof_neg]⟩
    · -- cj⁻ = (-q, -q, e_j)
      change InHRep hn p _; dsimp only; rw [cast_mkPtQ]
      simp only [InHRep, restSumR_mkPtR_some _ _ hj, mkPtR, idx0, idx1, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by omega, Rat.cast_neg, Rat.cast_natCast, abs_neg, abs_of_nonneg hq_nn]
      exact ⟨fun k hk => by simp [restIdx] at hk; simp [show k.val ≠ 0 by omega, show k.val ≠ 1 by omega]; split_ifs <;> norm_num,
        le_rfl, by nlinarith, le_rfl, by linarith, by linarith only [hroof_neg]⟩
  · -- Reverse direction: explicit convex combinations in 3 cases on x (idx1 hn)
    rintro ⟨hnn, hs_le, hlow, hx0_le, hx01_le, hroof⟩
    set s := restSumR x
    set x0 := x (idx0 hn)
    set x1 := x (idx1 hn)
    have hs_nn : 0 ≤ s := Finset.sum_nonneg hnn
    -- Vertices in S
    have hu_p : mkPtR q 0 none ∈ S := by
      simpa using mem_hull_of_mkPtQ (n := n) (p := p) (a := (qVal p : ℚ)) (b := 0) (j := none)
        (mem_vertsHn_of_base (by simp [vertsHnBase]))
    have hu_m : mkPtR (-q) 0 none ∈ S := by
      simpa using mem_hull_of_mkPtQ (n := n) (p := p) (a := -(qVal p : ℚ)) (b := 0) (j := none)
        (mem_vertsHn_of_base (by simp [vertsHnBase]))
    have hv_p : mkPtR (q - 1) 1 none ∈ S := by
      simpa using mem_hull_of_mkPtQ (n := n) (p := p) (a := (qVal p : ℚ) - 1) (b := 1) (j := none)
        (mem_vertsHn_of_base (by simp [vertsHnBase]))
    have hv_m : mkPtR (-(q - 1)) 1 none ∈ S := by
      simpa using mem_hull_of_mkPtQ (n := n) (p := p) (a := -((qVal p : ℚ) - 1)) (b := 1) (j := none)
        (mem_vertsHn_of_base (by simp [vertsHnBase]))
    have hw_v : mkPtR 0 (q / (p : ℝ)) none ∈ S := by
      simpa using mem_hull_of_mkPtQ (n := n) (p := p) (a := 0) (b := (qVal p : ℚ) / (p : ℚ)) (j := none)
        (mem_vertsHn_of_base (by simp [vertsHnBase]))
    have ha_p : mkPtR q (-q) none ∈ S := by
      simpa using mem_hull_of_mkPtQ (n := n) (p := p) (a := (qVal p : ℚ)) (b := -(qVal p : ℚ)) (j := none)
        (mem_vertsHn_of_base (by simp [vertsHnBase]))
    have ha_m : mkPtR (-q) (-q) none ∈ S := by
      simpa using mem_hull_of_mkPtQ (n := n) (p := p) (a := -(qVal p : ℚ)) (b := -(qVal p : ℚ)) (j := none)
        (mem_vertsHn_of_base (by simp [vertsHnBase]))
    have hb_p : mkPtR q (-q - 1 / (p : ℝ)) none ∈ S := by
      simpa using mem_hull_of_mkPtQ (n := n) (p := p) (a := (qVal p : ℚ)) (b := -(qVal p : ℚ) - 1 / (p : ℚ)) (j := none)
        (mem_vertsHn_of_base (by simp [vertsHnBase]))
    have hb_m : mkPtR (-q) (-q - 1 / (p : ℝ)) none ∈ S := by
      simpa using mem_hull_of_mkPtQ (n := n) (p := p) (a := -(qVal p : ℚ)) (b := -(qVal p : ℚ) - 1 / (p : ℚ)) (j := none)
        (mem_vertsHn_of_base (by simp [vertsHnBase]))
    have hej : ∀ j ∈ restIdx n, mkPtR 0 0 (some j) ∈ S := fun j hj => by
      simpa using mem_hull_of_mkPtQ (n := n) (p := p) (a := 0) (b := 0) (j := some j) (mem_vertsHn_ej hj)
    have hcj_p : ∀ j ∈ restIdx n, mkPtR q (-q) (some j) ∈ S := fun j hj => by
      simpa using mem_hull_of_mkPtQ (n := n) (p := p) (a := (qVal p : ℚ)) (b := -(qVal p : ℚ)) (j := some j)
        (mem_vertsHn_cjp hj)
    have hcj_m : ∀ j ∈ restIdx n, mkPtR (-q) (-q) (some j) ∈ S := fun j hj => by
      simpa using mem_hull_of_mkPtQ (n := n) (p := p) (a := -(qVal p : ℚ)) (b := -(qVal p : ℚ)) (j := some j)
        (mem_vertsHn_cjm hj)
    -- Helper: interpolating between ±a in coord 0
    have interp0 : ∀ (a b : ℝ) (j : Option (Fin n)) (u : ℝ),
        |u| ≤ a → 0 < a → mkPtR a b j ∈ S → mkPtR (-a) b j ∈ S → mkPtR u b j ∈ S := by
      intro a b j u hu ha hp_mem hm_mem
      have hlo : -a ≤ u := (abs_le.mp hu).1
      have hhi : u ≤ a := (abs_le.mp hu).2
      let θ : ℝ := (u + a) / (2 * a)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
      have hθ1 : 0 ≤ 1 - θ := by
        have : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith
      have heq : mkPtR u b j = θ • mkPtR a b j + (1 - θ) • mkPtR (-a) b j := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mkPtR]
        split_ifs
        · dsimp only [θ]; field_simp; ring
        · ring
        · ring
        · ring
      rw [heq]
      exact mem_convexHull_two hp_mem hm_mem hθ0 hθ1 (by ring)
    by_cases hA : x1 ≤ -q
    · -- Case A: Region W_n
      have hpt_a : mkPtR x0 (-q) none ∈ S := interp0 q (-q) none x0 hx0_le hq_pos ha_p ha_m
      have hpt_b : mkPtR x0 (-q - 1 / (p : ℝ)) none ∈ S :=
        interp0 q (-q - 1 / (p : ℝ)) none x0 hx0_le hq_pos hb_p hb_m
      have hpt_c : ∀ j ∈ restIdx n, mkPtR x0 (-q) (some j) ∈ S := fun j hj =>
        interp0 q (-q) (some j) x0 hx0_le hq_pos (hcj_p j hj) (hcj_m j hj)
      let t₁ : ℝ := -(p : ℝ) * (x1 + q)
      let t₂ : ℝ := 1 - s + (p : ℝ) * (x1 + q)
      have ht₁ : 0 ≤ t₁ := by nlinarith
      have ht₂ : 0 ≤ t₂ := by dsimp only [t₂]; linarith
      have hsum : t₁ + t₂ + ∑ j ∈ restIdx n, x j = 1 := by dsimp only [t₁, t₂, s, restSumR]; ring
      have heq : x = t₁ • mkPtR x0 (-q - 1 / (p : ℝ)) none + t₂ • mkPtR x0 (-q) none +
          ∑ j ∈ restIdx n, x j • mkPtR x0 (-q) (some j) := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        by_cases hi0 : i.val = 0
        · have hi : i = idx0 hn := Fin.ext hi0
          subst hi
          change x0 = _
          simp only [mkPtR, idx0, ↓reduceIte, ← Finset.sum_mul]
          have hsum_s : t₁ + t₂ + s = 1 := hsum
          calc x0 = (t₁ + t₂ + s) * x0 := by rw [hsum_s, one_mul]
            _ = t₁ * x0 + t₂ * x0 + (∑ j ∈ restIdx n, x j) * x0 := by dsimp only [s, restSumR]; ring
        · by_cases hi1 : i.val = 1
          · have hi : i = idx1 hn := Fin.ext hi1
            subst hi
            change x1 = _
            simp only [mkPtR, idx1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, ← Finset.sum_mul]
            have hs_eq : ∑ j ∈ restIdx n, x j = s := rfl
            rw [hs_eq]
            dsimp only [t₁, t₂]
            field_simp
            ring
          · have hi_r : i ∈ restIdx n := by simp [restIdx]; omega
            simp only [mkPtR, hi0, hi1, reduceCtorEq, ↓reduceIte, mul_zero, zero_add, add_zero]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji
              simp [show some j ≠ some i from fun h => hji (Option.some.inj h)]
            · intro hnot; exact absurd hi_r hnot
      rw [heq]
      exact mem_convexHull_two_add_sum hpt_b hpt_a hpt_c ht₁ ht₂ hnn hsum
    · push Not at hA
      by_cases hB : x1 ≤ 0
      · -- Case B: Region M_n (-q < x1 ≤ 0)
        let α : ℝ := -x1 / q
        have hα0 : 0 ≤ α := div_nonneg (by linarith) hq_pos.le
        have hα1 : α ≤ 1 := (div_le_one hq_pos).mpr (by linarith)
        by_cases hB1 : s ≤ α
        · -- Subcase B1: s ≤ α
          have hpt_u : mkPtR x0 0 none ∈ S := interp0 q 0 none x0 hx0_le hq_pos hu_p hu_m
          have hpt_a : mkPtR x0 (-q) none ∈ S := interp0 q (-q) none x0 hx0_le hq_pos ha_p ha_m
          have hpt_c : ∀ j ∈ restIdx n, mkPtR x0 (-q) (some j) ∈ S := fun j hj =>
            interp0 q (-q) (some j) x0 hx0_le hq_pos (hcj_p j hj) (hcj_m j hj)
          have hsum : (1 - α) + (α - s) + ∑ j ∈ restIdx n, x j = 1 := by dsimp only [s, restSumR]; ring
          have heq : x = (1 - α) • mkPtR x0 0 none + (α - s) • mkPtR x0 (-q) none +
              ∑ j ∈ restIdx n, x j • mkPtR x0 (-q) (some j) := by
            ext i
            simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
            by_cases hi0 : i.val = 0
            · have hi : i = idx0 hn := Fin.ext hi0; subst hi
              change x0 = _
              simp only [mkPtR, idx0, ↓reduceIte, ← Finset.sum_mul]
              have hsum_s : (1 - α) + (α - s) + s = 1 := hsum
              calc x0 = ((1 - α) + (α - s) + s) * x0 := by rw [hsum_s, one_mul]
                _ = (1 - α) * x0 + (α - s) * x0 + (∑ j ∈ restIdx n, x j) * x0 := by
                    dsimp only [s, restSumR]; ring
            · by_cases hi1 : i.val = 1
              · have hi : i = idx1 hn := Fin.ext hi1; subst hi
                change x1 = _
                simp only [mkPtR, idx1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, mul_zero, zero_add,
                  ← Finset.sum_mul]
                have hs_eq : ∑ j ∈ restIdx n, x j = s := rfl
                rw [hs_eq]
                dsimp only [α]; field_simp; ring
              · have hi_r : i ∈ restIdx n := by simp [restIdx]; omega
                simp only [mkPtR, hi0, hi1, reduceCtorEq, ↓reduceIte, mul_zero, zero_add, add_zero]
                rw [Finset.sum_eq_single i]
                · simp
                · intro j _ hji; simp [show some j ≠ some i from fun h => hji (Option.some.inj h)]
                · intro hnot; exact absurd hi_r hnot
          rw [heq]
          exact mem_convexHull_two_add_sum hpt_u hpt_a hpt_c (by linarith) (by linarith) hnn hsum
        · -- Subcase B2: α < s
          push Not at hB1
          have hs_pos : 0 < s := lt_of_le_of_lt hα0 hB1
          let R : ℝ := 1 - s + α
          have hR_nn : 0 ≤ R := by dsimp only [R]; linarith
          by_cases hR0 : R = 0
          · -- s = 1, α = 0 => x1 = 0, x0 = 0
            have hs1 : s = 1 := by dsimp only [R] at hR0; linarith
            have hαz : α = 0 := by dsimp only [R] at hR0; linarith
            have hx1z : x1 = 0 := by
              have : -x1 = 0 := (div_eq_zero_iff.mp hαz).resolve_right hq_pos.ne'
              linarith
            have hx0z : x0 = 0 := by
              have : |x0| ≤ 0 := by rw [hs1, hx1z] at hx01_le; linarith
              exact abs_nonpos_iff.mp this
            have heq : x = ∑ j ∈ restIdx n, x j • mkPtR 0 0 (some j) := by
              ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              by_cases hi0 : i.val = 0
              · have hi : i = idx0 hn := Fin.ext hi0; subst hi
                change x0 = _; rw [hx0z]; simp [mkPtR, idx0]
              · by_cases hi1 : i.val = 1
                · have hi : i = idx1 hn := Fin.ext hi1; subst hi
                  change x1 = _; rw [hx1z]; simp [mkPtR, idx1, show (1 : ℕ) ≠ 0 by omega]
                · have hi_r : i ∈ restIdx n := by simp [restIdx]; omega
                  rw [Finset.sum_eq_single i]
                  · simp [mkPtR, hi0, hi1]
                  · intro j _ hji; simp [mkPtR, hi0, hi1, show some j ≠ some i from fun h => hji (Option.some.inj h)]
                  · intro hnot; exact absurd hi_r hnot
            rw [heq]
            exact (convex_convexHull ℝ _).sum_mem hnn hs1 hej
          · have hR_pos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hR0)
            let u0 : ℝ := x0 / R
            have hu0_le : |u0| ≤ q := by
              rw [abs_div, abs_of_pos hR_pos, div_le_iff₀ hR_pos]
              have hqR : q * R = q * (1 - s) - x1 := by
                dsimp only [R, α]; field_simp; ring
              linarith
            have hpt_u : mkPtR u0 0 none ∈ S := interp0 q 0 none u0 hu0_le hq_pos hu_p hu_m
            have hpt_c : ∀ j ∈ restIdx n, mkPtR u0 (-q) (some j) ∈ S := fun j hj =>
              interp0 q (-q) (some j) u0 hu0_le hq_pos (hcj_p j hj) (hcj_m j hj)
            let pt_e : Fin n → Fin n → ℝ := fun j =>
              (α / s) • mkPtR u0 (-q) (some j) + ((s - α) / s) • mkPtR 0 0 (some j)
            have hpt_e : ∀ j ∈ restIdx n, pt_e j ∈ S := fun j hj =>
              mem_convexHull_two (hpt_c j hj) (hej j hj) (div_nonneg hα0 hs_pos.le)
                (div_nonneg (by linarith) hs_pos.le) (by field_simp; ring)
            have heq : x = (1 - s) • mkPtR u0 0 none + ∑ j ∈ restIdx n, x j • pt_e j := by
              ext i; simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, pt_e]
              by_cases hi0 : i.val = 0
              · have hi : i = idx0 hn := Fin.ext hi0; subst hi
                change x0 = _
                simp only [mkPtR, idx0, ↓reduceIte, mul_zero, add_zero, ← Finset.sum_mul]
                have hs_eq : ∑ j ∈ restIdx n, x j = s := rfl
                rw [hs_eq]
                dsimp only [u0]
                have hneR : R ≠ 0 := hR_pos.ne'
                have hnes : s ≠ 0 := hs_pos.ne'
                field_simp [hneR, hnes]
                rfl
              · by_cases hi1 : i.val = 1
                · have hi : i = idx1 hn := Fin.ext hi1; subst hi
                  change x1 = _
                  simp only [mkPtR, idx1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, mul_zero,
                    zero_add, add_zero, ← Finset.sum_mul]
                  have hs_eq : ∑ j ∈ restIdx n, x j = s := rfl
                  rw [hs_eq]
                  dsimp only [α]
                  have hnes : s ≠ 0 := hs_pos.ne'
                  field_simp [hnes, hq_pos.ne']
                · have hi_r : i ∈ restIdx n := by simp [restIdx]; omega
                  simp only [mkPtR, hi0, hi1, reduceCtorEq, ↓reduceIte, mul_zero, zero_add]
                  rw [Finset.sum_eq_single i]
                  · simp only [↓reduceIte, mul_one]; field_simp [hs_pos.ne']; ring
                  · intro j _ hji
                    simp [show some j ≠ some i from fun h => hji (Option.some.inj h)]
                  · intro hnot; exact absurd hi_r hnot
            rw [heq]
            exact mem_convexHull_add_sum hpt_u hpt_e (by linarith) hnn (by dsimp only [s, restSumR]; ring)
      · -- Case C: Region P_n (x1 > 0)
        push Not at hB
        by_cases hs1 : s = 1
        · exfalso
          have : |x0| + x1 ≤ 0 := by rw [hs1] at hx01_le; linarith
          linarith [abs_nonneg x0]
        · have h1ms_pos : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs_le hs1)
          let X0 : ℝ := x0 / (1 - s)
          let X1 : ℝ := x1 / (1 - s)
          have hX1_pos : 0 < X1 := div_pos hB h1ms_pos
          have hX01 : |X0| + X1 ≤ q := by
            have : (|x0| + x1) / (1 - s) ≤ q := (div_le_iff₀ h1ms_pos).mpr (by linarith)
            simpa [X0, X1, abs_div, abs_of_pos h1ms_pos, add_div] using this
          have hXroof : (q - (p : ℝ)) * |X0| + (p : ℝ) * (q - 1) * X1 ≤ q * (q - 1) := by
            have : ((q - (p : ℝ)) * |x0| + (p : ℝ) * (q - 1) * x1) / (1 - s) ≤ q * (q - 1) :=
              (div_le_iff₀ h1ms_pos).mpr (by linarith)
            have heq : ((q - (p : ℝ)) * |x0| + (p : ℝ) * (q - 1) * x1) / (1 - s) =
                (q - (p : ℝ)) * |X0| + (p : ℝ) * (q - 1) * X1 := by
              simp only [X0, X1, abs_div, abs_of_pos h1ms_pos]; ring
            linarith
          -- Show mkPtR X0 X1 none ∈ S
          have hP_mem : mkPtR X0 X1 none ∈ S := by
            by_cases hX1_le : X1 ≤ 1
            · -- Subcase C1: bottom trapezoid (0 < X1 ≤ 1)
              have hqt_pos : 0 < q - X1 := by linarith
              let u0 := X0 * q / (q - X1)
              let v0 := X0 * (q - 1) / (q - X1)
              have hu0_le : |u0| ≤ q := by
                rw [abs_div, abs_mul, abs_of_pos hq_pos, abs_of_pos hqt_pos, div_le_iff₀ hqt_pos]
                nlinarith
              have hv0_le : |v0| ≤ q - 1 := by
                rw [abs_div, abs_mul, abs_of_pos hqm1_pos, abs_of_pos hqt_pos, div_le_iff₀ hqt_pos]
                nlinarith
              have hpu : mkPtR u0 0 none ∈ S := interp0 q 0 none u0 hu0_le hq_pos hu_p hu_m
              have hpv : mkPtR v0 1 none ∈ S := interp0 (q - 1) 1 none v0 hv0_le hqm1_pos hv_p hv_m
              have heq : mkPtR (n := n) X0 X1 none = (1 - X1) • mkPtR (n := n) u0 0 none + X1 • mkPtR (n := n) v0 1 none := by
                ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mkPtR]
                split_ifs
                · dsimp only [u0, v0]; field_simp; ring
                · ring
                · ring
                · ring
              rw [heq]
              exact mem_convexHull_two hpu hpv (by linarith) hX1_pos.le (by ring)
            · -- Subcase C2: top triangle (1 < X1 ≤ q/p)
              push Not at hX1_le
              have hX1_top : (p : ℝ) * X1 ≤ q := by
                have h1 : (0 : ℝ) ≤ (q - (p : ℝ)) * |X0| := mul_nonneg hqp_pos.le (abs_nonneg X0)
                have h2 : ((p : ℝ) * X1) * (q - 1) ≤ q * (q - 1) := by linarith only [hXroof, h1]
                exact le_of_mul_le_mul_right h2 hqm1_pos
              let t : ℝ := (p : ℝ) * (X1 - 1) / (q - (p : ℝ))
              have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hp_pos.le (by linarith only [hX1_le])) hqp_pos.le
              have ht1 : t ≤ 1 := (div_le_one hqp_pos).mpr (by linarith only [hX1_top])
              by_cases h1mt : 1 - t = 0
              · have hX1_eq : X1 = q / (p : ℝ) := by
                  have ht_eq : t = 1 := by linarith only [h1mt]
                  have := (div_eq_one_iff_eq hqp_pos.ne').mp ht_eq
                  rw [eq_div_iff hp_pos.ne']; linarith only [this]
                have hX0_eq : X0 = 0 := by
                  rw [hX1_eq] at hXroof
                  have hmul : (p : ℝ) * (q - 1) * (q / (p : ℝ)) = q * (q - 1) := by
                    field_simp
                  have h1 : (q - (p : ℝ)) * |X0| ≤ 0 := by linarith only [hXroof, hmul]
                  have h2 : |X0| ≤ 0 := nonpos_of_mul_nonpos_right h1 hqp_pos
                  exact abs_nonpos_iff.mp h2
                rw [hX0_eq, hX1_eq]; exact hw_v
              · have h1mt_pos : 0 < 1 - t := lt_of_le_of_ne (by linarith) (Ne.symm h1mt)
                let v0 : ℝ := X0 / (1 - t)
                have hv0_le : |v0| ≤ q - 1 := by
                  rw [abs_div, abs_of_pos h1mt_pos, div_le_iff₀ h1mt_pos]
                  have h1mt_val : 1 - t = (q - (p : ℝ) * X1) / (q - (p : ℝ)) := by
                    dsimp only [t]; field_simp; ring
                  rw [h1mt_val, ← mul_div_assoc, le_div_iff₀ hqp_pos]
                  linarith
                have hpv : mkPtR v0 1 none ∈ S := interp0 (q - 1) 1 none v0 hv0_le hqm1_pos hv_p hv_m
                have heq : mkPtR (n := n) X0 X1 none = t • mkPtR (n := n) 0 (q / (p : ℝ)) none + (1 - t) • mkPtR (n := n) v0 1 none := by
                  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mkPtR]
                  split_ifs
                  · dsimp only [v0]; field_simp; ring
                  · dsimp only [t]; field_simp; ring
                  · ring
                  · ring
                rw [heq]
                exact mem_convexHull_two hw_v hpv ht0 h1mt_pos.le (by ring)
          have heq : x = (1 - s) • mkPtR X0 X1 none + ∑ j ∈ restIdx n, x j • mkPtR 0 0 (some j) := by
            ext i; simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
            by_cases hi0 : i.val = 0
            · have hi : i = idx0 hn := Fin.ext hi0; subst hi
              simp only [mkPtR, idx0, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
              dsimp only [X0]; exact (mul_div_cancel₀ _ h1ms_pos.ne').symm
            · by_cases hi1 : i.val = 1
              · have hi : i = idx1 hn := Fin.ext hi1; subst hi
                simp only [mkPtR, idx1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, mul_zero,
                  Finset.sum_const_zero, add_zero]
                dsimp only [X1]; exact (mul_div_cancel₀ _ h1ms_pos.ne').symm
              · have hi_r : i ∈ restIdx n := by simp [restIdx]; omega
                simp only [mkPtR, hi0, hi1, reduceCtorEq, ↓reduceIte, mul_zero, zero_add]
                rw [Finset.sum_eq_single i]
                · simp
                · intro j _ hji; simp [show some j ≠ some i from fun h => hji (Option.some.inj h)]
                · intro hnot; exact absurd hi_r hnot
          rw [heq]
          exact mem_convexHull_add_sum hP_mem hej h1ms_pos.le hnn (by dsimp only [s, restSumR]; ring)

/-! ## Part 5: Exact 2D pentagon identity `L_P(m) + L_ℓ(m)` and 3-slice lattice count -/

lemma sum_ceil_div (a Q R : ℕ) (ha : 0 < a) (hR : R ≤ a) :
    ∑ j ∈ Finset.Icc 1 (a * Q + R), ((j + a - 1) / a) =
      a * (Q * (Q + 1) / 2) + R * (Q + 1) := by
  induction Q generalizing R with
  | zero =>
    simp only [mul_zero, zero_add, Nat.zero_div, mul_one]
    have hconst : ∀ j ∈ Finset.Icc 1 R, (j + a - 1) / a = 1 := fun j hj => by
      simp only [Finset.mem_Icc] at hj
      have h1 : 1 * a ≤ j + a - 1 := by omega
      have h2 : j + a - 1 < 2 * a := by omega
      exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul ha).mpr h2))
        ((Nat.le_div_iff_mul_le ha).mpr h1)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc]
    simp
  | succ Q ih =>
    have hmul : a * (Q + 1) = a * Q + a := by ring
    have hsplit : Finset.Icc 1 (a * (Q + 1) + R) =
        Finset.Icc 1 (a * Q + a) ∪ Finset.Icc (a * Q + a + 1) (a * (Q + 1) + R) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (a * Q + a))
        (Finset.Icc (a * Q + a + 1) (a * (Q + 1) + R)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, ih a le_rfl]
    have hconst : ∀ j ∈ Finset.Icc (a * Q + a + 1) (a * (Q + 1) + R),
        (j + a - 1) / a = Q + 2 := fun j hj => by
      simp only [Finset.mem_Icc] at hj
      have h1 : (Q + 2) * a ≤ j + a - 1 := by
        have : (Q + 2) * a = a * Q + a + a := by ring
        omega
      have h2 : j + a - 1 < (Q + 3) * a := by
        have : (Q + 3) * a = a * Q + a + a + a := by ring
        omega
      exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul ha).mpr h2))
        ((Nat.le_div_iff_mul_le ha).mpr h1)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    have hlen : a * (Q + 1) + R + 1 - (a * Q + a + 1) = R := by omega
    rw [hlen]
    have heven1 : 2 ∣ Q * (Q + 1) := Nat.even_mul_succ_self Q |>.two_dvd
    have heven2 : 2 ∣ (Q + 1) * (Q + 1 + 1) := Nat.even_mul_succ_self (Q + 1) |>.two_dvd
    have htri : (Q + 1) * (Q + 1 + 1) / 2 = Q * (Q + 1) / 2 + (Q + 1) := by
      zify [heven1, heven2]
      have h1 : 2 * ((Q + 1) * (Q + 1 + 1) / 2) = (Q + 1) * (Q + 1 + 1) :=
        Nat.mul_div_cancel' heven2
      have h2 : 2 * (Q * (Q + 1) / 2) = Q * (Q + 1) :=
        Nat.mul_div_cancel' heven1
      linarith
    rw [htri]; ring

/-- Count of integer points `(x0, x1)` in the upper pentagon `x1 > 0` of `m • P`. -/
def upperPentagonCount (p m : ℕ) : ℕ :=
  let q := qVal p
  (∑ y ∈ Finset.Icc 1 m, (2 * (m * q - y) + 1)) +
  (∑ j ∈ Finset.Icc 1 ((m * (p - 1) ^ 2) / p),
    (2 * (m * (q - 1) - (p + 1) * j - (j + (p - 1) - 1) / (p - 1)) + 1))

lemma upperPentagonCount_add_div {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    (upperPentagonCount p m : ℚ) + ((m / p : ℕ) : ℚ) =
      ((p : ℚ) ^ 3 - (p : ℚ) ^ 2 + (p : ℚ)) * (m : ℚ) ^ 2 +
      ((p : ℚ) ^ 2 - (p : ℚ) + 3 - 2 * (qVal p : ℚ)) * (m : ℚ) := by
  set q := qVal p
  set a := p - 1
  have ha_pos : 0 < a := by omega
  have hp_pos : 0 < p := by omega
  have hq_ge : 3 ≤ q := qVal_ge_three hp
  have hq1 : q - 1 = p * a := qVal_sub_one hp
  have hq_nat : q = p ^ 2 - p + 1 := rfl
  -- Write m = p * K + r with 0 ≤ r < p
  set K := m / p
  set r := m % p
  have hm_eq : m = p * K + r := (Nat.div_add_mod m p).symm
  have hr_lt : r < p := Nat.mod_lt m hp_pos
  -- Exact value of J = (m * a^2) / p
  have haZ : (a : ℤ) = (p : ℤ) - 1 := by omega
  have hJ_eq : (m * a ^ 2) / p = K * a ^ 2 + r * (p - 2) := by
    have hmul : m * a ^ 2 = p * (K * a ^ 2 + r * (p - 2)) + r := by
      rw [hm_eq]; zify [show 2 ≤ p by omega]; rw [haZ]; ring
    rw [hmul, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hr_lt, add_zero]
  set J := (m * a ^ 2) / p
  -- Check nonnegativity inside each summand of upperPentagonCount
  have hsub1 : ∀ y ∈ Finset.Icc 1 m, y ≤ m * q := fun y hy => by
    simp only [Finset.mem_Icc] at hy; nlinarith
  have hsub2 : ∀ j ∈ Finset.Icc 1 J, (p + 1) * j + (j + a - 1) / a ≤ m * (q - 1) := fun j hj => by
    simp only [Finset.mem_Icc] at hj
    have hceil : a * ((j + a - 1) / a) ≤ j + a - 1 := Nat.mul_div_le (j + a - 1) a
    have hj_bound : p * j ≤ m * a ^ 2 := by
      have : p * J ≤ m * a ^ 2 := Nat.mul_div_le (m * a ^ 2) p
      nlinarith
    have h_exact : a * ((j + a - 1) / a) < j + a := by
      have := Nat.mul_div_le (j + a - 1) a; omega
    have h_key : p ^ 2 * j ≤ a * (m * (q - 1)) := by
      rw [hq1]; nlinarith
    have h_lhs : a * ((p + 1) * j + (j + a - 1) / a) < a * (m * (q - 1)) + a := by
      have h1 : a * (p + 1) + 1 = p ^ 2 := by zify; rw [haZ]; ring
      nlinarith
    exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_left ha_pos).mp (by linarith))
  have hsum_Icc_nat : ∀ N : ℕ, ∑ y ∈ Finset.Icc 1 N, (y : ℚ) = (N : ℚ) * ((N : ℚ) + 1) / 2 := by
    intro N
    have h1 : ∑ y ∈ Finset.range (N + 1), (y : ℚ) = (N : ℚ) * ((N : ℚ) + 1) / 2 := by
      induction N with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have h2 : Finset.Icc 1 N = (Finset.range (N + 1)).erase 0 := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega
    rw [h2, Finset.sum_erase_eq_sub (Finset.mem_range.mpr (Nat.succ_pos N))]
    simpa using h1
  -- Evaluate sum 1 in ℚ
  have hsum1 : ((∑ y ∈ Finset.Icc 1 m, (2 * (m * q - y) + 1) : ℕ) : ℚ) =
      (2 * (q : ℚ) - 1) * (m : ℚ) ^ 2 := by
    push_cast
    have hterm : ∀ y ∈ Finset.Icc 1 m,
        (2 * ((m * q - y : ℕ) : ℚ) + 1) = 2 * (m : ℚ) * (q : ℚ) + 1 - 2 * (y : ℚ) := fun y hy => by
      rw [Nat.cast_sub (hsub1 y hy)]; push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        nsmul_eq_mul, ← Finset.mul_sum, hsum_Icc_nat m, show m + 1 - 1 = m by omega]
    ring
  -- Evaluate sum 2 in ℚ using sum_ceil_div
  have hsum2 : ((∑ j ∈ Finset.Icc 1 J,
      (2 * (m * (q - 1) - (p + 1) * j - (j + a - 1) / a) + 1) : ℕ) : ℚ) =
      (2 * (m : ℚ) * ((q : ℚ) - 1) + 1) * (J : ℚ) -
      ((p : ℚ) + 1) * (J : ℚ) * ((J : ℚ) + 1) -
      2 * ((∑ j ∈ Finset.Icc 1 J, ((j + a - 1) / a) : ℕ) : ℚ) := by
    push_cast
    have hterm : ∀ j ∈ Finset.Icc 1 J,
        (2 * (((m * (q - 1) - (p + 1) * j - (j + a - 1) / a : ℕ) : ℚ)) + 1) =
        (2 * (m : ℚ) * ((q : ℚ) - 1) + 1) - 2 * ((p : ℚ) + 1) * (j : ℚ) -
          2 * (((j + a - 1) / a : ℕ) : ℚ) := fun j hj => by
      have hle := hsub2 j hj
      have hle1 : (p + 1) * j ≤ m * (q - 1) := le_trans (Nat.le_add_right _ _) hle
      have hle2 : (j + a - 1) / a ≤ m * (q - 1) - (p + 1) * j := Nat.le_sub_of_add_le' hle
      rw [Nat.cast_sub hle2, Nat.cast_sub hle1]
      push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ q)]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
        hsum_Icc_nat J, show J + 1 - 1 = J by omega]
    ring
  -- Evaluate the ceiling sum by cases r = 0 vs r ≥ 1
  have hceil_sum : ((∑ j ∈ Finset.Icc 1 J, ((j + a - 1) / a) : ℕ) : ℚ) =
      (a : ℚ) * ((K : ℚ) * (a : ℚ) + (r : ℚ) - 1) * ((K : ℚ) * (a : ℚ) + (r : ℚ)) / 2 +
      ((a : ℚ) - (r : ℚ)) * ((K : ℚ) * (a : ℚ) + (r : ℚ)) := by
    by_cases hr0 : r = 0
    · have hJ0 : J = a * (K * a) + 0 := by rw [hJ_eq, hr0]; ring
      rw [hJ0, sum_ceil_div a (K * a) 0 ha_pos (Nat.zero_le a)]
      have hev : 2 ∣ (K * a) * (K * a + 1) := Nat.even_mul_succ_self (K * a) |>.two_dvd
      have hdiv2 : (((K * a) * (K * a + 1) / 2 : ℕ) : ℚ) =
          ((K : ℚ) * (a : ℚ)) * ((K : ℚ) * (a : ℚ) + 1) / 2 := by
        have h1 : (2 : ℚ) * (((K * a) * (K * a + 1) / 2 : ℕ) : ℚ) =
            ((K : ℚ) * (a : ℚ)) * ((K : ℚ) * (a : ℚ) + 1) := by
          exact_mod_cast Nat.mul_div_cancel' hev
        linarith
      rw [hr0]; push_cast; rw [hdiv2]; ring
    · have hQr : J = a * (K * a + r - 1) + (a - r) := by
        rw [hJ_eq]
        zify [show 2 ≤ p by omega, show r ≤ a by omega, show 1 ≤ K * a + r by omega]
        rw [haZ]; ring
      rw [hQr, sum_ceil_div a (K * a + r - 1) (a - r) ha_pos (Nat.sub_le a r)]
      set Q := K * a + r - 1
      have hev : 2 ∣ Q * (Q + 1) := Nat.even_mul_succ_self Q |>.two_dvd
      have hdiv2 : ((Q * (Q + 1) / 2 : ℕ) : ℚ) = (Q : ℚ) * ((Q : ℚ) + 1) / 2 := by
        have h1 : (2 : ℚ) * ((Q * (Q + 1) / 2 : ℕ) : ℚ) = (Q : ℚ) * ((Q : ℚ) + 1) := by
          exact_mod_cast Nat.mul_div_cancel' hev
        linarith
      have hQcast : (Q : ℚ) = (K : ℚ) * (a : ℚ) + (r : ℚ) - 1 := by
        dsimp only [Q]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hRcast : ((a - r : ℕ) : ℚ) = (a : ℚ) - (r : ℚ) := Nat.cast_sub (by omega)
      push_cast; rw [hdiv2, hQcast, hRcast]; ring
  -- Now substitute everything into `ring`!
  have ha_cast : (a : ℚ) = (p : ℚ) - 1 := Nat.cast_sub (by omega)
  have hq_cast : (q : ℚ) = (p : ℚ) ^ 2 - (p : ℚ) + 1 := by
    have : p ≤ p ^ 2 := by nlinarith
    simp only [q, qVal]; push_cast [this]; ring
  have hm_cast : (m : ℚ) = (p : ℚ) * (K : ℚ) + (r : ℚ) := by exact_mod_cast hm_eq
  have hJ_cast : (J : ℚ) = (K : ℚ) * ((p : ℚ) - 1) ^ 2 + (r : ℚ) * ((p : ℚ) - 2) := by
    rw [hJ_eq]
    have hp2 : ((p - 2 : ℕ) : ℚ) = (p : ℚ) - 2 := Nat.cast_sub (by omega)
    push_cast; rw [ha_cast, hp2]
  simp only [upperPentagonCount, Nat.cast_add]
  rw [hsum1, hsum2, hceil_sum, ha_cast, hJ_cast, hq_cast, hm_cast]
  ring

/-- Helper: integer interval cardinality `{x : ℤ | -B ≤ x ∧ x ≤ B}.ncard = 2 * B + 1` for `B : ℕ`. -/
lemma ncard_abs_le_nat (B : ℕ) :
    ({x : ℤ | |x| ≤ (B : ℤ)} : Set ℤ).ncard = 2 * B + 1 := by
  have hset : ({x : ℤ | |x| ≤ (B : ℤ)} : Set ℤ) = ((Finset.Icc (-(B : ℤ)) (B : ℤ) : Finset ℤ) : Set ℤ) := by
    ext x; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc, abs_le]
  rw [hset, Set.ncard_coe_finset, Int.card_Icc]
  omega

lemma roof_ineq_iff {p : ℕ} (hp : 2 ≤ p) (m j : ℕ) (x : ℤ)
    (hj1 : 1 ≤ j) (hjJ : j ≤ (m * (p - 1) ^ 2) / p) :
    let qN := qVal p
    let q : ℤ := (qN : ℤ)
    ((q - (p : ℤ)) * |x| + (p : ℤ) * (q - 1) * ((m : ℤ) + (j : ℤ)) ≤ q * (q - 1) * (m : ℤ) ↔
     |x| ≤ ((m * (qN - 1) - (p + 1) * j - (j + (p - 1) - 1) / (p - 1) : ℕ) : ℤ)) := by
  dsimp only
  set qN := qVal p
  set q : ℤ := (qN : ℤ)
  have hqN : 3 ≤ qN := qVal_ge_three hp
  have hq1 : qN - 1 = p * (p - 1) := qVal_sub_one hp
  have hqp : qN - p = (p - 1) ^ 2 := qVal_sub_p hp
  have ha_pos : 0 < p - 1 := by omega
  have hp_le_qN : p ≤ qN := by
    have h1 : p ≤ p ^ 2 := by nlinarith
    have h2 : p ≤ p ^ 2 - p + 1 := by zify [h1]; nlinarith
    exact h2
  have hqpZ : q - (p : ℤ) = ((p - 1 : ℕ) : ℤ) ^ 2 := by
    have h1 : q - (p : ℤ) = ((qN - p : ℕ) : ℤ) := by omega
    rw [h1, hqp]; push_cast; ring
  have hq1Z : q - 1 = (p : ℤ) * ((p - 1 : ℕ) : ℤ) := by
    have h1 : q - 1 = ((qN - 1 : ℕ) : ℤ) := by omega
    rw [h1, hq1]; push_cast; ring
  have hmul_sub : (p - 1) * ((j + (p - 1) - 1) / (p - 1)) ≤ j + (p - 1) - 1 :=
    Nat.mul_div_le _ _
  have hsub_ok : (p + 1) * j + (j + (p - 1) - 1) / (p - 1) ≤ m * (qN - 1) := by
    have hj_bound : p * j ≤ m * (p - 1) ^ 2 := by
      have := Nat.mul_div_le (m * (p - 1) ^ 2) p; nlinarith
    have h_exact : (p - 1) * ((j + (p - 1) - 1) / (p - 1)) < j + (p - 1) := by omega
    have h_key : p ^ 2 * j ≤ (p - 1) * (m * (qN - 1)) := by
      rw [hq1]
      calc p ^ 2 * j = p * (p * j) := by ring
        _ ≤ p * (m * (p - 1) ^ 2) := Nat.mul_le_mul_left p hj_bound
        _ = (p - 1) * (m * (p * (p - 1))) := by ring
    have h1 : (p - 1) * (p + 1) + 1 = p ^ 2 := by zify [show 1 ≤ p by omega]; ring
    have h_lhs : (p - 1) * ((p + 1) * j + (j + (p - 1) - 1) / (p - 1)) <
        (p - 1) * (m * (qN - 1)) + (p - 1) := by
      calc (p - 1) * ((p + 1) * j + (j + (p - 1) - 1) / (p - 1))
          = (p - 1) * (p + 1) * j + (p - 1) * ((j + (p - 1) - 1) / (p - 1)) := by ring
        _ < (p - 1) * (p + 1) * j + (j + (p - 1)) := Nat.add_lt_add_left h_exact _
        _ = ((p - 1) * (p + 1) + 1) * j + (p - 1) := by ring
        _ = p ^ 2 * j + (p - 1) := by rw [h1]
        _ ≤ (p - 1) * (m * (qN - 1)) + (p - 1) := Nat.add_le_add_right h_key _
    exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_left ha_pos).mp (by linarith))
  have hle1 : (p + 1) * j ≤ m * (qN - 1) := le_trans (Nat.le_add_right _ _) hsub_ok
  have hle2 : (j + (p - 1) - 1) / (p - 1) ≤ m * (qN - 1) - (p + 1) * j :=
    Nat.le_sub_of_add_le' hsub_ok
  rw [Nat.cast_sub hle2, Nat.cast_sub hle1, hqpZ, hq1Z]
  have hdiv_factor : ((p - 1 : ℕ) : ℤ) *
      (((p - 1 : ℕ) : ℤ) * |x| + (p : ℤ) ^ 2 * (j : ℤ) - (p : ℤ) * ((p - 1 : ℕ) : ℤ) ^ 2 * (m : ℤ)) =
      ((p - 1 : ℕ) : ℤ) ^ 2 * |x| + (p : ℤ) * ((p : ℤ) * ((p - 1 : ℕ) : ℤ)) * ((m : ℤ) + (j : ℤ)) -
      q * ((p : ℤ) * ((p - 1 : ℕ) : ℤ)) * (m : ℤ) := by
    have hq_id : q = (p : ℤ) ^ 2 - (p : ℤ) + 1 := by
      have : p ≤ p ^ 2 := by nlinarith
      simp only [q, qN, qVal]; push_cast [this]; ring
    have ha_id : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    rw [hq_id, ha_id]; ring
  have haZ_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by omega
  have hiff1 : ((p - 1 : ℕ) : ℤ) ^ 2 * |x| + (p : ℤ) * ((p : ℤ) * ((p - 1 : ℕ) : ℤ)) * ((m : ℤ) + (j : ℤ)) ≤
      q * ((p : ℤ) * ((p - 1 : ℕ) : ℤ)) * (m : ℤ) ↔
      ((p - 1 : ℕ) : ℤ) * |x| + (p : ℤ) ^ 2 * (j : ℤ) ≤ (p : ℤ) * ((p - 1 : ℕ) : ℤ) ^ 2 * (m : ℤ) := by
    constructor
    · intro h
      have hmul_le : ((p - 1 : ℕ) : ℤ) *
          (((p - 1 : ℕ) : ℤ) * |x| + (p : ℤ) ^ 2 * (j : ℤ) - (p : ℤ) * ((p - 1 : ℕ) : ℤ) ^ 2 * (m : ℤ)) ≤ 0 := by
        rw [hdiv_factor]; linarith
      have hle0 : ((p - 1 : ℕ) : ℤ) * |x| + (p : ℤ) ^ 2 * (j : ℤ) - (p : ℤ) * ((p - 1 : ℕ) : ℤ) ^ 2 * (m : ℤ) ≤ 0 := by
        by_contra hgt; push Not at hgt
        linarith [mul_pos haZ_pos hgt]
      linarith
    · intro h
      have hmul_le : ((p - 1 : ℕ) : ℤ) *
          (((p - 1 : ℕ) : ℤ) * |x| + (p : ℤ) ^ 2 * (j : ℤ) - (p : ℤ) * ((p - 1 : ℕ) : ℤ) ^ 2 * (m : ℤ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos haZ_pos.le (by linarith)
      rw [hdiv_factor] at hmul_le
      linarith
  rw [hiff1]
  have hident : (p : ℤ) * ((p - 1 : ℕ) : ℤ) ^ 2 * (m : ℤ) - (p : ℤ) ^ 2 * (j : ℤ) =
      ((p - 1 : ℕ) : ℤ) * (((m * (qN - 1) : ℕ) : ℤ) - (((p + 1) * j : ℕ) : ℤ)) - (j : ℤ) := by
    rw [hq1]; push_cast
    have ha_id : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    rw [ha_id]; ring
  set c := (j + (p - 1) - 1) / (p - 1)
  have hc_le : (j : ℤ) ≤ ((p - 1 : ℕ) : ℤ) * (c : ℤ) := by
    have h1 : j ≤ (p - 1) * c := by
      have hlt := Nat.lt_div_mul_add (a := j + (p - 1) - 1) ha_pos
      rw [mul_comm] at hlt
      change j + (p - 1) - 1 < (p - 1) * c + (p - 1) at hlt
      omega
    exact_mod_cast h1
  have hc_gt : ((p - 1 : ℕ) : ℤ) * (c : ℤ) < (j : ℤ) + ((p - 1 : ℕ) : ℤ) := by
    have h1 : ((p - 1 : ℕ) : ℤ) * (c : ℤ) ≤ ((j + (p - 1) - 1 : ℕ) : ℤ) := by
      exact_mod_cast hmul_sub
    omega
  constructor
  · intro h
    have h1 : ((p - 1 : ℕ) : ℤ) * |x| ≤
        ((p - 1 : ℕ) : ℤ) * (((m * (qN - 1) : ℕ) : ℤ) - (((p + 1) * j : ℕ) : ℤ)) - (j : ℤ) := by
      linarith only [h, hident]
    have hexp : ((p - 1 : ℕ) : ℤ) *
        (((m * (qN - 1) : ℕ) : ℤ) - (((p + 1) * j : ℕ) : ℤ) - (c : ℤ) + 1) =
        ((p - 1 : ℕ) : ℤ) * (((m * (qN - 1) : ℕ) : ℤ) - (((p + 1) * j : ℕ) : ℤ)) -
          ((p - 1 : ℕ) : ℤ) * (c : ℤ) + ((p - 1 : ℕ) : ℤ) := by ring
    have h2 : ((p - 1 : ℕ) : ℤ) * |x| <
        ((p - 1 : ℕ) : ℤ) * (((m * (qN - 1) : ℕ) : ℤ) - (((p + 1) * j : ℕ) : ℤ) - (c : ℤ) + 1) := by
      linarith only [h1, hc_gt, hexp]
    have h3 : |x| < ((m * (qN - 1) : ℕ) : ℤ) - (((p + 1) * j : ℕ) : ℤ) - (c : ℤ) + 1 :=
      lt_of_mul_lt_mul_left h2 haZ_pos.le
    omega
  · intro h
    have h1 : ((p - 1 : ℕ) : ℤ) * |x| ≤
        ((p - 1 : ℕ) : ℤ) * (((m * (qN - 1) : ℕ) : ℤ) - (((p + 1) * j : ℕ) : ℤ) - (c : ℤ)) :=
      mul_le_mul_of_nonneg_left h haZ_pos.le
    have hexp : ((p - 1 : ℕ) : ℤ) *
        (((m * (qN - 1) : ℕ) : ℤ) - (((p + 1) * j : ℕ) : ℤ) - (c : ℤ)) =
        ((p - 1 : ℕ) : ℤ) * (((m * (qN - 1) : ℕ) : ℤ) - (((p + 1) * j : ℕ) : ℤ)) -
          ((p - 1 : ℕ) : ℤ) * (c : ℤ) := by ring
    linarith only [h1, hc_le, hident, hexp]

/-- Predicate for integer pairs `(z0, z1)` in the 2D fiber of `k • H_n` at `s = ∑_{j ≥ 2} z_j ≤ k`. -/
def fiber2DP (p k s : ℕ) (z : ℤ × ℤ) : Prop :=
  -((p : ℤ) * (qVal p : ℤ) * (k : ℤ)) - ((k - s : ℕ) : ℤ) ≤ (p : ℤ) * z.2 ∧
  |z.1| ≤ (qVal p : ℤ) * (k : ℤ) ∧
  |z.1| + z.2 ≤ (qVal p : ℤ) * ((k - s : ℕ) : ℤ) ∧
  ((qVal p : ℤ) - (p : ℤ)) * |z.1| + (p : ℤ) * ((qVal p : ℤ) - 1) * z.2 ≤
    (qVal p : ℤ) * ((qVal p : ℤ) - 1) * ((k - s : ℕ) : ℤ)

/-- Slice 1 (`z1 < -q * k`) of the 2D fiber of `k • H_n`. -/
lemma fiber2D_S1_card {p : ℕ} (hp : 2 ≤ p) (k s : ℕ) :
    let q : ℤ := (qVal p : ℤ)
    let m : ℕ := k - s
    let S1 : Set (ℤ × ℤ) := {z : ℤ × ℤ | fiber2DP p k s z ∧ z.2 < -q * (k : ℤ)}
    S1.Finite ∧ S1.ncard = (2 * qVal p * k + 1) * (m / p) := by
  dsimp only
  set qN := qVal p
  set q : ℤ := (qN : ℤ)
  set m : ℕ := k - s
  have hqN : 3 ≤ qN := qVal_ge_three hp
  have hp_pos : 0 < p := by omega
  have hp_le_qN : p ≤ qN := by
    have h1 : p ≤ p ^ 2 := by nlinarith
    have h2 : p ≤ p ^ 2 - p + 1 := by zify [h1]; nlinarith
    exact h2
  have hqp_nn : (0 : ℤ) ≤ q - (p : ℤ) := by omega
  have hS1_eq : {z : ℤ × ℤ | fiber2DP p k s z ∧ z.2 < -q * (k : ℤ)} =
      ((Finset.Icc (-(q * (k : ℤ))) (q * (k : ℤ)) ×ˢ
        Finset.Icc (-q * (k : ℤ) - ((m / p : ℕ) : ℤ)) (-q * (k : ℤ) - 1) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    ext ⟨z0, z1⟩
    simp only [fiber2DP, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, abs_le]
    constructor
    · rintro ⟨⟨h1, ⟨h2a, h2b⟩, _, _⟩, hlt⟩
      refine ⟨⟨h2a, h2b⟩, ?_, by linarith⟩
      have hneg : 0 ≤ -(z1 + q * (k : ℤ)) := by linarith
      have hmul : (p : ℤ) * (-(z1 + q * (k : ℤ))) ≤ (m : ℤ) := by linarith
      have htoNat : ((-(z1 + q * (k : ℤ))).toNat : ℤ) = -(z1 + q * (k : ℤ)) := Int.toNat_of_nonneg hneg
      have hnat : p * (-(z1 + q * (k : ℤ))).toNat ≤ m := by
        have : ((p * (-(z1 + q * (k : ℤ))).toNat : ℕ) : ℤ) ≤ (m : ℤ) := by
          push_cast; rw [htoNat]; exact hmul
        exact_mod_cast this
      have hdiv_le : (-(z1 + q * (k : ℤ))).toNat ≤ m / p :=
        (Nat.le_div_iff_mul_le hp_pos).mpr (by rw [mul_comm]; exact hnat)
      have hdivZ : -(z1 + q * (k : ℤ)) ≤ ((m / p : ℕ) : ℤ) := by
        rw [← htoNat]; exact_mod_cast hdiv_le
      linarith
    · rintro ⟨⟨h2a, h2b⟩, h1a, h1b⟩
      have habs : |z0| ≤ q * (k : ℤ) := abs_le.mpr ⟨h2a, h2b⟩
      have hdiv_le : (p : ℤ) * ((m / p : ℕ) : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.mul_div_le m p
      refine ⟨⟨by nlinarith, ⟨h2a, h2b⟩, by nlinarith, ?_⟩, by linarith⟩
      have h1 : (q - (p : ℤ)) * |z0| ≤ (q - (p : ℤ)) * (q * (k : ℤ)) :=
        mul_le_mul_of_nonneg_left habs hqp_nn
      have h2 : (p : ℤ) * (q - 1) * z1 ≤ (p : ℤ) * (q - 1) * (-q * (k : ℤ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)
      have hcoef : q - (p : ℤ) ≤ (p : ℤ) * (q - 1) := by nlinarith
      have h3 : (q - (p : ℤ)) * (q * (k : ℤ)) + (p : ℤ) * (q - 1) * (-q * (k : ℤ)) ≤ 0 := by
        have hqk_nn : 0 ≤ q * (k : ℤ) := by positivity
        nlinarith
      have h4 : (0 : ℤ) ≤ q * (q - 1) * (m : ℤ) :=
        mul_nonneg (mul_nonneg (by omega) (by omega)) (Nat.cast_nonneg m)
      linarith
  rw [hS1_eq]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset, Finset.card_product, Int.card_Icc, Int.card_Icc]
  have h1 : (q * (k : ℤ) + 1 - -(q * (k : ℤ))).toNat = 2 * qN * k + 1 := by
    have heq : q * (k : ℤ) + 1 - -(q * (k : ℤ)) = ((2 * qN * k + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [heq, Int.toNat_natCast]
  have h2 : (-q * (k : ℤ) - 1 + 1 - (-q * (k : ℤ) - ((m / p : ℕ) : ℤ))).toNat = m / p := by
    have heq : -q * (k : ℤ) - 1 + 1 - (-q * (k : ℤ) - ((m / p : ℕ) : ℤ)) = ((m / p : ℕ) : ℤ) := by ring
    rw [heq, Int.toNat_natCast]
  rw [h1, h2]

/-- Slice 2 (`-q * k ≤ z1 ≤ 0`) of the 2D fiber of `k • H_n`. -/
lemma fiber2D_S2_card {p : ℕ} (hp : 2 ≤ p) (k s : ℕ) (hsk : s ≤ k) :
    let q : ℤ := (qVal p : ℤ)
    let m : ℕ := k - s
    let S2 : Set (ℤ × ℤ) := {z : ℤ × ℤ | fiber2DP p k s z ∧ -q * (k : ℤ) ≤ z.2 ∧ z.2 ≤ 0}
    S2.Finite ∧ S2.ncard = (qVal p * m + 1) * (2 * qVal p * k + 1) + qVal p * s * (2 * qVal p * m + qVal p * s) := by
  dsimp only
  set qN := qVal p
  set q : ℤ := (qN : ℤ)
  set m : ℕ := k - s
  have hqN : 3 ≤ qN := qVal_ge_three hp
  have hp_le_qN : p ≤ qN := by
    have h1 : p ≤ p ^ 2 := by nlinarith
    have h2 : p ≤ p ^ 2 - p + 1 := by zify [h1]; nlinarith
    exact h2
  have hqp_nn : (0 : ℤ) ≤ q - (p : ℤ) := by omega
  have hS2_eq : {z : ℤ × ℤ | fiber2DP p k s z ∧ -q * (k : ℤ) ≤ z.2 ∧ z.2 ≤ 0} =
      (((Finset.Icc (-q * (k : ℤ)) 0).biUnion fun y =>
        (Finset.Icc (-min (q * (k : ℤ)) (q * (m : ℤ) - y))
          (min (q * (k : ℤ)) (q * (m : ℤ) - y))).image fun x => (x, y) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    ext ⟨z0, z1⟩
    simp only [fiber2DP, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, h2, h3, _⟩, hy1, hy2⟩
      refine ⟨z1, ⟨hy1, hy2⟩, z0, ?_, rfl, rfl⟩
      have habs : |z0| ≤ min (q * (k : ℤ)) (q * (m : ℤ) - z1) := le_min h2 (by linarith)
      exact abs_le.mp habs
    · rintro ⟨y, ⟨hy1, hy2⟩, x, ⟨hx1, hx2⟩, rfl, rfl⟩
      have habs : |x| ≤ min (q * (k : ℤ)) (q * (m : ℤ) - y) := abs_le.mpr ⟨hx1, hx2⟩
      have h2 : |x| ≤ q * (k : ℤ) := le_trans habs (min_le_left _ _)
      have h3 : |x| + y ≤ q * (m : ℤ) := by linarith [le_trans habs (min_le_right _ _)]
      refine ⟨⟨by nlinarith, h2, h3, ?_⟩, hy1, hy2⟩
      have hdiff : (q - (p : ℤ)) * |x| + (p : ℤ) * (q - 1) * y ≤
          (q - (p : ℤ)) * (q * (m : ℤ) - y) + (p : ℤ) * (q - 1) * y := by nlinarith
      have hfac : (q - (p : ℤ)) * (q * (m : ℤ) - y) + (p : ℤ) * (q - 1) * y - q * (q - 1) * (m : ℤ) =
          q * ((p : ℤ) - 1) * (y - (m : ℤ)) := by ring
      have hnonpos : q * ((p : ℤ) - 1) * (y - (m : ℤ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (by linarith)
      linarith
  rw [hS2_eq]
  refine ⟨Finset.finite_toSet _, ?_⟩
  have hmk : (m : ℤ) + (s : ℤ) = (k : ℤ) := by omega
  have hq_split : q * (m : ℤ) + q * (s : ℤ) = q * (k : ℤ) := by rw [← mul_add, hmk]
  rw [Set.ncard_coe_finset, Finset.card_biUnion]
  · have hterm : ∀ y ∈ Finset.Icc (-q * (k : ℤ)) 0,
        ((Finset.Icc (-min (q * (k : ℤ)) (q * (m : ℤ) - y))
          (min (q * (k : ℤ)) (q * (m : ℤ) - y))).image fun x => (x, y)).card =
        if y ≤ -q * (s : ℤ) then 2 * qN * k + 1 else 2 * (qN * m + (-y).toNat) + 1 := by
      intro y hy
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Int.card_Icc]
      simp only [Finset.mem_Icc] at hy
      split_ifs with hle
      · have hmin : min (q * (k : ℤ)) (q * (m : ℤ) - y) = q * (k : ℤ) :=
          min_eq_left (by linarith only [hq_split, hle])
        have heq : q * (k : ℤ) + 1 - -(q * (k : ℤ)) = ((2 * qN * k + 1 : ℕ) : ℤ) := by
          push_cast; ring
        rw [hmin, heq, Int.toNat_natCast]
      · have hmin : min (q * (k : ℤ)) (q * (m : ℤ) - y) = q * (m : ℤ) - y :=
          min_eq_right (by linarith only [hq_split, hle])
        have hneg : ((-y).toNat : ℤ) = -y := Int.toNat_of_nonneg (by omega)
        have heq : q * (m : ℤ) - y + 1 - -(q * (m : ℤ) - y) =
            ((2 * (qN * m + (-y).toNat) + 1 : ℕ) : ℤ) := by
          push_cast; rw [hneg]; ring
        rw [hmin, heq, Int.toNat_natCast]
    rw [Finset.sum_congr rfl hterm]
    have hsplit : Finset.Icc (-q * (k : ℤ)) 0 =
        Finset.Icc (-q * (k : ℤ)) (-q * (s : ℤ)) ∪ Finset.Icc (-q * (s : ℤ) + 1) 0 := by
      have hqs_le : -q * (k : ℤ) ≤ -q * (s : ℤ) := by
        have : q * (s : ℤ) ≤ q * (k : ℤ) := mul_le_mul_of_nonneg_left (by omega) (by omega)
        linarith only [this]
      have hqs_nonpos : -q * (s : ℤ) ≤ 0 := by
        have : (0 : ℤ) ≤ q * (s : ℤ) := mul_nonneg (by omega) (Nat.cast_nonneg s)
        linarith only [this]
      ext y; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdj : Disjoint (Finset.Icc (-q * (k : ℤ)) (-q * (s : ℤ))) (Finset.Icc (-q * (s : ℤ) + 1) 0) := by
      rw [Finset.disjoint_left]; intro y h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdj]
    have hleft : ∑ y ∈ Finset.Icc (-q * (k : ℤ)) (-q * (s : ℤ)),
        (if y ≤ -q * (s : ℤ) then 2 * qN * k + 1 else 2 * (qN * m + (-y).toNat) + 1) =
        (qN * m + 1) * (2 * qN * k + 1) := by
      rw [Finset.sum_congr rfl (fun y hy => by simp only [Finset.mem_Icc] at hy; rw [if_pos hy.2]),
          Finset.sum_const, Int.card_Icc, smul_eq_mul]
      have heq : -q * (s : ℤ) + 1 - -q * (k : ℤ) = ((qN * m + 1 : ℕ) : ℤ) := by
        push_cast; linarith only [hq_split]
      rw [heq, Int.toNat_natCast]
    have hright : ∑ y ∈ Finset.Icc (-q * (s : ℤ) + 1) 0,
        (if y ≤ -q * (s : ℤ) then 2 * qN * k + 1 else 2 * (qN * m + (-y).toNat) + 1) =
        qN * s * (2 * qN * m + qN * s) := by
      rw [Finset.sum_congr rfl (fun y hy => by simp only [Finset.mem_Icc] at hy; rw [if_neg (by omega)])]
      have hqs_neg : -q * (s : ℤ) = -((qN * s : ℕ) : ℤ) := by push_cast; ring
      have hbij : ∑ y ∈ Finset.Icc (-q * (s : ℤ) + 1) 0, (2 * (qN * m + (-y).toNat) + 1) =
          ∑ u ∈ Finset.range (qN * s), (2 * (qN * m + u) + 1) := by
        refine Finset.sum_nbij' (fun y => (-y).toNat) (fun u => -(u : ℤ)) ?_ ?_ ?_ ?_ ?_
        · intro y hy; simp only [Finset.mem_Icc, Finset.mem_range] at hy ⊢; rw [hqs_neg] at hy; omega
        · intro u hu; simp only [Finset.mem_Icc, Finset.mem_range] at hu ⊢; rw [hqs_neg]; omega
        · intro y hy; simp only [Finset.mem_Icc] at hy; omega
        · intro u _; omega
        · intro y _; rfl
      rw [hbij]
      have hsum_u : ∀ N : ℕ, ∑ u ∈ Finset.range N, (2 * (qN * m + u) + 1) =
          N * (2 * qN * m + N) := by
        intro N; induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih]; ring
      exact hsum_u (qN * s)
    rw [hleft, hright]
  · intro y₁ _ y₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_image] at hz1 hz2
    rcases hz1 with ⟨_, _, rfl⟩
    rcases hz2 with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).2.symm

/-- Slice 3 (`z1 > 0`) of the 2D fiber of `k • H_n`. -/
lemma fiber2D_S3_card {p : ℕ} (hp : 2 ≤ p) (k s : ℕ) (hsk : s ≤ k) :
    let m : ℕ := k - s
    let S3 : Set (ℤ × ℤ) := {z : ℤ × ℤ | fiber2DP p k s z ∧ 0 < z.2}
    S3.Finite ∧ S3.ncard = upperPentagonCount p m := by
  dsimp only
  set qN := qVal p
  set q : ℤ := (qN : ℤ)
  set m : ℕ := k - s
  have hqN : 3 ≤ qN := qVal_ge_three hp
  have hq1 : qN - 1 = p * (p - 1) := qVal_sub_one hp
  have hqp : qN - p = (p - 1) ^ 2 := qVal_sub_p hp
  have hp_pos : 0 < p := by omega
  have hp_le_qN : p ≤ qN := by
    have h1 : p ≤ p ^ 2 := by nlinarith
    have h2 : p ≤ p ^ 2 - p + 1 := by zify [h1]; nlinarith
    exact h2
  have hqp_nn : (0 : ℤ) ≤ q - (p : ℤ) := by omega
  let B3 : ℤ → ℤ := fun y =>
    if y ≤ (m : ℤ) then q * (m : ℤ) - y
    else ((m * (qN - 1) - (p + 1) * (y - m).toNat - ((y - m).toNat + (p - 1) - 1) / (p - 1) : ℕ) : ℤ)
  have hS3_eq : {z : ℤ × ℤ | fiber2DP p k s z ∧ 0 < z.2} =
      (((Finset.Icc (1 : ℤ) ((m : ℤ) + (((m * (p - 1) ^ 2) / p : ℕ) : ℤ))).biUnion fun y =>
        (Finset.Icc (-(B3 y)) (B3 y)).image fun x => (x, y) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    ext ⟨z0, z1⟩
    simp only [fiber2DP, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_Icc, Prod.mk.injEq]
    have hqpZ : q - (p : ℤ) = ((p - 1 : ℕ) : ℤ) ^ 2 := by
      have h1 : q - (p : ℤ) = ((qN - p : ℕ) : ℤ) := by omega
      rw [h1, hqp]; push_cast; ring
    have ha_pos : 0 < p - 1 := by omega
    have hroof_iff := fun j x hj1 hjJ => roof_ineq_iff hp m j x hj1 hjJ
    constructor
    · rintro ⟨⟨_, _, h3, h4⟩, hypos⟩
      have hy_ub : z1 ≤ (m : ℤ) + (((m * (p - 1) ^ 2) / p : ℕ) : ℤ) := by
        have h0 : (p : ℤ) * (q - 1) * z1 ≤ q * (q - 1) * (m : ℤ) := by
          have : 0 ≤ (q - (p : ℤ)) * |z0| := mul_nonneg (by rw [hqpZ]; positivity) (abs_nonneg _)
          linarith
        have hpz : (p : ℤ) * z1 ≤ q * (m : ℤ) := by nlinarith
        have hj : (p : ℤ) * (z1 - (m : ℤ)) ≤ (q - (p : ℤ)) * (m : ℤ) := by linarith
        by_cases hle : z1 ≤ (m : ℤ)
        · linarith only [hle, (Nat.cast_nonneg ((m * (p - 1) ^ 2) / p) : (0 : ℤ) ≤ _)]
        · have hto : ((z1 - (m : ℤ)).toNat : ℤ) = z1 - (m : ℤ) := Int.toNat_of_nonneg (by omega)
          have hj_nat : p * (z1 - (m : ℤ)).toNat ≤ m * (p - 1) ^ 2 := by
            have hcast : ((p * (z1 - (m : ℤ)).toNat : ℕ) : ℤ) ≤ ((m * (p - 1) ^ 2 : ℕ) : ℤ) := by
              push_cast; rw [hto]; rw [hqpZ] at hj; linarith only [hj]
            exact_mod_cast hcast
          have hdiv : (z1 - (m : ℤ)).toNat ≤ (m * (p - 1) ^ 2) / p :=
            (Nat.le_div_iff_mul_le hp_pos).mpr (by rw [mul_comm]; exact hj_nat)
          have hdivZ : z1 - (m : ℤ) ≤ (((m * (p - 1) ^ 2) / p : ℕ) : ℤ) := by
            rw [← hto]; exact_mod_cast hdiv
          linarith only [hdivZ]
      refine ⟨z1, ⟨by omega, hy_ub⟩, z0, ?_, rfl, rfl⟩
      apply abs_le.mp
      dsimp only [B3]
      split_ifs with hle
      · linarith only [h3]
      · push Not at hle
        set j : ℕ := (z1 - (m : ℤ)).toNat
        have hj1 : 1 ≤ j := by omega
        have hjJ : j ≤ (m * (p - 1) ^ 2) / p := by omega
        have hz1_eq : z1 = (m : ℤ) + (j : ℤ) := by omega
        rw [hz1_eq] at h4
        exact (hroof_iff j z0 hj1 hjJ).mp h4
    · rintro ⟨y, ⟨hy1, hy2⟩, x, ⟨hx1, hx2⟩, rfl, rfl⟩
      have habs : |x| ≤ B3 y := abs_le.mpr ⟨hx1, hx2⟩
      have hlow_pos : -((p : ℤ) * q * (k : ℤ)) - (m : ℤ) ≤ (p : ℤ) * y := by
        have h1 : (0 : ℤ) ≤ (p : ℤ) * y := mul_nonneg (by omega) (by omega)
        have h2 : (0 : ℤ) ≤ (p : ℤ) * q * (k : ℤ) :=
          mul_nonneg (mul_nonneg (by omega) (by omega)) (Nat.cast_nonneg k)
        linarith only [h1, h2, (Nat.cast_nonneg m : (0 : ℤ) ≤ _)]
      have hqm_le_qk : q * (m : ℤ) ≤ q * (k : ℤ) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      by_cases hle : y ≤ (m : ℤ)
      · simp only [B3, hle, ↓reduceIte] at habs
        refine ⟨⟨hlow_pos, by linarith only [habs, hqm_le_qk, hy1], by linarith only [habs], ?_⟩, by omega⟩
        have h1 : (q - (p : ℤ)) * |x| + (p : ℤ) * (q - 1) * y ≤
            (q - (p : ℤ)) * (q * (m : ℤ) - y) + (p : ℤ) * (q - 1) * y := by
          have := mul_le_mul_of_nonneg_left habs hqp_nn
          linarith only [this]
        have hfac : (q - (p : ℤ)) * (q * (m : ℤ) - y) + (p : ℤ) * (q - 1) * y - q * (q - 1) * (m : ℤ) =
            q * ((p : ℤ) - 1) * (y - (m : ℤ)) := by ring
        have hnonpos : q * ((p : ℤ) - 1) * (y - (m : ℤ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by omega) (by omega)) (by omega)
        linarith only [h1, hfac, hnonpos]
      · simp only [B3, hle, ↓reduceIte] at habs
        push Not at hle
        set j : ℕ := (y - (m : ℤ)).toNat
        have hj1 : 1 ≤ j := by omega
        have hjJ : j ≤ (m * (p - 1) ^ 2) / p := by omega
        have hy_eq : y = (m : ℤ) + (j : ℤ) := by omega
        have h4 : (q - (p : ℤ)) * |x| + (p : ℤ) * (q - 1) * y ≤ q * (q - 1) * (m : ℤ) := by
          rw [hy_eq]; exact (hroof_iff j x hj1 hjJ).mpr habs
        have h3 : |x| + y ≤ q * (m : ℤ) := by
          have hj_le_mq : j ≤ m * (qN - 1) := by
            have h1 : p * j ≤ m * (p - 1) ^ 2 :=
              le_trans (Nat.mul_le_mul_left p hjJ) (Nat.mul_div_le _ _)
            have h2 : (p - 1) ^ 2 ≤ p * (p - 1) := by
              rw [sq]; exact Nat.mul_le_mul_right (p - 1) (by omega)
            have h3 : j ≤ p * j := Nat.le_mul_of_pos_left j hp_pos
            rw [hq1]
            exact le_trans h3 (le_trans h1 (Nat.mul_le_mul_left m h2))
          have hsub_nat : m * (qN - 1) - (p + 1) * j - (j + (p - 1) - 1) / (p - 1) ≤ m * (qN - 1) - j :=
            le_trans (Nat.sub_le _ _) (Nat.sub_le_sub_left (by nlinarith only [hp]) _)
          have hsub_Z : ((m * (qN - 1) - (p + 1) * j - (j + (p - 1) - 1) / (p - 1) : ℕ) : ℤ) ≤
              (m : ℤ) * (q - 1) - (j : ℤ) := by
            have h1 : ((m * (qN - 1) - (p + 1) * j - (j + (p - 1) - 1) / (p - 1) : ℕ) : ℤ) ≤
                ((m * (qN - 1) - j : ℕ) : ℤ) := by exact_mod_cast hsub_nat
            rw [Nat.cast_sub hj_le_mq, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ qN)] at h1
            push_cast at h1; linarith only [h1]
          linarith only [habs, hsub_Z, hy_eq]
        refine ⟨⟨hlow_pos, by linarith only [h3, hqm_le_qk, hy1], h3, h4⟩, by omega⟩
  rw [hS3_eq]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset, Finset.card_biUnion]
  · set J := (m * (p - 1) ^ 2) / p
    have hm_nn : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
    have hJ_nn : (0 : ℤ) ≤ (J : ℤ) := Nat.cast_nonneg J
    have hsplit : Finset.Icc (1 : ℤ) ((m : ℤ) + (J : ℤ)) =
        Finset.Icc (1 : ℤ) (m : ℤ) ∪ Finset.Icc ((m : ℤ) + 1) ((m : ℤ) + (J : ℤ)) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdj : Disjoint (Finset.Icc (1 : ℤ) (m : ℤ)) (Finset.Icc ((m : ℤ) + 1) ((m : ℤ) + (J : ℤ))) := by
      rw [Finset.disjoint_left]; intro y h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdj, upperPentagonCount]
    congr 1
    · refine Finset.sum_nbij' (fun y => y.toNat) (fun y => (y : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro y hy; simp only [Finset.mem_Icc] at hy ⊢; omega
      · intro y hy; simp only [Finset.mem_Icc] at hy ⊢; omega
      · intro y hy; simp only [Finset.mem_Icc] at hy; omega
      · intro y _; omega
      · intro y hy
        simp only [Finset.mem_Icc] at hy
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Int.card_Icc]
        simp only [B3, hy.2, ↓reduceIte]
        have hy_le : y ≤ q * (m : ℤ) := by
          have : (m : ℤ) ≤ q * (m : ℤ) := le_mul_of_one_le_left (Nat.cast_nonneg m) (by omega)
          linarith only [hy.2, this]
        have hy_toNat : (y.toNat : ℤ) = y := Int.toNat_of_nonneg (by omega)
        have hleN : y.toNat ≤ m * qN := by
          have : (y.toNat : ℤ) ≤ ((m * qN : ℕ) : ℤ) := by
            push_cast; rw [hy_toNat]; linarith only [hy_le]
          exact_mod_cast this
        have heq : q * (m : ℤ) - y + 1 - -(q * (m : ℤ) - y) =
            ((2 * (m * qN - y.toNat) + 1 : ℕ) : ℤ) := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hleN]
          push_cast; rw [hy_toNat]; ring
        rw [heq, Int.toNat_natCast]
    · refine Finset.sum_nbij' (fun y => (y - (m : ℤ)).toNat) (fun j => (m : ℤ) + (j : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro y hy; simp only [Finset.mem_Icc] at hy ⊢; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro y hy; simp only [Finset.mem_Icc] at hy; omega
      · intro j _; omega
      · intro y hy
        simp only [Finset.mem_Icc] at hy
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Int.card_Icc]
        simp only [B3, show ¬ y ≤ (m : ℤ) by omega, ↓reduceIte]
        set B := m * (qN - 1) - (p + 1) * (y - (m : ℤ)).toNat -
          ((y - (m : ℤ)).toNat + (p - 1) - 1) / (p - 1)
        have heq : (B : ℤ) + 1 - -(B : ℤ) = ((2 * B + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [heq, Int.toNat_natCast]
  · intro y₁ _ y₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_image] at hz1 hz2
    rcases hz1 with ⟨_, _, rfl⟩
    rcases hz2 with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).2.symm

/-- Exact count of integer pairs `(z0, z1)` in the 2D fiber of `k • H_n` at `s = ∑_{j ≥ 2} z_j ≤ k`,
with `m = k - s`. -/
lemma fiber2D_count {p : ℕ} (hp : 2 ≤ p) (k s : ℕ) (hsk : s ≤ k) :
    let q : ℤ := (qVal p : ℤ)
    let m : ℕ := k - s
    ({z : ℤ × ℤ |
      -((p : ℤ) * q * (k : ℤ)) - (m : ℤ) ≤ (p : ℤ) * z.2 ∧
      |z.1| ≤ q * (k : ℤ) ∧
      |z.1| + z.2 ≤ q * (m : ℤ) ∧
      (q - (p : ℤ)) * |z.1| + (p : ℤ) * (q - 1) * z.2 ≤ q * (q - 1) * (m : ℤ)} : Set (ℤ × ℤ)).ncard =
    (2 * qVal p * k + 1) * (m / p) +
    ((qVal p * m + 1) * (2 * qVal p * k + 1) + qVal p * s * (2 * qVal p * m + qVal p * s)) +
    upperPentagonCount p m := by
  dsimp only
  set q : ℤ := (qVal p : ℤ)
  have hqN : 3 ≤ qVal p := qVal_ge_three hp
  let S1 : Set (ℤ × ℤ) := {z : ℤ × ℤ | fiber2DP p k s z ∧ z.2 < -q * (k : ℤ)}
  let S2 : Set (ℤ × ℤ) := {z : ℤ × ℤ | fiber2DP p k s z ∧ -q * (k : ℤ) ≤ z.2 ∧ z.2 ≤ 0}
  let S3 : Set (ℤ × ℤ) := {z : ℤ × ℤ | fiber2DP p k s z ∧ 0 < z.2}
  have hunion : {z : ℤ × ℤ | fiber2DP p k s z} = S1 ∪ S2 ∪ S3 := by
    ext z; simp only [S1, S2, S3, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hP
      by_cases h1 : z.2 < -q * (k : ℤ)
      · exact Or.inl (Or.inl ⟨hP, h1⟩)
      · by_cases h2 : z.2 ≤ 0
        · exact Or.inl (Or.inr ⟨hP, by omega, h2⟩)
        · exact Or.inr ⟨hP, by omega⟩
    · rintro ((⟨hP, _⟩ | ⟨hP, _⟩) | ⟨hP, _⟩) <;> exact hP
  have hd12 : Disjoint S1 S2 := Set.disjoint_left.mpr fun z h1 h2 => by
    rcases h1 with ⟨_, h1⟩; rcases h2 with ⟨_, h2, _⟩; linarith only [h1, h2]
  have hd123 : Disjoint (S1 ∪ S2) S3 := Set.disjoint_left.mpr fun z h12 h3 => by
    rcases h3 with ⟨_, h3⟩
    rcases h12 with ⟨_, h1⟩ | ⟨_, _, h2⟩
    · have : (0 : ℤ) ≤ q * (k : ℤ) := mul_nonneg (by omega) (Nat.cast_nonneg k)
      linarith only [h1, h3, this]
    · linarith only [h2, h3]
  obtain ⟨hS1_fin, hcard1⟩ := fiber2D_S1_card hp k s
  obtain ⟨hS2_fin, hcard2⟩ := fiber2D_S2_card hp k s hsk
  obtain ⟨hS3_fin, hcard3⟩ := fiber2D_S3_card hp k s hsk
  change ({z : ℤ × ℤ | fiber2DP p k s z} : Set (ℤ × ℤ)).ncard = _
  rw [hunion, Set.ncard_union_eq hd123 (hS1_fin.union hS2_fin) hS3_fin,
      Set.ncard_union_eq hd12 hS1_fin hS2_fin, hcard1, hcard2, hcard3]

/-- Full lattice count of `k • H_n` for `k ≥ 1`, `n ≥ 2`, `p ≥ 2` expressed cleanly via `iterSum (n - 2)`. -/
lemma latticeCount_Hn {n p : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) (k : ℤ) (hk : 1 ≤ k) :
    (OMA.S_arxiv_2601_22992.latticeCount (OMA.S_arxiv_2601_22992.rationalHull (vertsHn n p)) k : ℚ) =
      let q : ℚ := (qVal p : ℚ)
      let kN : ℕ := k.toNat
      let d : ℕ := n - 2
      (q ^ 2 * (kN : ℚ) ^ 2 + 2 * q * (kN : ℚ) + 1) * iterSum d (fun _ => 1) kN +
      (2 * q ^ 2 * (kN : ℚ) + q) * iterSum d (fun m => (m : ℚ)) kN -
      q ^ 2 * iterSum d (fun m => (m : ℚ) ^ 2) kN +
      2 * q * (kN : ℚ) * iterSum d (fun m => ((m / p : ℕ) : ℚ)) kN +
      iterSum d (fun m =>
        ((p : ℚ) ^ 3 - (p : ℚ) ^ 2 + (p : ℚ)) * (m : ℚ) ^ 2 +
        ((p : ℚ) ^ 2 - (p : ℚ) + 3 - 2 * q) * (m : ℚ)) kN := by
  set qN := qVal p
  set q : ℚ := (qN : ℚ)
  set kN : ℕ := k.toNat
  set d : ℕ := n - 2
  have hkN : (kN : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show (0 : ℤ) < k by omega)
  -- Express lattice points by splitting off coordinates `(idx0, idx1)` and `Fin d` rest coordinates
  let restEquiv : Fin d → Fin n := fun i => ⟨i.val + 2, by omega⟩
  -- For each `f : Fin d → Fin (kN + 1)` with `∑ f ≤ kN`, collect valid `(z0, z1)` pairs
  let P2 (s : ℕ) (z : ℤ × ℤ) : Prop :=
    -((p : ℤ) * (qN : ℤ) * (kN : ℤ)) - ((kN - s : ℕ) : ℤ) ≤ (p : ℤ) * z.2 ∧
    |z.1| ≤ (qN : ℤ) * (kN : ℤ) ∧
    |z.1| + z.2 ≤ (qN : ℤ) * ((kN - s : ℕ) : ℤ) ∧
    ((qN : ℤ) - (p : ℤ)) * |z.1| + (p : ℤ) * ((qN : ℤ) - 1) * z.2 ≤
      (qN : ℤ) * ((qN : ℤ) - 1) * ((kN - s : ℕ) : ℤ)
  have hmem_lat : ∀ z : Fin n → ℤ,
      (∃ x ∈ OMA.S_arxiv_2601_22992.rationalHull (vertsHn n p), (k : ℝ) • x = fun i => (z i : ℝ)) ↔
      (∀ i : Fin d, 0 ≤ z (restEquiv i)) ∧
      (∑ i : Fin d, z (restEquiv i) ≤ (kN : ℤ)) ∧
      P2 (∑ i : Fin d, (z (restEquiv i)).toNat) (z (idx0 hn), z (idx1 hn)) := by
    intro z
    have hrest_eq : ∑ j ∈ restIdx n, (z j : ℝ) = ∑ i : Fin d, (z (restEquiv i) : ℝ) := by
      symm
      refine Finset.sum_bij (fun i _ => restEquiv i) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i _; simp [restIdx, restEquiv]
      · intro i₁ _ i₂ _ h
        apply Fin.ext
        have := congrArg Fin.val h
        simp [restEquiv] at this
        omega
      · intro j hj
        simp only [restIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val - 2, by omega⟩, Finset.mem_univ _, by apply Fin.ext; simp [restEquiv]; omega⟩
    constructor
    · rintro ⟨x, hx, hkx⟩
      rw [mem_rationalHull_iff_InHRep hn hp] at hx
      rcases hx with ⟨hnn, hs_le, hlow, hx0_le, hx01_le, hroof⟩
      have hzi : ∀ i : Fin n, (z i : ℝ) = (k : ℝ) * x i := fun i => (congrFun hkx i).symm
      have hz_nn : ∀ i : Fin d, 0 ≤ z (restEquiv i) := fun i => by
        have h1 : (0 : ℝ) ≤ (z (restEquiv i) : ℝ) := by
          rw [hzi]; exact mul_nonneg hkpos.le (hnn _ (by simp [restIdx, restEquiv]))
        exact_mod_cast h1
      have hrest_sum_eq : (k : ℝ) * restSumR x = ((∑ i : Fin d, z (restEquiv i) : ℤ) : ℝ) := by
        rw [restSumR, Finset.mul_sum]
        have : ∑ j ∈ restIdx n, (k : ℝ) * x j = ∑ j ∈ restIdx n, (z j : ℝ) :=
          Finset.sum_congr rfl fun j _ => (hzi j).symm
        rw [this, hrest_eq]; push_cast; rfl
      have hsum_le : ∑ i : Fin d, z (restEquiv i) ≤ (kN : ℤ) := by
        have : ((∑ i : Fin d, z (restEquiv i) : ℤ) : ℝ) ≤ (k : ℝ) := by
          rw [← hrest_sum_eq]; nlinarith
        have : ∑ i : Fin d, z (restEquiv i) ≤ k := by exact_mod_cast this
        omega
      have hs_toNat : ((∑ i : Fin d, (z (restEquiv i)).toNat : ℕ) : ℤ) = ∑ i : Fin d, z (restEquiv i) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (hz_nn i)
      have hm_cast : (((kN - ∑ i : Fin d, (z (restEquiv i)).toNat : ℕ) : ℤ) : ℝ) =
          (k : ℝ) * (1 - restSumR x) := by
        have hleN : ∑ i : Fin d, (z (restEquiv i)).toNat ≤ kN := by omega
        rw [Nat.cast_sub hleN]; push_cast
        have hsR : ((∑ i : Fin d, (z (restEquiv i)).toNat : ℕ) : ℝ) = (k : ℝ) * restSumR x := by
          rw [hrest_sum_eq]; exact_mod_cast hs_toNat
        push_cast at hsR
        have hkR : (kN : ℝ) = (k : ℝ) := by exact_mod_cast hkN
        linarith
      refine ⟨hz_nn, hsum_le, ?_, ?_, ?_, ?_⟩
      · have : (-((p : ℝ) * (qN : ℝ) * (k : ℝ)) - (k : ℝ) * (1 - restSumR x)) ≤
            (p : ℝ) * (z (idx1 hn) : ℝ) := by rw [hzi]; nlinarith
        rw [← hm_cast, show (k : ℝ) = (kN : ℝ) by exact_mod_cast hkN.symm] at this
        exact_mod_cast this
      · have : |(z (idx0 hn) : ℝ)| ≤ (qN : ℝ) * (k : ℝ) := by
          rw [hzi, abs_mul, abs_of_pos hkpos]; nlinarith
        rw [show (k : ℝ) = (kN : ℝ) by exact_mod_cast hkN.symm] at this
        exact_mod_cast this
      · have : |(z (idx0 hn) : ℝ)| + (z (idx1 hn) : ℝ) ≤ (qN : ℝ) * ((k : ℝ) * (1 - restSumR x)) := by
          rw [hzi, hzi, abs_mul, abs_of_pos hkpos]; nlinarith
        rw [← hm_cast] at this
        exact_mod_cast this
      · have : ((qN : ℝ) - (p : ℝ)) * |(z (idx0 hn) : ℝ)| +
            (p : ℝ) * ((qN : ℝ) - 1) * (z (idx1 hn) : ℝ) ≤
            (qN : ℝ) * ((qN : ℝ) - 1) * ((k : ℝ) * (1 - restSumR x)) := by
          rw [hzi, hzi, abs_mul, abs_of_pos hkpos]; nlinarith
        rw [← hm_cast] at this
        exact_mod_cast this
    · rintro ⟨hz_nn, hsum_le, h1, h2, h3, h4⟩
      refine ⟨fun i => (z i : ℝ) / (k : ℝ), ?_, ?_⟩
      · rw [mem_rationalHull_iff_InHRep hn hp]
        have hs_toNat : ((∑ i : Fin d, (z (restEquiv i)).toNat : ℕ) : ℤ) = ∑ i : Fin d, z (restEquiv i) := by
          push_cast; exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (hz_nn i)
        have hrest_val : restSumR (fun i => (z i : ℝ) / (k : ℝ)) =
            ((∑ i : Fin d, z (restEquiv i) : ℤ) : ℝ) / (k : ℝ) := by
          rw [restSumR, ← Finset.sum_div, hrest_eq]; push_cast; rfl
        have h1ms : 1 - restSumR (fun i => (z i : ℝ) / (k : ℝ)) =
            (((kN - ∑ i : Fin d, (z (restEquiv i)).toNat : ℕ) : ℤ) : ℝ) / (k : ℝ) := by
          rw [hrest_val]
          have hleN : ∑ i : Fin d, (z (restEquiv i)).toNat ≤ kN := by omega
          rw [Nat.cast_sub hleN]; push_cast
          have hkR : (kN : ℝ) = (k : ℝ) := by exact_mod_cast hkN
          have hsR : ((∑ i : Fin d, (z (restEquiv i)).toNat : ℕ) : ℝ) =
              ((∑ i : Fin d, z (restEquiv i) : ℤ) : ℝ) := by exact_mod_cast hs_toNat
          push_cast at hsR
          rw [hkR, hsR]; field_simp
        have hkR : (kN : ℝ) = (k : ℝ) := by exact_mod_cast hkN
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j hj
          simp only [restIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          let i : Fin d := ⟨j.val - 2, by omega⟩
          have hj_eq : j = restEquiv i := by apply Fin.ext; simp [restEquiv, i]; omega
          rw [hj_eq]
          exact div_nonneg (by exact_mod_cast hz_nn i) hkpos.le
        · rw [hrest_val, div_le_one hkpos, ← hkR]; exact_mod_cast hsum_le
        · rw [h1ms]
          have h1R : -((p : ℝ) * (qN : ℝ) * (k : ℝ)) -
              (((kN - ∑ i : Fin d, (z (restEquiv i)).toNat : ℕ) : ℤ) : ℝ) ≤
              (p : ℝ) * (z (idx1 hn) : ℝ) := by rw [← hkR]; exact_mod_cast h1
          have := div_le_div_of_nonneg_right h1R hkpos.le
          have hL : (-((p : ℝ) * (qN : ℝ) * (k : ℝ)) -
              (((kN - ∑ i : Fin d, (z (restEquiv i)).toNat : ℕ) : ℤ) : ℝ)) / (k : ℝ) =
              -((p : ℝ) * (qN : ℝ)) -
              (((kN - ∑ i : Fin d, (z (restEquiv i)).toNat : ℕ) : ℤ) : ℝ) / (k : ℝ) := by
            field_simp
          have hR : ((p : ℝ) * (z (idx1 hn) : ℝ)) / (k : ℝ) = (p : ℝ) * ((z (idx1 hn) : ℝ) / (k : ℝ)) := by ring
          linarith
        · rw [abs_div, abs_of_pos hkpos, div_le_iff₀ hkpos, ← hkR]; exact_mod_cast h2
        · rw [h1ms, abs_div, abs_of_pos hkpos, ← add_div, mul_div_assoc']
          exact div_le_div_of_nonneg_right (by exact_mod_cast h3) hkpos.le
        · rw [h1ms, abs_div, abs_of_pos hkpos]
          have h4R : ((qN : ℝ) - (p : ℝ)) * |(z (idx0 hn) : ℝ)| +
              (p : ℝ) * ((qN : ℝ) - 1) * (z (idx1 hn) : ℝ) ≤
              (qN : ℝ) * ((qN : ℝ) - 1) *
              (((kN - ∑ i : Fin d, (z (restEquiv i)).toNat : ℕ) : ℤ) : ℝ) := by exact_mod_cast h4
          have := div_le_div_of_nonneg_right h4R hkpos.le
          have hL : (((qN : ℝ) - (p : ℝ)) * |(z (idx0 hn) : ℝ)| +
              (p : ℝ) * ((qN : ℝ) - 1) * (z (idx1 hn) : ℝ)) / (k : ℝ) =
              ((qN : ℝ) - (p : ℝ)) * (|(z (idx0 hn) : ℝ)| / (k : ℝ)) +
              (p : ℝ) * ((qN : ℝ) - 1) * ((z (idx1 hn) : ℝ) / (k : ℝ)) := by ring
          have hR : ((qN : ℝ) * ((qN : ℝ) - 1) *
              (((kN - ∑ i : Fin d, (z (restEquiv i)).toNat : ℕ) : ℤ) : ℝ)) / (k : ℝ) =
              (qN : ℝ) * ((qN : ℝ) - 1) *
              ((((kN - ∑ i : Fin d, (z (restEquiv i)).toNat : ℕ) : ℤ) : ℝ) / (k : ℝ)) := by ring
          linarith
      · ext i; simp only [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hkpos.ne']
  -- Partition the lattice points by `f : Fin d → Fin (kN + 1)` with `∑ f ≤ kN`
  let Fset := (Finset.univ : Finset (Fin d → Fin (kN + 1))).filter
    (fun f => ∑ i : Fin d, (f i).val ≤ kN)
  -- Explicit finite bounding box for `(z0, z1)` so we can use `Finset.card_sigma` directly
  let Box2 : Finset (ℤ × ℤ) :=
    Finset.Icc (-(qN : ℤ) * (kN : ℤ)) ((qN : ℤ) * (kN : ℤ)) ×ˢ
    Finset.Icc (-(qN : ℤ) * (kN : ℤ) - (kN : ℤ)) ((qN : ℤ) * (kN : ℤ))
  have hP2_in_box : ∀ s ≤ kN, ∀ z : ℤ × ℤ, P2 s z → z ∈ Box2 := fun s hs z hz => by
    simp only [Box2, Finset.mem_product, Finset.mem_Icc]
    have habs := abs_le.mp hz.2.1
    refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
    · have hp_ge : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
      have h1 := hz.1
      have hms_le : ((kN - s : ℕ) : ℤ) ≤ (kN : ℤ) := by omega
      have hpk : ((kN - s : ℕ) : ℤ) ≤ (p : ℤ) * (kN : ℤ) := by nlinarith only [hp_ge, hms_le]
      have hmul : (p : ℤ) * (-(qN : ℤ) * (kN : ℤ) - (kN : ℤ)) ≤ (p : ℤ) * z.2 := by
        linarith only [h1, hpk]
      by_contra hlt; push Not at hlt
      have hpos : (0 : ℤ) < (p : ℤ) := by omega
      have := mul_lt_mul_of_pos_left hlt hpos
      linarith only [hmul, this]
    · have h1 : z.2 ≤ (qN : ℤ) * ((kN - s : ℕ) : ℤ) := by linarith only [hz.2.2.1, abs_nonneg z.1]
      have h2 : (qN : ℤ) * ((kN - s : ℕ) : ℤ) ≤ (qN : ℤ) * (kN : ℤ) :=
        mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg qN)
      linarith only [h1, h2]
  let Sig := Fset.sigma fun f => Box2.filter (P2 (∑ i : Fin d, (f i).val))
  let toZ : ((f : Fin d → Fin (kN + 1)) × (ℤ × ℤ)) → (Fin n → ℤ) := fun p i =>
    if h0 : i.val = 0 then p.2.1
    else if h1 : i.val = 1 then p.2.2
    else ((p.1 ⟨i.val - 2, by omega⟩).val : ℤ)
  have htoZ_rest : ∀ (f : Fin d → Fin (kN + 1)) (z2 : ℤ × ℤ) (i : Fin d),
      toZ ⟨f, z2⟩ (restEquiv i) = ((f i).val : ℤ) := fun f z2 i => by
    have hidx : (⟨(restEquiv i).val - 2, by simp [restEquiv]⟩ : Fin d) = i :=
      Fin.ext (by simp [restEquiv])
    simp only [toZ, dif_neg (show (restEquiv i).val ≠ 0 by simp [restEquiv]),
      dif_neg (show (restEquiv i).val ≠ 1 by simp [restEquiv]), hidx]
  have htoZ_inj : Set.InjOn toZ (Sig : Set _) := by
    intro a ha b hb heq
    have hz0 : a.2.1 = b.2.1 := by
      have := congrFun heq (idx0 hn); simpa [toZ, idx0] using this
    have hz1 : a.2.2 = b.2.2 := by
      have := congrFun heq (idx1 hn); simpa [toZ, idx1] using this
    have hf : a.1 = b.1 := by
      ext i
      have := congrFun heq (restEquiv i)
      rw [htoZ_rest, htoZ_rest] at this
      exact_mod_cast this
    rcases a with ⟨fa, za⟩; rcases b with ⟨fb, zb⟩
    dsimp only at hf hz0 hz1
    subst hf; cases za; cases zb; dsimp only at hz0 hz1; subst hz0; subst hz1; rfl
  have himg : toZ '' (Sig : Set _) =
      {z : Fin n → ℤ | ∃ x ∈ OMA.S_arxiv_2601_22992.rationalHull (vertsHn n p),
        (k : ℝ) • x = fun i => (z i : ℝ)} := by
    ext z
    rw [Set.mem_ofPred_eq, hmem_lat]
    constructor
    · rintro ⟨⟨f, z2⟩, hmem, rfl⟩
      simp only [Sig, Finset.mem_coe, Finset.mem_sigma, Fset, Finset.mem_filter,
        Finset.mem_univ, true_and] at hmem
      refine ⟨fun i => by rw [htoZ_rest]; exact Nat.cast_nonneg _, ?_, ?_⟩
      · have hsum_eq : ∑ i : Fin d, toZ ⟨f, z2⟩ (restEquiv i) = ((∑ i : Fin d, (f i).val : ℕ) : ℤ) := by
          push_cast; exact Finset.sum_congr rfl fun i _ => htoZ_rest f z2 i
        rw [hsum_eq]; exact_mod_cast hmem.1
      · have hs_eq : ∑ i : Fin d, (toZ ⟨f, z2⟩ (restEquiv i)).toNat = ∑ i : Fin d, (f i).val :=
          Finset.sum_congr rfl fun i _ => by rw [htoZ_rest]; exact Int.toNat_natCast _
        rw [hs_eq]
        simpa [toZ, idx0, idx1] using hmem.2.2
    · rintro ⟨hz_nn, hsum_le, hP2⟩
      have hlt : ∀ i : Fin d, (z (restEquiv i)).toNat < kN + 1 := fun i => by
        have h1 : z (restEquiv i) ≤ ∑ j : Fin d, z (restEquiv j) :=
          Finset.single_le_sum (fun j _ => hz_nn j) (Finset.mem_univ i)
        omega
      let f : Fin d → Fin (kN + 1) := fun i => ⟨(z (restEquiv i)).toNat, hlt i⟩
      have hf_sum : ∑ i : Fin d, (f i).val ≤ kN := by
        have : ((∑ i : Fin d, (f i).val : ℕ) : ℤ) = ∑ i : Fin d, z (restEquiv i) := by
          push_cast; exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (hz_nn i)
        omega
      refine ⟨⟨f, (z (idx0 hn), z (idx1 hn))⟩, ?_, ?_⟩
      · simp only [Sig, Finset.mem_coe, Finset.mem_sigma, Fset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨hf_sum, hP2_in_box _ hf_sum _ hP2, hP2⟩
      · ext i
        simp only [toZ]
        by_cases hi0 : i.val = 0
        · rw [dif_pos hi0]; congr 1; exact Fin.ext hi0.symm
        · rw [dif_neg hi0]
          by_cases hi1 : i.val = 1
          · rw [dif_pos hi1]; congr 1; exact Fin.ext hi1.symm
          · rw [dif_neg hi1]
            have h1 : restEquiv ⟨i.val - 2, by omega⟩ = i := by apply Fin.ext; simp [restEquiv]; omega
            dsimp only [f]
            have hnn_i : 0 ≤ z i := by rw [← h1]; exact hz_nn ⟨i.val - 2, by omega⟩
            rw [h1]; exact Int.toNat_of_nonneg hnn_i
  rw [OMA.S_arxiv_2601_22992.latticeCount, ← himg, htoZ_inj.ncard_image,
      Set.ncard_coe_finset, Finset.card_sigma]
  push_cast
  have hfib : ∀ f ∈ Fset,
      ((Box2.filter (P2 (∑ i : Fin d, (f i).val))).card : ℚ) =
      let m : ℕ := kN - ∑ i : Fin d, (f i).val
      (q ^ 2 * (kN : ℚ) ^ 2 + 2 * q * (kN : ℚ) + 1) * 1 +
      (2 * q ^ 2 * (kN : ℚ) + q) * (m : ℚ) -
      q ^ 2 * (m : ℚ) ^ 2 +
      2 * q * (kN : ℚ) * ((m / p : ℕ) : ℚ) +
      (((p : ℚ) ^ 3 - (p : ℚ) ^ 2 + (p : ℚ)) * (m : ℚ) ^ 2 +
       ((p : ℚ) ^ 2 - (p : ℚ) + 3 - 2 * q) * (m : ℚ)) := by
    intro f hf
    simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    set s := ∑ i : Fin d, (f i).val
    set m := kN - s
    have hset_eq : ((Box2.filter (P2 s) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) = {z : ℤ × ℤ | P2 s z} := by
      ext z; simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      exact hP2_in_box s hf z
    have hnc : (Box2.filter (P2 s)).card = ({z : ℤ × ℤ | P2 s z} : Set (ℤ × ℤ)).ncard := by
      rw [← hset_eq, Set.ncard_coe_finset]
    rw [hnc, fiber2D_count hp kN s hf]
    have hpent := upperPentagonCount_add_div hp m
    have hs_cast : (s : ℚ) = (kN : ℚ) - (m : ℚ) := by
      have : s + m = kN := by omega
      have : (s : ℚ) + (m : ℚ) = (kN : ℚ) := by exact_mod_cast this
      linarith
    push_cast
    rw [hs_cast]
    linear_combination hpent
  rw [Finset.sum_congr rfl hfib]
  have h1 := sum_simplex_tuples d (fun m =>
    (q ^ 2 * (kN : ℚ) ^ 2 + 2 * q * (kN : ℚ) + 1) * 1 +
    (2 * q ^ 2 * (kN : ℚ) + q) * (m : ℚ) -
    q ^ 2 * (m : ℚ) ^ 2 +
    2 * q * (kN : ℚ) * ((m / p : ℕ) : ℚ) +
    (((p : ℚ) ^ 3 - (p : ℚ) ^ 2 + (p : ℚ)) * (m : ℚ) ^ 2 +
     ((p : ℚ) ^ 2 - (p : ℚ) + 3 - 2 * q) * (m : ℚ))) kN
  rw [h1, iterSum_add, iterSum_add, iterSum_sub, iterSum_add,
      iterSum_const_mul, iterSum_const_mul, iterSum_const_mul, iterSum_const_mul]

lemma case_p_ge_two (n p : ℕ) (hn : 2 ≤ n) (hp : 2 ≤ p) :
    ∃ (v : Finset (Fin n → ℚ)) (c : Fin (n + 1) → ℤ → ℚ),
      affineSpan ℝ (OMA.S_arxiv_2601_22992.rationalHull v) = ⊤ ∧
      (∀ k : ℤ, 1 ≤ k →
        (OMA.S_arxiv_2601_22992.latticeCount (OMA.S_arxiv_2601_22992.rationalHull v) k : ℚ) =
          ∑ i : Fin (n + 1), c i k * (k : ℚ) ^ i.val) ∧
      (∀ i : Fin (n + 1), OMA.S_arxiv_2601_22992.HasLeastPeriod (c i) (if i.val = 1 then p else 1)) := by
  set d := n - 2
  set q : ℚ := (qVal p : ℚ)
  have hq_pos : (0 : ℚ) < q := by have := qVal_ge_three hp; dsimp only [q]; positivity
  obtain ⟨P0, hP0deg, hP0⟩ := exists_poly_iterSum d (1 : Polynomial ℚ)
  obtain ⟨P1, hP1deg, hP1⟩ := exists_poly_iterSum d (Polynomial.X : Polynomial ℚ)
  obtain ⟨P2, hP2deg, hP2⟩ := exists_poly_iterSum d (Polynomial.X ^ 2 : Polynomial ℚ)
  obtain ⟨Pdiv, ψ, hPdiv_deg, hψ_least, hdiv⟩ := iterSum_div_decomp (by omega : 0 < p) d
  let Ppent_in : Polynomial ℚ :=
    Polynomial.C ((p : ℚ) ^ 3 - (p : ℚ) ^ 2 + (p : ℚ)) * Polynomial.X ^ 2 +
    Polynomial.C ((p : ℚ) ^ 2 - (p : ℚ) + 3 - 2 * q) * Polynomial.X
  obtain ⟨Ppent, hPpent_deg, hPpent⟩ := exists_poly_iterSum d Ppent_in
  have hPpent_in_deg : Ppent_in.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
    · refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X]
      omega
  let Ptot : Polynomial ℚ :=
    (Polynomial.C (q ^ 2) * Polynomial.X ^ 2 + Polynomial.C (2 * q) * Polynomial.X + 1) * P0 +
    (Polynomial.C (2 * q ^ 2) * Polynomial.X + Polynomial.C q) * P1 -
    Polynomial.C (q ^ 2) * P2 +
    Polynomial.C (2 * q) * Polynomial.X * Pdiv +
    Ppent
  have hPtot_deg : Ptot.natDegree ≤ n := by
    have hdeg_poly : ∀ (a b c : ℚ),
        (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).natDegree ≤ 2 := by
      intro a b c
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by rw [Polynomial.natDegree_C]; omega))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
      · refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X]; omega
    have hdeg_lin : ∀ (a b : ℚ),
        (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 := by
      intro a b
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by rw [Polynomial.natDegree_C]; omega))
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X]
    have hd0 : P0.natDegree ≤ d := by simpa using hP0deg
    have hd1 : P1.natDegree ≤ d + 1 := by simp [Polynomial.natDegree_X] at hP1deg; omega
    have hd2 : P2.natDegree ≤ d + 2 := by simp at hP2deg; omega
    have hd3 : Pdiv.natDegree ≤ d + 1 := hPdiv_deg
    have hd4 : Ppent.natDegree ≤ d + 2 := by omega
    have h1 : ((Polynomial.C (q ^ 2) * Polynomial.X ^ 2 + Polynomial.C (2 * q) * Polynomial.X + 1) * P0).natDegree ≤ n := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have := hdeg_poly (q ^ 2) (2 * q) 1
      simp only [map_one] at this
      omega
    have h2 : ((Polynomial.C (2 * q ^ 2) * Polynomial.X + Polynomial.C q) * P1).natDegree ≤ n := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have := hdeg_lin (2 * q ^ 2) q; omega
    have h3 : (Polynomial.C (q ^ 2) * P2).natDegree ≤ n := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]; omega
    have h4 : (Polynomial.C (2 * q) * Polynomial.X * Pdiv).natDegree ≤ n := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have : (Polynomial.C (2 * q) * Polynomial.X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X]
      omega
    have h5 : Ppent.natDegree ≤ n := by omega
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ h5)
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ h4)
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ h3)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
  let c : Fin (n + 1) → ℤ → ℚ := fun i k =>
    if i.val = 1 then Ptot.coeff 1 + 2 * q * ψ k else Ptot.coeff i.val
  refine ⟨vertsHn n p, c, affineSpan_Hn_eq_top hn hp, ?_, ?_⟩
  · intro k hk
    rw [latticeCount_Hn hn hp k hk]
    dsimp only
    set kN := k.toNat
    have hkN : (kN : ℤ) = k := Int.toNat_of_nonneg (by omega)
    have hkQ : (kN : ℚ) = (k : ℚ) := by exact_mod_cast hkN
    have hiter0 : iterSum d (fun _ => (1 : ℚ)) kN = P0.eval (kN : ℚ) := by
      simpa using hP0 kN
    have hiter1 : iterSum d (fun m => (m : ℚ)) kN = P1.eval (kN : ℚ) := by
      simpa using hP1 kN
    have hiter2 : iterSum d (fun m => (m : ℚ) ^ 2) kN = P2.eval (kN : ℚ) := by
      simpa using hP2 kN
    have hiter_pent : iterSum d (fun m =>
        ((p : ℚ) ^ 3 - (p : ℚ) ^ 2 + (p : ℚ)) * (m : ℚ) ^ 2 +
        ((p : ℚ) ^ 2 - (p : ℚ) + 3 - 2 * q) * (m : ℚ)) kN = Ppent.eval (kN : ℚ) := by
      simpa [Ppent_in] using hPpent kN
    rw [hiter0, hiter1, hiter2, hdiv kN, hiter_pent, hkN]
    have hPtot_eval :
        (q ^ 2 * (kN : ℚ) ^ 2 + 2 * q * (kN : ℚ) + 1) * P0.eval (kN : ℚ) +
        (2 * q ^ 2 * (kN : ℚ) + q) * P1.eval (kN : ℚ) -
        q ^ 2 * P2.eval (kN : ℚ) +
        2 * q * (kN : ℚ) * (Pdiv.eval (kN : ℚ) + ψ k) +
        Ppent.eval (kN : ℚ) =
        Ptot.eval (k : ℚ) + 2 * q * ψ k * (k : ℚ) := by
      rw [← hkQ]
      simp only [Ptot, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      ring
    rw [hPtot_eval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPtot_deg),
        ← Fin.sum_univ_eq_sum_range]
    let j1 : Fin (n + 1) := ⟨1, by omega⟩
    have hsum_c : ∑ i : Fin (n + 1), c i k * (k : ℚ) ^ i.val =
        (∑ i : Fin (n + 1), Ptot.coeff i.val * (k : ℚ) ^ i.val) + 2 * q * ψ k * (k : ℚ) := by
      have hdiff : ∀ i : Fin (n + 1),
          c i k * (k : ℚ) ^ i.val = Ptot.coeff i.val * (k : ℚ) ^ i.val +
            if i = j1 then 2 * q * ψ k * (k : ℚ) else 0 := by
        intro i
        by_cases hi : i = j1
        · subst hi; simp [c, j1]; ring
        · have hne : i.val ≠ 1 := fun h => hi (Fin.ext h)
          simp [c, hi, hne]
      simp only [hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum_c]
  · intro i
    dsimp only [c]
    split_ifs with hi
    · exact hasLeastPeriod_add_mul hψ_least (Ptot.coeff 1) (2 * q) (by positivity)
    · exact hasLeastPeriod_const (Ptot.coeff i.val)

end CasePGe2

theorem main_proof :
    ∀ (n p : ℕ), 2 ≤ n → 0 < p →
      ∃ (v : Finset (Fin n → ℚ)) (c : Fin (n + 1) → ℤ → ℚ),
        affineSpan ℝ (OMA.S_arxiv_2601_22992.rationalHull v) = ⊤ ∧
        (∀ k : ℤ, 1 ≤ k →
          (OMA.S_arxiv_2601_22992.latticeCount (OMA.S_arxiv_2601_22992.rationalHull v) k : ℚ) =
            ∑ i : Fin (n + 1), c i k * (k : ℚ) ^ i.val) ∧
        (∀ i : Fin (n + 1), OMA.S_arxiv_2601_22992.HasLeastPeriod (c i) (if i.val = 1 then p else 1)) := by
  intro n p hn hp
  by_cases hp1 : p = 1
  · subst hp1
    simpa using case_p_eq_one n hn
  · exact case_p_ge_two n p hn (by omega)

end ARXIV260122992

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_22992.main := ARXIV260122992.main_proof
