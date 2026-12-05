import OMAStatements.S_mo_263791
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Proof of the sharp failure example, the spectral lower bound for the mean,
and a finite-law tail bound obtained by controlling atom counts. -/

namespace OMA.S_mo_263791

private lemma bernoulliLower (n : ℕ) (p : ℝ) (hp' : p ≤ 1) :
    1 - (n : ℝ) * p ≤ (1 - p) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    calc
      1 - ((n : ℝ) + 1) * p ≤ (1 - (n : ℝ) * p) * (1 - p) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg p)]
      _ ≤ (1 - p) ^ n * (1 - p) :=
        mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hp')

end OMA.S_mo_263791

open OMA.S_mo_263791

private theorem sharpLowerTail : ∀ n : ℕ, 0 < n → ∀ b : ℝ, 0 ≤ b → b < 1 →
    ∃ p lo hi : ℝ, 0 < p ∧ p < 1 ∧ 0 < lo ∧ lo < hi ∧
      (1 - p) * lo + p * hi = 1 ∧ b < lowerTail n p lo hi := by
  classical
  intro n hn b hb hb1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let p : ℝ := (1 - b) / (2 * ((n : ℝ) + 1))
  have hp : 0 < p := by dsimp [p]; positivity
  have hscale : p * (2 * ((n : ℝ) + 1)) = 1 - b := by
    dsimp [p]
    field_simp
  have hp1 : p < 1 := by nlinarith [mul_pos hp hn']
  let hi : ℝ := 1 / 4 + 3 / (4 * p)
  have hhi : (1 / 4 : ℝ) < hi := by
    dsimp [hi]
    linarith [div_pos (by norm_num : (0 : ℝ) < 3) (mul_pos (by norm_num : (0 : ℝ) < 4) hp)]
  refine ⟨p, 1 / 4, hi, hp, hp1, by norm_num, hhi, ?_, ?_⟩
  · dsimp [hi]
    field_simp [hp.ne']
    ring
  · have hempty : (n : ℝ) * (1 / 4 : ℝ) < (n : ℝ) / 2 := by linarith
    let w : Finset (Fin n) → ℝ := fun s =>
      if (s.card : ℝ) * hi + ((n - s.card : ℕ) : ℝ) * (1 / 4 : ℝ) < (n : ℝ) / 2
      then p ^ s.card * (1 - p) ^ (n - s.card) else 0
    have hw (s : Finset (Fin n)) : 0 ≤ w s := by
      dsimp [w]
      split_ifs
      · exact mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (sub_nonneg.mpr hp1.le) _)
      · exact le_rfl
    have hemass : w ∅ = (1 - p) ^ n := by
      simp only [w, Finset.card_empty, Nat.cast_zero, zero_mul, zero_add, Nat.sub_zero,
        if_pos hempty, pow_zero, one_mul]
    have htotal : w ∅ ≤ ∑ s : Finset (Fin n), w s :=
      Finset.single_le_sum (f := w) (fun s _ => hw s) (Finset.mem_univ ∅)
    change b < ∑ s : Finset (Fin n), w s
    rw [hemass] at htotal
    exact lt_of_lt_of_le (by nlinarith [mul_pos hp hn'] : b < 1 - (n : ℝ) * p)
      ((bernoulliLower n p hp1.le).trans htotal)

open MeasureTheory Matrix
open scoped BigOperators MatrixOrder

namespace OMA.S_mo_263791

theorem mean_posDef {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Matrix ι ι ℝ)
    (hInt : ∀ i j, Integrable (fun ω => X ω i j) μ)
    (hPos : ∀ᵐ ω ∂μ, (X ω).PosDef) :
    (entryMean μ X).PosDef := by
  classical
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    change (∫ ω, X ω j i ∂μ) = ∫ ω, X ω i j ∂μ
    apply integral_congr_ae
    filter_upwards [hPos] with ω hω
    exact hω.1.apply i j
  · intro v hv
    let q := fun ω => ∑ i, ∑ j, v i * (X ω i j * v j)
    have hterm : ∀ i j, Integrable (fun ω => v i * (X ω i j * v j)) μ :=
      fun i j => ((hInt i j).mul_const _).const_mul _
    have hq : Integrable q μ :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j
    have hqpos : ∀ᵐ ω ∂μ, 0 < q ω := by
      filter_upwards [hPos] with ω hω
      simpa [q, dotProduct, Matrix.mulVec, Finset.mul_sum] using hω.dotProduct_mulVec_pos hv
    have hs : Function.support q =ᵐ[μ] Set.univ := by
      filter_upwards [hqpos] with ω hω
      apply propext
      change (ω ∈ Function.support q) ↔ ω ∈ (Set.univ : Set Ω)
      simp [Function.mem_support, hω.ne']
    have hp : 0 < ∫ ω, q ω ∂μ :=
      (integral_pos_iff_support_of_nonneg_ae (hqpos.mono fun _ h => h.le) hq).2
        (by rw [measure_congr hs, measure_univ]; norm_num)
    have hexp : (∫ ω, q ω ∂μ) = ∑ i, ∑ j, v i * (entryMean μ X i j * v j) := by
      dsimp only [q]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ fun j _ => hterm i j]
      simp only [integral_const_mul, integral_mul_const, entryMean]
    simpa [hexp, dotProduct, Matrix.mulVec, Finset.mul_sum] using hp

theorem mean_has_floor {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Matrix ι ι ℝ)
    (hInt : ∀ i j, Integrable (fun ω => X ω i j) μ)
    (hPos : ∀ᵐ ω ∂μ, (X ω).PosDef) :
    ∃ c : ℝ, 0 < c ∧ (entryMean μ X - c • 1).PosSemidef := by
  have h := (mean_posDef μ X hInt hPos).isStrictlyPositive
  obtain ⟨c, hc, hb⟩ := (CFC.exists_pos_algebraMap_le_iff h.isSelfAdjoint).2
    (fun x hx => h.spectrum_pos hx)
  exact ⟨c, hc, by simpa only [Algebra.algebraMap_eq_smul_one] using (Matrix.le_iff.mp hb)⟩

end OMA.S_mo_263791

open scoped BigOperators Classical
open Finset

namespace OMA.FiniteMatrixConcentration

private def countAtom {n m : ℕ} (s : Fin n → Fin m) (a : Fin m) : ℕ :=
  (univ.filter fun j => s j = a).card

private theorem sum_by_atom {n m : ℕ} {V : Type*} [AddCommMonoid V]
    (s : Fin n → Fin m) (A : Fin m → V) :
    (∑ j, A (s j)) = ∑ a, countAtom s a • A a := by
  classical
  calc
    (∑ j, A (s j)) = ∑ j, ∑ a : Fin m, if s j = a then A a else 0 := by simp
    _ = ∑ a, ∑ j, if s j = a then A a else 0 := Finset.sum_comm
    _ = ∑ a, countAtom s a • A a := by simp [countAtom, ← Finset.sum_filter]

private theorem good_sample {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (p : Fin m → ℝ) (A : Fin m → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ a, (A a).PosDef)
    (s : Fin n → Fin m) (hs : ∀ a, (n : ℝ) * p a / 2 < countAtom s a) :
    ((1 / (n : ℝ)) • (∑ j, A (s j)) - (1 / 2 : ℝ) • (∑ a, p a • A a)).PosDef := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  rw [sum_by_atom s A, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Matrix.posDef_sum Finset.univ_nonempty
  intro a _
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, ← sub_smul]
  apply (hA a).smul
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := hs a
  field_simp
  nlinarith

private theorem count_mgf {m n : ℕ} (p : Fin m → ℝ) (hp : ∑ a, p a = 1)
    (a : Fin m) :
    (∑ s : Fin n → Fin m, (∏ j, p (s j)) * Real.exp (-(countAtom s a : ℝ))) =
      (1 + p a * (Real.exp (-1) - 1))^n := by
  classical
  have he (s : Fin n → Fin m) : Real.exp (-(countAtom s a : ℝ)) =
      ∏ j, (if s j = a then Real.exp (-1) else 1) := by
    rw [Finset.prod_ite]
    simp [countAtom, ← Real.exp_nat_mul]
  have hsingle (b : Fin m) : p b * (if b = a then Real.exp (-1) else 1) =
      p b + (if b = a then p a * (Real.exp (-1) - 1) else 0) := by
    by_cases h : b = a
    · simp [h]
      ring
    · simp [h]
  simp_rw [he, ← Finset.prod_mul_distrib]
  simpa [Fintype.piFinset_univ, hsingle, Finset.sum_add_distrib, hp] using
    (Finset.sum_pow' (univ : Finset (Fin m))
      (fun b => p b * (if b = a then Real.exp (-1) else 1)) n).symm

private theorem atom_bound {m n : ℕ} (p : Fin m → ℝ) (hpos : ∀ a, 0 ≤ p a)
    (hp : ∑ a, p a = 1) (a : Fin m) :
    (∑ s : Fin n → Fin m, (∏ j, p (s j)) *
      Real.exp ((n : ℝ) * p a / 2 - (countAtom s a : ℝ))) ≤
      Real.exp (-(n : ℝ) * p a / 8) := by
  have ha : p a ≤ 1 := hp ▸ Finset.single_le_sum (f := p) (fun b _ => hpos b) (mem_univ a)
  have hbase : 0 ≤ 1 + p a * (Real.exp (-1) - 1) := by
    nlinarith [mul_nonneg (hpos a) (Real.exp_nonneg (-1))]
  have hc : Real.exp (-1) - 1 ≤ -(5 / 8 : ℝ) := by linarith [Real.exp_neg_one_lt_d9]
  have hn : 0 ≤ (n : ℝ) * p a := mul_nonneg (Nat.cast_nonneg _) (hpos a)
  calc
    _ = Real.exp ((n : ℝ) * p a / 2) * ∑ s : Fin n → Fin m,
          (∏ j, p (s j)) * Real.exp (-(countAtom s a : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        rw [sub_eq_add_neg, Real.exp_add]
        ring
    _ = Real.exp ((n : ℝ) * p a / 2) * (1 + p a * (Real.exp (-1) - 1))^n := by rw [count_mgf p hp]
    _ ≤ Real.exp ((n : ℝ) * p a / 2) * Real.exp (p a * (Real.exp (-1) - 1))^n := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact pow_le_pow_left₀ hbase (by simpa [add_comm] using Real.add_one_le_exp (p a * (Real.exp (-1) - 1))) _
    _ = Real.exp ((n : ℝ) * p a / 2 + n * (p a * (Real.exp (-1) - 1))) := by
      rw [Real.exp_add, Real.exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hc hn]

/-- Independent draws from a finite distribution of real symmetric positive
definite matrices. The bad-event probability is at most the sum of the
one-atom lower-tail bounds. -/
theorem finite_matrix_lower_tail {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (p : Fin m → ℝ) (hpos : ∀ a, 0 ≤ p a) (hp : ∑ a, p a = 1)
    (A : Fin m → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ a, (A a).PosDef) :
    (∑ s ∈ (univ : Finset (Fin n → Fin m)).filter (fun s =>
      ¬ ((1 / (n : ℝ)) • (∑ j, A (s j)) - (1 / 2 : ℝ) • (∑ a, p a • A a)).PosDef),
      ∏ j, p (s j)) ≤ ∑ a, Real.exp (-(n : ℝ) * p a / 8) := by
  classical
  let B := (univ : Finset (Fin n → Fin m)).filter (fun s =>
    ¬ ((1 / (n : ℝ)) • (∑ j, A (s j)) - (1 / 2 : ℝ) • (∑ a, p a • A a)).PosDef)
  let mass (s : Fin n → Fin m) := ∏ j, p (s j)
  let w (s : Fin n → Fin m) (a : Fin m) := mass s *
    Real.exp ((n : ℝ) * p a / 2 - countAtom s a)
  have hm0 (s : Fin n → Fin m) : 0 ≤ mass s := Finset.prod_nonneg fun j _ => hpos (s j)
  have hw (s : Fin n → Fin m) (a : Fin m) : 0 ≤ w s a := mul_nonneg (hm0 s) (Real.exp_nonneg _)
  have hpoint (s : Fin n → Fin m) (hs : s ∈ B) : mass s ≤ ∑ a, w s a := by
    have hbad := (Finset.mem_filter.mp hs).2
    have hex : ∃ a, (countAtom s a : ℝ) ≤ (n : ℝ) * p a / 2 := by
      by_contra! hall
      exact hbad (good_sample hn hm p A hA s hall)
    obtain ⟨a, ha⟩ := hex
    calc
      mass s = mass s * 1 := (mul_one _).symm
      _ ≤ w s a := mul_le_mul_of_nonneg_left (Real.one_le_exp (sub_nonneg.mpr ha)) (hm0 s)
      _ ≤ ∑ b, w s b := Finset.single_le_sum (f := w s) (fun b _ => hw s b) (mem_univ a)
  change ∑ s ∈ B, mass s ≤ _
  calc
    _ ≤ ∑ s ∈ B, ∑ a, w s a := Finset.sum_le_sum fun s hs => hpoint s hs
    _ ≤ ∑ s : Fin n → Fin m, ∑ a, w s a :=
      Finset.sum_le_univ_sum_of_nonneg fun s => Finset.sum_nonneg fun a _ => hw s a
    _ = ∑ a, ∑ s : Fin n → Fin m, w s a := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun a _ => atom_bound p hpos hp a

end OMA.FiniteMatrixConcentration

theorem OMA.solution : type_of% @OMA.S_mo_263791.main := by
  refine ⟨sharpLowerTail, ?_, ?_⟩
  · intro Ω _ μ _ d _ X hInt hPos
    exact S_mo_263791.mean_has_floor μ X hInt hPos
  · intro d n m hn hm p hpos hp A hA
    exact FiniteMatrixConcentration.finite_matrix_lower_tail hn hm p hpos hp A hA
