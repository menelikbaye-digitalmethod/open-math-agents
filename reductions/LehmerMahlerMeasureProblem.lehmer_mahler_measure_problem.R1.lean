import FormalConjectures.Wikipedia.LehmerMahlerMeasureProblem
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Topology.Order.IntermediateValue

-- Reduction LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.R1 of Lehmer's Mahler measure problem
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Lehmer's problem: Smyth's theorem leaves the reciprocal case

Let `M(f)` be the Mahler measure. The row asks for `1 < inf {M(f) : f ∈ ℤ[X], M(f) > 1}`.

* `H1` is Smyth's theorem (1971): an irreducible non-reciprocal `f` with `M(f) > 1` has
  `M(f) ≥ M(X^3 - X - 1)`. It is the sibling row
  `LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.variants.not_reciprocal` word for word
  and has a merged proof (`proofs/LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.variants.not_reciprocal.lean`,
  PR 2886 by @senamakel, a port of the Lean proof of Stephanie Alexander).
* `H2` is Lehmer's problem for irreducible reciprocal polynomials (`f.reverse = f`): a uniform
  bound `c > 1` below their Mahler measures. This is the open part.

`main` factors an arbitrary `f` into irreducibles (`M` is multiplicative and `M(g) ≥ 1` for every
nonzero integer `g`), and uses that `M(X^3 - X - 1) > 1` (its real root exceeds 1, while
`M(g) = 1` forces every root of `g` into the closed unit disc, Mathlib's
`norm_root_le_one_of_mahlerMeasure_eq_one`).
-/

namespace OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1

open Polynomial

/-- Smyth (1971): the non-reciprocal case. -/
def H1 : Prop :=
  ∀ (f : ℤ[X]) (_ : Irreducible f) (_ : LehmerMahlerMeasureProblem.mahlerMeasureZ f > 1)
    (_ : f.reverse ≠ f),
    LehmerMahlerMeasureProblem.mahlerMeasureZ f ≥ LehmerMahlerMeasureProblem.mahlerMeasureZ (X^3 - X - 1)

/-- The open part: Lehmer's problem for irreducible reciprocal polynomials. -/
def H2 : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∀ f : ℤ[X], Irreducible f → f.reverse = f →
    1 < LehmerMahlerMeasureProblem.mahlerMeasureZ f → c ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ f

lemma bridge (p : ℤ[X]) :
    LehmerMahlerMeasureProblem.mahlerMeasureZ p = (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
  rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  rfl

lemma cubic_ne_zero : (X ^ 3 - X - 1 : ℤ[X]) ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp at this

lemma exists_root : ∃ ρ : ℝ, 1 < ρ ∧ ρ ^ 3 = ρ + 1 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 3 - x - 1) (Set.Icc 1 2) := by fun_prop
  obtain ⟨ρ, hmem, h⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2) hcont
    (show (0:ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 - x - 1) 1) ((fun x : ℝ => x ^ 3 - x - 1) 2) by
      norm_num)
  have hc : ρ ^ 3 = ρ + 1 := by simp only at h; linarith
  refine ⟨ρ, ?_, hc⟩
  rcases eq_or_lt_of_le hmem.1 with h1 | h1
  · rw [← h1] at hc; norm_num at hc
  · exact h1

lemma one_lt_cubic : 1 < LehmerMahlerMeasureProblem.mahlerMeasureZ (X ^ 3 - X - 1) := by
  rw [bridge]
  have h1 := one_le_mahlerMeasure_of_ne_zero cubic_ne_zero
  rcases eq_or_lt_of_le h1 with h | h
  · exfalso
    obtain ⟨ρ, hρ, hc⟩ := exists_root
    have hz : (ρ : ℂ) ∈ (X ^ 3 - X - 1 : ℤ[X]).aroots ℂ := by
      rw [mem_aroots]
      refine ⟨?_, ?_⟩
      · exact cubic_ne_zero
      · simp only [map_sub, map_pow, aeval_X, map_one]
        have : ((ρ ^ 3 : ℝ) : ℂ) = ((ρ + 1 : ℝ) : ℂ) := by rw [hc]
        push_cast at this
        rw [this]
        ring
    have := norm_root_le_one_of_mahlerMeasure_eq_one h.symm hz
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
    linarith
  · exact h

lemma measure_unit (g : ℤ[X]) (hg : IsUnit g) :
    LehmerMahlerMeasureProblem.mahlerMeasureZ g = 1 := by
  rw [bridge]
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hg
  rw [Polynomial.map_C, mahlerMeasure_const]
  rcases Int.isUnit_iff.mp hr with h | h <;> simp [h]

lemma measure_mul (p q : ℤ[X]) :
    LehmerMahlerMeasureProblem.mahlerMeasureZ (p * q) =
      LehmerMahlerMeasureProblem.mahlerMeasureZ p * LehmerMahlerMeasureProblem.mahlerMeasureZ q := by
  rw [bridge, bridge, bridge, Polynomial.map_mul, mahlerMeasure_mul]

lemma one_le_measure {p : ℤ[X]} (hp : p ≠ 0) : 1 ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ p := by
  rw [bridge]
  exact one_le_mahlerMeasure_of_ne_zero hp

lemma lower_bound (h1 : H1) (h2 : H2) : ∃ μ : ℝ, 1 < μ ∧ ∀ f : ℤ[X],
    1 < LehmerMahlerMeasureProblem.mahlerMeasureZ f → μ ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ f := by
  obtain ⟨c, hc, hc2⟩ := h2
  refine ⟨min c (LehmerMahlerMeasureProblem.mahlerMeasureZ (X ^ 3 - X - 1)),
    lt_min hc one_lt_cubic, ?_⟩
  intro f
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero =>
    intro h
    rw [bridge, Polynomial.map_zero, mahlerMeasure_zero] at h
    norm_num at h
  | unit u hu =>
    intro h
    rw [measure_unit u hu] at h
    norm_num at h
  | mul a i ha hi ih =>
    intro h
    have hi0 : i ≠ 0 := hi.ne_zero
    have hMa := one_le_measure ha
    have hMi := one_le_measure hi0
    rw [measure_mul] at h ⊢
    rcases eq_or_lt_of_le hMi with he | hlt
    · rw [← he, one_mul] at h ⊢
      exact ih h
    · have hbound : min c (LehmerMahlerMeasureProblem.mahlerMeasureZ (X ^ 3 - X - 1)) ≤
          LehmerMahlerMeasureProblem.mahlerMeasureZ i := by
        by_cases hr : i.reverse = i
        · exact (min_le_left _ _).trans (hc2 i hi hr hlt)
        · exact (min_le_right _ _).trans (h1 i hi hlt hr)
      calc min c (LehmerMahlerMeasureProblem.mahlerMeasureZ (X ^ 3 - X - 1))
          ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ i := hbound
        _ = LehmerMahlerMeasureProblem.mahlerMeasureZ i * 1 := (mul_one _).symm
        _ ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ i * LehmerMahlerMeasureProblem.mahlerMeasureZ a :=
            mul_le_mul_of_nonneg_left hMa (by linarith)

theorem main : H1 → H2 → type_of% @LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem := by
  intro h1 h2
  unfold LehmerMahlerMeasureProblem.lehmerConstant
  obtain ⟨μ, hμ, hb⟩ := lower_bound h1 h2
  have hne : {m | ∃ f : ℤ[X], 1 < LehmerMahlerMeasureProblem.mahlerMeasureZ f ∧
      LehmerMahlerMeasureProblem.mahlerMeasureZ f = m}.Nonempty :=
    ⟨_, X ^ 3 - X - 1, one_lt_cubic, rfl⟩
  refine lt_of_lt_of_le hμ (le_csInf hne ?_)
  rintro m ⟨f, hf, rfl⟩
  exact hb f hf

end OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1
