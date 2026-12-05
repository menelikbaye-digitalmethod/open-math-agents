import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# First Riesz mean of the Hardy–Littlewood correlations

Integrating the nondecreasing cumulative correlation gives a triangular weight.
The arithmetic hypothesis estimates this smoother sum. A monotone density theorem
then recovers the sharp cutoff, with the factor of two from integrating a linear function.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R1

open Filter HardyLittlewood MeasureTheory
open scoped Topology

/-- Integratinga cumulative sum counts the term at n for an interval of length x − n. -/
private theorem triangular_integral (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in 0..x, ∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, w n) =
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (x - (n : ℝ)) * w n := by
  classical
  let g (n : ℕ) (t : ℝ) := if (n : ℝ) ≤ t then w n else 0
  have hg (n : ℕ) : Monotone (g n) := by
    intro a b hab
    by_cases ha : (n : ℝ) ≤ a
    · simp [g, ha, ha.trans hab]
    · by_cases hb : (n : ℝ) ≤ b <;> simp [g, ha, hb, hw]
  have hterm (n : ℕ) (hn : n ∈ Finset.Ioc 0 ⌊x⌋₊) :
      (∫ t in 0..x, g n t) = (x - (n : ℝ)) * w n := by
    have hnx := (Nat.le_floor_iff hx).1 (Finset.mem_Ioc.mp hn).2
    have hleft : (∫ t in 0..(n : ℝ), g n t) = ∫ _ in 0..(n : ℝ), (0 : ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le (Nat.cast_nonneg n)
        (fun t ht => if_neg (not_le.mpr ht.2))
    have hright : (∫ t in (n : ℝ)..x, g n t) = ∫ _ in (n : ℝ)..x, w n :=
      intervalIntegral.integral_congr_Ioo_of_le hnx (fun t ht => if_pos ht.1.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hg n).intervalIntegrable (a := 0) (b := (n : ℝ))) ((hg n).intervalIntegrable (b := x)),
      hleft, hright]
    simp
  calc
    _ = ∫ t in 0..x, ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n t := by
      apply intervalIntegral.integral_congr_Ioo_of_le hx
      intro t ht
      have hfilter : (Finset.Ioc 0 ⌊x⌋₊).filter (fun n : ℕ => (n : ℝ) ≤ t) =
          Finset.Ioc 0 ⌊t⌋₊ := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Ioc, ← Nat.le_floor_iff ht.1.le]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (Nat.floor_mono ht.2.le)⟩, h.2⟩⟩
      change (∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, w n) = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n t
      rw [← hfilter, Finset.sum_filter]
    _ = _ := (intervalIntegral.integral_finsetSum (fun n _ => (hg n).intervalIntegrable)).trans
      (Finset.sum_congr rfl hterm)

/-- A quadratic asymptotic for the primitive recovers the linear density of a monotone function. -/
def H1 : Prop :=
  ∀ (F : ℝ → ℝ) (c : ℝ), Monotone F → 0 ≤ c →
    Tendsto (fun x : ℝ => (∫ t in 0..x, F t) / x ^ 2) atTop (𝓝 (c / 2)) →
    Tendsto (fun x : ℝ => F x / x) atTop (𝓝 c)

/-- The first Riesz mean of each admissible fixed-shift von Mangoldt correlation. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    Tendsto (fun x : ℝ => (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (x - (n : ℝ)) *
      ∏ i : Fin (k + 2), ArithmeticFunction.vonMangoldt (n + m i)) / x ^ 2)
      atTop (𝓝 ((2 ^ (k + 1) * ∏' (q : {q : ℕ // q.Prime ∧ 3 ≤ q}),
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ (k + 2)) / 2))

theorem main : H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2.H2 := by
  intro density smooth k m hm he hinj hlocal
  let F := fun t : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊t⌋₊,
    ∏ i : Fin (k + 2), ArithmeticFunction.vonMangoldt (n + m i)
  have hF : Monotone F := by
    intro s t hst
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.Ioc_subset_Ioc_right (Nat.floor_mono hst)
    · exact fun n _ _ => Finset.prod_nonneg fun i _ => ArithmeticFunction.vonMangoldt_nonneg
  have hc := OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2.singular_series_pos
    m hinj hlocal
  have hB := (smooth m hm he hinj hlocal).congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact congrArg (· / x ^ 2) (triangular_integral
      (fun n => ∏ i : Fin (k + 2), ArithmeticFunction.vonMangoldt (n + m i))
      (fun n => Finset.prod_nonneg fun i _ => ArithmeticFunction.vonMangoldt_nonneg) hx).symm)
  have h := density F _ hF hc.le hB
  simpa [F, Function.comp_def] using h.comp tendsto_natCast_atTop_atTop

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R1
