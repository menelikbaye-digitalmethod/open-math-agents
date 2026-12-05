import OMAStatements.S_mo_510614
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Reduce the limit of the normalized mean to the boundary limit law for
longest increasing subsequences and domination of its finite-size tails.
The integral of the limiting tail is the Euler–Gompertz constant. -/

namespace OMA.R_mo_510614_R1

open Filter MeasureTheory Set
open scoped BigOperators Topology

/-- Convergence in law, stated using the survival probability on positive levels. -/
def H1 : Prop :=
  ∀ t : ℝ, 0 < t →
    Tendsto (fun n : ℕ =>
      (∑ π : Equiv.Perm (Fin n), (Ioo 0 ((S_mo_510614.firstMin π : ℝ) /
        Real.sqrt n)).indicator (fun _ => (1 : ℝ)) t) / (n.factorial : ℝ))
      atTop (𝓝 (Real.exp (-t) / (1+t)))

/-- An integrable common bound for the finite-size survival functions. -/
def H2 : Prop :=
  ∃ g : ℝ → ℝ, Integrable g ∧ ∀ (n : ℕ) (t : ℝ),
    (∑ π : Equiv.Perm (Fin n), (Ioo 0 ((S_mo_510614.firstMin π : ℝ) /
      Real.sqrt n)).indicator (fun _ => (1 : ℝ)) t) / (n.factorial : ℝ) ≤ g t

theorem main : H1 → H2 → type_of% @OMA.S_mo_510614.main := by
  classical
  intro law dom
  obtain ⟨g, hg, bound⟩ := dom
  let X (n : ℕ) (π : Equiv.Perm (Fin n)) : ℝ := (S_mo_510614.firstMin π : ℝ) / Real.sqrt n
  let T (n : ℕ) (t : ℝ) : ℝ :=
    (∑ π : Equiv.Perm (Fin n), (Ioo 0 (X n π)).indicator (fun _ => (1:ℝ)) t) / (n.factorial:ℝ)
  let F : ℝ → ℝ := (Ioi 0).indicator (fun t : ℝ => Real.exp (-t) / (1+t))
  have hX (n : ℕ) (π : Equiv.Perm (Fin n)) : 0 ≤ X n π :=
    div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hI (x : ℝ) : Integrable ((Ioo 0 x).indicator (fun _ : ℝ => (1:ℝ))) := by
    apply (integrable_indicator_iff measurableSet_Ioo).mpr
    exact integrableOn_const (by simp [Real.volume_Ioo])
  have hT (n : ℕ) : Integrable (T n) :=
    (integrable_finsetSum Finset.univ (fun π _ => hI (X n π))).div_const _
  have hT0 (n : ℕ) (t : ℝ) : 0 ≤ T n t := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro π _
    by_cases ht : t ∈ Ioo 0 (X n π) <;> simp [ht]
  have hpoint (t : ℝ) : Tendsto (fun n => T n t) atTop (𝓝 (F t)) := by
    by_cases ht : 0 < t
    · simpa only [F,Set.indicator_of_mem (Set.mem_Ioi.mpr ht)] using law t ht
    · have hz (n : ℕ) : T n t = 0 := by
        have hn (π : Equiv.Perm (Fin n)) : t ∉ Ioo 0 (X n π) := fun mem => ht mem.1
        simp [T,hn]
      simpa only [hz,F,Set.indicator_of_notMem (show t ∉ Ioi 0 from ht)]
        using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  have hnF (t : ℝ) : 0 ≤ F t :=
    ge_of_tendsto' (hpoint t) (fun n => hT0 n t)
  have hmeas : AEStronglyMeasurable F volume :=
    aestronglyMeasurable_of_tendsto_ae _ (fun n => (hT n).aestronglyMeasurable)
      (Eventually.of_forall hpoint)
  have fi : Integrable F := hg.mono' hmeas (Eventually.of_forall (fun t => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hnF t)]
    exact le_of_tendsto' (hpoint t) (fun n => bound n t)))
  have hsupp : Function.support F = Ioi 0 := by
    ext t
    by_cases ht : 0<t
    · have hden : (1:ℝ)+t ≠ 0 := ne_of_gt (add_pos zero_lt_one ht)
      simp [F,Function.mem_support,ht,Real.exp_ne_zero,hden]
    · simp [F,Function.mem_support,ht]
  have pos : 0 < ∫ t, F t := by
    apply (integral_pos_iff_support_of_nonneg hnF fi).mpr
    rw [hsupp,Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  have htlim := tendsto_integral_of_dominated_convergence g (fun n => (hT n).aestronglyMeasurable)
    hg (fun n => Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hT0 n t)]
      exact bound n t)) (Eventually.of_forall hpoint)
  have slice (x : ℝ) (hx : 0≤x) :
      (∫ t, (Ioo 0 x).indicator (fun _ => (1:ℝ)) t) = x := by
    change (∫ t, (Ioo 0 x).indicator (1 : ℝ → ℝ) t) = x
    rw [integral_indicator_one measurableSet_Ioo,Real.volume_real_Ioo_of_le hx,sub_zero]
  have area (n : ℕ) : (∫ t, T n t) = S_mo_510614.expected n / Real.sqrt n := by
    simp only [T,integral_div]
    rw [integral_finsetSum Finset.univ (fun π _ => hI (X n π))]
    have hs (π : Equiv.Perm (Fin n)) := slice (X n π) (hX n π)
    simp only [hs,X,← Finset.sum_div,S_mo_510614.expected,div_div,mul_comm]
  exact ⟨_,pos,by simpa only [area] using htlim⟩

end OMA.R_mo_510614_R1
