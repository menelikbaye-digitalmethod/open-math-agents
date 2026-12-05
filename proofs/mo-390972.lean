import OMAStatements.S_mo_390972

/-!
Yes. Send `f : C(X, Prop)` to the closed set `{x | ¬ f x}` and pull back the Hausdorff
(extended) metric topology on closed sets. The complement indicator of a compact `K` goes to `K`
itself, so convergence of indicators is Hausdorff convergence of the sets.
-/

namespace OMA.P390972

open OMA.S_mo_390972 TopologicalSpace Filter

variable {X : Type*} [MetricSpace X]

def zeroSet (f : C(X, Prop)) : Closeds X :=
  ⟨{x | ¬ f x}, by
    have : IsOpen {x | f x} := isOpen_iff_continuous_mem.mpr (by simpa using f.continuous)
    exact this.isClosed_compl⟩

theorem zeroSet_ind (K : Compacts X) : (zeroSet (complementIndicator K) : Set X) = K := by
  ext x
  simp [zeroSet, complementIndicator]

end OMA.P390972

open OMA.S_mo_390972 OMA.P390972 TopologicalSpace Filter in
theorem OMA.solution : type_of% @OMA.S_mo_390972.main := by
  intro X _
  refine ⟨TopologicalSpace.induced zeroSet inferInstance, fun K L => ?_⟩
  rw [nhds_induced, tendsto_comap_iff, EMetric.tendsto_nhds]
  rw [ENNReal.tendsto_nhds_zero]
  simp only [Function.comp_def, Closeds.edist_eq, zeroSet_ind]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h ε hε)
    exact eventually_atTop.2 ⟨N, fun n hn => (hN n hn).le⟩
  · intro h ε hε
    by_cases hεt : ε = ⊤
    · filter_upwards [h 1 one_pos] with n hn
      rw [hεt]
      exact lt_of_le_of_lt hn ENNReal.one_lt_top
    · filter_upwards [h (ε / 2) (ENNReal.half_pos hε.ne')] with n hn
      exact lt_of_le_of_lt hn (ENNReal.half_lt_self hε.ne' hεt)
