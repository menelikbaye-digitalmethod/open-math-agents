import OMAStatements.S_mo_441596
import Mathlib
open MeasureTheory Filter
open scoped Topology
theorem OMA.solution : type_of% @OMA.S_mo_441596.main := by
  intro X _ _ _ _ μ _ _ f ψ b hb c hc hs
  let T := ContinuousMap.toLp (E := ℝ) 2 μ ℝ
  have h : Summable (fun k => c k • ψ k) := Summable.of_norm (by simpa [norm_smul, Real.norm_eq_abs] using hs)
  let g := ∑' k, c k • ψ k
  have hg : HasSum (fun k => c k • ψ k) g := h.hasSum
  have hcoef (k : ℕ) : b.repr (T f) k = c k := by
    rw [b.repr_apply_apply, hb, hc, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp μ (p := 2) (𝕜 := ℝ) (ψ k), ContinuousMap.coeFn_toLp μ (p := 2) (𝕜 := ℝ) f] with x hx hy
    change inner ℝ _ _ = _
    rw [hx, show ((T f : Lp ℝ 2 μ) : X → ℝ) x = f x from hy]
    rfl
  have he : T g = T f := by
    apply HasSum.unique (T.hasSum hg)
    simpa only [map_smul, ← hcoef, hb] using b.hasSum_repr (T f)
  have eq : g = f := ContinuousMap.toLp_injective μ he
  have ht := hg.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  simpa [eq, Function.comp_def] using ((tendsto_const_nhds (x := f)).sub ht).norm
