import OMAStatements.S_mo_59974
import Mathlib
open Filter Topology
theorem OMA.solution : type_of% @OMA.S_mo_59974.main := by
  intro N X V _ _ _ _ _ _ _ _ ρ p hexp D hd
  let A := (Submodule.span ℝ {w | ∃ x v, D x v = w}).topologicalClosure
  let B := (Submodule.span ℝ {w | ∃ n v, ρ n v - v = w}).topologicalClosure
  change A = B
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
    apply Submodule.span_le.mpr
    rintro _ ⟨x,v,rfl⟩
    apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (hd x v)
    apply Filter.Eventually.of_forall
    intro t
    apply B.smul_mem
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_,_,rfl⟩)
  · apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
    apply Submodule.span_le.mpr
    rintro _ ⟨n,v,rfl⟩
    obtain ⟨x,t,rfl⟩ := hexp n
    by_contra hn
    obtain ⟨l,b,hl,hb⟩ := geometric_hahn_banach_closed_point A.convex (Submodule.isClosed_topologicalClosure _) hn
    have kill (w : V) (hw : w ∈ A) : l w = 0 := by
      by_contra h
      have hh := hl _ (A.smul_mem (b / l w) hw)
      simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at hh
    let f := fun s : ℝ => l (ρ (p x (Multiplicative.ofAdd s)) v)
    have hf (s : ℝ) : HasDerivAt f 0 s := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      let w := ρ (p x (Multiplicative.ofAdd s)) v
      have h := l.continuous.continuousAt.tendsto.comp (hd x w)
      have hz : l (D x w) = 0 := kill _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x,w,rfl⟩))
      have hlim : Tendsto (fun u : ℝ => u⁻¹ •
          (l (ρ (p x (Multiplicative.ofAdd u)) w) - l w)) (𝓝[≠] 0) (𝓝 0) := by
        convert h using 1
        · ext u
          simp
        · rw [hz]
      have heq (u : ℝ) : Multiplicative.ofAdd (s + u) = Multiplicative.ofAdd u * Multiplicative.ofAdd s := congrArg _ (add_comm s u)
      simpa [f, w, heq, map_mul, Module.End.mul_apply] using hlim
    have he := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t.toAdd 0
    have he0 : l (ρ (p x t) v) = l v := by simpa [f, show Multiplicative.ofAdd (0:ℝ) = 1 from rfl] using he
    have h0 := hl 0 A.zero_mem
    simp [map_sub, he0] at hb h0
    linarith
