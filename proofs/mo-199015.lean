import OMAStatements.S_mo_199015
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend

open Filter TopologicalSpace OMA.S_mo_199015 UniformSpace
open scoped InnerProductSpace Topology

theorem OMA.solution : type_of% @OMA.S_mo_199015.main := by
  classical
  intro 𝕜 E _ _ _
  let j : E →L[𝕜] Completion E := Completion.toComplL
  have hj : Isometry j := (Completion.toComplₗᵢ (𝕜 := 𝕜) (E := E)).isometry
  have hd : DenseRange j := Completion.denseRange_coe
  have hcau (u : ℕ → E) : InnerCauchy 𝕜 u ↔ CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    unfold InnerCauchy
    simp only [dist_eq_norm, norm_eq_sqrt_re_inner (𝕜 := 𝕜)]
  have hcj (u : ℕ → E) : CauchySeq (fun n => j (u n)) ↔ CauchySeq u := by
    simp only [Metric.cauchySeq_iff, hj.dist_eq]
  have hlim (u : ℕ → E) (y : Completion E)
      (hu : Tendsto (fun n => j (u n)) atTop (𝓝 y)) (x : E) :
      innerLimit 𝕜 u x = ⟪y, j x⟫_𝕜 := by
    apply Tendsto.limUnder_eq
    simpa only [j, Completion.coe_toComplL, Completion.inner_coe] using
      (hu.inner (𝕜 := 𝕜) (tendsto_const_nhds : Tendsto (fun _ : ℕ => j x) atTop (𝓝 (j x))))
  have hfun (u : {u : ℕ → E // InnerCauchy 𝕜 u}) :
      ∃ ℓ : E →L[𝕜] 𝕜, innerLimit 𝕜 u.val = ℓ := by
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete ((hcj u.val).mpr ((hcau u.val).mp u.property))
    refine ⟨((InnerProductSpace.toDual 𝕜 (Completion E)) y).comp j, ?_⟩
    funext x
    exact hlim u.val y hy x
  have hseq (ℓ : E →L[𝕜] 𝕜) :
      ∃ u : {u : ℕ → E // InnerCauchy 𝕜 u}, (ℓ : E → 𝕜) = innerLimit 𝕜 u.val := by
    obtain ⟨y, hy⟩ := (InnerProductSpace.toDual 𝕜 (Completion E)).surjective (ℓ.extend j)
    obtain ⟨s, hs, hst⟩ := mem_closure_iff_seq_limit.mp (hd y)
    choose u hu using hs
    have hju : Tendsto (fun n => j (u n)) atTop (𝓝 y) := by
      simpa only [hu] using hst
    refine ⟨⟨u, (hcau u).mpr ((hcj u).mp hju.cauchySeq)⟩, ?_⟩
    funext x
    calc
      ℓ x = ℓ.extend j (j x) := (ℓ.extend_eq hd hj.isUniformInducing x).symm
      _ = ⟪y, j x⟫_𝕜 := congrArg (fun m : Completion E →L[𝕜] 𝕜 => m (j x)) hy.symm
      _ = innerLimit 𝕜 u x := (hlim u y hju x).symm
  change induced (fun (x : E) (ℓ : E →L[𝕜] 𝕜) => ℓ x) Pi.topologicalSpace = weakFromInner 𝕜 E
  simp only [Pi.topologicalSpace, induced_iInf, induced_compose, Function.comp_def, weakFromInner]
  apply le_antisymm
  · refine le_iInf (fun u => ?_)
    obtain ⟨ℓ, he⟩ := hfun u
    rw [he]
    exact iInf_le _ ℓ
  · refine le_iInf (fun ℓ => ?_)
    obtain ⟨u, he⟩ := hseq ℓ
    change _ ≤ induced (ℓ : E → 𝕜) inferInstance
    rw [he]
    exact iInf_le _ u
