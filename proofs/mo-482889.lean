import OMAStatements.S_mo_482889

open OMA.S_mo_482889
open UniformSpace WithLp
open scoped TensorProduct

namespace TensorCommutator

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The second coordinates of vectors orthogonal to the graph form a dense test domain. -/
private lemma dense_tests [CompleteSpace E] (A : E →ₗ.[𝕜] E) (hA : A.IsClosed) :
    ∃ D : Submodule 𝕜 E, Dense (D : Set E) ∧ ∀ u ∈ D, ∃ v : E,
      ∀ x : A.domain, inner 𝕜 u (A x) = inner 𝕜 v (x : E) := by
  let L := WithLp.linearEquiv 2 𝕜 (E × E)
  let K := A.graph.comap L.toLinearMap
  have hK : IsClosed (K : Set (WithLp 2 (E × E))) :=
    hA.preimage (WithLp.prod_continuous_ofLp 2 E E)
  let D := Kᗮ.map ((LinearMap.snd 𝕜 E E).comp L.toLinearMap)
  refine ⟨D, ?_, ?_⟩
  · rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
    apply bot_unique
    intro z hz
    apply A.graph_fst_eq_zero_snd (x := 0) (hx := rfl)
    change toLp 2 ((0 : E), z) ∈ K
    rw [← hK.submodule_topologicalClosure_eq, ← K.orthogonal_orthogonal_eq_closure]
    intro w hw
    have hwD : (ofLp w).2 ∈ D := ⟨w, hw, rfl⟩
    simpa using hz (ofLp w).2 hwD
  · rintro u ⟨w, hw, rfl⟩
    refine ⟨-(ofLp w).1, fun x => ?_⟩
    have hx : toLp 2 ((x : E), A x) ∈ K := A.mem_graph x
    have h := inner_eq_zero_symm.mp (hw _ hx)
    change inner 𝕜 (ofLp w).1 (x : E) + inner 𝕜 (ofLp w).2 (A x) = 0 at h
    change inner 𝕜 (ofLp w).2 (A x) = _
    rw [inner_neg_left]
    exact eq_neg_of_add_eq_zero_right h

private lemma test_closed_span {S : Set (E × E)} (u v : E)
    (ht : ∀ p ∈ S, inner 𝕜 u p.2 = inner 𝕜 v p.1)
    {p : E × E} (hp : p ∈ (Submodule.span 𝕜 S).topologicalClosure) :
    inner 𝕜 u p.2 = inner 𝕜 v p.1 := by
  let f := (innerSL 𝕜 u).comp (ContinuousLinearMap.snd 𝕜 E E) -
    (innerSL 𝕜 v).comp (ContinuousLinearMap.fst 𝕜 E E)
  have h : Submodule.span 𝕜 S ≤ f.ker := Submodule.span_le.mpr fun q hq =>
    sub_eq_zero.mpr (ht q hq)
  exact sub_eq_zero.mp ((Submodule.span 𝕜 S).topologicalClosure_minimal h f.isClosed_ker hp)

private lemma left_test (A : E →ₗ.[𝕜] E) {u v : E}
    (h : ∀ x : A.domain, inner 𝕜 u (A x) = inner 𝕜 v (x : E)) (w : F)
    {p q : HilbertTensor 𝕜 E F} (hpq : (p, q) ∈ leftGraph A F) :
    inner 𝕜 (pureTensor u w) q = inner 𝕜 (pureTensor v w) p := by
  refine test_closed_span _ _ ?_ hpq
  rintro _ ⟨x, y, rfl⟩
  simp [pureTensor, Completion.inner_coe, h]

private lemma right_test (B : F →ₗ.[𝕜] F) {u v : F}
    (h : ∀ y : B.domain, inner 𝕜 u (B y) = inner 𝕜 v (y : F)) (w : E)
    {p q : HilbertTensor 𝕜 E F} (hpq : (p, q) ∈ rightGraph E B) :
    inner 𝕜 (pureTensor w u) q = inner 𝕜 (pureTensor w v) p := by
  refine test_closed_span _ _ ?_ hpq
  rintro _ ⟨x, y, rfl⟩
  simp [pureTensor, Completion.inner_coe, h]

private lemma tensor_ext {p q : HilbertTensor 𝕜 E F}
    (h : ∀ (u : E) (v : F), inner 𝕜 (pureTensor u v) p = inner 𝕜 (pureTensor u v) q) :
    p = q := by
  apply Completion.denseRange_coe.eq_of_inner_right 𝕜
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp [Completion.coe_zero]
  | tmul u v => exact h u v
  | add x y hx hy => simp [Completion.coe_add, inner_add_left, hx, hy]

end TensorCommutator

open TensorCommutator in
theorem OMA.solution : type_of% @OMA.S_mo_482889.main := by
  intro 𝕜 E F _ _ _ _ _ _ _ A B hA hB x a b ab ba hxb hbab hxa haba
  obtain ⟨D, hD, htestA⟩ := dense_tests A hA
  obtain ⟨G, hG, htestB⟩ := dense_tests B hB
  apply tensor_ext
  have hc : Continuous (fun t : E × F => pureTensor (𝕜 := 𝕜) t.1 t.2) :=
    (Completion.continuous_coe (E ⊗[𝕜] F)).comp TensorProduct.continuous_tmul
  intro u v
  apply (hD.prod hG).induction (P := fun t =>
    inner 𝕜 (pureTensor t.1 t.2) ab = inner 𝕜 (pureTensor t.1 t.2) ba) _ _ (u, v)
  · rintro ⟨s, t⟩ ⟨hs, ht⟩
    obtain ⟨s', hs'⟩ := htestA s hs
    obtain ⟨t', ht'⟩ := htestB t ht
    calc
      _ = inner 𝕜 (pureTensor s' t) b := left_test A hs' t hbab
      _ = inner 𝕜 (pureTensor s' t') x := right_test B ht' s' hxb
      _ = inner 𝕜 (pureTensor s t') a := (left_test A hs' t' hxa).symm
      _ = _ := (right_test B ht' s haba).symm
  · exact isClosed_eq (hc.inner continuous_const) (hc.inner continuous_const)
