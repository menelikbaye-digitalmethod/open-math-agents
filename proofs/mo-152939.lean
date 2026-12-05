import OMAStatements.S_mo_152939

/-!
# Proof of MO 152939

Since `C` is a finitely generated projective `B`-module, any finite generating family
`s : Fin n → C` gives a surjective `B`-linear map `p : (Fin n → B) →ₗ[B] C` with a `B`-linear
section `q : C →ₗ[B] (Fin n → B)`. Taking `g i := (LinearMap.proj i) ∘ₗ q` and
`f i b := h (b • s i)` decomposes any `A`-linear map `h : C →ₗ[A] A` as
`h = ∑ i, (f i) ∘ₗ ((g i).restrictScalars A)`.
-/

open OMA.S_mo_152939 in
theorem OMA.solution : type_of% @OMA.S_mo_152939.main := by
  intro A B C _ _ _ _ _ _ _ _ _ _ _ h
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := B) (M := C)
  let p : (Fin n → B) →ₗ[B] C := Fintype.linearCombination B s
  have hp : Function.Surjective p := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hs]
  obtain ⟨q, hq⟩ := Module.projective_lifting_property p LinearMap.id hp
  let g : Fin n → (C →ₗ[B] B) := fun i => (LinearMap.proj i).comp q
  let f : Fin n → (B →ₗ[A] A) := fun i =>
    { toFun := fun b => h (b • s i)
      map_add' := fun b₁ b₂ => by rw [add_smul, map_add]
      map_smul' := fun a b => by rw [smul_assoc, map_smul]; rfl }
  refine ⟨n, f, g, ?_⟩
  ext c
  have hc : ∑ i : Fin n, (q c i) • s i = c := by
    have hpc : p (q c) = c := LinearMap.congr_fun hq c
    simpa [p, Fintype.linearCombination_apply] using hpc
  calc
    h c = h (∑ i : Fin n, (q c i) • s i) := by rw [hc]
    _ = ∑ i : Fin n, h ((q c i) • s i) := map_sum h _ _
    _ = (∑ i : Fin n, (f i) ∘ₗ ((g i).restrictScalars A)) c := by
      simp [f, g, LinearMap.sum_apply]
