import OMAStatements.S_mo_300229

open scoped TensorProduct
open TensorProduct

namespace OMA.S_mo_300229

/-- A relation in the kernel can be shortened by taking commutators after normalizing a coefficient. -/
lemma relations {K R D E ι : Type*} [Field K] [Field R] [DivisionRing D]
    [Algebra K R] [Algebra K D] [Algebra.IsCentral K D] [Ring E] [Nontrivial E]
    [Algebra R E] (f : (R ⊗[K] D) →ₐ[R] E) (b : Module.Basis ι K R) (s : Finset ι) :
    ∀ c : ι → D, f (∑ i ∈ s, b i ⊗ₜ[K] c i) = 0 → ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    intro c hc
    by_cases hz : c j = 0
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hz
      · exact ih c (by simpa [Finset.sum_insert hj, hz] using hc) i hi
    let g (i : ι) := c i * (c j)⁻¹
    have hj1 : g j = 1 := mul_inv_cancel₀ hz
    have hg : f (∑ i ∈ insert j s, b i ⊗ₜ[K] g i) = 0 := by
      have eq := congrArg (fun z : E => z * f ((1 : R) ⊗ₜ[K] (c j)⁻¹)) hc
      simpa only [← map_mul, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, zero_mul, g] using eq
    have comm (d : D) (i : ι) (hi : i ∈ insert j s) : d * g i = g i * d := by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp [hj1]
      apply sub_eq_zero.mp
      apply ih (fun k => d * g k - g k * d) _ i hi
      have heq := congrArg (fun z : E => f ((1 : R) ⊗ₜ[K] d) * z - z * f ((1 : R) ⊗ₜ[K] d)) hg
      simp only [← map_mul, ← map_sub, Finset.mul_sum, Finset.sum_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← Finset.sum_sub_distrib,
        ← TensorProduct.tmul_sub, mul_zero, zero_mul, sub_self] at heq
      simpa only [Finset.sum_insert hj, hj1, one_mul, mul_one, sub_self,
        TensorProduct.tmul_zero, zero_add] using heq
    have scal (i : ι) (hi : i ∈ insert j s) : ∃ k : K, g i = algebraMap K D k :=
      (Algebra.IsCentral.mem_center_iff K).mp <| (Subalgebra.mem_center_iff).mpr (fun d => comm d i hi)
    let k (i : ι) := if hi : i ∈ insert j s then (scal i hi).choose else 0
    have hk (i : ι) (hi : i ∈ insert j s) : g i = algebraMap K D (k i) := by
      simpa only [k, dif_pos hi] using (scal i hi).choose_spec
    have heq : (∑ i ∈ insert j s, b i ⊗ₜ[K] g i) =
        (∑ i ∈ insert j s, k i • b i) ⊗ₜ[K] (1 : D) := by
      rw [TensorProduct.sum_tmul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hk i hi, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    rw [heq] at hg
    change f (algebraMap R (R ⊗[K] D) _) = 0 at hg
    rw [AlgHom.commutes, map_eq_zero] at hg
    have hzero := linearIndependent_iff'.mp b.linearIndependent _ k hg j (Finset.mem_insert_self ..)
    have := hk j (Finset.mem_insert_self ..)
    simp [hj1, hzero] at this

/-- The image of multiplication by any nonzero scalar is the whole simple module. -/
lemma scalarField {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {n : ℕ}
    (f : A →ₐ[R] Module.End R (Fin n → R)) (hs : simpleAction f) : IsField R := by
  classical
  obtain ⟨hnt, hinv⟩ := hs
  obtain ⟨v, w, hne⟩ := hnt.exists_pair_ne
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ w i := by simpa [funext_iff] using hne
  refine ⟨⟨v i, w i, hi⟩, mul_comm, ?_⟩
  intro r hr
  let L : (Fin n → R) →ₗ[R] (Fin n → R) := r • LinearMap.id
  have hL := hinv (LinearMap.range L) (by
    intro a v hv
    obtain ⟨w, rfl⟩ := hv
    exact ⟨f a w, by simp [L]⟩)
  have htop := hL.resolve_left (by
    intro hbot
    have hmem : L (fun _ => 1) ∈ LinearMap.range L := LinearMap.mem_range_self _ _
    rw [hbot, Submodule.mem_bot] at hmem
    exact hr (by simpa [L] using congrFun hmem i))
  have hmem : (fun _ : Fin n => (1 : R)) ∈ LinearMap.range L := by rw [htop]; trivial
  obtain ⟨x, hx⟩ := hmem
  exact ⟨x i, by simpa [L] using congrFun hx i⟩

end OMA.S_mo_300229

theorem OMA.solution : type_of% @OMA.S_mo_300229.main := by
  classical
  intro p n hp D _ _ _ _ hd R _ _ h
  obtain ⟨ρ, hs, _⟩ := h
  have hF := OMA.S_mo_300229.scalarField ρ hs
  let : Field R := hF.toField
  have hpos : 0 < n := by
    have hh := Module.finrank_pos (R := ℚ_[p]) (M := D)
    rw [hd] at hh
    exact Nat.pos_of_ne_zero (by rintro rfl; simp at hh)
  let : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
  let f : (R ⊗[ℚ_[p]] D) →ₐ[R] Matrix (Fin n) (Fin n) R :=
    LinearMap.toMatrixAlgEquiv'.toAlgHom.comp ρ
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    let b := Module.Free.chooseBasis ℚ_[p] R
    obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b x
    have hc := OMA.S_mo_300229.relations f b c.support c hx
    apply Finset.sum_eq_zero
    intro i hi
    simp [hc i hi]
  have hdim : Module.finrank R (R ⊗[ℚ_[p]] D) = Module.finrank R (Matrix (Fin n) (Fin n) R) := by
    simp [Module.finrank_matrix, hd, pow_two]
  exact ⟨AlgEquiv.ofBijective f ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) hdim).mp hinj⟩⟩
