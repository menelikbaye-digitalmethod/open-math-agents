import OMAStatements.S_arxiv_2610_25845

namespace OMA.P_arxiv_2610_25845

open MvPolynomial

theorem part1 (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (J : Ideal A)
    (hJ : J ≠ ⊥) (e : Nonempty (A ≃ₐ[R] A ⧸ J)) :
    (∃ f : A →ₐ[R] A, Function.Surjective f ∧ ¬ Function.Injective f) ∧
      IsEmpty (A ≃ₗ[A] A ⧸ J) := by
  obtain ⟨e⟩ := e
  obtain ⟨j, hj, hj0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  refine ⟨⟨(e.symm : A ⧸ J →ₐ[R] A).comp (Ideal.Quotient.mkₐ R J), ?_, ?_⟩, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (e y)
    exact ⟨x, by simp [hx]⟩
  · intro hinj
    apply hj0
    apply hinj
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr hj]
  · refine ⟨fun l => hj0 ?_⟩
    have h1 : l (j • (1 : A)) = j • l 1 := l.map_smul j 1
    have h2 : j • l 1 = 0 := by
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (l 1)
      rw [← hy, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem]
      exact J.mul_mem_right y hj
    rw [h2, smul_eq_mul, mul_one] at h1
    exact l.injective (by rw [h1, map_zero])

theorem part2 (R : Type) [CommRing R] :
    Nonempty (MvPolynomial ℕ R ≃ₐ[R]
      MvPolynomial ℕ R ⧸ Ideal.span {(MvPolynomial.X 0 : MvPolynomial ℕ R)}) := by
  set I := Ideal.span {(MvPolynomial.X 0 : MvPolynomial ℕ R)}
  -- forward: X i ↦ X (i+1)
  let F : MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R ⧸ I :=
    aeval (fun i => Ideal.Quotient.mk I (X (i + 1)))
  -- backward: X 0 ↦ 0, X (i+1) ↦ X i
  let g : MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R :=
    aeval (fun i => Nat.casesOn i 0 (fun k => X k))
  have hg : ∀ a ∈ I, g a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp only [g, map_mul, aeval_X]
    exact mul_zero _
  let G : MvPolynomial ℕ R ⧸ I →ₐ[R] MvPolynomial ℕ R := Ideal.Quotient.liftₐ I g hg
  have hG : ∀ a, G (Ideal.Quotient.mk I a) = g a := fun a => by
    simp only [G, Ideal.Quotient.liftₐ_apply]
    rfl
  have hGF : G.comp F = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, F, aeval_X, hG, g, AlgHom.id_apply]
  have hFG : F.comp G = AlgHom.id R _ := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext; intro i
    cases i with
    | zero =>
      simp only [AlgHom.comp_apply, AlgHom.id_comp, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk, hG]
      simp only [g, aeval_X]
      show F 0 = _
      rw [map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)).symm
    | succ k =>
      simp only [AlgHom.comp_apply, AlgHom.id_comp, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk, hG]
      simp only [g, aeval_X]
      show F (X k) = _
      simp only [F, aeval_X]
  exact ⟨AlgEquiv.ofAlgHom F G hFG hGF⟩

theorem main_proof : type_of% @OMA.S_arxiv_2610_25845.main :=
  ⟨part1, part2⟩

end OMA.P_arxiv_2610_25845

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25845.main :=
  OMA.P_arxiv_2610_25845.main_proof
