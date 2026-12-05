import OMAStatements.S_mo_383336

open scoped TensorProduct
open MvPolynomial

namespace Mo383336Proof

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B]

private noncomputable def evalPair (f : A →ₐ[K] K) (g : B →ₐ[K] K) :
    A ⊗[K] B →ₐ[K] K :=
  Algebra.TensorProduct.lift f g (fun _ _ => mul_comm _ _)

private theorem evalPair_tmul (f : A →ₐ[K] K) (g : B →ₐ[K] K) (a : A) (b : B) :
    evalPair f g (a ⊗ₜ[K] b) = f a * g b := rfl

-- Expand in a basis of A and fix an evaluation on B. Separation on A and
-- linear independence force every evaluated coefficient to vanish.
private theorem tensor_separates {ι κ : Type*}
    (f : ι → A →ₐ[K] K) (g : κ → B →ₐ[K] K)
    (hf : ∀ a, (∀ i, f i a = 0) → a = 0)
    (hg : ∀ b, (∀ j, g j b = 0) → b = 0)
    (z : A ⊗[K] B) (hz : ∀ i j, evalPair (f i) (g j) z = 0) : z = 0 := by
  classical
  let basis := Module.Free.chooseBasis K A
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left basis z
  have hzero : ∀ t ∈ c.support, c t = 0 := by
    intro t ht
    apply hg
    intro j
    apply (linearIndependent_iff'.mp basis.linearIndependent) c.support (fun t => g j (c t)) _ t ht
    apply hf
    intro i
    have hij := hz i j
    simp only [Finsupp.sum, map_sum, evalPair_tmul] at hij
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using hij
  exact Finset.sum_eq_zero fun t ht => by simp [hzero t ht]

private theorem tensor_reduced {ι κ : Type*}
    (f : ι → A →ₐ[K] K) (g : κ → B →ₐ[K] K)
    (hf : ∀ a, (∀ i, f i a = 0) → a = 0)
    (hg : ∀ b, (∀ j, g j b = 0) → b = 0) :
    IsReduced (A ⊗[K] B) := by
  constructor
  intro z hz
  apply tensor_separates f g hf hg z
  intro i j
  exact (hz.map (evalPair (f i) (g j))).eq_zero

variable [IsAlgClosed K] {σ : Type*} [Finite σ]

private noncomputable def evalQuot (I : Ideal (MvPolynomial σ K)) (x : zeroLocus K I) :
    MvPolynomial σ K ⧸ I →ₐ[K] K :=
  Ideal.Quotient.liftₐ I (aeval x.1) (fun p hp => x.2 p hp)

-- The Nullstellensatz identifies the polynomials vanishing on all common zeros with I.
private theorem evalQuot_separates (I : Ideal (MvPolynomial σ K)) (hI : I.IsRadical)
    (a : MvPolynomial σ K ⧸ I) (ha : ∀ x, evalQuot I x a = 0) : a = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [← Ideal.radical_eq_iff.mpr hI, ← vanishingIdeal_zeroLocus_eq_radical (K := K)]
  exact fun x hx => ha ⟨x, hx⟩

set_option maxHeartbeats 1500000 in
private theorem radical_concat {τ : Type*} [Finite τ]
    (I : Ideal (MvPolynomial σ K)) (J : Ideal (MvPolynomial τ K))
    (hI : I.IsRadical) (hJ : J.IsRadical) :
    ((I.map (rename (R := K) (Sum.inl : σ → σ ⊕ τ))) ⊔
      (J.map (rename (R := K) (Sum.inr : τ → σ ⊕ τ)))).IsRadical := by
  let L := Algebra.TensorProduct.includeLeft (R := K) (S := K)
    (A := MvPolynomial σ K) (B := MvPolynomial τ K)
  let R := Algebra.TensorProduct.includeRight (R := K)
    (A := MvPolynomial σ K) (B := MvPolynomial τ K)
  let e := MvPolynomial.tensorEquivSum K σ τ K
  have hL : e.toAlgHom.comp L = rename Sum.inl := by
    apply MvPolynomial.algHom_ext
    intro i
    change e (.X i ⊗ₜ[K] 1) = _
    simp [e]
  have hR : e.toAlgHom.comp R = rename Sum.inr := by
    apply MvPolynomial.algHom_ext
    intro i
    change e (1 ⊗ₜ[K] .X i) = _
    simp [e]
  let qI := Ideal.Quotient.mkₐ K I
  let qJ := Ideal.Quotient.mkₐ K J
  let f := Algebra.TensorProduct.map qI qJ
  let _ : IsReduced ((MvPolynomial σ K ⧸ I) ⊗[K] (MvPolynomial τ K ⧸ J)) :=
    tensor_reduced (evalQuot I) (evalQuot J)
      (evalQuot_separates I hI) (evalQuot_separates J hJ)
  have hker : (RingHom.ker f).IsRadical := by
    intro x hx
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
    change f x = 0
    apply IsNilpotent.eq_zero
    refine ⟨n, ?_⟩
    rw [← map_pow]
    exact hn
  have eqKer : RingHom.ker f = I.map L ⊔ J.map R := by
    rw [show f = Algebra.TensorProduct.map qI qJ from rfl,
      Algebra.TensorProduct.map_ker qI qJ Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective]
    change (RingHom.ker (Ideal.Quotient.mk I)).map L ⊔
      (RingHom.ker (Ideal.Quotient.mk J)).map R = _
    simp only [Ideal.mk_ker]
  rw [eqKer] at hker
  have h := Ideal.IsRadical.comap e.toRingEquiv.symm hker
  rw [Ideal.comap_symm] at h
  change ((I.map L.toRingHom ⊔ J.map R.toRingHom).map e.toRingEquiv.toRingHom).IsRadical at h
  rw [Ideal.map_sup, Ideal.map_map, Ideal.map_map] at h
  change (I.map (e.toAlgHom.comp L).toRingHom ⊔
    J.map (e.toAlgHom.comp R).toRingHom).IsRadical at h
  change (I.map (rename (R := K) (Sum.inl : σ → σ ⊕ τ)).toRingHom ⊔
    J.map (rename (R := K) (Sum.inr : τ → σ ⊕ τ)).toRingHom).IsRadical
  rwa [hL, hR] at h

end Mo383336Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383336.main) := by
  rintro ⟨m, n, k, r, f, g, hf, hg, h⟩
  apply h
  rw [Ideal.span_union]
  simpa only [Ideal.map_span, ← Set.range_comp', Function.comp_def] using
    (Mo383336Proof.radical_concat _ _ hf hg)
