import OMAStatements.S_arxiv_2305_01196

open OMA.S_arxiv_2305_01196

private theorem inter {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {m : ℕ}
    {A B : Tuple m X} (S : X ≃L[ℂ] X)
    (h : ∀ i x, S (A (MvPolynomial.X i) x) = B (MvPolynomial.X i) (S x)) (p : Poly m) :
    ∀ x, S (A p x) = B p (S x) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [← MvPolynomial.algebraMap_eq]
  | add _ _ hp hq => simp [hp, hq]
  | mul_X _ _ hp => simp [h, hp]

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_01196.main := by
  intro X _ _ _ m k A B u hu
  have fwd {S : X ≃L[ℂ] X} (hs : ∀ i x, S (A (MvPolynomial.X i) x) = B (MvPolynomial.X i) (S x))
      (p : Fin k → Poly m) : S (orbit A u p) = orbit B (S ∘ u) p := by
    simp [orbit, inter S hs]
  have hd {v : Fin k → X} (S : X ≃L[ℂ] X) (h : ∀ p, S (orbit A u p) = orbit B v p) :
      DenseRange (orbit B v) :=
    funext h ▸ S.surjective.denseRange.comp hu S.continuous
  have oL (C : Tuple m X) (w : Fin k → X) (p : Fin k → Poly m) (q : Poly m) :
      C q (orbit C w p) = orbit C w (fun j => q * p j) := by simp [orbit]
  have lift {v : Fin k → X} (S : X ≃L[ℂ] X) (he : ∀ p, S (orbit A u p) = orbit B v p) :
      SimultaneouslySimilar A B :=
    ⟨S, fun i x => hu.induction_on x
      (isClosed_eq (S.continuous.comp (A _).continuous) ((B _).continuous.comp S.continuous))
      fun p => by simp only [oL, he]⟩
  refine ⟨⟨?_, ?_⟩, fun hfin => ⟨?_, ?_⟩⟩
  · rintro ⟨S, hs⟩
    let c := max 1 (max ‖S.toContinuousLinearMap‖ ‖S.symm.toContinuousLinearMap‖)
    refine ⟨_, hd S (fwd hs), c, zero_lt_one.trans_le (le_max_left _ _), fun p => ?_⟩
    rw [← fwd hs p]
    constructor
    · simpa using (S.symm.toContinuousLinearMap.le_opNorm (S (orbit A u p))).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))
    · exact (S.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  · rintro ⟨v, hv, c, _, h⟩
    let I := LinearEquiv.refl ℂ (Fin k → Poly m)
    exact lift (I.extend (orbit A u) (orbit B v) hu ⟨c, fun p => (h p).2⟩ hv ⟨c, fun p => (h p).1⟩)
      (I.extend_eq _ _ _ _ _ _)
  · rintro ⟨S, hs⟩
    refine ⟨_, hd S (fwd hs), ?_⟩
    ext p; simp [LinearMap.mem_ker, ← fwd hs p]
  · rintro ⟨v, hv, hk⟩
    have surj (L : (Fin k → Poly m) →ₗ[ℂ] X) (hl : DenseRange L) : Function.Surjective L :=
      fun x => by simpa [show Set.range L = (L.range : Set X) from rfl,
        L.range.closed_of_finiteDimensional.closure_eq] using hl x
    let LA := (orbit A u).quotKerEquivOfSurjective (surj _ hu)
    let LB := (orbit B v).quotKerEquivOfSurjective (surj _ hv)
    let Q := Submodule.quotEquivOfEq _ _ hk
    exact lift (v := v) (LA.symm.trans (Q.trans LB)).toContinuousLinearEquiv fun p => by
      change LB (Q (LA.symm (orbit A u p))) = _
      simp [LA, LB, Q, LinearMap.quotKerEquivOfSurjective_symm_apply,
        LinearMap.quotKerEquivOfSurjective_apply_mk]
