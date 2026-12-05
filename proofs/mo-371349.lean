import OMAStatements.S_mo_371349
import Mathlib

open AlgebraicGeometry OMA.S_mo_371349

private theorem affine (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    AffineProjectionFormula R S := by
  intro M N _ _ _ _ _ _
  refine ⟨TensorProduct.AlgebraTensorModule.cancelBaseChange R S S M N, ?_⟩
  intros
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_371349.main := by
  refine ⟨?_, affine, affine ℤ ℚ, ?_⟩
  · intro X Y f
    have compl_eq (U : Set X) : setPush f U = (f '' Uᶜ)ᶜ := by
      ext y
      change (∀ x, f x = y → x ∈ U) ↔ y ∉ f '' Uᶜ
      constructor
      · intro h hy
        rcases hy with ⟨x, hx, hxy⟩
        exact hx (h x hxy)
      · intro h x hxy
        by_contra hx
        exact h ⟨x, hx, hxy⟩
    have frob (V : Set Y) (U : Set X) :
        setPush f (f ⁻¹' V ∪ U) = V ∪ setPush f U := by
      ext y
      change (∀ x, f x = y → (f x ∈ V ∨ x ∈ U)) ↔
        (y ∈ V ∨ ∀ x, f x = y → x ∈ U)
      by_cases hy : y ∈ V
      · constructor
        · intro _; exact Or.inl hy
        · intro _ x hxy
          exact Or.inl (by rw [hxy]; exact hy)
      · constructor
        · intro h
          right
          intro x hxy
          exact (h x hxy).resolve_left (fun hx => hy (hxy ▸ hx))
        · intro h x hxy
          exact Or.inr (h.resolve_left hy x hxy)
    have op (hc : IsClosedMap f) (U : Set X) (hu : IsOpen U) :
        IsOpen (setPush f U) := by
      rw [compl_eq]
      exact (hc Uᶜ hu.isClosed_compl).isOpen_compl
    refine ⟨?_, ⟨fun hc => ⟨op hc, frob⟩, ?_⟩⟩
    · intro hc V U hv hu
      change interior (setPush f (f ⁻¹' V ∪ U)) = V ∪ interior (setPush f U)
      rw [(op hc _ ((f.continuous.isOpen_preimage _ hv).union hu)).interior_eq,
        (op hc _ hu).interior_eq, frob]
    · intro h C hC
      have H := h.1 Cᶜ hC.isOpen_compl
      rw [compl_eq, compl_compl] at H
      exact isOpen_compl_iff.mp H
  · intro hc
    let q : PrimeSpectrum ℚ := ⟨⊥, Ideal.isPrime_bot⟩
    let p : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩
    have hp : PrimeSpectrum.comap (algebraMap ℤ ℚ) q = p := by
      ext z
      change (algebraMap ℤ ℚ z ∈ (⊥ : Ideal ℚ)) ↔ z ∈ (⊥ : Ideal ℤ)
      simp
    have H := hc {q} ((PrimeSpectrum.isClosed_singleton_iff_isMaximal q).2 Ideal.bot_isMaximal)
    rw [Set.image_singleton, hp, PrimeSpectrum.isClosed_singleton_iff_isMaximal] at H
    have h2 : (Ideal.span ({(2 : ℤ)} : Set ℤ)) ≠ ⊤ := by
      intro h
      have h1 : (1 : ℤ) ∈ Ideal.span ({(2 : ℤ)} : Set ℤ) := by rw [h]; trivial
      rw [Ideal.mem_span_singleton] at h1
      norm_num at h1
    have hh : (Ideal.span ({(2 : ℤ)} : Set ℤ)) = ⊥ :=
      (H.eq_of_le h2 bot_le).symm
    have ht : (2 : ℤ) ∈ Ideal.span ({(2 : ℤ)} : Set ℤ) := Ideal.subset_span (by simp)
    rw [hh] at ht
    norm_num at ht
