import OMAStatements.S_mo_341430
import Mathlib

open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_341430.main := by
  intro k _ _ D _ ⟨f, hf⟩
  let g := fun _ : D => Spec (CommRingCat.of k)
  have hd : DiscreteTopology (∐ g : Scheme) := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    obtain ⟨i,y,rfl⟩ := (sigmaOpenCover g).exists_eq x
    let j := (sigmaOpenCover g).f i
    have hs : Subsingleton ((sigmaOpenCover g).X i) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
    have he : Set.range j = {j y} := by
      ext z
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨w,rfl⟩
        rw [Subsingleton.elim w y]
      · intro h
        exact ⟨y,h.symm⟩
    change IsOpen {j y}
    rw [← he]
    exact j.isOpenEmbedding.isOpen_range
  let a : PrimeSpectrum (Polynomial k) := ⟨⊥, Ideal.isPrime_bot⟩
  let b : PrimeSpectrum (Polynomial k) := ⟨RingHom.ker (evalRingHom (0 : k)), RingHom.ker_isPrime _⟩
  have hab : a ⤳ b := (PrimeSpectrum.le_iff_specializes a b).mp (show a.asIdeal ≤ b.asIdeal from bot_le)
  have hab' : f a ⤳ f b := hab.map f.continuous
  have e : a = b := f.isClosedEmbedding.injective hab'.eq
  have hx : (X : Polynomial k) ∈ b.asIdeal := by simp [b, RingHom.mem_ker]
  rw [← e] at hx
  exact X_ne_zero (show (X : Polynomial k) = 0 from hx)
