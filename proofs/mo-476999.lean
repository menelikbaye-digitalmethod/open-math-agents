import OMAStatements.S_mo_476999
import Mathlib
 theorem OMA.solution : type_of% @OMA.S_mo_476999.main := by
  intro A B _ _ _ f
  classical
  constructor
  · intro h b
    obtain ⟨s, hs⟩ := PrimeSpectrum.isClosed_iff_zeroLocus _ |>.mp
      (h _ (PrimeSpectrum.isOpen_basicOpen (a := b))).isClosed_compl
    refine ⟨Ideal.span s, Ideal.fg_of_isNoetherianRing _, ?_⟩
    intro p
    have hp := Set.ext_iff.mp hs p
    rw [Ideal.span_le]
    simp only [PrimeSpectrum.zeroLocus, Set.mem_compl_iff, Set.mem_image,
      PrimeSpectrum.mem_basicOpen, not_exists, not_and, Set.mem_setOf_eq] at hp
    rw [← hp]
    constructor
    · intro H q hq
      by_contra hn
      exact H q hn hq
    · intro H q hq he
      exact hq (H q he)
  · intro h U hU
    obtain ⟨s, hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp hU.isClosed_compl
    have hb : ∀ b : B, IsOpen (PrimeSpectrum.comap f '' (PrimeSpectrum.basicOpen b : Set _)) := by
      intro b
      obtain ⟨I, _, hI⟩ := h b
      have he : PrimeSpectrum.comap f '' (PrimeSpectrum.basicOpen b : Set _) =
          (PrimeSpectrum.zeroLocus (I : Set A))ᶜ := by
        ext p
        simpa [PrimeSpectrum.zeroLocus, Set.mem_image, PrimeSpectrum.mem_basicOpen,
          SetLike.le_def, and_comm] using not_congr (hI p).symm
      rw [he]
      exact (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
    have hu : U = ⋃ b ∈ s, (PrimeSpectrum.basicOpen b : Set _) := by
      ext q
      have hq := Set.ext_iff.mp hs q
      simpa [PrimeSpectrum.zeroLocus, PrimeSpectrum.mem_basicOpen, Set.subset_def] using not_congr hq
    rw [hu, Set.image_iUnion]
    exact isOpen_iUnion fun b => by
      rw [Set.image_iUnion]
      exact isOpen_iUnion fun _ => hb b
