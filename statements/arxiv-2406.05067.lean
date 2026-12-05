import Mathlib

/-!
# Commutativity of even modes of a twisted current generator

Kang Lu, Weiqiang Wang and Weinan Zhang, *Affine ıquantum groups and
twisted Yangians in Drinfeld presentations*, Lemma 2.8.
https://arxiv.org/abs/2406.05067

In the current realization (2.22), the mode for a simple root with
Chevalley generators e and f is u^m times ((-1)^m f - e).
For each simple root all even modes commute, including in the
enveloping algebra of the twisted current subalgebra.
-/

namespace OMA.S_arxiv_2406_05067

open scoped TensorProduct

noncomputable def mode {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (e f : L) (m : ℕ) : Polynomial ℂ ⊗[ℂ] L :=
  (Polynomial.X ^ m) ⊗ₜ[ℂ] (((-1 : ℂ) ^ m) • f - e)

theorem main :
    ∀ {L : Type} [LieRing L] [LieAlgebra ℂ L] (e f : L)
      (T : LieSubalgebra ℂ (Polynomial ℂ ⊗[ℂ] L))
      (s r : ℕ) (hs : Even s) (hr : Even r)
      (hₛ : mode e f s ∈ T) (hᵣ : mode e f r ∈ T),
      ⁅UniversalEnvelopingAlgebra.ι ℂ (⟨mode e f s, hₛ⟩ : T),
       UniversalEnvelopingAlgebra.ι ℂ (⟨mode e f r, hᵣ⟩ : T)⁆ = 0 := by
  sorry

end OMA.S_arxiv_2406_05067
