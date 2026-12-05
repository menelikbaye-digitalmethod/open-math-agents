import OMAStatements.S_arxiv_2306_06532
import Mathlib


open scoped BigOperators
open OMA.S_arxiv_2306_06532

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_06532.main := by
  intro M N _ _ A C ωA ωC θ φ hθ hφ
  unfold SolvesMultiplex
  intro t li
  change HasDerivAt (fun s => θ s li.2 + φ s li.1)
    (multiplexField A C (ωA + ωC) (fun li => θ t li.2 + φ t li.1) li) t
  unfold SolvesKuramoto at hθ hφ
  have h1 := hθ t li.2
  have h2 := hφ t li.1
  have h := h1.add h2
  have hderiv : kuramotoField A ωA (θ t) li.2 + kuramotoField C ωC (φ t) li.1 =
      multiplexField A C (ωA + ωC) (fun li => θ t li.2 + φ t li.1) li := by
    unfold kuramotoField multiplexField
    change ωA + (∑ j : N, A li.2 j * Real.sin (θ t j - θ t li.2)) +
        (ωC + (∑ k : M, C li.1 k * Real.sin (φ t k - φ t li.1))) =
      (ωA + ωC) +
        (∑ j : N, A li.2 j * Real.sin ((θ t j + φ t li.1) - (θ t li.2 + φ t li.1))) +
        (∑ k : M, C li.1 k * Real.sin ((θ t li.2 + φ t k) - (θ t li.2 + φ t li.1)))
    have hsumA : (∑ j : N, A li.2 j * Real.sin (θ t j - θ t li.2)) =
        (∑ j : N, A li.2 j * Real.sin ((θ t j + φ t li.1) - (θ t li.2 + φ t li.1))) := by
      apply Finset.sum_congr rfl
      intro j _
      have harg : θ t j - θ t li.2 = (θ t j + φ t li.1) - (θ t li.2 + φ t li.1) := by ring
      rw [harg]
    have hsumC : (∑ k : M, C li.1 k * Real.sin (φ t k - φ t li.1)) =
        (∑ k : M, C li.1 k * Real.sin ((θ t li.2 + φ t k) - (θ t li.2 + φ t li.1))) := by
      apply Finset.sum_congr rfl
      intro k _
      have harg : φ t k - φ t li.1 = (θ t li.2 + φ t k) - (θ t li.2 + φ t li.1) := by ring
      rw [harg]
    rw [hsumA, hsumC]
    ring
  have h' : HasDerivAt (fun s => θ s li.2 + φ s li.1)
      (kuramotoField A ωA (θ t) li.2 + kuramotoField C ωC (φ t) li.1) t := by
    convert h using 1 <;> rfl
  simpa [hderiv] using h'
