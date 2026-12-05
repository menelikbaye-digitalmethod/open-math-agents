import Mathlib

/-!
# The signed Fourier objective for a circulant graph

Afonso S. Bandeira, Jarosław Błasiok, Daniil Dmitriev, Ulysse Faure,
Anastasia Kireeva, and Dmitriy Kunisky, *The Lovász number of random circulant graphs*,
Section III, objective identity in the proof of Lemma 2, equation (9).
https://arxiv.org/abs/2502.16227

The finite symmetric set E records the neighbors of zero. If the Fourier transform of
a feasible vector y vanishes on E, then pairing y with the transform of the sign
vector of E gives the original objective n times the zero coordinate of y.
-/

namespace OMA.S_arxiv_2502_16227

theorem main : ∀ (n : ℕ) [NeZero n], Odd n → ∀ (E : Finset (ZMod n)),
    0 ∉ E → (∀ k, -k ∈ E ↔ k ∈ E) →
    ∀ (y : ZMod n → ℝ), (∀ k, y k = y (-k)) → (∀ k, 0 ≤ y k) → (∑ k, y k) = 1 →
    (∀ k ∈ E, ZMod.dft (fun j => (y j : ℂ)) k = 0) →
    let b : ZMod n → ℂ := fun k => if k ∈ E then -1 else 1
    (n : ℂ) * (y 0 : ℂ) = ∑ j, (y j : ℂ) * ZMod.dft b j := by
  sorry

end OMA.S_arxiv_2502_16227
