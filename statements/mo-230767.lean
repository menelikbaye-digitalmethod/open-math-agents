import Mathlib

/-!
# Subspaces splitting for every primitive element are multiples of the intermediate field

Source: https://mathoverflow.net/questions/230767
Credit: Sudharsan Rajendiran

Let `R < S < K` be finite fields, `R = GF(q)`, `S = GF(q^n)`, `K = GF(q^(mn))`, and let `A` be the
set of primitive elements of `K` (elements of multiplicative order `q^(mn) - 1`). The asker is
sure of, and asks for a proof of, the following: if `W` is an `R`-subspace of `K` of dimension
`n` such that for every `θ ∈ A`,
`W ⊕ W θ ⊕ ... ⊕ W θ^(m-1) = K`, then `W = a S` for some `a ∈ K`. (A Python brute force confirms
this for `(q, n, m) = (2, 2, 2), (2, 2, 3), (2, 3, 2)`.)

Conventions: `R ≤ S` are subfields of the finite field `K`; `dim_R W = n` is expressed as
`|W| = |S|` and `[K : S] = m` as `|K| = |S|^m`; the direct sum condition is that the map
`(w_0, ..., w_{m-1}) ↦ ∑ w_i θ^i` from `W^m` to `K` is bijective.
-/

namespace OMA.S_mo_230767

theorem main :
    ∀ (K : Type) [Field K] [Fintype K] (R S : Subfield K), R ≤ S →
      ∀ (m : ℕ), Nat.card K = Nat.card S ^ m →
      ∀ W : Submodule R K, Nat.card W = Nat.card S →
        (∀ θ : K, orderOf θ = Fintype.card K - 1 →
          Function.Bijective (fun w : Fin m → W => ∑ i, (w i : K) * θ ^ (i : ℕ))) →
        ∃ a : K, (W : Set K) = {x | ∃ s ∈ S, x = a * s} := by
  sorry

end OMA.S_mo_230767
