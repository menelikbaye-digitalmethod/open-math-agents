import Mathlib

/-!
# Permutations preserving the pure characters respect the pairing i ↔ 2n+1−i

Source: https://arxiv.org/abs/2308.02649 (Daniel Barrera Salazar, Andrew Graham, Chris Williams,
On p-refined Friedberg–Jacquet integrals and the classical symplectic locus in the GL_{2n}
eigenvariety, Lemma 2.1, with the definitions of Section 2.1)

> Let X_0 ⊂ X be the space of pure characters X_0 = {λ ∈ X : ∃ w(λ) ∈ ℤ such that
> λ_i + λ_{2n−i+1} = w(λ) ∀ 1 ≤ i ≤ n}, and let W_G^0 := {σ ∈ W_G : σ(X_0) ⊂ X_0} ⊂ W_G.
> [...]
> Lemma. If σ ∈ W_G^0, then σ(i) + σ(2n+1−i) = 2n+1 for all 1 ≤ i ≤ n.

Here X = ℤe_1 ⊕ ⋯ ⊕ ℤe_{2n} is the character lattice of the diagonal torus of GL_{2n}, and the
Weyl group W_G = S_{2n} acts on a character μ = (μ_1, …, μ_{2n}) by μ^σ = (μ_{σ(1)}, …, μ_{σ(2n)})
(σ sends e_i to e_{σ^{−1}(i)}).

What is stated: the lemma exactly as in the paper, for every n.

Conventions: the indices 1, …, 2n are `Fin (2 * n)` shifted by one: index i of the paper is the
element of `Fin (2 * n)` with value i − 1, so 2n + 1 − i corresponds to `Fin.rev` (value
2n − 1 − (i − 1)), the range 1 ≤ i ≤ n is `(i : ℕ) < n`, and σ(i) in the paper is
`(σ i : ℕ) + 1`. A character is a function `Fin (2 * n) → ℤ`; `X0 n` is the set of pure
characters; `act σ μ` is μ^σ; `W0 n` is the set of σ ∈ S_{2n} (`Equiv.Perm (Fin (2 * n))`) with
μ^σ ∈ X_0 for all μ ∈ X_0.
-/

namespace OMA.S_arxiv_2308_02649

/-- Pure characters: `λ_i + λ_{2n+1−i}` takes the same value `w` for all `1 ≤ i ≤ n`. -/
def X0 (n : ℕ) : Set (Fin (2 * n) → ℤ) :=
  {l | ∃ w : ℤ, ∀ i : Fin (2 * n), (i : ℕ) < n → l i + l (Fin.rev i) = w}

/-- The Weyl group action `μ^σ = (μ_{σ(1)}, …, μ_{σ(2n)})`. -/
def act {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) (μ : Fin (2 * n) → ℤ) : Fin (2 * n) → ℤ :=
  fun i => μ (σ i)

/-- `W_G^0 = {σ ∈ S_{2n} : σ(X_0) ⊂ X_0}`. -/
def W0 (n : ℕ) : Set (Equiv.Perm (Fin (2 * n))) :=
  {σ | ∀ μ ∈ X0 n, act σ μ ∈ X0 n}

theorem main : ∀ (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))), σ ∈ W0 n →
    ∀ i : Fin (2 * n), (i : ℕ) < n →
      ((σ i : ℕ) + 1) + ((σ (Fin.rev i) : ℕ) + 1) = 2 * n + 1 := by
  sorry

end OMA.S_arxiv_2308_02649
