import Mathlib

/-!
# Extension of isomorphism of fields

Source: https://mathoverflow.net/questions/293903
Credit: @xor2k

Posing sentences (quoted from the question, a lemma attributed to Razmyslov, 1994):

  Let $K$ be any infinite field (of any characteristic) and suppose $L\mid K$ an arbitrary
  field extension (not necessarily finite). Let $K_0=K(x_i\mid i\in\mathbb{N})$ be the field
  of fractions of the polynomial ring over $K$ with countable infinite number of variables.
  Suppose $\delta_1:L\to K_0$ and $\delta_2:L\to K_0$ two $K$-monomorphisms. Then there exist
  a field extension $K_0\subset M$ and a $K$-automorphism $\sigma$ of $M$ such that
  $\sigma\circ\delta_1=\delta_2$.
  ... does anyone knows an exact reference to prove the validity of the statement? Or a
  counter-example?

Reading choices:
* `K` is an infinite field (hypothesis `Infinite K`, kept as in the post although the proof
  does not need it); `L` is any field with a `K`-algebra structure (an arbitrary extension).
* `K_0` is `FractionRing (MvPolynomial ℕ K)`, the rational function field over `K` in the
  variables `x_i`, `i ∈ ℕ`.
* A `K`-monomorphism `L → K_0` is a `K`-algebra homomorphism `L →ₐ[K] K_0` (automatically
  injective, as `L` is a field).
* 'a field extension `K_0 ⊂ M`' is an existentially quantified field `M` (in `Type`) with a
  `K`-algebra structure and a `K`-algebra embedding `j : K_0 →ₐ[K] M` (injective
  automatically); `σ` is a `K`-algebra automorphism `M ≃ₐ[K] M`, and `σ ∘ δ_1 = δ_2` is read
  through the embedding: `σ (j (δ_1 x)) = j (δ_2 x)` for all `x : L`.
* `K` and `L` range over `Type` (universe 0), and so does `M`.

Disclosure: the only answer in the dump (score 1, not accepted) just points to Eric Wofsey's
answer on Mathematics Stack Exchange (question 2665264), which proves the lemma (take `M`
algebraically closed of large transcendence degree). The dump ends April 2024; later answers
were not available.
-/

namespace OMA.S_mo_293903

/-- Razmyslov's lemma: two `K`-embeddings of `L` into `K(x_i : i ∈ ℕ)` differ by a
`K`-automorphism of some extension field `M` of `K(x_i : i ∈ ℕ)`. -/
theorem main : ∀ (K L : Type) [Field K] [Infinite K] [Field L] [Algebra K L]
    (δ₁ δ₂ : L →ₐ[K] FractionRing (MvPolynomial ℕ K)),
    ∃ (M : Type) (_ : Field M) (_ : Algebra K M)
      (j : FractionRing (MvPolynomial ℕ K) →ₐ[K] M) (σ : M ≃ₐ[K] M),
      ∀ x : L, σ (j (δ₁ x)) = j (δ₂ x) := by
  sorry

end OMA.S_mo_293903
