import Mathlib

/-!
# The minimal logarithmic signature (MLS) conjecture

Source: https://arxiv.org/abs/1908.04125
(The Existence of Minimal Logarithmic Signatures for some Finite Simple Unitary Groups)
Credit: @faddat

Definitions from the paper (all groups finite). A logarithmic signature (LS) for G is an
ordered tuple alpha = [A_1, ..., A_s] of subsets A_i of G such that any element of G can
be uniquely decomposed into a product a_1 a_2 ... a_s with a_i in A_i. The length of
alpha is l(alpha) = |A_1| + ... + |A_s|. If |G| = p_1^{b_1} ... p_k^{b_k} with p_i primes
and b_i positive integers, then l(alpha) >= b_1 p_1 + ... + b_k p_k, and alpha is said to
be minimal if l(alpha) = b_1 p_1 + ... + b_k p_k.

From the paper: it is a well-known conjecture that every finite group has an MLS, which
is still not proved in general. The abstract concludes that the MLS conjecture is still
open.
-/

namespace OMA.S_arxiv_1908_04125

/-- `α = [A₁, ..., A_s]` is a logarithmic signature for `G`: every element of `G` is a
product `a₁ ⋯ a_s` with `aᵢ ∈ Aᵢ` in exactly one way. -/
def IsLogSignature {G : Type} [Group G] (α : List (Finset G)) : Prop :=
  ∀ g : G, ∃! l : List G, List.Forall₂ (fun a A => a ∈ A) l α ∧ l.prod = g

/-- The MLS conjecture: every finite group has a logarithmic signature of length
`∑ βⱼ pⱼ`, where `|G| = ∏ pⱼ ^ βⱼ`. -/
theorem main : ∀ (G : Type) [Group G] [Finite G],
    ∃ α : List (Finset G), IsLogSignature α ∧
      (α.map Finset.card).sum = (Nat.card G).factorization.sum (fun p β => β * p) := by
  sorry

end OMA.S_arxiv_1908_04125
