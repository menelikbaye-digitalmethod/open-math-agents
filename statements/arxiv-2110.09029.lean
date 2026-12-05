import Mathlib

/-!
# Fitting height of finite groups with a fixed-point-free automorphism satisfying an identity

Source: https://arxiv.org/abs/2110.09029
(The Fitting height of finite groups with a fixed-point-free automorphism satisfying an
identity), abstract and Conjecture 1.5 (b)
Credit: @faddat

From the abstract: we conjecture that, for every non-zero polynomial
f(x) = a_0 + a_1 x + ... + a_d x^d in Z[x], there is an integer k > 0 with the following
property. Let G be a finite (solvable) group with a fixed-point-free automorphism alpha
satisfying gcd(|G|, k) = 1 and
  { g^{a_0} * alpha(g)^{a_1} * alpha^2(g)^{a_2} * ... * alpha^d(g)^{a_d} | g in G } = {1}.
Then the Fitting height of G is at most the number of irreducible factors of f(x).

Definitions. An automorphism is fixed-point-free if its only fixed point is the identity.
The number of irreducible factors of f(x) is irr(f(x)) of Definition 3.7 of the paper:
the number of irreducible factors of positive degree, counted with multiplicity; by
Gauss's lemma this is the number of irreducible factors of f over the rationals. The
Fitting height of a finite solvable group G is the least h such that G has a series
1 = N_0 <= N_1 <= ... <= N_h = G of normal subgroups of G with nilpotent quotients
N_{i+1} / N_i.

The word solvable is in parentheses in the source because a finite group with a
fixed-point-free automorphism is solvable; it is not added as a hypothesis here.
-/

namespace OMA.S_arxiv_2110_09029

/-- `G` has Fitting height at most `h`: a chain `1 = N₀ ≤ ... ≤ N_h = G` of normal
subgroups of `G` with nilpotent successive quotients. -/
def FittingHeightLE (G : Type) [Group G] (h : ℕ) : Prop :=
  ∃ N : ℕ → Subgroup G, N 0 = ⊥ ∧ N h = ⊤ ∧ (∀ i, N i ≤ N (i + 1)) ∧
    ∀ i, ∃ _ : (N i).Normal,
      Group.IsNilpotent ((N (i + 1)).map (QuotientGroup.mk' (N i)))

/-- The number of irreducible factors of positive degree of `f`, with multiplicity. -/
noncomputable def irr (f : Polynomial ℤ) : ℕ :=
  Multiset.card (UniqueFactorizationMonoid.normalizedFactors (f.map (Int.castRingHom ℚ)))

/-- `f` is an ordered identity of `α`:
`g ^ a₀ * α(g) ^ a₁ * ... * α^d(g) ^ a_d = 1` for all `g`. -/
def IsOrderedIdentity {G : Type} [Group G] (α : MulAut G) (f : Polynomial ℤ) : Prop :=
  ∀ g : G, ((List.range (f.natDegree + 1)).map (fun i => ((α ^ i) g) ^ (f.coeff i))).prod = 1

/-- The conjecture. -/
theorem main : ∀ f : Polynomial ℤ, f ≠ 0 → ∃ k : ℕ, 0 < k ∧
    ∀ (G : Type) [Group G] [Finite G] (α : MulAut G),
      (∀ g : G, α g = g → g = 1) → Nat.Coprime (Nat.card G) k →
      IsOrderedIdentity α f → FittingHeightLE G (irr f) := by
  sorry

end OMA.S_arxiv_2110_09029
