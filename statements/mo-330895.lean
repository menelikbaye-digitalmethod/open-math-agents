import Mathlib

/-!
# Primality radii and Sidon sets

Source: https://mathoverflow.net/questions/330895, asked by Sylvain Julien (2019).
Credit: @coolab342

Question as quoted on the desk (verbatim apart from TeX):

For n a large enough composite integer, say r > 0 is a primality radius of n if both n - r and
n + r are prime. Let g(n) be the number of primality radii of n, and (r_0(n), ..., r_{g(n)-1}(n))
the sequence of primality radii of n in increasing order. Now let phi such that
(r_{phi(k)})_{k=1..l(n)} is a subsequence thereof that is a Sidon sequence (which implies
l(n) <= g(n)). For all epsilon > 0, is there a composite integer n(epsilon) and a Sidon
subsequence of its sequence of primality radii of size l(n(epsilon)) > (1 - epsilon) g(n(epsilon))?

Modelling choices:
* a primality radius of n is an r with 0 < r, n - r prime and n + r prime; this already forces
  r < n, because 0 is not prime, so no separate upper bound is needed;
* the increasing sequence of radii is represented by the finite set `primalityRadii n`, and a
  subsequence by a subset `S` of that set; `g n` is its cardinality;
* Sidon means that all pairwise sums of elements of `S` are distinct: `a + b = c + d` forces the
  multisets `{a, b}` and `{c, d}` to agree. This is the standard definition for a set of integers,
  and it is the reading compatible with the bound `l(n) <= g(n)` in the source;
* the size condition is stated over the reals, with `g n` and `S.card` coerced to `ℝ`;
* the phrase `for n a large enough composite integer` is part of the setup, while the question
  itself asks whether there is a composite `n(epsilon)` with the stated property; the formal
  statement is therefore the existence statement, with no largeness threshold;
* the MathOverflow page was edited after it was posted: the edit proposes the variant with
  `(1 - epsilon) * sqrt (g n)` in place of `(1 - epsilon) * g n`. This file states the question
  as originally posed, which is also the version quoted in the desk statement. The edited variant
  is a different proposition and is not stated here.
-/

namespace OMA.S_mo_330895

/-- `r` is a primality radius of `n`: `r > 0` and both `n - r` and `n + r` are prime. -/
def IsPrimalityRadius (n r : ℕ) : Prop :=
  0 < r ∧ Nat.Prime (n - r) ∧ Nat.Prime (n + r)

instance (n : ℕ) : DecidablePred (IsPrimalityRadius n) :=
  fun r => by unfold IsPrimalityRadius; infer_instance

/-- The finite set of primality radii of `n`. -/
def primalityRadii (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun r => IsPrimalityRadius n r

/-- `g n`: the number of primality radii of `n`. -/
def g (n : ℕ) : ℕ := (primalityRadii n).card

/-- A finite set of natural numbers is a Sidon set when all its pairwise sums are distinct. -/
def IsSidon (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- For every `epsilon > 0` there is a composite `n` whose set of primality radii contains a
Sidon subset of size greater than `(1 - epsilon) * g n`. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ¬ Nat.Prime n ∧ 1 < n ∧
      ∃ S : Finset ℕ, S ⊆ primalityRadii n ∧ IsSidon S ∧
        (1 - ε) * (g n : ℝ) < (S.card : ℝ) := by
  sorry

end OMA.S_mo_330895
