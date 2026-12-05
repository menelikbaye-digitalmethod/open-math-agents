import Mathlib

/-!
# Mirimanoff's relation between `f_{p-1}` and `f_{p-2}` modulo `p`

For a prime `p ≥ 5` the `i`-th Mirimanoff polynomial is `f_i(X) = ∑_{k=1}^{p-1} k^{i-1} X^k`.
The question recalls Mirimanoff's congruence
`f_{p-1}(X)^2 ≡ -2 X^p f_{p-2}(X) - 2 (1 - X^p) f_{p-2}(1 - X) (mod p)`.

This statement formalizes only this recalled congruence, and only for the finitely many primes
`p ∈ {5, 7, 11, 13}`, as an equality in `(ZMod p)[X]`. The general-`p` statement, the cubic
relation with the Bernoulli number `B_{p-3}` found by the asker, and the open question at the end
are not formalized.

Source: https://mathoverflow.net/questions/223803

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_223803

open Polynomial

/-- The `i`-th Mirimanoff polynomial `f_i(Y) = ∑_{k=1}^{p-1} k^(i-1) Y^k` over `ZMod p`,
evaluated at the polynomial `Y`. -/
noncomputable def mir (p i : ℕ) (Y : (ZMod p)[X]) : (ZMod p)[X] :=
  ∑ k ∈ Finset.Icc 1 (p - 1), C ((k : ZMod p) ^ (i - 1)) * Y ^ k

/-- The congruence `f_{p-1}(X)^2 = -2 X^p f_{p-2}(X) - 2 (1 - X^p) f_{p-2}(1 - X)` mod `p`. -/
abbrev MirRel (p : ℕ) : Prop :=
  mir p (p - 1) X ^ 2 =
    -2 * X ^ p * mir p (p - 2) X - 2 * (1 - X ^ p) * mir p (p - 2) (1 - X)

theorem main : ∀ p ∈ ({5, 7, 11, 13} : Finset ℕ), MirRel p := by sorry

end OMA.S_mo_223803
