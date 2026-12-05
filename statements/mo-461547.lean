import Mathlib

/-!
# n-th root of character on local field

Source: https://mathoverflow.net/questions/461547
Credit: @xor2k

The question, quoted:

'Let F be a non-Archidean local field of characteristic 0, and zeta_n the set of n-th roots of
unity in the algebraic closure of F. Assume zeta_n ⊆ F. Let chi : F^× → C^× be a character on F.
Is it true that chi has an n-th root (i.e. there exists a character mu such that chi = mu^n) if
and only if chi is trivial on zeta_n? I vaguely remember that this is true when n=2. But is it
true for general n? If so, how does one prove it?'

The answer is yes, and `main` is the positive claim, for every `n ≥ 1`.

Reading choices.

* A non-Archimedean local field of characteristic 0 is a finite extension of `ℚ_[p]` for a
  prime `p`. It is modelled as a field `F` that is a finite-dimensional normed algebra over
  `ℚ_[p]`. All norms on a finite-dimensional space over `ℚ_[p]` are equivalent, so the topology
  of `F` is the usual one of the local field, whatever compatible norm is chosen.
* A character is a continuous group homomorphism `Fˣ → ℂˣ` (a quasi-character; it need not be
  unitary). Both `chi` and the root `mu` are required to be continuous. `Fˣ` and `ℂˣ` carry the
  usual topology of the unit group. (The same equivalence also holds for homomorphisms with no
  continuity condition at all, but that is not what is stated here.)
* `n` is a natural number with `0 < n`.
* 'zeta_n ⊆ F' is stated literally: every `z` in the algebraic closure of `F` with `z ^ n = 1`
  is the image of an element of `F`.
* 'chi is trivial on zeta_n': `chi x = 1` for every `x : Fˣ` with `x ^ n = 1`.
* `mu ^ n` is the pointwise `n`-th power of the homomorphism `mu`.

The dump of the page used here (ending April 2024) shows no answer and no accepted answer;
later answers were not available.
-/

namespace OMA.S_mo_461547

/-- A continuous character `χ` of `Fˣ` is the `n`-th power of a continuous character if and
only if it is trivial on the `n`-th roots of unity. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [NormedAlgebra ℚ_[p] F]
      [FiniteDimensional ℚ_[p] F] (n : ℕ), 0 < n →
      (∀ z : AlgebraicClosure F, z ^ n = 1 → ∃ x : F, algebraMap F (AlgebraicClosure F) x = z) →
      ∀ χ : Fˣ →* ℂˣ, Continuous χ →
        ((∃ μ : Fˣ →* ℂˣ, Continuous μ ∧ χ = μ ^ n) ↔ ∀ x : Fˣ, x ^ n = 1 → χ x = 1) := by
  sorry

end OMA.S_mo_461547
