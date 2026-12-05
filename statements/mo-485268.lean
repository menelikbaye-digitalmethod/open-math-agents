import Mathlib

/-!
# When are two principal ideals in ℤ[S_n] isomorphic

Source: https://mathoverflow.net/questions/485268
Credit: @lucataco

The asker takes two elements `x, y` of the integral group ring `ℤ[S_n]` of the symmetric
group with `x^2 = n x` and `y^2 = n y`, and asks when the left ideals `ℤ[S_n] x` and
`ℤ[S_n] y` are isomorphic as left `ℤ[S_n]`-modules. The original question ends with the
asker's conjecture, quoted: My conjecture is that `ℤ[S_n]x ≅ ℤ[S_n]y` if and only if there
exist invertible elements `α, β ∈ ℤ[S_n]^×` such that `α · x = y · β`. The asker says this
holds with `ℚ` in place of `ℤ` and asks how to extend it to `ℤ`.

Status on the page: no answer. In a comment, darij grinberg argues that the conjecture
cannot hold because the unit condition survives reduction modulo a prime while isomorphism
of left ideals does not, citing the left ideals `ℤ[S_n]` and `2ℤ[S_n]`; those generators do
not satisfy the normalisation `x^2 = n x` of the question, so the conjecture as posed is not
settled on the page.

`main` states the conjecture for every `n`, with the question's hypotheses `x^2 = n x` and
`y^2 = n y`. Encoding: `ℤ[S_n]` is `MonoidAlgebra ℤ (Equiv.Perm (Fin n))`; the left ideal
`ℤ[S_n] x` is `Submodule.span (ZS n) {x}`, the submodule of the ring viewed as a left module
over itself (so it is `{a * x}`); isomorphism means a `ZS n`-linear equivalence; `n • x` is
`x` added to itself `n` times. Not stated: the later update of the question, which asks more
broadly for an algorithm deciding isomorphism of finitely generated `ℤ[S_n]`-modules.

The proof file refutes `main` with `n = 3`: for an explicit `x` and `y = x (1 + (0 1))` the
two left ideals are isomorphic by right multiplication, but `y` is congruent modulo 3 to the
sum of all group elements while `x` is not invariant modulo 3, which rules out units.
-/

namespace OMA.S_mo_485268

/-- The integral group ring `ℤ[S_n]` of the symmetric group on `n` letters. -/
abbrev ZS (n : ℕ) : Type := MonoidAlgebra ℤ (Equiv.Perm (Fin n))

theorem main : ∀ (n : ℕ) (x y : ZS n), x * x = n • x → y * y = n • y →
    (Nonempty (Submodule.span (ZS n) {x} ≃ₗ[ZS n] Submodule.span (ZS n) {y}) ↔
      ∃ α β : (ZS n)ˣ, (α : ZS n) * x = y * (β : ZS n)) := by
  sorry

end OMA.S_mo_485268
