import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Ring.Parity

/-!
# Non-Abelian fundamental group? --- a bizarre example

Source: https://mathoverflow.net/questions/309781
Credit: @yhay81

The question asks for the fundamental group of `(SU(N) × SU(N) × U(1))/(ℤ_N)²` and wonders
whether it is a semidirect product `ℤ ⋊ ℤ_N`. A comment (YCor) says that `A ⋊ B` means nothing
until the action of `B` on `A` is specified, and adds: "if `N` is odd, the only semidirect
product `ℤ ⋊ (ℤ/Nℤ)` is the direct product".

Stated here: the group-theoretic content of that remark. A semidirect product `ℤ ⋊ ℤ/Nℤ` is
given by an action, that is, a homomorphism `φ : ℤ/Nℤ → Aut(ℤ)`, and it is the direct product
exactly when `φ` is trivial. For odd `N`, every such homomorphism is trivial. The groups are
written multiplicatively: `ℤ/Nℤ` is `Multiplicative (ZMod N)` and `Aut(ℤ)` is
`MulAut (Multiplicative ℤ)`.

Not stated here: the fundamental group asked for (which other comments identify as
`ℤ × ℤ/Nℤ`).
-/

namespace OMA.S_mo_309781

/-- For odd `N`, the only action of `ℤ/Nℤ` on `ℤ` by automorphisms is the trivial one. -/
theorem main :
    ∀ N : ℕ, Odd N →
      ∀ φ : Multiplicative (ZMod N) →* MulAut (Multiplicative ℤ), φ = 1 := by
  sorry

end OMA.S_mo_309781
