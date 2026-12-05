import Mathlib

/-!
A partial answer to MO 258906: on an arbitrary group, every idempotent endomorphism satisfies the functional equation. For example, this includes projection of a nonabelian direct product onto an abelian factor. It does not classify all solutions.
Source: https://mathoverflow.net/questions/258906
-/
namespace OMA.S_mo_258906

theorem main : ∀ {G : Type*} [Group G] (f : G →* G) (hid : ∀ x, f (f x) = f x) (x y : G),
    f (x * f y) = f (f x * y) := by
  sorry
end OMA.S_mo_258906
