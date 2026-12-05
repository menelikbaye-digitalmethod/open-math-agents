import Mathlib

/-!
# Is Baumslag's one-relator group countably dominated?

Source: https://mathoverflow.net/questions/428267 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question concerns the group of G. Baumslag's article, A non-cyclic one-relator group all of
whose finite quotients are cyclic (1969): `G = <a, b : a = [a, a^b]>`, where `a^b = b^(-1) a b`
and `[x, y] = x^(-1) y^(-1) x y`. Question: does `G` satisfy the following property? There is a
set `{X_i : i ∈ ω}` of countably many proper subgroups of `G` such that every proper subgroup of
`G` is contained in some `X_i` (such groups are called countably dominated). The question has no
answer on the source page.

`main` states the affirmative answer; a disproof would answer no.

Formalization notes.
* `G` is the presented group on two generators with the single relator
  `a^(-1) [a, a^b]`, which expresses `a = [a, a^b]`.
* A proper subgroup is a subgroup different from the whole group.
* Countably many subgroups are given as a sequence indexed by `ℕ` (repetitions allowed).
-/

namespace OMA.S_mo_428267

/-- The relator `a⁻¹ [a, a^b]` with `a^b = b⁻¹ a b` and `[x, y] = x⁻¹ y⁻¹ x y`. -/
def rel : FreeGroup (Fin 2) :=
  let a : FreeGroup (Fin 2) := FreeGroup.of 0
  let b : FreeGroup (Fin 2) := FreeGroup.of 1
  let c : FreeGroup (Fin 2) := b⁻¹ * a * b
  a⁻¹ * (a⁻¹ * c⁻¹ * a * c)

/-- Baumslag's group `⟨a, b | a = [a, a^b]⟩`. -/
abbrev G : Type := PresentedGroup ({rel} : Set (FreeGroup (Fin 2)))

/-- Baumslag's group is countably dominated. -/
theorem main : ∃ X : ℕ → Subgroup G, (∀ i, X i ≠ ⊤) ∧
    ∀ H : Subgroup G, H ≠ ⊤ → ∃ i, H ≤ X i := by
  sorry

end OMA.S_mo_428267
