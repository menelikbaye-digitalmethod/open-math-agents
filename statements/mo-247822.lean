import Mathlib

/-! Mamuka Jibladze, MathOverflow 247822, “Infinite iterates of the contravariant
hom endofunctors on sets”, https://mathoverflow.net/q/247822 (2016).
For the **inverse** limit, an object up to compatibility is a tower of sets with
bijections to the successive function sets. The opposite stages reverse arrows
but do not change what a bijection is. We classify exactly when the limit has
any objects at all. In particular it is empty, so has neither an initial nor a
terminal object, for every parameter with at least two elements. The question's
update already describes the empty and singleton parameter cases. This is not
a statement about the forward colimit. -/
namespace OMA.S_mo_247822

universe u

theorem main : ∀ S : Type u,
    (∃ X : ℕ → Type u, ∀ n, Nonempty (X n ≃ (X (n+1) → S))) ↔ Subsingleton S := by
  sorry

end OMA.S_mo_247822
