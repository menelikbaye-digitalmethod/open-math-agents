import Mathlib
/-! # Is there order to the number of groups of different orders?
https://mathoverflow.net/questions/42043

The number of isomorphism classes of groups of order n is at least the
number of invariant-factor pairs (a,b) with ab=n and a dividing b. -/
namespace OMA.S_mo_42043
abbrev Pairs (n : ℕ) := {q : ℕ × ℕ // q.1 * q.2 = n ∧ q.1 ∣ q.2}
abbrev Model {n : ℕ} (q : Pairs n) := ZMod q.val.1 × ZMod q.val.2
abbrev GroupLaw (n : ℕ) := AddGroup (Fin n)
def isoRel (n : ℕ) : Setoid (GroupLaw n) where
  r a b := Nonempty (@AddEquiv (Fin n) (Fin n) a.toAdd b.toAdd)
  iseqv := by
    constructor
    · intro a; exact ⟨@AddEquiv.refl _ a.toAdd⟩
    · intro a b ⟨e⟩; exact ⟨@AddEquiv.symm _ _ a.toAdd b.toAdd e⟩
    · intro a b c ⟨e⟩ ⟨d⟩; exact ⟨@AddEquiv.trans _ _ _ a.toAdd b.toAdd c.toAdd e d⟩
noncomputable def f (n : ℕ) := Cardinal.mk (Quotient (isoRel n))
theorem main : ∀ n : ℕ, 0 < n → Cardinal.mk (Pairs n) ≤ f n := by sorry
end OMA.S_mo_42043
