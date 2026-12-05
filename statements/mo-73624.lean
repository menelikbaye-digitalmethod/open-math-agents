import Mathlib

/-!
# Plactic classes are convex in the right weak Bruhat order

Source: https://mathoverflow.net/questions/73624

Credit: @max-otc

The claim: every plactic (Knuth equivalence) class in S_n is convex in the right weak order.
Permutations are `Equiv.Perm (Fin n)` in one-line notation (position k holds `π k`).
The right weak order is `π ≤ σ` iff the value-inversion set of π is contained in that of σ, which is the transitive closure of `π < π s_i` when the length goes up.
An elementary Knuth move swaps adjacent positions i, i+1 when the entry just left of i or just right of i+1 has a value strictly between the two swapped entries.
The plactic relation is the equivalence closure of these moves.
Not stated here: the source text is truncated before the Knuth definition, so the standard one is used.
-/

namespace OMA.S_mo_73624

/-- `b` lies strictly between `a` and `c` (in either order). -/
def Btw (a b c : ℕ) : Prop := (a < b ∧ b < c) ∨ (c < b ∧ b < a)

/-- Elementary Knuth move: swap entries in adjacent positions `i`, `j = i+1`,
provided a neighbouring entry (position `i-1` or `j+1`) has value strictly between them. -/
def KnuthStep {n : ℕ} (π σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ i j : Fin n, j.val = i.val + 1 ∧ σ = π * Equiv.swap i j ∧
    ∃ k : Fin n, (k.val + 1 = i.val ∨ k.val = j.val + 1) ∧
      Btw (π i).val (π k).val (π j).val

/-- Knuth (plactic) equivalence: equivalence closure of elementary Knuth moves. -/
def KnuthEq {n : ℕ} (π σ : Equiv.Perm (Fin n)) : Prop :=
  Relation.EqvGen KnuthStep π σ

/-- Value-inversion set: pairs of values `a < b` with `b` appearing to the left of `a`. -/
def InvSet {n : ℕ} (π : Equiv.Perm (Fin n)) : Set (Fin n × Fin n) :=
  {p | p.1 < p.2 ∧ π⁻¹ p.2 < π⁻¹ p.1}

/-- Right weak order: containment of inversion sets. -/
def WeakLE {n : ℕ} (π σ : Equiv.Perm (Fin n)) : Prop :=
  InvSet π ⊆ InvSet σ

theorem main : ∀ (n : ℕ) (π σ τ : Equiv.Perm (Fin n)),
    KnuthEq π σ → WeakLE π τ → WeakLE τ σ → KnuthEq π τ := by
  sorry

end OMA.S_mo_73624
