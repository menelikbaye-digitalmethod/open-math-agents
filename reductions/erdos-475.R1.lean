import OMAStatements.S_erdos_475

-- Reduction erdos-475.R1 of Erdős Problem 475
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Graham's rearrangement conjecture: split by the size of the set

* Sets of size at most two are handled in this file. The empty list and a one-element list have
  nothing to compare, and for `{a, b}` the ordering `a, b` has partial sums `a` and `a + b`, which
  differ because `b ≠ 0`.
* `H1` is the range `3 ≤ |A| ≤ 12`, which is known: Graham did `|A| = 4`, and Costa and
  Pellegrini (2020) verified all sizes up to twelve.
* `H2` is `|A| ≥ 13`, which contains the open part of the problem.

The hypotheses are independent: a valid ordering of a set says nothing about a larger set.
-/

namespace OMA.R_erdos_475_R1

open OMA.S_erdos_475

/-- Sets of size three to twelve. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)), 3 ≤ A.card → A.card ≤ 12 →
    (∀ a ∈ A, a ≠ 0) →
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l

/-- Sets of size at least thirteen. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)), 13 ≤ A.card →
    (∀ a ∈ A, a ≠ 0) →
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l

/-- Sets of size at most two have a valid ordering. -/
lemma small (p : ℕ) (A : Finset (ZMod p)) (hA : ∀ a ∈ A, a ≠ 0) (hc : A.card ≤ 2) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  have h3 : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
  rcases h3 with h0 | h1 | h2
  · rw [Finset.card_eq_zero] at h0
    subst h0
    refine ⟨[], List.nodup_nil, by simp, ?_⟩
    intro m₁ m₂ h1 h1' _ _ _
    simp only [List.length_nil] at h1'
    omega
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨[a], List.nodup_singleton a, by simp, ?_⟩
    intro m₁ m₂ h1 h1' h2 h2' _
    simp only [List.length_cons, List.length_nil] at h1' h2'
    omega
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    have hb : b ≠ 0 := hA b (by simp)
    refine ⟨[a, b], by simp [hab], by ext x; simp, ?_⟩
    intro m₁ m₂ h1 h1' h2 h2' hs
    simp only [List.length_cons, List.length_nil] at h1' h2'
    have e1 : m₁ = 1 ∨ m₁ = 2 := by omega
    have e2 : m₂ = 1 ∨ m₂ = 2 := by omega
    rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl
    · rfl
    · exact absurd (by simpa using hs) hb
    · exact absurd (by simpa using hs) hb
    · rfl

theorem main : H1 → H2 → type_of% @OMA.S_erdos_475.main := by
  intro h1 h2 p _ A hA
  have hcases : A.card ≤ 2 ∨ (3 ≤ A.card ∧ A.card ≤ 12) ∨ 13 ≤ A.card := by omega
  rcases hcases with h | ⟨h, h'⟩ | h
  · exact small p A hA h
  · exact h1 p A h h' hA
  · exact h2 p A h hA

end OMA.R_erdos_475_R1
