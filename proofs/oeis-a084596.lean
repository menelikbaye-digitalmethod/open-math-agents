import OMAStatements.S_oeis_a084596

open OMA.S_oeis_a084596

theorem OMA.solution : type_of% @OMA.S_oeis_a084596.main := by
  have pos (m : ℕ) : 0 < a014085 m ↔
      ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ p.Prime := by
    simp [a014085, Finset.card_pos, Finset.Nonempty, and_assoc]
  have hz : a014085 0 = 0 := by decide
  change _ ↔ {m | a014085 m = 0}.encard = 1
  rw [Set.encard_eq_one]
  constructor
  · intro h
    refine ⟨0, Set.ext fun m => ?_⟩
    change a014085 m = 0 ↔ m = 0
    constructor
    · intro hm
      by_contra hn
      exact (Nat.ne_of_gt ((pos m).2 (h m (Nat.pos_of_ne_zero hn)))) hm
    · rintro rfl
      exact hz
  · rintro ⟨x, hx⟩ m hm
    have hzero : 0 ∈ ({x} : Set ℕ) := hx ▸ (show 0 ∈ {k | a014085 k = 0} from hz)
    have heq : 0 = x := hzero
    apply (pos m).1
    apply Nat.pos_of_ne_zero
    intro h
    have hmem : m ∈ ({x} : Set ℕ) := hx ▸ (show m ∈ {k | a014085 k = 0} from h)
    exact (Nat.ne_of_gt hm) ((show m = x from hmem).trans heq.symm)
