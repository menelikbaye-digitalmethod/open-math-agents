import OMAStatements.S_mo_427621
import Mathlib.Tactic.IntervalCases

-- Original Lean proof: @romechenko (PR #16600).
-- The semigroup with positive elements 5, 6, and every integer at least 10
-- gives different maxima for the two- and three-fold sums below 20.

open OMA.S_mo_427621 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427621.main) := by
  intro h
  let S : AddSubmonoid ℕ :=
    { carrier := {x | x = 0 ∨ x = 5 ∨ x = 6 ∨ 10 ≤ x}
      zero_mem' := Or.inl rfl
      add_mem' := by
        intro a b ha hb
        change a = 0 ∨ a = 5 ∨ a = 6 ∨ 10 ≤ a at ha
        change b = 0 ∨ b = 5 ∨ b = 6 ∨ 10 ≤ b at hb
        change a + b = 0 ∨ a + b = 5 ∨ a + b = 6 ∨ 10 ≤ a + b
        omega }
  have hs : ((S : Set ℕ)ᶜ).Finite := (Set.finite_Iio 10).subset (by
    intro x hx
    change ¬ (x = 0 ∨ x = 5 ∨ x = 6 ∨ 10 ≤ x) at hx
    exact lt_of_not_ge fun hx' => hx (Or.inr (Or.inr (Or.inr hx'))))
  have pos (x : ℕ) : x ∈ sStar S ↔ x = 5 ∨ x = 6 ∨ 10 ≤ x := by
    change ((x = 0 ∨ x = 5 ∨ x = 6 ∨ 10 ≤ x) ∧ x ≠ 0) ↔ _
    omega
  have step {k a b : ℕ} (ha : a ∈ nsum (sStar S) k) (hb : b = 5 ∨ b = 6 ∨ 10 ≤ b) :
      a + b ∈ nsum (sStar S) (k + 1) := ⟨a, ha, b, (pos _).2 hb, rfl⟩
  have addFive {k a : ℕ} (ha : a ∈ nsum (sStar S) k) :
      a + 5 ∈ nsum (sStar S) (k + 1) := step ha (Or.inl rfl)
  have addSix {k a : ℕ} (ha : a ∈ nsum (sStar S) k) :
      a + 6 ∈ nsum (sStar S) (k + 1) := step ha (Or.inr (Or.inl rfl))
  have zero : 0 ∈ nsum (sStar S) 0 := rfl
  have five := addFive zero
  have fifteen := addFive (addFive five)
  have large (x : ℕ) (hx : 20 ≤ x) : x ∈ nsum (sStar S) 4 := by
    by_cases h25 : 25 ≤ x
    · have hm := step (b := x - 15) fifteen (Or.inr (Or.inr (by omega)))
      rwa [show 0 + 5 + 5 + 5 + (x - 15) = x by omega] at hm
    · interval_cases x
      · exact addFive fifteen
      · exact addSix fifteen
      · exact addSix (addSix (addFive five))
      · exact addSix (addSix (addSix five))
      · exact addSix (addSix (addSix (addSix zero)))
  have lower (k x : ℕ) (hx : x ∈ nsum (sStar S) k) : 5 * k ≤ x := by
    induction k generalizing x with
    | zero => omega
    | succ k ih =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      have h₁ := ih a ha
      have h₂ := (pos b).1 hb
      omega
  have three (x : ℕ) (hx : x ∈ nsum (sStar S) 3) (hsmall : x < 20) : x ≤ 18 := by
    obtain ⟨_, ⟨_, ⟨z, hz, a, ha, rfl⟩, b, hb, rfl⟩, c, hc, rfl⟩ := hx
    simp [nsum] at hz
    have h₁ := (pos a).1 ha
    have h₂ := (pos b).1 hb
    have h₃ := (pos c).1 hc
    omega
  have small {x : ℕ} (hx : x ∉ nsum (sStar S) 4) : x < 20 :=
    lt_of_not_ge fun h20 => hx (large x h20)
  have left : 19 ≤ sSup (nsum (sStar S) 2 \ nsum (sStar S) 4) :=
    le_csSup ⟨19, fun x hx => Nat.le_of_lt_succ (small hx.2)⟩
      ⟨step (b := 14) five (Or.inr (Or.inr (by decide))), fun hx => by
        have := lower 4 19 hx
        omega⟩
  have right : sSup (nsum (sStar S) 3 \ nsum (sStar S) 4) ≤ 18 :=
    csSup_le' fun x hx => three x hx.1 (small hx.2)
  exact (by decide : ¬ (19 : ℕ) ≤ 18) (left.trans ((h S hs 2 (by decide)).trans right))
