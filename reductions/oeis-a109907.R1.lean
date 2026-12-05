import OMAStatements.S_oeis_a109907
import Mathlib

namespace OMA.R_oeis_a109907_R1

open OMA.S_oeis_a109907

/-- Every prime m ≥ 7 has a candidate prime q ≥ 7 of the form k*(m-k)-1. -/
def H1 : Prop := ∀ m : ℕ, m.Prime → 7 ≤ m → ∃ q ∈ cands m, 7 ≤ q

/-- Any candidate forces step to return a prime at least as large. -/
def H2 : Prop := ∀ m q : ℕ, q ∈ cands m → ∃ r, step m = some r ∧ r.Prime ∧ q ≤ r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a109907.main := by
  intro h1 h2
  have key : ∀ n, ∃ m, seq n = some m ∧ m.Prime ∧ 7 ≤ m := by
    intro n
    induction n with
    | zero => exact ⟨7, rfl, by norm_num, le_refl _⟩
    | succ n ih =>
      obtain ⟨m, hm, hp, h7⟩ := ih
      obtain ⟨q, hq, hq7⟩ := h1 m hp h7
      obtain ⟨r, hr, hrp, hqr⟩ := h2 m q hq
      refine ⟨r, ?_, hrp, le_trans hq7 hqr⟩
      simp [seq, hm, hr]
  intro n h
  obtain ⟨m, hm, -⟩ := key n
  rw [hm] at h
  exact absurd h (by simp)

end OMA.R_oeis_a109907_R1
