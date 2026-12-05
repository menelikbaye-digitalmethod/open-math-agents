import OMAStatements.S_oeis_a087665
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace OMA.R_oeis_a087665_R2

open OMA.S_oeis_a087665 (b)

/-- Floor conversion as in the merged A087665 R1 reduction. -/
private theorem floor_fourth (n : Nat) :
    ⌊((n : ℚ) / 4)⌋ = ((n / 4 : Nat) : Int) := by
  rw [Int.floor_eq_iff]
  have h := Nat.div_add_mod n 4
  have hr : n % 4 < 4 := Nat.mod_lt _ (by decide)
  have hq : (n : ℚ) = 4 * ((n / 4 : Nat) : ℚ) + ((n % 4 : Nat) : ℚ) := by
    exact_mod_cast h.symm
  have hr' : ((n % 4 : Nat) : ℚ) < 4 := by exact_mod_cast hr
  have hr0 : (0 : ℚ) ≤ ((n % 4 : Nat) : ℚ) := by positivity
  rw [Int.cast_natCast]
  constructor <;> rw [hq] <;> linarith

theorem b_step (n k m : Nat) (h : b n k = (m : ℚ) / 4) :
    b n (k + 1) = ((m * (m / 4) : Nat) : ℚ) / 4 := by
  rw [b, h, floor_fourth]
  simp only [Int.cast_natCast, Nat.cast_mul]
  ring

private theorem rational_tail (n j m : Nat) (h : b n j = (m : ℚ) / 4) :
    ∀ k, b n (j + k) = b m k := by
  intro k
  induction k with
  | zero => simpa only [Nat.add_zero, b] using h
  | succ k ih => rw [Nat.add_succ, b, ih, ← b]

/-- The half-denominator descent, adapted from open-math-agents PR #98418
to prove divisibility directly in the numerator map. -/
private theorem even_case_aux (d : Nat) :
    ∀ c n k : Nat, 0 < d → Odd c →
      b n k = ((6 + 2 * d * c : Nat) : ℚ) / 4 → ∃ j, (b n j).den = 1 := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro c n k hd hc hb
    by_cases he : d % 2 = 0
    · let q := d / 2
      let u := q * c
      have hdq : d = 2 * q := by dsimp [q]; omega
      have hnum : 6 + 2 * d * c = 6 + 4 * u := by rw [hdq]; dsimp [u]; ring
      have hdiv : (6 + 4 * u) / 4 = 1 + u := by omega
      have hs := b_step n k _ hb
      rw [hnum, hdiv] at hs
      have hprod : (6 + 4 * u) * (1 + u) = 6 + 2 * q * (c * (5 + 2 * u)) := by
        dsimp [u]
        ring
      rw [hprod] at hs
      exact ih q (by dsimp [q]; omega) (c * (5 + 2 * u)) n (k + 1)
        (by dsimp [q]; omega) (hc.mul ⟨u + 2, by omega⟩) hs
    · have hodd : d = 2 * (d / 2) + 1 := by omega
      obtain ⟨j, hj⟩ := hc
      let z := 2 + d / 2 + d * j
      have hz : 6 + 2 * d * c = 4 * z := by
        dsimp [z]
        rw [hj]
        nlinarith only [hodd]
      have hcanc : ((4 * z : Nat) : ℚ) / 4 = (z : ℚ) := by push_cast; ring
      exact ⟨k, by rw [hb, hz, hcanc, Rat.den_natCast]⟩

/-- Every start reaches a quarter-orbit state with an even numerator
or a numerator in the restricted switch class. -/
def H1 : Prop := ∀ n : Nat, 8 ≤ n →
  ∃ j m : Nat, 8 ≤ m ∧ b n j = (m : ℚ) / 4 ∧ (m % 2 = 0 ∨ m % 144 = 45)

/-- Eventual integer hitting from the restricted switch class. -/
def H2 : Prop := ∀ n : Nat, n % 144 = 45 → ∃ k : Nat, (b n k).den = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087665.main := by
  intro enter hit n hn
  obtain ⟨j, m, hm, hb, he | hr⟩ := enter n hn
  · have hform : m = 6 + 2 * (m / 2 - 3) * 1 := by omega
    have hq : b n j = ((6 + 2 * (m / 2 - 3) * 1 : Nat) : ℚ) / 4 :=
      hb.trans (congrArg (fun z : Nat => (z : ℚ) / 4) hform)
    exact even_case_aux (m / 2 - 3) 1 n j (by omega) (by decide) hq
  · obtain ⟨k, hk⟩ := hit m hr
    exact ⟨j + k, by rwa [rational_tail n j m hb k]⟩

end OMA.R_oeis_a087665_R2
