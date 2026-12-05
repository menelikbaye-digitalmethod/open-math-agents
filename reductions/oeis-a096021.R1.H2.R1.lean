import OMAReductions.R_oeis_a096021_R1
import Mathlib

/-! The order class number and primitive counts give a finite bound in each residue.
The remaining computation only needs those bounded ranges. -/

namespace OMA.R_oeis_a096021_R1_H2_R1

open OMA.S_oeis_a096021

private def limitForResidue (m : ℕ) : ℕ :=
  match m % 8 with
  | 1 => 352753
  | 2 => 310018
  | 3 => 662803
  | 5 => 282613
  | 6 => 288502
  | _ => 0

/-- The class-number census bounds the search in each eligible residue. -/
def H1 : Prop := ∀ m : ℕ, ¬ 4 ∣ m → m % 8 ≠ 7 → 1 ≤ r m → r m ≤ 30 →
  m ≤ limitForResidue m

/-- The finite search supplies the extremal bound for each representation count. -/
def H2 : Prop := ∀ m : ℕ, m ≤ limitForResidue m → ¬ 4 ∣ m → 1 ≤ r m → r m ≤ 30 →
  m ≤ vals.getD (r m - 1) 0

section

private theorem square_residue (x : ℕ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  rw [pow_two, Nat.mul_mod]
  have hx : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
      x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases hx with h | h | h | h | h | h | h | h <;> norm_num [h]

private theorem no_seven {m : ℕ} (hpositive : 1 ≤ r m) : m % 8 ≠ 7 := by
  intro hseven
  unfold r at hpositive
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpositive
  obtain ⟨_, _, _, heq⟩ := Finset.mem_filter.mp ht
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  have h := congrArg (fun n : ℕ => n % 8) heq
  change (a ^ 2 + b ^ 2 + c ^ 2) % 8 = m % 8 at h
  rw [Nat.add_mod (a ^ 2 + b ^ 2) (c ^ 2) 8, Nat.add_mod (a ^ 2) (b ^ 2) 8, hseven] at h
  rcases square_residue a with ha | ha | ha <;> rcases square_residue b with hb | hb | hb <;>
    rcases square_residue c with hc | hc | hc <;> norm_num [ha, hb, hc] at h

end

theorem main : H1 → H2 → OMA.R_oeis_a096021_R1.H2 := by
  intro bound finite n hn hn30 m hm
  change ¬ 4 ∣ m ∧ r m = n at hm
  rcases hm with ⟨notFour, rfl⟩
  exact finite m (bound m notFour (no_seven hn) hn hn30) notFour hn hn30

end OMA.R_oeis_a096021_R1_H2_R1
