import OMAReductions.R_oeis_a230252_R1
import Mathlib

-- Step oeis-a230252.R1.H1: hypothesis H1 of reduction oeis-a230252.R1
-- Credit: @prathameshnium. Finite check for 2 ≤ n ≤ 890.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 771763.

/-! Step oeis-a230252.R1.H1. -/

namespace OMA.Aoeis_a230252Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with a fixed divisor budget `880` (enough for every number checked here;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 880 2

theorem noDiv_sound (p : ℕ) : ∀ f d, noDiv p f d = true → ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h m hdm hmm hdiv
    simp only [noDiv] at h
    by_cases h1 : Nat.blt p (d * d) = true
    · rw [Nat.blt_eq] at h1
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : Nat.beq (p % d) 0 = true
      · rw [if_pos h2] at h; exact Bool.false_ne_true h
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with h3 | h3
        · subst h3
          exact h2 (by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdiv)
        · exact ih (d + 1) h m h3 hmm hdiv

theorem isPrimeB_sound (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, h⟩ := h
  have hnd := noDiv_sound p 880 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- The condition to certify for `n` with witness list `w`. -/
def core (n : ℕ) : List ℕ → Bool
  | [x, y] => (decide (0 < x) && (decide (0 < y) && (decide (x + y = n) && (isPrimeB (2 * x + 1) && (isPrimeB (x ^ 2 + x + 1) && isPrimeB (y ^ 2 + y + 1))))))
  | _ => false

theorem core_sound (n : ℕ) (w : List ℕ) (h : core n w = true) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
    (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime := by
  unfold core at h
  split at h
  next x y =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h
    exact ⟨x, y, a0, a1, a2, isPrimeB_sound _ a3, isPrimeB_sound _ a4, isPrimeB_sound _ a5⟩
  next => exact absurd h Bool.false_ne_true

def find (n : ℕ) : List ℕ := (((List.range 555).map fun x => [x, n - x]).find? (core n)).getD []

theorem c0 : ∀ n < 90, 2 ≤ n → core n (find n) = true := by decide +kernel
theorem c1 : ∀ n < 179, 90 ≤ n → core n (find n) = true := by decide +kernel
theorem c2 : ∀ n < 268, 179 ≤ n → core n (find n) = true := by decide +kernel
theorem c3 : ∀ n < 357, 268 ≤ n → core n (find n) = true := by decide +kernel
theorem c4 : ∀ n < 446, 357 ≤ n → core n (find n) = true := by decide +kernel
theorem c5 : ∀ n < 535, 446 ≤ n → core n (find n) = true := by decide +kernel
theorem c6 : ∀ n < 624, 535 ≤ n → core n (find n) = true := by decide +kernel
theorem c7 : ∀ n < 713, 624 ≤ n → core n (find n) = true := by decide +kernel
theorem c8 : ∀ n < 802, 713 ≤ n → core n (find n) = true := by decide +kernel
theorem c9 : ∀ n < 891, 802 ≤ n → core n (find n) = true := by decide +kernel

theorem all (n : ℕ) (h : n < 891) (h' : 2 ≤ n) : core n (find n) = true := by
  rcases lt_or_ge n 90 with h0 | h0; exact c0 n h0 h'
  rcases lt_or_ge n 179 with h1 | h1; exact c1 n h1 h0
  rcases lt_or_ge n 268 with h2 | h2; exact c2 n h2 h1
  rcases lt_or_ge n 357 with h3 | h3; exact c3 n h3 h2
  rcases lt_or_ge n 446 with h4 | h4; exact c4 n h4 h3
  rcases lt_or_ge n 535 with h5 | h5; exact c5 n h5 h4
  rcases lt_or_ge n 624 with h6 | h6; exact c6 n h6 h5
  rcases lt_or_ge n 713 with h7 | h7; exact c7 n h7 h6
  rcases lt_or_ge n 802 with h8 | h8; exact c8 n h8 h7
  exact c9 n h h8

end OMA.Aoeis_a230252Tab

open OMA.Aoeis_a230252Tab in
theorem OMA.solution : OMA.R_oeis_a230252_R1.H1 := by
  intro n hh0 hB
  exact core_sound n _ (all n (by omega) (by omega))
