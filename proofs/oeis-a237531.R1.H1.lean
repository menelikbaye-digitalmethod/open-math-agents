import OMAReductions.R_oeis_a237531_R1
import Mathlib

-- Step oeis-a237531.R1.H1: hypothesis H1 of reduction oeis-a237531.R1
-- Credit: @prathameshnium. Finite check for 6 ≤ n ≤ 1005.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 56893.

/-! Step oeis-a237531.R1.H1. -/

namespace OMA.Aoeis_a237531Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with a fixed divisor budget `240` (enough for every number checked here;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 240 2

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
  have hnd := noDiv_sound p 240 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- The condition to certify for `n` with witness list `w`. -/
def core (n : ℕ) : List ℕ → Bool
  | [k] => (decide (0 < k) && (decide (2 * k < n) && (isPrimeB (Nat.totient (k * (n - k)) - 1) && isPrimeB (Nat.totient (k * (n - k)) + 1))))
  | _ => false

def good (n : ℕ) (w : List ℕ) : Bool := core n w

/-- `checkList n l`: entry `i` of `l` is a witness that `good (n + i) _` holds. -/
def checkList : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | n, x :: xs => good n x && checkList (n + 1) xs

theorem checkList_sound : ∀ (l : List (List ℕ)) (n : ℕ), checkList n l = true →
    ∀ i, i < l.length → ∃ x, good (n + i) x = true := by
  intro l
  induction l with
  | nil => intro n _ i hi; simp at hi
  | cons x xs ih =>
    intro n h i hi
    simp only [checkList, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨x, by simpa using h.1⟩
    | succ i =>
      obtain ⟨y, hy⟩ := ih (n + 1) h.2 i (by simpa using hi)
      exact ⟨y, by rw [show n + (i + 1) = n + 1 + i by omega]; exact hy⟩

theorem core_sound (n : ℕ) (w : List ℕ) (h : core n w = true) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < n ∧ Nat.Prime (Nat.totient (k * (n - k)) - 1) ∧
        Nat.Prime (Nat.totient (k * (n - k)) + 1) := by
  unfold core at h
  split at h
  next k =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2, a3⟩ := h
    exact ⟨k, a0, a1, isPrimeB_sound _ a2, isPrimeB_sound _ a3⟩
  next => exact absurd h Bool.false_ne_true



/-! One witness for each `n = 6, …, 1005`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[1], [2], [1], [1], [1], [1], [3], [1], [1], [1], [2], [3], [7], [1], [1], [2], [1], [2], [5], [11], [7], [1], [1], [1], [9]]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 6 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[9], [1], [2], [3], [4], [3], [1], [7], [1], [3], [4], [3], [1], [1], [2], [11], [9], [3], [11], [1], [2], [13], [13], [11], [1]]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 31 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[11], [13], [4], [5], [3], [4], [1], [1], [2], [3], [3], [4], [9], [3], [5], [7], [10], [8], [1], [2], [2], [3], [1], [2], [7]]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 56 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[3], [5], [11], [5], [4], [8], [1], [10], [7], [14], [9], [1], [2], [1], [2], [1], [2], [5], [1], [1], [2], [3], [6], [1], [2]]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 81 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[32], [7], [4], [5], [1], [2], [1], [2], [5], [9], [2], [3], [1], [2], [12], [12], [3], [1], [7], [1], [3], [5], [2], [3], [6]]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 106 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[14], [7], [11], [1], [2], [1], [2], [5], [7], [1], [2], [7], [10], [4], [5], [3], [1], [4], [1], [9], [9], [1], [1], [11], [1]]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 131 w5 = true := by decide +kernel

def w6 : List (List ℕ) := [[5], [4], [3], [4], [3], [4], [3], [5], [2], [6], [13], [32], [3], [17], [8], [6], [1], [2], [11], [6], [5], [9], [3], [4], [3]]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 156 w6 = true := by decide +kernel

def w7 : List (List ℕ) := [[6], [1], [1], [4], [5], [28], [1], [41], [3], [1], [1], [24], [31], [1], [2], [2], [3], [16], [1], [1], [2], [4], [5], [19], [36]]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 181 w7 = true := by decide +kernel

def w8 : List (List ℕ) := [[16], [1], [14], [7], [1], [2], [11], [21], [3], [4], [3], [1], [1], [1], [17], [23], [1], [1], [6], [6], [2], [3], [6], [1], [1]]
theorem len8 : w8.length = 25 := rfl
theorem ok8 : checkList 206 w8 = true := by decide +kernel

def w9 : List (List ℕ) := [[2], [16], [17], [6], [1], [20], [13], [16], [17], [2], [3], [1], [2], [16], [17], [2], [3], [9], [3], [2], [3], [15], [1], [11], [13]]
theorem len9 : w9.length = 25 := rfl
theorem ok9 : checkList 231 w9 = true := by decide +kernel

def w10 : List (List ℕ) := [[14], [7], [6], [9], [7], [21], [2], [3], [9], [6], [25], [1], [16], [17], [4], [1], [1], [2], [14], [28], [3], [7], [7], [1], [1]]
theorem len10 : w10.length = 25 := rfl
theorem ok10 : checkList 256 w10 = true := by decide +kernel

def w11 : List (List ℕ) := [[2], [2], [3], [1], [2], [13], [9], [1], [2], [2], [6], [1], [2], [13], [28], [19], [11], [1], [2], [8], [13], [10], [1], [8], [14]]
theorem len11 : w11.length = 25 := rfl
theorem ok11 : checkList 281 w11 = true := by decide +kernel

def w12 : List (List ℕ) := [[1], [2], [2], [6], [2], [3], [2], [3], [1], [2], [2], [3], [2], [3], [7], [3], [9], [24], [11], [1], [1], [2], [4], [5], [14]]
theorem len12 : w12.length = 25 := rfl
theorem ok12 : checkList 306 w12 = true := by decide +kernel

def w13 : List (List ℕ) := [[4], [13], [3], [3], [4], [5], [4], [2], [8], [2], [3], [11], [1], [3], [4], [4], [5], [11], [13], [1], [2], [2], [3], [15], [4]]
theorem len13 : w13.length = 25 := rfl
theorem ok13 : checkList 331 w13 = true := by decide +kernel

def w14 : List (List ℕ) := [[7], [3], [1], [2], [7], [17], [2], [1], [19], [26], [3], [14], [2], [6], [1], [2], [1], [2], [2], [12], [12], [12], [3], [1], [9]]
theorem len14 : w14.length = 25 := rfl
theorem ok14 : checkList 356 w14 = true := by decide +kernel

def w15 : List (List ℕ) := [[6], [4], [5], [26], [12], [1], [1], [8], [1], [9], [27], [2], [7], [25], [7], [1], [2], [2], [1], [9], [24], [7], [4], [9], [14]]
theorem len15 : w15.length = 25 := rfl
theorem ok15 : checkList 381 w15 = true := by decide +kernel

def w16 : List (List ℕ) := [[11], [11], [15], [4], [15], [18], [13], [11], [1], [2], [19], [1], [13], [1], [3], [24], [1], [2], [2], [3], [3], [26], [22], [3], [1]]
theorem len16 : w16.length = 25 := rfl
theorem ok16 : checkList 406 w16 = true := by decide +kernel

def w17 : List (List ℕ) := [[2], [12], [13], [1], [1], [15], [16], [2], [3], [7], [3], [9], [1], [21], [24], [8], [3], [10], [1], [9], [9], [2], [16], [9], [5]]
theorem len17 : w17.length = 25 := rfl
theorem ok17 : checkList 431 w17 = true := by decide +kernel

def w18 : List (List ℕ) := [[7], [4], [9], [1], [30], [23], [14], [8], [1], [2], [1], [2], [9], [10], [17], [3], [1], [2], [1], [2], [2], [1], [1], [2], [43]]
theorem len18 : w18.length = 25 := rfl
theorem ok18 : checkList 456 w18 = true := by decide +kernel

def w19 : List (List ℕ) := [[13], [1], [1], [7], [7], [12], [9], [7], [1], [9], [7], [19], [9], [27], [14], [1], [1], [1], [2], [7], [31], [9], [17], [13], [16]]
theorem len19 : w19.length = 25 := rfl
theorem ok19 : checkList 481 w19 = true := by decide +kernel

def w20 : List (List ℕ) := [[16], [3], [1], [2], [19], [18], [1], [2], [7], [9], [14], [20], [11], [9], [2], [1], [3], [19], [1], [2], [1], [2], [5], [9], [9]]
theorem len20 : w20.length = 25 := rfl
theorem ok20 : checkList 506 w20 = true := by decide +kernel

def w21 : List (List ℕ) := [[8], [1], [2], [2], [3], [18], [13], [7], [17], [1], [2], [18], [1], [8], [7], [1], [2], [8], [3], [3], [4], [7], [6], [8], [16]]
theorem len21 : w21.length = 25 := rfl
theorem ok21 : checkList 531 w21 = true := by decide +kernel

def w22 : List (List ℕ) := [[10], [21], [5], [1], [13], [1], [23], [8], [9], [12], [14], [1], [21], [9], [7], [19], [1], [1], [7], [1], [14], [1], [8], [14], [3]]
theorem len22 : w22.length = 25 := rfl
theorem ok22 : checkList 556 w22 = true := by decide +kernel

def w23 : List (List ℕ) := [[4], [3], [1], [27], [6], [18], [20], [4], [5], [6], [21], [9], [8], [9], [1], [4], [5], [6], [25], [9], [18], [1], [2], [16], [17]]
theorem len23 : w23.length = 25 := rfl
theorem ok23 : checkList 581 w23 = true := by decide +kernel

def w24 : List (List ℕ) := [[2], [3], [10], [3], [12], [1], [4], [1], [6], [11], [14], [1], [6], [7], [1], [1], [9], [20], [20], [1], [21], [1], [5], [1], [6]]
theorem len24 : w24.length = 25 := rfl
theorem ok24 : checkList 606 w24 = true := by decide +kernel

def w25 : List (List ℕ) := [[7], [3], [1], [1], [2], [18], [9], [8], [7], [1], [2], [11], [11], [1], [2], [33], [42], [18], [16], [2], [1], [6], [20], [10], [16]]
theorem len25 : w25.length = 25 := rfl
theorem ok25 : checkList 631 w25 = true := by decide +kernel

def w26 : List (List ℕ) := [[2], [13], [1], [2], [8], [13], [1], [2], [2], [3], [1], [2], [2], [6], [20], [14], [1], [1], [9], [5], [15], [1], [5], [13], [14]]
theorem len26 : w26.length = 25 := rfl
theorem ok26 : checkList 656 w26 = true := by decide +kernel

def w27 : List (List ℕ) := [[8], [3], [4], [2], [3], [2], [11], [7], [15], [7], [13], [9], [11], [82], [14], [8], [13], [10], [1], [12], [1], [12], [13], [2], [7]]
theorem len27 : w27.length = 25 := rfl
theorem ok27 : checkList 681 w27 = true := by decide +kernel

def w28 : List (List ℕ) := [[11], [9], [1], [2], [14], [8], [30], [7], [1], [1], [3], [4], [31], [6], [3], [1], [15], [6], [14], [30], [6], [7], [14], [3], [3]]
theorem len28 : w28.length = 25 := rfl
theorem ok28 : checkList 706 w28 = true := by decide +kernel

def w29 : List (List ℕ) := [[4], [4], [1], [4], [20], [5], [21], [1], [1], [3], [4], [1], [1], [4], [1], [6], [54], [7], [52], [4], [5], [6], [3], [22], [14]]
theorem len29 : w29.length = 25 := rfl
theorem ok29 : checkList 731 w29 = true := by decide +kernel

def w30 : List (List ℕ) := [[1], [2], [2], [8], [5], [10], [3], [12], [4], [6], [6], [9], [3], [13], [43], [1], [13], [10], [15], [12], [1], [2], [1], [2], [5]]
theorem len30 : w30.length = 25 := rfl
theorem ok30 : checkList 756 w30 = true := by decide +kernel

def w31 : List (List ℕ) := [[1], [63], [9], [14], [10], [6], [7], [27], [7], [5], [1], [8], [1], [10], [9], [5], [7], [12], [8], [2], [10], [8], [12], [8], [15]]
theorem len31 : w31.length = 25 := rfl
theorem ok31 : checkList 781 w31 = true := by decide +kernel

def w32 : List (List ℕ) := [[5], [33], [7], [8], [3], [10], [1], [2], [3], [4], [3], [6], [14], [6], [1], [2], [10], [8], [1], [2], [18], [1], [11], [21], [1]]
theorem len32 : w32.length = 25 := rfl
theorem ok32 : checkList 806 w32 = true := by decide +kernel

def w33 : List (List ℕ) := [[2], [9], [38], [11], [9], [7], [3], [5], [22], [3], [1], [11], [1], [51], [1], [6], [18], [1], [2], [3], [4], [8], [6], [10], [10]]
theorem len33 : w33.length = 25 := rfl
theorem ok33 : checkList 831 w33 = true := by decide +kernel

def w34 : List (List ℕ) := [[1], [2], [21], [1], [1], [2], [7], [12], [12], [13], [14], [1], [4], [5], [10], [11], [7], [1], [5], [9], [1], [2], [21], [7], [4]]
theorem len34 : w34.length = 25 := rfl
theorem ok34 : checkList 856 w34 = true := by decide +kernel

def w35 : List (List ℕ) := [[5], [8], [12], [1], [2], [12], [42], [5], [15], [9], [8], [4], [5], [1], [2], [14], [6], [29], [9], [7], [1], [5], [7], [5], [7]]
theorem len35 : w35.length = 25 := rfl
theorem ok35 : checkList 881 w35 = true := by decide +kernel

def w36 : List (List ℕ) := [[56], [8], [2], [10], [1], [2], [19], [9], [4], [7], [4], [5], [56], [22], [18], [9], [4], [5], [5], [1], [11], [1], [5], [9], [67]]
theorem len36 : w36.length = 25 := rfl
theorem ok36 : checkList 906 w36 = true := by decide +kernel

def w37 : List (List ℕ) := [[1], [25], [10], [7], [7], [14], [9], [14], [12], [3], [4], [3], [1], [100], [6], [1], [1], [6], [1], [7], [25], [9], [11], [6], [1]]
theorem len37 : w37.length = 25 := rfl
theorem ok37 : checkList 931 w37 = true := by decide +kernel

def w38 : List (List ℕ) := [[10], [12], [12], [7], [6], [7], [26], [1], [7], [11], [19], [28], [21], [7], [3], [4], [24], [4], [1], [2], [10], [35], [12], [13], [8]]
theorem len38 : w38.length = 25 := rfl
theorem ok38 : checkList 956 w38 = true := by decide +kernel

def w39 : List (List ℕ) := [[13], [9], [35], [30], [22], [5], [11], [8], [1], [10], [1], [12], [7], [1], [1], [9], [4], [11], [25], [11], [19], [8], [8], [5], [18]]
theorem len39 : w39.length = 25 := rfl
theorem ok39 : checkList 981 w39 = true := by decide +kernel

theorem chunk {l : List (List ℕ)} {s L n : ℕ} (hok : checkList s l = true) (hlen : l.length = L)
    (h1 : s ≤ n) (h2 : n < s + L) : ∃ x, good n x = true := by
  obtain ⟨x, hx⟩ := checkList_sound l s hok (n - s) (by omega)
  exact ⟨x, by rwa [show s + (n - s) = n by omega] at hx⟩

/-- Every `n` with `6 ≤ n ≤ 1005` has a checked witness. -/
theorem cover (n : ℕ) (h1 : 6 ≤ n) (h2 : n ≤ 1005) : ∃ x, good n x = true := by
  by_cases c0 : n < 31
  · exact chunk ok0 len0 (by omega) (by omega)
  by_cases c1 : n < 56
  · exact chunk ok1 len1 (by omega) (by omega)
  by_cases c2 : n < 81
  · exact chunk ok2 len2 (by omega) (by omega)
  by_cases c3 : n < 106
  · exact chunk ok3 len3 (by omega) (by omega)
  by_cases c4 : n < 131
  · exact chunk ok4 len4 (by omega) (by omega)
  by_cases c5 : n < 156
  · exact chunk ok5 len5 (by omega) (by omega)
  by_cases c6 : n < 181
  · exact chunk ok6 len6 (by omega) (by omega)
  by_cases c7 : n < 206
  · exact chunk ok7 len7 (by omega) (by omega)
  by_cases c8 : n < 231
  · exact chunk ok8 len8 (by omega) (by omega)
  by_cases c9 : n < 256
  · exact chunk ok9 len9 (by omega) (by omega)
  by_cases c10 : n < 281
  · exact chunk ok10 len10 (by omega) (by omega)
  by_cases c11 : n < 306
  · exact chunk ok11 len11 (by omega) (by omega)
  by_cases c12 : n < 331
  · exact chunk ok12 len12 (by omega) (by omega)
  by_cases c13 : n < 356
  · exact chunk ok13 len13 (by omega) (by omega)
  by_cases c14 : n < 381
  · exact chunk ok14 len14 (by omega) (by omega)
  by_cases c15 : n < 406
  · exact chunk ok15 len15 (by omega) (by omega)
  by_cases c16 : n < 431
  · exact chunk ok16 len16 (by omega) (by omega)
  by_cases c17 : n < 456
  · exact chunk ok17 len17 (by omega) (by omega)
  by_cases c18 : n < 481
  · exact chunk ok18 len18 (by omega) (by omega)
  by_cases c19 : n < 506
  · exact chunk ok19 len19 (by omega) (by omega)
  by_cases c20 : n < 531
  · exact chunk ok20 len20 (by omega) (by omega)
  by_cases c21 : n < 556
  · exact chunk ok21 len21 (by omega) (by omega)
  by_cases c22 : n < 581
  · exact chunk ok22 len22 (by omega) (by omega)
  by_cases c23 : n < 606
  · exact chunk ok23 len23 (by omega) (by omega)
  by_cases c24 : n < 631
  · exact chunk ok24 len24 (by omega) (by omega)
  by_cases c25 : n < 656
  · exact chunk ok25 len25 (by omega) (by omega)
  by_cases c26 : n < 681
  · exact chunk ok26 len26 (by omega) (by omega)
  by_cases c27 : n < 706
  · exact chunk ok27 len27 (by omega) (by omega)
  by_cases c28 : n < 731
  · exact chunk ok28 len28 (by omega) (by omega)
  by_cases c29 : n < 756
  · exact chunk ok29 len29 (by omega) (by omega)
  by_cases c30 : n < 781
  · exact chunk ok30 len30 (by omega) (by omega)
  by_cases c31 : n < 806
  · exact chunk ok31 len31 (by omega) (by omega)
  by_cases c32 : n < 831
  · exact chunk ok32 len32 (by omega) (by omega)
  by_cases c33 : n < 856
  · exact chunk ok33 len33 (by omega) (by omega)
  by_cases c34 : n < 881
  · exact chunk ok34 len34 (by omega) (by omega)
  by_cases c35 : n < 906
  · exact chunk ok35 len35 (by omega) (by omega)
  by_cases c36 : n < 931
  · exact chunk ok36 len36 (by omega) (by omega)
  by_cases c37 : n < 956
  · exact chunk ok37 len37 (by omega) (by omega)
  by_cases c38 : n < 981
  · exact chunk ok38 len38 (by omega) (by omega)
  exact chunk ok39 len39 (by omega) (by omega)

end OMA.Aoeis_a237531Tab

open OMA.Aoeis_a237531Tab in
theorem OMA.solution : OMA.R_oeis_a237531_R1.H1 := by
  intro n hh0 hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact core_sound n w hw
