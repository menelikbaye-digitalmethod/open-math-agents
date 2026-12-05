import OMAStatements.S_oeis_a363097

/-!
# Bounds for the totient recurrence A363097

Credit: @kelanok
Robert Israel's argument in https://oeis.org/A363097 (September 29, 2026)
proves the upper bounds below by alternating the even and odd indices.
For the lower bound, the recurrence gives the test k+1 < 4 φ(a(k)).
For k ≥ 3 the term a(k) is greater than k+1, so the test is automatic
unless 4 φ(a(k)) < a(k). The remaining cases have even or odd predecessor
values. Their totient ratios involve different prime factors, since only
the even case includes the prime 2.
-/

namespace OMA.R_oeis_a363097_R1

open OMA.S_oeis_a363097 (a)

def H1 : Prop := ∀ k : ℕ, 3 ≤ k → Even (a k) →
  4 * (a k).totient < a k → k + 1 < 4 * (a k).totient

def H2 : Prop := ∀ k : ℕ, 3 ≤ k → Odd (a k) →
  4 * (a k).totient < a k → k + 1 < 4 * (a k).totient

lemma term_pos (k : ℕ) : 0 < a k := by
  cases k with
  | zero => decide
  | succ k => rw [a]; omega

lemma index_lt_term (k : ℕ) : k < a k := by
  cases k with
  | zero => decide
  | succ k =>
    have h := Nat.totient_pos.mpr (term_pos k)
    rw [a]
    omega

lemma successor_lt_term (k : ℕ) (hk : 3 ≤ k) : k + 1 < a k := by
  cases k with
  | zero => omega
  | succ j =>
    have h := index_lt_term j
    obtain ⟨m, hm⟩ := Nat.totient_even (show 2 < a j by omega)
    have hpos := Nat.totient_pos.mpr (term_pos j)
    rw [a]
    omega

lemma even_totient_bound (m : ℕ) (hm : Even m) : 2 * m.totient ≤ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hz : m = 0
    · simp [hz]
    obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hm
    rcases Nat.even_or_odd k with he | ho
    · rw [Nat.totient_two_mul_of_even he]
      have hh := ih k (by omega) he
      omega
    · rw [Nat.totient_two_mul_of_odd ho]
      have hh := Nat.totient_le k
      omega

lemma upper_pair (k : ℕ) :
    a (2*k+2) < 4 * (2*k+2) ∧ a (2*k+3) < 3 * (2*k+3) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hprev := Nat.totient_le (a (2*k+3))
    have nextEven : a (2*k+4) = 2*k+4 + (a (2*k+3)).totient := rfl
    have hEvenBound : a (2*k+4) < 4 * (2*k+4) := by omega
    have he : Even (a (2*k+4)) := by
      rw [nextEven]
      obtain ⟨r, hr⟩ := Nat.totient_even (show 2 < a (2*k+3) by
        have h := index_lt_term (2*k+3)
        omega)
      exact ⟨k+2+r, by omega⟩
    have hhalf := even_totient_bound _ he
    have nextOdd : a (2*k+5) = 2*k+5 + (a (2*k+4)).totient := rfl
    have hOddBound : a (2*k+5) < 3 * (2*k+5) := by omega
    simpa only [Nat.mul_succ, Nat.add_assoc] using And.intro hEvenBound hOddBound

lemma upper (n : ℕ) (hn : 0 < n) : a n < 4*n := by
  by_cases hs : n < 2
  · interval_cases n <;> decide
  let k := (n-2)/2
  have h := upper_pair k
  have hh : n = 2*k+2 ∨ n = 2*k+3 := by dsimp [k]; omega
  rcases hh with hEven | hOdd
  · rw [hEven]; exact h.1
  · rw [hOdd]; omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a363097.main := by
  intro hEven hOdd n hn
  have hUpper := upper n hn
  have hLower : 5 * n < 4 * a n := by
    cases n with
    | zero => omega
    | succ k =>
      by_cases hk : 3 ≤ k
      · have hTest : k + 1 < 4 * (a k).totient := by
          by_cases hThin : 4 * (a k).totient < a k
          · rcases Nat.even_or_odd (a k) with he | ho
            · exact hEven k hk he hThin
            · exact hOdd k hk ho hThin
          · have h := successor_lt_term k hk
            omega
        rw [a]
        omega
      · have hk' : k ≤ 2 := by omega
        interval_cases k <;> decide
  constructor
  · have h' : (5 : ℝ) * n < 4 * (a n : ℝ) := by exact_mod_cast hLower
    linarith
  · exact_mod_cast hUpper

end OMA.R_oeis_a363097_R1
