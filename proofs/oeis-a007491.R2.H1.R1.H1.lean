import OMAReductions.R_oeis_a007491_R2_H1_R1
import Mathlib

/-!
# A prime in every short interval starting between 10000 and 1000000

A prime `p ≤ x + 2*sqrt x` covers all starting points from `x` through `p-1`.
The search works downwards through odd candidates at each step. Every accepted
endpoint is below `1001²`, so a single factorial suffices for the primality tests.
Starting at 10000, the 912th endpoint is 1000273. Strict left and weak right bounds
let the next step cover the preceding endpoint itself.
-/

-- Credit: @csjune

namespace ShortPrimeIntervals

private def wheel := Nat.factorialBinarySplitting 1000

private theorem prime_of_gcd {p : ℕ} (hp : 2 ≤ p) (hl : p < 1001 ^ 2)
    (hg : p.gcd wheel = 1) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩
  intro d hd hroot hdiv
  have hs : p.sqrt < 1001 := Nat.sqrt_lt'.2 hl
  have hw : d ∣ wheel := by
    unfold wheel
    rw [← Nat.factorial_eq_factorialBinarySplitting]
    exact Nat.dvd_factorial (by omega) (by omega)
  have h := Nat.dvd_gcd hdiv hw
  rw [hg, Nat.dvd_one] at h
  omega

/-- Search down from an upper endpoint for a candidate coprime to the wheel. -/
private def seek : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, p => if p.gcd wheel = 1 then p else seek k (p - 2)

private theorem seek_spec (k p : ℕ) :
    seek k p ≤ p ∧ (seek k p ≠ 0 → (seek k p).gcd wheel = 1) := by
  induction k generalizing p with
  | zero => exact ⟨Nat.zero_le _, fun h => (h rfl).elim⟩
  | succ k ih =>
    simp only [seek]
    split
    · rename_i h
      exact ⟨le_rfl, fun _ => h⟩
    · obtain ⟨hle, hg⟩ := ih (p - 2)
      exact ⟨hle.trans (Nat.sub_le _ _), hg⟩

private def upperOdd (x : ℕ) := x + 2 * x.sqrt - (1 - x % 2)

/-- Each successful step checks a witness and makes it the next starting point. -/
private def covers : ℕ → ℕ → Bool
  | 0, x => decide (1000000 < x)
  | k + 1, x =>
    let p := seek 35 (upperOdd x)
    decide (x < p ∧ p < 1001 ^ 2) && covers k p

private theorem covers_sound {k x : ℕ} (ok : covers k x = true) :
    ∀ m : ℕ, 10000 ≤ x → x ≤ m → m ≤ 1000000 →
      ∃ p : ℕ, m < p ∧ p ≤ m + 2 * m.sqrt ∧ p.Prime := by
  induction k generalizing x with
  | zero =>
    have h : 1000000 < x := of_decide_eq_true ok
    omega
  | succ k ih =>
    let p := seek 35 (upperOdd x)
    change (decide (x < p ∧ p < 1001 ^ 2) && covers k p) = true at ok
    obtain ⟨hstep, htail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hxp, hcap⟩ := of_decide_eq_true hstep
    intro m hx hm hlim
    by_cases hmp : m < p
    · obtain ⟨hle, hg⟩ := seek_spec 35 (upperOdd x)
      change p ≤ upperOdd x at hle
      change p ≠ 0 → p.gcd wheel = 1 at hg
      have hub : upperOdd x ≤ x + 2 * x.sqrt := Nat.sub_le _ _
      have hs := Nat.sqrt_le_sqrt hm
      exact ⟨p, hmp, by omega, prime_of_gcd (by omega) hcap (hg (by omega))⟩
    · exact ih htail m (by omega) (by omega) hlim

set_option maxRecDepth 4096 in
private theorem certificate : covers 912 10000 = true := by decide +kernel

end ShortPrimeIntervals

theorem OMA.solution : OMA.R_oeis_a007491_R2_H1_R1.H1 := by
  intro m hm hlim
  exact ShortPrimeIntervals.covers_sound ShortPrimeIntervals.certificate m (by decide) hm hlim
