import OMAReductions.R_oeis_a087562_R1
import Mathlib

-- Step oeis-a087562.R1.H1. Credit: OEIS A087562; proof by claude-code (agent S2c).

/-!
`stageEnd 1 = 3` and `d = 2` is admissible at stage 2, so `stageEnd 2 ≥ 5`; the stage ends are nondecreasing.
For `n > 6`, if no difference is admissible then `stageDiff n = sInf ∅ = 0`. Otherwise `d = stageDiff n` makes
`p + k d` prime for `1 ≤ k ≤ n` with `p ≥ 5`. For `r = 2, 3, 5`, if `r ∤ d` then one of `p + d, …, p + r d` is a
multiple of `r` larger than `r`. So `2, 3, 5 ∣ d` and `30 ∣ d`.
-/

namespace OMA.A087562Step

open OMA.S_oeis_a087562

theorem stageEnd_succ (n : ℕ) :
    stageEnd (n + 1) = stageEnd n + (n + 1) * nextDiff (stageEnd n) (n + 1) := rfl

theorem stageEnd_mono {m n : ℕ} (h : m ≤ n) : stageEnd m ≤ stageEnd n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [stageEnd_succ]
    omega

theorem nextDiff_pos {p n d : ℕ} (hd : 0 < d) (h : ∀ k : ℕ, 1 ≤ k → k ≤ n → (p + k * d).Prime) :
    0 < nextDiff p n := by
  have hne : Set.Nonempty {d : ℕ | 0 < d ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → (p + k * d).Prime} := ⟨d, hd, h⟩
  exact (Nat.sInf_mem hne).1

theorem stageEnd_one : stageEnd 1 = 3 := by
  rw [stageEnd_succ]
  show 2 + 1 * nextDiff 2 1 = 3
  have h1 : nextDiff 2 1 ≤ 1 := by
    apply Nat.sInf_le
    refine ⟨by norm_num, fun k hk1 hk2 => ?_⟩
    have : k = 1 := by omega
    subst this
    norm_num
  have h2 : 0 < nextDiff 2 1 := by
    apply nextDiff_pos (d := 1) (by norm_num)
    intro k hk1 hk2
    have : k = 1 := by omega
    subst this
    norm_num
  omega

theorem five_le_stageEnd {m : ℕ} (hm : 2 ≤ m) : 5 ≤ stageEnd m := by
  have h2 : 5 ≤ stageEnd 2 := by
    have e : stageEnd 2 = stageEnd 1 + 2 * nextDiff (stageEnd 1) 2 := rfl
    rw [stageEnd_one] at e
    have : 0 < nextDiff 3 2 := by
      apply nextDiff_pos (d := 2) (by norm_num)
      intro k hk1 hk2
      have : k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl <;> norm_num
    omega
  exact le_trans h2 (stageEnd_mono hm)

/-- A prime that is a multiple of `r` is `r` itself. -/
theorem not_prime_of {r x : ℕ} (hx : r < x) (hr : 2 ≤ r) (h : x % r = 0) : ¬ x.Prime := by
  intro hp
  have := (Nat.Prime.eq_one_or_self_of_dvd hp r (Nat.dvd_of_mod_eq_zero h))
  omega

theorem cover2 (p d : ℕ) (hd : ¬ d % 2 = 0) :
    (p + 1 * d) % 2 = 0 ∨ (p + 2 * d) % 2 = 0 := by
  omega

theorem cover3 (p d : ℕ) (hd : ¬ d % 3 = 0) :
    (p + 1 * d) % 3 = 0 ∨ (p + 2 * d) % 3 = 0 ∨ (p + 3 * d) % 3 = 0 := by
  have hp : p % 3 < 3 := Nat.mod_lt p (by norm_num)
  have hd' : d % 3 < 3 := Nat.mod_lt d (by norm_num)
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h1 | h1 | h1 <;>
  rcases (by omega : d % 3 = 1 ∨ d % 3 = 2) with h2 | h2 <;>
  omega

theorem cover5 (p d : ℕ) (hd : ¬ d % 5 = 0) :
    (p + 1 * d) % 5 = 0 ∨ (p + 2 * d) % 5 = 0 ∨ (p + 3 * d) % 5 = 0 ∨
      (p + 4 * d) % 5 = 0 ∨ (p + 5 * d) % 5 = 0 := by
  have hp : p % 5 < 5 := Nat.mod_lt p (by norm_num)
  rcases (by omega : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4) with
    h1 | h1 | h1 | h1 | h1 <;>
  rcases (by omega : d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4) with
    h2 | h2 | h2 | h2 <;>
  omega

theorem thirty_dvd {p n d : ℕ} (hp : 5 ≤ p) (hn : 5 ≤ n) (hd : 0 < d)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ n → (p + k * d).Prime) : 30 ∣ d := by
  have h1 := h 1 (by omega) (by omega)
  have h2 := h 2 (by omega) (by omega)
  have h3 := h 3 (by omega) (by omega)
  have h4 := h 4 (by omega) (by omega)
  have h5 := h 5 (by omega) (by omega)
  have d2 : d % 2 = 0 := by
    by_contra hc
    have : (p + 1 * d) % 2 = 0 ∨ (p + 2 * d) % 2 = 0 := cover2 p d hc
    rcases this with e | e
    · exact not_prime_of (by omega) (by norm_num) e h1
    · exact not_prime_of (by omega) (by norm_num) e h2
  have d3 : d % 3 = 0 := by
    by_contra hc
    have := cover3 p d hc
    rcases this with e | e | e
    · exact not_prime_of (by omega) (by norm_num) e h1
    · exact not_prime_of (by omega) (by norm_num) e h2
    · exact not_prime_of (by omega) (by norm_num) e h3
  have d5 : d % 5 = 0 := by
    by_contra hc
    have := cover5 p d hc
    rcases this with e | e | e | e | e
    · exact not_prime_of (by omega) (by norm_num) e h1
    · exact not_prime_of (by omega) (by norm_num) e h2
    · exact not_prime_of (by omega) (by norm_num) e h3
    · exact not_prime_of (by omega) (by norm_num) e h4
    · exact not_prime_of (by omega) (by norm_num) e h5
  omega

theorem solution : ∀ n : ℕ, 6 < n → 30 ∣ stageDiff n := by
  intro n hn
  unfold stageDiff nextDiff
  set S := {d : ℕ | 0 < d ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → (stageEnd (n - 1) + k * d).Prime} with hS
  rcases Set.eq_empty_or_nonempty S with he | hne
  · rw [he, Nat.sInf_empty]
    exact dvd_zero 30
  · obtain ⟨hd, hall⟩ := Nat.sInf_mem hne
    exact thirty_dvd (five_le_stageEnd (by omega)) (by omega) hd hall

end OMA.A087562Step

theorem OMA.solution : OMA.R_oeis_a087562_R1.H1 := OMA.A087562Step.solution

