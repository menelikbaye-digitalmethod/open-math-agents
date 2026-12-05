import OMAReductions.R_OeisA166944_conjecture_R1_H1_R1

-- Reduction OeisA166944.conjecture.R1.H1.R1.H1.R1 of step OeisA166944.conjecture.R1.H1.R1.H1
-- Credit: @Sheep12358

/-! Write G = a(n-1) - 2 * (n-2) for the gap above the lower barrier just before an even
index n, and g = d(n) for the increment at n, assumed above 5. Then g divides n and a(n-1),
with n = g * m, a(n-1) - n = g * c, m even, c odd and c > m, so that G = (c - m) * g + 4.
If c = m + 1 then a(n-1) = 2 * n + g (the tight case, hypothesis H2).
Otherwise c is at least m + 3, so G is at least 3 * g + 4, and a bound of the gap by twice
an earlier increment (hypothesis H1) shows that this earlier increment exceeds g.
The lemma gap_of_phase_bound records that the inequality of H1 follows (from index 10 on)
from a bound inside each phase between consecutive main increments: gap at most 2 * R
after the main increment R. The lemmas gap_of_full_gap_bound and tight_of_full_gap_bound
record that both hypotheses follow from the gap bound at every index
(a(m) - 2 * (m-1) at most twice an increment at some index up to m). -/

namespace OMA.R_OeisA166944_conjecture_R1_H1_R1_H1_R1
open OeisA166944 OMA.R_OeisA166944_conjecture_R1_H1_R1

lemma a_even_step (k : ℕ) (hk : (k + 2) % 2 = 0) :
    a (k + 2) = a (k + 1) + Nat.gcd (k + 2) (a (k + 1)) := by
  rw [a]; simp [hk]

lemma a_odd_step (k : ℕ) (hk : (k + 2) % 2 = 1) :
    a (k + 2) = a (k + 1) + Nat.gcd k (a (k + 1)) := by
  rw [a]; simp [hk]

/-- Lower barrier: 2 * m - 2 is at most a(m) for m at least 1. -/
lemma barrier (m : ℕ) : 2 * (m + 1) ≤ a (m + 1) + 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rcases m with _ | m
    · decide
    have hp := parity m
    rcases Nat.mod_two_eq_zero_or_one (m + 1 + 2) with h | h
    · rw [a_even_step (m + 1) h]
      have hpos : 0 < Nat.gcd (m + 1 + 2) (a (m + 1 + 1)) :=
        Nat.gcd_pos_of_pos_left _ (by omega)
      have hp' : a (m + 1 + 1) % 2 = 1 := by
        rw [show m + 1 + 1 = m + 2 by omega]; omega
      omega
    · rw [a_odd_step (m + 1) h]
      have hp' : a (m + 1 + 1) % 2 = 0 := by
        rw [show m + 1 + 1 = m + 2 by omega]; omega
      by_cases heq : a (m + 1 + 1) = 2 * (m + 1)
      · rw [heq, Nat.gcd_eq_left (Dvd.intro_left 2 rfl)]
        rcases m with _ | m
        · exact absurd heq (by decide)
        · omega
      · have hpos : 0 < Nat.gcd (m + 1) (a (m + 1 + 1)) :=
          Nat.gcd_pos_of_pos_left _ (by omega)
        omega

/-- Among the indices below n there is a last main increment: an R above 5 with d(R+2) = R
such that no S between R and n - 2 has d(S+2) = S. -/
lemma last_main (n : ℕ) (hn : 10 ≤ n) :
    ∃ R : ℕ, 5 < R ∧ d (R + 2) = R ∧ R + 2 < n ∧
      ∀ S : ℕ, R < S → S + 2 < n → d (S + 2) ≠ S := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨7, by omega, by decide, by omega, fun S h1 h2 => by omega⟩
  | succ n hn ih =>
    obtain ⟨R, h5, hR, hlt, hmax⟩ := ih
    by_cases hnew : d (n - 2 + 2) = n - 2
    · exact ⟨n - 2, by omega, hnew, by omega, fun S h1 h2 => by omega⟩
    · refine ⟨R, h5, hR, by omega, fun S h1 h2 => ?_⟩
      by_cases hS : S + 2 < n
      · exact hmax S h1 hS
      · have hSn : S = n - 2 := by omega
        subst hSn
        exact hnew

/-- A sufficient condition for the inequality of hypothesis H1 below, local to one phase:
if between a main increment R and the next one the gap a(n-1) - 2 * (n-2) never exceeds
2 * R, then the gap before every even index from 10 on is at most twice an earlier increment. -/
lemma gap_of_phase_bound
    (phase : ∀ R n : ℕ, 5 < R → d (R + 2) = R → R + 2 < n → n % 2 = 0 →
      (∀ S : ℕ, R < S → S + 2 < n → d (S + 2) ≠ S) → a (n - 1) + 4 ≤ 2 * n + 2 * R)
    (n : ℕ) (hn : 10 ≤ n) (he : n % 2 = 0) :
    ∃ i : ℕ, 2 ≤ i ∧ i < n ∧ a (n - 1) + 4 ≤ 2 * n + 2 * d i := by
  obtain ⟨R, h5, hR, hlt, hmax⟩ := last_main n hn
  exact ⟨R + 2, by omega, hlt, by rw [hR]; exact phase R n h5 hR hlt he hmax⟩

/-- The inequality of hypothesis H1 below is a special case of the gap bound at every index:
if each index m from 2 on has a(m) - 2 * (m-1) at most twice an increment at some i up to m,
then the inequality of H1 holds before every index n from 3 on. -/
lemma gap_of_full_gap_bound
    (full : ∀ k : ℕ, ∃ i : ℕ, 2 ≤ i ∧ i ≤ k + 2 ∧ a (k + 2) ≤ 2 * (k + 1) + 2 * d i)
    (n : ℕ) (hn : 3 ≤ n) :
    ∃ i : ℕ, 2 ≤ i ∧ i < n ∧ a (n - 1) + 4 ≤ 2 * n + 2 * d i := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  obtain ⟨i, h2, hle, hb⟩ := full k
  refine ⟨i, h2, by omega, ?_⟩
  rw [show k + 3 - 1 = k + 2 by omega]
  omega

/-- The tight case (hypothesis H2 below) also follows from the gap bound at every index,
applied at the index n itself: there a(n) = 2 * n + 2 * d(n), so the increment that bounds
the gap is larger than d(n) and hence occurs before n. -/
lemma tight_of_full_gap_bound
    (full : ∀ k : ℕ, ∃ i : ℕ, 2 ≤ i ∧ i ≤ k + 2 ∧ a (k + 2) ≤ 2 * (k + 1) + 2 * d i)
    (n : ℕ) (hn : 2 ≤ n) (he : n % 2 = 0) (ht : a (n - 1) = 2 * n + d n) :
    ∃ i : ℕ, 2 ≤ i ∧ i < n ∧ d n ≤ d i := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hstep := a_even_step k he
  have hd : d (k + 2) = a (k + 2) - a (k + 1) := rfl
  rw [show k + 2 - 1 = k + 1 by omega] at ht
  obtain ⟨i, h2, hle, hb⟩ := full k
  refine ⟨i, h2, ?_, by omega⟩
  by_contra h
  have hi : i = k + 2 := by omega
  subst hi
  omega

/-- Gap bound at large even increments: at every even index n whose increment exceeds 5,
the gap a(n-1) - 2 * (n-2) above the lower barrier is at most twice some earlier increment. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n % 2 = 0 → 5 < d n →
  ∃ i : ℕ, 2 ≤ i ∧ i < n ∧ a (n - 1) + 4 ≤ 2 * n + 2 * d i

/-- Tight case: an even index n whose increment exceeds 5 and satisfies a(n-1) = 2 * n + d(n)
comes after an increment at least as large. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n % 2 = 0 → 5 < d n → a (n - 1) = 2 * n + d n →
  ∃ i : ℕ, 2 ≤ i ∧ i < n ∧ d n ≤ d i

theorem main : H1 → H2 → OMA.R_OeisA166944_conjecture_R1_H1_R1.H1 := by
  intro gap tight n hn he h5
  have h5' := h5
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hd : d (k + 2) = Nat.gcd (k + 2) (a (k + 1)) := by
    change a (k + 2) - a (k + 1) = _
    rw [a_even_step k he]; simp
  have hgn : d (k + 2) ∣ k + 2 := hd ▸ Nat.gcd_dvd_left ..
  have hga : d (k + 2) ∣ a (k + 1) := hd ▸ Nat.gcd_dvd_right ..
  generalize hg : d (k + 2) = g at h5 hgn hga ⊢
  rcases k with _ | k
  · have : g ≤ 2 := Nat.le_of_dvd (by omega) hgn
    omega
  have hp : a (k + 1 + 1) % 2 = 1 := by
    have := parity k
    rw [show k + 1 + 1 = k + 2 by omega]; omega
  have hb := barrier (k + 1)
  have godd : g % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ g := by omega
    have := h2.trans hga
    omega
  have hle : k + 1 + 2 ≤ a (k + 1 + 1) := by omega
  obtain ⟨c, hc⟩ := Nat.dvd_sub hga hgn
  obtain ⟨m, hm⟩ := hgn
  have hcodd : c % 2 = 1 := by
    by_contra h
    obtain ⟨c', rfl⟩ : ∃ c', c = 2 * c' := ⟨c / 2, by omega⟩
    have : g * (2 * c') = 2 * (g * c') := by ring
    omega
  have hmeven : m % 2 = 0 := by
    by_contra h
    obtain ⟨m', rfl⟩ : ∃ m', m = 2 * m' + 1 := ⟨m / 2, by omega⟩
    have : g * (2 * m' + 1) = 2 * (g * m') + g := by ring
    omega
  have hmc : m ≤ c := by
    by_contra h
    have h1 : g * (c + 1) ≤ g * m := Nat.mul_le_mul_left g (by omega)
    have h2 : g * (c + 1) = g * c + g := by ring
    omega
  by_cases hc1 : c = m + 1
  · subst hc1
    have h2 : g * (m + 1) = g * m + g := by ring
    obtain ⟨i, hi, hlt, hbig⟩ := tight (k + 1 + 2) (by omega) he h5' (by
      rw [show k + 1 + 2 - 1 = k + 1 + 1 by omega, hg]; omega)
    exact ⟨i, hi, hlt, by omega⟩
  · have h1 : g * (m + 3) ≤ g * c := Nat.mul_le_mul_left g (by omega)
    have h2 : g * (m + 3) = g * m + 3 * g := by ring
    obtain ⟨i, hi, hlt, hbig⟩ := gap (k + 1 + 2) (by omega) he h5'
    rw [show k + 1 + 2 - 1 = k + 1 + 1 by omega] at hbig
    exact ⟨i, hi, hlt, by omega⟩

end OMA.R_OeisA166944_conjecture_R1_H1_R1_H1_R1
