import OMAReductions.R_oeis_a248835_R1
import Mathlib

-- Step oeis-a248835.R1.H1: hypothesis H1 of reduction oeis-a248835.R1

/-!
Finite range `n ≤ 500`. `A033677 n` is some divisor `d` of `n` with `n ≤ d ^ 2`, so it suffices
that for every such divisor there is a prime strictly between `n` and `n + d`. This is checked
by the kernel for every `n ≤ 500`, using a trial-division primality test proved equal to
`Nat.Prime`.
-/

namespace OMAa248835H1

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩

def okn (n : ℕ) : Bool :=
  (List.range (n + 1)).all (fun d => !(n % d == 0 && decide (n ≤ d ^ 2)) ||
    (List.range' (n + 1) (d - 1)).any (fun p => ptest p))

theorem all_ok : (List.range 501).all (fun n => decide (n < 2) || okn n) = true := by
  decide +kernel

end OMAa248835H1

open OMAa248835H1 in
theorem OMA.solution : OMA.R_oeis_a248835_R1.H1 := by
  unfold OMA.R_oeis_a248835_R1.H1
  intro n h1 h500
  have hne : ({d : ℕ | d ∣ n ∧ n ≤ d ^ 2} : Set ℕ).Nonempty := ⟨n, dvd_refl n, by nlinarith⟩
  have hS : OMA.S_oeis_a248835.A033677 n ∣ n ∧ n ≤ (OMA.S_oeis_a248835.A033677 n) ^ 2 :=
    Nat.sInf_mem hne
  have ha : OMA.S_oeis_a248835.a n = n + OMA.S_oeis_a248835.A033677 n := rfl
  rw [ha]
  generalize OMA.S_oeis_a248835.A033677 n = s at hS
  have hs0 : s ≠ 0 := by
    rintro rfl
    have := hS.1
    rw [zero_dvd_iff] at this
    omega
  have hsn : s ≤ n := Nat.le_of_dvd (by omega) hS.1
  have h := List.all_eq_true.mp all_ok n (List.mem_range.mpr (by omega))
  have hn : okn n = true := by simpa [show ¬ n < 2 by omega] using h
  have hd := List.all_eq_true.mp hn s (List.mem_range.mpr (by omega))
  have hc : (n % s == 0 && decide (n ≤ s ^ 2)) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨Nat.mod_eq_zero_of_dvd hS.1, hS.2⟩
  rw [hc, Bool.not_true, Bool.false_or] at hd
  obtain ⟨p, hp, hpt⟩ := List.any_eq_true.mp hd
  rw [List.mem_range'_1] at hp
  exact ⟨p, (ptest_iff p).mp hpt, by omega, by omega⟩
