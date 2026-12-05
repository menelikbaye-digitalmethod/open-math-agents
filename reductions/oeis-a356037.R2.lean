import OMAStatements.S_oeis_a356037

/-!
# A band of four tetrahedral summands and the gaps between its translates

Credit: @Oceanswave

Write T(k) = choose(k,3). Translating a four-summand interval by T(k) gives a
five-summand interval. Its successor overlaps it while choose(k,2) does not
exceed its length. This is the interval argument of Salzer and Levine.
The finite computation in H1 suffices through 57,732,361,271 and covers
additional intervals for every larger index. H2 contains only the gaps.
17 proves the lower bound of five summands.

References: https://oeis.org/A356037
https://doi.org/10.1090/S0025-5718-97-00818-1
-/
namespace OMA.R_oeis_a356037_R2
open Finset OMA.S_oeis_a356037

/-- Initial five-summand coverage and the finite four-summand band. -/
def H1 : Prop :=
  (∀ n : ℕ, n < 343868 → ∃ v : Fin 5 → ℕ, ∑ i, (v i).choose 3 = n) ∧
  (∀ n : ℕ, 343868 ≤ n → n ≤ 25000000 → ∃ v : Fin 4 → ℕ, ∑ i, (v i).choose 3 = n)

/-- Only the integers strictly between successive translated bands can remain. -/
def H2 : Prop :=
  ∀ k n : ℕ, 7023 ≤ k → k.choose 3 + 25000000 < n → n < (k+1).choose 3 + 343868 →
    ∃ v : Fin 5 → ℕ, ∑ i, (v i).choose 3 = n

theorem extend_band (h : H1) {n k : ℕ} (lo : k.choose 3 + 343868 ≤ n)
    (hi : n ≤ k.choose 3 + 25000000) : ∃ v : Fin 5 → ℕ, ∑ i, (v i).choose 3 = n := by
  obtain ⟨v,hv⟩ := h.2 (n-k.choose 3) (by omega) (by omega)
  refine ⟨Fin.cons k v, ?_⟩
  rw [Fin.sum_univ_succ]
  change k.choose 3 + ∑ i, (v i).choose 3 = n
  omega

theorem small_gap {j : ℕ} (hj : j < 7023) : j.choose 2 + 343868 ≤ 25000001 := by
  have h := Nat.choose_le_choose 2 (show j ≤ 7022 by omega)
  have formula (x : ℕ) : x.choose 2 * 2 = x*(x-1) := by simpa using Nat.choose_succ_right_eq x 1
  have value := formula 7022
  change Nat.choose 7022 2 * 2 = 24650731 * 2 at value
  omega

theorem through_shell (h : H1) (k : ℕ)
    (gaps : ∀ j < k, ∀ n : ℕ, 7023 ≤ j → j.choose 3 + 25000000 < n →
      n < (j+1).choose 3 + 343868 → ∃ v : Fin 5 → ℕ, ∑ i, (v i).choose 3 = n) :
    ∀ n ≤ k.choose 3 + 25000000, ∃ v : Fin 5 → ℕ, ∑ i, (v i).choose 3 = n := by
  induction k with
  | zero =>
    intro n hn
    by_cases small : n < 343868
    · exact h.1 n small
    · exact extend_band h (k := 0) (by simpa using Nat.le_of_not_gt small) hn
  | succ k ih =>
    intro n hi
    by_cases prev : n ≤ k.choose 3 + 25000000
    · exact ih (fun j hj => gaps j (by omega)) n prev
    by_cases next : (k+1).choose 3 + 343868 ≤ n
    · exact extend_band h next hi
    have step := Nat.choose_succ_succ k 2
    change (k+1).choose 3 = k.choose 2 + k.choose 3 at step
    exact gaps k (by omega) n (by by_contra! small; have := small_gap small; omega)
      (by omega) (by omega)

theorem finite_range (h : H1) {n : ℕ} (hn : n ≤ 57732361271) :
    ∃ v : Fin 5 → ℕ, ∑ i, (v i).choose 3 = n := by
  have formula (x : ℕ) : x*(x-1)/2*(x-2)/3 = x.choose 3 := by
    have t := Nat.choose_succ_right_eq x 1
    rw [Nat.choose_one_right] at t
    change x.choose 2 * 2 = x*(x-1) at t
    have v : x.choose 3 * 3 = x.choose 2 * (x-2) := Nat.choose_succ_right_eq x 2
    rw [← t, Nat.mul_div_cancel _ (by decide : 0 < 2), ← v]
    omega
  have value : Nat.choose 7023 3 = 57707361271 := by rw [← formula]
  apply through_shell h 7023 (by intros; omega)
  rw [value]
  exact hn

theorem lt_seven {x : ℕ} (h : x.choose 3 ≤ 17) : x < 7 := by
  by_contra hx
  have : Nat.choose 7 3 ≤ x.choose 3 := Nat.choose_le_choose 3 (not_lt.mp hx)
  have h35 : Nat.choose 7 3 = 35 := by decide
  omega

/-- The finite check: four values `binomial(a,3)` with `a < 7` never sum to 17. -/
theorem fin_check : ∀ a < 7, ∀ b < 7, ∀ c < 7, ∀ d < 7,
    a.choose 3 + b.choose 3 + c.choose 3 + d.choose 3 ≠ 17 := by
  decide

/-- If every natural number is a sum of `m` values `binomial(k,3)` with `m ≤ 4`, then so is 17
with exactly four of them (pad with zeros), which is impossible. -/
theorem not_enough {m : ℕ} (hm : m < 5) : ¬ OMA.S_oeis_a356037.Enough m := by
  intro h
  obtain ⟨x, hx⟩ := h 17
  have z : (0 : ℕ) < 7 := by norm_num
  have c0 : Nat.choose 0 3 = 0 := rfl
  interval_cases m
  · simp at hx
  · rw [Fin.sum_univ_one] at hx
    exact fin_check (x 0) (lt_seven (by omega)) 0 z 0 z 0 z (by rw [c0]; omega)
  · rw [Fin.sum_univ_two] at hx
    exact fin_check (x 0) (lt_seven (by omega)) (x 1) (lt_seven (by omega)) 0 z 0 z
      (by rw [c0]; omega)
  · rw [Fin.sum_univ_three] at hx
    exact fin_check (x 0) (lt_seven (by omega)) (x 1) (lt_seven (by omega))
      (x 2) (lt_seven (by omega)) 0 z (by rw [c0]; omega)
  · rw [Fin.sum_univ_four] at hx
    exact fin_check (x 0) (lt_seven (by omega)) (x 1) (lt_seven (by omega))
      (x 2) (lt_seven (by omega)) (x 3) (lt_seven (by omega)) hx

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356037.main := by
  intro band gaps
  refine ⟨?_, fun m hm => by by_contra! small; exact not_enough small hm⟩
  intro n
  have growth : ∀ j : ℕ, j ≤ (j+3).choose 3 := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      have step := Nat.choose_succ_succ (j+3) 2
      have pos := Nat.choose_pos (show 2 ≤ j+3 by omega)
      change (j+3+1).choose 3 = (j+3).choose 2 + (j+3).choose 3 at step
      change j+1 ≤ (j+3+1).choose 3
      omega
  exact through_shell band (n+3) (fun j _ => gaps j) n (by have := growth n; omega)

end OMA.R_oeis_a356037_R2
