import OMAStatements.S_oeis_a086398
import Mathlib

/-!
# A086398: `-1 < n (1 + √3) - a(n) < 4`

Every term is odd, so the defining rule says `a(n+1) - a(n) = 4` if `n` is a term and `2`
otherwise: the terms are the positions of `1` in the fixed point of `1 ↦ 1000, 0 ↦ 10`. Counting
terms gives `a(n) = 2n - 1 + 2K`, where `K` is the number of terms `≤ n - 1` (`count_eq`).
Writing `n - 1 = a(K) + t`, the error `e(n) = n (1 + √3) - a(n)` satisfies
`e(n) = 1 + (√3 - 1)(1 + t) - (√3 - 1) e(K)`, with `t ≤ 3` if `K` is a term and `t ≤ 1` otherwise.
By strong induction `e(n) ∈ [2 - √3, 2 + √3]` when `n` is a term and `e(n) ∈ [-1, 3]` otherwise
(`inv`). Finally `e(n) ≠ -1`, since `√3` is irrational.
-/

namespace OMA.P086398

open OMA.S_oeis_a086398

lemma a_one : a 1 = 1 := by rw [a]

lemma a_succ (n : ℕ) : a (n + 2) =
    if ¬ (∃ k : Fin (n + 1), a (k.val + 1) = n + 2) ∧ (∃ k : Fin (n + 1), a (k.val + 1) = n + 1)
    then a (n + 1) + 4 else a (n + 1) + 2 := by
  rw [a]

lemma step (n : ℕ) : a (n + 2) = a (n + 1) + 2 ∨ a (n + 2) = a (n + 1) + 4 := by
  rw [a_succ]; split_ifs <;> simp

lemma odd_a (n : ℕ) : a (n + 1) % 2 = 1 := by
  induction n with
  | zero => simp [a_one]
  | succ n ih => show a (n + 2) % 2 = 1; rcases step n with h | h <;> omega

lemma ge_a (n : ℕ) : 2 * n + 1 ≤ a (n + 1) := by
  induction n with
  | zero => simp [a_one]
  | succ n ih => show 2 * (n + 1) + 1 ≤ a (n + 2); rcases step n with h | h <;> omega

lemma mono : StrictMono fun n => a (n + 1) :=
  strictMono_nat_of_lt_succ fun n => by rcases step n with h | h <;> simp only [h] <;> omega

/-- `m` is a term of the sequence. -/
def S (m : ℕ) : Prop := ∃ k, a (k + 1) = m

lemma S_one : S 1 := ⟨0, a_one⟩

open Classical in
lemma rec_a (n : ℕ) : a (n + 2) = a (n + 1) + if S (n + 1) then 4 else 2 := by
  rw [a_succ]
  by_cases h : S (n + 1)
  · obtain ⟨k, hk⟩ := h
    have hkn : k < n + 1 := by have := ge_a k; omega
    have h1 : ¬ ∃ j : Fin (n + 1), a (j.val + 1) = n + 2 := by
      rintro ⟨j, hj⟩; have := odd_a j; have := odd_a k; omega
    rw [if_pos ⟨h1, ⟨k, hkn⟩, hk⟩, if_pos (show S (n + 1) from ⟨k, hk⟩)]
  · rw [if_neg (fun h' => h (show S (n + 1) from ⟨_, h'.2.choose_spec⟩)), if_neg h]

lemma not_S {j m : ℕ} (h1 : a (j + 1) < m) (h2 : m < a (j + 2)) : ¬ S m := by
  rintro ⟨i, rfl⟩
  have := mono.lt_iff_lt.1 h1
  have := mono.lt_iff_lt.1 h2
  omega

/-- The counting identity: if `a (j+1) ≤ m+1 < a (j+2)` then `a (m+2) = 2m + 2j + 5`. -/
lemma count_eq (m : ℕ) : ∀ j, a (j + 1) ≤ m + 1 → m + 1 < a (j + 2) → a (m + 2) = 2 * m + 2 * j + 5 := by
  induction m with
  | zero =>
    intro j h1 _
    have := ge_a j
    obtain rfl : j = 0 := by omega
    rw [rec_a, if_pos S_one, a_one]
  | succ m ih =>
    intro j h1 h2
    rw [rec_a]
    rcases Nat.lt_or_ge (a (j + 1)) (m + 2) with h | h
    · rw [if_neg (not_S (by omega) h2), ih j (by omega) (by omega)]; ring
    · have hj : a (j + 1) = m + 2 := by omega
      rw [if_pos (show S (m + 2) from ⟨j, hj⟩)]
      obtain _ | j := j
      · rw [a_one] at hj; omega
      · have hlt : a (j + 1) < a (j + 1 + 1) := mono (Nat.lt_succ_self j)
        have h22 : a (j + 2) = a (j + 1 + 1) := rfl
        rw [ih j (by omega) (by omega)]; ring

lemma exists_j (m : ℕ) : ∃ j, j ≤ m ∧ a (j + 1) ≤ m + 1 ∧ m + 1 < a (j + 2) := by
  classical
  have hex : ∃ i, m + 1 < a (i + 1) := ⟨m + 1, by have := ge_a (m + 1); omega⟩
  have h0 : Nat.find hex ≠ 0 := by
    intro h; have := Nat.find_spec hex; rw [h, a_one] at this; omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hlt : ¬ m + 1 < a (j + 1) := Nat.find_min hex (by omega)
  have hsp := Nat.find_spec hex
  rw [hj] at hsp
  have := ge_a j
  exact ⟨j, by omega, by omega, hsp⟩

/-- The error term. -/
noncomputable def e (n : ℕ) : ℝ := (n : ℝ) * (1 + Real.sqrt 3) - (a n : ℝ)

lemma inv (N : ℕ) (hN : 1 ≤ N) :
    (S N → 2 - Real.sqrt 3 ≤ e N ∧ e N ≤ 2 + Real.sqrt 3) ∧
    (¬ S N → -1 ≤ e N ∧ e N ≤ 3) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  obtain _ | _ | m := N
  · omega
  · refine ⟨fun _ => ?_, fun h => absurd S_one h⟩
    have h1 : e 1 = Real.sqrt 3 := by simp [e, a_one]
    rw [h1]; constructor <;> linarith
  · obtain ⟨j, hjm, h1, h2⟩ := exists_j m
    have hc := count_eq m j h1 h2
    have hr := rec_a j
    obtain ⟨ih1, ih0⟩ := ih (j + 1) (by omega) (by omega)
    obtain ⟨t, ht⟩ : ∃ t, m + 1 = a (j + 1) + t := ⟨m + 1 - a (j + 1), by omega⟩
    have key : e (m + 2) = 1 + (Real.sqrt 3 - 1) * (1 + t) - (Real.sqrt 3 - 1) * e (j + 1) := by
      have hc' : (a (m + 2) : ℝ) = 2 * m + 2 * j + 5 := by exact_mod_cast hc
      have ht' : (m : ℝ) + 1 = a (j + 1) + t := by exact_mod_cast ht
      simp only [e, hc']; push_cast; linear_combination ((j : ℝ) + 1) * hs + (Real.sqrt 3 - 1) * ht'
    by_cases hS : S (j + 1)
    · obtain ⟨u1, u2⟩ := ih1 hS
      rw [if_pos hS] at hr
      have ht3 : t ≤ 3 := by omega
      rcases Nat.lt_or_ge t 3 with htl | htl
      · have hnS : ¬ S (m + 2) := not_S (j := j) (by omega) (by omega)
        refine ⟨fun h => absurd h hnS, fun _ => ?_⟩
        have tr : (t : ℝ) ≤ 2 := by exact_mod_cast (by omega : t ≤ 2)
        have t0 : (0 : ℝ) ≤ t := t.cast_nonneg
        rw [key]
        constructor
        · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 3 - 1) (by linarith : 0 ≤ 2 + Real.sqrt 3 - e (j + 1)),
            mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 3 - 1) t0]
        · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 3 - 1) (by linarith : 0 ≤ e (j + 1) - (2 - Real.sqrt 3)),
            mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 3 - 1) (by linarith : (0 : ℝ) ≤ 2 - t)]
      · have hS' : S (m + 2) := show ∃ k, _ from ⟨j + 1, by rw [show j + 1 + 1 = j + 2 from rfl]; omega⟩
        refine ⟨fun _ => ?_, fun h => absurd hS' h⟩
        have t3 : (t : ℝ) = 3 := by exact_mod_cast (by omega : t = 3)
        rw [key, t3]
        constructor
        · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 3 - 1) (by linarith : 0 ≤ 2 + Real.sqrt 3 - e (j + 1))]
        · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 3 - 1) (by linarith : 0 ≤ e (j + 1) - (2 - Real.sqrt 3))]
    · obtain ⟨u1, u2⟩ := ih0 hS
      rw [if_neg hS] at hr
      rcases Nat.lt_or_ge t 1 with htl | htl
      · have hnS : ¬ S (m + 2) := not_S (j := j) (by omega) (by omega)
        refine ⟨fun h => absurd h hnS, fun _ => ?_⟩
        have t0 : (t : ℝ) = 0 := by exact_mod_cast (by omega : t = 0)
        rw [key, t0]
        constructor
        · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 3 - 1) (by linarith : 0 ≤ 3 - e (j + 1))]
        · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 3 - 1) (by linarith : 0 ≤ e (j + 1) + 1)]
      · have hS' : S (m + 2) := show ∃ k, _ from ⟨j + 1, by rw [show j + 1 + 1 = j + 2 from rfl]; omega⟩
        refine ⟨fun _ => ?_, fun h => absurd hS' h⟩
        have t1 : (t : ℝ) = 1 := by exact_mod_cast (by omega : t = 1)
        rw [key, t1]
        constructor
        · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 3 - 1) (by linarith : 0 ≤ 3 - e (j + 1))]
        · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 3 - 1) (by linarith : 0 ≤ e (j + 1) + 1)]

end OMA.P086398

open OMA.P086398 in
theorem OMA.solution : type_of% @OMA.S_oeis_a086398.main := by
  intro n hn
  have hs2 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hne : e n ≠ -1 := by
    intro h
    have hirr : Irrational (Real.sqrt 3 * n) := by
      have := (Nat.prime_three.irrational_sqrt).mul_natCast (m := n) (by omega)
      simpa using this
    apply hirr.ne_int ((OMA.S_oeis_a086398.a n : ℤ) - n - 1)
    simp only [e] at h; push_cast; linarith
  obtain ⟨h1, h0⟩ := inv n hn
  by_cases hS : S n
  · obtain ⟨u1, u2⟩ := h1 hS
    simp only [e] at u1 u2 hne
    constructor <;> [skip; linarith]
    have := Real.sqrt_nonneg 3; nlinarith
  · obtain ⟨u1, u2⟩ := h0 hS
    simp only [e] at u1 u2 hne
    exact ⟨lt_of_le_of_ne u1 (Ne.symm hne), by linarith⟩
