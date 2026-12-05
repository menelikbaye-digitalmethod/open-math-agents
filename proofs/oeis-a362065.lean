import OMAStatements.S_oeis_a362065
import Mathlib

open OMA.S_oeis_a362065

def ws (l : List (List Char)) : ℕ := (l.flatten.map letterValue).sum

theorem ws_append (a b : List (List Char)) : ws (a ++ b) = ws a + ws b := by
  simp [ws, List.flatten_append]

theorem t10 : ∀ n < 10, ws (nameBelow1000 n) ≤ 74 := by decide +kernel

theorem t100 : ∀ n < 100, ws (nameBelow1000 n) ≤ 364 := by decide +kernel

theorem t1000 : ∀ n < 1000, ws (nameBelow1000 n) ≤ 654 := by decide +kernel

theorem tfin : ∀ n < 1000, 1 ≤ n → ws (nameBelow1000 n) % n = 0 →
    n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 16 ∨ n = 134 := by decide +kernel

theorem tsc : ∀ s < 22, 1 ≤ s → 73 ≤ ws [scaleWord s] ∧ ws [scaleWord s] ≤ 216 := by decide +kernel

theorem name_small (n : ℕ) (h : n < 1000) (h1 : 1 ≤ n) : name n = nameBelow1000 n := by
  rw [name, dif_pos h, if_neg (by omega)]

theorem name_big (n : ℕ) (h : ¬ n < 1000) : name n =
    name (n / 1000 ^ scaleIndex n) ++ [scaleWord (scaleIndex n)] ++
      (if n % 1000 ^ scaleIndex n = 0 then [] else name (n % 1000 ^ scaleIndex n)) := by
  rw [name, dif_neg h]

theorem ls_eq (n : ℕ) : letterSum n = ws (name n) := rfl

theorem sc_facts (n : ℕ) (h : 1000 ≤ n) :
    1 ≤ scaleIndex n ∧ scaleIndex n < 22 ∧ 1000 ^ scaleIndex n ≤ n := by
  have h1 : 1 ≤ Nat.log 1000 n := Nat.le_log_of_pow_le (by norm_num) (by rw [pow_one]; omega)
  refine ⟨by unfold scaleIndex; omega, by unfold scaleIndex; omega, ?_⟩
  exact le_trans (Nat.pow_le_pow_right (by norm_num) (min_le_right _ _))
    (Nat.pow_log_le_self 1000 (by omega))

theorem big_split (n : ℕ) (h : 1000 ≤ n) : letterSum n =
    letterSum (n / 1000 ^ scaleIndex n) + ws [scaleWord (scaleIndex n)] +
      (if n % 1000 ^ scaleIndex n = 0 then 0 else letterSum (n % 1000 ^ scaleIndex n)) := by
  rw [ls_eq, name_big n (by omega), ws_append, ws_append]
  split_ifs <;> simp [ls_eq, ws]

theorem bound : ∀ n : ℕ, 1 ≤ n → letterSum n + 216 ≤ 290 * (Nat.log 10 n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hs : n < 1000
    · rw [ls_eq, name_small n hs hn]
      by_cases h10 : n < 10
      · have := t10 n h10; omega
      by_cases h100 : n < 100
      · have := t100 n h100
        have : 1 ≤ Nat.log 10 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
        omega
      · have := t1000 n hs
        have : 2 ≤ Nat.log 10 n := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
        omega
    · obtain ⟨hs1, hs2, hsp⟩ := sc_facts n (by omega)
      rw [big_split n (by omega)]
      set s := scaleIndex n with hsdef
      have hS := (tsc s hs2 hs1).2
      have hpos : 0 < 1000 ^ s := by positivity
      set q := n / 1000 ^ s with hq
      set r := n % 1000 ^ s with hr
      have hq1 : 1 ≤ q := by rw [hq]; exact (Nat.le_div_iff_mul_le hpos).2 (by omega)
      have hqlt : q < n := by
        rw [hq]; apply Nat.div_lt_self (by omega)
        calc 1 < 1000 := by norm_num
          _ ≤ 1000 ^ s := Nat.le_self_pow (by omega) _
      have h1000 : (1000 : ℕ) ^ s = 10 ^ (3 * s) := by rw [pow_mul]; norm_num
      have hlq : Nat.log 10 q + 3 * s ≤ Nat.log 10 n := by
        apply Nat.le_log_of_pow_le (by norm_num)
        rw [pow_add, ← h1000]
        calc 10 ^ Nat.log 10 q * 1000 ^ s ≤ q * 1000 ^ s :=
              Nat.mul_le_mul_right _ (Nat.pow_log_le_self 10 (by omega))
          _ ≤ n := by rw [hq]; exact Nat.div_mul_le_self n _
      have iq := ih q hqlt hq1
      split_ifs with hr0
      · omega
      · have hrlt : r < n := by rw [hr]; exact lt_of_lt_of_le (Nat.mod_lt _ hpos) hsp
        have ir := ih r hrlt (by omega)
        have hlr : Nat.log 10 r < 3 * s := by
          apply Nat.log_lt_of_lt_pow (by omega)
          rw [← h1000, hr]; exact Nat.mod_lt _ hpos
        omega

theorem grow : ∀ l : ℕ, 3 ≤ l → 290 * (l + 1) < 10 ^ l + 216 := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    rw [pow_succ]
    have : 1000 ≤ 10 ^ l := by
      calc (1000 : ℕ) = 10 ^ 3 := by norm_num
        _ ≤ 10 ^ l := Nat.pow_le_pow_right (by norm_num) hl
    omega

theorem big_ne (n : ℕ) (h : 1000 ≤ n) : letterSum n % n ≠ 0 := by
  have hb := bound n (by omega)
  have hl : 3 ≤ Nat.log 10 n := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hg := grow _ hl
  have hp := Nat.pow_log_le_self 10 (show n ≠ 0 by omega)
  have hpos : 0 < letterSum n := by
    obtain ⟨hs1, hs2, _⟩ := sc_facts n h
    have := (tsc _ hs2 hs1).1
    rw [big_split n h]
    omega
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a362065.main := by
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h⟩
    by_cases hs : n < 1000
    · rw [ls_eq, name_small n hs h1] at h
      exact tfin n hs h1 h
    · exact absurd h (big_ne n (by omega))
  · rintro (rfl | rfl | rfl | rfl | rfl) <;>
      refine ⟨by norm_num, ?_⟩ <;> rw [ls_eq, name_small _ (by norm_num) (by norm_num)] <;> decide +kernel
