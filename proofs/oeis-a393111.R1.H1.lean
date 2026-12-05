import OMAReductions.R_oeis_a393111_R1
import Mathlib

private lemma not_pal_cert (n : ℕ) (ds : List ℕ)
    (hne : ds ≠ [])
    (hbd : ∀ d ∈ ds, d < 10)
    (hlast : ds.getLast hne ≠ 0)
    (hval : Nat.ofDigits 10 ds = n)
    (hnrev : ds.reverse ≠ ds) :
    ¬ (Nat.digits 10 n).Palindrome := by
  rw [← hval, Nat.digits_ofDigits 10 (by decide) ds hbd (fun _ => hlast), List.Palindrome.iff_reverse_eq]
  exact hnrev

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_oeis_a393111_R1.H1 := by
  intro b k hb1 hb2 hk1 hk2 hb10
  interval_cases b
  · interval_cases k
    · exact not_pal_cert (2 ^ 5) [2, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (2 ^ 6) [4, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (2 ^ 7) [8, 2, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (2 ^ 8) [6, 5, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (2 ^ 9) [2, 1, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (2 ^ 10) [4, 2, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
  · interval_cases k
    · exact not_pal_cert (3 ^ 5) [3, 4, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (3 ^ 6) [9, 2, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (3 ^ 7) [7, 8, 1, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (3 ^ 8) [1, 6, 5, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (3 ^ 9) [3, 8, 6, 9, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (3 ^ 10) [9, 4, 0, 9, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
  · interval_cases k
    · exact not_pal_cert (4 ^ 5) [4, 2, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (4 ^ 6) [6, 9, 0, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (4 ^ 7) [4, 8, 3, 6, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (4 ^ 8) [6, 3, 5, 5, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (4 ^ 9) [4, 4, 1, 2, 6, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (4 ^ 10) [6, 7, 5, 8, 4, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
  · interval_cases k
    · exact not_pal_cert (5 ^ 5) [5, 2, 1, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (5 ^ 6) [5, 2, 6, 5, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (5 ^ 7) [5, 2, 1, 8, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (5 ^ 8) [5, 2, 6, 0, 9, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (5 ^ 9) [5, 2, 1, 3, 5, 9, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (5 ^ 10) [5, 2, 6, 5, 6, 7, 9] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
  · interval_cases k
    · exact not_pal_cert (6 ^ 5) [6, 7, 7, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (6 ^ 6) [6, 5, 6, 6, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (6 ^ 7) [6, 3, 9, 9, 7, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (6 ^ 8) [6, 1, 6, 9, 7, 6, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (6 ^ 9) [6, 9, 6, 7, 7, 0, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (6 ^ 10) [6, 7, 1, 6, 6, 4, 0, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
  · interval_cases k
    · exact not_pal_cert (7 ^ 5) [7, 0, 8, 6, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (7 ^ 6) [9, 4, 6, 7, 1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (7 ^ 7) [3, 4, 5, 3, 2, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (7 ^ 8) [1, 0, 8, 4, 6, 7, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (7 ^ 9) [7, 0, 6, 3, 5, 3, 0, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (7 ^ 10) [9, 4, 2, 5, 7, 4, 2, 8, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
  · interval_cases k
    · exact not_pal_cert (8 ^ 5) [8, 6, 7, 2, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (8 ^ 6) [4, 4, 1, 2, 6, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (8 ^ 7) [2, 5, 1, 7, 9, 0, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (8 ^ 8) [6, 1, 2, 7, 7, 7, 6, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (8 ^ 9) [8, 2, 7, 7, 1, 2, 4, 3, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (8 ^ 10) [4, 2, 8, 1, 4, 7, 3, 7, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
  · interval_cases k
    · exact not_pal_cert (9 ^ 5) [9, 4, 0, 9, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (9 ^ 6) [1, 4, 4, 1, 3, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (9 ^ 7) [9, 6, 9, 2, 8, 7, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (9 ^ 8) [1, 2, 7, 6, 4, 0, 3, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (9 ^ 9) [9, 8, 4, 0, 2, 4, 7, 8, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (9 ^ 10) [1, 0, 4, 4, 8, 7, 6, 8, 4, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
  · interval_cases k
    · exact absurd rfl hb10
    · exact absurd rfl hb10
    · exact absurd rfl hb10
    · exact absurd rfl hb10
    · exact absurd rfl hb10
    · exact absurd rfl hb10
  · interval_cases k
    · exact not_pal_cert (11 ^ 5) [1, 5, 0, 1, 6, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (11 ^ 6) [1, 6, 5, 1, 7, 7, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (11 ^ 7) [1, 7, 1, 7, 8, 4, 9, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (11 ^ 8) [1, 8, 8, 8, 5, 3, 4, 1, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (11 ^ 9) [1, 9, 6, 7, 4, 9, 7, 5, 3, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (11 ^ 10) [1, 0, 6, 4, 2, 4, 7, 3, 9, 5, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
  · interval_cases k
    · exact not_pal_cert (12 ^ 5) [2, 3, 8, 8, 4, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (12 ^ 6) [4, 8, 9, 5, 8, 9, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (12 ^ 7) [8, 0, 8, 1, 3, 8, 5, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (12 ^ 8) [6, 9, 6, 1, 8, 9, 9, 2, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (12 ^ 9) [2, 5, 3, 0, 8, 7, 9, 5, 1, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (12 ^ 10) [4, 2, 2, 4, 6, 3, 7, 1, 9, 1, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
  · interval_cases k
    · exact not_pal_cert (13 ^ 5) [3, 9, 2, 1, 7, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (13 ^ 6) [9, 0, 8, 6, 2, 8, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (13 ^ 7) [7, 1, 5, 8, 4, 7, 2, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (13 ^ 8) [1, 2, 7, 0, 3, 7, 5, 1, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (13 ^ 9) [3, 7, 3, 9, 9, 4, 4, 0, 6, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (13 ^ 10) [9, 4, 8, 1, 9, 4, 8, 5, 8, 7, 3, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
  · interval_cases k
    · exact not_pal_cert (14 ^ 5) [4, 2, 8, 7, 3, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (14 ^ 6) [6, 3, 5, 9, 2, 5, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (14 ^ 7) [4, 0, 5, 3, 1, 4, 5, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (14 ^ 8) [6, 5, 0, 9, 8, 7, 5, 7, 4, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (14 ^ 9) [4, 8, 7, 6, 4, 0, 1, 6, 6, 0, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (14 ^ 10) [6, 7, 9, 4, 5, 6, 4, 5, 2, 9, 8, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
  · interval_cases k
    · exact not_pal_cert (15 ^ 5) [5, 7, 3, 9, 5, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (15 ^ 6) [5, 2, 6, 0, 9, 3, 1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (15 ^ 7) [5, 7, 3, 9, 5, 8, 0, 7, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (15 ^ 8) [5, 2, 6, 0, 9, 8, 2, 6, 5, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (15 ^ 9) [5, 7, 3, 9, 5, 3, 3, 4, 4, 8, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (15 ^ 10) [5, 2, 6, 0, 9, 3, 0, 5, 6, 6, 7, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
  · interval_cases k
    · exact not_pal_cert (16 ^ 5) [6, 7, 5, 8, 4, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (16 ^ 6) [6, 1, 2, 7, 7, 7, 6, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (16 ^ 7) [6, 5, 4, 5, 3, 4, 8, 6, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (16 ^ 8) [6, 9, 2, 7, 6, 9, 4, 9, 2, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (16 ^ 9) [6, 3, 7, 6, 7, 4, 9, 1, 7, 8, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (16 ^ 10) [6, 7, 7, 7, 2, 6, 1, 1, 5, 9, 9, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
  · interval_cases k
    · exact not_pal_cert (17 ^ 5) [7, 5, 8, 9, 1, 4, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (17 ^ 6) [9, 6, 5, 7, 3, 1, 4, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (17 ^ 7) [3, 7, 6, 8, 3, 3, 0, 1, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (17 ^ 8) [1, 4, 4, 7, 5, 7, 5, 7, 9, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (17 ^ 9) [7, 9, 4, 6, 7, 8, 7, 8, 5, 8, 1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (17 ^ 10) [9, 4, 4, 0, 0, 9, 3, 9, 9, 5, 1, 0, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
  · interval_cases k
    · exact not_pal_cert (18 ^ 5) [8, 6, 5, 9, 8, 8, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (18 ^ 6) [4, 2, 2, 2, 1, 0, 4, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (18 ^ 7) [2, 3, 0, 0, 2, 2, 2, 1, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (18 ^ 8) [6, 7, 5, 0, 6, 9, 9, 1, 0, 1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (18 ^ 9) [8, 6, 3, 0, 9, 2, 9, 5, 3, 8, 9, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (18 ^ 10) [4, 2, 6, 6, 2, 2, 7, 6, 4, 0, 7, 5, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
  · interval_cases k
    · exact not_pal_cert (19 ^ 5) [9, 9, 0, 6, 7, 4, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (19 ^ 6) [1, 8, 8, 5, 4, 0, 7, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (19 ^ 7) [9, 3, 7, 1, 7, 8, 3, 9, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (19 ^ 8) [1, 4, 0, 3, 6, 5, 3, 8, 9, 6, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (19 ^ 9) [9, 7, 7, 7, 9, 6, 7, 8, 6, 2, 2, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
    · exact not_pal_cert (19 ^ 10) [1, 0, 8, 7, 5, 2, 6, 6, 0, 1, 3, 1, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide)
  · interval_cases k
    · exact absurd rfl hb10
    · exact absurd rfl hb10
    · exact absurd rfl hb10
    · exact absurd rfl hb10
    · exact absurd rfl hb10
    · exact absurd rfl hb10
