import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2

/-!
For the clean single-repeated-prime-5 case, the exponent of 2 is at most 19
when the exponent of 5 is at least 10 and is 2 modulo 4. The proof gives
explicit rational weights for prime chains and a bound for all remaining
leaves. The two hypotheses retain the odd and divisible-by-4 cases.

Credit: @7fff-zip. The chain framework is imported from the parent reductions.
-/

namespace OMA.CleanFive

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (B_nonneg one_add_le_B master_gen mersenne_bound zleaf_form zleaf_bound fiber_bound facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5 step_ge)

theorem beta_bounds {q : ℕ} (hq : 2 ≤ q) :
    1 + 1 / (q : ℚ) ≤ (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) q ∧ (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
  by_cases h3 : q = 3
  · subst q; norm_num
  by_cases h7 : q = 7
  · subst q; norm_num
  by_cases h13 : q = 13
  · subst q; norm_num
  by_cases h19 : q = 19
  · subst q; norm_num
  by_cases h31 : q = 31
  · subst q; norm_num
  by_cases h37 : q = 37
  · subst q; norm_num
  by_cases h61 : q = 61
  · subst q; norm_num
  by_cases h73 : q = 73
  · subst q; norm_num
  by_cases h79 : q = 79
  · subst q; norm_num
  by_cases h127 : q = 127
  · subst q; norm_num
  by_cases h157 : q = 157
  · subst q; norm_num
  by_cases h313 : q = 313
  · subst q; norm_num
  simp only [if_neg h3, if_neg h7, if_neg h13, if_neg h19, if_neg h31, if_neg h37, if_neg h61, if_neg h73, if_neg h79, if_neg h127, if_neg h157, if_neg h313]
  exact ⟨one_add_le_B hq, le_rfl⟩

theorem beta_pos {q : ℕ} (hq : 2 ≤ q) : 0 < (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) q := by
  exact lt_of_lt_of_le (by positivity) (beta_bounds hq).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem supplier73 : ∀ i : Fin 1459, (i : ℕ).Prime → 73 ∣ (i : ℕ) + 1 →
    3 ∣ (i : ℕ) + 1 ∨ 7 ∣ (i : ℕ) + 1 := by
  intro i hp hd
  obtain ⟨k, hk⟩ := hd
  have hi := i.isLt
  have hk' : k ≤ 19 := by omega
  interval_cases k <;> norm_num at hk
  all_goals try omega
  all_goals
    have h : (i : ℕ) = _ := Nat.eq_sub_of_add_eq hk
    norm_num [h] at hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem supplier127 : ∀ i : Fin 2539, (i : ℕ).Prime → 127 ∣ (i : ℕ) + 1 →
    3 ∣ (i : ℕ) + 1 ∨ 7 ∣ (i : ℕ) + 1 := by
  intro i hp hd
  obtain ⟨k, hk⟩ := hd
  have hi := i.isLt
  have hk' : k ≤ 19 := by omega
  interval_cases k <;> norm_num at hk
  all_goals try omega
  all_goals
    have h : (i : ℕ) = _ := Nat.eq_sub_of_add_eq hk
    norm_num [h] at hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem supplier61 : ∀ i : Fin 487, (i : ℕ).Prime → 61 ∣ (i : ℕ) + 1 →
    3 ∣ (i : ℕ) + 1 := by
  intro i hp hd
  obtain ⟨k, hk⟩ := hd
  have hi := i.isLt
  have hk' : k ≤ 7 := by omega
  interval_cases k <;> norm_num at hk
  all_goals try omega
  all_goals
    have h : (i : ℕ) = _ := Nat.eq_sub_of_add_eq hk
    norm_num [h] at hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem supplier313 : ∀ i : Fin 2503, (i : ℕ).Prime → 313 ∣ (i : ℕ) + 1 →
    3 ∣ (i : ℕ) + 1 := by
  intro i hp hd
  obtain ⟨k, hk⟩ := hd
  have hi := i.isLt
  have hk' : k ≤ 7 := by omega
  interval_cases k <;> norm_num at hk
  all_goals try omega
  all_goals
    have h : (i : ℕ) = _ := Nat.eq_sub_of_add_eq hk
    norm_num [h] at hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem beta_step {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (clean : ∀ p ∈ P, ¬ 3 ∣ p + 1)
    (no13 : ∀ p ∈ P, ¬ 13 ∣ p + 1)
    (only13 : ∀ p ∈ P, 7 ∣ p + 1 → p = 13)
    (p : ℕ) (hmem : p ∈ P) (q : ℕ) (hq : q ∈ P) (hd : q ∣ p + 1)
    (hmin : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ p + 1 → q ≤ c)
    (hdiff : (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) q ≠ ((q : ℚ) + 1) / ((q : ℚ) - 1)) :
    (1 + 1 / (q : ℚ)) * (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) p ≤ (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) q := by
  have hb := (beta_bounds (hp p hmem).1.two_le).2
  by_cases q3 : q = 3
  · subst q; exact (clean p hmem hd).elim
  by_cases q7 : q = 7
  · subst q
    have h := only13 p hmem hd
    subst p
    norm_num
  by_cases q13 : q = 13
  · subst q; exact (no13 p hmem hd).elim
  by_cases q19 : q = 19
  · subst q
    by_cases h37 : p = 37
    · subst p; norm_num
    have hl : 49 ≤ p := by
      by_contra! hlt
      have trial : ∀ i : Fin 49, (i : ℕ).Prime → 19 ∣ (i : ℕ) + 1 → (i : ℕ) = 37 := by
        intro i hprime hdiv
        obtain ⟨k, hk⟩ := hdiv
        have hi := i.isLt
        have hk' : k ≤ 2 := by omega
        interval_cases k <;> norm_num at hk
        all_goals try omega
        all_goals
          have h : (i : ℕ) = _ := Nat.eq_sub_of_add_eq hk
          norm_num [h] at hprime
      exact h37 (trial ⟨p, hlt⟩ (hp p hmem).1 hd)
    apply step_ge (by decide) hl hb
    norm_num
  by_cases q31 : q = 31
  · subst q
    by_cases h61 : p = 61
    · subst p; norm_num
    have hl : 99 ≤ p := by
      by_contra! hlt
      have trial : ∀ i : Fin 99, (i : ℕ).Prime → 31 ∣ (i : ℕ) + 1 → (i : ℕ) = 61 := by
        intro i hprime hdiv
        obtain ⟨k, hk⟩ := hdiv
        have hi := i.isLt
        have hk' : k ≤ 3 := by omega
        interval_cases k <;> norm_num at hk
        all_goals try omega
        all_goals
          have h : (i : ℕ) = _ := Nat.eq_sub_of_add_eq hk
          norm_num [h] at hprime
      exact h61 (trial ⟨p, hlt⟩ (hp p hmem).1 hd)
    apply step_ge (by decide) hl hb
    norm_num
  by_cases q37 : q = 37
  · subst q
    by_cases h73 : p = 73
    · subst p; norm_num
    have hl : 134 ≤ p := by
      by_contra! hlt
      have trial : ∀ i : Fin 134, (i : ℕ).Prime → 37 ∣ (i : ℕ) + 1 → (i : ℕ) = 73 := by
        intro i hprime hdiv
        obtain ⟨k, hk⟩ := hdiv
        have hi := i.isLt
        have hk' : k ≤ 3 := by omega
        interval_cases k <;> norm_num at hk
        all_goals try omega
        all_goals
          have h : (i : ℕ) = _ := Nat.eq_sub_of_add_eq hk
          norm_num [h] at hprime
      exact h73 (trial ⟨p, hlt⟩ (hp p hmem).1 hd)
    apply step_ge (by decide) hl hb
    norm_num
  by_cases q61 : q = 61
  · subst q
    have hl : 487 ≤ p := by
      by_contra! hlt
      exact clean p hmem (supplier61 ⟨p, hlt⟩ (hp p hmem).1 hd)
    apply step_ge (by decide) hl hb
    norm_num
  by_cases q73 : q = 73
  · subst q
    have hl : 1459 ≤ p := by
      by_contra! hlt
      rcases supplier73 ⟨p, hlt⟩ (hp p hmem).1 hd with h | h
      · exact clean p hmem h
      · have := hmin 7 (by decide) (by decide) (by decide) h; omega
    apply step_ge (by decide) hl hb
    norm_num
  by_cases q79 : q = 79
  · subst q
    by_cases h157 : p = 157
    · subst p; norm_num
    have hl : 194 ≤ p := by
      by_contra! hlt
      have trial : ∀ i : Fin 194, (i : ℕ).Prime → 79 ∣ (i : ℕ) + 1 → (i : ℕ) = 157 := by
        intro i hprime hdiv
        obtain ⟨k, hk⟩ := hdiv
        have hi := i.isLt
        have hk' : k ≤ 2 := by omega
        interval_cases k <;> norm_num at hk
        all_goals try omega
        all_goals
          have h : (i : ℕ) = _ := Nat.eq_sub_of_add_eq hk
          norm_num [h] at hprime
      exact h157 (trial ⟨p, hlt⟩ (hp p hmem).1 hd)
    apply step_ge (by decide) hl hb
    norm_num
  by_cases q127 : q = 127
  · subst q
    have hl : 2539 ≤ p := by
      by_contra! hlt
      rcases supplier127 ⟨p, hlt⟩ (hp p hmem).1 hd with h | h
      · exact clean p hmem h
      · have := hmin 7 (by decide) (by decide) (by decide) h; omega
    apply step_ge (by decide) hl hb
    norm_num
  by_cases q157 : q = 157
  · subst q
    by_cases h313 : p = 313
    · subst p; norm_num
    have hl : 502 ≤ p := by
      by_contra! hlt
      have trial : ∀ i : Fin 502, (i : ℕ).Prime → 157 ∣ (i : ℕ) + 1 → (i : ℕ) = 313 := by
        intro i hprime hdiv
        obtain ⟨k, hk⟩ := hdiv
        have hi := i.isLt
        have hk' : k ≤ 3 := by omega
        interval_cases k <;> norm_num at hk
        all_goals try omega
        all_goals
          have h : (i : ℕ) = _ := Nat.eq_sub_of_add_eq hk
          norm_num [h] at hprime
      exact h313 (trial ⟨p, hlt⟩ (hp p hmem).1 hd)
    apply step_ge (by decide) hl hb
    norm_num
  by_cases q313 : q = 313
  · subst q
    have hl : 2503 ≤ p := by
      by_contra! hlt
      exact clean p hmem (supplier313 ⟨p, hlt⟩ (hp p hmem).1 hd)
    apply step_ge (by decide) hl hb
    norm_num
  exact (hdiff (by simp [q3, q7, q13, q19, q31, q37, q61, q73, q79, q127, q157, q313])).elim

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem small_leaf_primes {q k j : ℕ} (hp : q.Prime) (hk : 1 ≤ k) (hk' : k ≤ 10)
    (hj : 1 ≤ j) (hj' : j ≤ 4) (he : q + 1 = 2 ^ k * 5 ^ j) :
    q ∈ ({19, 79, 199, 499, 1249, 1279, 1999, 4999, 5119, 12799, 79999} : Finset ℕ) := by
  interval_cases j <;> interval_cases k <;> norm_num at he <;>
    obtain rfl : q = _ := Nat.eq_sub_of_add_eq he <;> first | decide | norm_num at hp

set_option maxHeartbeats 8000000 in
theorem five_leaves {L : Finset ℕ} (hprime : ∀ q ∈ L, q.Prime)
    (hform : ∀ q ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 5 ^ j) :
    ∏ q ∈ L, (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) q ≤ 11463 / 10000 := by
  classical
  let S : Finset ℕ := {19, 79, 199, 499, 1249, 1279, 1999, 4999, 5119, 12799, 79999}
  choose! K J hKJ using hform
  have nonneg (Q : Finset ℕ) (hQ : Q ⊆ L) : 0 ≤ ∏ q ∈ Q, (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) q :=
    Finset.prod_nonneg fun q hq => (beta_pos (hprime q (hQ hq)).two_le).le
  have nonnegB (Q : Finset ℕ) (hQ : Q ⊆ L) :
      0 ≤ ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_nonneg fun q hq => B_nonneg (hprime q (hQ hq)).one_lt.le
  have boundB (Q : Finset ℕ) (hQ : Q ⊆ L) :
      ∏ q ∈ Q, (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) q ≤ ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_le_prod (fun q hq => (beta_pos (hprime q (hQ hq)).two_le).le)
      (fun q hq => (beta_bounds (hprime q (hQ hq)).two_le).2)
  have hsmall : ∏ q ∈ L.filter (· ∈ S), (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) q ≤ ∏ q ∈ S, (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) q := by
    apply Finset.prod_le_prod_of_subset_of_one_le (fun q hq => (Finset.mem_filter.mp hq).2)
    · exact fun q hq => (beta_pos (hprime q (Finset.mem_filter.mp hq).1).two_le).le
    · intro q hq _
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num
  let T := L.filter (· ∉ S)
  have hT : T ⊆ L := Finset.filter_subset _ _
  let U := T.filter (fun q => J q ≤ 4)
  have hU : U ⊆ T := Finset.filter_subset _ _
  have hlarge : ∏ q ∈ T.filter (fun q => ¬ J q ≤ 4), (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) q ≤ (3125 : ℚ) / 3122 := by
    have h := zleaf_bound (z := 5) (by decide) 5 (by decide)
      (T.filter (fun q => ¬ J q ≤ 4)) (fun q hq => by
        obtain ⟨hqT, hj⟩ := Finset.mem_filter.mp hq
        exact ⟨K q, J q, (hKJ q (hT hqT)).1, by omega, (hKJ q (hT hqT)).2.2⟩)
    exact (boundB _ ((Finset.filter_subset _ _).trans hT)).trans (h.trans (by norm_num))
  let F : Finset ℕ := {1, 2, 3, 4}
  have hmap : ∀ q ∈ U, J q ∈ F := by
    intro q hq
    have hj := (hKJ q (hT (hU hq))).2.1
    have hj' := (Finset.mem_filter.mp hq).2
    simp only [F, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hfiber (j : ℕ) (hj : j ∈ F) :
      ∏ q ∈ U.filter (fun q => J q = j), (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) q ≤
        ((1024 * 5 ^ j : ℕ) : ℚ) / (((1024 * 5 ^ j : ℕ) : ℚ) - 2) := by
    apply (boundB _ ((Finset.filter_subset _ _).trans (hU.trans hT))).trans
    apply fiber_bound (by have := Nat.one_le_pow j 5 (by decide); omega)
    intro q hq
    obtain ⟨hqU, hJ⟩ := Finset.mem_filter.mp hq
    obtain ⟨hk, hjpos, he⟩ := hKJ q (hT (hU hqU))
    have hkh : 10 < K q := by
      by_contra! hkle
      exact (Finset.mem_filter.mp (hU hqU)).2
        (small_leaf_primes (hprime q (hT (hU hqU))) hk hkle hjpos
          (Finset.mem_filter.mp hqU).2 he)
    refine ⟨K q - 10, by omega, ?_⟩
    have hsplit : K q = (K q - 10) + 10 := by omega
    calc q + 1 = 2 ^ K q * 5 ^ j := hJ ▸ he
      _ = 2 ^ (K q - 10) * (1024 * 5 ^ j) := by
        conv_lhs => rw [hsplit, pow_add]
        ring
  have hmiddle : ∏ q ∈ U, (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) q ≤
      ∏ j ∈ F, ((1024 * 5 ^ j : ℕ) : ℚ) / (((1024 * 5 ^ j : ℕ) : ℚ) - 2) := by
    rw [← Finset.prod_fiberwise_of_maps_to hmap]
    exact Finset.prod_le_prod
      (fun j _ => nonneg _ ((Finset.filter_subset _ _).trans (hU.trans hT))) hfiber
  have hTprod := mul_le_mul hmiddle hlarge
    (nonneg _ ((Finset.filter_subset _ _).trans hT)) (by norm_num [F, Finset.prod_insert])
  rw [show (∏ q ∈ U, (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) q) * ∏ q ∈ T.filter (fun q => ¬ J q ≤ 4), (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) q =
      ∏ q ∈ T, (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) q from Finset.prod_filter_mul_prod_filter_not T _ (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ))] at hTprod
  have h := mul_le_mul hsmall hTprod (nonneg T hT)
    (by norm_num [S, Finset.prod_insert])
  rw [show (∏ q ∈ L.filter (· ∈ S), (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) q) * ∏ q ∈ T, (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) q = ∏ q ∈ L, (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) q from
    Finset.prod_filter_mul_prod_filter_not L _ (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ))] at h
  exact h.trans (by norm_num [S, F, Finset.prod_insert])

theorem thirteen_dvd {e : ℕ} (he : e % 4 = 2) : 13 ∣ 1 + 5 ^ e := by
  have heq : e = 4 * (e / 4) + 2 := by omega
  apply Nat.dvd_of_mod_eq_zero
  rw [heq, pow_add, pow_mul]
  norm_num [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]

set_option maxHeartbeats 8000000 in
theorem clean_impossible {a e : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p)
    (clean : ∀ p ∈ P, ¬ 3 ∣ p + 1)
    (ha : 20 ≤ a) (he : 10 ≤ e) (he4 : e % 4 = 2) : False := by
  classical
  obtain ⟨_, _, unique, _, _, _, sourceFiveMem, sourceFive⟩ := facts hp (hK5 e) balance
  have h13 : 13 ∈ P := sourceFiveMem 13 (by decide) (by decide) (by decide) (thirteen_dvd he4)
  have no13 : ∀ p ∈ P, ¬ 13 ∣ p + 1 :=
    sourceFive 13 (by decide) (by decide) (by decide) (thirteen_dvd he4)
  have only13 : ∀ p ∈ P, 7 ∣ p + 1 → p = 13 := by
    intro p hmem hd
    exact unique 7 (by decide) (by decide) (by decide) p hmem 13 h13 hd (by decide)
  obtain ⟨L, hLP, hleaf, hbalance⟩ := master_gen hp (hK5 e) (by positivity) balance (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ))
    (fun q hq => beta_bounds (hp q hq).1.two_le) (beta_step hp clean no13 only13)
  let M := L.filter (fun q => ∃ k, q + 1 = 2 ^ k)
  let Z := L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k)
  have hm := mersenne_bound (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) M
    (fun q hq => (hp q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => (Finset.mem_filter.mp hq).2)
    (fun q hq => ⟨beta_pos (hp q (hLP (Finset.mem_filter.mp hq).1)).1.two_le,
      (beta_bounds (hp q (hLP (Finset.mem_filter.mp hq).1)).1.two_le).2⟩)
    (by norm_num )
  have hz : ∏ q ∈ Z, (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) q ≤ 11463 / 10000 := by
    apply five_leaves (fun q hq => (hp q (hLP (Finset.mem_filter.mp hq).1)).1)
    intro q hq
    obtain ⟨hqL, hn⟩ := Finset.mem_filter.mp hq
    exact zleaf_form Nat.prime_five (by decide) (hp q (hLP hqL)).1
      (hp q (hLP hqL)).2 (hleaf q hqL) hn
  have hleaves := mul_le_mul hm hz
    (Finset.prod_nonneg (s := Z) fun q hq =>
      (beta_pos (hp q (hLP (Finset.mem_filter.mp hq).1)).1.two_le).le)
    (by norm_num )
  rw [show (∏ q ∈ M, (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) q) * ∏ q ∈ Z, (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) q = ∏ q ∈ L, (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ)) q from
    Finset.prod_filter_mul_prod_filter_not L _ (fun (q : ℕ) => (if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
  else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
  else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
  else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
  else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
  else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1) : ℚ))] at hleaves
  have htwo : 1 + 1 / (2 : ℚ) ^ a ≤ 1048577 / 1048576 := by
    have hpow : (2 : ℚ) ^ 20 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
    have hi : 1 / (2 : ℚ) ^ a ≤ 1 / 1048576 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      norm_num at hpow ⊢
      linarith
    linarith
  have hfive : ((1 + 5 ^ e : ℕ) : ℚ) / ((5 ^ e : ℕ) : ℚ) ≤ 9765626 / 9765625 := by
    have hpow : (5 : ℚ) ^ 10 ≤ 5 ^ e := pow_le_pow_right₀ (by norm_num) he
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    norm_num at hpow
    linarith
  have coeff := mul_le_mul htwo hfive (by positivity) (by norm_num)
  have total := hbalance.trans (mul_le_mul coeff hleaves
    (Finset.prod_nonneg fun q hq => (beta_pos (hp q (hLP hq)).1.two_le).le)
    (by norm_num))
  norm_num  at total

theorem exponent_two_mod_four_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrepeat : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : 10 ≤ n.factorization 5) (he4 : n.factorization 5 % 4 = 2)
    (clean : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 5 → ¬ 3 ∣ p + 1) :
    padicValNat 2 n ≤ 19 := by
  by_contra! ha
  obtain ⟨hp, _, balance⟩ := setup hn hrepeat
  apply clean_impossible hp balance ?_ (by omega) he he4
  intro p hmem
  obtain ⟨hmem, h5⟩ := Finset.mem_filter.mp hmem
  obtain ⟨h2, hmem⟩ := Finset.mem_erase.mp hmem
  exact clean p hmem h2 (by simpa using h5)

end OMA.CleanFive

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (Odd (n.factorization 5) → n.factorization 5 % 6 = 1) →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → padicValNat 2 n % 6 ≠ 5 →
    padicValNat 2 n % 10 ≠ 5 → padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (Odd (padicValNat 2 n) ∨ Odd (n.factorization 5)) →
    ({3, 7, 13, 19, 31} : Finset ℕ) ⊆ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1) →
    Odd (n.factorization 5) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (Odd (n.factorization 5) → n.factorization 5 % 6 = 1) →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → padicValNat 2 n % 6 ≠ 5 →
    padicValNat 2 n % 10 ≠ 5 → padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (Odd (padicValNat 2 n) ∨ Odd (n.factorization 5)) →
    ({3, 7, 13, 19, 31} : Finset ℕ) ⊆ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1) →
    4 ∣ n.factorization 5 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 19 (max A B), ?_⟩
  intro n hn hrepeat he hodd hfilter h6 h6' h10 h14 hfermat ho core clean
  by_cases hbOdd : Odd (n.factorization 5)
  · have h := hA n hn hrepeat he hodd hfilter h6 h6' h10 h14 hfermat ho core clean hbOdd
    omega
  by_cases he4 : n.factorization 5 % 4 = 2
  · have h := OMA.CleanFive.exponent_two_mod_four_bound hn hrepeat (by omega) he4 clean
    omega
  have heven : Even (n.factorization 5) := Nat.not_odd_iff_even.mp hbOdd
  have hmod2 : n.factorization 5 % 2 = 0 := Nat.even_iff.mp heven
  have hd4 : 4 ∣ n.factorization 5 := Nat.dvd_of_mod_eq_zero (by omega)
  have h := hB n hn hrepeat he hodd hfilter h6 h6' h10 h14 hfermat ho core clean hd4
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1
