import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R1_H1_R1

-- A uniform 2-adic bound for the single repeated odd prime 13.
-- The path weights below sharpen the bounds for small simple-prime parents.
namespace OMA.CoreThirteen

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (step_ge facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_le_B master_gen)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R1_H1_R1 (case_a2_pre)

-- An upper weight for a path of simple prime factors in the unitary balance.
def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else
  if p = 5 then 6 / 5 else
  if p = 7 then 832 / 723 else
  if p = 31 then 224 / 213 else
  if p = 61 then 217 / 213 else
  if p = 103 then 416 / 411 else
  if p = 127 then 112 / 111 else
  if p = 181 then 728 / 723 else
  if p = 223 then 896 / 891 else
  if p = 487 then 4880 / 4869 else
  ((p : ℚ) + 1) / ((p : ℚ) - 1)

lemma weight_bounds {p : ℕ} (hp : p.Prime) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  unfold weight
  split_ifs <;> first | (subst p; norm_num) | exact ⟨one_add_le_B hp.two_le, le_rfl⟩

abbrev admissible (p : ℕ) : Prop :=
  p.Prime ∧ p % 3 = 1 ∧ p % 5 ≠ 4 ∧ p ≠ 13 ∧ p ≠ 97

-- The finite checks consider the multiplier (p+1)/c, so each table is small.

lemma path_7 {p : ℕ} (hp : admissible p) (hd : 7 ∣ p + 1) :
    (1 + 1 / (7 : ℚ)) * weight p ≤ weight 7 := by
  by_cases h181 : p = 181
  · subst p; norm_num [weight]
  by_cases h223 : p = 223
  · subst p; norm_num [weight]
  have ht : 291 ≤ p := by
    by_contra! hlt
    obtain ⟨k, hk⟩ := hd
    have hk' : k < 42 := by omega
    have table : ∀ j : Fin 42, admissible (7 * (j : ℕ) - 1) → (7 * (j : ℕ) - 1) ≠ 181 → (7 * (j : ℕ) - 1) ≠ 223 → False := by
      rintro ⟨j, hj⟩
      change admissible (7 * j - 1) → (7 * j - 1) ≠ 181 → (7 * j - 1) ≠ 223 → False
      interval_cases j <;> norm_num [admissible]
    have hh := table ⟨k, hk'⟩
    change admissible (7 * k - 1) → (7 * k - 1) ≠ 181 → (7 * k - 1) ≠ 223 → False at hh
    have heq : 7 * k - 1 = p := by omega
    rw [heq] at hh
    exact hh hp h181 h223
  exact step_ge (c := 7) (by decide : 2 ≤ 291) ht (weight_bounds hp.1).2 (by norm_num [weight])

lemma path_31 {p : ℕ} (hp : admissible p) (hd : 31 ∣ p + 1) :
    (1 + 1 / (31 : ℚ)) * weight p ≤ weight 31 := by
  by_cases h61 : p = 61
  · subst p; norm_num [weight]
  have ht : 108 ≤ p := by
    by_contra! hlt
    obtain ⟨k, hk⟩ := hd
    have hk' : k < 4 := by omega
    have table : ∀ j : Fin 4, admissible (31 * (j : ℕ) - 1) → (31 * (j : ℕ) - 1) ≠ 61 → False := by decide
    have hh := table ⟨k, hk'⟩
    change admissible (31 * k - 1) → (31 * k - 1) ≠ 61 → False at hh
    have heq : 31 * k - 1 = p := by omega
    rw [heq] at hh
    exact hh hp h61
  exact step_ge (c := 31) (by decide : 2 ≤ 108) ht (weight_bounds hp.1).2 (by norm_num [weight])

lemma path_61 {p : ℕ} (hp : admissible p) (hd : 61 ∣ p + 1) :
    (1 + 1 / (61 : ℚ)) * weight p ≤ weight 61 := by
  by_cases h487 : p = 487
  · subst p; norm_num [weight]
  have ht : 853 ≤ p := by
    by_contra! hlt
    obtain ⟨k, hk⟩ := hd
    have hk' : k < 14 := by omega
    have table : ∀ j : Fin 14, admissible (61 * (j : ℕ) - 1) → (61 * (j : ℕ) - 1) ≠ 487 → False := by
      rintro ⟨j, hj⟩
      change admissible (61 * j - 1) → (61 * j - 1) ≠ 487 → False
      interval_cases j <;> norm_num [admissible]
    have hh := table ⟨k, hk'⟩
    change admissible (61 * k - 1) → (61 * k - 1) ≠ 487 → False at hh
    have heq : 61 * k - 1 = p := by omega
    rw [heq] at hh
    exact hh hp h487
  exact step_ge (c := 61) (by decide : 2 ≤ 853) ht (weight_bounds hp.1).2 (by norm_num [weight])

lemma path_103 {p : ℕ} (hp : admissible p) (hd : 103 ∣ p + 1) :
    (1 + 1 / (103 : ℚ)) * weight p ≤ weight 103 := by
  have ht : 823 ≤ p := by
    by_contra! hlt
    obtain ⟨k, hk⟩ := hd
    have hk' : k < 8 := by omega
    have table : ∀ j : Fin 8, admissible (103 * (j : ℕ) - 1) → False := by
      rintro ⟨j, hj⟩
      change admissible (103 * j - 1) → False
      interval_cases j <;> norm_num [admissible]
    have hh := table ⟨k, hk'⟩
    change admissible (103 * k - 1) → False at hh
    have heq : 103 * k - 1 = p := by omega
    rw [heq] at hh
    exact hh hp
  exact step_ge (c := 103) (by decide : 2 ≤ 823) ht (weight_bounds hp.1).2 (by norm_num [weight])

lemma path_127 {p : ℕ} (hp : admissible p) (hd : 127 ∣ p + 1) :
    (1 + 1 / (127 : ℚ)) * weight p ≤ weight 127 := by
  have ht : 1777 ≤ p := by
    by_contra! hlt
    obtain ⟨k, hk⟩ := hd
    have hk' : k < 14 := by omega
    have table : ∀ j : Fin 14, admissible (127 * (j : ℕ) - 1) → False := by
      rintro ⟨j, hj⟩
      change admissible (127 * j - 1) → False
      interval_cases j <;> norm_num [admissible]
    have hh := table ⟨k, hk'⟩
    change admissible (127 * k - 1) → False at hh
    have heq : 127 * k - 1 = p := by omega
    rw [heq] at hh
    exact hh hp
  exact step_ge (c := 127) (by decide : 2 ≤ 1777) ht (weight_bounds hp.1).2 (by norm_num [weight])

lemma path_181 {p : ℕ} (hp : admissible p) (hd : 181 ∣ p + 1) :
    (1 + 1 / (181 : ℚ)) * weight p ≤ weight 181 := by
  have ht : 1447 ≤ p := by
    by_contra! hlt
    obtain ⟨k, hk⟩ := hd
    have hk' : k < 8 := by omega
    have table : ∀ j : Fin 8, admissible (181 * (j : ℕ) - 1) → False := by
      rintro ⟨j, hj⟩
      change admissible (181 * j - 1) → False
      interval_cases j <;> norm_num [admissible]
    have hh := table ⟨k, hk'⟩
    change admissible (181 * k - 1) → False at hh
    have heq : 181 * k - 1 = p := by omega
    rw [heq] at hh
    exact hh hp
  exact step_ge (c := 181) (by decide : 2 ≤ 1447) ht (weight_bounds hp.1).2 (by norm_num [weight])

lemma path_223 {p : ℕ} (hp : admissible p) (hd : 223 ∣ p + 1) :
    (1 + 1 / (223 : ℚ)) * weight p ≤ weight 223 := by
  have ht : 1783 ≤ p := by
    by_contra! hlt
    obtain ⟨k, hk⟩ := hd
    have hk' : k < 8 := by omega
    have table : ∀ j : Fin 8, admissible (223 * (j : ℕ) - 1) → False := by
      rintro ⟨j, hj⟩
      change admissible (223 * j - 1) → False
      interval_cases j <;> norm_num [admissible]
    have hh := table ⟨k, hk'⟩
    change admissible (223 * k - 1) → False at hh
    have heq : 223 * k - 1 = p := by omega
    rw [heq] at hh
    exact hh hp
  exact step_ge (c := 223) (by decide : 2 ≤ 1783) ht (weight_bounds hp.1).2 (by norm_num [weight])

lemma path_487 {p : ℕ} (hp : admissible p) (hd : 487 ∣ p + 1) :
    (1 + 1 / (487 : ℚ)) * weight p ≤ weight 487 := by
  have ht : 9739 ≤ p := by
    by_contra! hlt
    obtain ⟨k, hk⟩ := hd
    have hk' : k < 20 := by omega
    have table : ∀ j : Fin 20, admissible (487 * (j : ℕ) - 1) → False := by
      rintro ⟨j, hj⟩
      change admissible (487 * j - 1) → False
      interval_cases j <;> norm_num [admissible]
    have hh := table ⟨k, hk'⟩
    change admissible (487 * k - 1) → False at hh
    have heq : 487 * k - 1 = p := by omega
    rw [heq] at hh
    exact hh hp
  exact step_ge (c := 487) (by decide : 2 ≤ 9739) ht (weight_bounds hp.1).2 (by norm_num [weight])

lemma forest {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hPz : ∀ p ∈ P, p ≠ 13)
    (hK : ∀ c : ℕ, c.Prime → c ∣ 13 ^ e → c ∈ ({13} : Finset ℕ))
    (E : (2 ^ m + 1) * (1 + 13 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 13 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) :
    ∃ L : Finset ℕ, L ⊆ P ∧
      (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({13} : Finset ℕ)) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + 13 ^ e : ℕ) : ℚ) / (13 ^ e : ℕ)) *
        ∏ q ∈ L, weight q := by
  obtain ⟨_, _, T3, T5, _⟩ := case_a2_pre hP hK E (by decide) hm4
  obtain ⟨_, _, _, _, _, sqfree, _⟩ := facts hP hK E
  apply master_gen hP hK (pow_pos (by decide : 0 < 13) e) E weight
    (fun p hp => weight_bounds (hP p hp).1)
  intro p hp c hc hd _ hdiff
  by_cases h3 : c = 3
  · subst c; obtain rfl : p = 5 := T3 p hp hd; norm_num [weight]
  by_cases h5 : c = 5
  · subst c; exact (T5 p hp hd).elim
  have ad (hh : 7 ≤ c) : admissible p := by
    have hcp := Nat.le_of_dvd (Nat.succ_pos p) hd
    have hp3 : p ≠ 3 := by omega
    have hn3 : ¬ 3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq (by decide) (hP p hp).1).mp h).symm
    have hn3' : ¬ 3 ∣ p + 1 := fun h => by have := T3 p hp h; omega
    have hn5 := T5 p hp
    have h97 : p ≠ 97 := by
      rintro rfl
      exact sqfree 7 (by decide) (by decide) (by decide) 97 hp (by decide)
    exact ⟨(hP p hp).1, by omega, by omega, hPz p hp, h97⟩
  by_cases h7 : c = 7
  · subst c; exact path_7 (ad (by decide)) hd
  by_cases h31 : c = 31
  · subst c; exact path_31 (ad (by decide)) hd
  by_cases h61 : c = 61
  · subst c; exact path_61 (ad (by decide)) hd
  by_cases h103 : c = 103
  · subst c; exact path_103 (ad (by decide)) hd
  by_cases h127 : c = 127
  · subst c; exact path_127 (ad (by decide)) hd
  by_cases h181 : c = 181
  · subst c; exact path_181 (ad (by decide)) hd
  by_cases h223 : c = 223
  · subst c; exact path_223 (ad (by decide)) hd
  by_cases h487 : c = 487
  · subst c; exact path_487 (ad (by decide)) hd
  exact (hdiff (by simp [weight, h3, h5, h7, h31, h61, h103, h127, h181, h223, h487])).elim
lemma coreLeafBound (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 13 ^ j) :
    ∏ q ∈ L, weight q ≤ 1022 / 1000 := by
  have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R1_H1_R1.zleaf_mass_beta
    (z := 13) (X := 10000) (J := 4) weight (by decide) (by decide) (by decide)
    ({103, 337, 1663, 5407} : Finset ℕ)
    (by
      intro q k j hq hk hj hjJ hqX he
      have hzj : 13 ≤ 13 ^ j := Nat.le_self_pow (by omega) _
      have hk' : k < 10 := by
        by_contra hcon
        have h1 : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 := Nat.mul_le_mul h1 hzj
        norm_num at h2
        omega
      have hq' : q = 2 ^ k * 13 ^ j - 1 := by omega
      interval_cases j <;> interval_cases k <;> norm_num at hq' <;> subst hq' <;>
        first | (norm_num at hqX; done) | (simp; done) | (norm_num at hq))
    (by
      intro q hq
      have hp : q.Prime := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> norm_num
      have hq0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
      linarith [(weight_bounds hp).1])
    L hL (by
      intro q hq
      have hq' := weight_bounds (hL q hq).1
      exact ⟨lt_of_lt_of_le (by positivity) hq'.1, hq'.2⟩)
  have small : weight 103 = (416 : ℚ) / 411 := by norm_num [weight]
  refine h.trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty, small, weight]
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zleaf_form)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R1_H1_R1
  (mersenne_bound_8191 balance_setup ratio_le_of_le_exp)

lemma bound_core_thirteen {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 13)
    (ha : padicValNat 2 n % 4 = 2) (he : n.factorization 13 % 4 ≠ 2) :
    padicValNat 2 n ≤ 19 := by
  classical
  by_contra hn
  have hm : 20 ≤ padicValNat 2 n := by omega
  obtain ⟨P, hP, hPz, _, hK, hze, E⟩ :=
    balance_setup h (by norm_num : Nat.Prime 13) (by norm_num) hs hm (by norm_num)
  obtain ⟨L, hLP, hleaf, hmain⟩ := forest hP hPz hK E ha
  have hprime : ∀ q ∈ L, Nat.Prime q := fun q hq => (hP q (hLP hq)).1
  have hpos : ∀ q ∈ L, 0 < weight q := by
    intro q hq
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith [(weight_bounds (hprime q hq)).1]
  let M := L.filter (fun q => ∃ k : ℕ, q + 1 = 2 ^ k)
  let Z := L.filter (fun q => ¬ ∃ k : ℕ, q + 1 = 2 ^ k)
  have hM := mersenne_bound_8191 weight M
    (fun q hq => hprime q (Finset.mem_filter.mp hq).1)
    (fun q hq => (Finset.mem_filter.mp hq).2)
    (fun q hq => ⟨hpos q (Finset.mem_filter.mp hq).1,
      (weight_bounds (hprime q (Finset.mem_filter.mp hq).1)).2⟩)
    (by norm_num [weight])
  have hM' : ∏ q ∈ M, weight q ≤ 1955 / 1000 := by
    refine hM.trans ?_
    norm_num [weight]
  have hZ : ∏ q ∈ Z, weight q ≤ 1022 / 1000 := by
    apply coreLeafBound
    intro q hq
    obtain ⟨hqL, hnot⟩ := Finset.mem_filter.mp hq
    exact ⟨hprime q hqL, zleaf_form (by norm_num : Nat.Prime 13) (by decide)
      (hprime q hqL) (hP q (hLP hqL)).2 (hleaf q hqL) hnot⟩
  have hsplit : (∏ q ∈ M, weight q) * ∏ q ∈ Z, weight q = ∏ q ∈ L, weight q :=
    Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k : ℕ, q + 1 = 2 ^ k) weight
  have hprod : ∏ q ∈ L, weight q ≤ (1955 / 1000) * (1022 / 1000) := by
    rw [← hsplit]
    exact mul_le_mul hM' hZ (Finset.prod_nonneg fun q hq =>
      (hpos q (Finset.mem_filter.mp hq).1).le) (by norm_num)
  have hT : 1 + 1 / (2 : ℚ) ^ padicValNat 2 n ≤ 1 + 1 / (2 : ℚ) ^ 20 := by
    have hpow : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ padicValNat 2 n :=
      pow_le_pow_right₀ (by norm_num) hm
    have hdiv := one_div_le_one_div_of_le (by positivity) hpow
    linarith
  have hR := ratio_le_of_le_exp (z := 13) (by norm_num)
    (show 3 ≤ n.factorization 13 by omega)
  have hR0 : 0 ≤ ((1 + 13 ^ n.factorization 13 : ℕ) : ℚ) /
      ((13 ^ n.factorization 13 : ℕ) : ℚ) := by positivity
  have hfinal := hmain.trans (mul_le_mul (mul_le_mul hT hR hR0 (by norm_num))
    hprod (Finset.prod_nonneg fun q hq => (hpos q hq).le) (by norm_num))
  norm_num at hfinal

end OMA.CoreThirteen

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R1_H1_R1.H1 := by
  refine ⟨19, ?_⟩
  intro n hn hs ha _ _ he
  exact OMA.CoreThirteen.bound_core_thirteen hn hs ha he
