import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H1.R1
-- Credit: @7fff-zip

/-!
# Exponent-lift and small-prime exclusion barrier for repeated prime 23

Write `e = n.factorization 23` and `a = padicValNat 2 n`. Since `a % 4 = 2`, the prime `5`
divides `2 ^ a + 1` and locks `5` (`∀ p ∈ P, ¬ 5 ∣ p + 1`), `5 + 1 = 6` forces `3 ∈ P` and locks `3`
(`∀ p ∈ P, 3 ∣ p + 1 → p = 5`), and `13 ∈ P` forces `7 ∈ P` and locks `7`
(`∀ p ∈ P, 7 ∣ p + 1 → p = 13`).

For ten 2-adic valuations `v ∈ {6, 10, 12, 15, 16, 17, 18, 19, 20, 21}`, we exhibit a Lucas-certified
prime divisor `p ∣ 1 + 23 ^ (2 ^ v)` whose successor chain hits `3`, `5`, or `7`, excluding
`e % (2 ^ (v + 1)) = 2 ^ v`. In particular, `64 ∣ e` lifts to `128 ∣ e`, and splits into
`e % 256 = 128`, `e % 512 = 256`, `e % 1024 = 512`, or `2048 ∣ e` (where `e % 8192 ≠ 4096`
and `32768 ∣ e → 4194304 ∣ e`).

Additionally, the forced simple core `{3, 5, 7, 13, 103, 367, 823} ⊆ P` excludes every remaining
prime `p ≤ 523` from dividing `n` by subset abundancy.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one five_dvd_two_pow_add_one
  prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1 (prime_of_cert)

set_option maxRecDepth 25000 in
private theorem prime_36871 : Nat.Prime 36871 := by
  apply prime_of_cert 36871 15 [2, 3, 5, 1229] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_811163 : Nat.Prime 811163 := by
  apply prime_of_cert 811163 2 [2, 11, 36871] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first
    | exact prime_36871
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_2710207 : Nat.Prime 2710207 := by
  apply prime_of_cert 2710207 3 [2, 3, 3, 3, 31, 1619] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_16261243 : Nat.Prime 16261243 := by
  apply prime_of_cert 16261243 2 [2, 3, 2710207] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first
    | exact prime_2710207
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_1260241990896941895937 : Nat.Prime 1260241990896941895937 := by
  apply prime_of_cert 1260241990896941895937 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 31, 4013, 811163, 16261243] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime_811163
    | exact prime_16261243
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_71786497 : Nat.Prime 71786497 := by
  apply prime_of_cert 71786497 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 23, 127] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_725041153 : Nat.Prime 725041153 := by
  apply prime_of_cert 725041153 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 11, 149] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_65537 : Nat.Prime 65537 := by
  apply prime_of_cert 65537 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_84407 : Nat.Prime 84407 := by
  apply prime_of_cert 84407 5 [2, 7, 6029] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_77443760129 : Nat.Prime 77443760129 := by
  apply prime_of_cert 77443760129 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 84407] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime_84407
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_22806529 : Nat.Prime 22806529 := by
  apply prime_of_cert 22806529 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 29] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_4340580353 : Nat.Prime 4340580353 := by
  apply prime_of_cert 4340580353 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 17, 487] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_957349889 : Nat.Prime 957349889 := by
  apply prime_of_cert 957349889 6 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 83] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_880803841 : Nat.Prime 880803841 := by
  apply prime_of_cert 880803841 26 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_16239254568961 : Nat.Prime 16239254568961 := by
  apply prime_of_cert 16239254568961 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 173, 373] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

private theorem square_residue23 (p k : ℕ) :
    23 ^ (2 ^ k) % p = ((fun x : ℕ => (x * x) % p)^[k]) (23 % p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      23 ^ (2 ^ (k + 1)) % p = ((23 ^ (2 ^ k) % p) * (23 ^ (2 ^ k) % p)) % p := by
        rw [pow_succ (2 : ℕ) k, pow_mul, pow_two, Nat.mul_mod]
      _ = _ := by rw [ih, Function.iterate_succ_apply']

private theorem next_power {b e : ℕ} (div : b ∣ e) (excluded : e % (2 * b) ≠ b) : 2 * b ∣ e := by
  obtain ⟨k, rfl⟩ := div
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · exact ⟨j, by rw [hj]; ring⟩
  · exfalso
    apply excluded
    by_cases hb : b = 0
    · simp [hb]
    have eq : b * k = 2 * b * j + b := by rw [hj]; ring
    rw [eq, Nat.add_mod]
    simp [Nat.mod_eq_of_lt (by omega : b < 2 * b)]

set_option maxRecDepth 65536 in
private theorem exponent_gap23 {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 23 ^ e * ∏ p ∈ P, p)
    (ha4 : a % 4 = 2) (h13P : 13 ∈ P) (h64 : e % 64 = 0) :
    e % 256 = 128 ∨ e % 512 = 256 ∨ e % 1024 = 512 ∨
      (2048 ∣ e ∧ e % 8192 ≠ 4096 ∧ (32768 ∣ e → 4194304 ∣ e)) := by
  have hnz : ∀ {c : ℕ}, c ≠ 23 → c ∉ ({23} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨child, seed2, unique, lock2, _, _, seed, _⟩ := facts hP
    (prime_dvd_prime_pow (e := e) (by norm_num : Nat.Prime 23)) E
  have h5m : 5 ∣ 2 ^ a + 1 := five_dvd_two_pow_add_one ha4
  have h5P : 5 ∈ P := seed2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m
  have hc5 : ∀ p ∈ P, ¬ 5 ∣ p + 1 := lock2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m
  have three (p : ℕ) (h3 : 3 ∣ p + 1) (hne : p ≠ 5) : p ∉ P :=
    fun hp => hne (unique 3 (by norm_num) (by norm_num) (hnz (by norm_num)) p hp 5 h5P h3 (by norm_num))
  have five (p : ℕ) (hd : 5 ∣ p + 1) : p ∉ P :=
    fun hp => hc5 p hp hd
  have seven (p : ℕ) (h7 : 7 ∣ p + 1) (hne : p ≠ 13) : p ∉ P :=
    fun hp => hne (unique 7 (by norm_num) (by norm_num) (hnz (by norm_num)) p hp 13 h13P h7 (by norm_num))
  have chain (q p : ℕ) (hq : q.Prime) (hqk : q ≠ 2 ∧ q ≠ 23) (hd : q ∣ p + 1)
      (absent : q ∉ P) : p ∉ P := fun hp =>
    absent (child q hq hqk.1 (hnz hqk.2) p hp hd)
  have reject (v p : ℕ) (hp : p.Prime) (hk : p ≠ 2 ∧ p ≠ 23)
      (res : ((1 % p) + ((fun x : ℕ => (x * x) % p)^[v]) (23 % p)) % p = 0)
      (absent : p ∉ P) : e % (2 * 2 ^ v) ≠ 2 ^ v := by
    intro he
    have hd : p ∣ 1 + 23 ^ (2 ^ v) := Nat.dvd_iff_mod_eq_zero.mpr (by
      rw [Nat.add_mod, square_residue23]; exact res)
    exact absent (seed p hp hk.1 (hnz hk.2)
      (hd.trans (one_add_pow_dvd_of_odd_mul (z := 23) he)))
  have h6 : e % 128 ≠ 64 := reject 6 1260241990896941895937 prime_1260241990896941895937 ⟨by norm_num, by norm_num⟩
    (by decide +kernel)
    (chain 307 1260241990896941895937 (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num)
      (seven _ (by norm_num) (by norm_num)))
  have h10 : e % 2048 ≠ 1024 := reject 10 71786497 prime_71786497 ⟨by norm_num, by norm_num⟩
    (by decide +kernel) (seven _ (by norm_num) (by norm_num))
  have h12 : e % 8192 ≠ 4096 := reject 12 725041153 prime_725041153 ⟨by norm_num, by norm_num⟩
    (by decide +kernel)
    (chain 211 725041153 (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num)
      (chain 53 211 (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num)
        (three _ (by norm_num) (by norm_num))))
  have h15 : e % 65536 ≠ 32768 := reject 15 65537 prime_65537 ⟨by norm_num, by norm_num⟩
    (by decide +kernel) (three _ (by norm_num) (by norm_num))
  have h16 : e % 131072 ≠ 65536 := reject 16 77443760129 prime_77443760129 ⟨by norm_num, by norm_num⟩
    (by decide +kernel) (five _ (by norm_num))
  have h17 : e % 262144 ≠ 131072 := reject 17 22806529 prime_22806529 ⟨by norm_num, by norm_num⟩
    (by decide +kernel) (five _ (by norm_num))
  have h18 : e % 524288 ≠ 262144 := reject 18 4340580353 prime_4340580353 ⟨by norm_num, by norm_num⟩
    (by decide +kernel) (three _ (by norm_num) (by norm_num))
  have h19 : e % 1048576 ≠ 524288 := reject 19 957349889 prime_957349889 ⟨by norm_num, by norm_num⟩
    (by decide +kernel) (five _ (by norm_num))
  have h20 : e % 2097152 ≠ 1048576 := reject 20 880803841 prime_880803841 ⟨by norm_num, by norm_num⟩
    (by decide +kernel)
    (chain 67 880803841 (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num)
      (chain 17 67 (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num)
        (three _ (by norm_num) (by norm_num))))
  have h21 : e % 4194304 ≠ 2097152 := reject 21 16239254568961 prime_16239254568961 ⟨by norm_num, by norm_num⟩
    (by decide +kernel)
    (chain 859 16239254568961 (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num)
      (five _ (by norm_num)))
  by_cases hx7 : e % 256 = 128
  · exact Or.inl hx7
  by_cases hx8 : e % 512 = 256
  · exact Or.inr (Or.inl hx8)
  by_cases hx9 : e % 1024 = 512
  · exact Or.inr (Or.inr (Or.inl hx9))
  right; right; right
  have d6 : 64 ∣ e := Nat.dvd_iff_mod_eq_zero.mpr h64
  have d7 : 128 ∣ e := next_power d6 h6
  have d8 : 256 ∣ e := next_power d7 hx7
  have d9 : 512 ∣ e := next_power d8 hx8
  have d10 : 1024 ∣ e := next_power d9 hx9
  have d11 : 2048 ∣ e := next_power d10 h10
  refine ⟨d11, h12, fun d15 => ?_⟩
  have d16 : 65536 ∣ e := next_power d15 h15
  have d17 : 131072 ∣ e := next_power d16 h16
  have d18 : 262144 ∣ e := next_power d17 h17
  have d19 : 524288 ∣ e := next_power d18 h18
  have d20 : 1048576 ∣ e := next_power d19 h19
  have d21 : 2097152 ∣ e := next_power d20 h20
  exact next_power d21 h21

private theorem subset_abundancy_kill {a e : ℕ} {P S : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * (1 + 23 ^ e) * ∏ q ∈ P, (q + 1) = 2 ^ (a + 1) * 23 ^ e * ∏ q ∈ P, q)
    (hS : S ⊆ P)
    (hab : 2 * ∏ q ∈ S, q ≤ ∏ q ∈ S, (q + 1)) : False := by
  rw [← Finset.prod_sdiff (f := fun q => q + 1) hS,
      ← Finset.prod_sdiff (f := fun q => q) hS] at E
  have hrem_pos : 0 < ∏ q ∈ P \ S, q :=
    Finset.prod_pos fun q hq => (hP q (Finset.mem_sdiff.mp hq).1).1.pos
  have hrem_le : ∏ q ∈ P \ S, q ≤ ∏ q ∈ P \ S, (q + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
  have hS_pos : 0 < 2 * ∏ q ∈ S, q :=
    Nat.mul_pos (by norm_num) (Finset.prod_pos fun q hq => (hP q (hS hq)).1.pos)
  have hprod_le : (2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q ≤
      (∏ q ∈ S, (q + 1)) * ∏ q ∈ P \ S, (q + 1) := Nat.mul_le_mul hab hrem_le
  have hker_lt : 2 ^ a * 23 ^ e < (2 ^ a + 1) * (1 + 23 ^ e) := by
    have h2pos : 0 < 2 ^ a := by positivity
    have h23pos : 0 < 23 ^ e := by positivity
    nlinarith
  have hpos_rhs : 0 < (2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q := Nat.mul_pos hS_pos hrem_pos
  have hlt : (2 ^ a * 23 ^ e) * ((2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q) <
      ((2 ^ a + 1) * (1 + 23 ^ e)) * ((∏ q ∈ S, (q + 1)) * ∏ q ∈ P \ S, (q + 1)) := by
    calc (2 ^ a * 23 ^ e) * ((2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q)
        < ((2 ^ a + 1) * (1 + 23 ^ e)) * ((2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q) :=
          Nat.mul_lt_mul_of_pos_right hker_lt hpos_rhs
      _ ≤ ((2 ^ a + 1) * (1 + 23 ^ e)) * ((∏ q ∈ S, (q + 1)) * ∏ q ∈ P \ S, (q + 1)) :=
          Nat.mul_le_mul_left _ hprod_le
  have hEq : ((2 ^ a + 1) * (1 + 23 ^ e)) * ((∏ q ∈ S, (q + 1)) * ∏ q ∈ P \ S, (q + 1)) =
      (2 ^ a * 23 ^ e) * ((2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q) := by
    calc ((2 ^ a + 1) * (1 + 23 ^ e)) * ((∏ q ∈ S, (q + 1)) * ∏ q ∈ P \ S, (q + 1))
        = (2 ^ a + 1) * (1 + 23 ^ e) * ((∏ q ∈ P \ S, (q + 1)) * ∏ q ∈ S, (q + 1)) := by ring
      _ = 2 ^ (a + 1) * 23 ^ e * ((∏ q ∈ P \ S, q) * ∏ q ∈ S, q) := E
      _ = (2 ^ a * 23 ^ e) * ((2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q) := by rw [pow_succ]; ring
  omega

private theorem subset_abundancy_list_kill {a e : ℕ} {P : Finset ℕ} {L : List ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * (1 + 23 ^ e) * ∏ q ∈ P, (q + 1) = 2 ^ (a + 1) * 23 ^ e * ∏ q ∈ P, q)
    (hnd : L.Nodup)
    (hLP : ∀ q ∈ L, q ∈ P)
    (hab : 2 * (L.map (fun q => q)).prod ≤ (L.map (fun q => q + 1)).prod) : False := by
  refine subset_abundancy_kill hP E (fun q hq => hLP q (List.mem_toFinset.mp hq)) ?_
  rw [List.prod_toFinset (fun q => q) hnd, List.prod_toFinset (fun q => q + 1) hnd]
  exact hab

private def baseS : List ℕ := [3, 5, 7, 13, 103, 367, 823]

private theorem baseS_nodup : baseS.Nodup := by
  simp only [baseS, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
  norm_num

private theorem baseS_prod : (baseS.map (fun q => q)).prod = 42465454395 := by
  unfold baseS; norm_num

private theorem baseS_succ_prod : (baseS.map (fun q => q + 1)).prod = 84769112064 := by
  unfold baseS; norm_num

private theorem arith_barS {p : ℕ} (hple : p ≤ 523) :
    2 * (p * 42465454395) ≤ (p + 1) * 84769112064 := by omega

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    64 ≤ padicValNat 2 n → n.factorization 23 % 256 = 128 →
    13 ∣ n → 103 ∣ n → 367 ∣ n → 823 ∣ n → ¬ 127 ∣ n → ¬ 1471 ∣ n →
    (∀ p : ℕ, p.Prime → p ≤ 523 → p ∉ ([2, 3, 5, 7, 13, 23, 103, 367, 823] : List ℕ) → ¬ p ∣ n) →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    64 ≤ padicValNat 2 n → n.factorization 23 % 512 = 256 →
    13 ∣ n → 103 ∣ n → 367 ∣ n → 823 ∣ n → ¬ 127 ∣ n → ¬ 1471 ∣ n →
    (∀ p : ℕ, p.Prime → p ≤ 523 → p ∉ ([2, 3, 5, 7, 13, 23, 103, 367, 823] : List ℕ) → ¬ p ∣ n) →
    padicValNat 2 n ≤ A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    64 ≤ padicValNat 2 n → n.factorization 23 % 1024 = 512 →
    13 ∣ n → 103 ∣ n → 367 ∣ n → 823 ∣ n → ¬ 127 ∣ n → ¬ 1471 ∣ n →
    (∀ p : ℕ, p.Prime → p ≤ 523 → p ∉ ([2, 3, 5, 7, 13, 23, 103, 367, 823] : List ℕ) → ¬ p ∣ n) →
    padicValNat 2 n ≤ A

def H4 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    64 ≤ padicValNat 2 n → 2048 ∣ n.factorization 23 →
    n.factorization 23 % 8192 ≠ 4096 →
    (32768 ∣ n.factorization 23 → 4194304 ∣ n.factorization 23) →
    13 ∣ n → 103 ∣ n → 367 ∣ n → 823 ∣ n → ¬ 127 ∣ n → ¬ 1471 ∣ n →
    (∀ p : ℕ, p.Prime → p ≤ 523 → p ∉ ([2, 3, 5, 7, 13, 23, 103, 367, 823] : List ℕ) → ¬ p ∣ n) →
    padicValNat 2 n ≤ A

section
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max A1 (max A2 (max A3 A4)), ?_⟩
  intro n hn hS ha4 ha20 ha28 hm64 he64 h13 h103 h367 h823 hn127 hn1471
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨h23n, hs⟩ := simple_of_unique_repeated hn0 hS
  have h23pf : 23 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h23n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h23pf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have memP_raw : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 23 → p ∣ n →
      p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ)) := by
    intro p hp hp2 hp23 hpn
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩⟩,
      by simpa using hp23⟩
  generalize hPdef : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ)) = P at hP E memP_raw
  have hnz : ∀ {c : ℕ}, c ≠ 23 → c ∉ ({23} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨child, seed2, _, _, _, _, _, _⟩ := facts hP
    (prime_dvd_prime_pow (e := n.factorization 23) (by norm_num : Nat.Prime 23)) E
  have h5P : 5 ∈ P := seed2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (five_dvd_two_pow_add_one ha4)
  have h3P : 3 ∈ P := child 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5 h5P (by norm_num)
  have h13P : 13 ∈ P := memP_raw 13 (by norm_num) (by norm_num) (by norm_num) h13
  have h7P : 7 ∈ P := child 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 h13P (by norm_num)
  have h103P : 103 ∈ P := memP_raw 103 (by norm_num) (by norm_num) (by norm_num) h103
  have h367P : 367 ∈ P := memP_raw 367 (by norm_num) (by norm_num) (by norm_num) h367
  have h823P : 823 ∈ P := memP_raw 823 (by norm_num) (by norm_num) (by norm_num) h823
  have hbar : ∀ p : ℕ, p.Prime → p ≤ 523 → p ∉ ([2, 3, 5, 7, 13, 23, 103, 367, 823] : List ℕ) → ¬ p ∣ n := by
    intro p hp hple hpnot hpn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hpnot
    obtain ⟨ne2, ne3, ne5, ne7, ne13, ne23, ne103, ne367, ne823⟩ := hpnot
    have hpP : p ∈ P := memP_raw p hp ne2 ne23 hpn
    have hpnotS : p ∉ baseS := by
      simp only [baseS, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨ne3, ne5, ne7, ne13, ne103, ne367, ne823⟩
    have hLPS : ∀ q ∈ p :: baseS, q ∈ P := by
      intro q hq
      simp only [baseS, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    refine subset_abundancy_list_kill hP E (List.nodup_cons.mpr ⟨hpnotS, baseS_nodup⟩) hLPS ?_
    simp only [List.map_cons, List.prod_cons, baseS_prod, baseS_succ_prod]
    exact arith_barS hple
  rcases exponent_gap23 hP E ha4 h13P he64 with he1 | he2 | he3 | ⟨hd2048, hne8192, hgap15⟩
  · exact (h1 n hn hS ha4 ha20 ha28 hm64 he1 h13 h103 h367 h823 hn127 hn1471 hbar).trans (Nat.le_max_left _ _)
  · exact (h2 n hn hS ha4 ha20 ha28 hm64 he2 h13 h103 h367 h823 hn127 hn1471 hbar).trans
      ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
  · exact (h3 n hn hS ha4 ha20 ha28 hm64 he3 h13 h103 h367 h823 hn127 hn1471 hbar).trans
      ((Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)))
  · exact (h4 n hn hS ha4 ha20 ha28 hm64 hd2048 hne8192 hgap15 h13 h103 h367 h823 hn127 hn1471 hbar).trans
      ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)))

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H1_R1
