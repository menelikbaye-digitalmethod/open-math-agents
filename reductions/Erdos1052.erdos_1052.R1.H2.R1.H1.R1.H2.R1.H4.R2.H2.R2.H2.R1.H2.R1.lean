import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H2.R1
-- Credit: @7fff-zip

/-!
# Exponent-lift and small-prime exclusion barriers for repeated prime 41

Write `e = n.factorization 41` and `a = padicValNat 2 n`. Since `a % 4 = 2`, the Fermat-like
factor `5 ∣ 2 ^ a + 1` enters the simple odd prime set `P` and locks `5` (`∀ p ∈ P, ¬ 5 ∣ p + 1`),
while `5 + 1 = 6` forces `3 ∈ P` and locks `3` (`∀ p ∈ P, 3 ∣ p + 1 → p = 5`).

For fourteen 2-adic valuations `v ∈ {5,6,7,8,9,10,11,12,13,14,15,17,18,19}`, we exhibit a
Lucas-certified prime divisor `p ∣ 1 + 41 ^ (2 ^ v)` whose successor chain hits `3` or `5`,
excluding `e % (2 ^ (v + 1)) = 2 ^ v`. Consequently `32 ∣ e` lifts to
`e % 131072 = 65536 ∨ 1048576 ∣ e`.

In parallel, we split `1303 ∣ n ∨ 3361 ∣ n` into disjoint branches (`1303 ∣ n` vs `¬ 1303 ∣ n ∧ 3361 ∣ n`)
and prove sharp subset-abundancy barriers excluding every remaining prime `p ≤ 1285` on the `1303`
branch and every remaining prime `p ≤ 801` on the `3361` branch.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one five_dvd_two_pow_add_one
  prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1 (prime_of_cert)

set_option maxRecDepth 25000 in
private theorem prime_12289 : Nat.Prime 12289 := by
  apply prime_of_cert 12289 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_19267 : Nat.Prime 19267 := by
  apply prime_of_cert 19267 3 [2, 3, 13, 13, 19] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_47297 : Nat.Prime 47297 := by
  apply prime_of_cert 47297 3 [2, 2, 2, 2, 2, 2, 739] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_59393 : Nat.Prime 59393 := by
  apply prime_of_cert 59393 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 29] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_60289 : Nat.Prime 60289 := by
  apply prime_of_cert 60289 7 [2, 2, 2, 2, 2, 2, 2, 3, 157] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_65537 : Nat.Prime 65537 := by
  apply prime_of_cert 65537 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_120577 : Nat.Prime 120577 := by
  apply prime_of_cert 120577 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 157] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_133121 : Nat.Prime 133121 := by
  apply prime_of_cert 133121 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 13] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_1502827 : Nat.Prime 1502827 := by
  apply prime_of_cert 1502827 2 [2, 3, 13, 19267] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first
    | exact prime_19267
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_3391489 : Nat.Prime 3391489 := by
  apply prime_of_cert 3391489 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_4079617 : Nat.Prime 4079617 := by
  apply prime_of_cert 4079617 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 83] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_6011309 : Nat.Prime 6011309 := by
  apply prime_of_cert 6011309 2 [2, 2, 1502827] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first
    | exact prime_1502827
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_7340033 : Nat.Prime 7340033 := by
  apply prime_of_cert 7340033 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_8159233 : Nat.Prime 8159233 := by
  apply prime_of_cert 8159233 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 83] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_11162093 : Nat.Prime 11162093 := by
  apply prime_of_cert 11162093 2 [2, 2, 59, 47297] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first
    | exact prime_47297
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_218416129 : Nat.Prime 218416129 := by
  apply prime_of_cert 218416129 19 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 7, 1451] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_1085276161 : Nat.Prime 1085276161 := by
  apply prime_of_cert 1085276161 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_21342453761 : Nat.Prime 21342453761 := by
  apply prime_of_cert 21342453761 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 19, 857] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_30668259329 : Nat.Prime 30668259329 := by
  apply prime_of_cert 30668259329 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 19, 31, 227] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_268395160438949 : Nat.Prime 268395160438949 := by
  apply prime_of_cert 268395160438949 2 [2, 2, 6011309, 11162093] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first
    | exact prime_6011309
    | exact prime_11162093
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_31468795771145892353 : Nat.Prime 31468795771145892353 := by
  apply prime_of_cert 31468795771145892353 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 229, 268395160438949] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime_268395160438949
    | norm_num

private theorem square_residue41 (p k : ℕ) :
    41 ^ (2 ^ k) % p = ((fun x : ℕ => (x * x) % p)^[k]) (41 % p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      41 ^ (2 ^ (k + 1)) % p = ((41 ^ (2 ^ k) % p) * (41 ^ (2 ^ k) % p)) % p := by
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
private theorem exponent_gap41 {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha4 : a % 4 = 2) (h32 : e % 32 = 0) :
    e % 131072 = 65536 ∨ 1048576 ∣ e := by
  have hnz : ∀ {c : ℕ}, c ≠ 41 → c ∉ ({41} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨child, seed2, unique, lock2, _, _, seed, _⟩ := facts hP
    (prime_dvd_prime_pow (e := e) (by norm_num : Nat.Prime 41)) E
  have h5m : 5 ∣ 2 ^ a + 1 := five_dvd_two_pow_add_one ha4
  have h5P : 5 ∈ P := seed2 5 (by norm_num) (by decide) (hnz (by decide)) h5m
  have hc5 : ∀ p ∈ P, ¬ 5 ∣ p + 1 := lock2 5 (by norm_num) (by decide) (hnz (by decide)) h5m
  have three (p : ℕ) (h3 : 3 ∣ p + 1) (hne : p ≠ 5) : p ∉ P :=
    fun hp => hne (unique 3 (by norm_num) (by decide) (hnz (by decide)) p hp 5 h5P h3 (by decide))
  have five (p : ℕ) (hd : 5 ∣ p + 1) : p ∉ P :=
    fun hp => hc5 p hp hd
  have chain (q p : ℕ) (hq : q.Prime) (hqk : q ≠ 2 ∧ q ≠ 41) (hd : q ∣ p + 1)
      (absent : q ∉ P) : p ∉ P := fun hp =>
    absent (child q hq hqk.1 (hnz hqk.2) p hp hd)
  have reject (v p : ℕ) (hp : p.Prime) (hk : p ≠ 2 ∧ p ≠ 41)
      (res : ((1 % p) + ((fun x : ℕ => (x * x) % p)^[v]) (41 % p)) % p = 0)
      (absent : p ∉ P) : e % (2 * 2 ^ v) ≠ 2 ^ v := by
    intro he
    have hd : p ∣ 1 + 41 ^ (2 ^ v) := Nat.dvd_iff_mod_eq_zero.mpr (by
      rw [Nat.add_mod, square_residue41]; exact res)
    exact absent (seed p hp hk.1 (hnz hk.2)
      (hd.trans (one_add_pow_dvd_of_odd_mul (z := 41) he)))
  have h5 : e % 64 ≠ 32 := reject 5 31468795771145892353 prime_31468795771145892353 ⟨by decide, by decide⟩
    (by decide +kernel) (three _ (by norm_num) (by decide))
  have h6 : e % 128 ≠ 64 := reject 6 120577 prime_120577 ⟨by decide, by decide⟩
    (by decide +kernel) (chain 60289 120577 prime_60289 ⟨by decide, by decide⟩ (by norm_num) (five _ (by norm_num)))
  have h7 : e % 256 ≠ 128 := reject 7 257 (by norm_num) ⟨by decide, by decide⟩
    (by decide +kernel) (three _ (by norm_num) (by decide))
  have h8 : e % 512 ≠ 256 := reject 8 59393 prime_59393 ⟨by decide, by decide⟩
    (by decide +kernel) (three _ (by norm_num) (by decide))
  have h9 : e % 1024 ≠ 512 := reject 9 218416129 prime_218416129 ⟨by decide, by decide⟩
    (by decide +kernel) (five _ (by norm_num))
  have h10 : e % 2048 ≠ 1024 := reject 10 133121 prime_133121 ⟨by decide, by decide⟩
    (by decide +kernel) (three _ (by norm_num) (by decide))
  have h11 : e % 4096 ≠ 2048 := reject 11 12289 prime_12289 ⟨by decide, by decide⟩
    (by decide +kernel) (five _ (by norm_num))
  have h12 : e % 8192 ≠ 4096 := reject 12 3391489 prime_3391489 ⟨by decide, by decide⟩
    (by decide +kernel) (five _ (by norm_num))
  have h13 : e % 16384 ≠ 8192 := reject 13 30668259329 prime_30668259329 ⟨by decide, by decide⟩
    (by decide +kernel) (three _ (by norm_num) (by decide))
  have h14 : e % 32768 ≠ 16384 := reject 14 8159233 prime_8159233 ⟨by decide, by decide⟩
    (by decide +kernel)
    (chain 4079617 8159233 prime_4079617 ⟨by decide, by decide⟩ (by norm_num)
      (chain 257 4079617 (by norm_num) ⟨by decide, by decide⟩ (by norm_num) (three _ (by norm_num) (by decide))))
  have h15 : e % 65536 ≠ 32768 := reject 15 65537 prime_65537 ⟨by decide, by decide⟩
    (by decide +kernel) (three _ (by norm_num) (by decide))
  have h17 : e % 262144 ≠ 131072 := reject 17 21342453761 prime_21342453761 ⟨by decide, by decide⟩
    (by decide +kernel) (three _ (by norm_num) (by decide))
  have h18 : e % 524288 ≠ 262144 := reject 18 7340033 prime_7340033 ⟨by decide, by decide⟩
    (by decide +kernel) (three _ (by norm_num) (by decide))
  have h19 : e % 1048576 ≠ 524288 := reject 19 1085276161 prime_1085276161 ⟨by decide, by decide⟩
    (by decide +kernel) (chain 19 1085276161 (by norm_num) ⟨by decide, by decide⟩ (by norm_num) (five _ (by norm_num)))
  by_cases hx : e % 131072 = 65536
  · exact Or.inl hx
  right
  have d5 : 32 ∣ e := Nat.dvd_iff_mod_eq_zero.mpr h32
  have d6 : 64 ∣ e := next_power d5 h5
  have d7 : 128 ∣ e := next_power d6 h6
  have d8 : 256 ∣ e := next_power d7 h7
  have d9 : 512 ∣ e := next_power d8 h8
  have d10 : 1024 ∣ e := next_power d9 h9
  have d11 : 2048 ∣ e := next_power d10 h10
  have d12 : 4096 ∣ e := next_power d11 h11
  have d13 : 8192 ∣ e := next_power d12 h12
  have d14 : 16384 ∣ e := next_power d13 h13
  have d15 : 32768 ∣ e := next_power d14 h14
  have d16 : 65536 ∣ e := next_power d15 h15
  have d17 : 131072 ∣ e := next_power d16 hx
  have d18 : 262144 ∣ e := next_power d17 h17
  have d19 : 524288 ∣ e := next_power d18 h18
  exact next_power d19 h19

private theorem subset_abundancy_kill {a e : ℕ} {P S : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ q ∈ P, (q + 1) = 2 ^ (a + 1) * 41 ^ e * ∏ q ∈ P, q)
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
  have hker_pos : 0 < 2 ^ a * 41 ^ e := by positivity
  have hker_lt : 2 ^ a * 41 ^ e < (2 ^ a + 1) * (1 + 41 ^ e) := by
    have h2pos : 0 < 2 ^ a := by positivity
    have h41pos : 0 < 41 ^ e := by positivity
    nlinarith
  have hpos_rhs : 0 < (2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q := Nat.mul_pos hS_pos hrem_pos
  have hlt : (2 ^ a * 41 ^ e) * ((2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q) <
      ((2 ^ a + 1) * (1 + 41 ^ e)) * ((∏ q ∈ S, (q + 1)) * ∏ q ∈ P \ S, (q + 1)) := by
    calc (2 ^ a * 41 ^ e) * ((2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q)
        < ((2 ^ a + 1) * (1 + 41 ^ e)) * ((2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q) :=
          Nat.mul_lt_mul_of_pos_right hker_lt hpos_rhs
      _ ≤ ((2 ^ a + 1) * (1 + 41 ^ e)) * ((∏ q ∈ S, (q + 1)) * ∏ q ∈ P \ S, (q + 1)) :=
          Nat.mul_le_mul_left _ hprod_le
  have hEq : ((2 ^ a + 1) * (1 + 41 ^ e)) * ((∏ q ∈ S, (q + 1)) * ∏ q ∈ P \ S, (q + 1)) =
      (2 ^ a * 41 ^ e) * ((2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q) := by
    calc ((2 ^ a + 1) * (1 + 41 ^ e)) * ((∏ q ∈ S, (q + 1)) * ∏ q ∈ P \ S, (q + 1))
        = (2 ^ a + 1) * (1 + 41 ^ e) * ((∏ q ∈ P \ S, (q + 1)) * ∏ q ∈ S, (q + 1)) := by ring
      _ = 2 ^ (a + 1) * 41 ^ e * ((∏ q ∈ P \ S, q) * ∏ q ∈ S, q) := E
      _ = (2 ^ a * 41 ^ e) * ((2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q) := by rw [pow_succ]; ring
  omega

private theorem subset_abundancy_list_kill {a e : ℕ} {P : Finset ℕ} {L : List ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ q ∈ P, (q + 1) = 2 ^ (a + 1) * 41 ^ e * ∏ q ∈ P, q)
    (hnd : L.Nodup)
    (hLP : ∀ q ∈ L, q ∈ P)
    (hab : 2 * (L.map (fun q => q)).prod ≤ (L.map (fun q => q + 1)).prod) : False := by
  refine subset_abundancy_kill hP E (fun q hq => hLP q (List.mem_toFinset.mp hq)) ?_
  rw [List.prod_toFinset (fun q => q) hnd, List.prod_toFinset (fun q => q + 1) hnd]
  exact hab

private def base1 : List ℕ := [3, 5, 7, 13, 127, 163, 1303]

private theorem base1_nodup : base1.Nodup := by
  simp only [base1, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
  norm_num

private theorem base1_prod : (base1.map (fun q => q)).prod = 36818695095 := by
  unfold base1; norm_num

private theorem base1_succ_prod : (base1.map (fun q => q + 1)).prod = 73580150784 := by
  unfold base1; norm_num

private theorem arith_bar1 {p : ℕ} (hple : p ≤ 1285) :
    2 * (p * 36818695095) ≤ (p + 1) * 73580150784 := by omega

private theorem ne_1303_of_le {p : ℕ} (hple : p ≤ 1285) : p ≠ 1303 := by omega

private def base2 : List ℕ := [3, 5, 7, 13, 127, 163, 3361]

private theorem base2_nodup : base2.Nodup := by
  simp only [base2, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
  norm_num

private theorem base2_prod : (base2.map (fun q => q)).prod = 94971323265 := by
  unfold base2; norm_num

private theorem base2_succ_prod : (base2.map (fun q => q + 1)).prod = 189705879552 := by
  unfold base2; norm_num

private theorem arith_bar2 {p : ℕ} (hple : p ≤ 801) :
    2 * (p * 94971323265) ≤ (p + 1) * 189705879552 := by omega

private theorem ne_3361_of_le {p : ℕ} (hple : p ≤ 801) : p ≠ 3361 := by omega

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    64 ≤ padicValNat 2 n → n.factorization 41 % 131072 = 65536 →
    13 ∣ n → 127 ∣ n → 163 ∣ n → 1303 ∣ n → ¬ 103 ∣ n →
    (∀ p : ℕ, p.Prime → p ≤ 1285 → p ∉ ([2, 3, 5, 7, 13, 41, 127, 163] : List ℕ) → ¬ p ∣ n) →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    64 ≤ padicValNat 2 n → 1048576 ∣ n.factorization 41 →
    13 ∣ n → 127 ∣ n → 163 ∣ n → 1303 ∣ n → ¬ 103 ∣ n →
    (∀ p : ℕ, p.Prime → p ≤ 1285 → p ∉ ([2, 3, 5, 7, 13, 41, 127, 163] : List ℕ) → ¬ p ∣ n) →
    padicValNat 2 n ≤ A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    64 ≤ padicValNat 2 n → n.factorization 41 % 131072 = 65536 →
    13 ∣ n → 127 ∣ n → 163 ∣ n → ¬ 1303 ∣ n → 3361 ∣ n → ¬ 103 ∣ n →
    (∀ p : ℕ, p.Prime → p ≤ 801 → p ∉ ([2, 3, 5, 7, 13, 41, 127, 163] : List ℕ) → ¬ p ∣ n) →
    padicValNat 2 n ≤ A

def H4 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    64 ≤ padicValNat 2 n → 1048576 ∣ n.factorization 41 →
    13 ∣ n → 127 ∣ n → 163 ∣ n → ¬ 1303 ∣ n → 3361 ∣ n → ¬ 103 ∣ n →
    (∀ p : ℕ, p.Prime → p ≤ 801 → p ∉ ([2, 3, 5, 7, 13, 41, 127, 163] : List ℕ) → ¬ p ∣ n) →
    padicValNat 2 n ≤ A

section
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max A1 (max A2 (max A3 A4)), ?_⟩
  intro n hn hS ha4 ha20 ha28 hm64 he32 h13 h127 h163 hn103 hchoice
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨h41n, hs⟩ := simple_of_unique_repeated hn0 hS
  have h41pf : 41 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h41n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h41pf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have memP_raw : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 41 → p ∣ n →
      p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41} : Finset ℕ)) := by
    intro p hp hp2 hp41 hpn
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩⟩,
      by simpa using hp41⟩
  generalize hPdef : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41} : Finset ℕ)) = P at hP E memP_raw
  have hnz : ∀ {c : ℕ}, c ≠ 41 → c ∉ ({41} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨child, seed2, _, _, _, _, _, _⟩ := facts hP
    (prime_dvd_prime_pow (e := n.factorization 41) (by norm_num : Nat.Prime 41)) E
  have h5P : 5 ∈ P := seed2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (five_dvd_two_pow_add_one ha4)
  have h3P : 3 ∈ P := child 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5 h5P (by norm_num)
  have h13P : 13 ∈ P := memP_raw 13 (by norm_num) (by norm_num) (by norm_num) h13
  have h7P : 7 ∈ P := child 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 h13P (by norm_num)
  have h127P : 127 ∈ P := memP_raw 127 (by norm_num) (by norm_num) (by norm_num) h127
  have h163P : 163 ∈ P := memP_raw 163 (by norm_num) (by norm_num) (by norm_num) h163
  have hegap := exponent_gap41 hP E ha4 he32
  by_cases h1303 : 1303 ∣ n
  · have h1303P : 1303 ∈ P := memP_raw 1303 (by norm_num) (by norm_num) (by norm_num) h1303
    have hbar1 : ∀ p : ℕ, p.Prime → p ≤ 1285 → p ∉ ([2, 3, 5, 7, 13, 41, 127, 163] : List ℕ) → ¬ p ∣ n := by
      intro p hp hple hpnot hpn
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hpnot
      obtain ⟨ne2, ne3, ne5, ne7, ne13, ne41, ne127, ne163⟩ := hpnot
      have hpP : p ∈ P := memP_raw p hp ne2 ne41 hpn
      have hpnot1 : p ∉ base1 := by
        simp only [base1, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨ne3, ne5, ne7, ne13, ne127, ne163, ne_1303_of_le hple⟩
      have hLP1 : ∀ q ∈ p :: base1, q ∈ P := by
        intro q hq
        simp only [base1, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      refine subset_abundancy_list_kill hP E (List.nodup_cons.mpr ⟨hpnot1, base1_nodup⟩) hLP1 ?_
      simp only [List.map_cons, List.prod_cons, base1_prod, base1_succ_prod]
      exact arith_bar1 hple
    rcases hegap with he1 | he2
    · exact (h1 n hn hS ha4 ha20 ha28 hm64 he1 h13 h127 h163 h1303 hn103 hbar1).trans (Nat.le_max_left _ _)
    · exact (h2 n hn hS ha4 ha20 ha28 hm64 he2 h13 h127 h163 h1303 hn103 hbar1).trans
        ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
  · have h3361 : 3361 ∣ n := by
      rcases hchoice with h | h
      · exact absurd h h1303
      · exact h
    have h3361P : 3361 ∈ P := memP_raw 3361 (by norm_num) (by norm_num) (by norm_num) h3361
    have hbar2 : ∀ p : ℕ, p.Prime → p ≤ 801 → p ∉ ([2, 3, 5, 7, 13, 41, 127, 163] : List ℕ) → ¬ p ∣ n := by
      intro p hp hple hpnot hpn
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hpnot
      obtain ⟨ne2, ne3, ne5, ne7, ne13, ne41, ne127, ne163⟩ := hpnot
      have hpP : p ∈ P := memP_raw p hp ne2 ne41 hpn
      have hpnot2 : p ∉ base2 := by
        simp only [base2, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨ne3, ne5, ne7, ne13, ne127, ne163, ne_3361_of_le hple⟩
      have hLP2 : ∀ q ∈ p :: base2, q ∈ P := by
        intro q hq
        simp only [base2, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      refine subset_abundancy_list_kill hP E (List.nodup_cons.mpr ⟨hpnot2, base2_nodup⟩) hLP2 ?_
      simp only [List.map_cons, List.prod_cons, base2_prod, base2_succ_prod]
      exact arith_bar2 hple
    rcases hegap with he1 | he2
    · exact (h3 n hn hS ha4 ha20 ha28 hm64 he1 h13 h127 h163 h1303 h3361 hn103 hbar2).trans
        ((Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)))
    · exact (h4 n hn hS ha4 ha20 ha28 hm64 he2 h13 h127 h163 h1303 h3361 hn103 hbar2).trans
        ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)))

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1
