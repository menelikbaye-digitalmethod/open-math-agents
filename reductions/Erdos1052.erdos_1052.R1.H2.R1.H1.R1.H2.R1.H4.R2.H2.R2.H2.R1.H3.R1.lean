import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H3.R1
-- Credit: @7fff-zip

/-!
# Exponent-lift and small-prime exclusion barrier for repeated prime 53

Write `e = n.factorization 53` and `a = padicValNat 2 n`. Since `a % 4 = 2`, the prime `5`
divides `2 ^ a + 1` and locks `5` (`∀ p ∈ P, ¬ 5 ∣ p + 1`), `5 + 1 = 6` forces `3 ∈ P` and locks `3`
(`∀ p ∈ P, 3 ∣ p + 1 → p = 5`), and `13 ∈ P` forces `7 ∈ P` and locks `7`
(`∀ p ∈ P, 7 ∣ p + 1 → p = 13`).

For ten 2-adic valuations `v ∈ {5,6,7,8,9,13,14,15,16,17}`, we exhibit a Lucas-certified prime
divisor `p ∣ 1 + 53 ^ (2 ^ v)` whose successor chain hits `3`, `5`, or `7`, excluding
`e % (2 ^ (v + 1)) = 2 ^ v`. Thus `32 ∣ e` splits into `e % 2048 = 1024`, `e % 4096 = 2048`,
`e % 8192 = 4096`, or `262144 ∣ e`.

Additionally, the forced simple core `{3, 5, 7, 13, 127, 211, 421} ⊆ P` excludes every remaining
prime `p ≤ 1783` from dividing `n` by subset abundancy.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one five_dvd_two_pow_add_one
  prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1 (prime_of_cert)

set_option maxRecDepth 25000 in
private theorem prime_20887 : Nat.Prime 20887 := by
  apply prime_of_cert 20887 3 [2, 3, 59, 59] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_25601 : Nat.Prime 25601 := by
  apply prime_of_cert 25601 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_36353 : Nat.Prime 36353 := by
  apply prime_of_cert 36353 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 71] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_65537 : Nat.Prime 65537 := by
  apply prime_of_cert 65537 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_786433 : Nat.Prime 786433 := by
  apply prime_of_cert 786433 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_937429 : Nat.Prime 937429 := by
  apply prime_of_cert 937429 2 [2, 2, 3, 191, 409] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_1376257 : Nat.Prime 1376257 := by
  apply prime_of_cert 1376257 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_2752513 : Nat.Prime 2752513 := by
  apply prime_of_cert 2752513 20 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_3237889 : Nat.Prime 3237889 := by
  apply prime_of_cert 3237889 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 17, 31] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_4386271 : Nat.Prime 4386271 := by
  apply prime_of_cert 4386271 6 [2, 3, 5, 7, 20887] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime_20887
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_497221633 : Nat.Prime 497221633 := by
  apply prime_of_cert 497221633 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 281] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_983826433 : Nat.Prime 983826433 := by
  apply prime_of_cert 983826433 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 139] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_78455307869 : Nat.Prime 78455307869 := by
  apply prime_of_cert 78455307869 2 [2, 2, 7, 7, 7, 61, 937429] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime_937429
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_3206568320177992037683 : Nat.Prime 3206568320177992037683 := by
  apply prime_of_cert 3206568320177992037683 2 [2, 3, 1553, 4386271, 78455307869] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime_4386271
    | exact prime_78455307869
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_3283525959862263846587393 : Nat.Prime 3283525959862263846587393 := by
  apply prime_of_cert 3283525959862263846587393 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3206568320177992037683] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime_3206568320177992037683
    | norm_num

private theorem square_residue53 (p k : ℕ) :
    53 ^ (2 ^ k) % p = ((fun x : ℕ => (x * x) % p)^[k]) (53 % p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      53 ^ (2 ^ (k + 1)) % p = ((53 ^ (2 ^ k) % p) * (53 ^ (2 ^ k) % p)) % p := by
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
private theorem exponent_gap53 {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 53 ^ e * ∏ p ∈ P, p)
    (ha4 : a % 4 = 2) (h13P : 13 ∈ P) (h32 : e % 32 = 0) :
    e % 2048 = 1024 ∨ e % 4096 = 2048 ∨ e % 8192 = 4096 ∨ 262144 ∣ e := by
  have hnz : ∀ {c : ℕ}, c ≠ 53 → c ∉ ({53} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨child, seed2, unique, lock2, _, _, seed, _⟩ := facts hP
    (prime_dvd_prime_pow (e := e) (by norm_num : Nat.Prime 53)) E
  have h5m : 5 ∣ 2 ^ a + 1 := five_dvd_two_pow_add_one ha4
  have h5P : 5 ∈ P := seed2 5 (by norm_num) (by decide) (hnz (by decide)) h5m
  have hc5 : ∀ p ∈ P, ¬ 5 ∣ p + 1 := lock2 5 (by norm_num) (by decide) (hnz (by decide)) h5m
  have three (p : ℕ) (h3 : 3 ∣ p + 1) (hne : p ≠ 5) : p ∉ P :=
    fun hp => hne (unique 3 (by norm_num) (by decide) (hnz (by decide)) p hp 5 h5P h3 (by decide))
  have five (p : ℕ) (hd : 5 ∣ p + 1) : p ∉ P :=
    fun hp => hc5 p hp hd
  have seven (p : ℕ) (h7 : 7 ∣ p + 1) (hne : p ≠ 13) : p ∉ P :=
    fun hp => hne (unique 7 (by norm_num) (by decide) (hnz (by decide)) p hp 13 h13P h7 (by decide))
  have chain (q p : ℕ) (hq : q.Prime) (hqk : q ≠ 2 ∧ q ≠ 53) (hd : q ∣ p + 1)
      (absent : q ∉ P) : p ∉ P := fun hp =>
    absent (child q hq hqk.1 (hnz hqk.2) p hp hd)
  have reject (v p : ℕ) (hp : p.Prime) (hk : p ≠ 2 ∧ p ≠ 53)
      (res : ((1 % p) + ((fun x : ℕ => (x * x) % p)^[v]) (53 % p)) % p = 0)
      (absent : p ∉ P) : e % (2 * 2 ^ v) ≠ 2 ^ v := by
    intro he
    have hd : p ∣ 1 + 53 ^ (2 ^ v) := Nat.dvd_iff_mod_eq_zero.mpr (by
      rw [Nat.add_mod, square_residue53]; exact res)
    exact absent (seed p hp hk.1 (hnz hk.2)
      (hd.trans (one_add_pow_dvd_of_odd_mul (z := 53) he)))
  have h5 : e % 64 ≠ 32 := reject 5 3283525959862263846587393 prime_3283525959862263846587393 ⟨by decide, by decide⟩
    (by decide +kernel) (three _ (by norm_num) (by decide))
  have h6 : e % 128 ≠ 64 := reject 6 3237889 prime_3237889 ⟨by decide, by decide⟩
    (by decide +kernel) (five _ (by norm_num))
  have h7 : e % 256 ≠ 128 := reject 7 257 (by norm_num) ⟨by decide, by decide⟩
    (by decide +kernel) (three _ (by norm_num) (by decide))
  have h8 : e % 512 ≠ 256 := reject 8 36353 prime_36353 ⟨by decide, by decide⟩
    (by decide +kernel) (three _ (by norm_num) (by decide))
  have h9 : e % 1024 ≠ 512 := reject 9 25601 prime_25601 ⟨by decide, by decide⟩
    (by decide +kernel) (three _ (by norm_num) (by decide))
  have h13 : e % 16384 ≠ 8192 := reject 13 497221633 prime_497221633 ⟨by decide, by decide⟩
    (by decide +kernel) (seven _ (by norm_num) (by decide))
  have h14 : e % 32768 ≠ 16384 := reject 14 65537 prime_65537 ⟨by decide, by decide⟩
    (by decide +kernel) (three _ (by norm_num) (by decide))
  have h15 : e % 65536 ≠ 32768 := reject 15 2752513 prime_2752513 ⟨by decide, by decide⟩
    (by decide +kernel)
    (chain 1376257 2752513 prime_1376257 ⟨by decide, by decide⟩ (by norm_num)
      (chain 1231 1376257 (by norm_num) ⟨by decide, by decide⟩ (by norm_num) (seven _ (by norm_num) (by decide))))
  have h16 : e % 131072 ≠ 65536 := reject 16 983826433 prime_983826433 ⟨by decide, by decide⟩
    (by decide +kernel) (chain 173 983826433 (by norm_num) ⟨by decide, by decide⟩ (by norm_num) (three _ (by norm_num) (by decide)))
  have h17 : e % 262144 ≠ 131072 := reject 17 786433 prime_786433 ⟨by decide, by decide⟩
    (by decide +kernel) (chain 11 786433 (by norm_num) ⟨by decide, by decide⟩ (by norm_num) (three _ (by norm_num) (by decide)))
  by_cases hx10 : e % 2048 = 1024
  · exact Or.inl hx10
  by_cases hx11 : e % 4096 = 2048
  · exact Or.inr (Or.inl hx11)
  by_cases hx12 : e % 8192 = 4096
  · exact Or.inr (Or.inr (Or.inl hx12))
  right; right; right
  have d5 : 32 ∣ e := Nat.dvd_iff_mod_eq_zero.mpr h32
  have d6 : 64 ∣ e := next_power d5 h5
  have d7 : 128 ∣ e := next_power d6 h6
  have d8 : 256 ∣ e := next_power d7 h7
  have d9 : 512 ∣ e := next_power d8 h8
  have d10 : 1024 ∣ e := next_power d9 h9
  have d11 : 2048 ∣ e := next_power d10 hx10
  have d12 : 4096 ∣ e := next_power d11 hx11
  have d13 : 8192 ∣ e := next_power d12 hx12
  have d14 : 16384 ∣ e := next_power d13 h13
  have d15 : 32768 ∣ e := next_power d14 h14
  have d16 : 65536 ∣ e := next_power d15 h15
  have d17 : 131072 ∣ e := next_power d16 h16
  exact next_power d17 h17

private theorem subset_abundancy_kill {a e : ℕ} {P S : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) = 2 ^ (a + 1) * 53 ^ e * ∏ q ∈ P, q)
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
  have hker_lt : 2 ^ a * 53 ^ e < (2 ^ a + 1) * (1 + 53 ^ e) := by
    have h2pos : 0 < 2 ^ a := by positivity
    have h53pos : 0 < 53 ^ e := by positivity
    nlinarith
  have hpos_rhs : 0 < (2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q := Nat.mul_pos hS_pos hrem_pos
  have hlt : (2 ^ a * 53 ^ e) * ((2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q) <
      ((2 ^ a + 1) * (1 + 53 ^ e)) * ((∏ q ∈ S, (q + 1)) * ∏ q ∈ P \ S, (q + 1)) := by
    calc (2 ^ a * 53 ^ e) * ((2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q)
        < ((2 ^ a + 1) * (1 + 53 ^ e)) * ((2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q) :=
          Nat.mul_lt_mul_of_pos_right hker_lt hpos_rhs
      _ ≤ ((2 ^ a + 1) * (1 + 53 ^ e)) * ((∏ q ∈ S, (q + 1)) * ∏ q ∈ P \ S, (q + 1)) :=
          Nat.mul_le_mul_left _ hprod_le
  have hEq : ((2 ^ a + 1) * (1 + 53 ^ e)) * ((∏ q ∈ S, (q + 1)) * ∏ q ∈ P \ S, (q + 1)) =
      (2 ^ a * 53 ^ e) * ((2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q) := by
    calc ((2 ^ a + 1) * (1 + 53 ^ e)) * ((∏ q ∈ S, (q + 1)) * ∏ q ∈ P \ S, (q + 1))
        = (2 ^ a + 1) * (1 + 53 ^ e) * ((∏ q ∈ P \ S, (q + 1)) * ∏ q ∈ S, (q + 1)) := by ring
      _ = 2 ^ (a + 1) * 53 ^ e * ((∏ q ∈ P \ S, q) * ∏ q ∈ S, q) := E
      _ = (2 ^ a * 53 ^ e) * ((2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q) := by rw [pow_succ]; ring
  omega

private theorem subset_abundancy_list_kill {a e : ℕ} {P : Finset ℕ} {L : List ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) = 2 ^ (a + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hnd : L.Nodup)
    (hLP : ∀ q ∈ L, q ∈ P)
    (hab : 2 * (L.map (fun q => q)).prod ≤ (L.map (fun q => q + 1)).prod) : False := by
  refine subset_abundancy_kill hP E (fun q hq => hLP q (List.mem_toFinset.mp hq)) ?_
  rw [List.prod_toFinset (fun q => q) hnd, List.prod_toFinset (fun q => q + 1) hnd]
  exact hab

private def baseS : List ℕ := [3, 5, 7, 13, 127, 211, 421]

private theorem baseS_nodup : baseS.Nodup := by
  simp only [baseS, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
  norm_num

private theorem baseS_prod : (baseS.map (fun q => q)).prod = 15399298005 := by
  unfold baseS; norm_num

private theorem baseS_succ_prod : (baseS.map (fun q => q + 1)).prod = 30781341696 := by
  unfold baseS; norm_num

private theorem arith_barS {p : ℕ} (hple : p ≤ 1783) :
    2 * (p * 15399298005) ≤ (p + 1) * 30781341696 := by omega

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    64 ≤ padicValNat 2 n → n.factorization 53 % 2048 = 1024 →
    13 ∣ n → 127 ∣ n → 211 ∣ n → 421 ∣ n → ¬ 103 ∣ n →
    (∀ p : ℕ, p.Prime → p ≤ 1783 → p ∉ ([2, 3, 5, 7, 13, 53, 127, 211, 421] : List ℕ) → ¬ p ∣ n) →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    64 ≤ padicValNat 2 n → n.factorization 53 % 4096 = 2048 →
    13 ∣ n → 127 ∣ n → 211 ∣ n → 421 ∣ n → ¬ 103 ∣ n →
    (∀ p : ℕ, p.Prime → p ≤ 1783 → p ∉ ([2, 3, 5, 7, 13, 53, 127, 211, 421] : List ℕ) → ¬ p ∣ n) →
    padicValNat 2 n ≤ A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    64 ≤ padicValNat 2 n → n.factorization 53 % 8192 = 4096 →
    13 ∣ n → 127 ∣ n → 211 ∣ n → 421 ∣ n → ¬ 103 ∣ n →
    (∀ p : ℕ, p.Prime → p ≤ 1783 → p ∉ ([2, 3, 5, 7, 13, 53, 127, 211, 421] : List ℕ) → ¬ p ∣ n) →
    padicValNat 2 n ≤ A

def H4 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    64 ≤ padicValNat 2 n → 262144 ∣ n.factorization 53 →
    13 ∣ n → 127 ∣ n → 211 ∣ n → 421 ∣ n → ¬ 103 ∣ n →
    (∀ p : ℕ, p.Prime → p ≤ 1783 → p ∉ ([2, 3, 5, 7, 13, 53, 127, 211, 421] : List ℕ) → ¬ p ∣ n) →
    padicValNat 2 n ≤ A

section
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max A1 (max A2 (max A3 A4)), ?_⟩
  intro n hn hS ha4 ha20 ha28 hm64 he32 h13 h127 h211 h421 hn103
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨h53n, hs⟩ := simple_of_unique_repeated hn0 hS
  have h53pf : 53 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h53n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h53pf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have memP_raw : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 53 → p ∣ n →
      p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ)) := by
    intro p hp hp2 hp53 hpn
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩⟩,
      by simpa using hp53⟩
  generalize hPdef : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ)) = P at hP E memP_raw
  have hnz : ∀ {c : ℕ}, c ≠ 53 → c ∉ ({53} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨child, seed2, _, _, _, _, _, _⟩ := facts hP
    (prime_dvd_prime_pow (e := n.factorization 53) (by norm_num : Nat.Prime 53)) E
  have h5P : 5 ∈ P := seed2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (five_dvd_two_pow_add_one ha4)
  have h3P : 3 ∈ P := child 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5 h5P (by norm_num)
  have h13P : 13 ∈ P := memP_raw 13 (by norm_num) (by norm_num) (by norm_num) h13
  have h7P : 7 ∈ P := child 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 h13P (by norm_num)
  have h127P : 127 ∈ P := memP_raw 127 (by norm_num) (by norm_num) (by norm_num) h127
  have h211P : 211 ∈ P := memP_raw 211 (by norm_num) (by norm_num) (by norm_num) h211
  have h421P : 421 ∈ P := memP_raw 421 (by norm_num) (by norm_num) (by norm_num) h421
  have hbar : ∀ p : ℕ, p.Prime → p ≤ 1783 → p ∉ ([2, 3, 5, 7, 13, 53, 127, 211, 421] : List ℕ) → ¬ p ∣ n := by
    intro p hp hple hpnot hpn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hpnot
    obtain ⟨ne2, ne3, ne5, ne7, ne13, ne53, ne127, ne211, ne421⟩ := hpnot
    have hpP : p ∈ P := memP_raw p hp ne2 ne53 hpn
    have hpnotS : p ∉ baseS := by
      simp only [baseS, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨ne3, ne5, ne7, ne13, ne127, ne211, ne421⟩
    have hLPS : ∀ q ∈ p :: baseS, q ∈ P := by
      intro q hq
      simp only [baseS, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    refine subset_abundancy_list_kill hP E (List.nodup_cons.mpr ⟨hpnotS, baseS_nodup⟩) hLPS ?_
    simp only [List.map_cons, List.prod_cons, baseS_prod, baseS_succ_prod]
    exact arith_barS hple
  rcases exponent_gap53 hP E ha4 h13P he32 with he1 | he2 | he3 | he4
  · exact (h1 n hn hS ha4 ha20 ha28 hm64 he1 h13 h127 h211 h421 hn103 hbar).trans (Nat.le_max_left _ _)
  · exact (h2 n hn hS ha4 ha20 ha28 hm64 he2 h13 h127 h211 h421 hn103 hbar).trans
      ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
  · exact (h3 n hn hS ha4 ha20 ha28 hm64 he3 h13 h127 h211 h421 hn103 hbar).trans
      ((Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)))
  · exact (h4 n hn hS ha4 ha20 ha28 hm64 he4 h13 h127 h211 h421 hn103 hbar).trans
      ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)))

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H3_R1
