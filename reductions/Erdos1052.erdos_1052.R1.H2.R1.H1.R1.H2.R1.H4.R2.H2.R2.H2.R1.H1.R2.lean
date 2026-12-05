import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H1.R2
-- Uses: #350499, #350518
-- A related fixed-stage residue upgrade is t_dyadic_upgrade in the reduction
-- Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H1.R2.H2.R1.
-- A finite chain of pure binary supplier edges starting at 823 must end
-- at a supplier which also feeds a distinct odd prime.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

-- uses note #350499
set_option maxHeartbeats 2000000 in
lemma dyadic_edge (q p k : ℕ) (hq : q % 15 = 13)
    (hp : p.Prime) (hp5 : p ≠ 5) (hp3 : p % 3 = 1)
    (hedge : p + 1 = 2 ^ k * q) :
    k % 4 = 3 ∧ p % 15 = 13 ∧ p % 4 = 3 := by
  have hpmod5 : p % 5 ≠ 0 := by
    intro h
    exact hp5 ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) hp).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
  have hk : k = 4 * (k / 4) + k % 4 := by omega
  have hm := congrArg (fun x : ℕ => x % 15) hedge
  rw [hk, pow_add, pow_mul] at hm
  norm_num [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hq] at hm
  have hr : k % 4 < 4 := Nat.mod_lt _ (by decide)
  have hp15 : p % 15 < 15 := Nat.mod_lt _ (by decide)
  have h3 : (p % 15) % 3 = 1 := by omega
  have h5 : (p % 15) % 5 ≠ 0 := by omega
  have both : k % 4 = 3 ∧ p % 15 = 13 := by
    generalize hs : k % 4 = s at *
    generalize ht : p % 15 = t at *
    interval_cases s <;> norm_num at hm <;> omega
  have hk3 : 3 ≤ k := by omega
  have hd : 4 ∣ 2 ^ k := by
    exact Nat.pow_dvd_pow 2 (by omega : 2 ≤ k)
  have hdp : 4 ∣ p + 1 := by rw [hedge]; exact dvd_mul_of_dvd_left hd q
  exact ⟨both.1, both.2, by omega⟩

-- uses note #350518
lemma balance_mod_three {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1) * (23^e+1) * ∏ p ∈ P, (p+1) =
      2^(a+1) * 23^e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) (p : ℕ) (hp : p ∈ P) (hgt : 5 < p) : p % 3 = 1 := by
  have hf := facts hP (prime_dvd_prime_pow (e := e) (by norm_num : Nat.Prime 23)) E
  have h5 : 5 ∈ P := hf.2.1 5 (by norm_num) (by norm_num) (by simp)
    (five_dvd_two_pow_add_one ha)
  have hn : ¬ 3 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) (hP p hp).1).mp hd
    omega
  have hs : ¬ 3 ∣ p+1 := by
    intro hd
    have := hf.2.2.1 3 (by norm_num) (by norm_num) (by simp)
      5 h5 p hp (by norm_num) hd
    omega
  omega


-- The locked-prime argument follows the predecessor reduction in PR 65505.
-- The following seven higher valuation certificates use new prime factors.
/- Binary modular exponentiation and successor-chain exclusions adapted from the method of 7fff-zip in PR 65505. -/
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one five_dvd_two_pow_add_one
  prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1 (prime_of_cert)


set_option maxRecDepth 40000 in
private theorem dyPrime_3029763883009 : Nat.Prime 3029763883009 := by
  apply prime_of_cert 3029763883009 7 (List.replicate 26 2 ++ [3, 101, 149]) (by decide +kernel)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 40000 in
private theorem dyPrime_19378892439553 : Nat.Prime 19378892439553 := by
  apply prime_of_cert 19378892439553 5 (List.replicate 37 2 ++ [3, 47]) (by decide +kernel)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 40000 in
private theorem dyPrime_39582418599937 : Nat.Prime 39582418599937 := by
  apply prime_of_cert 39582418599937 5 (List.replicate 42 2 ++ List.replicate 2 3) (by decide +kernel)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 40000 in
private theorem dyPrime_59141 : Nat.Prime 59141 := by
  apply prime_of_cert 59141 3 (List.replicate 2 2 ++ [5, 2957]) (by decide +kernel)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 40000 in
private theorem dyPrime_325131085891502081 : Nat.Prime 325131085891502081 := by
  apply prime_of_cert 325131085891502081 15 (List.replicate 40 2 ++ [5, 59141]) (by decide +kernel)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl <;> first
    | exact dyPrime_59141
    | norm_num

set_option maxRecDepth 40000 in
private theorem dyPrime_6597069766657 : Nat.Prime 6597069766657 := by
  apply prime_of_cert 6597069766657 5 (List.replicate 41 2 ++ [3]) (by decide +kernel)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 40000 in
private theorem dyPrime_7193 : Nat.Prime 7193 := by
  apply prime_of_cert 7193 3 (List.replicate 3 2 ++ [29, 31]) (by decide +kernel)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 40000 in
private theorem dyPrime_14387 : Nat.Prime 14387 := by
  apply prime_of_cert 14387 2 ([2, 7193]) (by decide +kernel)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl <;> first
    | exact dyPrime_7193
    | norm_num

set_option maxRecDepth 40000 in
private theorem dyPrime_210115898638337 : Nat.Prime 210115898638337 := by
  apply prime_of_cert 210115898638337 3 (List.replicate 23 2 ++ [1741, 14387]) (by decide +kernel)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl <;> first
    | exact dyPrime_14387
    | norm_num

set_option maxRecDepth 40000 in
private theorem dyPrime_180143985094819841 : Nat.Prime 180143985094819841 := by
  apply prime_of_cert 180143985094819841 6 (List.replicate 55 2 ++ [5]) (by decide +kernel)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl <;> first
    | norm_num

private theorem dyadicSquareResidue (p k : ℕ) :
    23 ^ (2 ^ k) % p = ((fun x : ℕ => (x * x) % p)^[k]) (23 % p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      23 ^ (2 ^ (k + 1)) % p = ((23 ^ (2 ^ k) % p) * (23 ^ (2 ^ k) % p)) % p := by
        rw [pow_succ (2 : ℕ) k, pow_mul, pow_two, Nat.mul_mod]
      _ = _ := by rw [ih, Function.iterate_succ_apply']


set_option maxRecDepth 65536 in
private theorem dyadicExclusions {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 23 ^ e * ∏ p ∈ P, p)
    (ha4 : a % 4 = 2) (h13P : 13 ∈ P) :
    ∀ v ∈ ([22, 25, 31, 38, 39, 40, 50] : List ℕ), e % (2 * 2 ^ v) ≠ 2 ^ v := by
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
      rw [Nat.add_mod, dyadicSquareResidue]; exact res)
    exact absent (seed p hp hk.1 (hnz hk.2)
      (hd.trans (one_add_pow_dvd_of_odd_mul (z := 23) he)))

  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply reject 22 210115898638337 dyPrime_210115898638337 ⟨by norm_num, by norm_num⟩ (by decide +kernel)
    exact (three 210115898638337 (by decide) (by decide))
  · apply reject 25 3029763883009 dyPrime_3029763883009 ⟨by norm_num, by norm_num⟩ (by decide +kernel)
    exact (five 3029763883009 (by decide))
  · apply reject 31 19378892439553 dyPrime_19378892439553 ⟨by norm_num, by norm_num⟩ (by decide +kernel)
    exact (chain 281 19378892439553 (by norm_num) ⟨by norm_num, by norm_num⟩ (by decide) (three 281 (by decide) (by decide)))
  · apply reject 38 39582418599937 dyPrime_39582418599937 ⟨by norm_num, by norm_num⟩ (by decide +kernel)
    exact (chain 163 39582418599937 (by norm_num) ⟨by norm_num, by norm_num⟩ (by decide) (chain 41 163 (by norm_num) ⟨by norm_num, by norm_num⟩ (by decide) (three 41 (by decide) (by decide))))
  · apply reject 39 325131085891502081 dyPrime_325131085891502081 ⟨by norm_num, by norm_num⟩ (by decide +kernel)
    exact (three 325131085891502081 (by decide) (by decide))
  · apply reject 40 6597069766657 dyPrime_6597069766657 ⟨by norm_num, by norm_num⟩ (by decide +kernel)
    exact (seven 6597069766657 (by decide) (by decide))
  · apply reject 50 180143985094819841 dyPrime_180143985094819841 ⟨by norm_num, by norm_num⟩ (by decide +kernel)
    exact (three 180143985094819841 (by decide) (by decide))

/-- The two lowest admissible exponents give composite candidates above 823. -/
theorem first_dyadic_supplier {p k : ℕ} (hp : p.Prime) (hk : k % 4 = 3)
    (h : p + 1 = 2 ^ k * 823) : 11 ≤ k ∧ 1685503 ≤ p := by
  have h11 : 11 ≤ k := by
    by_contra! hsmall
    have cases : k = 3 ∨ k = 7 := by omega
    rcases cases with rfl | rfl
    · norm_num at h
      have : p = 6583 := by omega
      subst p
      exact Nat.not_prime_of_dvd_of_lt (by decide : 29 ∣ 6583) (by decide) (by decide) hp
    · norm_num at h
      have : p = 105343 := by omega
      subst p
      exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 105343) (by decide) (by decide) hp
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h11
  norm_num at hpow
  exact ⟨h11, by omega⟩

/-- The first prime congruent to one modulo three whose successor is divisible
by 823 is 21397. Only the lower bound is needed. -/
theorem direct_supplier_floor {p : ℕ} (hp : p.Prime) (hlarge : 823 < p)
    (h3 : p % 3 = 1) (hd : 823 ∣ p + 1) : 21397 ≤ p := by
  obtain ⟨d, hd⟩ := hd
  by_contra! hsmall
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (Nat.ne_of_gt (lt_trans (by decide : 2 < 823) hlarge)))
  have hdlt : d < 26 := by
    by_contra! hlargeD
    have hprod := Nat.mul_le_mul_left 823 hlargeD
    clear hp hodd h3 hlarge
    omega
  have residues : ∀ i : Fin 26, (823 * i.val) % 2 = 0 → (823 * i.val) % 3 = 2 →
      i.val = 2 ∨ i.val = 8 ∨ i.val = 14 ∨ i.val = 20 := by decide
  have h2d : (823*d) % 2 = 0 := by rw [← hd]; clear hd; omega
  have h3d : (823*d) % 3 = 2 := by rw [← hd]; clear hd; omega
  rcases residues ⟨d,hdlt⟩ h2d h3d with hd2 | hd8 | hd14 | hd20
  · change d = 2 at hd2
    subst d
    have heq : p = 1645 := by clear h3 hodd; omega
    exact Nat.not_prime_of_dvd_of_lt (heq ▸ (by decide : 5 ∣ 1645)) (by decide) (by omega) hp
  · change d = 8 at hd8
    subst d
    have heq : p = 6583 := by clear h3 hodd; omega
    exact Nat.not_prime_of_dvd_of_lt (heq ▸ (by decide : 29 ∣ 6583)) (by decide) (by omega) hp
  · change d = 14 at hd14
    subst d
    have heq : p = 11521 := by clear h3 hodd; omega
    exact Nat.not_prime_of_dvd_of_lt (heq ▸ (by decide : 41 ∣ 11521)) (by decide) (by omega) hp
  · change d = 20 at hd20
    subst d
    have heq : p = 16459 := by clear h3 hodd; omega
    exact Nat.not_prime_of_dvd_of_lt (heq ▸ (by decide : 109 ∣ 16459)) (by decide) (by omega) hp

lemma mixed_endpoint {a e n : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hnP : ∀ p ∈ P, p ∣ n)
    (E : (2^a+1) * (23^e+1) * ∏ p ∈ P, (p+1) = 2^(a+1) * 23^e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) (he : e % 64 = 0) (h823 : 823 ∈ P) :
    ∃ q p : ℕ, 823 ≤ q ∧ (q = 823 ∨ 1685503 ≤ q) ∧ q ∈ P ∧ q % 15 = 13 ∧ q % 4 = 3 ∧
      Relation.ReflTransGen
        (fun x y : ℕ => y.Prime ∧ y ∣ n ∧ x < y ∧ ∃ k : ℕ, y+1 = 2^k*x) 823 q ∧
      p ∈ P ∧ q < p ∧ p % 3 = 1 ∧ q ∣ p+1 ∧
      ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ r ∣ p+1 ∧ (r = 23 ∨ r ∈ P) := by
  classical
  let edge := fun x y : ℕ => y.Prime ∧ y ∣ n ∧ x < y ∧ ∃ k : ℕ, y+1 = 2^k*x
  let F := P.filter fun q => 823 ≤ q ∧ (q = 823 ∨ 1685503 ≤ q) ∧ q % 15 = 13 ∧ q % 4 = 3 ∧ Relation.ReflTransGen edge 823 q
  have hbase : 823 ∈ F := Finset.mem_filter.mpr ⟨h823, by decide, Or.inl rfl, by decide, by decide, .refl⟩
  let q := F.max' ⟨823,hbase⟩
  have hqF : q ∈ F := Finset.max'_mem _ _
  obtain ⟨hqP, hq823, hgap, hq15, hq4, hreach⟩ := Finset.mem_filter.mp hqF
  have hq := (hP q hqP).1
  have hq2 : q ≠ 2 := by omega
  have seed_exclusion : ∀ b t : ℕ, t % 2 = 0 → ¬ q ∣ b^t + 1 := by
    intro b t ht hd
    have h4 := mod_four_of_dvd_one_add_pow_even hq hq2 (Nat.even_iff.mpr ht)
      (by simpa [add_comm] using hd)
    omega
  have hin : q ∣ (2^a+1) * (23^e+1) * ∏ p ∈ P, (p+1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun x : ℕ => x) hqP).mul_left _
  rcases hq.dvd_mul.mp hin with hseeds | hprod
  · rcases hq.dvd_mul.mp hseeds with hd | hd
    · exact False.elim (seed_exclusion 2 a (by omega) hd)
    · exact False.elim (seed_exclusion 23 e (by omega) hd)
  obtain ⟨p, hpP, hd⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hprod
  have hp := (hP p hpP).1
  have hqle := Nat.le_of_dvd (Nat.succ_pos p) hd
  have hplt : q < p := by
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (hP p hpP).2)
    have hqo := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    by_contra h
    have hpeq : p = q := by omega
    have h1 : q ∣ 1 := (Nat.dvd_add_iff_right (dvd_refl q)).mpr (by simpa only [hpeq] using hd)
    have := Nat.le_of_dvd (by decide : 0 < 1) h1
    omega
  have hp3 := balance_mod_three hP E ha p hpP (by omega)
  obtain ⟨d, hed⟩ := hd
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd d with ⟨k,hk⟩ | ⟨r,hr,hrd,hodd⟩
  · have hedge : p+1 = 2^k*q := by rw [hed,hk,mul_comm]
    obtain ⟨hk3, hp15, hp4⟩ := dyadic_edge q p k hq15 hp (by omega) hp3 hedge
    have hpbound : 1685503 ≤ p := by
      rcases hgap with hbase | hlarge
      · exact (first_dyadic_supplier hp hk3 (by simpa [hbase] using hedge)).2
      · omega
    have hpF : p ∈ F := Finset.mem_filter.mpr ⟨hpP, by omega, Or.inr hpbound, hp15, hp4,
      hreach.tail ⟨hp, hnP p hpP, hplt, k, hedge⟩⟩
    have := Finset.le_max' F p hpF
    change p ≤ q at this
    omega
  · have hr2 : r ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
    have hrdp : r ∣ p+1 := by rw [hed]; exact dvd_mul_of_dvd_right hrd q
    have hf := facts hP (prime_dvd_prime_pow (e := e) (by norm_num : Nat.Prime 23)) E
    have hrq : r ≠ q := by
      intro hrq
      have hqd : q ∣ d := by simpa only [hrq] using hrd
      have hsq := hf.2.2.2.2.2.1 q hq hq2 (by simp; omega) p hpP
      apply hsq
      rw [hed]
      exact Nat.mul_dvd_mul_left q hqd
    have hrt : r = 23 ∨ r ∈ P := by
      by_cases hr23 : r = 23
      · exact Or.inl hr23
      · exact Or.inr (hf.1 r hr hr2 (by simpa using hr23) p hpP hrdp)
    exact ⟨q, p, hq823, hgap, hqP, hq15, hq4, hreach, hpP, hplt, hp3, ⟨d,hed⟩,
      r, hr, hr2, hrq, hrdp, hrt⟩

/-- A mixed supplier paying both the chain prime and the repeated prime 23. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    64 ≤ padicValNat 2 n → n.factorization 23 % 64 = 0 → 13 ∣ n →
    103 ∣ n → 367 ∣ n → 823 ∣ n → ¬ 127 ∣ n → ¬ 1471 ∣ n →
    (∀ v ∈ ([22, 25, 31, 38, 39, 40, 50] : List ℕ), n.factorization 23 % (2 * 2 ^ v) ≠ 2 ^ v) →
    ∀ q p : ℕ, 823 ≤ q → (q = 823 ∨ 1685503 ≤ q) → 21397 ≤ p → q.Prime → q ∣ n → q % 15 = 13 → q % 4 = 3 →
    Relation.ReflTransGen
      (fun x y : ℕ => y.Prime ∧ y ∣ n ∧ x < y ∧ ∃ k : ℕ, y+1 = 2^k*x) 823 q →
    p.Prime → p ∣ n → q < p → p % 3 = 1 → q ∣ p+1 → 23 ∣ p+1 → padicValNat 2 n ≤ A

/-- A mixed supplier paying two distinct simple odd primes, without paying 23. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    64 ≤ padicValNat 2 n → n.factorization 23 % 64 = 0 → 13 ∣ n →
    103 ∣ n → 367 ∣ n → 823 ∣ n → ¬ 127 ∣ n → ¬ 1471 ∣ n →
    (∀ v ∈ ([22, 25, 31, 38, 39, 40, 50] : List ℕ), n.factorization 23 % (2 * 2 ^ v) ≠ 2 ^ v) →
    ∀ q p : ℕ, 823 ≤ q → (q = 823 ∨ 1685503 ≤ q) → 21397 ≤ p → q.Prime → q ∣ n → q % 15 = 13 → q % 4 = 3 →
    Relation.ReflTransGen
      (fun x y : ℕ => y.Prime ∧ y ∣ n ∧ x < y ∧ ∃ k : ℕ, y+1 = 2^k*x) 823 q →
    p.Prime → p ∣ n → q < p → p % 3 = 1 → q ∣ p+1 → ¬ 23 ∣ p+1 →
    ∀ r : ℕ, r.Prime → r ∣ n → r ≠ 2 → r ≠ 23 → r ≠ q → r ∣ p+1 →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hs ha ha20 ha28 h64 he h13 h103 h367 h823 hn127 hn1471
  have hn0 := hn.2.ne'
  obtain ⟨h23, hsimple⟩ := simple_of_unique_repeated hn0 hs
  have h23pf : 23 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h23, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h23pf (by norm_num) hsimple
  rw [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1 (23 ^ n.factorization 23)] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
  have hPdvd : ∀ p ∈ P, p ∣ n := fun _ hp =>
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).2.1
  have h823P : 823 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
    ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, h823, hn0⟩⟩, by decide⟩
  have h13P : 13 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
    ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, h13, hn0⟩⟩, by decide⟩
  have hval := dyadicExclusions (a := padicValNat 2 n) (e := n.factorization 23) hP (by simpa only [Nat.add_comm 1 (23 ^ n.factorization 23)] using E) ha h13P
  obtain ⟨q,p,hbound,hgap,hq,hq15,hq4,hreach,hp,hlt,hp3,hd,r,hr,hr2,hrq,hrd,hrP⟩ :=
    mixed_endpoint hP hPdvd E ha he h823P
  have hpmin : 21397 ≤ p := by
    rcases hgap with heq | hlarge
    · subst q
      exact direct_supplier_floor (hP p hp).1 hlt hp3 hd
    · exact (show 21397 ≤ 1685503 by decide).trans (hlarge.trans (Nat.le_of_lt hlt))
  by_cases h23p : 23 ∣ p+1
  · exact (hA n hn hs ha ha20 ha28 h64 he h13 h103 h367 h823 hn127 hn1471 hval q p
      hbound hgap hpmin (hP q hq).1 (hPdvd q hq) hq15 hq4 hreach (hP p hp).1
      (hPdvd p hp) hlt hp3 hd h23p).trans (Nat.le_max_left _ _)
  · have hr23 : r ≠ 23 := fun h => h23p (by simpa only [h] using hrd)
    exact (hB n hn hs ha ha20 ha28 h64 he h13 h103 h367 h823 hn127 hn1471 hval q p
      hbound hgap hpmin (hP q hq).1 (hPdvd q hq) hq15 hq4 hreach (hP p hp).1
      (hPdvd p hp) hlt hp3 hd h23p r hr (hPdvd r (hrP.resolve_left hr23))
      hr2 hr23 hrq hrd).trans (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H1_R2
