import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
The fixed odd support of the fifth unitary-perfect number gives a pure Mersenne
path problem when the remaining primes all exceed 262144. This proof uses the
merged `master_gen` and `tail_bound` lemmas for the path product.
-/

namespace WallFiveResidual

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def wall : Finset ℕ := {3, 7, 11, 13, 19, 37, 79, 109, 157, 313}

def seed (m : ℕ) : ℕ := (2 ^ m + 1) / 262145

structure Ctx (m : ℕ) (R : Finset ℕ) : Prop where
  prime_lower : ∀ p ∈ R, p.Prime ∧ 262145 ≤ p
  m_lower : 10818 ≤ m
  cross : (2 ^ m + 1) * 524288 * ∏ p ∈ R, (p + 1) =
    2 ^ (m + 1) * 262145 * ∏ p ∈ R, p
  balance : seed m * ∏ p ∈ R, (p + 1) = 2 ^ (m - 18) * ∏ p ∈ R, p

set_option maxHeartbeats 2000000 in
theorem normalize {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4)
    (hm : padicValNat 2 n % 36 = 18) (hbig : 10818 ≤ padicValNat 2 n)
    (hW : ∀ p ∈ wall, p ∣ n)
    (hLarge : ∀ q ∈ n.primeFactors, q ∉ insert 2 (insert 5 wall) → 262145 ≤ q) :
    ∃ R, Ctx (padicValNat 2 n) R := by
  let m := padicValNat 2 n
  change m % 36 = 18 at hm
  change 10818 ≤ m at hbig
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
  let R := P \ wall
  obtain ⟨h5, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  have hp5 : Nat.Prime 5 := by decide
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp5, h5, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h5mem (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  change (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
    2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p at E
  have hWall : ∀ p ∈ wall, p.Prime ∧ p ≠ 2 ∧ p ≠ 5 := by decide +kernel
  have hWP : wall ⊆ P := by
    intro p hp
    obtain ⟨hprime, hp2, hp5⟩ := hWall p hp
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr
      ⟨hprime, hW p hp, hn.2.ne'⟩⟩, by simpa using hp5⟩
  have hR : ∀ p ∈ R, p.Prime ∧ 262145 ≤ p := by
    intro p hp
    obtain ⟨hpP, hpW⟩ := mem_sdiff.mp hp
    obtain ⟨hp2, hpmem⟩ := mem_erase.mp (mem_filter.mp hpP).1
    exact ⟨(hP p hpP).1, hLarge p hpmem (by
      simp only [mem_insert, not_or]
      exact ⟨hp2, by simpa using (mem_filter.mp hpP).2, hpW⟩)⟩
  have hwall_num : (1 + 5 ^ 4) * ∏ p ∈ wall, (p + 1) = 1116648772141056000 := by
    decide +kernel
  have hwall_den : 5 ^ 4 * ∏ p ∈ wall, p = 558326515909036875 := by
    decide +kernel
  have hSp : (∏ p ∈ R, (p + 1)) * (∏ p ∈ wall, (p + 1)) = ∏ p ∈ P, (p + 1) :=
    Finset.prod_sdiff hWP
  have hS0 : (∏ p ∈ R, p) * (∏ p ∈ wall, p) = ∏ p ∈ P, p := Finset.prod_sdiff hWP
  have hFull : (2 ^ m + 1) * 1116648772141056000 * ∏ p ∈ R, (p + 1) =
      2 ^ (m + 1) * 558326515909036875 * ∏ p ∈ R, p := by
    rw [← hwall_num, ← hwall_den]
    rw [← hSp, ← hS0] at E
    linear_combination E
  have hCross : (2 ^ m + 1) * 524288 * ∏ p ∈ R, (p + 1) =
      2 ^ (m + 1) * 262145 * ∏ p ∈ R, p := by
    apply Nat.eq_of_mul_eq_mul_left (n := 2129838508875) (by decide)
    linear_combination hFull
  have hseed_dvd : 262145 ∣ 2 ^ m + 1 := by
    simpa [add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 18) hm)
  have hSeed : 262145 * seed m = 2 ^ m + 1 := Nat.mul_div_cancel' hseed_dvd
  have hBalance : seed m * ∏ p ∈ R, (p + 1) = 2 ^ (m - 18) * ∏ p ∈ R, p := by
    apply Nat.eq_of_mul_eq_mul_left (n := 262145 * 524288) (by decide)
    have hPow : 2 ^ (m + 1) = 524288 * 2 ^ (m - 18) := by
      rw [← show 19 + (m - 18) = m + 1 by omega, pow_add, show (2 : ℕ) ^ 19 = 524288 by norm_num]
    rw [← hSeed, hPow] at hCross
    linear_combination hCross
  exact ⟨R, hR, hbig, hCross, hBalance⟩

theorem Ctx.mem_of_dvd_left {m : ℕ} {R : Finset ℕ} (C : Ctx m R)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ seed m * ∏ p ∈ R, (p + 1)) : c ∈ R := by
  rw [C.balance] at hd
  rcases hc.dvd_mul.mp hd with h2 | hR
  · exact False.elim (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2)))
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hR
    rwa [(Nat.prime_dvd_prime_iff_eq hc (C.prime_lower p hp).1).mp hcp]

theorem Ctx.closed {m : ℕ} {R : Finset ℕ} (C : Ctx m R)
    {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p ∈ R) (hd : c ∣ p + 1) : c ∈ R :=
  C.mem_of_dvd_left hc hc2 ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)

theorem Ctx.clean {m : ℕ} {R : Finset ℕ} (C : Ctx m R) :
    ∀ p ∈ R, ∀ c : ℕ, c.Prime → c ∣ 262145 → ¬ c ∣ p + 1 := by
  intro p hp c hc hcD hd
  have hc2 : c ≠ 2 := by
    rintro rfl
    norm_num at hcD
  have hcR := C.closed hc hc2 hp hd
  have hcEq : c = 262145 := le_antisymm (Nat.le_of_dvd (by decide) hcD) (C.prime_lower c hcR).2
  rw [hcEq] at hc
  have h5 : 5 ∣ 262145 := ⟨52429, by norm_num⟩
  have hEq := (Nat.dvd_prime_two_le hc (by decide : 2 ≤ 5)).mp h5
  omega

end WallFiveResidual

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (tail_bound)

namespace Erdos1052FiveTail

def B (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

def T (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 3)

private theorem not_prime_of_factor {p d : ℕ} (hd : d ∣ p) (h1 : d ≠ 1) (hp : d ≠ p) :
    ¬ p.Prime := fun h => ((Nat.dvd_prime h).mp hd).elim h1 hp

/-- The only Mersenne prime in the range from `262145` up to `2^31-1` is `2^19-1`. -/
theorem pureRoot_floor {q k : ℕ} (hq : q.Prime) (hmin : 262145 ≤ q)
    (hpow : q + 1 = 2 ^ k) : q = 524287 ∨ 2147483647 ≤ q := by
  by_cases hk31 : 31 ≤ k
  · right
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hk31
    norm_num at h
    omega
  have hk19 : 19 ≤ k := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 18 by omega)
    norm_num at h'
    omega
  interval_cases k
  · left
    norm_num at hpow
    omega
  · have hq' : q = 1048575 := by norm_num at hpow; omega
    subst q
    exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hq).elim
  · have hq' : q = 2097151 := by norm_num at hpow; omega
    subst q
    exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hq).elim
  · have hq' : q = 4194303 := by norm_num at hpow; omega
    subst q
    exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hq).elim
  · have hq' : q = 8388607 := by norm_num at hpow; omega
    subst q
    exact (not_prime_of_factor (d := 47) (by decide) (by decide) (by decide) hq).elim
  · have hq' : q = 16777215 := by norm_num at hpow; omega
    subst q
    exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hq).elim
  · have hq' : q = 33554431 := by norm_num at hpow; omega
    subst q
    exact (not_prime_of_factor (d := 31) (by decide) (by decide) (by decide) hq).elim
  · have hq' : q = 67108863 := by norm_num at hpow; omega
    subst q
    exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hq).elim
  · have hq' : q = 134217727 := by norm_num at hpow; omega
    subst q
    exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hq).elim
  · have hq' : q = 268435455 := by norm_num at hpow; omega
    subst q
    exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hq).elim
  · have hq' : q = 536870911 := by norm_num at hpow; omega
    subst q
    exact (not_prime_of_factor (d := 233) (by decide) (by decide) (by decide) hq).elim
  · have hq' : q = 1073741823 := by norm_num at hpow; omega
    subst q
    exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hq).elim

theorem pureTailAbove (L : Finset ℕ) (M : ℕ) (hM : 5 ≤ M)
    (hshape : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k) (hFloor : ∀ q ∈ L, M ≤ q) :
    (∏ q ∈ L, B q) ≤ T M := by
  apply tail_bound L.card L M rfl (by omega) hFloor
  intro q hq r hr hqr
  obtain ⟨k, hk⟩ := hshape q hq
  obtain ⟨l, hl⟩ := hshape r hr
  have hkl : k < l := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have h' := Nat.pow_le_pow_right (by decide : 0 < 2) (show k + 1 ≤ l by omega)
  rw [pow_succ, hk.symm, hl.symm] at h'
  omega

end Erdos1052FiveTail

/- Improved weights along the only small Mersenne path in this branch. -/

namespace Erdos1052FiveWeights

open scoped BigOperators
open Finset Erdos1052FiveTail
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (B_anti one_add_le_B master_gen)

private def weight (p : ℕ) : ℚ :=
  if p = 524287 then 2097152 / 2097145
  else if p = 1048573 then 2097148 / 2097145
  else B p

private theorem weight_bounds {p : ℕ} (hp : p.Prime) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ B p := by
  by_cases h₀ : p = 524287
  · subst p
    norm_num [weight, B]
  by_cases h₁ : p = 1048573
  · subst p
    norm_num [weight, B]
  simpa [weight, h₀, h₁, B] using one_add_le_B hp.two_le

private theorem larger_donor {p c : ℕ} (hp : p.Prime) (hmin : 262145 ≤ p)
    (hc : Odd c) (hd : c ∣ p + 1) :
    p = 2 * c - 1 ∨ 4 * c - 1 ≤ p := by
  have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hcodd := Nat.odd_iff.mp hc
  obtain ⟨j, hj⟩ := hd
  have hjmod : (p + 1) % 2 = j % 2 := by
    rw [hj, Nat.mul_mod, hcodd, one_mul, Nat.mod_mod]
  have hjpos : j ≠ 0 := by
    intro h
    simp [h] at hj
  by_cases hjtwo : j = 2
  · left
    rw [hjtwo, mul_comm] at hj
    omega
  right
  have hfour := Nat.mul_le_mul_left c (show 4 ≤ j by omega)
  rw [mul_comm c 4] at hfour
  omega

private theorem weight_step {p c : ℕ} (hp : p.Prime) (hpmin : 262145 ≤ p)
    (hd : c ∣ p + 1) (hc : weight c ≠ B c) :
    (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
  have boundp := (weight_bounds hp).2
  by_cases h₀ : c = 524287
  · subst c
    rcases larger_donor hp hpmin (by decide) hd with h | h
    · have hp' : p = 1048573 := by omega
      subst p
      norm_num [weight]
    · calc
        (1 + 1 / (524287 : ℚ)) * weight p ≤ (1 + 1 / (524287 : ℚ)) * B p :=
          mul_le_mul_of_nonneg_left boundp (by positivity)
        _ ≤ (1 + 1 / (524287 : ℚ)) * B 2097147 :=
          mul_le_mul_of_nonneg_left (B_anti (by decide) (by omega)) (by positivity)
        _ ≤ weight 524287 := by norm_num [weight, B]
  by_cases h₁ : c = 1048573
  · subst c
    rcases larger_donor hp hpmin (by decide) hd with h | h
    · have hp' : p = 2097145 := by omega
      subst p
      have hdiv : (5 : ℕ) ∣ 2097145 := by decide
      rcases (Nat.dvd_prime hp).mp hdiv with he | he <;> omega
    · calc
        (1 + 1 / (1048573 : ℚ)) * weight p ≤ (1 + 1 / (1048573 : ℚ)) * B p :=
          mul_le_mul_of_nonneg_left boundp (by positivity)
        _ ≤ (1 + 1 / (1048573 : ℚ)) * B 4194291 :=
          mul_le_mul_of_nonneg_left (B_anti (by decide) (by omega)) (by positivity)
        _ ≤ weight 1048573 := by norm_num [weight, B]
  exact (hc (by simp [weight, h₀, h₁])).elim

private theorem bound_roots (L : Finset ℕ) (hp : ∀ q ∈ L, q.Prime ∧ 262145 ≤ q)
    (hshape : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k) :
    ∏ q ∈ L, weight q ≤ weight 524287 * T 2147483647 := by
  let R := L.erase 524287
  have hlarge (q : ℕ) (hq : q ∈ R) : 2147483647 ≤ q := by
    have hqL := mem_of_mem_erase hq
    obtain ⟨k, hk⟩ := hshape q hqL
    exact (pureRoot_floor (hp q hqL).1 (hp q hqL).2 hk).resolve_left (ne_of_mem_erase hq)
  have hrest : ∏ q ∈ R, weight q ≤ T 2147483647 := by
    calc
      ∏ q ∈ R, weight q = ∏ q ∈ R, B q := by
        refine prod_congr rfl fun q hq => ?_
        simp [weight, show q ≠ 524287 by have := hlarge q hq; omega,
          show q ≠ 1048573 by have := hlarge q hq; omega]
      _ ≤ T 2147483647 := pureTailAbove R 2147483647 (by decide)
        (fun q hq => hshape q (mem_of_mem_erase hq)) hlarge
  by_cases hsmall : 524287 ∈ L
  · rw [← mul_prod_erase L weight hsmall]
    exact mul_le_mul_of_nonneg_left hrest (by norm_num [weight])
  have hRL : R = L := erase_eq_of_notMem hsmall
  rw [hRL] at hrest
  exact hrest.trans (le_mul_of_one_le_left (by norm_num [T]) (by norm_num [weight]))

theorem impossible {a : ℕ} {P : Finset ℕ} (ha : 64 ≤ a)
    (hp : ∀ p ∈ P, p.Prime ∧ 262145 ≤ p)
    (E : (2 ^ a + 1) * 524288 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 262145 * ∏ p ∈ P, p)
    (hclean : ∀ p ∈ P, ∀ c : ℕ, c.Prime → c ∣ 262145 → ¬ c ∣ p + 1) : False := by
  have hk (c : ℕ) (hc : c.Prime) (hd : c ∣ 262145) : c ∈ (262145 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hc, hd, by decide⟩
  obtain ⟨L, hLP, hL, hlo⟩ := master_gen
    (fun p hp' => ⟨(hp p hp').1, by have := (hp p hp').2; omega⟩) hk (by decide) E weight
    (fun p hp' => weight_bounds (hp p hp').1) (fun p hp' c _ hd _ hc =>
      weight_step (hp p hp').1 (hp p hp').2 hd hc)
  have hshape (q : ℕ) (hq : q ∈ L) : ∃ k, q + 1 = 2 ^ k := by
    refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (p := 2) (by omega) ?_⟩
    intro c hc hd
    by_contra hne
    exact hclean q (hLP hq) c hc (Nat.dvd_of_mem_primeFactors (hL q hq c hc hne hd)) hd
  have hb := bound_roots L (fun p hp' => hp p (hLP hp')) hshape
  have hpow : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ a :=
    pow_le_pow_right₀ (by norm_num) ha
  have hfac : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 64 := by
    gcongr
  have hprod : 0 ≤ ∏ q ∈ L, weight q := by
    refine prod_nonneg fun q hq => le_trans ?_ (weight_bounds (hp q (hLP hq)).1).1
    positivity
  have hu : (1 + 1 / (2 : ℚ) ^ a) * (524288 / 262145) * ∏ q ∈ L, weight q ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (524288 / 262145) * (weight 524287 * T 2147483647) := by
    gcongr
  have hlt : (1 + 1 / (2 : ℚ) ^ 64) * (524288 / 262145) *
      (weight 524287 * T 2147483647) < 2 := by norm_num [weight, T]
  exact (not_lt_of_ge hlo) (hu.trans_lt hlt)

end Erdos1052FiveWeights

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  refine ⟨10817, ?_⟩
  intro n hn hS he hm hbig hW hLarge _ _ _ _ _ _
  have hLarge' : ∀ q ∈ n.primeFactors,
      q ∉ insert 2 (insert 5 WallFiveResidual.wall) → 262145 ≤ q := by
    intro q hq hqS
    apply hLarge q hq
    simpa [WallFiveResidual.wall, or_comm, or_left_comm, or_assoc] using hqS
  obtain ⟨R, C⟩ := WallFiveResidual.normalize hn hS he hm hbig
    (by simpa [WallFiveResidual.wall] using hW) hLarge'
  exact (Erdos1052FiveWeights.impossible (by omega) C.prime_lower C.cross C.clean).elim
