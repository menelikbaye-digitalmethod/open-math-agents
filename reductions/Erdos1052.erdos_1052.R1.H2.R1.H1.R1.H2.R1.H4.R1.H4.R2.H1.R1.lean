import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2

-- Credit: @sarrazola
/-!
For this unitary-perfect-number branch put a = v₂(n). We prove that a is
2u or 6u, where every prime dividing u is at least 283 and is 1 or 3 mod 8.
Thus every case with 6 < a < 566 is settled, and entire infinite families
of larger a are excluded. The two residual problems distinguish whether
13 divides the seed 2^a+1. Both keep the exceptional repeated prime.

The Aurifeuillean two-factor argument below is adapted from @Progren and
the FixedCoreTwice lemmas of the merged Erdos1052.erdos_1052.R2.H2.R5.
The finite index sieve uses the balance and unique-source lemmas of
@adammcarter. Each row below displays the primes that certify its exclusion.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one five_dvd_two_pow_add_one prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2 (exists_prime_dvd_mod3_two)

private theorem four_pow_odd_add_one_mod25 (k : ℕ) :
    (4 ^ (2 * k + 1) + 1) % 25 = (5 * (2 * k + 1)) % 25 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hstep : 4 ^ (2 * (k + 1) + 1) + 1 = 16 * (4 ^ (2 * k + 1) + 1) - 15 := by
      have h1 : 4 ^ (2 * (k + 1) + 1) = 16 * 4 ^ (2 * k + 1) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
        ring
      omega
    have hge : 15 ≤ 16 * (4 ^ (2 * k + 1) + 1) := by
      have : 1 ≤ 4 ^ (2 * k + 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    omega

private lemma not_dvd_25_two_pow_two_mul {d : ℕ} (hd : d % 2 = 1) (hd5 : ¬ 5 ∣ d) :
    ¬ 25 ∣ 2 ^ (2 * d) + 1 := by
  have hk : d = 2 * (d / 2) + 1 := by omega
  have h4 : 2 ^ (2 * d) = 4 ^ d := by
    rw [pow_mul]
    norm_num
  rw [h4, hk]
  intro h25
  have hmod : (4 ^ (2 * (d / 2) + 1) + 1) % 25 = 0 := Nat.mod_eq_zero_of_dvd h25
  rw [four_pow_odd_add_one_mod25] at hmod
  have : 5 ∣ 2 * (d / 2) + 1 := by omega
  rw [← hk] at this
  exact hd5 this

private lemma two_pow_mod3 (n : ℕ) : 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    split_ifs at ih ⊢ <;> omega

private lemma two_pow_mod5 (n : ℕ) :
    2 ^ n % 5 = match n % 4 with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp [h, Nat.add_mod]

private lemma aurifeuillean_prod (k : ℕ) :
    (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) * (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) =
      2 ^ (2 * (2 * k + 1)) + 1 := by
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  zify [show 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) + 1 by omega]
  have hsq : ((2 : ℤ) ^ (k + 1)) ^ 2 = 2 * (2 : ℤ) ^ (2 * k + 1) := by
    rw [← pow_mul, ← pow_succ']
    congr 1
    omega
  have h2d : (2 : ℤ) ^ (2 * (2 * k + 1)) = ((2 : ℤ) ^ (2 * k + 1)) ^ 2 := by
    rw [mul_comm, pow_mul]
  linarith [hsq, h2d]

private lemma aurifeuillean_coprime (k : ℕ) :
    Nat.Coprime (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) := by
  set L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
  set M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLodd : L % 2 = 1 := by
    have h1 : 2 ∣ 2 ^ (2 * k + 1) := dvd_pow_self 2 (by omega)
    have h2 : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
    omega
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hp := Nat.minFac_prime hne
  have hpg : (Nat.gcd L M).minFac ∣ Nat.gcd L M := Nat.minFac_dvd _
  have hpL : (Nat.gcd L M).minFac ∣ L := hpg.trans (Nat.gcd_dvd_left L M)
  have hpM : (Nat.gcd L M).minFac ∣ M := hpg.trans (Nat.gcd_dvd_right L M)
  have hsub : M - L = 2 ^ (k + 2) := by
    have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
    omega
  have hp2 : (Nat.gcd L M).minFac ∣ 2 ^ (k + 2) := by
    rw [← hsub]
    exact Nat.dvd_sub hpM hpL
  have hq2 : (Nat.gcd L M).minFac = 2 :=
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2)
  rw [hq2] at hpL
  omega

private theorem two_factor_primes {d : ℕ} (hd : d.Prime) (hd5 : d ≠ 5)
    (h8 : d % 8 = 5 ∨ d % 8 = 7) :
    ∃ p q : ℕ, p ≠ q ∧
      (p.Prime ∧ p % 3 = 2 ∧ p ≠ 2 ∧ p ≠ 5 ∧ p ∣ 2 ^ (2 * d) + 1) ∧
      (q.Prime ∧ q % 3 = 2 ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ∣ 2 ^ (2 * d) + 1) := by
  have hdo : d % 2 = 1 := by omega
  have hnd25 : ¬ 25 ∣ 2 ^ (2 * d) + 1 := by
    apply not_dvd_25_two_pow_two_mul hdo
    intro h5d
    exact hd5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hd).mp h5d).symm
  set k := d / 2
  have hdk : d = 2 * k + 1 := by omega
  set L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
  set M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
  have hLM : L * M = 2 ^ (2 * d) + 1 := by rw [hdk]; exact aurifeuillean_prod k
  have hcop : Nat.Coprime L M := aurifeuillean_coprime k
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLodd : L % 2 = 1 := by
    have h1 : 2 ∣ 2 ^ (2 * k + 1) := dvd_pow_self 2 (by omega)
    have h2 : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
    omega
  have hModd : M % 2 = 1 := by
    have h1 : 2 ∣ 2 ^ (2 * k + 1) := dvd_pow_self 2 (by omega)
    have h2 : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
    omega
  -- Construct coprime odd numbers A, B dividing 2^(2d)+1, neither divisible by 5, both ≡ 2 (mod 3).
  have hAB : ∃ A B : ℕ, A ∣ L ∧ B ∣ M ∧ A % 3 = 2 ∧ B % 3 = 2 ∧ ¬ 5 ∣ A ∧ ¬ 5 ∣ B := by
    have hm3d : 2 ^ (2 * k + 1) % 3 = 2 := by rw [two_pow_mod3]; simp
    rcases h8 with h8 | h8
    · -- d ≡ 5 (mod 8) => k ≡ 2 (mod 4), k + 1 ≡ 3 (mod 4)
      have hm3k : 2 ^ (k + 1) % 3 = 2 := by rw [two_pow_mod3]; split_ifs <;> omega
      have hm5d : 2 ^ (2 * k + 1) % 5 = 2 := by
        rw [two_pow_mod5, show (2 * k + 1) % 4 = 1 by omega]; rfl
      have hm5k : 2 ^ (k + 1) % 5 = 3 := by
        rw [two_pow_mod5, show (k + 1) % 4 = 3 by omega]; rfl
      have hL5 : 5 ∣ L := by omega
      have hL3 : L % 3 = 1 := by omega
      have hM3 : M % 3 = 2 := by omega
      refine ⟨L / 5, M, Nat.div_dvd_of_dvd hL5, dvd_refl M, ?_, hM3, ?_, ?_⟩
      · have h5q : 5 * (L / 5) = L := Nat.mul_div_cancel' hL5
        omega
      · intro h5A
        apply hnd25
        rw [← hLM]
        have h25L : 25 ∣ L := by
          obtain ⟨t, ht⟩ := h5A
          refine ⟨t, ?_⟩
          have h5q : 5 * (L / 5) = L := Nat.mul_div_cancel' hL5
          omega
        exact h25L.mul_right M
      · intro h5M
        apply hnd25
        rw [← hLM]
        exact mul_dvd_mul hL5 h5M
    · -- d ≡ 7 (mod 8) => k ≡ 3 (mod 4), k + 1 ≡ 0 (mod 4)
      have hm3k : 2 ^ (k + 1) % 3 = 1 := by rw [two_pow_mod3]; split_ifs <;> omega
      have hm5d : 2 ^ (2 * k + 1) % 5 = 3 := by
        rw [two_pow_mod5, show (2 * k + 1) % 4 = 3 by omega]; rfl
      have hm5k : 2 ^ (k + 1) % 5 = 1 := by
        rw [two_pow_mod5, show (k + 1) % 4 = 0 by omega]; rfl
      have hM5 : 5 ∣ M := by omega
      have hL3 : L % 3 = 2 := by omega
      have hM3 : M % 3 = 1 := by omega
      refine ⟨L, M / 5, dvd_refl L, Nat.div_dvd_of_dvd hM5, hL3, ?_, ?_, ?_⟩
      · have h5q : 5 * (M / 5) = M := Nat.mul_div_cancel' hM5
        omega
      · intro h5L
        apply hnd25
        rw [← hLM]
        exact mul_dvd_mul h5L hM5
      · intro h5B
        apply hnd25
        rw [← hLM]
        have h25M : 25 ∣ M := by
          obtain ⟨t, ht⟩ := h5B
          refine ⟨t, ?_⟩
          have h5q : 5 * (M / 5) = M := Nat.mul_div_cancel' hM5
          omega
        exact h25M.mul_left L
  obtain ⟨A, B, hAL, hBM, hA3, hB3, hA5, hB5⟩ := hAB
  obtain ⟨p1, hp1, hp1A, hp13⟩ := exists_prime_dvd_mod3_two A hA3
  obtain ⟨p2, hp2, hp2B, hp23⟩ := exists_prime_dvd_mod3_two B hB3
  have hp1L : p1 ∣ L := hp1A.trans hAL
  have hp2M : p2 ∣ M := hp2B.trans hBM
  have hp1ne2 : p1 ≠ 2 := by rintro rfl; omega
  have hp2ne2 : p2 ≠ 2 := by rintro rfl; omega
  have hp1ne5 : p1 ≠ 5 := by rintro rfl; exact hA5 hp1A
  have hp2ne5 : p2 ≠ 5 := by rintro rfl; exact hB5 hp2B
  have hp1ne : p1 ≠ p2 := by
    rintro rfl
    have h1 : p1 ∣ Nat.gcd L M := Nat.dvd_gcd hp1L hp2M
    rw [hcop.gcd_eq_one] at h1
    exact hp1.not_dvd_one h1
  refine ⟨p1, p2, hp1ne, ⟨hp1, hp13, hp1ne2, hp1ne5, ?_⟩, ⟨hp2, hp23, hp2ne2, hp2ne5, ?_⟩⟩
  · rw [← hLM]
    exact hp1L.mul_right M
  · rw [← hLM]
    exact hp2M.mul_left L


private theorem certPrime15152453 : Nat.Prime 15152453 := by
  refine lucas_primality 15152453 (11 : ZMod 15152453) ?_ (fun q hq hd => ?_)
  · rw [show 15152453 - 1 = 15152452 from by norm_num]
    reduce_mod_char
  · have fac : 15152453 - 1 = [2 ^ 2, 7 ^ 1, 41 ^ 1, 67 ^ 1, 197 ^ 1].prod := by norm_num
    rw [fac] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (15152453 - 1) / 2 = 7576226 from by norm_num]
      have hv : (11 : ZMod 15152453) ^ 7576226 = ((15152452 : ℕ) : ZMod 15152453) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (15152453 - 1) / 7 = 2164636 from by norm_num]
      have hv : (11 : ZMod 15152453) ^ 2164636 = ((11454635 : ℕ) : ZMod 15152453) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (15152453 - 1) / 41 = 369572 from by norm_num]
      have hv : (11 : ZMod 15152453) ^ 369572 = ((6036054 : ℕ) : ZMod 15152453) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (15152453 - 1) / 67 = 226156 from by norm_num]
      have hv : (11 : ZMod 15152453) ^ 226156 = ((9895706 : ℕ) : ZMod 15152453) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (15152453 - 1) / 197 = 76916 from by norm_num]
      have hv : (11 : ZMod 15152453) ^ 76916 = ((13767688 : ℕ) : ZMod 15152453) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)

private theorem certPrime13063537 : Nat.Prime 13063537 := by
  refine lucas_primality 13063537 (5 : ZMod 13063537) ?_ (fun q hq hd => ?_)
  · rw [show 13063537 - 1 = 13063536 from by norm_num]
    reduce_mod_char
  · have fac : 13063537 - 1 = [2 ^ 4, 3 ^ 2, 83 ^ 1, 1093 ^ 1].prod := by norm_num
    rw [fac] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (13063537 - 1) / 2 = 6531768 from by norm_num]
      have hv : (5 : ZMod 13063537) ^ 6531768 = ((13063536 : ℕ) : ZMod 13063537) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (13063537 - 1) / 3 = 4354512 from by norm_num]
      have hv : (5 : ZMod 13063537) ^ 4354512 = ((12361654 : ℕ) : ZMod 13063537) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (13063537 - 1) / 83 = 157392 from by norm_num]
      have hv : (5 : ZMod 13063537) ^ 157392 = ((3470002 : ℕ) : ZMod 13063537) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (13063537 - 1) / 1093 = 11952 from by norm_num]
      have hv : (5 : ZMod 13063537) ^ 11952 = ((4754982 : ℕ) : ZMod 13063537) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)

private theorem certPrime1100639243449 : Nat.Prime 1100639243449 := by
  refine lucas_primality 1100639243449 (13 : ZMod 1100639243449) ?_ (fun q hq hd => ?_)
  · rw [show 1100639243449 - 1 = 1100639243448 from by norm_num]
    reduce_mod_char
  · have fac : 1100639243449 - 1 = [2 ^ 3, 3 ^ 4, 113 ^ 1, 191 ^ 1, 78697 ^ 1].prod := by norm_num
    rw [fac] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (1100639243449 - 1) / 2 = 550319621724 from by norm_num]
      have hv : (13 : ZMod 1100639243449) ^ 550319621724 = ((1100639243448 : ℕ) : ZMod 1100639243449) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (1100639243449 - 1) / 3 = 366879747816 from by norm_num]
      have hv : (13 : ZMod 1100639243449) ^ 366879747816 = ((257039790830 : ℕ) : ZMod 1100639243449) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (1100639243449 - 1) / 113 = 9740170296 from by norm_num]
      have hv : (13 : ZMod 1100639243449) ^ 9740170296 = ((494174827129 : ℕ) : ZMod 1100639243449) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (1100639243449 - 1) / 191 = 5762509128 from by norm_num]
      have hv : (13 : ZMod 1100639243449) ^ 5762509128 = ((492056288720 : ℕ) : ZMod 1100639243449) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (1100639243449 - 1) / 78697 = 13985784 from by norm_num]
      have hv : (13 : ZMod 1100639243449) ^ 13985784 = ((737328608243 : ℕ) : ZMod 1100639243449) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)

private theorem certPrime579017791994999956106149 : Nat.Prime 579017791994999956106149 := by
  refine lucas_primality 579017791994999956106149 (6 : ZMod 579017791994999956106149) ?_ (fun q hq hd => ?_)
  · rw [show 579017791994999956106149 - 1 = 579017791994999956106148 from by norm_num]
    reduce_mod_char
  · have fac : 579017791994999956106149 - 1 = [2 ^ 2, 3 ^ 7, 89 ^ 1, 109 ^ 1, 6199 ^ 1, 1100639243449 ^ 1].prod := by norm_num
    rw [fac] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (579017791994999956106149 - 1) / 2 = 289508895997499978053074 from by norm_num]
      have hv : (6 : ZMod 579017791994999956106149) ^ 289508895997499978053074 = ((579017791994999956106148 : ℕ) : ZMod 579017791994999956106149) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (579017791994999956106149 - 1) / 3 = 193005930664999985368716 from by norm_num]
      have hv : (6 : ZMod 579017791994999956106149) ^ 193005930664999985368716 = ((104715661519555633230498 : ℕ) : ZMod 579017791994999956106149) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (579017791994999956106149 - 1) / 89 = 6505817887584269169732 from by norm_num]
      have hv : (6 : ZMod 579017791994999956106149) ^ 6505817887584269169732 = ((256 : ℕ) : ZMod 579017791994999956106149) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (579017791994999956106149 - 1) / 109 = 5312089834816513358772 from by norm_num]
      have hv : (6 : ZMod 579017791994999956106149) ^ 5312089834816513358772 = ((225343595286277480363464 : ℕ) : ZMod 579017791994999956106149) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (579017791994999956106149 - 1) / 6199 = 93405031778512656252 from by norm_num]
      have hv : (6 : ZMod 579017791994999956106149) ^ 93405031778512656252 = ((112457015534422237719317 : ℕ) : ZMod 579017791994999956106149) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq certPrime1100639243449).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (579017791994999956106149 - 1) / 1100639243449 = 526074093252 from by norm_num]
      have hv : (6 : ZMod 579017791994999956106149) ^ 526074093252 = ((189079486525651942451860 : ℕ) : ZMod 579017791994999956106149) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)

private theorem certPrime269665073 : Nat.Prime 269665073 := by
  refine lucas_primality 269665073 (3 : ZMod 269665073) ?_ (fun q hq hd => ?_)
  · rw [show 269665073 - 1 = 269665072 from by norm_num]
    reduce_mod_char
  · have fac : 269665073 - 1 = [2 ^ 4, 131 ^ 1, 128657 ^ 1].prod := by norm_num
    rw [fac] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (269665073 - 1) / 2 = 134832536 from by norm_num]
      have hv : (3 : ZMod 269665073) ^ 134832536 = ((269665072 : ℕ) : ZMod 269665073) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (269665073 - 1) / 131 = 2058512 from by norm_num]
      have hv : (3 : ZMod 269665073) ^ 2058512 = ((208315157 : ℕ) : ZMod 269665073) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (269665073 - 1) / 128657 = 2096 from by norm_num]
      have hv : (3 : ZMod 269665073) ^ 2096 = ((221449475 : ℕ) : ZMod 269665073) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)

private theorem certPrime31815461 : Nat.Prime 31815461 := by
  refine lucas_primality 31815461 (7 : ZMod 31815461) ?_ (fun q hq hd => ?_)
  · rw [show 31815461 - 1 = 31815460 from by norm_num]
    reduce_mod_char
  · have fac : 31815461 - 1 = [2 ^ 2, 5 ^ 1, 179 ^ 1, 8887 ^ 1].prod := by norm_num
    rw [fac] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (31815461 - 1) / 2 = 15907730 from by norm_num]
      have hv : (7 : ZMod 31815461) ^ 15907730 = ((31815460 : ℕ) : ZMod 31815461) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (31815461 - 1) / 5 = 6363092 from by norm_num]
      have hv : (7 : ZMod 31815461) ^ 6363092 = ((23370742 : ℕ) : ZMod 31815461) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (31815461 - 1) / 179 = 177740 from by norm_num]
      have hv : (7 : ZMod 31815461) ^ 177740 = ((28957942 : ℕ) : ZMod 31815461) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (31815461 - 1) / 8887 = 3580 from by norm_num]
      have hv : (7 : ZMod 31815461) ^ 3580 = ((11611421 : ℕ) : ZMod 31815461) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)

private theorem certPrime95110361 : Nat.Prime 95110361 := by
  refine lucas_primality 95110361 (3 : ZMod 95110361) ?_ (fun q hq hd => ?_)
  · rw [show 95110361 - 1 = 95110360 from by norm_num]
    reduce_mod_char
  · have fac : 95110361 - 1 = [2 ^ 3, 5 ^ 1, 59 ^ 1, 191 ^ 1, 211 ^ 1].prod := by norm_num
    rw [fac] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (95110361 - 1) / 2 = 47555180 from by norm_num]
      have hv : (3 : ZMod 95110361) ^ 47555180 = ((95110360 : ℕ) : ZMod 95110361) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (95110361 - 1) / 5 = 19022072 from by norm_num]
      have hv : (3 : ZMod 95110361) ^ 19022072 = ((17864298 : ℕ) : ZMod 95110361) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (95110361 - 1) / 59 = 1612040 from by norm_num]
      have hv : (3 : ZMod 95110361) ^ 1612040 = ((83019809 : ℕ) : ZMod 95110361) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (95110361 - 1) / 191 = 497960 from by norm_num]
      have hv : (3 : ZMod 95110361) ^ 497960 = ((30589707 : ℕ) : ZMod 95110361) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (95110361 - 1) / 211 = 450760 from by norm_num]
      have hv : (3 : ZMod 95110361) ^ 450760 = ((69162370 : ℕ) : ZMod 95110361) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)

private theorem certPrime28564009 : Nat.Prime 28564009 := by
  refine lucas_primality 28564009 (7 : ZMod 28564009) ?_ (fun q hq hd => ?_)
  · rw [show 28564009 - 1 = 28564008 from by norm_num]
    reduce_mod_char
  · have fac : 28564009 - 1 = [2 ^ 3, 3 ^ 1, 11 ^ 1, 257 ^ 1, 421 ^ 1].prod := by norm_num
    rw [fac] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (28564009 - 1) / 2 = 14282004 from by norm_num]
      have hv : (7 : ZMod 28564009) ^ 14282004 = ((28564008 : ℕ) : ZMod 28564009) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (28564009 - 1) / 3 = 9521336 from by norm_num]
      have hv : (7 : ZMod 28564009) ^ 9521336 = ((11643804 : ℕ) : ZMod 28564009) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (28564009 - 1) / 11 = 2596728 from by norm_num]
      have hv : (7 : ZMod 28564009) ^ 2596728 = ((14212622 : ℕ) : ZMod 28564009) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (28564009 - 1) / 257 = 111144 from by norm_num]
      have hv : (7 : ZMod 28564009) ^ 111144 = ((7832702 : ℕ) : ZMod 28564009) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst heq
      rw [show (28564009 - 1) / 421 = 67848 from by norm_num]
      have hv : (7 : ZMod 28564009) ^ 67848 = ((8743308 : ℕ) : ZMod 28564009) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num)

private theorem squarefree_index_sieve {z d : ℕ} {P : Finset ℕ} (lo : 11 ≤ z) (hi : z < 2100)
    (seed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → q ∣ 4 ^ d + 1 → q ∈ P)
    (child : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ∀ p ∈ P, q ∣ p + 1 → q ∈ P)
    (stop3 : ∀ p ∈ P, p ≠ 5 → 3 ∣ p + 1 → False)
    (stop5 : ∀ p ∈ P, ¬ 5 ∣ p + 1)
    (stop7 : z ≠ 13 → ∀ p ∈ P, p ≠ 13 → 7 ∣ p + 1 → False)
    (hd : d ∈ ([9, 11, 17, 19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139, 163, 179, 193, 211, 227, 233, 241, 251, 257, 281] : List ℕ)) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases hz109 : z = 109
    · have h37 := seed 37 (by norm_num) (by omega) (by omega) (by decide)
      have h19 := child 19 (by norm_num) (by omega) (by omega) 37 h37 (by decide)
      exact stop5 19 h19 (by decide)
    have h109 := seed 109 (by norm_num) (by omega) (by omega) (by decide)
    exact stop5 109 h109 (by decide)
  · by_cases hz13 : z = 13
    · have h397 := seed 397 (by norm_num) (by omega) (by omega) (by decide)
      have h199 := child 199 (by norm_num) (by omega) (by omega) 397 h397 (by decide)
      exact stop5 199 h199 (by decide)
    have h2113 := seed 2113 (by norm_num) (by omega) (by omega) (by decide)
    exact stop7 (by omega) 2113 h2113 (by decide) (by decide)
  · have h26317 := seed 26317 (by norm_num) (by omega) (by omega) (by decide)
    have h13159 := child 13159 (by norm_num) (by omega) (by omega) 26317 h26317 (by decide)
    exact stop5 13159 h13159 (by decide)
  · have h525313 := seed 525313 (by norm_num) (by omega) (by omega) (by decide)
    have h262657 := child 262657 (by norm_num) (by omega) (by omega) 525313 h525313 (by decide)
    have h11939 := child 11939 (by norm_num) (by omega) (by omega) 262657 h262657 (by decide)
    exact stop5 11939 h11939 (by decide)
  · have h10169 := seed 10169 (by norm_num) (by omega) (by omega) (by decide)
    exact stop5 10169 h10169 (by decide)
  · have h500177 := seed 500177 (by norm_num) (by omega) (by omega) (by decide)
    exact stop3 500177 h500177 (by decide) (by decide)
  · have h157649 := seed 157649 (by norm_num) (by omega) (by omega) (by decide)
    exact stop5 157649 h157649 (by decide)
  · have h15152453 := seed 15152453 certPrime15152453 (by omega) (by omega) (by decide)
    exact stop3 15152453 h15152453 (by decide) (by decide)
  · have h9929 := seed 9929 (by norm_num) (by omega) (by omega) (by decide)
    exact stop5 9929 h9929 (by decide)
  · have h13063537 := seed 13063537 certPrime13063537 (by omega) (by omega) (by decide)
    have h6531769 := child 6531769 (by norm_num) (by omega) (by omega) 13063537 h13063537 (by decide)
    exact stop5 6531769 h6531769 (by decide)
  · have h579017791994999956106149 := seed 579017791994999956106149 certPrime579017791994999956106149 (by omega) (by omega) (by decide)
    exact stop5 579017791994999956106149 h579017791994999956106149 (by decide)
  · have h3881 := seed 3881 (by norm_num) (by omega) (by omega) (by decide)
    exact stop3 3881 h3881 (by decide) (by decide)
  · have h843589 := seed 843589 (by norm_num) (by omega) (by omega) (by decide)
    exact stop5 843589 h843589 (by decide)
  · have h58309 := seed 58309 (by norm_num) (by omega) (by omega) (by decide)
    exact stop5 58309 h58309 (by decide)
  · have h269665073 := seed 269665073 certPrime269665073 (by omega) (by omega) (by decide)
    exact stop3 269665073 h269665073 (by decide) (by decide)
  · have h189061 := seed 189061 (by norm_num) (by omega) (by omega) (by decide)
    have h94531 := child 94531 (by norm_num) (by omega) (by omega) 189061 h189061 (by decide)
    have h23633 := child 23633 (by norm_num) (by omega) (by omega) 94531 h94531 (by decide)
    exact stop3 23633 h23633 (by decide) (by decide)
  · have h1408349 := seed 1408349 (by norm_num) (by omega) (by omega) (by decide)
    exact stop5 1408349 h1408349 (by decide)
  · by_cases hz653 : z = 653
    · have h9781 := seed 9781 (by norm_num) (by omega) (by omega) (by decide)
      have h67 := child 67 (by norm_num) (by omega) (by omega) 9781 h9781 (by decide)
      have h17 := child 17 (by norm_num) (by omega) (by omega) 67 h67 (by decide)
      exact stop3 17 h17 (by decide) (by decide)
    have h653 := seed 653 (by norm_num) (by omega) (by omega) (by decide)
    exact stop3 653 h653 (by decide) (by decide)
  · have h31815461 := seed 31815461 certPrime31815461 (by omega) (by omega) (by decide)
    exact stop3 31815461 h31815461 (by decide) (by decide)
  · have h3089 := seed 3089 (by norm_num) (by omega) (by omega) (by decide)
    exact stop5 3089 h3089 (by decide)
  · have h95110361 := seed 95110361 certPrime95110361 (by omega) (by omega) (by decide)
    exact stop3 95110361 h95110361 (by decide) (by decide)
  · have h5449 := seed 5449 (by norm_num) (by omega) (by omega) (by decide)
    exact stop5 5449 h5449 (by decide)
  · have h3108221 := seed 3108221 (by norm_num) (by omega) (by omega) (by decide)
    exact stop3 3108221 h3108221 (by decide) (by decide)
  · have h2640397 := seed 2640397 (by norm_num) (by omega) (by omega) (by decide)
    have h1320199 := child 1320199 (by norm_num) (by omega) (by omega) 2640397 h2640397 (by decide)
    exact stop5 1320199 h1320199 (by decide)
  · have h5021 := seed 5021 (by norm_num) (by omega) (by omega) (by decide)
    exact stop3 5021 h5021 (by decide) (by decide)
  · have h28564009 := seed 28564009 certPrime28564009 (by omega) (by omega) (by decide)
    exact stop5 28564009 h28564009 (by decide)
  · by_cases hz13 : z = 13
    · have h3827221 := seed 3827221 (by norm_num) (by omega) (by omega) (by decide)
      have h461 := child 461 (by norm_num) (by omega) (by omega) 3827221 h3827221 (by decide)
      exact stop3 461 h461 (by decide) (by decide)
    have h3373 := seed 3373 (by norm_num) (by omega) (by omega) (by decide)
    exact stop7 (by omega) 3373 h3373 (by decide) (by decide)

private theorem seed_lift {a d : ℕ} (ha : a % 4 = 2) (hd : d ∣ a / 2) :
    4 ^ d + 1 ∣ 2 ^ a + 1 := by
  obtain ⟨k, hk⟩ := hd
  have hodd : Odd (d * k) := Nat.odd_iff.mpr (by omega)
  have h := Odd.nat_add_dvd_pow_add_pow (4 ^ d) 1 (Nat.Odd.of_mul_right hodd)
  rw [one_pow] at h
  rw [show a = 2 * (d*k) by omega, pow_mul, pow_mul]
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem half_index {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (lo : 11 ≤ z) (hi : z < 2100)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hm : padicValNat 2 n % 4 = 2) (h20 : padicValNat 2 n % 20 ≠ 10) (hd13 : 13 ∣ n) :
    ¬ 9 ∣ padicValNat 2 n / 2 ∧ ∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n / 2 →
      d = 3 ∨ (283 ≤ d ∧ (d % 8 = 1 ∨ d % 8 = 3)) := by
  classical
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' uniq
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({z} : Finset ℕ))
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by omega) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨S1,S2,S3,S4,-,-,-,-⟩ := facts hP (prime_dvd_prime_pow hz) E
  let a := padicValNat 2 n
  change a % 4 = 2 at hm
  change a % 20 ≠ 10 at h20
  have child (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (hz' : q ≠ z)
      (p : ℕ) (hp : p ∈ P) (hd : q ∣ p + 1) : q ∈ P :=
    S1 q hq h2 (by simpa using hz') p hp hd
  have seed (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (hz' : q ≠ z)
      (hd : q ∣ 2 ^ a + 1) : q ∈ P := S2 q hq h2 (by simpa using hz') hd
  have h5a := five_dvd_two_pow_add_one hm
  have five : 5 ∈ P := seed 5 (by decide) (by decide) (by omega) h5a
  have stop3 (p : ℕ) (hp : p ∈ P) (hne : p ≠ 5) (h3 : 3 ∣ p+1) : False :=
    hne (S3 3 (by decide) (by decide) (by simpa using (show 3 ≠ z by omega)) p hp 5 five h3 (by decide))
  have stop5 (p : ℕ) (hp : p ∈ P) : ¬ 5 ∣ p+1 :=
    S4 5 (by decide) (by decide) (by simpa using (show 5 ≠ z by omega)) h5a p hp
  have stop7 (h13 : z ≠ 13) (p : ℕ) (hp : p ∈ P) (hne : p ≠ 13) (h7 : 7 ∣ p+1) : False := by
    have h13P : 13 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
      Nat.mem_primeFactors.mpr ⟨by decide,hd13,h.2.ne'⟩⟩, by simpa using Ne.symm h13⟩
    exact hne (S3 7 (by decide) (by decide) (by simpa using (show 7 ≠ z by omega)) p hp 13 h13P h7 (by decide))
  have kill (d : ℕ) (hd : d ∣ a / 2) (hL : d ∈ ([9, 11, 17, 19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139, 163, 179, 193, 211, 227, 233, 241, 251, 257, 281] : List ℕ)) : False :=
    squarefree_index_sieve lo hi (fun q hq h2 hn hv => seed q hq h2 hn (hv.trans (seed_lift hm hd)))
      child stop3 stop5 stop7 hL
  refine ⟨fun h9 => kill 9 h9 (by decide), ?_⟩
  intro d hd hdiv
  change d ∣ a / 2 at hdiv
  by_cases three : d = 3
  · exact Or.inl three
  right
  have h2 : d ≠ 2 := by rintro rfl; omega
  have h5 : d ≠ 5 := by rintro rfl; omega
  have hodd := hd.eq_two_or_odd.resolve_left h2
  have good : d % 8 = 1 ∨ d % 8 = 3 := by
    by_contra bad
    obtain ⟨p,q,hne,hp,hq⟩ := two_factor_primes hd h5 (by omega)
    have force (r : ℕ) (hr : r.Prime ∧ r % 3 = 2 ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ 2 ^ (2*d)+1) : r = z := by
      by_contra hrz
      have hroot : r ∣ 4 ^ d + 1 := by simpa only [pow_mul, Nat.reducePow] using hr.2.2.2.2
      exact stop3 r (seed r hr.1 hr.2.2.1 hrz (hroot.trans (seed_lift hm hdiv))) hr.2.2.2.1 (by have := hr.2.1; omega)
    exact hne ((force p hp).trans (force q hq).symm)
  refine ⟨?_, good⟩
  by_contra hlt
  have test : ∀ k : Fin 283, (k : ℕ).Prime → (k : ℕ) ≠ 3 →
      ((k : ℕ) % 8 = 1 ∨ (k : ℕ) % 8 = 3) → (k : ℕ) ∈ ([9, 11, 17, 19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139, 163, 179, 193, 211, 227, 233, 241, 251, 257, 281] : List ℕ) := by decide +kernel
  exact kill d hdiv (test ⟨d, by omega⟩ hd three good)

/-- If the odd half-exponent is coprime to 3, seed 2 cannot supply 13.
The even-exponent core cannot supply it either: -1 is not a fourth power
modulo 13. In the complementary case seed 2 supplies 13, precluding
any additional supplier when 13 is simple. -/
theorem thirteen_supplier {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (lo : 11 ≤ z) (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (he : n.factorization z % 8 = 0) (hm : padicValNat 2 n % 4 = 2)
    (h13 : 13 ∣ n) :
    (¬ 3 ∣ padicValNat 2 n / 2 →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ z ∧ 103 ≤ p ∧ 13 ∣ p + 1) ∧
    (3 ∣ padicValNat 2 n / 2 → z ≠ 13 →
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → ¬13 ∣ p + 1) := by
  classical
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' uniq
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({z} : Finset ℕ))
  have mem (p : ℕ) (hp : p.Prime) (hn2 : p ≠ 2) (hnz : p ≠ z) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hn2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩⟩,
      by simpa using hnz⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) (by omega) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let a := padicValNat 2 n
  let e := n.factorization z
  change a % 4 = 2 at hm
  change e % 8 = 0 at he
  change (2^a+1)*(1+z^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*z^e*∏ p ∈ P, p at E
  have hpr : Nat.Prime 13 := by decide
  constructor
  · intro h3
    change ¬ 3 ∣ a / 2 at h3
    have hnseed : ¬ 13 ∣ 2^a+1 := by
      have h12 : a % 12 = 2 ∨ a % 12 = 10 := by omega
      have one : 2 ^ (12 * (a / 12)) % 13 = 1 := by
        rw [pow_mul, Nat.pow_mod]
        norm_num
      have split_a : a = 12 * (a/12) + a % 12 := by omega
      intro hd
      have h0 := Nat.mod_eq_zero_of_dvd hd
      have hpow : 2^a % 13 = 2^(a%12) % 13 := by
        conv_lhs => rw [split_a, pow_add, Nat.mul_mod, one, one_mul, Nat.mod_mod]
      rw [Nat.add_mod, hpow] at h0
      rcases h12 with h12 | h12 <;> norm_num [h12] at h0
    have hncore : ¬ 13 ∣ 1+z^e := by
      have h4 : e = e/4*4 := by omega
      rw [h4, pow_mul]
      let x := z^(e/4)
      change ¬13 ∣ 1+x^4
      have table : ∀ r : Fin 13, (1 + (r : ℕ)^4) % 13 ≠ 0 := by decide
      intro hd
      have := Nat.mod_eq_zero_of_dvd hd
      have ht := table ⟨x % 13, Nat.mod_lt _ (by decide)⟩
      apply ht
      simpa only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod] using this
    have hr : 13 ∣ 2^(a+1)*z^e*∏ p ∈ P, p := by
      by_cases hz13 : z = 13
      · have hpos := hz.factorization_pos_of_dvd hn.2.ne' hzn
        have hde : 13 ∣ z^e := by rw [← hz13]; exact dvd_pow_self z hpos.ne'
        exact (hde.mul_left _).mul_right _
      · exact (Finset.dvd_prod_of_mem (fun q : ℕ => q) (mem 13 hpr (by decide) (Ne.symm hz13) h13)).mul_left _
    rw [← E] at hr
    rcases hpr.dvd_mul.mp hr with hleft | hprod
    · exact False.elim ((hpr.dvd_mul.mp hleft).elim hnseed hncore)
    obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp hprod
    have hpn := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
    have hne : p ≠ z := by simpa using (Finset.mem_filter.mp hp).2
    have hpp := (hP p hp).1
    refine ⟨p,hpp,hpn,hne,?_,hdp⟩
    by_contra hlt
    obtain ⟨k,hk⟩ := hdp
    have hk8 : k < 8 := by omega
    have hv : p = 13*k-1 := by omega
    rw [hv] at hpp
    interval_cases k <;> norm_num at hpp
  · intro h3 hne p hp hn2 hnz hd
    have hseed : 13 ∣ 2^a+1 :=
      (by decide : 13 ∣ 4^3+1).trans (seed_lift hm h3)
    obtain ⟨-,-,-,closed,-⟩ := facts hP (prime_dvd_prime_pow hz) E
    exact closed 13 hpr (by decide) (by simpa using Ne.symm hne) hseed p (mem p hp hn2 hnz hd)


def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 11 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) → n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → ∀ u : ℕ, 1 < u → padicValNat 2 n = 2 * u →
    (∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ z ∧ 103 ≤ p ∧ 13 ∣ p + 1) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 11 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) → n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → ∀ u : ℕ, 1 < u → padicValNat 2 n = 6 * u →
    (∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) →
    (z ≠ 13 → ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → ¬13 ∣ p + 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2.H1 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max 6 (max A B), ?_⟩
  intro n h z hz lo hi uniq he hm h20 h28 h3 h5 h7 h13
  obtain ⟨nine, sieve⟩ := half_index h hz lo hi uniq hm h20 h13
  obtain ⟨s1,s3⟩ := thirteen_supplier h hz lo uniq he hm h13
  let a := padicValNat 2 n
  change a ≤ _
  change ¬ 9 ∣ a / 2 at nine
  change a % 4 = 2 at hm
  by_cases small : a ≤ 6
  · exact small.trans (le_max_left _ _)
  by_cases three : 3 ∣ a / 2
  · obtain ⟨u, hu⟩ := three
    have eq : a = 6 * u := by omega
    have bound := hb n h z hz lo hi uniq he hm h20 h28 h3 h5 h7 h13 u (by omega) eq (by
      intro p hp hpu
      rcases sieve p hp (hpu.trans (by rw [hu]; exact dvd_mul_left _ _)) with hthree | hg
      · subst p; omega
      · exact hg)
    have bound := bound (s3 (by omega))
    exact bound.trans ((le_max_right A B).trans (le_max_right 6 _))
  · have eq : a = 2 * (a / 2) := by omega
    have bound := ha n h z hz lo hi uniq he hm h20 h28 h3 h5 h7 h13 (a / 2) (by omega) eq (by
      intro p hp hpu
      rcases sieve p hp hpu with rfl | hg
      · exact False.elim (three hpu)
      · exact hg)
    have bound := bound (s1 three)
    exact bound.trans ((le_max_left A B).trans (le_max_right 6 _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1
