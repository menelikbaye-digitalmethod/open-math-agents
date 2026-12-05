import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1

/-!
# The exponent of three divisible by eight

Write the exponent of three as two to the power s times an odd number. The factor
one plus three to the power 2^s divides the source for three. The prime chains
below eliminate s from 3 through 11 and also eliminate 15, 19 and 21.

The first open question asks which scales s can occur using that single factor
and a finite set of primes above three. The second fixes one scale and adds
the binary source. It asks whether its binary exponents are bounded. The full
exponent of three does not occur in either divisibility test.
-/

-- Credit: @IBaklanov
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem pow_two_mod_via_squares (p x s : ℕ) :
    x ^ (2 ^ s) % p = Nat.rec (x % p) (fun _ r => r * r % p) s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ 2 s, pow_mul, pow_two, Nat.mul_mod, ih]

theorem divisor_of_squares {p s : ℕ}
    (h : (1 % p + Nat.rec (3 % p) (fun _ r => r * r % p) s) % p = 0) :
    p ∣ 1 + 3 ^ (2 ^ s) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, pow_two_mod_via_squares]
  exact h

set_option maxHeartbeats 2000000 in
theorem five_scales {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p) :
    e % 2048 ≠ 1024 ∧ e % 4096 ≠ 2048 ∧ e % 65536 ≠ 32768 ∧
    e % 1048576 ≠ 524288 ∧ e % 4194304 ≠ 2097152 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, _, unique, _, _, square, root, _⟩ := facts hP hK E
  have start {p d : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hd : p ∣ 1 + 3 ^ d)
      (hm : e % (2 * d) = d) : p ∈ P := by
    exact root p hp (by omega) (by simp; omega) (hd.trans (one_add_pow_dvd_of_odd_mul hm))
  have step {p r : ℕ} (hr : r.Prime) (hr3 : 3 < r) (hp : p ∈ P) (h : r ∣ p + 1) : r ∈ P :=
    child r hr (by omega) (by simp; omega) p hp h
  have collide {x y r : ℕ} (hr : r.Prime) (hr3 : 3 < r) (hx : x ∈ P) (hy : y ∈ P)
      (h1 : r ∣ x + 1) (h2 : r ∣ y + 1) (hne : x ≠ y) : False :=
    hne (unique r hr (by omega) (by simp; omega) x hx y hy h1 h2)
  have repeatFactor {x r : ℕ} (hr : r.Prime) (hr3 : 3 < r) (hx : x ∈ P)
      (h : r * r ∣ x + 1) : False :=
    square r hr (by omega) (by simp; omega) x hx h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hm
    have h59393 : 59393 ∈ P := start (by norm_num) (by decide) (divisor_of_squares (p := 59393) (s := 10) (by decide)) hm
    have h521 : 521 ∈ P := step (by norm_num) (by decide) h59393 (by decide)
    have h29 : 29 ∈ P := step (by norm_num) (by decide) h521 (by decide)
    have h19 : 19 ∈ P := step (by norm_num) (by decide) h59393 (by decide)
    exact collide (r := 5) (by norm_num) (by decide) h29 h19 (by decide) (by decide) (by decide)
  · intro hm
    have h790529 : 790529 ∈ P := start (by norm_num) (by decide) (divisor_of_squares (p := 790529) (s := 11) (by decide)) hm
    have h2027 : 2027 ∈ P := step (by norm_num) (by decide) h790529 (by decide)
    exact repeatFactor (r := 13) (by norm_num) (by decide) h2027 (by decide)
  · intro hm
    have h65537 : 65537 ∈ P := start (by norm_num) (by decide) (divisor_of_squares (p := 65537) (s := 15) (by decide)) hm
    have h786433 : 786433 ∈ P := start (by norm_num) (by decide) (divisor_of_squares (p := 786433) (s := 15) (by decide)) hm
    exact collide (r := 11) (by norm_num) (by decide) h65537 h786433 (by decide) (by decide) (by decide)
  · intro hm
    have h13631489 : 13631489 ∈ P := start (by norm_num) (by decide) (divisor_of_squares (p := 13631489) (s := 19) (by decide)) hm
    have h16829 : 16829 ∈ P := step (by norm_num) (by decide) h13631489 (by decide)
    exact collide (r := 5) (by norm_num) (by decide) h13631489 h16829 (by decide) (by decide) (by decide)
  · intro hm
    have h155189249 : 155189249 ∈ P := start (by norm_num) (by decide) (divisor_of_squares (p := 155189249) (s := 21) (by decide)) hm
    exact repeatFactor (r := 5) (by norm_num) (by decide) h155189249 (by decide)

theorem double_divisor {d e : ℕ} (h : d ∣ e) (hne : e % (2 * d) ≠ d) : 2 * d ∣ e := by
  obtain ⟨k, rfl⟩ := h
  have hk : k % 2 ≠ 1 := by
    intro ho
    apply hne
    rw [Nat.mul_comm 2 d, Nat.mul_mod_mul_left, ho, Nat.mul_one]
  obtain ⟨t, ht⟩ : 2 ∣ k := by omega
  exact ⟨t, by rw [ht]; ring⟩



set_option maxHeartbeats 2000000 in
theorem exponent_multiple_4096 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 % 8 = 0) :
    4096 ∣ n.factorization 3 := by
  obtain ⟨P, hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.balance_of_only_three hn hs
  have h8 : n.factorization 3 % 16 ≠ 8 := fun h =>
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kill3_e8 hP E (one_add_pow_dvd_of_odd_mul (e0 := 8) h)
  have h16 : n.factorization 3 % 32 ≠ 16 := fun h =>
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kill3_e16 hP E (one_add_pow_dvd_of_odd_mul (e0 := 16) h)
  have h32 : n.factorization 3 % 64 ≠ 32 := fun h =>
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kill3_e32 hP E (one_add_pow_dvd_of_odd_mul (e0 := 32) h)
  have h64 : n.factorization 3 % 128 ≠ 64 := fun h =>
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.kill3_e64 hP E (one_add_pow_dvd_of_odd_mul (e0 := 64) h)
  have h128 : n.factorization 3 % 256 ≠ 128 := fun h =>
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.kill3_e128 hP E (one_add_pow_dvd_of_odd_mul (e0 := 128) h)
  have h256 : n.factorization 3 % 512 ≠ 256 := fun h =>
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1.kill3_e256 hP E (one_add_pow_dvd_of_odd_mul (e0 := 256) h)
  have h512 : n.factorization 3 % 1024 ≠ 512 := fun h =>
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.kill3_e512 hP E (one_add_pow_dvd_of_odd_mul (e0 := 512) h)
  obtain ⟨h1024, h2048, _⟩ := five_scales hP E
  have d8 := Nat.dvd_of_mod_eq_zero he
  have d16 : 16 ∣ n.factorization 3 := double_divisor d8 h8
  have d32 : 32 ∣ n.factorization 3 := double_divisor d16 h16
  have d64 : 64 ∣ n.factorization 3 := double_divisor d32 h32
  have d128 : 128 ∣ n.factorization 3 := double_divisor d64 h64
  have d256 : 256 ∣ n.factorization 3 := double_divisor d128 h128
  have d512 : 512 ∣ n.factorization 3 := double_divisor d256 h256
  have d1024 : 1024 ∣ n.factorization 3 := double_divisor d512 h512
  have d2048 : 2048 ∣ n.factorization 3 := double_divisor d1024 h1024
  have d4096 : 4096 ∣ n.factorization 3 := double_divisor d2048 h2048
  exact d4096

def H1 : Prop :=
  ∃ B : ℕ, ∀ (s u v : ℕ) (P : Finset ℕ), 12 ≤ s → s ∉ ({15, 19, 21} : Finset ℕ) →
    (∀ p ∈ P, p.Prime ∧ 3 < p) →
    (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p → s ≤ B

def H2 : Prop :=
  ∀ s : ℕ, ∃ A : ℕ, ∀ (a v : ℕ) (P : Finset ℕ), 12 ≤ s → s ∉ ({15, 19, 21} : Finset ℕ) →
    (∀ p ∈ P, p.Prime ∧ 3 < p) →
    (2 ^ a + 1) * (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p → a ≤ A

theorem balance_above_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
    (2 ^ padicValNat 2 n + 1) * (1 + 3 ^ n.factorization 3) * ∏ p ∈ P, (p + 1) =
      2 ^ (padicValNat 2 n + 1) * 3 ^ n.factorization 3 * ∏ p ∈ P, p := by
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hp := Nat.prime_of_mem_primeFactors hr
    have pos := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun hv => hr3
      ((hs r).mp ⟨hp, hr2, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hv⟩)
    omega
  have h3n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hs 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3pf (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  refine ⟨_, ?_, E⟩
  intro p hp
  obtain ⟨pr, htwo⟩ := hP p hp
  have hthree : p ≠ 3 := by simpa using (Finset.mem_filter.mp hp).2
  exact ⟨pr, by have := pr.two_le; omega⟩

theorem residue_of_odd_multiple {d k : ℕ} (hk : Odd k) : d * k % (2 * d) = d := by
  rw [Nat.mul_comm 2 d, Nat.mul_mod_mul_left, Nat.odd_iff.mp hk, Nat.mul_one]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro scale fixed
  obtain ⟨B, hB⟩ := scale
  choose A hA using fixed
  refine ⟨(Finset.range (B + 1)).sup A, ?_⟩
  intro n hn hs h800 he _ _ _ _
  obtain ⟨P, hP, E⟩ := balance_above_three hn hs
  let e := n.factorization 3
  have ep : 0 < e := by dsimp [e]; omega
  obtain ⟨s, k, hk, hsplit⟩ := Nat.exists_eq_two_pow_mul_odd ep.ne'
  have hk2 : ¬ 2 ∣ k := by have ho := Nat.odd_iff.mp hk; omega
  have hval : e.factorization 2 = s := by
    rw [hsplit, Nat.factorization_mul (by positivity) hk.pos.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hk2, add_zero, Nat.prime_two.factorization_pow]
    simp
  have h12 : 12 ≤ s := by
    rw [← hval]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (k := 12) ep.ne').mp
      (exponent_multiple_4096 hn hs he)
  have hpBasic : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hP p hp).1, by have := (hP p hp).2; omega⟩
  obtain ⟨_, _, h15, h19, h21⟩ := five_scales hpBasic E
  have hm : e % (2 * 2 ^ s) = 2 ^ s := hsplit ▸ residue_of_odd_multiple hk
  have hskip : s ∉ ({15, 19, 21} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact h15 hm
    · exact h19 hm
    · exact h21 hm
  have hd : 1 + 3 ^ (2 ^ s) ∣ 1 + 3 ^ e := by
    rw [hsplit, pow_mul]
    simpa only [one_pow, add_comm] using hk.nat_add_dvd_pow_add_pow (3 ^ (2 ^ s)) 1
  have hpair : (2 ^ padicValNat 2 n + 1) * (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (padicValNat 2 n + 1) * 3 ^ e * ∏ p ∈ P, p := by
    change _ ∣ 2 ^ (padicValNat 2 n + 1) * 3 ^ n.factorization 3 * ∏ p ∈ P, p
    rw [← E]
    exact mul_dvd_mul (mul_dvd_mul (dvd_refl _) hd) (dvd_refl _)
  have hbase : (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (padicValNat 2 n + 1) * 3 ^ e * ∏ p ∈ P, p :=
    (mul_dvd_mul (dvd_mul_left (1 + 3 ^ (2 ^ s)) (2 ^ padicValNat 2 n + 1)) (dvd_refl _)).trans hpair
  have bound := hB s _ _ P h12 hskip hP hbase
  exact (hA s _ _ P h12 hskip hP hpair).trans (Finset.le_sup (Finset.mem_range.mpr (by omega)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
