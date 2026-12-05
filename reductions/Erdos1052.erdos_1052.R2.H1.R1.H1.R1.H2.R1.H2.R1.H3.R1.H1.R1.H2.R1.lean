import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2
-- Credit: @muhuuh
-- Split on whether 3 divides n. In both branches main derives, from the unitary
-- divisor product, that the whole seed 2^a + 1 divides n, and a prime q ≡ 2 (mod 3):
--  * 3 ∤ n: then p ≡ 1 (mod 3), and the Fermat number F_k (≡ 2 mod 3) has a prime
--    factor q ≡ 2 (mod 3) that divides n with exponent at least 2;
--  * 3 ∣ n: some odd prime q ≡ 2 (mod 3) divides n to an odd exponent (it carries the 3).

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)

/-- Every factor 1 + q^(v_q n) of the unitary divisor product divides 2n. -/
theorem shift_dvd_two_mul {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors) :
    1 + q ^ n.factorization q ∣ 2 * n := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  rw [← hsum]
  exact Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hq

/-- An odd divisor of a factor 1 + q^(v_q n) divides n. -/
theorem odd_shift_dvd {n q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors)
    (hd : Odd d) (hdq : d ∣ 1 + q ^ n.factorization q) : d ∣ n :=
  (Nat.Coprime.dvd_mul_left (Nat.coprime_two_right.mpr hd)).mp (hdq.trans (shift_dvd_two_mul hn hq))

/-- The seed 2^a + 1 (a = v_2 n > 0) divides n. -/
theorem seed_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 0 < n.factorization 2) :
    2 ^ n.factorization 2 + 1 ∣ n := by
  have mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  exact odd_shift_dvd hn mem ((even_two.pow_of_ne_zero h2.ne').add_one) (by rw [add_comm])

theorem fermat_dvd_seed {k u : ℕ} (hu : Odd u) : Nat.fermatNumber k ∣ 2 ^ (2 ^ k * u) + 1 := by
  have d := hu.nat_add_dvd_pow_add_pow (2 ^ 2 ^ k) 1
  rw [one_pow, ← pow_mul] at d
  simpa [Nat.fermatNumber] using d

theorem two_pow_even_mod_three {m : ℕ} (h : Even m) : 2 ^ m % 3 = 1 := by
  obtain ⟨c, rfl⟩ := h
  rw [← two_mul, pow_mul, Nat.pow_mod]
  norm_num

theorem fermat_mod_three {k : ℕ} (hk : 0 < k) : Nat.fermatNumber k % 3 = 2 := by
  have h := two_pow_even_mod_three (even_two.pow_of_ne_zero hk.ne' : Even (2 ^ k))
  simp only [Nat.fermatNumber]
  omega

theorem pow_mod_three_of_two {q e : ℕ} (hq : q % 3 = 2) :
    q ^ e % 3 = if Even e then 1 else 2 := by
  rw [Nat.pow_mod, hq]
  rcases Nat.even_or_odd e with he | he
  · rw [if_pos he]
    exact two_pow_even_mod_three he
  · rw [if_neg (Nat.not_even_iff_odd.mpr he)]
    obtain ⟨c, rfl⟩ := he
    rw [pow_succ, Nat.mul_mod, two_pow_even_mod_three ⟨c, by ring⟩]

/-- When 3 ∣ n, the factor 3 of 2n is carried by an odd prime q ≡ 2 (mod 3) of odd exponent. -/
theorem three_witness {n k u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hk : 0 < k)
    (ha : n.factorization 2 = 2 ^ k * u) (three : 3 ∣ n) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ n ∧ q % 3 = 2 ∧ Odd (n.factorization q) := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have h3 : 3 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hsum]
    exact dvd_mul_of_dvd_right three 2
  obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h3
  have qp := Nat.prime_of_mem_primeFactors hq
  have qn := Nat.dvd_of_mem_primeFactors hq
  have epos : 0 < n.factorization q := qp.factorization_pos_of_dvd hpos.ne' qn
  have q2 : q ≠ 2 := by
    rintro rfl
    have ev : Even (n.factorization 2) := by
      rw [ha]
      exact (even_two.pow_of_ne_zero hk.ne').mul_right _
    have := two_pow_even_mod_three ev
    omega
  have q0 : q % 3 ≠ 0 := by
    intro h
    have e3 : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp (Nat.dvd_of_mod_eq_zero h)).symm
    subst e3
    have : 3 ∣ 3 ^ n.factorization 3 := dvd_pow_self 3 epos.ne'
    omega
  have q1 : q % 3 ≠ 1 := by
    intro h
    have : q ^ n.factorization q % 3 = 1 := by rw [Nat.pow_mod, h, one_pow]; norm_num
    omega
  have qm : q % 3 = 2 := by omega
  refine ⟨q, qp, q2, qn, qm, ?_⟩
  have hm := pow_mod_three_of_two (e := n.factorization q) qm
  by_contra hev
  rw [if_pos (Nat.not_odd_iff_even.mp hev)] at hm
  omega

/-- When 3 ∤ n, the Fermat number F_k has a prime factor q ≡ 2 (mod 3), and q divides n
with exponent at least 2 (exponent 1 would put 3 ∣ 1 + q ∣ 2n). -/
theorem no_three_witness {n k u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hk : 0 < k) (hu : Odd u)
    (ha : n.factorization 2 = 2 ^ k * u) (no3 : ¬ 3 ∣ n) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ Nat.fermatNumber k ∧ q % 3 = 2 ∧ 2 ≤ n.factorization q := by
  have hpos := hn.2
  obtain ⟨q, qp, qd, qm⟩ := OMA.FermatPrimitiveLayers.exists_prime_mod3 _ (fermat_mod_three hk)
  have a0 : 0 < n.factorization 2 := by
    rw [ha]
    exact Nat.mul_pos (by positivity) hu.pos
  have seed := seed_dvd hn a0
  rw [ha] at seed
  have qn : q ∣ n := qd.trans ((fermat_dvd_seed hu).trans seed)
  have q2 : q ≠ 2 := by
    rintro rfl
    have e : 2 ∣ (2 : ℕ) ^ (2 ^ k) := dvd_pow_self 2 (by positivity)
    have : 2 ∣ 2 ^ (2 ^ k) + 1 := by simpa [Nat.fermatNumber] using qd
    exact (by decide : ¬ 2 ∣ (1 : ℕ)) ((Nat.dvd_add_right e).mp this)
  refine ⟨q, qp, q2, qd, qm, ?_⟩
  have pos := qp.factorization_pos_of_dvd hpos.ne' qn
  by_contra! small
  have one : n.factorization q = 1 := by omega
  have qmem := Nat.mem_primeFactors.mpr ⟨qp, qn, hpos.ne'⟩
  have d3 : 3 ∣ 1 + q ^ n.factorization q := by
    rw [one, pow_one]
    omega
  exact no3 (odd_shift_dvd hn qmem (by decide) d3)

/-- A Fermat prime factor that is not 2 modulo 3 is 1 modulo 3. -/
theorem fermat_factor_mod_three {k p : ℕ} (hk : 0 < k) (pp : p.Prime) (fermat : p ∣ Nat.fermatNumber k)
    (h : p % 3 ≠ 2) : p % 3 = 1 := by
  have h0 : p % 3 ≠ 0 := by
    intro h0
    have e3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    subst e3
    have := fermat_mod_three hk
    omega
  omega

/-- No 3 in n: the Fermat divisor p is 1 modulo 3, the seed 2^a + 1 divides n, and F_k
supplies a prime q ≡ 2 (mod 3) dividing n to exponent at least 2. -/
def H1 : Prop := ∃ B : ℕ, ∀ n k u : ℕ, Erdos1052.IsUnitaryPerfect n →
  4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
  6 ≤ n.factorization 2 → 0 < k → Odd u → n.factorization 2 = 2 ^ k * u →
  ∀ p j : ℕ, p.Prime → p ∣ Nat.fermatNumber k → p ^ j ∣ u → p ^ (j+1) ∣ n → 0 < j →
    p % 3 = 1 → ¬ 3 ∣ n → 2 ^ n.factorization 2 + 1 ∣ n →
    (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ Nat.fermatNumber k ∧ q % 3 = 2 ∧ 2 ≤ n.factorization q) →
    (∃ f : Fin j → ℕ, Function.Injective f ∧ ∀ i,
      f i ∈ (2^(n.factorization 2)+1).primeFactors ∧ f i ∈ n.primeFactors ∧ f i ≠ 2 ∧ f i ≠ p ∧
      orderOf (-((2 : ZMod (f i))^(2^k))) = p^(i.val+1) ∧
      2^(k+1)*p^(i.val+1) ∣ f i-1) →
    p ^ j ≤ B

/-- 3 divides n: the seed 2^a + 1 divides n, and an odd prime q ≡ 2 (mod 3) divides n to an
odd exponent. -/
def H2 : Prop := ∃ B : ℕ, ∀ n k u : ℕ, Erdos1052.IsUnitaryPerfect n →
  4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
  6 ≤ n.factorization 2 → 0 < k → Odd u → n.factorization 2 = 2 ^ k * u →
  ∀ p j : ℕ, p.Prime → p ∣ Nat.fermatNumber k → p ^ j ∣ u → p ^ (j+1) ∣ n → 0 < j →
    3 ∣ n → 2 ^ n.factorization 2 + 1 ∣ n →
    (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ n ∧ q % 3 = 2 ∧ Odd (n.factorization q)) →
    (∃ f : Fin j → ℕ, Function.Injective f ∧ ∀ i,
      f i ∈ (2^(n.factorization 2)+1).primeFactors ∧ f i ∈ n.primeFactors ∧ f i ≠ 2 ∧ f i ≠ p ∧
      orderOf (-((2 : ZMod (f i))^(2^k))) = p^(i.val+1) ∧
      2^(k+1)*p^(i.val+1) ∣ f i-1 ∧ (p % 3 = 2 → f i % 3 = 2)) →
    p ^ j ≤ B

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  rintro ⟨B₁, hb₁⟩ ⟨B₂, hb₂⟩
  refine ⟨max B₁ B₂, ?_⟩
  intro n k u hn simple six hk hu a p j prime fermat div lift positive other ranks
  have seed : 2 ^ n.factorization 2 + 1 ∣ n := seed_dvd hn (by omega)
  obtain ⟨f, inj, hf⟩ := ranks
  by_cases three : 3 ∣ n
  · have family : ∃ f : Fin j → ℕ, Function.Injective f ∧ ∀ i,
        f i ∈ (2^(n.factorization 2)+1).primeFactors ∧ f i ∈ n.primeFactors ∧ f i ≠ 2 ∧ f i ≠ p ∧
        orderOf (-((2 : ZMod (f i))^(2^k))) = p^(i.val+1) ∧
        2^(k+1)*p^(i.val+1) ∣ f i-1 ∧ (p % 3 = 2 → f i % 3 = 2) := by
      refine ⟨f, inj, fun i => ?_⟩
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hf i
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact (hb₂ n k u hn simple six hk hu a p j prime fermat div lift positive three seed
      (three_witness hn hk a three) family).trans (le_max_right _ _)
  · have p3 : p % 3 = 1 := by
      apply fermat_factor_mod_three hk prime fermat
      rcases other with h | h
      · exact h
      · exact absurd h three
    have family : ∃ f : Fin j → ℕ, Function.Injective f ∧ ∀ i,
        f i ∈ (2^(n.factorization 2)+1).primeFactors ∧ f i ∈ n.primeFactors ∧ f i ≠ 2 ∧ f i ≠ p ∧
        orderOf (-((2 : ZMod (f i))^(2^k))) = p^(i.val+1) ∧
        2^(k+1)*p^(i.val+1) ∣ f i-1 := by
      refine ⟨f, inj, fun i => ?_⟩
      obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := hf i
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    exact (hb₁ n k u hn simple six hk hu a p j prime fermat div lift positive p3 three seed
      (no_three_witness hn hk hu a three) family).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
