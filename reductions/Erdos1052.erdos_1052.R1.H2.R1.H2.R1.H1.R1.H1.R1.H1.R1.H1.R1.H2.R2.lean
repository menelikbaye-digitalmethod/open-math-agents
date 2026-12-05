import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @proxical

/-!
Write a = 16m for the exponent of two in n. Each prime power r^t dividing
the odd integer m occurs as the exact order of -65536 modulo a prime of
both n and 2^a + 1. Distinct levels require distinct primes, and 65537
has order one. Thus at most |S| - 1 levels can be witnessed only by
repeated primes. The two remaining estimates concern the possible first
levels and the number of levels witnessed by simple primes, respectively.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2

/-- Bound prime orders in the first layer, uniformly at each pair of indices. -/
def H1 : Prop :=
  ∀ j : Fin 45 × Fin 1738537, ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    128 ∣ n.factorization 65537 →
    ∀ r : ℕ, r.Prime → ∀ q ∈ n.primeFactors, q ∣ 2 ^ padicValNat 2 n + 1 →
      orderOf (-(65536 : ZMod q)) = r → r ≤ P

/-- For a fixed prime r, bound the number of different positive r-power
levels represented by prime divisors with multiplicity one in n. -/
def H2 : Prop :=
  ∀ (j : Fin 45 × Fin 1738537) (r : ℕ), r.Prime → ∃ C : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    128 ∣ n.factorization 65537 →
    ∀ T : Finset ℕ, (∀ t ∈ T, 0 < t ∧ ∃ q ∈ n.primeFactors, n.factorization q = 1 ∧
      q ∣ 2 ^ padicValNat 2 n + 1 ∧ orderOf (-(65536 : ZMod q)) = r ^ t) → T.card ≤ C

lemma linear_le_power {x k : ℕ} (hx : 3 ≤ x) (hk : 2 ≤ k) :
    (x + 1) * k ≤ x ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    calc
      (x + 1) * 2 ≤ x * 3 := by omega
      _ ≤ x ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul_left x hx
  | succ k hk ih =>
    have step := Nat.mul_le_mul_left k hx
    calc
      (x + 1) * (k + 1) ≤ (x + 1) * (k * x) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = ((x + 1) * k) * x := (Nat.mul_assoc ..).symm
      _ ≤ x ^ (k + 1) := by simpa only [pow_succ] using Nat.mul_le_mul_right x ih

/-- If every prime of the quotient also divided x + 1, odd-prime lifting
would make the whole quotient divide r. Its size rules this out. -/
theorem fresh_prime {x r : ℕ} (hx : 3 ≤ x) (heven : Even x) (hr : r.Prime)
    (hodd : Odd r) : ∃ q : ℕ, q.Prime ∧ q ∣ x ^ r + 1 ∧ ¬ q ∣ x + 1 := by
  obtain ⟨Q, hQ⟩ : x + 1 ∣ x ^ r + 1 := by
    simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow x 1
  have large : r < Q := by
    by_contra! h
    have upper := Nat.mul_le_mul_left (x + 1) h
    rw [← hQ] at upper
    have lower := linear_le_power hx hr.two_le
    omega
  have hQ0 : Q ≠ 0 := by omega
  by_contra! hold
  have divides : Q ∣ r := by
    apply (Nat.factorization_le_iff_dvd hQ0 hr.ne_zero).mp
    intro q
    by_cases hp : q.Prime
    · by_cases hd : q ∣ Q
      · have htop : q ∣ x ^ r + 1 := hQ ▸ dvd_mul_of_dvd_right hd _
        have hbase := hold q hp htop
        have hq2 : q ≠ 2 := by
          rintro rfl
          obtain ⟨v, hv⟩ := heven
          omega
        have hn : ¬ q ∣ x := fun h => hp.not_dvd_one ((Nat.dvd_add_right h).mp hbase)
        let : Fact q.Prime := ⟨hp⟩
        have h := padicValNat.pow_add_pow (y := 1) (hp.odd_of_ne_two hq2) hbase hn hodd
        rw [one_pow, hQ, padicValNat.mul (by omega) hQ0] at h
        rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
        omega
      · simp [Nat.factorization_eq_zero_of_not_dvd hd]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact large.not_ge (Nat.le_of_dvd hr.pos divides)

/-- A prime power in the odd exponent has a prime of precisely that
multiplicative order for the negative base. -/
theorem primitive_layer {r : ℕ} (hr : r.Prime) (hodd : Odd r) (k : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 65536 ^ (r ^ (k + 1)) + 1 ∧
      orderOf (-(65536 : ZMod q)) = r ^ (k + 1) := by
  let x : ℕ := 65536 ^ (r ^ k)
  have hk : 0 < r ^ k := pow_pos hr.pos _
  have hx : 3 ≤ x := (show 3 ≤ 65536 by decide).trans (Nat.le_pow hk)
  have heven : Even x := (show Even (65536 : ℕ) from ⟨32768, rfl⟩).pow_of_ne_zero hk.ne'
  obtain ⟨q, hq, hdiv, hfresh⟩ := fresh_prime hx heven hr hodd
  have htop : q ∣ 65536 ^ (r ^ (k + 1)) + 1 := by
    simpa only [x, pow_succ r k, pow_mul] using hdiv
  refine ⟨q, hq, htop, ?_⟩
  let : Fact q.Prime := ⟨hq⟩
  let : Fact r.Prime := ⟨hr⟩
  apply orderOf_eq_prime_pow
  · intro h
    rw [(hodd.pow (n := k)).neg_pow] at h
    apply hfresh
    apply (ZMod.natCast_eq_zero_iff (x + 1) q).mp
    dsimp [x]
    push_cast
    linear_combination -h
  · have h := (ZMod.natCast_eq_zero_iff _ _).mpr htop
    push_cast at h
    rw [(hodd.pow (n := k + 1)).neg_pow]
    linear_combination -h

lemma level_in_seed {m r t : ℕ} (hm : Odd m) (hr : r.Prime) (ht : 0 < t)
    (hd : r ^ t ∣ m) : ∃ q : ℕ, q.Prime ∧ q ∣ 65536 ^ m + 1 ∧
      orderOf (-(65536 : ZMod q)) = r ^ t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have oddr := hm.of_dvd_nat ((dvd_pow_self r (Nat.succ_ne_zero k)).trans hd)
  obtain ⟨q, hq, hdiv, hord⟩ := primitive_layer hr oddr k
  obtain ⟨d, hd⟩ := hd
  have oddd := (Nat.odd_mul.mp (hd ▸ hm)).2
  refine ⟨q, hq, hdiv.trans ?_, hord⟩
  rw [hd, pow_mul]
  simpa only [one_pow] using oddd.nat_add_dvd_pow_add_pow (65536 ^ (r ^ (k + 1))) 1

/-- Multiply the individual prime-power bounds over the finite set of
possible prime divisors. -/
lemma assemble_bound {m P : ℕ} (hm : m ≠ 0) (B : ℕ → ℕ)
    (h : ∀ r ∈ m.primeFactors, r ≤ P ∧ m.factorization r ≤ B r) :
    m ≤ ∏ r ∈ Finset.Icc 1 P, r ^ B r := by
  have sub : m.primeFactors ⊆ Finset.Icc 1 P := fun r hr =>
    Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hr).one_lt.le, (h r hr).1⟩
  calc
    m = ∏ r ∈ m.primeFactors, r ^ m.factorization r :=
      Nat.prod_primeFactors_pow_factorization hm
    _ ≤ ∏ r ∈ m.primeFactors, r ^ B r := Finset.prod_le_prod' fun r hr =>
      Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hr).pos (h r hr).2
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le' sub fun r hr _ =>
      Nat.one_le_pow _ _ (Finset.mem_Icc.mp hr).1

lemma odd_quotient {a : ℕ} (h : a % 32 = 16) : Odd (a / 16) := Nat.odd_iff.mpr (by omega)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro horizontal vertical j
  obtain ⟨P, hP⟩ := horizontal j
  let C (r : ℕ) := if hr : r.Prime then (vertical j r hr).choose else 0
  refine ⟨16 * ∏ r ∈ Finset.Icc 1 P, r ^ (C r + (j.1.val - 1)), ?_⟩
  intro n hn hns S hS hmin hprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
    h223 h607 h48 hlower htwo h32 hF hthree hcard hindex hne h128
  specialize hP n hn hns S hS hmin hprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
    h223 h607 h48 hlower htwo h32 hF hthree hcard hindex hne h128
  let m := padicValNat 2 n / 16
  have ha : padicValNat 2 n = 16 * m := (Nat.mul_div_cancel' h16).symm
  have hm : Odd m := odd_quotient h32
  have hpow : 65536 ^ m = 2 ^ padicValNat 2 n := by rw [ha, pow_mul]; rfl
  have two : 2 ∣ n := by
    have hle : 1 ≤ n.factorization 2 := by
      rw [Nat.factorization_def _ Nat.prime_two]
      exact (show 1 ≤ 48 by decide).trans h48
    simpa only [pow_one] using (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mpr hle
  have seed := UnitaryForcedKernelPrime.component_dvd hn Nat.prime_two two
  rw [Nat.factorization_def _ Nat.prime_two] at seed
  have no_two : ¬ 2 ∣ 65536 ^ m + 1 := by
    obtain ⟨v, hv⟩ := (show Even (65536 : ℕ) from ⟨32768, rfl⟩).pow_of_ne_zero hm.pos.ne'
    clear * - hv
    omega
  have witness {r t : ℕ} (hr : r.Prime) (ht : 0 < t) (hd : r ^ t ∣ m) :
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧
        orderOf (-(65536 : ZMod q)) = r ^ t := by
    obtain ⟨q, hq, hqm, hord⟩ := level_in_seed hm hr ht hd
    have hq2 : q ≠ 2 := fun he => no_two (he ▸ hqm)
    rw [hpow] at hqm
    have hqn := (hq.dvd_mul.mp (hqm.trans seed)).resolve_left
      (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
    exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩, hq2, hqm, hord⟩
  have hFmem : 65537 ∈ S := (hS _).mpr ⟨by norm_num, by decide, hF⟩
  rw [ha]
  apply Nat.mul_le_mul_left 16
  apply assemble_bound hm.pos.ne'
  intro r hrm
  have hr := Nat.prime_of_mem_primeFactors hrm
  obtain ⟨q, hq, _, hdiv, hord⟩ := witness hr (t := 1) (by decide)
    (by simpa only [pow_one] using Nat.dvd_of_mem_primeFactors hrm)
  refine ⟨hP r hr q hq hdiv (by simpa only [pow_one] using hord), ?_⟩
  let I := Finset.Ioc 0 (m.factorization r)
  let D := (S.erase 65537).image (fun p => Nat.log r (orderOf (-(65536 : ZMod p))))
  have hsimple : (I \ D).card ≤ C r := by
    rw [show C r = (vertical j r hr).choose from dif_pos hr]
    apply (vertical j r hr).choose_spec n hn hns S hS hmin hprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h223 h607 h48 hlower htwo h32 hF hthree hcard hindex hne h128
    intro t ht
    obtain ⟨htI, htD⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨ht0, htle⟩ := Finset.mem_Ioc.mp htI
    obtain ⟨p, hpn, hp2, hdiv, hord⟩ := witness hr ht0
      ((hr.pow_dvd_iff_le_factorization hm.pos.ne').mpr htle)
    have hpF : p ≠ 65537 := by
      rintro rfl
      have hbase : -(65536 : ZMod 65537) = 1 := by decide
      rw [hbase, orderOf_one] at hord
      exact (one_lt_pow₀ hr.one_lt ht0.ne').ne hord
    have outside : p ∉ S := by
      intro hpS
      apply htD
      exact Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨hpF, hpS⟩,
        by rw [hord, Nat.log_pow hr.one_lt]⟩
    have prime := Nat.prime_of_mem_primeFactors hpn
    have hp0 := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpn)
    have hlt : ¬ 2 ≤ n.factorization p := fun h => outside ((hS p).mpr
      ⟨prime, hp2, (prime.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    exact ⟨ht0, p, hpn, by clear * - hp0 hlt; omega, hdiv, hord⟩
  have hD : D.card ≤ j.1.val - 1 := by
    calc
      D.card ≤ (S.erase 65537).card := Finset.card_image_le
      _ = j.1.val - 1 := by rw [Finset.card_erase_of_mem hFmem, hcard]
  have hc := Finset.card_le_card_sdiff_add_card (s := I) (t := D)
  have hI : I.card = m.factorization r := by simp [I]
  clear * - hc hI hD hsimple
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2
