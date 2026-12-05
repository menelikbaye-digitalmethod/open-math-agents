import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2

/-!
# 2-adic residue class, seed-divisor rigidity, and non-admissible prime localization for H3.R2.H1

Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H1` (bounding `S.card` on multi-prime
non-admissible cores) by deriving the 2-adic balance equation, quadratic prime localization
`∃ z ∈ S, z ≤ 526 * S.card * (S.card + 3)`, and splitting 4-way on `a = padicValNat 2 n mod 8`:
- `H1`: `Odd a` with `3 ∣ 2^a + 1`, `3 ∣ n`, `¬ 5 ∣ 2^a + 1`.
- `H2`: `a % 4 = 2` with `5 ∣ 2^a + 1`, `5 ∣ n`, `¬ 3 ∣ 2^a + 1`, and `q % 4 = 1` for primes `q ∣ 2^a + 1`.
- `H3`: `a % 8 = 4` with `17 ∣ 2^a + 1`, `17 ∣ n`, `¬ 3 ∣ 2^a + 1`, `¬ 5 ∣ 2^a + 1`, and `q % 8 = 1`.
- `H4`: `8 ≤ a`, `8 ∣ a` with `¬ 3, 5, 17 ∣ 2^a + 1` and `q % 16 = 1` for primes `q ∣ 2^a + 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H1_R1

open scoped Classical

/-- Odd `padicValNat 2 n` branch with forced `3 ∣ 2^a + 1`, `3 ∣ n`, 2-adic budget, and quadratic
localization of a repeated prime in `S`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∃ z ∈ S, z.Prime ∧ z ≤ 526 * S.card * (S.card + 3)) →
    1 ≤ padicValNat 2 n → Odd (padicValNat 2 n) →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    3 ∣ 2 ^ padicValNat 2 n + 1 → 3 ∣ n → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    S.card ≤ A

/-- `a % 4 = 2` branch with forced `5 ∣ 2^a + 1`, `5 ∣ n`, `¬ 3 ∣ 2^a + 1`, and `q % 4 = 1`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∃ z ∈ S, z.Prime ∧ z ≤ 526 * S.card * (S.card + 3)) →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    5 ∣ 2 ^ padicValNat 2 n + 1 → 5 ∣ n → ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    S.card ≤ A

/-- `a % 8 = 4` branch with forced `17 ∣ 2^a + 1`, `17 ∣ n`, `¬ 3, 5 ∣ 2^a + 1`, and `q % 8 = 1`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∃ z ∈ S, z.Prime ∧ z ≤ 526 * S.card * (S.card + 3)) →
    padicValNat 2 n % 8 = 4 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    17 ∣ 2 ^ padicValNat 2 n + 1 → 17 ∣ n →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    S.card ≤ A

/-- `8 ∣ a` branch (`8 ≤ a`) with `¬ 3, 5, 17 ∣ 2^a + 1` and `q % 16 = 1` for primes `q ∣ 2^a + 1`. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∃ z ∈ S, z.Prime ∧ z ≤ 526 * S.card * (S.card + 3)) →
    8 ≤ padicValNat 2 n → 8 ∣ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 16 = 1) →
    S.card ≤ A

lemma one_le_two_val {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hcard : 2 ≤ S.card) :
    1 ≤ padicValNat 2 n := by
  have hpos : 0 < n := hn.2
  obtain ⟨p, hpS, q, hqS, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨hp_prime, hp2, hp2d⟩ := (hS p).mp hpS
  obtain ⟨hq_prime, hq2, hq2d⟩ := (hS q).mp hqS
  have hp_mem : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp_prime, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2d, hpos.ne'⟩
  have hq_mem : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq_prime, (dvd_pow_self q (by decide : 2 ≠ 0)).trans hq2d, hpos.ne'⟩
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hp_mem
    · exact hq_mem
  have h4dvd : 4 ∣ 2 * n := by
    rw [← hbal]
    have hprod := Finset.prod_dvd_prod_of_subset ({p, q} : Finset ℕ) n.primeFactors
      (fun r => 1 + r ^ n.factorization r) hsub
    rw [Finset.prod_pair hpq] at hprod
    have hdp : 2 ∣ 1 + p ^ n.factorization p := by
      rw [add_comm, ← even_iff_two_dvd]
      exact (hp_prime.odd_of_ne_two hp2).pow.add_one
    have hdq : 2 ∣ 1 + q ^ n.factorization q := by
      rw [add_comm, ← even_iff_two_dvd]
      exact (hq_prime.odd_of_ne_two hq2).pow.add_one
    exact (show (4 : ℕ) = 2 * 2 by decide) ▸ (mul_dvd_mul hdp hdq).trans hprod
  have h2n : 2 ^ 1 ∣ n := by rw [pow_one]; omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (padicValNat_dvd_iff_le hpos.ne').mp h2n

lemma two_adic_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ padicValNat 2 n) :
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
  have hpos : 0 < n := hn.2
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hnz : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
  have hlhs := congrArg (fun m => m.factorization 2) hbal
  rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, h2fac] at hlhs
  rw [← Finset.add_sum_erase n.primeFactors (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem]
    at hlhs
  have hodd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have hd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro h2
    have := (Nat.dvd_add_iff_left hd).mpr h2
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd hodd, zero_add] at hlhs
  omega

lemma seed_dvd_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, add_comm, ← h2fac]
  exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem

lemma mod_pow2_of_dvd_two_pow_add_one {q a t : ℕ} (hq : q.Prime) (ha : 1 ≤ a)
    (hdvd_a : 2 ^ t ∣ a) (hdvd : q ∣ 2 ^ a + 1) : q % (2 ^ (t + 1)) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, rfl⟩ := hdvd_a
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hpow : 2 ∣ 2 ^ (2 ^ t * k) := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_iff_right hpow).mpr hdvd
    omega
  have hcast : ((2 ^ (2 ^ t * k) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hcast
  have hneg : ((2 : ZMod q) ^ k) ^ (2 ^ t) = -1 := by
    rw [← pow_mul, mul_comm k (2 ^ t)]
    exact eq_neg_of_add_eq_zero_left hcast
  have hne0 : ((2 : ZMod q) ^ k) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity : 2 ^ t ≠ 0)] at hneg
    have h01 : (0 : ZMod q) = 1 := by
      have := congrArg Neg.neg hneg
      simp at this
    exact zero_ne_one h01
  let u : (ZMod q)ˣ := Units.mk0 ((2 : ZMod q) ^ k) hne0
  have hut : u ^ (2 ^ t) = -1 := Units.ext (by simpa [u] using hneg)
  have hut1 : u ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ, pow_mul, hut]
    exact Units.ext (by simp)
  have hne1 : u ^ (2 ^ t) ≠ 1 := by
    rw [hut]
    intro heq
    have h2z : (2 : ZMod q) = 0 := by
      have hval := congrArg Units.val heq
      simp only [Units.val_neg, Units.val_one] at hval
      have : (1 : ZMod q) + 1 = 0 := by
        calc
          (1 : ZMod q) + 1 = 1 + -1 := by rw [hval]
          _ = 0 := add_neg_cancel 1
      simpa [one_add_one_eq_two] using this
    have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2z)
    exact hq2 ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp h2dvd).symm
  have hord : orderOf u = 2 ^ (t + 1) := by
    have hd : orderOf u ∣ 2 ^ (t + 1) := orderOf_dvd_of_pow_eq_one hut1
    obtain ⟨j, hjle, hjeq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hnotle : ¬ j ≤ t := by
      intro hjt
      have hdt : orderOf u ∣ 2 ^ t := by rw [hjeq]; exact Nat.pow_dvd_pow 2 hjt
      exact hne1 (orderOf_dvd_iff_pow_eq_one.mp hdt)
    have hjeqt : j = t + 1 := by omega
    rw [hjeq, hjeqt]
  have hdiv : 2 ^ (t + 1) ∣ q - 1 := by
    have hc : orderOf u ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
    rwa [hord, ZMod.card_units_eq_totient, Nat.totient_prime hq] at hc
  obtain ⟨r, hr⟩ := hdiv
  have hqge : 1 ≤ q := hq.one_lt.le
  have hqeq : q = 2 ^ (t + 1) * r + 1 := by omega
  have hlt1 : 1 < 2 ^ (t + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [hqeq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]

lemma two_pow_mod_three (a : ℕ) : (2 ^ a) % 3 = (2 ^ (a % 2)) % 3 := by
  have hdiv : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
  have h4 : (2 ^ 2) % 3 = 1 := by decide
  conv_lhs => rw [hdiv]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ 2), h4, one_pow]
  simp only [Nat.one_mod, one_mul, Nat.mod_mod]

lemma two_pow_mod_five (a : ℕ) : (2 ^ a) % 5 = (2 ^ (a % 4)) % 5 := by
  have hdiv : a = 4 * (a / 4) + a % 4 := (Nat.div_add_mod a 4).symm
  have h16 : (2 ^ 4) % 5 = 1 := by decide
  conv_lhs => rw [hdiv]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ 4), h16, one_pow]
  simp only [Nat.one_mod, one_mul, Nat.mod_mod]

lemma two_pow_mod_seventeen (a : ℕ) : (2 ^ a) % 17 = (2 ^ (a % 8)) % 17 := by
  have hdiv : a = 8 * (a / 8) + a % 8 := (Nat.div_add_mod a 8).symm
  have h256 : (2 ^ 8) % 17 = 1 := by decide
  conv_lhs => rw [hdiv]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ 8), h256, one_pow]
  simp only [Nat.one_mod, one_mul, Nat.mod_mod]

lemma odd_facts {a : ℕ} (ha : Odd a) : 3 ∣ 2 ^ a + 1 ∧ ¬ 5 ∣ 2 ^ a + 1 := by
  have h2 : a % 2 = 1 := Nat.odd_iff.mp ha
  refine ⟨Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, two_pow_mod_three, h2]; decide), ?_⟩
  intro h5
  have h0 := Nat.mod_eq_zero_of_dvd h5
  rw [Nat.add_mod, two_pow_mod_five] at h0
  have h4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases h4 with h | h <;> (rw [h] at h0; norm_num at h0)

lemma mod4_eq2_facts {a : ℕ} (ha : a % 4 = 2) :
    2 ∣ a ∧ 5 ∣ 2 ^ a + 1 ∧ ¬ 3 ∣ 2 ^ a + 1 := by
  refine ⟨Nat.dvd_of_mod_eq_zero (by omega),
    Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, two_pow_mod_five, ha]; decide), ?_⟩
  intro h3
  have h0 := Nat.mod_eq_zero_of_dvd h3
  have h2 : a % 2 = 0 := by omega
  rw [Nat.add_mod, two_pow_mod_three, h2] at h0
  norm_num at h0

lemma mod8_eq4_facts {a : ℕ} (ha : a % 8 = 4) :
    4 ∣ a ∧ 17 ∣ 2 ^ a + 1 ∧ ¬ 3 ∣ 2 ^ a + 1 ∧ ¬ 5 ∣ 2 ^ a + 1 := by
  refine ⟨Nat.dvd_of_mod_eq_zero (by omega),
    Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, two_pow_mod_seventeen, ha]; decide), ?_, ?_⟩
  · intro h3
    have h0 := Nat.mod_eq_zero_of_dvd h3
    have h2 : a % 2 = 0 := by omega
    rw [Nat.add_mod, two_pow_mod_three, h2] at h0
    norm_num at h0
  · intro h5
    have h0 := Nat.mod_eq_zero_of_dvd h5
    have h4 : a % 4 = 0 := by omega
    rw [Nat.add_mod, two_pow_mod_five, h4] at h0
    norm_num at h0

lemma mod8_eq0_facts {a : ℕ} (ha1 : 1 ≤ a) (ha : a % 8 = 0) :
    8 ≤ a ∧ 8 ∣ a ∧ ¬ 3 ∣ 2 ^ a + 1 ∧ ¬ 5 ∣ 2 ^ a + 1 ∧ ¬ 17 ∣ 2 ^ a + 1 := by
  refine ⟨by omega, Nat.dvd_of_mod_eq_zero ha, ?_, ?_, ?_⟩
  · intro h3
    have h0 := Nat.mod_eq_zero_of_dvd h3
    have h2 : a % 2 = 0 := by omega
    rw [Nat.add_mod, two_pow_mod_three, h2] at h0
    norm_num at h0
  · intro h5
    have h0 := Nat.mod_eq_zero_of_dvd h5
    have h4 : a % 4 = 0 := by omega
    rw [Nat.add_mod, two_pow_mod_five, h4] at h0
    norm_num at h0
  · intro h17
    have h0 := Nat.mod_eq_zero_of_dvd h17
    rw [Nat.add_mod, two_pow_mod_seventeen, ha] at h0
    norm_num at h0

lemma mod8_partition (a : ℕ) : Odd a ∨ a % 4 = 2 ∨ a % 8 = 4 ∨ a % 8 = 0 := by
  rw [Nat.odd_iff]
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2.H1 := by
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩ ⟨A₃, hA₃⟩ ⟨A₄, hA₄⟩
  refine ⟨max A₁ (max A₂ (max A₃ A₄)), ?_⟩
  intro n hn S hS hcard hbad
  have hloc := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2.exists_prime_le_of_nonadmissible
    S hcard (fun z hz => ((hS z).mp hz).1) hbad
  have ha1 : 1 ≤ padicValNat 2 n := one_le_two_val hn hS hcard
  have hbud := two_adic_budget hn ha1
  have hseed := seed_dvd_two_mul hn ha1
  rcases mod8_partition (padicValNat 2 n) with hodd | h2 | h4 | h0
  · obtain ⟨h3s, hnot5⟩ := odd_facts hodd
    have h3n : 3 ∣ n := (Nat.prime_three.dvd_mul.mp (h3s.trans hseed)).resolve_left (by decide)
    exact (hA₁ n hn S hS hcard hbad hloc ha1 hodd hbud h3s h3n hnot5).trans (le_max_left _ _)
  · obtain ⟨hd2, h5s, hnot3⟩ := mod4_eq2_facts h2
    have h5n : 5 ∣ n := (Nat.prime_five.dvd_mul.mp (h5s.trans hseed)).resolve_left (by decide)
    have hq4 : ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1 :=
      fun q hq hd => mod_pow2_of_dvd_two_pow_add_one (t := 1) hq ha1 hd2 hd
    exact (hA₂ n hn S hS hcard hbad hloc h2 hbud h5s h5n hnot3 hq4).trans
      ((le_max_left A₂ _).trans (le_max_right A₁ _))
  · obtain ⟨hd4, h17s, hnot3, hnot5⟩ := mod8_eq4_facts h4
    have h17n : 17 ∣ n :=
      ((by decide : Nat.Prime 17).dvd_mul.mp (h17s.trans hseed)).resolve_left (by decide)
    have hq8 : ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 :=
      fun q hq hd => mod_pow2_of_dvd_two_pow_add_one (t := 2) hq ha1 hd4 hd
    exact (hA₃ n hn S hS hcard hbad hloc h4 hbud h17s h17n hnot3 hnot5 hq8).trans
      (((le_max_left A₃ A₄).trans (le_max_right A₂ _)).trans (le_max_right A₁ _))
  · obtain ⟨ha8, hd8, hnot3, hnot5, hnot17⟩ := mod8_eq0_facts ha1 h0
    have hq16 : ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 16 = 1 :=
      fun q hq hd => mod_pow2_of_dvd_two_pow_add_one (t := 3) hq ha1 hd8 hd
    exact (hA₄ n hn S hS hcard hbad hloc ha8 hd8 hbud hnot3 hnot5 hnot17 hq16).trans
      (((le_max_right A₃ A₄).trans (le_max_right A₂ _)).trans (le_max_right A₁ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H1_R1
