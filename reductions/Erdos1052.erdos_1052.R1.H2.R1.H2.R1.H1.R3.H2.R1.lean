import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3
import Mathlib.NumberTheory.Fermat

/-! Split the uniform bound by the arithmetic source of a simple prime. The base-two source lies in one progression modulo 192. For a repeated odd base, order two corresponds to a linear factor, while higher orders select divisors of the exponent with odd quotient. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H2_R1

open scoped Classical

/-- Fermat-source primes in the progression forced by the 2-adic exponent and quadratic reciprocity. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    let P := (n.primeFactors.erase 2) \ S
    (P.filter (fun p => p % 192 = 1 ∧ p ∣ 2 ^ padicValNat 2 n + 1)).card ≤ K

/-- Linear factors from repeated prime powers of odd exponent. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    let P := (n.primeFactors.erase 2) \ S
    (P.filter (fun p => ∃ z ∈ S, Odd (n.factorization z) ∧ p ∣ z + 1)).card ≤ K

/-- Higher-order factors, indexed by the half-order d of z modulo p. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    let P := (n.primeFactors.erase 2) \ S
    (P.filter (fun p => ∃ z ∈ S, ∃ d : ℕ, 1 < d ∧ d ∣ n.factorization z ∧ Odd (n.factorization z / d) ∧
      orderOf (z : ZMod p) = 2*d ∧ 2*d ∣ p-1)).card ≤ K

lemma seed_congruence {a p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 16 ∣ a) (hit : p ∣ 2 ^ a + 1) : p % 64 = 1 := by
  obtain ⟨k, rfl⟩ := ha
  have first : p ∣ (2^k)^(2^4) + 1 := by
    simpa only [← pow_mul, show k * 2^4 = 16*k by omega] using hit
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hp2 first
  have mod8 : p % 8 = 1 := by norm_num at hj; omega
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl mod8)
  have castHit := (ZMod.natCast_eq_zero_iff _ p).mpr hit
  push_cast at castHit
  have squareHit : p ∣ (x.val ^ k) ^ (2^5) + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast
    have hpow : (x ^ k) ^ (2^5) = (2 : ZMod p) ^ (16*k) := by
      rw [hx, ← pow_two, ← pow_mul, ← pow_mul]
      congr 1
      omega
    simp only [ZMod.natCast_val, ZMod.cast_id]
    exact (congrArg (fun t : ZMod p => t+1) hpow).trans castHit
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hp2 squareHit
  norm_num at hj
  omega

lemma odd_source {b e p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hit : p ∣ 1 + b^e) :
    (Odd e ∧ p ∣ b+1) ∨ ∃ d : ℕ, 1 < d ∧ d ∣ e ∧ Odd (e/d) ∧
      orderOf (b : ZMod p) = 2*d ∧ 2*d ∣ p-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le hp2.symm⟩
  have hpow : (b : ZMod p)^e = -1 := by
    apply eq_neg_iff_add_eq_zero.mpr
    exact_mod_cast (ZMod.natCast_eq_zero_iff (b^e+1) p).mpr (by simpa [add_comm] using hit)
  have he : e ≠ 0 := by rintro rfl; simp [ZMod.neg_one_ne_one.symm] at hpow
  have hb : (b : ZMod p) ≠ 0 := by
    rintro hb
    rw [hb, zero_pow he] at hpow
    exact neg_ne_zero.mpr one_ne_zero hpow.symm
  let d := Nat.gcd (orderOf (b : ZMod p)) e
  have hd : d ∣ e := Nat.gcd_dvd_right _ _
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero he)
  have ord : orderOf (b : ZMod p) = 2*d := by
    have htwo : orderOf ((b : ZMod p)^e) = 2 := by
      rw [hpow, orderOf_neg_one, ringChar.eq (ZMod p) p, if_neg hp2]
    rw [orderOf_pow' _ he] at htwo
    calc
      _ = (orderOf (b : ZMod p) / d) * d := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
      _ = _ := by rw [show orderOf (b : ZMod p) / d = 2 from htwo]
  have odd : Odd (e/d) := by
    by_contra h
    obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp h
    have hdiv : orderOf (b : ZMod p) ∣ e := by
      refine ⟨k, ?_⟩
      calc e = e/d*d := (Nat.div_mul_cancel hd).symm
           _ = _ := by rw [hk, ord]; ring
    exact ZMod.neg_one_ne_one (hpow.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hdiv))
  by_cases h1 : d=1
  · left
    refine ⟨by simpa [h1] using odd, ?_⟩
    have hsq : (b : ZMod p)^2 = 1 := by simpa [ord,h1] using pow_orderOf_eq_one (b : ZMod p)
    rcases sq_eq_one_iff.mp hsq with h | h
    · rw [h, one_pow] at hpow
      exact (ZMod.neg_one_ne_one hpow.symm).elim
    · apply (ZMod.natCast_eq_zero_iff _ p).mp
      push_cast
      rw [h, neg_add_cancel]
  · exact Or.inr ⟨d, by omega, hd, odd, ord, ord ▸ ZMod.orderOf_dvd_card_sub_one hb⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3.H2 := by
  rintro ⟨K₁, seedBound⟩ ⟨K₂, linearBound⟩ ⟨K₃, higherBound⟩
  refine ⟨K₁ + K₂ + K₃, ?_⟩
  intro n hn hns S hS hsize hprod ha h16 h3 h5 h7 h19 h13 hmod
  let P := (n.primeFactors.erase 2) \ S
  let A := P.filter (fun p => p % 192 = 1 ∧ p ∣ 2 ^ padicValNat 2 n + 1)
  let B := P.filter (fun p => ∃ z ∈ S, Odd (n.factorization z) ∧ p ∣ z + 1)
  let C := P.filter (fun p => ∃ z ∈ S, ∃ d : ℕ, 1 < d ∧ d ∣ n.factorization z ∧ Odd (n.factorization z / d) ∧
      orderOf (z : ZMod p) = 2*d ∧ 2*d ∣ p-1)
  have hA : A.card ≤ K₁ := seedBound n hn hns S hS hsize hprod ha h16 h3 h5 h7 h19 h13 hmod
  have hB : B.card ≤ K₂ := linearBound n hn hns S hS hsize hprod ha h16 h3 h5 h7 h19 h13 hmod
  have hC : C.card ≤ K₃ := higherBound n hn hns S hS hsize hprod ha h16 h3 h5 h7 h19 h13 hmod
  have cover : (P.filter (fun p => p ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ z ∈ S, p ∣ 1 + z ^ n.factorization z)) ⊆ (A ∪ B) ∪ C := by
    intro p hp
    obtain ⟨inP, hit⟩ := Finset.mem_filter.mp hp
    obtain ⟨hen, outside⟩ := Finset.mem_sdiff.mp inP
    obtain ⟨hp2, mem⟩ := Finset.mem_erase.mp hen
    have prime := Nat.prime_of_mem_primeFactors mem
    rcases hit with two | ⟨z, hz, oddHit⟩
    · have h64 := seed_congruence prime hp2 h16 two
      have hthree := hmod p mem hp2 (by omega) (by omega) outside
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨inP, by omega, two⟩))
    · rcases odd_source prime hp2 oddHit with low | high
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨inP, z, hz, low⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨inP, z, hz, high⟩)

  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hA hB)) hC))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H2_R1
