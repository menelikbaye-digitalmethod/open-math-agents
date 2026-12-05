import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
For a dyadic level k the signed base is -2^(2^k). Its period d modulo
an odd prime p turns the gcd test into divisibility by p^j*d. The
unitary divisor balance also forces p^(j+1) to divide n. The period-one
case is detected by the kth Fermat number. For a prime-power odd part
this gives the exact gcd. Team note #258020 illustrates this with p=5.
-/
-- Credit: @retrage
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

private lemma seed_test {k u p : ℕ} (hu : Odd u) :
    p ∣ 2 ^ (2 ^ k * u) + 1 ↔ orderOf (-((2 : ZMod p) ^ (2 ^ k))) ∣ u := by
  rw [orderOf_dvd_iff_pow_eq_one, hu.neg_pow, ← pow_mul,
    ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination -h

private lemma period_pred {k p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    orderOf (-((2 : ZMod p) ^ (2 ^ k))) ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  exact ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr (pow_ne_zero _ htwo))

private lemma period_coprime {k p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p.Coprime (orderOf (-((2 : ZMod p) ^ (2 ^ k)))) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have h := hd.trans (period_pred (k := k) hp hp2)
  exact (Nat.not_dvd_of_pos_of_lt (by have := hp.two_le; omega) (by have := hp.two_le; omega)) h

/-- Once the odd part contains the period and p^j, the seed contributes
at least j+1 copies of p to the unitary divisor balance. -/
private lemma lift_at_period {k u p j : ℕ} (hu : Odd u) (hp : p.Prime) (hp2 : p ≠ 2)
    (h : p ^ j * orderOf (-((2 : ZMod p) ^ (2 ^ k))) ∣ u) :
    p ^ (j + 1) ∣ 2 ^ (2 ^ k * u) + 1 := by
  have ht : orderOf (-((2 : ZMod p) ^ (2 ^ k))) ∣ u := (dvd_mul_left _ _).trans h
  let : Fact p.Prime := ⟨hp⟩
  let d := orderOf (-((2 : ZMod p) ^ (2 ^ k)))
  obtain ⟨b, hb⟩ := h
  have hsplit : u = d * (p ^ j * b) := by simpa [d, mul_assoc, mul_left_comm, mul_comm] using hb
  have hdodd : Odd d := hu.of_dvd_nat ht
  have hodd : Odd (p ^ j * b) := hu.of_dvd_nat
    (hsplit ▸ dvd_mul_left _ _)
  let x := 2 ^ (2 ^ k * d)
  have hx : p ∣ x + 1 := (seed_test hdodd).mpr (dvd_refl _)
  have hnot : ¬p ∣ x := fun hpdiv => hp.not_dvd_one ((Nat.dvd_add_iff_right hpdiv).mpr hx)
  have hval := padicValNat.pow_add_pow (hp.odd_of_ne_two hp2) hx hnot hodd
  simp only [one_pow] at hval
  have hv := (padicValNat_dvd_iff_le (p := p) (n := j) hodd.pos.ne').mp (dvd_mul_right (p^j) b)
  have hbase : 1 ≤ padicValNat p (x+1) :=
    (padicValNat_dvd_iff_le (by positivity : x + 1 ≠ 0)).mp (by simpa using hx)
  have hpow : p^(j+1) ∣ x ^ (p^j*b) + 1 := (padicValNat_dvd_iff_le (by positivity)).mpr (by omega)
  simpa only [x, ← pow_mul, Nat.mul_assoc, ← hsplit] using hpow

/-- Every positive power of p occurring in the gcd can be detected by a single
divisibility of the odd part. The reverse direction lifts at the first period. -/
theorem prime_power_test {k u p j : ℕ} (hu : Odd u) (hp : p.Prime)
    (hp2 : p ≠ 2) (hj : j ≠ 0) :
    p ^ j ∣ Nat.gcd u (2 ^ (2 ^ k * u) + 1) ↔
      p ^ j * orderOf (-((2 : ZMod p) ^ (2 ^ k))) ∣ u := by
  constructor
  · intro h
    have hpu := h.trans (Nat.gcd_dvd_left _ _)
    have hseed := ((dvd_pow_self p hj).trans h).trans (Nat.gcd_dvd_right _ _)
    exact ((period_coprime (k := k) hp hp2).pow_left j).mul_dvd_of_dvd_of_dvd
      hpu ((seed_test hu).mp hseed)
  · intro h
    have hpu : p^j ∣ u := (dvd_mul_right _ _).trans h
    exact Nat.dvd_gcd hpu ((pow_dvd_pow p (Nat.le_succ j)).trans (lift_at_period hu hp hp2 h))

/-- For prime-power odd parts the gcd is completely classified by one Fermat
number, even when the power in the exponent grows without bound. -/
theorem prime_power_odd_part (k p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.gcd (p ^ e) (2 ^ (2 ^ k * p ^ e) + 1) =
      if p ∣ Nat.fermatNumber k then p ^ e else 1 := by
  have ho := (hp.odd_of_ne_two hp2).pow (n := e)
  have htest : p ∣ Nat.fermatNumber k ↔ orderOf (-((2 : ZMod p) ^ (2 ^ k))) ∣ 1 := by
    simpa [Nat.fermatNumber] using (seed_test (k := k) (p := p) odd_one)
  by_cases hf : p ∣ Nat.fermatNumber k
  · rw [if_pos hf]
    by_cases he : e = 0
    · simp [he]
    apply Nat.dvd_antisymm (Nat.gcd_dvd_left _ _)
    apply (prime_power_test ho hp hp2 he).mpr
    simp [Nat.dvd_one.mp (htest.mp hf)]
  · rw [if_neg hf, ← Nat.coprime_iff_gcd_eq_one]
    apply Nat.Coprime.pow_left
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hd := (seed_test ho).mp h
    have hc := ((period_coprime (k := k) hp hp2).symm.pow_right e)
    apply hf
    apply htest.mpr
    apply hc.dvd_of_dvd_mul_left
    simpa using hd

/-- The prime powers to control on the Fermat branch. -/
def H1 : Prop := ∃ B : ℕ, ∀ n k u : ℕ, Erdos1052.IsUnitaryPerfect n →
  4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
  6 ≤ n.factorization 2 → 0 < k → Odd u → n.factorization 2 = 2 ^ k * u →
  ∀ p j : ℕ, p.Prime → p ∣ Nat.fermatNumber k → p ^ j ∣ u → p ^ (j+1) ∣ n → p ^ j ≤ B

/-- Outside the Fermat branch the odd part must contain p^j together with
a coprime odd period d > 1. Its least prime factor is strictly smaller than p. -/
def H2 : Prop := ∃ B : ℕ, ∀ n k u : ℕ, Erdos1052.IsUnitaryPerfect n →
  4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
  6 ≤ n.factorization 2 → 0 < k → Odd u → n.factorization 2 = 2 ^ k * u →
  ∀ p j d q : ℕ, p.Prime → d = orderOf (-((2 : ZMod p) ^ (2 ^ k))) → 1 < d → Odd d →
    q.Prime → q < p → q ∣ d → d ∣ p - 1 → p ^ j * d ∣ u → p ^ (j+1) ∣ n → p ^ j ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨(max B C).factorial, ?_⟩
  intro n hn
  dsimp only
  intro hfour ha heven _ _
  let a := n.factorization 2
  let k := a.factorization 2
  let u := ordCompl[2] a
  have ha0 : a ≠ 0 := by change n.factorization 2 ≠ 0; omega
  have hk : 0 < k := Nat.prime_two.factorization_pos_of_dvd ha0 (even_iff_two_dvd.mp heven)
  have hu : Odd u := by
    have ht := Nat.not_dvd_ordCompl Nat.prime_two ha0
    change ¬ 2 ∣ u at ht
    exact Nat.not_even_iff_odd.mp (fun h => ht (even_iff_two_dvd.mp h))
  have hs : a = 2 ^ k * u := (Nat.ordProj_mul_ordCompl_eq_self a 2).symm
  change Nat.gcd u (2 ^ a + 1) ≤ _
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p j hp h
  by_cases hj : j = 0
  · simp [hj]
  have hpu := h.trans (Nat.gcd_dvd_left _ _)
  have hp2 := hu.ne_two_of_dvd_nat ((dvd_pow_self p hj).trans hpu)
  rw [hs] at h
  have hprod := (prime_power_test hu hp hp2 hj).mp h
  have hd := (dvd_mul_left (orderOf (-((2 : ZMod p) ^ (2 ^ k)))) (p ^ j)).trans hprod
  have hsN : p ^ (j+1) ∣ n := by
    obtain ⟨hnpos, hbal⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
    rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hbal
    have hmem : 2 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr ha0
    have hseed : 2 ^ a + 1 ∣ 2 * n := by
      rw [← hbal, Nat.add_comm]
      exact Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hmem
    have hlift := lift_at_period hu hp hp2 hprod
    rw [← hs] at hlift
    exact ((Nat.coprime_two_right.mpr (hp.odd_of_ne_two hp2)).pow_left (j+1)).dvd_of_dvd_mul_left
      (hlift.trans hseed)
  apply Nat.dvd_factorial (pow_pos hp.pos _)
  by_cases hf : p ∣ Nat.fermatNumber k
  · exact (hB n k u hn hfour ha hk hu hs p j hp hf hpu hsN).trans (le_max_left _ _)
  · let d := orderOf (-((2 : ZMod p) ^ (2 ^ k)))
    have h1 : d ≠ 1 := by
      intro he
      apply hf
      have ht : d ∣ 1 := by rw [he]
      simpa [Nat.fermatNumber] using (seed_test (k := k) (p := p) odd_one).mpr ht
    have dp : d ∣ p - 1 := period_pred hp hp2
    have dp0 : 0 < p - 1 := by have := hp.two_le; omega
    have dpos := Nat.pos_of_dvd_of_pos dp dp0
    have hq := Nat.minFac_prime h1
    have hlt := Nat.le_of_dvd dp0 ((Nat.minFac_dvd d).trans dp)
    exact (hC n k u hn hfour ha hk hu hs p j d d.minFac hp rfl (by omega)
      (hu.of_dvd_nat hd) hq (by omega) (Nat.minFac_dvd _) dp hprod hsN).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
