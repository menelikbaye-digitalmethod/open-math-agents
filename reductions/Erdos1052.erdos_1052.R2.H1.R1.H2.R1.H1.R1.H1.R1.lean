import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1

/-!
For a repeated odd prime dividing a simple shift, the unitary divisor sum accounts for
its full exponent. A single supplier forces the entire prime power into that shift.
Two simple suppliers lie in the same residue class. A supplier of exponent greater
than one gives an exact half-order dividing its exponent and an odd quotient.
-/

-- Credit: @proxical
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1

/-- A whole repeated prime-power component fits inside one shift. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
    ∀ p ∈ T, ∀ q ∈ R, 2 * q ^ n.factorization q ∣ p + 1 → q ≤ B

/-- Two different simple primes lie in the progression -1 modulo twice the same core prime. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
    ∀ p ∈ T, ∀ q ∈ R, 2 * q ∣ p + 1 →
      (∃ b ∈ S, b ≠ p ∧ 2 * q ∣ b + 1) → q ≤ B

/-- The same core prime occurs in a power block at the first exponent giving minus one. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
    ∀ p ∈ T, ∀ q ∈ R, 2 * q ∣ p + 1 →
      (∃ b ∈ n.primeFactors, (b = 2 ∨ b ∈ R) ∧ ∃ k : ℕ, 0 < k ∧
        k ∣ n.factorization b ∧ Odd (n.factorization b / k) ∧
        orderOf (b : ZMod q) = 2 * k ∧ 2 * k ∣ q - 1 ∧ q ∣ b ^ k + 1) → q ≤ B

lemma half_order {b e q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (he : 0 < e)
    (hd : q ∣ b ^ e + 1) :
    ∃ k : ℕ, 0 < k ∧ k ∣ e ∧ Odd (e / k) ∧
      orderOf (b : ZMod q) = 2 * k ∧ 2 * k ∣ q - 1 ∧ q ∣ b ^ k + 1 := by
  let : Fact q.Prime := ⟨qp⟩
  let x : ZMod q := b
  have hneg : x ^ e = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h
    change (b : ZMod q) ^ e = -1
    linear_combination h
  have nx : x ≠ 0 := by
    intro h
    simp [h, zero_pow he.ne'] at hneg
  let k := Nat.gcd (orderOf x) e
  have hk : 0 < k := Nat.gcd_pos_of_pos_right _ he
  have kde : k ∣ e := Nat.gcd_dvd_right _ _
  have kdo : k ∣ orderOf x := Nat.gcd_dvd_left _ _
  have quotient : orderOf x / k = 2 := by
    rw [show orderOf x / k = orderOf (x ^ e) from (orderOf_pow' x he.ne').symm]
    exact (CharP.orderOf_eq_two_iff q q2).mpr hneg
  have ord : orderOf x = 2 * k := by
    calc
      _ = orderOf x / k * k := (Nat.div_mul_cancel kdo).symm
      _ = _ := by rw [quotient]
  have lower : x ^ k = -1 := (CharP.orderOf_eq_two_iff q q2).mp
    ((orderOf_pow_of_dvd hk.ne' kdo).trans quotient)
  have hodd : Odd (e / k) := by
    have h := hneg
    rw [← Nat.mul_div_cancel' kde, pow_mul, lower] at h
    have : (-1 : ZMod q) ≠ 1 := by
      let : Fact (2 < q) := ⟨lt_of_le_of_ne qp.two_le (Ne.symm q2)⟩
      exact ZMod.neg_one_ne_one
    exact (neg_one_pow_eq_neg_one_iff_odd this).mp h
  refine ⟨k, hk, kde, hodd, ord, ord ▸ ZMod.orderOf_dvd_card_sub_one nx, ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  change x ^ k + 1 = 0
  rw [lower, neg_add_cancel]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨A, single⟩ ⟨B, collision⟩ ⟨C, powered⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn S R c T hs hr h2 p hp q hq
  obtain ⟨hpS, _, hpure⟩ := Finset.mem_filter.mp hp
  have qprime := Nat.prime_of_mem_primeFactors hq
  have qoddpart := Nat.dvd_of_mem_primeFactors hq
  have qR : q ∈ R := by
    have hc : 0 < c := core_odd.pos
    have inCore := Nat.mem_primeFactors.mpr ⟨qprime, qoddpart.trans hpure, hc.ne'⟩
    change q ∈ (∏ t ∈ R, t ^ n.factorization t).primeFactors at inCore
    rwa [primeFactors_ppart (Finset.filter_subset _ _)] at inCore
  have q2 := (Finset.mem_filter.mp qR).2.1
  have cop := (Nat.coprime_primes Nat.prime_two qprime).mpr (Ne.symm q2)
  have evenShift {t : ℕ} (ht : t ∈ S) : 2 ∣ t + 1 := by
    obtain ⟨hf, ht2, _⟩ := Finset.mem_filter.mp ht
    obtain ⟨d, hd⟩ := (Nat.prime_of_mem_primeFactors hf).odd_of_ne_two ht2
    exact ⟨d + 1, by omega⟩
  have shift := cop.mul_dvd_of_dvd_of_dvd (evenShift hpS)
    (qoddpart.trans (Nat.ordCompl_dvd (p + 1) 2))
  by_cases other : ∃ b ∈ n.primeFactors, b ≠ p ∧ q ∣ 1 + b ^ n.factorization b
  · obtain ⟨b, hb, hbp, supplies⟩ := other
    by_cases simple : b ∈ S
    · have exp := (Finset.mem_filter.mp simple).2.2
      have bs : q ∣ b + 1 := by simpa only [exp, pow_one, Nat.add_comm 1] using supplies
      have bound := collision n hn hs hr h2 p hp q qR shift
        ⟨b, simple, hbp, cop.mul_dvd_of_dvd_of_dvd (evenShift simple) bs⟩
      exact bound.trans ((le_max_left B C).trans (le_max_right A _))
    · have typ : b = 2 ∨ b ∈ R := by
        by_cases b2 : b = 2
        · exact Or.inl b2
        · exact Or.inr (Finset.mem_filter.mpr ⟨hb, b2,
            fun e => simple (Finset.mem_filter.mpr ⟨hb, b2, e⟩)⟩)
      have he := (Nat.prime_of_mem_primeFactors hb).factorization_pos_of_dvd hn.2.ne'
        (Nat.dvd_of_mem_primeFactors hb)
      have short := half_order qprime q2 he (by simpa only [Nat.add_comm 1] using supplies)
      have bound := powered n hn hs hr h2 p hp q qR shift ⟨b, hb, typ, short⟩
      exact bound.trans ((le_max_right B C).trans (le_max_right A _))
  · have outside : (∑ b ∈ n.primeFactors \ {p}, (1 + b ^ n.factorization b).factorization q) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      obtain ⟨hf, hne⟩ := Finset.mem_sdiff.mp hb
      exact Nat.factorization_eq_zero_of_not_dvd (fun hd =>
        other ⟨b, hf, by simpa using hne, hd⟩)
    have count := sink_balance hn (T := {p}) (Finset.singleton_subset_iff.mpr hpS) q2
    simp only [outside, zero_add, Finset.prod_singleton, Nat.factorization_ordCompl,
      Finsupp.erase_ne q2] at count
    have full := (qprime.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr count.ge
    exact (single n hn hs hr h2 p hp q qR
      ((cop.pow_right _).mul_dvd_of_dvd_of_dvd (evenShift hpS) full)).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1
