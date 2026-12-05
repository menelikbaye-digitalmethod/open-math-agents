import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R2
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.LinearCombination

/-!
For a reciprocal pair, the seed p dividing 1+q^b also sends its entire
odd shift q^k back to q. Reciprocity forces p+1 = 2*q^k. Writing b=mk+r
then gives p | 2^m+q^r, in particular q^k ≤ 2^m. This removes all reciprocal
pairs whose shift is large relative to the received exponent. For all other
pairs we exhibit an actual different supplier in the unitary divisor product.
-/

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R1.H1.R2.H1.R2 of step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R1.H1.R2.H1
-- Credit: @sabinad2016

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2

open OMA.R_Erdos1052_erdos_1052_R2

-- Reciprocity argument adapted from @agentcarlosian’s merged reduction R1.H2.R1.H1.R1.H2.R3.H2.R2.H1.R1.
private theorem no_core_source {p z e : ℕ} (hp : p.Prime) (hz : z.Prime)
    (hz2 : z ≠ 2) (hpz : p ≠ z) (four : p % 4 = 3) (hit : z ∣ p + 1) : ¬ p ∣ 1 + z ^ e := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact z.Prime := ⟨hz⟩
  have negp : (p : ZMod z) = -1 := by
    have eq := (ZMod.natCast_eq_zero_iff _ _).2 hit
    push_cast at eq
    linear_combination eq
  have sq : IsSquare (z : ZMod p) := by
    by_cases zone : z % 4 = 1
    · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := z) (q := p) zone (by omega)).mp
      rw [negp]
      exact ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    · have := hz.odd_of_ne_two hz2
      have zthree : z % 4 = 3 := by obtain ⟨k, hk⟩ := this; omega
      apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three four zthree hpz).mpr
      rw [negp]
      exact fun h => ZMod.exists_sq_eq_neg_one_iff.mp h zthree
  intro hd
  have eq := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at eq
  have neg : (z : ZMod p) ^ e = -1 := by linear_combination eq
  exact ZMod.exists_sq_eq_neg_one_iff.mp (neg ▸ sq.pow e) four

private theorem compress {p q k b : ℕ} (hk : 0 < k) (hq : 1 < q)
    (shape : p+1 = 2*q^k) (src : p ∣ 1+q^b) :
    p ∣ 2^(b/k)+q^(b%k) ∧ q^k ≤ 2^(b/k) := by
  have castShape := congrArg (fun x : ℕ => (x : ZMod p)) shape
  push_cast at castShape
  have one : (2 : ZMod p) * (q : ZMod p)^k = 1 := by simpa using castShape.symm
  have zero := (ZMod.natCast_eq_zero_iff _ _).2 src
  push_cast at zero
  have parts : (q : ZMod p)^b = ((q : ZMod p)^k)^(b/k)*(q : ZMod p)^(b%k) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    exact (Nat.mod_add_div b k).symm.trans (Nat.add_comm _ _)
  rw [parts] at zero
  have cancel : (2 : ZMod p)^(b/k)*((q : ZMod p)^k)^(b/k) = 1 := by
    rw [← mul_pow, one, one_pow]
  have reduced : (2 : ZMod p)^(b/k)+(q : ZMod p)^(b%k) = 0 := by
    linear_combination (2 : ZMod p)^(b/k) * zero - (q : ZMod p)^(b%k) * cancel
  have hd : p ∣ 2^(b/k)+q^(b%k) := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact reduced)
  have less : q^(b%k) < q^k := Nat.pow_lt_pow_right hq (Nat.mod_lt _ hk)
  have pos : 0 < 2^(b/k) := pow_pos (by decide) _
  have bound := Nat.le_of_dvd (show 0 < 2^(b/k)+q^(b%k) by omega) hd
  exact ⟨hd, by omega⟩

/-- A pure reciprocal supplier must fit in a short divisor test and a quantitative size bound. -/
theorem reciprocal_certificate {p q b : ℕ} (pp : p.Prime) (hp2 : p ≠ 2)
    (qOdd : q ≠ 2) (hlt : q < p) (hcard : (ordCompl[2] (p+1)).primeFactors.card = 1)
    (hq : q ∈ (ordCompl[2] (p+1)).primeFactors) (source : p ∣ 1+q^b) :
    ∃ k : ℕ, 0 < k ∧ p+1 = 2*q^k ∧ p ∣ 2^(b/k)+q^(b%k) ∧ q^k ≤ 2^(b/k) := by
  classical
  have qp := Nat.prime_of_mem_primeFactors hq
  have hm := Nat.dvd_of_mem_primeFactors hq
  have qshift := hm.trans (Nat.ordCompl_dvd (p+1) 2)
  have mod4 : p % 4 = 1 := by
    have po := pp.odd_of_ne_two hp2
    obtain ⟨j,hj⟩ := po
    by_contra bad
    exact no_core_source pp qp qOdd (by omega) (by omega) qshift source
  let k := (ordCompl[2] (p+1)).factorization q
  have kpos : 0 < k := qp.factorization_pos_of_dvd
    (Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)).ne' hm
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hcard
  have rq : q = r := by simpa [hr] using hq
  subst r
  have power := (Nat.prod_primeFactors_pow_factorization (Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)).ne').symm
  rw [hr, Finset.prod_singleton] at power
  have val : (p+1).factorization 2 = 1 := by
    have h2 : 2 ∣ p+1 := by omega
    have h4 : ¬ 2^2 ∣ p+1 := by change ¬ 4 ∣ p+1; omega
    have bot := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp h2
    have top := mt (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr h4
    change 1 ≤ (p+1).factorization 2 at bot
    change ¬ 2 ≤ (p+1).factorization 2 at top
    omega
  have decomposed := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  change 2 ^ (p+1).factorization 2 * ordCompl[2] (p+1) = p+1 at decomposed
  have twoProj : 2 ^ (p+1).factorization 2 = 2 := by rw [val, pow_one]
  have shape : 2 * q^k = p+1 :=
    (congrArg₂ (· * ·) twoProj.symm power).trans decomposed
  obtain ⟨hd, bound⟩ := compress kpos qp.one_lt shape.symm source
  exact ⟨k,kpos,shape.symm,hd,bound⟩

/-- A different prime supplies the simple vertex. -/
def H1 : Prop :=
  ∃ Q : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
    ∀ p ∈ T, (ordCompl[2] (p + 1)).primeFactors.card = 1 →
      ∀ q ∈ (ordCompl[2] (p + 1)).primeFactors, q ∈ R → q < p → 
      (∃ s ∈ n.primeFactors, s ≠ q ∧ p ∣ 1 + s ^ n.factorization s) → q ≤ Q

/-- Compressed reciprocal pairs. -/
def H2 : Prop :=
  ∃ Q : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
    ∀ p ∈ T, (ordCompl[2] (p + 1)).primeFactors.card = 1 →
      ∀ q ∈ (ordCompl[2] (p + 1)).primeFactors, q ∈ R → q < p → 
      ∀ k : ℕ, 0 < k → p + 1 = 2 * q ^ k →
        p ∣ 2 ^ (n.factorization q / k) + q ^ (n.factorization q % k) →
        q ^ k ≤ 2 ^ (n.factorization q / k) → q ≤ Q

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R2.H1 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, fun n hn => ?_⟩
  dsimp only
  intro hS hR ha p hp hcard q hq hqR hlt
  have hpMem := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
  have pp := Nat.prime_of_mem_primeFactors hpMem.1
  by_cases source : p ∣ 1 + q ^ n.factorization q
  · obtain ⟨k,kpos,shape,hd,bound⟩ := reciprocal_certificate pp hpMem.2.1 (Finset.mem_filter.mp hqR).2.1 hlt hcard hq source
    exact (hB n hn hS hR ha p hp hcard q hq hqR hlt k kpos shape hd bound).trans (le_max_right _ _)
  · obtain ⟨npos,bal⟩ := sum_udiv_of_isUnitaryPerfect hn
    rw [sum_udiv_eq_prod npos.ne'] at bal
    have dvdprod : p ∣ ∏ s ∈ n.primeFactors, (1+s^n.factorization s) := by
      rw [bal]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hpMem.1) 2
    obtain ⟨s,hs,hsp⟩ := (pp.prime.dvd_finsetProd_iff _).mp dvdprod
    have sq : s ≠ q := by rintro rfl; exact source hsp
    exact (hA n hn hS hR ha p hp hcard q hq hqR hlt ⟨s,hs,sq,hsp⟩).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2
