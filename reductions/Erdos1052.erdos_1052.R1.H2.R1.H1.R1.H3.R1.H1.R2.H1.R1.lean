import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2

/-!
# Orders of the primes supplying donors to three

An odd donor r is 2 modulo 3. If a component of exponent e supplies r, the
order of its base modulo r is 2d, where e/d is odd, d divides e, and 3 does
not divide d. Thus all powers of three in e can be removed. For d = 1 the
linear cofactor (p+1)/r is even, at least four, and never 2 modulo 3.
The remaining donors have no linear source and require an exact order 2d
with d at least two in a repeated component.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
open Classical in
/-- Bound primes supplied by an odd-exponent linear shift with the permitted cofactors. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ∣ n →
    (∃ z : ℕ, z.Prime ∧ z ≠ 2 ∧ z ≠ 3 ∧ z ^ 2 ∣ n) →
    (n.primeFactors.filter (fun r => r ≠ 2 ∧ r % 3 = 2 ∧ Odd (n.factorization r) ∧
      (∃ p ∈ n.primeFactors, Odd (n.factorization p) ∧
        ∃ t : ℕ, 4 ≤ t ∧ Even t ∧ t % 3 ≠ 2 ∧ 1 + p = r * t))).card ≤ B

open Classical in
/-- Bound primes with no linear supplier which occur at a primitive order of a repeated component. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ∣ n →
    (∃ z : ℕ, z.Prime ∧ z ≠ 2 ∧ z ≠ 3 ∧ z ^ 2 ∣ n) →
    (n.primeFactors.filter (fun r => r ≠ 2 ∧ r % 3 = 2 ∧ Odd (n.factorization r) ∧
      (∀ p ∈ n.primeFactors, Odd (n.factorization p) → ¬ r ∣ 1 + p) ∧
      ∃ p ∈ n.primeFactors, ∃ d k : ℕ, 2 ≤ d ∧ ¬ 3 ∣ d ∧ Odd k ∧
        ordCompl[3] (n.factorization p) = d * k ∧ 2 * d ∣ r - 1 ∧
        orderOf (p : ZMod r) = 2 * d)).card ≤ B

/-- A negative power modulo an odd prime has exact order twice a divisor of the exponent. -/
theorem source_order {r p e : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r % 3 = 2)
    (he : e ≠ 0) (hd : r ∣ 1 + p ^ e) :
    ∃ d k : ℕ, 0 < d ∧ ¬ 3 ∣ d ∧ Odd k ∧ e = d * k ∧
      2 * d ∣ r - 1 ∧ orderOf (p : ZMod r) = 2 * d := by
  let : Fact r.Prime := ⟨hr⟩
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hzero
  have hneg : (p : ZMod r) ^ e = -1 := by linear_combination hzero
  have hp : (p : ZMod r) ≠ 0 := by
    intro hz
    rw [hz,zero_pow he] at hneg
    exact (neg_ne_zero.mpr one_ne_zero) hneg.symm
  let m := orderOf (p : ZMod r)
  let d := m.gcd e
  have hm : m ∣ r - 1 := ZMod.orderOf_dvd_card_sub_one hp
  have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hm (by have := hr.two_le; omega)
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ hmpos
  have hquot : m / d = 2 := by
    change orderOf (p : ZMod r) / (orderOf (p : ZMod r)).gcd e = 2
    rw [← orderOf_pow' _ he]
    exact (CharP.orderOf_eq_two_iff r hr2).mpr hneg
  have horder : m = 2 * d := by
    have h := Nat.div_mul_cancel (Nat.gcd_dvd_left m e)
    change m / d * d = m at h
    rwa [hquot,eq_comm] at h
  obtain ⟨k,hk⟩ : d ∣ e := Nat.gcd_dvd_right _ _
  have hOD : 2*d ∣ r - 1 := horder ▸ hm
  have h3 : ¬ 3 ∣ d := fun h => (by omega : ¬ 3 ∣ r - 1)
    ((h.trans (dvd_mul_left d 2)).trans hOD)
  refine ⟨d,k,hdpos,h3,?_,hk,hOD,horder⟩
  rcases Nat.even_or_odd k with ⟨t, ht⟩ | hodd
  · have hme : m ∣ e := ⟨t,by rw [horder,hk,ht]; ring⟩
    have hone : (p : ZMod r)^e = 1 := orderOf_dvd_iff_pow_eq_one.mp hme
    have htwo := (CharP.orderOf_eq_two_iff r hr2).mpr hneg
    rw [hone,orderOf_one] at htwo
    contradiction
  · exact hodd

/-- Removing the full power of three from a source exponent preserves the odd
quotient above its half-order. -/
theorem compressed_index {e d k : ℕ} (hfac : e = d*k) (h3 : ¬3 ∣ d) (ho : Odd k) :
    ∃ t : ℕ, Odd t ∧ ordCompl[3] e = d*t := by
  refine ⟨ordCompl[3] k,ho.of_dvd_nat (Nat.ordCompl_dvd _ _),?_⟩
  rw [hfac,Nat.ordCompl_mul,(Nat.ordCompl_eq_self_iff_zero_or_not_dvd d
    Nat.prime_three).mpr (Or.inr h3)]

/-- If a linear shift of a prime supplies an odd donor, the quotient omits
the entire residue class two modulo six. -/
theorem linear_cofactor {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hr2 : r ≠ 2)
    (hr3 : r%3=2) (hd : r ∣ 1+p) :
    ∃ t : ℕ, 4 ≤ t ∧ Even t ∧ t % 3 ≠ 2 ∧ 1+p = r*t := by
  have hge : 5 ≤ r := by have := hr.two_le; omega
  have hle := Nat.le_of_dvd (by omega : 0 < 1+p) hd
  obtain ⟨t, ht⟩ := hd
  have hne : t%3 ≠ 2 := by
    intro h
    have hc := congrArg (fun x : ℕ => x%3) ht
    change (1+p)%3 = (r*t)%3 at hc
    rw [Nat.mul_mod,hr3,h] at hc
    have hd3 : 3 ∣ p := by omega
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd3
    omega
  have heven : Even t := by
    rcases Nat.even_or_odd t with ht' | ht'
    · exact ht'
    · have hodd := (hr.odd_of_ne_two hr2).mul ht'
      rw [← ht] at hodd
      obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
      obtain ⟨v,hv⟩ := hodd
      omega
  have htpos : 0 < t := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ht
  refine ⟨t,?_,heven,hne,ht⟩
  obtain ⟨v,hv⟩ := heven
  omega

/-- A donor to three has base two modulo three and odd exponent. -/
theorem donor_residue {r e : ℕ} (he : e ≠ 0)
    (hd : 3 ∣ 1+r^e) : r%3=2 ∧ Odd e := by
  have h2 : r%3 = 2 := by
    by_contra hne
    rcases (by omega : r%3=0 ∨ r%3=1) with h | h
    · have hdiv := dvd_pow (Nat.dvd_of_mod_eq_zero h) he
      omega
    · have := pmod_one (e := e) h
      omega
  refine ⟨h2,?_⟩
  rcases Nat.even_or_odd e with ⟨t,ht⟩ | h
  · have := pmod_two_even h2 (by omega : e % 2 = 0)
    omega
  · exact h

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2.H1 := by
  classical
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨1+B+C,?_⟩
  intro n hn S hs hsize _ hthree
  have h9 : 9 ∣ n := (hs 3).mp hthree |>.2.2
  obtain ⟨z,hz,hnz⟩ : ∃ z ∈ S, z ≠ 3 := by
    by_contra! h
    have hsub : S ⊆ {3} := fun z hz => Finset.mem_singleton.mpr (h z hz)
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hle
    omega
  obtain ⟨hpz,hz2,hzd⟩ := (hs z).mp hz
  have hother : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ^ 2 ∣ n :=
    ⟨z,hpz,hz2,hnz,hzd⟩
  have hL := hB n hn h9 hother
  have hN := hC n hn h9 hother
  let A := n.primeFactors.filter (fun r => r ≠ 2 ∧ r % 3 = 2 ∧ Odd (n.factorization r) ∧
      (∃ p ∈ n.primeFactors, Odd (n.factorization p) ∧
        ∃ t : ℕ, 4 ≤ t ∧ Even t ∧ t % 3 ≠ 2 ∧ 1 + p = r * t))
  let T := n.primeFactors.filter (fun r => r ≠ 2 ∧ r % 3 = 2 ∧ Odd (n.factorization r) ∧
      (∀ p ∈ n.primeFactors, Odd (n.factorization p) → ¬ r ∣ 1 + p) ∧
      ∃ p ∈ n.primeFactors, ∃ d k : ℕ, 2 ≤ d ∧ ¬ 3 ∣ d ∧ Odd k ∧
        ordCompl[3] (n.factorization p) = d * k ∧ 2 * d ∣ r - 1 ∧
        orderOf (p : ZMod r) = 2 * d)
  have sub : n.primeFactors.filter (fun r => 3 ∣ 1+r^n.factorization r) ⊆
      ({2} ∪ A) ∪ T := by
    intro r hr
    obtain ⟨hrn,hd⟩ := Finset.mem_filter.mp hr
    by_cases hr2 : r=2
    · apply Finset.mem_union_left
      exact Finset.mem_union_left _ (Finset.mem_singleton.mpr hr2)
    have pr := Nat.prime_of_mem_primeFactors hrn
    obtain ⟨hr3,ho⟩ := donor_residue (by have := fact_pos hrn; omega) hd
    by_cases linear : ∃ p ∈ n.primeFactors, Odd (n.factorization p) ∧ r ∣ 1+p
    · obtain ⟨p,hp,hodd,hdvd⟩ := linear
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨hrn,hr2,hr3,ho,p,hp,hodd,
        linear_cofactor (Nat.prime_of_mem_primeFactors hp) pr hr2 hr3 hdvd⟩
    push Not at linear
    apply Finset.mem_union_right
    have hprod : r ∣ 2*n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hrn) _
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hprod
    obtain ⟨p,hp,hpe⟩ := (pr.prime.dvd_finsetProd_iff _).mp hprod
    obtain ⟨d,k,hdpos,hd3,hodd,hfac,hdiv,hord⟩ :=
      source_order pr hr2 hr3 (by have := fact_pos hp; omega) hpe
    obtain ⟨t,hto,hstrip⟩ := compressed_index hfac hd3 hodd
    refine Finset.mem_filter.mpr ⟨hrn,hr2,hr3,ho,linear,p,hp,d,t,?_,hd3,hto,hstrip,hdiv,hord⟩
    by_contra! hlt
    have hd1 : d = 1 := by omega
    subst d
    simp only [one_mul,mul_one] at hfac hord
    let : Fact r.Prime := ⟨pr⟩
    have hneg := (CharP.orderOf_eq_two_iff r hr2).mp hord
    have hzero : ((1+p : ℕ) : ZMod r) = 0 := by push_cast; rw [hneg]; simp
    exact linear p hp (hfac ▸ hodd) ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
  have size := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have first := Finset.card_union_le ({2} : Finset ℕ) A
  simp only [Finset.card_singleton] at first
  change A.card ≤ B at hL
  change T.card ≤ C at hN
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1
