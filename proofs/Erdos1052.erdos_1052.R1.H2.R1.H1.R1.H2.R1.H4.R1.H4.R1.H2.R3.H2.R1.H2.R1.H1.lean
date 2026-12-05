import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H2_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R3.H2.R1.H2.R1.H1 (hypothesis H1 of reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R3.H2.R1.H2.R1): the weighted joint divisor bound.
-- Route: the unitary balance over the simple primes P (kernel_balance_one, merged R1.H2.R1.H1.R1 reduction),
-- jacklarmer's joint_support_subset (merged R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R3 reduction) with X the simple
-- primes p with 2^(v+1) not dividing p - 1 (no such p divides (2^a+1)(z^e+1), by an order argument), and the
-- 2-adic count of the product of p + 1 over P. The setup lines for hs, hzmem, ha, he follow
-- GenericJoint.unitary_balance in that R3 reduction (credit: jacklarmer).

namespace OMA.Desk1R60b

open Finset

/-- If an odd prime `q` divides `x ^ t + 1` with `q ∤ x` and `2 ^ v ∣ t`, then `2 ^ (v + 1) ∣ q - 1`:
the order of `x` mod `q` divides `2t` but not `t`. -/
theorem two_pow_dvd_sub_one {q x t v : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hqx : ¬ q ∣ x) (hd : q ∣ x ^ t + 1) (hv : 2 ^ v ∣ t) : 2 ^ (v + 1) ∣ q - 1 := by
  haveI := Fact.mk hq
  haveI : Fact (2 < q) := ⟨lt_of_le_of_ne hq.two_le (Ne.symm hq2)⟩
  have hx0 : (x : ZMod q) ≠ 0 := fun h => hqx ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hxt : (x : ZMod q) ^ t = -1 := by
    have h0 : ((x ^ t + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h2t : orderOf (x : ZMod q) ∣ 2 * t := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul', hxt]
    norm_num
  have hnt : ¬ orderOf (x : ZMod q) ∣ t := by
    intro h
    have h1 := orderOf_dvd_iff_pow_eq_one.mp h
    rw [hxt] at h1
    exact ZMod.neg_one_ne_one h1
  obtain ⟨c, hc⟩ := h2t
  have hcodd : Odd c := by
    rcases Nat.even_or_odd c with ⟨c', hc'⟩ | h
    · exfalso
      apply hnt
      refine ⟨c', ?_⟩
      have : 2 * t = 2 * (orderOf (x : ZMod q) * c') := by
        rw [hc, hc']
        ring
      omega
    · exact h
  have h1 : 2 ^ (v + 1) ∣ orderOf (x : ZMod q) * c := by
    rw [← hc, pow_succ, mul_comm 2 t]
    exact Nat.mul_dvd_mul_right hv 2
  have hcop : Nat.Coprime (2 ^ (v + 1)) c :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hcodd)
  exact (hcop.dvd_of_dvd_mul_right h1).trans (ZMod.orderOf_dvd_card_sub_one hx0)

-- Same argument as `ExponentWeight.weighted_support` in
-- reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R3.lean (credit: jacklarmer),
-- with the exact 2-adic valuation of each `p + 1` in place of the 2-or-4 weight.
theorem weight_le {a e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : z.Prime) (hz7 : 7 ≤ z)
    (E : (2^a+1)*(1+z^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*z^e*∏ p ∈ P, p) :
    ∑ p ∈ P, padicValNat 2 (p+1) ≤ a := by
  have hprod : 2 ^ (∑ p ∈ P, padicValNat 2 (p+1)) ∣ ∏ p ∈ P, (p+1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => pow_padicValNat_dvd)
  have hze : 2 ∣ 1+z^e := by
    obtain ⟨t, ht⟩ := (hz.odd_of_ne_two (by omega)).pow (n := e)
    omega
  have hd : 2^(∑ p ∈ P, padicValNat 2 (p+1) + 1) ∣ 2^(a+1)*(z^e*∏ p ∈ P, p) := by
    have h := (mul_dvd_mul hze hprod).mul_left (2^a+1)
    rw [← mul_assoc, E, mul_assoc] at h
    simpa only [pow_succ, Nat.mul_comm 2 (2^(∑ p ∈ P, padicValNat 2 (p+1)))] using h
  by_contra h
  have hl := (pow_dvd_pow 2 (by omega : (a+1)+1 ≤ ∑ p ∈ P, padicValNat 2 (p+1) + 1)).trans hd
  rw [pow_succ 2 (a+1)] at hl
  have hx := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^(a+1)) hl
  rcases Nat.prime_two.dvd_mul.mp hx with hf | hf
  · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hf)
    omega
  · obtain ⟨p,hp,hp'⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hf
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp hp').symm

end OMA.Desk1R60b

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro n z v hn hz hz7 hu heven hva hve m k hm hma hk hke
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
    intro r hr hr2 hrz
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := by
      intro h
      exact hrz ((hu r).mp ⟨hp,hr2,(hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have hzsq := ((hu z).mpr rfl).2.2
  have hzmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hz, (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzsq, hn0⟩
  have ha : n.factorization 2 ≠ 0 :=
    (Nat.prime_two.factorization_pos_of_dvd hn0
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn)).ne'
  have he : n.factorization z ≠ 0 :=
    (hz.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hzmem)).ne'
  obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn hzmem (by omega) hs
  rw [← Nat.factorization_def n Nat.prime_two] at hva hma ⊢
  generalize hPdef : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) = P at hP E
  generalize hXdef : P.filter (fun q => ¬ 2^(v+1) ∣ q - 1) = X
  have hXP : X ⊆ P := hXdef ▸ Finset.filter_subset _ _
  have hX : ∀ p ∈ X, ¬ p ∣ (2^(n.factorization 2)+1)*(z^(n.factorization z)+1) := by
    intro p hpX hdiv
    rw [← hXdef, Finset.mem_filter] at hpX
    obtain ⟨hpp, hp2⟩ := hP p hpX.1
    have hpz : p ≠ z := by
      have h1 := hpX.1
      rw [← hPdef, Finset.mem_filter] at h1
      simpa using h1.2
    rcases hpp.dvd_mul.mp hdiv with h | h
    · exact hpX.2 (OMA.Desk1R60b.two_pow_dvd_sub_one hpp hp2
        (fun h2 => hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2)) h hva)
    · exact hpX.2 (OMA.Desk1R60b.two_pow_dvd_sub_one hpp hp2
        (fun h2 => hpz ((Nat.prime_dvd_prime_iff_eq hpp hz).mp h2)) h hve)
  have hj := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3.GenericJoint.joint_support_subset hz hz7 hP E ha he heven hm hma hk hke hX
  have hw := OMA.Desk1R60b.weight_le hP hz hz7 E
  have hsplit : ∑ p ∈ P \ X, padicValNat 2 (p+1) + ∑ p ∈ X, padicValNat 2 (p+1) =
      ∑ p ∈ P, padicValNat 2 (p+1) := Finset.sum_sdiff hXP
  have hcard : (P \ X).card ≤ ∑ p ∈ P \ X, padicValNat 2 (p+1) := by
    have h1 := Finset.card_nsmul_le_sum (P \ X) (fun p => padicValNat 2 (p+1)) 1 (by
      intro p hp
      obtain ⟨hpp, hp2⟩ := hP p (Finset.mem_sdiff.mp hp).1
      obtain ⟨t, ht⟩ := hpp.odd_of_ne_two hp2
      exact one_le_padicValNat_of_dvd (by omega) ⟨t + 1, by omega⟩)
    simpa using h1
  have hfilt : n.primeFactors.filter (fun q => q ≠ 2 ∧ q ≠ z ∧ ¬2^(v+1) ∣ q-1) = X := by
    rw [← hXdef, ← hPdef]
    ext q
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
    tauto
  rw [hfilt]
  omega
