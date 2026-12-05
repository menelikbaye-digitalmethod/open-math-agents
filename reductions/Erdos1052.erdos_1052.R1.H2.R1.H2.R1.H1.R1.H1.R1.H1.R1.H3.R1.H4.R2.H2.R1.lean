import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2

/-!
Put x = 2^(2^k). For an odd prime p dividing the multiplier, the
quotient D = (x^p + 1)/(x + 1) divides the binary component sum.
When p does not divide x + 1, the order of -x at every prime q of D
is exactly p. It suffices to bound the two parts of the radical of D.

The repeated primes come from S and exclude the given Fermat divisor z.
For the simple primes the entire product of their successors is forced
alongside x^p + 1 in the unitary divisor sum.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22
  (component_divisor)

private theorem quotient_order {x p D q : ℕ} (hp : p.Prime) (ho : Odd p)
    (hx : Even x) (hF : ¬ p ∣ x + 1) (he : x^p + 1 = (x+1)*D)
    (hq : q.Prime) (hqD : q ∣ D) :
    ¬ q ∣ x + 1 ∧ p ∣ q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hsum : q ∣ x^p+1 := he ▸ hqD.mul_left (x+1)
  have hq2 : q ≠ 2 := by
    rintro rfl
    have := (hx.pow_of_ne_zero hp.ne_zero).two_dvd
    omega
  have hD0 : D ≠ 0 := by rintro rfl; simp at he
  have hf : ¬ q ∣ x+1 := by
    intro hd
    have hn : ¬ q ∣ x := fun h => hq.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hd)
    have hv := padicValNat.pow_add_pow (hq.odd_of_ne_two hq2) hd hn ho
    rw [one_pow, he, padicValNat.mul (by omega) hD0] at hv
    have vpos := hq.factorization_pos_of_dvd hD0 hqD
    rw [Nat.factorization_def _ hq] at vpos
    have hqp := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat q p by omega)
    exact hF (((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp) ▸ hd)
  have hs := (ZMod.natCast_eq_zero_iff _ _).mpr hsum
  push_cast at hs
  have hpow : (-(x : ZMod q))^p = 1 := by rw [ho.neg_pow]; linear_combination -hs
  have hx1 : -(x : ZMod q) ≠ 1 := by
    intro h
    apply hf
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -h
  have hx0 : -(x : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hpow
    exact zero_ne_one hpow
  have ord := ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hpow)).resolve_left
    (fun h => hx1 (orderOf_eq_one_iff.mp h))
  exact ⟨hf, ord ▸ ZMod.orderOf_dvd_card_sub_one hx0⟩

private theorem simple_successors {n b : ℕ} {T : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (hb : b ∣ 2 ^ padicValNat 2 n + 1)
    (hT : ∀ q ∈ T, q ∈ n.primeFactors ∧ q ≠ 2 ∧ n.factorization q = 1) :
    b * (∏ q ∈ T, (q+1)) ∣ 2*n := by
  classical
  let f := fun r => 1 + r ^ n.factorization r
  have hsub : insert 2 T ⊆ n.primeFactors := Finset.insert_subset
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn.2.ne'⟩) (fun q hq => (hT q hq).1)
  have hbig := Finset.prod_dvd_prod_of_subset _ _ f hsub
  have hn2 : 2 ∉ T := fun h => (hT 2 h).2.1 rfl
  rw [Finset.prod_insert hn2] at hbig
  have hprod : ∏ q ∈ T, (q+1) = ∏ q ∈ T, f q := by
    exact Finset.prod_congr rfl (fun q hq => by simp [f, (hT q hq).2.2, add_comm])
  have hbf : b ∣ f 2 := by simpa [f, Nat.factorization_def n Nat.prime_two, add_comm] using hb
  rw [← prod_eq_two_mul hn, hprod]
  exact (mul_dvd_mul_right hbf _).trans hbig

/-- Bound the radical contributed by repeated primes in the quotient. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    1024 ∣ padicValNat 2 n →
    ∀ t z : ℕ, 10 ≤ k → Odd t → padicValNat 2 n = 2 ^ k * t → z ∈ S →
    z % 3 = 2 → z ∣ Nat.fermatNumber k → 2 ^ (k + 2) ∣ z - 1 →
    ∀ p : ℕ, p.Prime → p ∣ t → ¬ p ∣ Nat.fermatNumber k →
    (p % 3 ≠ 2 ∨ ¬ p ∣ 2 ^ padicValNat 2 n + 1) →
    ∀ D : ℕ, 2^(2^k*p)+1 = Nat.fermatNumber k * D → 1 < D → D ∣ n →
    (∀ q ∈ D.primeFactors, ¬ q ∣ Nat.fermatNumber k ∧ p ∣ q-1) →
    (∏ q ∈ D.primeFactors ∩ S, q) ≤ P

/-- Bound the product of the simple primes whose successors divide the unitary sum. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    1024 ∣ padicValNat 2 n →
    ∀ t z : ℕ, 10 ≤ k → Odd t → padicValNat 2 n = 2 ^ k * t → z ∈ S →
    z % 3 = 2 → z ∣ Nat.fermatNumber k → 2 ^ (k + 2) ∣ z - 1 →
    ∀ p : ℕ, p.Prime → p ∣ t → ¬ p ∣ Nat.fermatNumber k →
    (p % 3 ≠ 2 ∨ ¬ p ∣ 2 ^ padicValNat 2 n + 1) →
    ∀ D : ℕ, 2^(2^k*p)+1 = Nat.fermatNumber k * D → 1 < D → D ∣ n →
    (∀ q ∈ D.primeFactors, ¬ q ∣ Nat.fermatNumber k ∧ p ∣ q-1) →
    (∀ q ∈ D.primeFactors \ S, n.factorization q = 1) →
    (2^(2^k*p)+1) * (∏ q ∈ D.primeFactors \ S, (q+1)) ∣ 2*n →
    (∏ q ∈ D.primeFactors \ S, q) ≤ P

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2.H2 := by
  classical
  intro hrep hsimp k
  obtain ⟨R, hR⟩ := hrep k
  obtain ⟨U, hU⟩ := hsimp k
  refine ⟨max R U, ?_⟩
  intro n hn hns S hs ha hb h4 hn3 h5 h7 h19 hres h16 h64 h31 hsmall h223 h607
    h48 hthick hc2 hc44 hge hw h1024 t z hk ht he hz hz3 hzf hzd p hp hpt hpF hresid
  specialize hR n hn hns S hs ha hb h4 hn3 h5 h7 h19 hres h16 h64 h31 hsmall h223 h607
    h48 hthick hc2 hc44 hge hw h1024 t z hk ht he hz hz3 hzf hzd p hp hpt hpF hresid
  specialize hU n hn hns S hs ha hb h4 hn3 h5 h7 h19 hres h16 h64 h31 hsmall h223 h607
    h48 hthick hc2 hc44 hge hw h1024 t z hk ht he hz hz3 hzf hzd p hp hpt hpF hresid
  obtain ⟨s, rfl⟩ := hpt
  obtain ⟨hop, hos⟩ := Nat.odd_mul.mp ht
  let x := (2:ℕ)^(2^k)
  have hx : Even x := even_two.pow_of_ne_zero (by positivity : (2:ℕ)^k ≠ 0)
  have hxp : 1 < x := one_lt_pow' (by decide : 1 < (2:ℕ)) (by positivity)
  obtain ⟨D,hD⟩ := (show x+1 ∣ x^p+1 by simpa using hop.nat_add_dvd_pow_add_pow x 1)
  have hlt : x < x^p := by simpa using Nat.pow_lt_pow_right hxp hp.one_lt
  have hD1 : 1 < D := by
    by_contra! h
    have hle : (x+1)*D ≤ x+1 := by simpa using Nat.mul_le_mul_left (x+1) h
    rw [← hD] at hle
    exact (not_le_of_gt (Nat.add_lt_add_right hlt 1)) hle
  have heq : 2^(2^k*p)+1 = Nat.fermatNumber k * D := by
    simpa only [pow_mul, Nat.fermatNumber, x] using hD
  have hseed : x^p+1 ∣ 2^padicValNat 2 n+1 := by
    rw [he, ← Nat.mul_assoc, pow_mul, pow_mul]
    simpa [x] using hos.nat_add_dvd_pow_add_pow (x^p) 1
  have hn2 : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans h48)
  have hnD : D ∣ n := by
    have hodd : Odd (x^p+1) := (hx.pow_of_ne_zero hp.ne_zero).add_one
    have hxn := component_divisor hn Nat.prime_two hn2 hodd.coprime_two_right
      (by simpa only [Nat.factorization_def n Nat.prime_two] using hseed)
    exact (hD ▸ dvd_mul_left D (x+1)).trans hxn
  have horder (q) (hq : q ∈ D.primeFactors) : ¬ q ∣ Nat.fermatNumber k ∧ p ∣ q-1 :=
    quotient_order hp hop hx hpF hD (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
  have hsimple (q) (hq : q ∈ D.primeFactors \ S) :
      q ∈ n.primeFactors ∧ q ≠ 2 ∧ n.factorization q = 1 := by
    obtain ⟨hqD,hout⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hqpr,hqd,_⟩ := Nat.mem_primeFactors.mp hqD
    have hqn := hqd.trans hnD
    have hqp := Nat.le_of_dvd (Nat.sub_pos_of_lt hqpr.one_lt) (horder q hqD).2
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact (not_le_of_gt hp.one_lt) hqp
    have hlo := hqpr.factorization_pos_of_dvd hn.2.ne' hqn
    have hhi : ¬ 2 ≤ n.factorization q := fun h =>
      hout ((hs q).mpr ⟨hqpr, hq2, (hqpr.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    exact ⟨Nat.mem_primeFactors.mpr ⟨hqpr,hqn,hn.2.ne'⟩,hq2,le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hhi)) hlo⟩
  have hdvd := simple_successors hn hn2 hseed hsimple
  rw [show x^p = 2^(2^k*p) by rw [pow_mul]] at hdvd
  specialize hR D heq hD1 hnD horder
  specialize hU D heq hD1 hnD horder (fun q hq => (hsimple q hq).2.2) hdvd
  obtain ⟨q,hq⟩ := Nat.nonempty_primeFactors.mpr hD1
  have hqpr := Nat.prime_of_mem_primeFactors hq
  have hpq := Nat.le_of_dvd (Nat.sub_pos_of_lt hqpr.one_lt) (horder q hq).2
  have part (T : Finset ℕ) (hT : T ⊆ D.primeFactors) (hm : q ∈ T) : q ≤ ∏ r ∈ T, r :=
    Nat.le_of_dvd (Finset.prod_pos (fun r hr => (Nat.prime_of_mem_primeFactors (hT hr)).pos))
      (Finset.dvd_prod_of_mem id hm)
  by_cases hm : q ∈ S
  · have h := part _ Finset.inter_subset_left (Finset.mem_inter.mpr ⟨hq,hm⟩)
    exact (hpq.trans (Nat.sub_le q 1)).trans (h.trans (hR.trans (le_max_left _ _)))
  · have h := part _ Finset.sdiff_subset (Finset.mem_sdiff.mpr ⟨hq,hm⟩)
    exact (hpq.trans (Nat.sub_le q 1)).trans (h.trans (hU.trans (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H2_R1
