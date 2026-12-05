import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H3_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H4.R1.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H4.R1.H3.R1.H2
-- Credit: @Nutcasey

/-!
The binary seed primes are one modulo 256 at the inherited dyadic cutoff.
The simple three-supplier is at least 11777 when it divides the seed.
Otherwise a distinct repeated prime occurs to odd multiplicity in the seed
and has an odd contribution from another shift. Both cases gain the same
13313 cutoff for primes congruent to two modulo three at the next level.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H3_R1_H2_R1

private theorem dyadic_order {p s : ℕ} [Fact p.Prime] [Fact (2 < p)] {z : ZMod p}
    (h : z ^ (2 ^ s) = -1) : orderOf z = 2 ^ (s + 1) := by
  apply orderOf_eq_prime_pow (p := 2)
  · exact h ▸ ZMod.neg_one_ne_one
  · rw [pow_succ, pow_mul, h, neg_one_sq]

private theorem nonzero_of_neg_one {p s : ℕ} [Fact p.Prime] {z : ZMod p}
    (h : z ^ (2 ^ s) = -1) : z ≠ 0 := by
  intro hz
  rw [hz, zero_pow (by positivity : 2 ^ s ≠ 0), zero_eq_neg] at h
  exact one_ne_zero h

/-- For an exponent divisible by a square power of two, every prime divisor of the
binary seed is one modulo the next two powers of two. The smaller of those powers
also divides the multiplicative order of two. -/
theorem binary_seed_orders {p a s : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hs : 2 ≤ s)
    (ha : 2 ^ s ∣ a) (hd : p ∣ 2 ^ a + 1) :
    2 ^ (s + 1) ∣ orderOf (2 : ZMod p) ∧ 2 ^ (s + 2) ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (2 < p) := ⟨hp2⟩
  obtain ⟨k, hk⟩ := ha
  let z : ZMod p := (2 : ZMod p) ^ k
  have hz' := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hd
  push_cast at hz'
  have hz : z ^ (2 ^ s) = -1 := by
    simpa only [z, ← pow_mul, hk, Nat.mul_comm k (2 ^ s)] using add_eq_zero_iff_eq_neg.mp hz'
  have ho := dyadic_order hz
  have hbase : 2 ^ (s + 1) ∣ orderOf (2 : ZMod p) :=
    ho ▸ (orderOf_pow_dvd (x := (2 : ZMod p)) k)
  have hp1 : 2 ^ (s + 1) ∣ p - 1 := ho ▸ ZMod.orderOf_dvd_card_sub_one (nonzero_of_neg_one hz)
  have h8 : 8 ∣ p - 1 := (Nat.pow_dvd_pow 2 (by omega : 3 ≤ s + 1)).trans hp1
  obtain ⟨w, hw⟩ := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr
    (Or.inl (by omega : p % 8 = 1))
  let v := w ^ k
  have hv2 : v ^ 2 = z := by dsimp [v, z]; rw [pow_two, ← mul_pow, ← hw]
  have hv : v ^ (2 ^ (s + 1)) = -1 := by rw [pow_succ', pow_mul, hv2, hz]
  exact ⟨hbase, dyadic_order hv ▸ ZMod.orderOf_dvd_card_sub_one (nonzero_of_neg_one hv)⟩

private theorem reject_order {p d h : ℕ} (h1 : h ∣ orderOf (2 : ZMod p))
    (h2 : (2 : ZMod p) ^ d = 1) (h3 : ¬ h ∣ d) : False :=
  h3 (h1.trans (orderOf_dvd_of_pow_eq_one h2))

set_option maxHeartbeats 900000 in
theorem simple_supplier_floor {p a : ℕ} (hp : p.Prime) (h2 : 2 < p)
    (h3 : p % 3 = 2) (h9 : p % 9 ≠ 8) (ha : 64 ∣ a) (hd : p ∣ 2 ^ a + 1) :
    11777 ≤ p := by
  obtain ⟨ho, hdiv⟩ := binary_seed_orders (s := 6) hp h2 (by decide) ha hd
  change 128 ∣ orderOf (2 : ZMod p) at ho
  change 256 ∣ p - 1 at hdiv
  by_contra hsmall
  obtain ⟨k, hk⟩ := hdiv
  have he : p = 256 * k + 1 := by omega
  have hkcl : k < 46 := by omega
  subst p
  interval_cases k
  all_goals try norm_num at h3
  all_goals try norm_num at h9
  all_goals try norm_num at hp
  · exact reject_order ho (d := 64) (by reduce_mod_char) (by decide)
  · exact reject_order ho (d := 2368) (by reduce_mod_char) (by decide)

set_option maxHeartbeats 600000 in
theorem seed_supplier_floor {p a : ℕ} (hp : p.Prime) (h2 : 2 < p)
    (h3 : p % 3 = 2) (ha : 64 ∣ a) (hd : p ∣ 2 ^ a + 1) :
    3329 ≤ p := by
  obtain ⟨ho, hdiv⟩ := binary_seed_orders (s := 6) hp h2 (by decide) ha hd
  change 128 ∣ orderOf (2 : ZMod p) at ho
  change 256 ∣ p - 1 at hdiv
  by_contra hsmall
  obtain ⟨k, hk⟩ := hdiv
  have he : p = 256 * k + 1 := by omega
  have hkcl : k < 13 := by omega
  subst p
  interval_cases k
  all_goals try norm_num at h3
  all_goals try norm_num at hp
  exact reject_order ho (d := 64) (by reduce_mod_char) (by decide)

set_option maxHeartbeats 600000 in
theorem later_seed_supplier_floor {p a : ℕ} (hp : p.Prime) (h2 : 2 < p)
    (h3 : p % 3 = 2) (ha : 128 ∣ a) (hd : p ∣ 2 ^ a + 1) :
    13313 ≤ p := by
  obtain ⟨ho, hdiv⟩ := binary_seed_orders (s := 7) hp h2 (by decide) ha hd
  change 256 ∣ orderOf (2 : ZMod p) at ho
  change 512 ∣ p - 1 at hdiv
  by_contra hsmall
  obtain ⟨k, hk⟩ := hdiv
  have he : p = 512 * k + 1 := by omega
  have hkcl : k < 26 := by omega
  subst p
  interval_cases k
  all_goals try norm_num at h3
  all_goals try norm_num at hp
  exact reject_order ho (d := 2944) (by reduce_mod_char) (by decide)


open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul prod_primeFactors_pow_self two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos)

private theorem odd_factor_two_mod_three {M : ℕ} (hM : M % 3 = 2) :
    ∃ c ∈ M.primeFactors, c % 3 = 2 ∧ Odd (M.factorization c) := by
  have hM0 : M ≠ 0 := by omega
  by_contra! hnone
  have hmZ : (M : ZMod 3) = 2 := by rw [← ZMod.natCast_mod M 3, hM]; rfl
  have hone : (M : ZMod 3) = 1 := by
    conv_lhs => rw [← prod_primeFactors_pow_self hM0]
    push_cast
    apply Finset.prod_eq_one
    intro p hp
    have hmod : p % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ M := (Nat.dvd_of_mod_eq_zero h0).trans (Nat.dvd_of_mem_primeFactors hp)
      omega
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h1 | h2
    · rw [← ZMod.natCast_mod p 3, h1, Nat.cast_one, one_pow]
    · have hev := Nat.not_odd_iff_even.mp (hnone p hp h2)
      have hz : (p : ZMod 3) = -1 := by rw [← ZMod.natCast_mod p 3, h2]; decide
      rw [hz, hev.neg_one_pow]
  exact (by decide : (1 : ZMod 3) ≠ 2) (hone.symm.trans hmZ)

private theorem odd_component_source {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : c.Prime) (hc2 : c ≠ 2) (he : Even (n.factorization c))
    (hs : Odd ((2 ^ padicValNat 2 n + 1).factorization c)) :
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ c ∧
      Odd ((1 + p ^ n.factorization p).factorization c) := by
  classical
  let T := n.primeFactors.erase 2
  let f (p : ℕ) := 1 + p ^ n.factorization p
  have htwo : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hprod := prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ htwo, fact2_eq n, Nat.add_comm 1 (2 ^ padicValNat 2 n)] at hprod
  change (2 ^ padicValNat 2 n + 1) * (∏ p ∈ T, f p) = 2*n at hprod
  have hfp : (∏ p ∈ T, f p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by dsimp [f]; positivity)
  have hf (p : ℕ) (_ : p ∈ T) : f p ≠ 0 := by dsimp [f]; positivity
  have hcN : ¬ c ∣ 2 := fun h => hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h)
  have hv := congrArg (fun x : ℕ => x.factorization c) hprod
  rw [Nat.factorization_mul (by positivity) hfp, Finsupp.add_apply,
    Nat.factorization_prod_apply hf,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hcN, zero_add] at hv
  have hex : ∃ p ∈ T, Odd ((f p).factorization c) := by
    by_contra! hnone
    have hall := Finset.even_sum (fun p => (f p).factorization c) (s := T)
      (fun p hp => Nat.not_odd_iff_even.mp (hnone p hp))
    rw [Nat.odd_iff] at hs
    rw [Nat.even_iff] at he hall
    omega
  obtain ⟨p, hp, hodd⟩ := hex
  obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
  refine ⟨p, hpn, hp2, ?_, hodd⟩
  rintro rfl
  have hnd : ¬ p ∣ f p := by
    have hd := dvd_pow_self p (by have := fact_pos hpn; omega : n.factorization p ≠ 0)
    intro hx
    exact hc.not_dvd_one ((Nat.dvd_add_left hd).mp hx)
  rw [Nat.factorization_eq_zero_of_not_dvd hnd, Nat.odd_iff] at hodd
  omega

private theorem seed_prime_gt_two {a p : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hd : p ∣ 2 ^ a + 1) : 2 < p := by
  refine lt_of_le_of_ne hp.two_le ?_
  intro h
  subst p
  have htwo : 2 ∣ (2 : ℕ) ^ a := dvd_pow_self 2 ha.ne'
  exact (by decide : ¬ 2 ∣ (1 : ℕ)) ((Nat.dvd_add_right htwo).mp hd)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    56 / 55 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      q ∣ 2 ^ padicValNat 2 n + 1 ∧ 11777 ≤ q ∧
      (128 ∣ padicValNat 2 n → 13313 ≤ q)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    64 ∣ padicValNat 2 n → (padicValNat 2 n % 128 = 64 → 274177 ∣ n) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    56 / 55 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      ¬ q ∣ 2 ^ padicValNat 2 n + 1 ∧
      (∃ c ∈ S, c % 3 = 2 ∧ 3329 ≤ c ∧ (128 ∣ padicValNat 2 n → 13313 ≤ c) ∧
        Odd ((2 ^ padicValNat 2 n + 1).factorization c) ∧
        ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ c ∧
          Odd ((1 + p ^ n.factorization p).factorization c))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    64 ∣ padicValNat 2 n → (padicValNat 2 n % 128 = 64 → 274177 ∣ n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H3_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hS hcard hlarge hrange hthree heven hq hsup hphase hphase' ha64 hF6
  let a := padicValNat 2 n
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha : 0 < a := one_le_padicValNat_of_dvd hn.2.ne' (two_dvd_of_isUnitaryPerfect hn)
  obtain ⟨q, hqn, hq3, hq9, hqs, hunique, hex, hclass, hparity, hcop⟩ := hq
  by_cases hd : q ∣ 2 ^ a + 1
  · have hqp := Nat.prime_of_mem_primeFactors hqn
    have hq2 := seed_prime_gt_two ha hqp hd
    have hlow := simple_supplier_floor hqp hq2 hq3 hq9 ha64 hd
    have hnext := fun h128 => later_seed_supplier_floor hqp hq2 hq3 h128 hd
    exact (hA n hn S hS hcard hlarge hrange hthree heven
      ⟨q, hqn, hq3, hq9, hqs, hunique, hex, hclass, hparity, hcop, hd, hlow, hnext⟩
      hsup hphase hphase' ha64 hF6).trans (le_max_left A B)
  · have hm : (2 ^ a + 1) % 3 = 2 := by
      have haE : a % 2 = 0 := heven
      have he : a = 2 * (a / 2) := by omega
      rw [he, pow_mul, Nat.add_mod, Nat.pow_mod]
      norm_num
    obtain ⟨c, hc, hc3, hcOdd⟩ := odd_factor_two_mod_three hm
    have hcp := Nat.prime_of_mem_primeFactors hc
    have hcd := Nat.dvd_of_mem_primeFactors hc
    have hc2 := seed_prime_gt_two ha hcp hcd
    have hcq : c ≠ q := fun h => hd (h ▸ hcd)
    have hcS := (hclass c hcp hc3 hcd).resolve_left hcq
    have hcn : c ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hcp, (dvd_pow_self c (by decide : 2 ≠ 0)).trans ((hS c).mp hcS).2.2, hn.2.ne'⟩
    have hcE : Even (n.factorization c) := Nat.even_iff.mpr (by
      by_contra he
      exact hcq (hunique c hcn hc3 (by omega)))
    have hsource := odd_component_source hn hcp hc2.ne' hcE hcOdd
    have hlow := seed_supplier_floor hcp hc2 hc3 ha64 hcd
    have hnext := fun h128 => later_seed_supplier_floor hcp hc2 hc3 h128 hcd
    exact (hB n hn S hS hcard hlarge hrange hthree heven
      ⟨q, hqn, hq3, hq9, hqs, hunique, hex, hclass, hparity, hcop, hd,
        c, hcS, hc3, hlow, hnext, hcOdd, hsource⟩
      hsup hphase hphase' ha64 hF6).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H3_R1_H2_R1
