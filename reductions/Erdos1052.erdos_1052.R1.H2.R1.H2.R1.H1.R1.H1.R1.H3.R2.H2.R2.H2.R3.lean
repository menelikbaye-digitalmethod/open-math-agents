import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2
import Mathlib

/-!
The Fermat component of the binary seed has a prime divisor congruent to
two modulo three. Its successor would spend a second factor of three,
since simple 5 already contributes one. Thus this divisor is repeated.
With at most two repeated primes, it is the only possible donor to the
non-seed prime r. A bounded dyadic level bounds the donor. The thick
product bounds it separately when r is above 12500. In the remaining
case the donor exponent has dyadic valuation between one and twelve.

The larger-support step only concerns donors above r squared whose
Fermat valuations are at least two. The congruence argument for receivers
that are three modulo four follows the earlier R2 reduction by yuka30240.
-/

-- Credit: @dongchris
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R3

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

/-- Bound the deep Fermat weights of large donors in supports of size at least three. -/
def H1 : Prop :=
  ∀ r : ℕ, r < 250100 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r ∧ r ^ 2 ∣ p ^ n.factorization p + 1) ∨
      (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p ≠ r ∧ q ≠ 2 ∧ q ≠ r ∧
        r ∣ p ^ n.factorization p + 1 ∧ r ∣ q ^ n.factorization q + 1)) →
    3 ≤ S.card → ∀ p ∈ S, p ≠ r → r ^ 2 < p →
    r ∣ p ^ (n.factorization p % (r - 1)) + 1 → r ^ 2 ∣ p ^ (r - 1) - 1 →
    (r % 4 = 3 → p % 3 = 1 ∧ Odd (n.factorization p)) →
    padicValNat r (p ^ (r - 1) - 1) ≤ B

/-- Bound the one possible deep donor in the remaining two-prime supports. -/
def H2 : Prop :=
  ∀ r : ℕ, r ≤ 12500 → r % 4 = 1 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r ∧ r ^ 2 ∣ p ^ n.factorization p + 1) ∨
      (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p ≠ r ∧ q ≠ 2 ∧ q ≠ r ∧
        r ∣ p ^ n.factorization p + 1 ∧ r ∣ q ^ n.factorization q + 1)) →
    S.card = 2 → 256 ∣ padicValNat 2 n → ∀ p ∈ S, p ≠ r → r ^ 2 < p → p % 3 = 2 →
    p ∣ 2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 →
    1 ≤ (n.factorization p).factorization 2 → (n.factorization p).factorization 2 ≤ 12 →
    r ∣ p ^ (n.factorization p % (r - 1)) + 1 → r ^ 2 ∣ p ^ (r - 1) - 1 →
    padicValNat r (p ^ (r - 1) - 1) ≤ B

theorem supplierWeight_le_knownSupplier {n r p₀ : ℕ} {S : Finset ℕ}
    (hr : r ∈ S) (hp₀ : p₀ ∈ S) (hne : r ≠ p₀) (hcard : S.card ≤ 2) :
    (∑ p ∈ (n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧
      r ∣ p ^ (n.factorization p % (r - 1)) + 1).filter (· ∈ S),
      padicValNat r (p ^ (r - 1) - 1)) ≤ padicValNat r (p₀ ^ (r - 1) - 1) := by
  classical
  have pair : ({r, p₀} : Finset ℕ) = S := by
    apply Finset.eq_of_subset_of_card_le
    · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hr hp₀
    · simpa [hne] using hcard
  have sub : (n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧
      r ∣ p ^ (n.factorization p % (r - 1)) + 1).filter (· ∈ S) ⊆ ({p₀} : Finset ℕ) := by
    intro p hp
    obtain ⟨hp', hpS⟩ := Finset.mem_filter.mp hp
    have hnpr := (Finset.mem_filter.mp hp').2.2.1
    rw [← pair, Finset.mem_insert, Finset.mem_singleton] at hpS
    exact Finset.mem_singleton.mpr (hpS.resolve_left hnpr)
  simpa only [Finset.sum_singleton] using
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun p _ _ =>
      Nat.zero_le (padicValNat r (p ^ (r - 1) - 1)))

theorem fermatWeight_le_of_pow_bound {p r B : ℕ} (rp : r.Prime) (pb : p ≤ 2 ^ B) :
    padicValNat r (p ^ (r - 1) - 1) ≤ B * (r - 1) := by
  rw [← Nat.factorization_def _ rp]
  apply Nat.factorization_le_of_le_pow
  calc
    _ ≤ p ^ (r - 1) := Nat.sub_le _ _
    _ ≤ (2 ^ B) ^ (r - 1) := Nat.pow_le_pow_left pb _
    _ = 2 ^ (B * (r - 1)) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left rp.two_le _

theorem prime_factor_two_mod_three {x : ℕ} (hx : x % 3 = 2) :
    ∃ p ∈ x.primeFactors, p % 3 = 2 := by
  by_contra! no
  have hprod : (∏ p ∈ x.primeFactors, p ^ x.factorization p) ≡ 1 [MOD 3] := by
    apply Nat.ModEq.prod_one
    intro p hp
    have hn0 : p % 3 ≠ 0 := by
      intro hm
      have hd := (Nat.dvd_of_mod_eq_zero hm).trans (Nat.dvd_of_mem_primeFactors hp)
      have e := Nat.mod_eq_zero_of_dvd hd
      omega
    have m : p ≡ 1 [MOD 3] := by
      change p % 3 = 1
      have hl := Nat.mod_lt p (by decide : 0 < 3)
      have hn2 := no p hp
      omega
    simpa using m.pow (x.factorization p)
  rw [← Nat.prod_primeFactors_pow_factorization (show x ≠ 0 by omega)] at hprod
  exact (by decide : ¬ ((2 : ℕ) = 1)) (hx.symm.trans hprod)

theorem dyadic_seed_witness {a : ℕ} (ha : a ≠ 0) (ha16 : 16 ∣ a) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 5 ∧ p % 3 = 2 ∧ p ≤ 2 ^ (2 ^ a.factorization 2) + 1 ∧
      p ∣ 2 ^ (2 ^ a.factorization 2) + 1 ∧ p ∣ 2 ^ a + 1 := by
  let k := a.factorization 2
  let x := 2 ^ (2 ^ k) + 1
  have h4 : 4 ≤ k := Nat.prime_two.pow_dvd_iff_le_factorization ha |>.mp ha16
  have hpowmod {d m : ℕ} (h : 2 ^ d ≡ 1 [MOD m]) (hd : d ∣ 2 ^ k) :
      x ≡ 2 [MOD m] := by
    obtain ⟨j, hj⟩ := hd
    change 2 ^ (2 ^ k) + 1 ≡ 2 [MOD m]
    rw [hj, pow_mul]
    simpa only [one_pow] using (h.pow j).add_right 1
  have hm3 := hpowmod (by decide : 2 ^ 2 ≡ 1 [MOD 3])
    (show 2 ^ 1 ∣ 2 ^ k from pow_dvd_pow 2 (by omega))
  have hm5 := hpowmod (by decide : 2 ^ 4 ≡ 1 [MOD 5])
    (show 2 ^ 2 ∣ 2 ^ k from pow_dvd_pow 2 (by omega))
  obtain ⟨p, hp, hp3⟩ := prime_factor_two_mod_three hm3
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hpn5 : p ≠ 5 := by
    intro he
    have h5 := Nat.mod_eq_zero_of_dvd (he ▸ hpd)
    change x % 5 = 2 at hm5
    omega
  let b := a / 2 ^ k
  have hb : Odd b := Nat.not_even_iff_odd.mp fun he =>
    Nat.not_dvd_ordCompl Nat.prime_two ha (even_iff_two_dvd.mp he)
  have he : 2 ^ k * b = a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have hdiv : x ∣ 2 ^ a + 1 := by
    have h := hb.nat_add_dvd_pow_add_pow (2 ^ (2 ^ k)) 1
    simpa only [one_pow, ← pow_mul, he, x] using h
  exact ⟨p, Nat.prime_of_mem_primeFactors hp, hpn5, hp3,
    Nat.le_of_dvd (by positivity : 0 < x) hpd, hpd, hpd.trans hdiv⟩

theorem square_dvd_of_simple_collision {n p : ℕ}
    (hn : n ≠ 0) (balance : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hp : p ∈ n.primeFactors) (hp5 : p ≠ 5) (hp3 : p % 3 = 2) (h5 : 5 ∣ n)
    (h5sq : ¬ 5 ^ 2 ∣ n) (h3sq : ¬ 3 ^ 2 ∣ n) : p ^ 2 ∣ n := by
  classical
  by_contra hnpsq
  have simple (q : ℕ) (hq : q ∈ n.primeFactors) (h : ¬ q ^ 2 ∣ n) : n.factorization q = 1 := by
    have qp := Nat.prime_of_mem_primeFactors hq
    have hlo := qp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hq)
    have hhi : ¬ 2 ≤ n.factorization q := (qp.pow_dvd_iff_le_factorization hn).not.mp h
    omega
  have hm5 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5), h5, hn⟩
  have sub : ({p, 5} : Finset ℕ) ⊆ n.primeFactors := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hp hm5
  have hdiv : (1 + p) * 6 ∣ 2 * n := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ n.factorization q) sub
    rw [balance, Finset.prod_insert (by simpa using hp5), Finset.prod_singleton,
      simple p hp hnpsq, simple 5 hm5 h5sq, pow_one, pow_one] at h
    exact h
  have h3p : 3 ∣ 1 + p := Nat.dvd_of_mod_eq_zero (by omega)
  have h3all : 3 ^ 2 ∣ 2 * n :=
    (show 3 * 3 ∣ (1 + p) * 6 from Nat.mul_dvd_mul h3p (by decide)).trans hdiv
  have hcop := (show Nat.Coprime 2 3 from by decide).pow_right 2
  exact h3sq (hcop.symm.dvd_of_dvd_mul_left h3all)

theorem repeated_dyadic_seed {n : ℕ} {S : Finset ℕ}
    (hn : n ≠ 0) (balance : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hlarge : ∀ p ∈ S, 128 ≤ p) (h5 : 5 ∣ n) (ha : n.factorization 2 ≠ 0)
    (ha16 : 16 ∣ n.factorization 2) :
    ∃ p ∈ S, p % 3 = 2 ∧ p ≤ 2 ^ (2 ^ (n.factorization 2).factorization 2) + 1 ∧
      p ∣ 2 ^ (2 ^ (n.factorization 2).factorization 2) + 1 ∧ p ∣ 2 ^ n.factorization 2 + 1 := by
  have sq (p : ℕ) (ht : p < 128) (hprime : p.Prime) (hne : p ≠ 2) : ¬ p ^ 2 ∣ n := fun hd =>
    (not_le_of_gt ht) (hlarge p ((hS p).mpr ⟨hprime, hne, hd⟩))
  obtain ⟨p, pp, p5, p3, plo, pF, pd⟩ := dyadic_seed_witness ha ha16
  have pn2 : p ≠ 2 := by
    intro he
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self 2 ha)).mp (he ▸ pd))
  have hm2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.prime_two.dvd_iff_one_le_factorization hn |>.mpr (Nat.pos_of_ne_zero ha), hn⟩
  have source_dvd : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [← balance, Nat.add_comm]
    exact Finset.dvd_prod_of_mem _ hm2
  have pn : p ∣ n := (pp.dvd_mul.mp (pd.trans source_dvd)).resolve_left
    (fun hd => pn2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp hd))
  have psq := square_dvd_of_simple_collision hn balance
    (Nat.mem_primeFactors.mpr ⟨pp, pn, hn⟩) p5 p3 h5
    (sq 5 (by decide) (by decide) (by decide)) (sq 3 (by decide) (by decide) (by decide))
  have hpS := (hS p).mpr ⟨pp, pn2, psq⟩
  exact ⟨p, hpS, p3, plo, pF, pd⟩

theorem fixed_dyadic_two_repeats {n r K : ℕ} {S : Finset ℕ}
    (hn : n ≠ 0) (balance : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hlarge : ∀ p ∈ S, 128 ≤ p) (h5 : 5 ∣ n) (ha : n.factorization 2 ≠ 0)
    (ha16 : 16 ∣ n.factorization 2) (hk : (n.factorization 2).factorization 2 ≤ K)
    (hr : r ∈ S) (hnonseed : ¬ r ∣ 2 ^ n.factorization 2 + 1) (hcard : S.card ≤ 2) :
    (∑ p ∈ (n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧
      r ∣ p ^ (n.factorization p % (r - 1)) + 1).filter (· ∈ S),
      padicValNat r (p ^ (r - 1) - 1)) ≤ (2 ^ K + 1) * (r - 1) := by
  obtain ⟨p, hpS, _, plo, _, pd⟩ := repeated_dyadic_seed hn balance hS hlarge h5 ha ha16
  have pr : r ≠ p := fun he => hnonseed (he ▸ pd)
  have pb : p ≤ 2 ^ (2 ^ K + 1) := by
    have hi := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
    have ho := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
    rw [pow_succ]
    have pos : 0 < 2 ^ (2 ^ K) := pow_pos (by decide) _
    omega
  exact (supplierWeight_le_knownSupplier hr hpS pr hcard).trans
    (fermatWeight_le_of_pow_bound ((hS r).mp hr).1 pb)

theorem thick_two_repeats_large_receiver {n r p : ℕ} {S : Finset ℕ}
    (hr : r ∈ S) (hp : p ∈ S) (hne : r ≠ p) (hcard : S.card ≤ 2)
    (rp : r.Prime) (p0 : 0 < p) (large : 12500 < r) (rlt : r < 250100)
    (thick : (2501 / 2500 : ℚ) < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    (∑ p ∈ (n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧
      r ∣ p ^ (n.factorization p % (r - 1)) + 1).filter (· ∈ S),
      padicValNat r (p ^ (r - 1) - 1)) ≤ 32 * (r - 1) := by
  classical
  have pair : ({r, p} : Finset ℕ) = S := by
    apply Finset.eq_of_subset_of_card_le
    · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hr hp
    · simpa [hne] using hcard
  rw [← pair, Finset.prod_insert (by simpa using hne), Finset.prod_singleton] at thick
  have rpq : 0 < (r : ℚ) := by exact_mod_cast rp.pos
  have ppq : 0 < (p : ℚ) := by exact_mod_cast p0
  have scaled : 2501 * (r : ℚ) * (p : ℚ) < 2500 * ((r : ℚ) + 5) * ((p : ℚ) + 5) := by
    field_simp at thick
    nlinarith only [thick]
  have decompose : ((r : ℚ) - 12500) * p < 12500 * ((r : ℚ) + 5) := by
    nlinarith only [scaled]
  have hrq : 1 ≤ (r : ℚ) - 12500 := by
    have min : (12501 : ℚ) ≤ (r : ℚ) := by exact_mod_cast large
    linarith
  have hpb : p ≤ 12500 * (r + 5) := by
    have hq := (mul_le_mul_of_nonneg_right hrq ppq.le).trans decompose.le
    rw [one_mul] at hq
    exact_mod_cast hq
  have bound : p ≤ 2 ^ 32 := hpb.trans <|
    (Nat.mul_le_mul_left 12500 (show r + 5 ≤ 250105 by omega)).trans (by norm_num)
  exact (supplierWeight_le_knownSupplier hr hp hne hcard).trans
    (fermatWeight_le_of_pow_bound rp bound)

/-- Recover the supplier congruence from the exponent residue used in the target. -/
lemma supplier_congruence {r p e : ℕ} (rp : r.Prime) (pp : p.Prime) (ne : p ≠ r)
    (donates : r ∣ p ^ (e % (r - 1)) + 1) : (p : ZMod r) ^ e = -1 := by
  let : Fact r.Prime := ⟨rp⟩
  have pnz : (p : ZMod r) ≠ 0 := by
    intro hz
    exact ne ((Nat.prime_dvd_prime_iff_eq rp pp).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz)).symm
  have hz := (ZMod.natCast_eq_zero_iff _ r).mpr donates
  push_cast at hz
  rw [pow_eq_pow_mod e (ZMod.pow_card_sub_one_eq_one pnz)]
  exact eq_neg_of_add_eq_zero_left hz

lemma donor_order {r p e : ℕ} (rp : r.Prime) (r2 : 2 < r) (pp : p.Prime)
    (ne : p ≠ r) (donates : r ∣ p ^ (e % (r - 1)) + 1) :
    2 ^ (e.factorization 2 + 1) ∣ r - 1 := by
  let : Fact r.Prime := ⟨rp⟩
  obtain ⟨m, hm⟩ := Nat.ordProj_dvd e 2
  let x : ZMod r := (p : ZMod r) ^ m
  have hx : x ^ (2 ^ e.factorization 2) = -1 := by
    dsimp [x]
    rw [← pow_mul, mul_comm, ← hm]
    exact supplier_congruence rp pp ne donates
  have hne : (-1 : ZMod r) ≠ 1 := by
    intro h
    have h0 : (2 : ZMod r) = 0 := by linear_combination -h
    have h0' : ((2 : ℕ) : ZMod r) = 0 := by exact_mod_cast h0
    exact (not_le_of_gt r2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 r).mp h0'))
  have hord : orderOf x = 2 ^ (e.factorization 2 + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := e.factorization 2)
      (by rw [hx]; exact hne)
      (by rw [pow_succ, pow_mul, hx]; norm_num)
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at hx
    exact one_ne_zero (neg_eq_zero.mp hx.symm)
  exact hord ▸ ZMod.orderOf_dvd_card_sub_one hx0

lemma odd_donor_of_three_mod_four {r p e : ℕ} (rp : r.Prime) (pp : p.Prime)
    (ne : p ≠ r) (donates : r ∣ p ^ (e % (r - 1)) + 1) (hfour : r % 4 = 3) : Odd e := by
  let : Fact r.Prime := ⟨rp⟩
  apply Nat.not_even_iff_odd.mp
  rintro ⟨t, ht⟩
  have sq : ((p : ZMod r) ^ t) ^ 2 = -1 := by
    rw [← pow_mul, Nat.mul_two, ← ht]
    exact supplier_congruence rp pp ne donates
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one sq hfour

lemma other_member_eq {S : Finset ℕ} {r q p : ℕ} (hr : r ∈ S) (hq : q ∈ S)
    (hrq : r ≠ q) (hc : S.card ≤ 2) (hp : p ∈ S) (hpr : p ≠ r) : p = q := by
  classical
  have pair : ({r, q} : Finset ℕ) = S := by
    apply Finset.eq_of_subset_of_card_le
    · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hr hq
    · simpa [hrq] using hc
  rw [← pair, Finset.mem_insert, Finset.mem_singleton] at hp
  exact hp.resolve_left hpr

lemma donor_dyadic_range {r k : ℕ} (r2 : 2 < r) (rsmall : r ≤ 12500)
    (low : 1 ≤ k) (power : 2 ^ (k + 1) ∣ r - 1) : r % 4 = 1 ∧ k ≤ 12 := by
  constructor
  · have d : 4 ∣ r - 1 := (show 2 ^ 2 ∣ 2 ^ (k + 1)
      from pow_dvd_pow 2 (Nat.add_le_add_right low 1)).trans power
    omega
  · have bound := Nat.le_of_dvd (Nat.sub_pos_of_lt ((by decide : 1 < 2).trans r2)) power
    by_contra! bad
    have powerBound := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 14 ≤ k + 1 by omega)
    norm_num at powerBound
    omega

lemma residue_one_of_not_two {p : ℕ} (pp : p.Prime) (big : 3 < p) (hn2 : p % 3 ≠ 2) : p % 3 = 1 := by
  have hn0 : p % 3 ≠ 0 := by
    intro hm
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero hm)
    omega
  omega

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2.H2 := by
  classical
  intro h₁ h₂ r rlt
  obtain ⟨B₁, hB₁⟩ := h₁ r rlt
  let B₂ := if h : r ≤ 12500 ∧ r % 4 = 1 then (h₂ r h.1 h.2).choose else 0
  let C := max (129 * (r - 1)) (max 1 (max B₁ B₂))
  have h129 : 129 * (r - 1) ≤ C := le_max_left _ _
  have h1C : 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hB1C : B₁ ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hB2C : B₂ ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC : C ≤ 20 * C := by
    simpa using (Nat.mul_le_mul_right C (show 1 ≤ 20 by decide))
  refine ⟨20 * C, ?_⟩
  intro n hn hns S hS hadm hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783 h48 ht h20 hrS hno hs
  have hlarge (p : ℕ) (hp : p ∈ S) : 128 ≤ p := (hadm p hp).1
  have rp := ((hS r).mp hrS).1
  have r2 : 2 < r := lt_of_lt_of_le (by decide) (hlarge r hrS)
  have value := Nat.factorization_def n Nat.prime_two
  have a0 : n.factorization 2 ≠ 0 := by
    rw [value]
    exact (lt_of_lt_of_le (by decide : 0 < 48) h48).ne'
  have a16 : 16 ∣ n.factorization 2 := by rwa [value]
  have noseed : ¬ r ∣ 2 ^ n.factorization 2 + 1 := by rwa [value]
  have admissible : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => ⟨((hS z).mp hz).1, hadm z hz⟩
  have parity := (hN S (Finset.Subset.refl S) admissible hu).2
  let T := (n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧
    r ∣ p ^ (n.factorization p % (r - 1)) + 1).filter (· ∈ S)
  let w (p : ℕ) := padicValNat r (p ^ (r - 1) - 1)
  change (∑ p ∈ T, w p) ≤ 20 * C
  have sum_bound (point : ∀ p ∈ T, w p ≤ C) : (∑ p ∈ T, w p) ≤ 20 * C := by
    have sub : T ⊆ S := fun _ hp => (Finset.mem_filter.mp hp).2
    exact (Finset.sum_le_card_nsmul T w C point).trans
      (Nat.mul_le_mul_right C ((Finset.card_le_card sub).trans h20))
  have weight_small {p : ℕ} (hp : p ≤ r ^ 2) : w p ≤ C := by
    have bound : p ^ (r - 1) - 1 ≤ r ^ (2 * (r - 1)) := calc
      _ ≤ p ^ (r - 1) := Nat.sub_le _ _
      _ ≤ (r ^ 2) ^ (r - 1) := Nat.pow_le_pow_left hp _
      _ = _ := (pow_mul _ _ _).symm
    change padicValNat r (p ^ (r - 1) - 1) ≤ C
    rw [← Nat.factorization_def _ rp]
    exact (Nat.factorization_le_of_le_pow bound).trans
      ((Nat.mul_le_mul_right (r - 1) (by decide : 2 ≤ 129)).trans h129)
  have deep {p : ℕ} (pp : p.Prime) (hw : ¬ w p ≤ 1) : r ^ 2 ∣ p ^ (r - 1) - 1 := by
    have hp := Nat.one_lt_pow (Nat.sub_ne_zero_of_lt ((by decide : 1 < 2).trans r2)) pp.one_lt
    let : Fact r.Prime := ⟨rp⟩
    apply (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hp)).mpr
    change ¬ padicValNat r (p ^ (r - 1) - 1) ≤ 1 at hw
    exact Nat.succ_le_of_lt (Nat.lt_of_not_ge hw)
  by_cases hc : S.card ≤ 2
  · by_cases high : 256 ∣ padicValNat 2 n
    · obtain ⟨q, hq, q3, _, qF, qseed⟩ := repeated_dyadic_seed hn.2.ne'
        (prod_eq_two_mul hn) hS hlarge h5 a0 a16
      have hrq : r ≠ q := fun e => noseed (e ▸ qseed)
      have qp := ((hS q).mp hq).1
      by_cases rbig : 12500 < r
      · have bound := thick_two_repeats_large_receiver (n := n) hrS hq hrq hc rp qp.pos rbig rlt ht
        exact bound.trans (((Nat.mul_le_mul_right (r - 1) (by decide : 32 ≤ 129)).trans h129).trans hC)
      have rsmall : r ≤ 12500 := Nat.le_of_not_gt rbig
      have hcard : S.card = 2 := by
        have sub : ({r, q} : Finset ℕ) ⊆ S := by
          simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hrS hq
        exact le_antisymm hc (by simpa [hrq] using Finset.card_le_card sub)
      apply sum_bound
      intro p hp
      obtain ⟨hpbase, hpS⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, _, hpr, hdonates⟩ := Finset.mem_filter.mp hpbase
      have ep := other_member_eq hrS hq hrq hc hpS hpr
      subst p
      by_cases psmall : q ≤ r ^ 2
      · exact weight_small psmall
      by_cases wsmall : w q ≤ 1
      · exact wsmall.trans h1C
      have power := donor_order rp r2 qp hpr hdonates
      have sq := ((hS q).mp hq).2.2
      have qe : 0 < n.factorization q := qp.factorization_pos_of_dvd hn.2.ne'
        ((dvd_pow_self q (by decide : 2 ≠ 0)).trans sq)
      have low : 1 ≤ (n.factorization q).factorization 2 :=
        (Nat.prime_two.dvd_iff_one_le_factorization qe.ne').mp (even_iff_two_dvd.mp (parity q hq q3))
      obtain ⟨rfour, highExp⟩ := donor_dyadic_range r2 rsmall low power
      have qF' : q ∣ 2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 := by rwa [← value]
      have fit : r ≤ 12500 ∧ r % 4 = 1 := ⟨rsmall, rfour⟩
      have bound := (h₂ r fit.1 fit.2).choose_spec n hn hns S hS hadm hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo
        h223 h991 h1783 h48 ht h20 hrS hno hs hcard high q hq hpr (Nat.lt_of_not_ge psmall) q3 qF'
        low highExp hdonates (deep qp wsmall)
      have hB₂ : B₂ = (h₂ r fit.1 fit.2).choose := dif_pos fit
      have b : w q ≤ B₂ := by simpa only [hB₂] using bound
      exact b.trans hB2C
    · have low : (n.factorization 2).factorization 2 ≤ 7 := by
        have nh : ¬ 2 ^ 8 ∣ n.factorization 2 := by
          simpa only [value, show (2 : ℕ) ^ 8 = 256 from by decide] using high
        exact Nat.le_of_lt_succ (Nat.lt_of_not_ge ((Nat.prime_two.pow_dvd_iff_le_factorization a0).not.mp nh))
      have bound := fixed_dyadic_two_repeats hn.2.ne' (prod_eq_two_mul hn) hS hlarge h5 a0 a16 low hrS noseed hc
      exact bound.trans (h129.trans hC)
  · apply sum_bound
    intro p hp
    obtain ⟨hpbase, hpS⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, _, hpr, hdonates⟩ := Finset.mem_filter.mp hpbase
    by_cases psmall : p ≤ r ^ 2
    · exact weight_small psmall
    by_cases wsmall : w p ≤ 1
    · exact wsmall.trans h1C
    have pp := ((hS p).mp hpS).1
    have residue (hfour : r % 4 = 3) : p % 3 = 1 ∧ Odd (n.factorization p) := by
      have odd := odd_donor_of_three_mod_four rp pp hpr hdonates hfour
      have hn2 : p % 3 ≠ 2 := fun hm => (Nat.not_even_iff_odd.mpr odd) (parity p hpS hm)
      exact ⟨residue_one_of_not_two pp ((by decide : 3 < 128).trans_le (hlarge p hpS)) hn2, odd⟩
    exact (hB₁ n hn hns S hS hadm hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783
      h48 ht h20 hrS hno hs (Nat.lt_of_not_ge hc) p hpS hpr (Nat.lt_of_not_ge psmall) hdonates (deep pp wsmall) residue).trans hB1C

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R3
