import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H2_R1

/-!
# Single Mersenne suppliers: only the shape `p = 2q - 1` survives

Let `p ∈ S` divide `2^a + 1` with `1 + p = 2^k q`, `k` odd, `q` a Mersenne prime above three.
* If `k ≥ 3`, then `p ≡ 7 (mod 8)`, so `2` is a square modulo `p` and its order divides the
  odd number `(p - 1)/2`; then `2^a ≡ -1 (mod p)` is impossible. Hence `k = 1`, i.e. `p = 2q - 1`.
* Then `p ≡ 5 (mod 8)`, so `2` is a non-square modulo `p`, `2^((p-1)/2) ≡ -1` with
  `(p-1)/2 ≡ 2 (mod 4)`, and `p ∣ 2^a + 1` forces `a ≡ 2 (mod 4)`. So `5 ∣ 2^a + 1 ∣ u`, and the
  `5`-adic balance of the unitary equation puts `5` into `S` unless `5 ∣ c`.

The two hypotheses count the surviving suppliers `p = 2q - 1` in the two cases `5 ∤ c` (then
`5 ∈ S`) and `5 ∣ c`, both with `a ≡ 2 (mod 4)`.

Credit: @muhuuh
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H2_R1_H1_R1

open scoped BigOperators

private theorem w01_factorization_prod_distinct_primes {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (r : ℕ) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod_apply fun p hp => (hS p hp).ne_zero]
  calc
    _ = ∑ p ∈ S, if r = p then 1 else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(hS p hp).factorization, Finsupp.single_apply]
      simp only [eq_comm]
    _ = _ := Finset.sum_ite_eq S r (fun _ => 1)

private theorem w01_odd_prime_supply_balance {b u s : ℕ} {S : Finset ℕ}
    (hb : b ≠ 0) (hu : u ≠ 0) (hS : ∀ p ∈ S, p.Prime) (hs2 : s ≠ 2)
    (E : u * (∏ p ∈ S, (p + 1)) = (2 * b) * ∏ p ∈ S, p) :
    u.factorization s + (∑ p ∈ S, (p + 1).factorization s) =
      b.factorization s + if s ∈ S then 1 else 0 := by
  have hprod_ne := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  have hval := congrArg (fun n : ℕ => n.factorization s) E
  rw [Nat.factorization_mul hu (Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _),
    Nat.factorization_mul (mul_ne_zero two_ne_zero hb) hprod_ne,
    Nat.factorization_mul two_ne_zero hb, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply fun _ _ => Nat.succ_ne_zero _,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hs2, zero_add,
    w01_factorization_prod_distinct_primes hS] at hval
  exact hval

/-- A prime `p ≡ 7 (mod 8)` never divides `2^a + 1`: `2` is a square mod `p`, so its order
divides the odd number `(p - 1)/2`, and `-1` is not a power of `2`. -/
private lemma w01_not_dvd_of_mod8_eq7 {p a : ℕ} (hp : p.Prime) (h7 : p % 8 = 7) :
    ¬ p ∣ 2 ^ a + 1 := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    interval_cases p <;> omega
  have hsq : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr h7)
  have he : (2 : ZMod p) ^ (p / 2) = 1 := (ZMod.euler_criterion p h2ne).mp hsq
  intro hd
  have hz : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod p) ^ a = -1 := by linear_combination hz
  have hodd : Odd (p / 2) := ⟨2 * (p / 8) + 1, by omega⟩
  have h11 : (1 : ZMod p) = -1 := by
    calc (1 : ZMod p) = ((2 : ZMod p) ^ (p / 2)) ^ a := by rw [he, one_pow]
      _ = ((2 : ZMod p) ^ a) ^ (p / 2) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = (-1) ^ (p / 2) := by rw [hneg]
      _ = -1 := hodd.neg_one_pow
  exact h2ne (by linear_combination h11)

/-- A prime `p ≡ 5 (mod 8)` dividing `2^a + 1` forces `a ≡ 2 (mod 4)`: `2` is a non-square
mod `p`, so `2^((p-1)/2) = -1` with `(p-1)/2` twice an odd number. -/
private lemma w01_mod_four_of_mod8_eq5 {p a : ℕ} (hp : p.Prime) (h5 : p % 8 = 5)
    (hd : p ∣ 2 ^ a + 1) : a % 4 = 2 := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    interval_cases p <;> omega
  have hnsq : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]; omega
  have he : (2 : ZMod p) ^ (p / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p h2ne with h | h
    · exact absurd ((ZMod.euler_criterion p h2ne).mpr h) hnsq
    · exact h
  have hz : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod p) ^ a = -1 := by linear_combination hz
  have hpe : p / 2 = 2 * (2 * (p / 8) + 1) := by omega
  have hne : (1 : ZMod p) ≠ -1 := by
    intro h11
    exact h2ne (by linear_combination h11)
  by_contra hmod
  rcases Nat.even_or_odd a with ha | ha
  · obtain ⟨j, hj⟩ : ∃ j, a = 4 * j := ⟨a / 4, by obtain ⟨r, hr⟩ := ha; omega⟩
    apply hne
    calc (1 : ZMod p) = (((2 : ZMod p) ^ (p / 2)) ^ 2) ^ j := by
          rw [he]; norm_num
      _ = ((2 : ZMod p) ^ a) ^ (2 * (p / 8) + 1) := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, hj, hpe]; ring_nf
      _ = -1 := by rw [hneg]; exact Odd.neg_one_pow ⟨p / 8, rfl⟩
  · apply hne
    calc (1 : ZMod p) = ((2 : ZMod p) ^ a) ^ (p / 2) := by
          rw [hneg, hpe, pow_mul]; norm_num
      _ = ((2 : ZMod p) ^ (p / 2)) ^ a := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = -1 := by rw [he]; exact ha.neg_one_pow

/-- A supplier `p ∣ 2^a + 1` whose successor is `2^k q` with `k` odd and `q` a Mersenne prime
above three has `k = 1`, and then `a ≡ 2 (mod 4)`. -/
private lemma w01_supplier_shape {a p q : ℕ} (hp : p.Prime) (hq3 : 3 < q)
    (hM : ordCompl[2] (1 + q) = 1) (hcompl : ordCompl[2] (1 + p) = q)
    (hodd : Odd ((1 + p).factorization 2)) (hd : p ∣ 2 ^ a + 1) :
    1 + p = 2 * q ∧ a % 4 = 2 := by
  have hshape : 2 ^ (1 + p).factorization 2 * q = 1 + p := by
    simpa only [hcompl] using Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
  have hqt : 2 ^ (1 + q).factorization 2 = 1 + q := by
    simpa only [hM, mul_one] using Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have ht3 : 3 ≤ (1 + q).factorization 2 := by
    by_contra! hlt
    have : 2 ^ (1 + q).factorization 2 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hq8 : q % 8 = 7 := by
    have h8 : 2 ^ (1 + q).factorization 2 = 8 * 2 ^ ((1 + q).factorization 2 - 3) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
    omega
  obtain ⟨j, hj⟩ := hodd
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · have h1 : 1 + p = 2 * q := by
      rw [← hshape, hj, hj0]; ring
    refine ⟨h1, w01_mod_four_of_mod8_eq5 hp ?_ hd⟩
    omega
  · exfalso
    have h8 : 2 ^ (1 + p).factorization 2 = 8 * 2 ^ ((1 + p).factorization 2 - 3) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
    have hp8 : 1 + p = 8 * (2 ^ ((1 + p).factorization 2 - 3) * q) := by
      rw [← mul_assoc, ← h8]
      exact hshape.symm
    exact w01_not_dvd_of_mod8_eq7 hp (by omega) hd

private lemma w01_filter_sub {a c : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    {p : ℕ}
    (hp : p ∈ S.filter (fun p => p ∣ 2 ^ a + 1 ∧ (∀ r ∈ c.primeFactors, ¬ r ∣ 1 + p) ∧
        Odd ((1 + p).factorization 2) ∧
        ∃ q ∈ S, 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ ordCompl[2] (1 + p) = q)) :
    a % 4 = 2 ∧ p ∈ S.filter (fun p => p ∣ 2 ^ a + 1 ∧ (∀ r ∈ c.primeFactors, ¬ r ∣ 1 + p) ∧
        ∃ q ∈ S, 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ 1 + p = 2 * q) := by
  obtain ⟨hpS, hd, hav, hodd, q, hqS, hq3, hM, hc⟩ := Finset.mem_filter.mp hp
  obtain ⟨h1, h2⟩ := w01_supplier_shape (hS p hpS).1 hq3 hM hc hodd hd
  exact ⟨h2, Finset.mem_filter.mpr ⟨hpS, hd, hav, q, hqS, hq3, hM, h1⟩⟩

/-- With `a ≡ 2 (mod 4)` and `5 ∤ c`, the unitary equation forces `5 ∈ S`. -/
private lemma w01_five_mem {a c : ℕ} {S : Finset ℕ} (hc : Odd c) (h5c : ¬ 5 ∣ c)
    (ha4 : a % 4 = 2) (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (E : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) : 5 ∈ S := by
  set b := 2 ^ a * c with hbdef
  set u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p) with hudef
  have hc0 : c ≠ 0 := by obtain ⟨m, hm⟩ := hc; omega
  have hb : b ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) hc0
  have E' : u * (∏ p ∈ S, (p + 1)) = (2 * b) * ∏ p ∈ S, p := by
    simpa only [Nat.add_comm 1] using E
  have hprod_ne := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hrhs := mul_ne_zero (mul_ne_zero two_ne_zero hb) hprod_ne
  have hu : u ≠ 0 := fun h => hrhs (by simpa only [h, zero_mul] using E'.symm)
  have h2c : ¬ 2 ∣ c := fun h => (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr h)
  have ha1 : a ≠ 0 := by omega
  have h2mem : 2 ∈ b.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 ha1) c, hb⟩
  have hfac : b.factorization 2 = a := by
    rw [hbdef, Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hc0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2c, add_zero]
  have hdu : 1 + 2 ^ a ∣ u := by
    have := Finset.dvd_prod_of_mem (fun p => 1 + p ^ b.factorization p) h2mem
    simpa only [hfac] using this
  have h5 : 5 ∣ 1 + 2 ^ a := by
    obtain ⟨j, hj⟩ : ∃ j, a = 4 * j + 2 := ⟨a / 4, by omega⟩
    apply (ZMod.natCast_eq_zero_iff _ 5).mp
    rw [hj]
    push_cast
    rw [pow_add, pow_mul]
    have h16 : (2 : ZMod 5) ^ 4 = 1 := by decide
    rw [h16, one_pow]
    decide
  have h5u : 5 ∣ u := h5.trans hdu
  have h5b : ¬ 5 ∣ b := by
    intro h
    rcases (Nat.prime_five.dvd_mul).mp h with h | h
    · have := Nat.prime_five.dvd_of_dvd_pow h
      omega
    · exact h5c h
  have hbal := w01_odd_prime_supply_balance (s := 5) hb hu (fun p hp => (hS p hp).1)
    (by norm_num) E'
  rw [Nat.factorization_eq_zero_of_not_dvd h5b, zero_add] at hbal
  have hpos : 1 ≤ u.factorization 5 :=
    (Nat.prime_five.dvd_iff_one_le_factorization hu).mp h5u
  by_contra hn
  rw [if_neg hn] at hbal
  omega

/-- Surviving suppliers `p = 2q - 1` when `5 ∤ c` (so that `5 ∈ S`), with `a ≡ 2 (mod 4)`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → ¬ 5 ∣ c →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → a % 4 = 2 → 5 ∈ S → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => p ∣ 2 ^ a + 1 ∧ (∀ r ∈ c.primeFactors, ¬ r ∣ 1 + p) ∧
        ∃ q ∈ S, 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ 1 + p = 2 * q)).card ≤ B

/-- Surviving suppliers `p = 2q - 1` when `5 ∣ c`, with `a ≡ 2 (mod 4)`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → 5 ∣ c →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → a % 4 = 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => p ∣ 2 ^ a + 1 ∧ (∀ r ∈ c.primeFactors, ¬ r ∣ 1 + p) ∧
        ∃ q ∈ S, 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ 1 + p = 2 * q)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H2_R1.H1 := by
  classical
  intro hone htwo c hc hpow
  by_cases h5c : 5 ∣ c
  · obtain ⟨B, hB⟩ := htwo c hc hpow h5c
    refine ⟨B, ?_⟩
    intro a S b u ha hsize hint hS hE
    by_cases ha4 : a % 4 = 2
    · refine (Finset.card_le_card ?_).trans (hB a S ha ha4 hsize hint hS hE)
      intro p hp
      exact (w01_filter_sub hS hp).2
    · have hempty : S.filter (fun p => p ∣ 2 ^ a + 1 ∧ (∀ r ∈ c.primeFactors, ¬ r ∣ 1 + p) ∧
          Odd ((1 + p).factorization 2) ∧
          ∃ q ∈ S, 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ ordCompl[2] (1 + p) = q) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun p hp => ha4 (w01_filter_sub hS hp).1
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  · obtain ⟨B, hB⟩ := hone c hc hpow h5c
    refine ⟨B, ?_⟩
    intro a S b u ha hsize hint hS hE
    by_cases ha4 : a % 4 = 2
    · have h5S : 5 ∈ S := w01_five_mem hc h5c ha4 hS hE
      refine (Finset.card_le_card ?_).trans (hB a S ha ha4 h5S hsize hint hS hE)
      intro p hp
      exact (w01_filter_sub hS hp).2
    · have hempty : S.filter (fun p => p ∣ 2 ^ a + 1 ∧ (∀ r ∈ c.primeFactors, ¬ r ∣ 1 + p) ∧
          Odd ((1 + p).factorization 2) ∧
          ∃ q ∈ S, 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ ordCompl[2] (1 + p) = q) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun p hp => ha4 (w01_filter_sub hS hp).1
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H2_R1_H1_R1
