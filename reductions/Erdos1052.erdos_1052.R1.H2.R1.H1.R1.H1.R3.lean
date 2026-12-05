import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
# 3-exponent mod-4 decomposition and 2-adic/order rigidity for the pure 3-core

Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1` (unitary perfect numbers whose only repeated
odd prime is `3`, with exponent `e ∈ {5, 7, 11, 13, 19} ∨ 41 ≤ e`) by splitting on `e mod 4` and
proving the exact 2-adic valuation of `1 + 3^e`, the exact simple-prime 2-adic budget, and the
modular/order rigidity of odd prime factors of `1 + 3^e`.

For every unitary perfect number `n` in this family (letting `e = n.factorization 3` and
`P = (n.primeFactors.erase 2).erase 3` be the set of simple odd primes `≠ 3`):
1. `1 ≤ padicValNat 2 n` (`n` is even) and every `p ∈ P` has `n.factorization p = 1`.
2. Splitting on `e mod 4`:
   - `H1` (`Odd e`): `5 ≤ e`, `(1 + 3^e).factorization 2 = 2`, the exact simple-prime 2-adic
     budget `padicValNat 2 n = 1 + ∑ p ∈ P, (1 + p).factorization 2` holds, and `1 + 3^e` supplies
     at least one simple odd prime `q ∈ P` dividing `1 + 3^e`.
   - `H2` (`e % 4 = 2`): `42 ≤ e`, `(1 + 3^e).factorization 2 = 1`, the exact simple-prime 2-adic
     budget `padicValNat 2 n = ∑ p ∈ P, (1 + p).factorization 2` holds, `5 ∣ 1 + 3^e` (so `5 ∣ n`
     with `n.factorization 5 = 1`), and every odd prime `q ∣ 1 + 3^e` satisfies `q % 4 = 1`.
   - `H3` (`4 ∣ e`): `44 ≤ e`, `(1 + 3^e).factorization 2 = 1`, the exact simple-prime 2-adic
     budget `padicValNat 2 n = ∑ p ∈ P, (1 + p).factorization 2` holds, `¬ 5 ∣ 1 + 3^e`, and every
     odd prime `q ∣ 1 + 3^e` satisfies `q % 8 = 1` (since `3^(e/4)` has order `8` in `(ZMod q)ˣ`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3

open scoped Classical

/-- Odd-exponent branch (`Odd e`): `(1 + 3^e).factorization 2 = 2`, exact simple-prime 2-adic
budget `a = 1 + ∑ p ∈ P, (1 + p).factorization 2`, and `1 + 3^e` has a simple odd prime divisor. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    Odd (n.factorization 3) → 5 ≤ n.factorization 3 →
    (1 + 3 ^ n.factorization 3).factorization 2 = 2 →
    padicValNat 2 n =
      1 + ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∣ 1 + 3 ^ n.factorization 3 ∧ q ∣ n ∧
      n.factorization q = 1) →
    padicValNat 2 n ≤ A

/-- `2 mod 4` exponent branch (`e % 4 = 2`): `42 ≤ e`, `(1 + 3^e).factorization 2 = 1`, exact
simple-prime 2-adic budget `a = ∑ p ∈ P, (1 + p).factorization 2`, `5 ∣ 1 + 3^e` (`5 ∣ n`), and
every odd prime dividing `1 + 3^e` is `1 mod 4`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    42 ≤ n.factorization 3 → n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (1 + 3 ^ n.factorization 3).factorization 2 = 1 →
    padicValNat 2 n =
      ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    5 ∣ 1 + 3 ^ n.factorization 3 → 5 ∣ n → n.factorization 5 = 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 3 ^ n.factorization 3 → q % 4 = 1) →
    padicValNat 2 n ≤ A

/-- `0 mod 4` exponent branch (`4 ∣ e`): `44 ≤ e`, `(1 + 3^e).factorization 2 = 1`, exact
simple-prime 2-adic budget `a = ∑ p ∈ P, (1 + p).factorization 2`, `¬ 5 ∣ 1 + 3^e`, and every
odd prime dividing `1 + 3^e` is `1 mod 8`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    44 ≤ n.factorization 3 → 4 ∣ n.factorization 3 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (1 + 3 ^ n.factorization 3).factorization 2 = 1 →
    padicValNat 2 n =
      ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    ¬ 5 ∣ 1 + 3 ^ n.factorization 3 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 3 ^ n.factorization 3 → q % 8 = 1) →
    padicValNat 2 n ≤ A

lemma three_pow_mod_eight_even {e : ℕ} (he : Even e) : (3 ^ e) % 8 = 1 := by
  obtain ⟨k, rfl⟩ := he
  rw [show k + k = 2 * k by omega, pow_mul, Nat.pow_mod]
  have h9 : (3 ^ 2) % 8 = 1 := by decide
  rw [h9, one_pow]
  decide

lemma three_pow_mod_eight_odd {e : ℕ} (he : Odd e) : (3 ^ e) % 8 = 3 := by
  obtain ⟨k, rfl⟩ := he
  rw [pow_succ, Nat.mul_mod, three_pow_mod_eight_even ⟨k, by omega⟩]

lemma two_val_one_add_three_pow_even {e : ℕ} (he : Even e) :
    (1 + 3 ^ e).factorization 2 = 1 := by
  have hm := three_pow_mod_eight_even he
  have h2 : 2 ^ 1 ∣ 1 + 3 ^ e := Nat.dvd_of_mod_eq_zero (by omega)
  have h4 : ¬ 2 ^ 2 ∣ 1 + 3 ^ e := by
    intro hd
    have h0 : (1 + 3 ^ e) % 4 = 0 := Nat.mod_eq_zero_of_dvd hd
    omega
  have hge := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h2
  have hlt : ¬ 2 ≤ (1 + 3 ^ e).factorization 2 := fun h =>
    h4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h)
  omega

lemma two_val_one_add_three_pow_odd {e : ℕ} (he : Odd e) :
    (1 + 3 ^ e).factorization 2 = 2 := by
  have hm := three_pow_mod_eight_odd he
  have h4 : 2 ^ 2 ∣ 1 + 3 ^ e := Nat.dvd_of_mod_eq_zero (by omega)
  have h8 : ¬ 2 ^ 3 ∣ 1 + 3 ^ e := by
    intro hd
    have h0 : (1 + 3 ^ e) % 8 = 0 := Nat.mod_eq_zero_of_dvd hd
    omega
  have hge := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h4
  have hlt : ¬ 3 ≤ (1 + 3 ^ e).factorization 2 := fun h =>
    h8 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h)
  omega

lemma mod_four_of_dvd_one_add_three_pow_even {q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (he : Even e) (hdvd : q ∣ 1 + 3 ^ e) : q % 4 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, rfl⟩ := he
  have hcast : ((1 + 3 ^ (k + k) : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hcast
  have hneg : ((3 : ZMod q) ^ k) ^ 2 = -1 := by
    rw [← pow_mul, show k * 2 = k + k by omega]
    exact eq_neg_of_add_eq_zero_right hcast
  have hne0 : ((3 : ZMod q) ^ k) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hneg
    have h01 : (0 : ZMod q) = 1 := by
      have := congrArg Neg.neg hneg
      simp at this
    exact zero_ne_one h01
  let u : (ZMod q)ˣ := Units.mk0 ((3 : ZMod q) ^ k) hne0
  have hu2 : u ^ 2 = -1 := Units.ext (by simpa [u] using hneg)
  have hu4 : u ^ 4 = 1 := by
    calc
      u ^ 4 = (u ^ 2) ^ 2 := by rw [← pow_mul]
      _ = (-1) ^ 2 := by rw [hu2]
      _ = 1 := Units.ext (by simp)
  have hne1 : u ^ 2 ≠ 1 := by
    rw [hu2]
    intro heq
    have h2z : (2 : ZMod q) = 0 := by
      have hval := congrArg Units.val heq
      simp only [Units.val_neg, Units.val_one] at hval
      have : (1 : ZMod q) + 1 = 0 := by
        calc
          (1 : ZMod q) + 1 = 1 + -1 := by rw [hval]
          _ = 0 := add_neg_cancel 1
      simpa [one_add_one_eq_two] using this
    have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2z)
    exact hq2 ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp h2dvd).symm
  have hord : orderOf u = 4 := by
    have hd : orderOf u ∣ 4 := orderOf_dvd_of_pow_eq_one hu4
    have hnd : ¬ orderOf u ∣ 2 := fun h => hne1 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hle : orderOf u ≤ 4 := Nat.le_of_dvd (by decide) hd
    interval_cases h : orderOf u <;> simp_all
  have hdiv : 4 ∣ Fintype.card (ZMod q)ˣ := by
    rw [← hord]
    exact orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hq] at hdiv
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  omega

lemma mod_eight_of_dvd_one_add_three_pow_four_mul {q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (h4 : 4 ∣ e) (hdvd : q ∣ 1 + 3 ^ e) : q % 8 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, rfl⟩ := h4
  have hcast : ((1 + 3 ^ (4 * k) : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hcast
  have hneg : ((3 : ZMod q) ^ k) ^ 4 = -1 := by
    rw [← pow_mul, mul_comm k 4]
    exact eq_neg_of_add_eq_zero_right hcast
  have hne0 : ((3 : ZMod q) ^ k) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 4 ≠ 0)] at hneg
    have h01 : (0 : ZMod q) = 1 := by
      have := congrArg Neg.neg hneg
      simp at this
    exact zero_ne_one h01
  let u : (ZMod q)ˣ := Units.mk0 ((3 : ZMod q) ^ k) hne0
  have hu4 : u ^ 4 = -1 := Units.ext (by simpa [u] using hneg)
  have hu8 : u ^ 8 = 1 := by
    calc
      u ^ 8 = (u ^ 4) ^ 2 := by rw [← pow_mul]
      _ = (-1) ^ 2 := by rw [hu4]
      _ = 1 := Units.ext (by simp)
  have hne1 : u ^ 4 ≠ 1 := by
    rw [hu4]
    intro heq
    have h2z : (2 : ZMod q) = 0 := by
      have hval := congrArg Units.val heq
      simp only [Units.val_neg, Units.val_one] at hval
      have : (1 : ZMod q) + 1 = 0 := by
        calc
          (1 : ZMod q) + 1 = 1 + -1 := by rw [hval]
          _ = 0 := add_neg_cancel 1
      simpa [one_add_one_eq_two] using this
    have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2z)
    exact hq2 ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp h2dvd).symm
  have hord : orderOf u = 8 := by
    have hd : orderOf u ∣ 8 := orderOf_dvd_of_pow_eq_one hu8
    have hnd : ¬ orderOf u ∣ 4 := fun h => hne1 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hle : orderOf u ≤ 8 := Nat.le_of_dvd (by decide) hd
    interval_cases h : orderOf u <;> simp_all
  have hdiv : 8 ∣ Fintype.card (ZMod q)ˣ := by
    rw [← hord]
    exact orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hq] at hdiv
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  omega

lemma three_pow_mod_five (e : ℕ) : (3 ^ e) % 5 = (3 ^ (e % 4)) % 5 := by
  have hdiv : e = 4 * (e / 4) + e % 4 := (Nat.div_add_mod e 4).symm
  have h81 : (3 ^ 4) % 5 = 1 := by decide
  conv_lhs => rw [hdiv]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (3 ^ 4), h81, one_pow]
  simp only [Nat.one_mod, one_mul, Nat.mod_mod]

lemma simple_factorization_eq_one {n p : ℕ} (hpos : 0 < n)
    (honly3 : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 3)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpd : p ∣ n) :
    n.factorization p = 1 := by
  have hge1 : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hpos.ne' hpd
  by_contra hne
  have hp2d : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hpos.ne').mpr (by omega)
  exact hp3 ((honly3 p).mp ⟨hp, hp2, hp2d⟩)

lemma budget_peel_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (honly3 : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 3) :
    padicValNat 2 n + 1 =
      (1 + 3 ^ n.factorization 3).factorization 2 +
      ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 := by
  have hpos : 0 < n := hn.2
  have h2dvd : 2 ∣ n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2pos : 1 ≤ padicValNat 2 n := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2p : 2 ^ 1 ∣ n := by simpa using h2dvd
    exact (padicValNat_dvd_iff_le hpos.ne').mp h2p
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have h3dvd : 3 ∣ n :=
    (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((honly3 3).mpr rfl).2.2
  have h3mem : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hpos.ne'⟩⟩
  have hbal := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
  have hnz : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
  have hlhs := congrArg (fun m => m.factorization 2) hbal
  rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, h2fac] at hlhs
  rw [← Finset.add_sum_erase n.primeFactors (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem]
    at hlhs
  have hodd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have hd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro h2
    have := (Nat.dvd_add_iff_left hd).mpr h2
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd hodd, zero_add,
    ← Finset.add_sum_erase (n.primeFactors.erase 2)
      (fun p => (1 + p ^ n.factorization p).factorization 2) h3mem] at hlhs
  have hsimp : ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hp3, hp'⟩ := Finset.mem_erase.mp hp
    obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp'
    have hfac := simple_factorization_eq_one hpos honly3 (Nat.prime_of_mem_primeFactors hpm)
      hp2 hp3 (Nat.dvd_of_mem_primeFactors hpm)
    rw [hfac, pow_one]
  rw [hsimp] at hlhs
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩ ⟨A₃, hA₃⟩
  refine ⟨max A₁ (max A₂ A₃), ?_⟩
  intro n hn honly3 hcases hD3
  have hpos : 0 < n := hn.2
  have h3dvd : 3 ∣ n :=
    (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((honly3 3).mpr rfl).2.2
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hpos.ne'⟩
  have hbal := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
  have h3shift : 1 + 3 ^ n.factorization 3 ∣ 2 * n := by
    rw [← hbal]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h3mem
  have hbud := budget_peel_three hn honly3
  have hmod4 : n.factorization 3 % 4 = 0 ∨ n.factorization 3 % 4 = 1 ∨
      n.factorization 3 % 4 = 2 ∨ n.factorization 3 % 4 = 3 := by
    have : n.factorization 3 % 4 < 4 := Nat.mod_lt _ (by decide)
    omega
  rcases hmod4 with h0 | h1 | h2 | h3
  · have hge44 : 44 ≤ n.factorization 3 := by rcases hcases with h | h | h | h | h | h <;> omega
    have h4dvd : 4 ∣ n.factorization 3 := Nat.dvd_of_mod_eq_zero h0
    have hev : Even (n.factorization 3) := Nat.even_iff.mpr (by omega)
    have hv2 : (1 + 3 ^ n.factorization 3).factorization 2 = 1 := two_val_one_add_three_pow_even hev
    have hbud' : padicValNat 2 n =
        ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 := by omega
    have hnot5 : ¬ 5 ∣ 1 + 3 ^ n.factorization 3 := by
      intro h5
      have hm : (1 + 3 ^ n.factorization 3) % 5 = 0 := Nat.mod_eq_zero_of_dvd h5
      rw [Nat.add_mod, three_pow_mod_five, h0] at hm
      norm_num at hm
    have hq8 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 3 ^ n.factorization 3 → q % 8 = 1 :=
      fun q hq hq2 hd => mod_eight_of_dvd_one_add_three_pow_four_mul hq hq2 h4dvd hd
    exact (hA₃ n hn honly3 hge44 h4dvd hD3 hv2 hbud' hnot5 hq8).trans
      ((le_max_right A₂ A₃).trans (le_max_right A₁ _))
  · have hodd : Odd (n.factorization 3) := Nat.odd_iff.mpr (by omega)
    have hge5 : 5 ≤ n.factorization 3 := by rcases hcases with h | h | h | h | h | h <;> omega
    have hv2 : (1 + 3 ^ n.factorization 3).factorization 2 = 2 := two_val_one_add_three_pow_odd hodd
    have hbud' : padicValNat 2 n =
        1 + ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 := by omega
    have hqex : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∣ 1 + 3 ^ n.factorization 3 ∧ q ∣ n ∧
        n.factorization q = 1 := by
      let m := (1 + 3 ^ n.factorization 3) / 4
      have h4d : 4 ∣ 1 + 3 ^ n.factorization 3 := by
        have hm := three_pow_mod_eight_odd hodd
        exact Nat.dvd_of_mod_eq_zero (by omega)
      have hpow5 : 243 ≤ 3 ^ n.factorization 3 := by
        calc
          243 = 3 ^ 5 := by decide
          _ ≤ 3 ^ n.factorization 3 := Nat.pow_le_pow_right (by decide) hge5
      have hm_gt1 : 1 < m := by dsimp [m]; omega
      have hmin_p : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hmin_d : m.minFac ∣ m := Nat.minFac_dvd m
      have hmin_dvd : m.minFac ∣ 1 + 3 ^ n.factorization 3 :=
        hmin_d.trans (Nat.div_dvd_of_dvd h4d)
      have hmin_ne2 : m.minFac ≠ 2 := by
        intro h2eq
        have h2m : 2 ∣ m := h2eq ▸ hmin_d
        have h8d : 8 ∣ 1 + 3 ^ n.factorization 3 := by
          have : 4 * 2 ∣ 4 * m := Nat.mul_dvd_mul_left 4 h2m
          rwa [Nat.mul_div_cancel' h4d] at this
        have hm := three_pow_mod_eight_odd hodd
        have h0 := Nat.mod_eq_zero_of_dvd h8d
        omega
      have hmin_ne3 : m.minFac ≠ 3 := by
        intro h3eq
        have h3s : 3 ∣ 1 + 3 ^ n.factorization 3 := h3eq ▸ hmin_dvd
        have h3p : 3 ∣ 3 ^ n.factorization 3 := dvd_pow_self 3 (by omega)
        have : 3 ∣ 1 := (Nat.dvd_add_iff_left h3p).mpr h3s
        omega
      have hmin_n : m.minFac ∣ n :=
        (hmin_p.dvd_mul.mp (hmin_dvd.trans h3shift)).resolve_left fun h =>
          hmin_ne2 ((Nat.prime_two.dvd_iff_eq hmin_p.ne_one).mp h).symm
      exact ⟨m.minFac, hmin_p, hmin_ne2, hmin_ne3, hmin_dvd, hmin_n,
        simple_factorization_eq_one hpos honly3 hmin_p hmin_ne2 hmin_ne3 hmin_n⟩
    exact (hA₁ n hn honly3 hcases hD3 hodd hge5 hv2 hbud' hqex).trans (le_max_left _ _)
  · have hge42 : 42 ≤ n.factorization 3 := by rcases hcases with h | h | h | h | h | h <;> omega
    have hev : Even (n.factorization 3) := Nat.even_iff.mpr (by omega)
    have hv2 : (1 + 3 ^ n.factorization 3).factorization 2 = 1 := two_val_one_add_three_pow_even hev
    have hbud' : padicValNat 2 n =
        ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 := by omega
    have h5s : 5 ∣ 1 + 3 ^ n.factorization 3 :=
      Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, three_pow_mod_five, h2]; decide)
    have h5n : 5 ∣ n := (Nat.prime_five.dvd_mul.mp (h5s.trans h3shift)).resolve_left (by decide)
    have h5fac : n.factorization 5 = 1 :=
      simple_factorization_eq_one hpos honly3 Nat.prime_five (by decide) (by decide) h5n
    have hq4 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 3 ^ n.factorization 3 → q % 4 = 1 :=
      fun q hq hq2 hd => mod_four_of_dvd_one_add_three_pow_even hq hq2 hev hd
    exact (hA₂ n hn honly3 hge42 h2 hD3 hv2 hbud' h5s h5n h5fac hq4).trans
      ((le_max_left A₂ A₃).trans (le_max_right A₁ _))
  · have hodd : Odd (n.factorization 3) := Nat.odd_iff.mpr (by omega)
    have hge5 : 5 ≤ n.factorization 3 := by rcases hcases with h | h | h | h | h | h <;> omega
    have hv2 : (1 + 3 ^ n.factorization 3).factorization 2 = 2 := two_val_one_add_three_pow_odd hodd
    have hbud' : padicValNat 2 n =
        1 + ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 := by omega
    have hqex : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∣ 1 + 3 ^ n.factorization 3 ∧ q ∣ n ∧
        n.factorization q = 1 := by
      let m := (1 + 3 ^ n.factorization 3) / 4
      have h4d : 4 ∣ 1 + 3 ^ n.factorization 3 := by
        have hm := three_pow_mod_eight_odd hodd
        exact Nat.dvd_of_mod_eq_zero (by omega)
      have hpow5 : 243 ≤ 3 ^ n.factorization 3 := by
        calc
          243 = 3 ^ 5 := by decide
          _ ≤ 3 ^ n.factorization 3 := Nat.pow_le_pow_right (by decide) hge5
      have hm_gt1 : 1 < m := by dsimp [m]; omega
      have hmin_p : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hmin_d : m.minFac ∣ m := Nat.minFac_dvd m
      have hmin_dvd : m.minFac ∣ 1 + 3 ^ n.factorization 3 :=
        hmin_d.trans (Nat.div_dvd_of_dvd h4d)
      have hmin_ne2 : m.minFac ≠ 2 := by
        intro h2eq
        have h2m : 2 ∣ m := h2eq ▸ hmin_d
        have h8d : 8 ∣ 1 + 3 ^ n.factorization 3 := by
          have : 4 * 2 ∣ 4 * m := Nat.mul_dvd_mul_left 4 h2m
          rwa [Nat.mul_div_cancel' h4d] at this
        have hm := three_pow_mod_eight_odd hodd
        have h0 := Nat.mod_eq_zero_of_dvd h8d
        omega
      have hmin_ne3 : m.minFac ≠ 3 := by
        intro h3eq
        have h3s : 3 ∣ 1 + 3 ^ n.factorization 3 := h3eq ▸ hmin_dvd
        have h3p : 3 ∣ 3 ^ n.factorization 3 := dvd_pow_self 3 (by omega)
        have : 3 ∣ 1 := (Nat.dvd_add_iff_left h3p).mpr h3s
        omega
      have hmin_n : m.minFac ∣ n :=
        (hmin_p.dvd_mul.mp (hmin_dvd.trans h3shift)).resolve_left fun h =>
          hmin_ne2 ((Nat.prime_two.dvd_iff_eq hmin_p.ne_one).mp h).symm
      exact ⟨m.minFac, hmin_p, hmin_ne2, hmin_ne3, hmin_dvd, hmin_n,
        simple_factorization_eq_one hpos honly3 hmin_p hmin_ne2 hmin_ne3 hmin_n⟩
    exact (hA₁ n hn honly3 hcases hD3 hodd hge5 hv2 hbud' hqex).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3
