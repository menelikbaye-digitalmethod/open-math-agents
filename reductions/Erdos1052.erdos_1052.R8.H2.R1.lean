import OMAReductions.R_Erdos1052_erdos_1052_R8

-- Reduction Erdos1052.erdos_1052.R8.H2.R1 of step Erdos1052.erdos_1052.R8.H2
-- Credit: @TheBarLab

/-!
# Unconditional `v₂(n) ≠ 4` Obstruction, Exact 2-Adic Balance, and Odd/Even `v₂` Fermat-Seed Dichotomy (`R8.H2.R1`)

We reduce `OMA.R_Erdos1052_erdos_1052_R8.H2` (finiteness of unitary perfect numbers with
`4 ≤ padicValNat 2 n`) by proving unconditionally inside this reduction:

1. **Unitary divisor-sum product formula and exact 2-adic balance (`prod_eq_two_mul`,
   `sum_padicValNat_two_eq`, `two_pow_add_one_dvd_odd_part`)**:
   Every unitary perfect `n` satisfies `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`,
   `∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) = padicValNat 2 n + 1`,
   `(n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1`, and
   `2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n`.
2. **Unconditional `v₂(n) ≠ 4` theorem (`no_unitary_perfect_v2_eq_four`)**:
   No unitary perfect number has `padicValNat 2 n = 4`. Indeed `17 = 2^4 + 1 ∣ n` forces the
   remaining odd prime powers `S' = (n.primeFactors.erase 2).erase 17` to satisfy
   `∏_{p ∈ S'} (1 + 1 / p^{e_p}) ≥ 16 / 9` with `∑_{p ∈ S'} v₂(1 + p^{e_p}) ≤ 4`; bounding
   this product gives `≤ (4 / 3) * (14 / 13) * (6 / 5) = 112 / 65 < 16 / 9` when `3 ∥ n` and
   `≤ (10 / 9)^4 * (27 / 25) * (36 / 35) = 320 / 189 < 16 / 9` otherwise.
3. **Odd/even `v₂` 3-adic and Fermat-seed parity dichotomy (`odd_v2_three_dvd_odd_part`,
   `even_v2_mod_three_two_witness`)**:
   Whenever `Odd (padicValNat 2 n)`, `3 ∣ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n`;
   whenever `Even (padicValNat 2 n)`, `(2 ^ padicValNat 2 n + 1) % 3 = 2`, forcing an odd prime
   `r ∈ n.primeFactors.erase 2` with `r % 3 = 2` and `r ∣ 2 ^ padicValNat 2 n + 1`.

This splits `OMA.R_Erdos1052_erdos_1052_R8.H2` cleanly into:
- `H1`: Subbarao–Warren `v₂(n) ≠ 5` obstruction (`∀ n, IsUnitaryPerfect n → padicValNat 2 n ≠ 5`);
- `H2`: Finiteness in the odd-`v₂` regime (`7 ≤ padicValNat 2 n`, `Odd`, `3 ∣ n / 2^a`, exact 2-adic balance);
- `H3`: Finiteness in the even-`v₂` regime (`6 ≤ padicValNat 2 n`, `Even`, `r ≡ 2 (mod 3)` dividing `2^a + 1`, exact 2-adic balance).
-/

namespace OMA.R_Erdos1052_erdos_1052_R8_H2_R1

open scoped BigOperators Classical
open Finset

/-- Subbarao–Warren `v₂(n) ≠ 5` obstruction: no unitary perfect number has `padicValNat 2 n = 5`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → padicValNat 2 n ≠ 5

/-- Core (odd-`v₂` regime): finiteness of unitary perfect numbers with `7 ≤ padicValNat 2 n` odd,
equipped with `3 ∣ n / 2^a`, Fermat-seed divisibility `2^a + 1 ∣ n / 2^a`, and exact 2-adic balance. -/
def H2 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
    7 ≤ padicValNat 2 n ∧ Odd (padicValNat 2 n) ∧
    3 ∣ n / 2 ^ padicValNat 2 n ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 ∧
    ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1}.Finite

/-- Core (even-`v₂` regime): finiteness of unitary perfect numbers with `6 ≤ padicValNat 2 n` even,
equipped with Fermat-seed divisibility `2^a + 1 ∣ n / 2^a`, exact 2-adic balance, and an odd prime
factor `r ≡ 2 (mod 3)` dividing `2^a + 1`. -/
def H3 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
    6 ≤ padicValNat 2 n ∧ Even (padicValNat 2 n) ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 ∧
    ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1 ∧
    ∃ r ∈ n.primeFactors.erase 2, r % 3 = 2 ∧ r ∣ 2 ^ padicValNat 2 n + 1}.Finite

lemma mem_udiv {n d : ℕ} :
    d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)) ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

lemma self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)) := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

lemma proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (n.divisors.filter (fun d => Nat.Coprime d (n / d))).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

lemma factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d))) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

lemma ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

lemma factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

lemma primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

lemma ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)) := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

lemma eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d))) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

/-- Unitary divisor-sum product formula: `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`. -/
theorem prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hsum, hpos⟩ := hn
  have h1 : ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d = 2 * n := by
    rw [← Finset.sum_erase_add _ _ (self_mem_udiv hpos.ne'), ← proper_eq_erase, hsum]
    ring
  rw [← h1, Finset.prod_one_add]
  exact (Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hpos.ne'))
    (fun S hS => ppart_mem_udiv hpos.ne' (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)).symm

lemma prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

lemma padicValNat_two_prod {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ x ∈ s, f x ≠ 0) :
    padicValNat 2 (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat 2 (f x) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∏ x ∈ s, f x ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x hx => hf x (Finset.mem_insert_of_mem hx)
    rw [padicValNat.mul hfa hfs, ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

lemma one_le_padicValNat_two_of_odd_prime {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    1 ≤ padicValNat 2 (1 + p ^ e) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hdvd : 2 ∣ 1 + p ^ e := by
    rw [add_comm, ← even_iff_two_dvd]
    exact hodd.pow.add_one
  exact one_le_padicValNat_of_dvd (by positivity) hdvd

/-- Exact 2-adic balance identity for unitary perfect numbers with `1 ≤ padicValNat 2 n`. -/
theorem sum_padicValNat_two_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) :
    ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := hn.2
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hbal := prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ h2mem] at hbal
  have hne1 : 1 + 2 ^ n.factorization 2 ≠ 0 := by positivity
  have hne2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hval := congrArg (padicValNat 2) hbal
  rw [padicValNat.mul hne1 hne2, padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hval
  have hodd2 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have he : 1 ≤ n.factorization 2 := by
      rw [Nat.factorization_def n Nat.prime_two]; exact ha1
    have h2pow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro hdiv
    have := (Nat.dvd_add_left h2pow).mp hdiv
    norm_num at this
  have hzero : padicValNat 2 (1 + 2 ^ n.factorization 2) = 0 :=
    padicValNat.eq_zero_of_not_dvd hodd2
  rw [hzero, zero_add, padicValNat_two_prod (fun _ _ => by positivity)] at hval
  omega

lemma card_odd_primeFactors_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) :
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 := by
  have hsum := sum_padicValNat_two_eq hn ha1
  have hle : (n.primeFactors.erase 2).card ≤
      ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) := by
    calc (n.primeFactors.erase 2).card
        = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
          exact one_le_padicValNat_two_of_odd_prime (Nat.prime_of_mem_primeFactors hpm) hp2
  omega

/-- Fermat-seed divisibility: `2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n`. -/
theorem two_pow_add_one_dvd_odd_part {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := hn.2
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hbal := prod_eq_two_mul hn
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hdiv2n : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← hbal, ← Finset.mul_prod_erase _ _ h2mem, hfac2, add_comm 1 (2 ^ padicValNat 2 n)]
    exact dvd_mul_right _ _
  have hpow_dvd : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have h2n_eq : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' hpow_dvd]
  rw [h2n_eq] at hdiv2n
  have hodd : ¬ 2 ∣ 2 ^ padicValNat 2 n + 1 := by
    have h2p : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    intro hdiv
    have := (Nat.dvd_add_right h2p).mp hdiv
    norm_num at this
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm).pow_right _
  exact hcop.dvd_of_dvd_mul_left hdiv2n

lemma prime_pow_injOn {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    Set.InjOn (fun p => p ^ n.factorization p) (S : Set ℕ) := by
  intro p1 hp1 p2 hp2 heq
  have hp1' : p1.Prime := Nat.prime_of_mem_primeFactors (hS hp1)
  have hp2' : p2.Prime := Nat.prime_of_mem_primeFactors (hS hp2)
  have he1 : 1 ≤ n.factorization p1 :=
    (hp1'.dvd_iff_one_le_factorization (Nat.pos_of_ne_zero
      (Nat.mem_primeFactors.mp (hS hp1)).2.2).ne').mp (Nat.dvd_of_mem_primeFactors (hS hp1))
  dsimp only at heq
  have hdvd : p1 ∣ p2 ^ n.factorization p2 := heq ▸ dvd_pow_self p1 (by omega)
  exact (Nat.prime_dvd_prime_iff_eq hp1' hp2').mp (hp1'.dvd_of_dvd_pow hdvd)

/-- Subbarao–Warren `v₂(n) ≠ 4` theorem: no unitary perfect number has `padicValNat 2 n = 4`. -/
theorem no_unitary_perfect_v2_eq_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    padicValNat 2 n ≠ 4 := by
  intro ha4
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := hn.2
  have ha1 : 1 ≤ padicValNat 2 n := by omega
  have hfac2 : n.factorization 2 = 4 := by
    rw [Nat.factorization_def n Nat.prime_two, ha4]
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha1, hpos.ne'⟩
  have h17dvd : 17 ∣ n := by
    have h1 := (two_pow_add_one_dvd_odd_part hn ha1).trans
      (Nat.div_dvd_of_dvd (pow_padicValNat_dvd (p := 2) (n := n)))
    rw [ha4] at h1
    exact h1
  have h17prime : Nat.Prime 17 := by decide
  have h17mem_pf : 17 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨h17prime, h17dvd, hpos.ne'⟩
  let S := n.primeFactors.erase 2
  have h17S : 17 ∈ S := Finset.mem_erase.mpr ⟨by omega, h17mem_pf⟩
  let S' := S.erase 17
  have hS'_sub : S' ⊆ n.primeFactors :=
    (Finset.erase_subset 17 S).trans (Finset.erase_subset 2 n.primeFactors)
  have hbal := prod_eq_two_mul hn
  have hself := prod_primeFactors_pow_self hpos.ne'
  rw [← Finset.mul_prod_erase _ _ h2mem] at hbal hself
  change (1 + 2 ^ n.factorization 2) * ∏ p ∈ S, (1 + p ^ n.factorization p) = 2 * n at hbal
  change 2 ^ n.factorization 2 * ∏ p ∈ S, p ^ n.factorization p = n at hself
  rw [← Finset.mul_prod_erase _ _ h17S] at hbal hself
  change (1 + 2 ^ n.factorization 2) * ((1 + 17 ^ n.factorization 17) *
      ∏ p ∈ S', (1 + p ^ n.factorization p)) = 2 * n at hbal
  change 2 ^ n.factorization 2 * (17 ^ n.factorization 17 *
      ∏ p ∈ S', p ^ n.factorization p) = n at hself
  rw [hfac2] at hbal hself
  have he17 : 1 ≤ n.factorization 17 :=
    (h17prime.dvd_iff_one_le_factorization hpos.ne').mp h17dvd
  have h17pow_ge : 17 ≤ 17 ^ n.factorization 17 :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) he17)
  have h17_ineq : (1 + 2 ^ 4) * (1 + 17 ^ n.factorization 17) ≤ 18 * 17 ^ n.factorization 17 := by
    have : 1 + 2 ^ 4 = 17 := by norm_num
    rw [this]
    nlinarith
  have hnat_ineq : 16 * ∏ p ∈ S', p ^ n.factorization p ≤
      9 * ∏ p ∈ S', (1 + p ^ n.factorization p) := by
    have hmul : 32 * 17 ^ n.factorization 17 * ∏ p ∈ S', p ^ n.factorization p ≤
        18 * 17 ^ n.factorization 17 * ∏ p ∈ S', (1 + p ^ n.factorization p) := by
      have hL : 32 * 17 ^ n.factorization 17 * ∏ p ∈ S', p ^ n.factorization p = 2 * n := by
        conv_rhs => rw [← hself]
        ring
      rw [hL, ← hbal]
      have hR : (1 + 2 ^ 4) * ((1 + 17 ^ n.factorization 17) *
          ∏ p ∈ S', (1 + p ^ n.factorization p)) =
          ((1 + 2 ^ 4) * (1 + 17 ^ n.factorization 17)) *
            ∏ p ∈ S', (1 + p ^ n.factorization p) := by ring
      rw [hR]
      exact Nat.mul_le_mul_right _ h17_ineq
    have hpos17 : 0 < 2 * 17 ^ n.factorization 17 := by positivity
    have hmul' : (2 * 17 ^ n.factorization 17) * (16 * ∏ p ∈ S', p ^ n.factorization p) ≤
        (2 * 17 ^ n.factorization 17) * (9 * ∏ p ∈ S', (1 + p ^ n.factorization p)) := by
      linarith
    exact Nat.le_of_mul_le_mul_left hmul' hpos17
  have hden_pos : (0 : ℚ) < ∏ p ∈ S', (p ^ n.factorization p : ℚ) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp' := Nat.prime_of_mem_primeFactors (hS'_sub hp)
    exact_mod_cast pow_pos hp'.pos _
  have hrat_lb : (16 : ℚ) / 9 ≤
      ∏ p ∈ S', ((1 + (p ^ n.factorization p : ℚ)) / (p ^ n.factorization p : ℚ)) := by
    rw [Finset.prod_div_distrib]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 9) hden_pos]
    have hq : (16 : ℚ) * (∏ p ∈ S', (p ^ n.factorization p : ℕ) : ℕ) ≤
        9 * (∏ p ∈ S', (1 + p ^ n.factorization p : ℕ) : ℕ) := by
      exact_mod_cast hnat_ineq
    push_cast at hq
    linarith
  have hv2_S := sum_padicValNat_two_eq hn ha1
  rw [ha4] at hv2_S
  change ∑ p ∈ S, padicValNat 2 (1 + p ^ n.factorization p) = 4 + 1 at hv2_S
  rw [← Finset.add_sum_erase _ _ h17S] at hv2_S
  change padicValNat 2 (1 + 17 ^ n.factorization 17) +
      ∑ p ∈ S', padicValNat 2 (1 + p ^ n.factorization p) = 4 + 1 at hv2_S
  have hv17 : 1 ≤ padicValNat 2 (1 + 17 ^ n.factorization 17) :=
    one_le_padicValNat_two_of_odd_prime h17prime (by omega)
  have hv2_S' : ∑ p ∈ S', padicValNat 2 (1 + p ^ n.factorization p) ≤ 4 := by omega
  have hS'_card : S'.card ≤ 4 := by
    have hle : S'.card ≤ ∑ p ∈ S', padicValNat 2 (1 + p ^ n.factorization p) := by
      calc S'.card = ∑ _p ∈ S', 1 := by simp
        _ ≤ ∑ p ∈ S', padicValNat 2 (1 + p ^ n.factorization p) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpS := (Finset.mem_erase.mp hp).2
            obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hpS
            exact one_le_padicValNat_two_of_odd_prime (Nat.prime_of_mem_primeFactors hpm) hp2
    omega
  by_cases h3 : 3 ∈ S' ∧ n.factorization 3 = 1
  · obtain ⟨h3S', h3e⟩ := h3
    let S'' := S'.erase 3
    have hS''_sub : S'' ⊆ n.primeFactors := (Finset.erase_subset 3 S').trans hS'_sub
    rw [← Finset.mul_prod_erase _ _ h3S'] at hrat_lb
    have h3fac : ((1 + ((3 : ℕ) : ℚ) ^ n.factorization 3) / ((3 : ℕ) : ℚ) ^ n.factorization 3) = 4 / 3 := by
      rw [h3e]; norm_num
    rw [h3fac] at hrat_lb
    have hrat_lb2 : (4 : ℚ) / 3 ≤
        ∏ p ∈ S'', ((1 + (p ^ n.factorization p : ℚ)) / (p ^ n.factorization p : ℚ)) := by
      dsimp only [S'']
      linarith
    rw [← Finset.add_sum_erase _ _ h3S'] at hv2_S'
    have hv3 : padicValNat 2 (1 + 3 ^ n.factorization 3) = 2 := by
      rw [h3e]
      have h4eq : 1 + 3 ^ 1 = 2 ^ 2 := by norm_num
      rw [h4eq, padicValNat.prime_pow]
    have hv2_S'' : ∑ p ∈ S'', padicValNat 2 (1 + p ^ n.factorization p) ≤ 2 := by
      change padicValNat 2 (1 + 3 ^ n.factorization 3) +
        ∑ p ∈ S'', padicValNat 2 (1 + p ^ n.factorization p) ≤ 4 at hv2_S'
      omega
    have hS''_v1 : ∀ p ∈ S'', 1 ≤ padicValNat 2 (1 + p ^ n.factorization p) := by
      intro p hp
      have hpS := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
      obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hpS
      exact one_le_padicValNat_two_of_odd_prime (Nat.prime_of_mem_primeFactors hpm) hp2
    have hS''_card : S''.card ≤ 2 := by
      have hle : S''.card ≤ ∑ p ∈ S'', padicValNat 2 (1 + p ^ n.factorization p) := by
        calc S''.card = ∑ _p ∈ S'', 1 := by simp
          _ ≤ ∑ p ∈ S'', padicValNat 2 (1 + p ^ n.factorization p) := Finset.sum_le_sum hS''_v1
      omega
    by_cases hc1 : S''.card ≤ 1
    · have hprod_ub :
          ∏ p ∈ S'', ((1 + (p ^ n.factorization p : ℚ)) / (p ^ n.factorization p : ℚ)) ≤
            (6 / 5 : ℚ) ^ S''.card := by
        calc ∏ p ∈ S'', ((1 + (p ^ n.factorization p : ℚ)) / (p ^ n.factorization p : ℚ))
            ≤ ∏ _p ∈ S'', (6 / 5 : ℚ) := by
              refine Finset.prod_le_prod (fun p _ => by positivity) (fun p hp => ?_)
              have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
              have hp2 : p ≠ 2 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).1
              have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hS''_sub hp)
              have hp5 : 5 ≤ p := by
                have := hpp.two_le
                have h4 : p ≠ 4 := fun h => by rw [h] at hpp; norm_num at hpp
                omega
              have he1 : 1 ≤ n.factorization p :=
                (hpp.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors (hS''_sub hp))
              have hq5 : (5 : ℚ) ≤ (p ^ n.factorization p : ℚ) := by
                have hle : 5 ≤ p ^ n.factorization p :=
                  le_trans hp5 (Nat.le_self_pow (by omega) p)
                exact_mod_cast hle
              rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℚ) < 5)]
              linarith
          _ = (6 / 5 : ℚ) ^ S''.card := by rw [Finset.prod_const]
      have hpow_le : (6 / 5 : ℚ) ^ S''.card ≤ (6 / 5 : ℚ) ^ 1 :=
        pow_le_pow_right₀ (by norm_num) hc1
      linarith
    · have hc2 : S''.card = 2 := by omega
      have hall_v1 : ∀ p ∈ S'', padicValNat 2 (1 + p ^ n.factorization p) = 1 := by
        intro p hp
        have hsplit := Finset.add_sum_erase S'' (fun x => padicValNat 2 (1 + x ^ n.factorization x)) hp
        have hrest : (S''.erase p).card ≤
            ∑ x ∈ S''.erase p, padicValNat 2 (1 + x ^ n.factorization x) := by
          calc (S''.erase p).card = ∑ _x ∈ S''.erase p, 1 := by simp
            _ ≤ ∑ x ∈ S''.erase p, padicValNat 2 (1 + x ^ n.factorization x) :=
                Finset.sum_le_sum fun x hx => hS''_v1 x (Finset.mem_of_mem_erase hx)
        have her : (S''.erase p).card = 1 := by rw [Finset.card_erase_of_mem hp, hc2]
        have hv_ge := hS''_v1 p hp
        omega
      let Q'' := S''.image (fun p => p ^ n.factorization p)
      have hQ''_card : Q''.card = 2 := by
        rw [Finset.card_image_of_injOn (prime_pow_injOn hS''_sub), hc2]
      have hprod_eq :
          ∏ p ∈ S'', ((1 + (p ^ n.factorization p : ℚ)) / (p ^ n.factorization p : ℚ)) =
            ∏ q ∈ Q'', ((1 + (q : ℚ)) / (q : ℚ)) := by
        rw [Finset.prod_image (prime_pow_injOn hS''_sub)]
        simp only [Nat.cast_pow]
      rw [hprod_eq] at hrat_lb2
      let g : ℕ → ℚ := fun q => if q = 5 then 39 / 35 else 1
      have hQ''_le : ∏ q ∈ Q'', ((1 + (q : ℚ)) / (q : ℚ)) ≤
          ∏ q ∈ Q'', ((14 / 13 : ℚ) * g q) := by
        refine Finset.prod_le_prod (fun q _ => by positivity) (fun q hq => ?_)
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
        have hp2 : p ≠ 2 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).1
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hS''_sub hp)
        have he1 : 1 ≤ n.factorization p :=
          (hpp.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors (hS''_sub hp))
        have hq5 : 5 ≤ p ^ n.factorization p := by
          have h4 : p ≠ 4 := fun h => by rw [h] at hpp; norm_num at hpp
          have hp5 : 5 ≤ p := by have := hpp.two_le; omega
          exact le_trans hp5 (Nat.le_self_pow (by omega) p)
        have hq_odd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
        have hnot4 : ¬ 4 ∣ 1 + p ^ n.factorization p := by
          intro h4
          have h2le : 2 ≤ padicValNat 2 (1 + p ^ n.factorization p) :=
            (padicValNat_dvd_iff_le (by positivity)).mp (by simpa using h4)
          have := hall_v1 p hp
          omega
        have hmod4 : p ^ n.factorization p % 4 = 1 := by
          obtain ⟨k, hk⟩ := hq_odd
          omega
        have hne9 : p ^ n.factorization p ≠ 9 := by
          intro h9
          have h3dvd : p ∣ 3 ^ 2 := by
            have : p ∣ 9 := h9 ▸ dvd_pow_self p (by omega)
            simpa using this
          have h3eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp (hpp.dvd_of_dvd_pow h3dvd)
          exact hp3 h3eq
        by_cases h5 : p ^ n.factorization p = 5
        · dsimp only [g]; rw [h5]; norm_num
        · have h13 : (13 : ℚ) ≤ ((p ^ n.factorization p : ℕ) : ℚ) := by
            have h13n : 13 ≤ p ^ n.factorization p := by omega
            exact_mod_cast h13n
          dsimp only [g]
          rw [if_neg h5, mul_one, div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℚ) < 13)]
          linarith
      have hg_le : ∏ q ∈ Q'', g q ≤ 39 / 35 := by
        have heq_inter : ∏ q ∈ Q'', g q = ∏ q ∈ Q'' ∩ {5}, g q := by
          symm
          refine Finset.prod_subset Finset.inter_subset_left fun q hq hnot => ?_
          have hne5 : q ≠ 5 := fun h => hnot (Finset.mem_inter.mpr ⟨hq, by simp [h]⟩)
          simp [g, hne5]
        rw [heq_inter]
        by_cases h5m : 5 ∈ Q''
        · have hs : Q'' ∩ {5} = {5} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ h5m, h⟩⟩
          rw [hs]; simp [g]
        · have hs : Q'' ∩ {5} = ∅ := by
            ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨hx, rfl⟩; exact h5m hx
          rw [hs]; norm_num
      rw [Finset.prod_mul_distrib, Finset.prod_const, hQ''_card] at hQ''_le
      have hcomb : (4 : ℚ) / 3 ≤ (14 / 13 : ℚ) ^ 2 * (39 / 35) := by
        have h1 := hrat_lb2.trans hQ''_le
        have h2 : (14 / 13 : ℚ) ^ 2 * ∏ q ∈ Q'', g q ≤ (14 / 13 : ℚ) ^ 2 * (39 / 35) :=
          mul_le_mul_of_nonneg_left hg_le (by positivity)
        exact h1.trans h2
      norm_num at hcomb
  · let Q := S'.image (fun p => p ^ n.factorization p)
    have hQ_card : Q.card ≤ 4 := by
      rw [Finset.card_image_of_injOn (prime_pow_injOn hS'_sub)]
      exact hS'_card
    have hprod_eq :
        ∏ p ∈ S', ((1 + (p ^ n.factorization p : ℚ)) / (p ^ n.factorization p : ℚ)) =
          ∏ q ∈ Q, ((1 + (q : ℚ)) / (q : ℚ)) := by
      rw [Finset.prod_image (prime_pow_injOn hS'_sub)]
      simp only [Nat.cast_pow]
    rw [hprod_eq] at hrat_lb
    let g : ℕ → ℚ := fun q => if q = 5 then 27 / 25 else if q = 7 then 36 / 35 else 1
    have hQ_le : ∏ q ∈ Q, ((1 + (q : ℚ)) / (q : ℚ)) ≤
        ∏ q ∈ Q, ((10 / 9 : ℚ) * g q) := by
      refine Finset.prod_le_prod (fun q _ => by positivity) (fun q hq => ?_)
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      have hp2 : p ≠ 2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hS'_sub hp)
      have he1 : 1 ≤ n.factorization p :=
        (hpp.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors (hS'_sub hp))
      have hq_odd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
      have hq5 : 5 ≤ p ^ n.factorization p := by
        by_cases hp3 : p = 3
        · subst hp3
          have he2 : 2 ≤ n.factorization 3 := by
            have hne1 : n.factorization 3 ≠ 1 := fun h => h3 ⟨hp, h⟩
            omega
          have : 3 ^ 2 ≤ 3 ^ n.factorization 3 := Nat.pow_le_pow_right (by omega) he2
          omega
        · have h4 : p ≠ 4 := fun h => by rw [h] at hpp; norm_num at hpp
          have hp5 : 5 ≤ p := by have := hpp.two_le; omega
          exact le_trans hp5 (Nat.le_self_pow (by omega) p)
      by_cases h5 : p ^ n.factorization p = 5
      · dsimp only [g]; rw [h5]; norm_num
      · by_cases h7 : p ^ n.factorization p = 7
        · dsimp only [g]; rw [h7]; norm_num
        · have h9 : (9 : ℚ) ≤ ((p ^ n.factorization p : ℕ) : ℚ) := by
            obtain ⟨k, hk⟩ := hq_odd
            have h9n : 9 ≤ p ^ n.factorization p := by omega
            exact_mod_cast h9n
          dsimp only [g]
          rw [if_neg h5, if_neg h7, mul_one,
            div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℚ) < 9)]
          linarith
    have hg_le : ∏ q ∈ Q, g q ≤ (27 / 25 : ℚ) * (36 / 35) := by
      have heq_inter : ∏ q ∈ Q, g q = ∏ q ∈ Q ∩ {5, 7}, g q := by
        symm
        refine Finset.prod_subset Finset.inter_subset_left fun q hq hnot => ?_
        have hne5 : q ≠ 5 := fun h => hnot (Finset.mem_inter.mpr ⟨hq, by simp [h]⟩)
        have hne7 : q ≠ 7 := fun h => hnot (Finset.mem_inter.mpr ⟨hq, by simp [h]⟩)
        simp [g, hne5, hne7]
      rw [heq_inter]
      by_cases h5m : 5 ∈ Q <;> by_cases h7m : 7 ∈ Q
      · have hs : Q ∩ {5, 7} = {5, 7} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
        rw [hs, Finset.prod_pair (by omega)]; simp [g]
      · have hs : Q ∩ {5, 7} = {5} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, rfl | rfl⟩
            · rfl
            · exact absurd hx h7m
          · rintro rfl; exact ⟨h5m, Or.inl rfl⟩
        rw [hs]; norm_num [g]
      · have hs : Q ∩ {5, 7} = {7} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, rfl | rfl⟩
            · exact absurd hx h5m
            · rfl
          · rintro rfl; exact ⟨h7m, Or.inr rfl⟩
        rw [hs]; norm_num [g]
      · have hs : Q ∩ {5, 7} = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false]
          rintro ⟨hx, rfl | rfl⟩ <;> contradiction
        rw [hs]; norm_num
    rw [Finset.prod_mul_distrib, Finset.prod_const] at hQ_le
    have hpow_le : (10 / 9 : ℚ) ^ Q.card ≤ (10 / 9 : ℚ) ^ 4 :=
      pow_le_pow_right₀ (by norm_num) hQ_card
    have hcomb : (16 : ℚ) / 9 ≤ (10 / 9 : ℚ) ^ 4 * ((27 / 25) * (36 / 35)) := by
      have h1 := hrat_lb.trans hQ_le
      have h2 : (10 / 9 : ℚ) ^ Q.card * ∏ q ∈ Q, g q ≤
          (10 / 9 : ℚ) ^ 4 * ((27 / 25) * (36 / 35)) :=
        mul_le_mul hpow_le hg_le (Finset.prod_nonneg fun q _ => by dsimp only [g]; split_ifs <;> norm_num)
          (by positivity)
      exact h1.trans h2
    norm_num at hcomb

lemma two_pow_even_mod_three (m : ℕ) : 2 ^ (2 * m) % 3 = 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by ring
    rw [this, Nat.mul_mod, ih]

/-- For odd `v₂(n)`, `3 ∣ 2 ^ v₂(n) + 1 ∣ n / 2 ^ v₂(n)`. -/
theorem odd_v2_three_dvd_odd_part {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) (hodd : Odd (padicValNat 2 n)) :
    3 ∣ n / 2 ^ padicValNat 2 n := by
  obtain ⟨m, hm⟩ := hodd
  have h3dvd : 3 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [hm, pow_succ', Nat.dvd_iff_mod_eq_zero]
    have h1 := two_pow_even_mod_three m
    omega
  exact h3dvd.trans (two_pow_add_one_dvd_odd_part hn ha1)

lemma exists_prime_mod_three_two {m : ℕ} (hm : m % 3 = 2) :
    ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ r % 3 = 2 := by
  have hm0 : m ≠ 0 := by omega
  by_contra hno
  push Not at hno
  have hprod_mod : (∏ p ∈ m.primeFactors, p ^ m.factorization p) % 3 = 1 := by
    have hall : ∀ p ∈ m.primeFactors, (p ^ m.factorization p) % 3 = 1 := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hp3 : p % 3 ≠ 0 := fun h0 => by
        have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        have h3m : 3 ∣ m := h3p.trans hpd
        omega
      have hp2 : p % 3 ≠ 2 := hno p hpp hpd
      have hp1 : p % 3 = 1 := by omega
      rw [Nat.pow_mod, hp1, one_pow]
      norm_num
    have hfin : ∀ s : Finset ℕ, (∀ p ∈ s, (p ^ m.factorization p) % 3 = 1) →
        (∏ p ∈ s, p ^ m.factorization p) % 3 = 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; norm_num
      | @insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha, Nat.mul_mod, hs a (Finset.mem_insert_self a s),
          ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))]
    exact hfin m.primeFactors hall
  rw [prod_primeFactors_pow_self hm0] at hprod_mod
  omega

/-- For even `v₂(n) ≥ 1`, `2 ^ v₂(n) + 1 ≡ 2 (mod 3)` forces an odd prime `r ∈ n.primeFactors.erase 2`
with `r % 3 = 2` and `r ∣ 2 ^ v₂(n) + 1`. -/
theorem even_v2_mod_three_two_witness {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) (heven : Even (padicValNat 2 n)) :
    ∃ r ∈ n.primeFactors.erase 2, r % 3 = 2 ∧ r ∣ 2 ^ padicValNat 2 n + 1 := by
  obtain ⟨m, hm⟩ := heven
  have hmod : (2 ^ padicValNat 2 n + 1) % 3 = 2 := by
    have : padicValNat 2 n = 2 * m := by omega
    rw [this, Nat.add_mod, two_pow_even_mod_three m]
  obtain ⟨r, hrp, hrdvd, hrmod⟩ := exists_prime_mod_three_two hmod
  have hr2 : r ≠ 2 := by
    intro h2
    subst h2
    have h2pow : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    have := (Nat.dvd_add_right h2pow).mp hrdvd
    norm_num at this
  have hrn : r ∣ n :=
    hrdvd.trans ((two_pow_add_one_dvd_odd_part hn ha1).trans (Nat.div_dvd_of_dvd pow_padicValNat_dvd))
  exact ⟨r, Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hrp, hrn, hn.2.ne'⟩⟩, hrmod, hrdvd⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R8.H2 := by
  intro hno5 hodd_fin heven_fin
  refine (hodd_fin.union heven_fin).subset ?_
  rintro n ⟨hn, h4⟩
  have hne4 : padicValNat 2 n ≠ 4 := no_unitary_perfect_v2_eq_four hn
  have hne5 : padicValNat 2 n ≠ 5 := hno5 n hn
  have h6 : 6 ≤ padicValNat 2 n := by omega
  have ha1 : 1 ≤ padicValNat 2 n := by omega
  have hseed := two_pow_add_one_dvd_odd_part hn ha1
  have hcard := card_odd_primeFactors_le hn ha1
  have hbal := sum_padicValNat_two_eq hn ha1
  rcases Nat.even_or_odd (padicValNat 2 n) with hev | hodd
  · right
    exact ⟨hn, h6, hev, hseed, hcard, hbal, even_v2_mod_three_two_witness hn ha1 hev⟩
  · left
    have h7 : 7 ≤ padicValNat 2 n := by
      obtain ⟨k, hk⟩ := hodd
      omega
    exact ⟨hn, h7, hodd, odd_v2_three_dvd_odd_part hn ha1 hodd, hseed, hcard, hbal⟩

end OMA.R_Erdos1052_erdos_1052_R8_H2_R1
