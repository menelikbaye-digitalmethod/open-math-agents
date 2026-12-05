import FormalConjectures.ErdosProblems.«1052»

-- Reduction Erdos1052.erdos_1052.R12 of Erdős Problem 1052
-- Credit: @TheBarLab

/-!
# Erdős 1052: Global Unconditional Frei `v₂(n) ≥ 52` / `ω(n) ≥ 54` Theorem, Subbarao–Warren `v₂(n) ∉ {0, 4, 5}`, and Exact 3-Divisibility Dichotomy (`R12`)

We prove unconditionally from first principles at depth 0:

1. **Parity and exact 2-adic structure (`one_le_padicValNat_two`, `prod_eq_two_mul`,
   `sum_padicValNat_two_eq`, `card_odd_primeFactors_le`, `two_pow_add_one_dvd_odd_part`)**:
   Every unitary perfect number `n` is even (`1 ≤ padicValNat 2 n`), satisfies
   `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`,
   `∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) = padicValNat 2 n + 1`,
   `(n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1`, and
   `2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n`.
2. **Global unconditional Frei (1978) 3-coprime theorem (`frei_global_fiftytwo_of_not_three_dvd`)**:
   For **every** unitary perfect number `n` with `¬ 3 ∣ n`:
   - `Even (padicValNat 2 n)` and every odd prime power `q^e ∥ n` satisfies `7 ≤ q^e`,
     `q^e % 6 = 1`, and `q^e ≠ 55` (`55 = 5 * 11` is not a prime power).
   - Stage-1 sixth-power telescoping (`((x + 1)/x)^6 ≤ (x + 3)/(x - 3)` starting from `2 ≤ v₂(n)`,
     i.e., `(1 + 2^a)/2^a ≤ 5/4`) forces `11 ≤ |O|` and `10 ≤ v₂(n)` (`1000 < 2^10 ≤ 2^a`).
   - Stage-2 telescoping stripping `i = 0, 1` (`7, 13`) and skipping the non-prime-power `55`
     forces `53 ≤ |O|`, i.e., **`54 ≤ n.primeFactors.card`** and **`52 ≤ padicValNat 2 n`**.
   In particular, every unitary perfect number with `padicValNat 2 n ≤ 51` is divisible by `3`.
3. **Unconditional Subbarao–Warren obstructions `v₂(n) ≠ 4` and `v₂(n) ≠ 5` and sharp `ω(n) ≥ 5`
   (`no_unitary_perfect_v2_eq_four`, `no_unitary_perfect_v2_eq_five`,
   `five_le_primeFactors_of_v2_ge_six`)**:
   Every unitary perfect number with `4 ≤ padicValNat 2 n` automatically satisfies
   `6 ≤ padicValNat 2 n` and `5 ≤ n.primeFactors.card`.

This splits `Erdos1052.erdos_1052` cleanly into three hypotheses:
- `H1`: Subbarao–Warren `v₂(n) ≤ 3` classification on `3 ∣ n` (`n ∈ {6, 60, 90}`);
- `H2`: Core `3 ∣ n` branch carrying sharp `6 ≤ padicValNat 2 n`, `5 ≤ n.primeFactors.card`,
  Fermat-seed divisibility, and exact 2-adic conservation;
- `H3`: Core `¬ 3 ∣ n` Frei branch carrying the unconditionally proved `52 ≤ padicValNat 2 n`,
  `Even (padicValNat 2 n)`, `54 ≤ n.primeFactors.card`, mod-6 rigidity, Fermat-seed divisibility,
  and exact 2-adic conservation.
-/

namespace OMA.R_Erdos1052_erdos_1052_R12

open scoped BigOperators
open Finset

/-- Subbarao–Warren `v₂(n) ≤ 3` classification on `3 ∣ n`: the only unitary perfect numbers with
`3 ∣ n` and `padicValNat 2 n ≤ 3` are `6`, `60`, and `90`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n → padicValNat 2 n ≤ 3 →
    n = 6 ∨ n = 60 ∨ n = 90

/-- Core `3 ∣ n` branch with the unconditionally proved sharp bounds `6 ≤ padicValNat 2 n` and
`5 ≤ n.primeFactors.card`, Fermat-seed divisibility, and exact 2-adic conservation. -/
def H2 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 3 ∣ n ∧ 6 ≤ padicValNat 2 n ∧
    5 ≤ n.primeFactors.card ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    ∑ q ∈ n.primeFactors.erase 2, padicValNat 2 (1 + q ^ n.factorization q) =
      padicValNat 2 n + 1}.Finite

/-- Core `¬ 3 ∣ n` Frei branch with the globally unconditionally proved thresholds
`52 ≤ padicValNat 2 n`, `Even (padicValNat 2 n)`, `54 ≤ n.primeFactors.card`, mod-6 rigidity on
every odd prime power, Fermat-seed divisibility, and exact 2-adic conservation. -/
def H3 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ ¬ 3 ∣ n ∧
    52 ≤ padicValNat 2 n ∧ Even (padicValNat 2 n) ∧ 54 ≤ n.primeFactors.card ∧
    (∀ q ∈ n.primeFactors.erase 2,
      7 ≤ q ^ n.factorization q ∧ q ^ n.factorization q % 6 = 1) ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    ∑ q ∈ n.primeFactors.erase 2, padicValNat 2 (1 + q ^ n.factorization q) =
      padicValNat 2 n + 1}.Finite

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


lemma prod_ratio_le_of_five_seven_thirteen {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q = 5 ∨ q = 7 ∨ 13 ≤ q) :
    ∏ q ∈ Q, ((1 + (q : ℚ)) / (q : ℚ)) ≤ (14 / 13 : ℚ) ^ Q.card * ((39 / 35) * (52 / 49)) := by
  let g : ℕ → ℚ := fun q => if q = 5 then 39 / 35 else if q = 7 then 52 / 49 else 1
  have h1 : ∏ q ∈ Q, ((1 + (q : ℚ)) / (q : ℚ)) ≤ ∏ q ∈ Q, ((14 / 13 : ℚ) * g q) := by
    refine Finset.prod_le_prod (fun q hq => by
      have hpos : (0 : ℚ) < (q : ℚ) := by
        rcases hQ q hq with rfl | rfl | h13 <;> positivity
      positivity) (fun q hq => ?_)
    rcases hQ q hq with rfl | rfl | h13
    · norm_num [g]
    · norm_num [g]
    · have hne5 : q ≠ 5 := by omega
      have hne7 : q ≠ 7 := by omega
      have h13q : (13 : ℚ) ≤ (q : ℚ) := by exact_mod_cast h13
      dsimp only [g]
      rw [if_neg hne5, if_neg hne7, mul_one,
        div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℚ) < 13)]
      linarith
  have hg_le : ∏ q ∈ Q, g q ≤ (39 / 35 : ℚ) * (52 / 49) := by
    have heq : ∏ q ∈ Q, g q = ∏ q ∈ Q ∩ {5, 7}, g q := by
      symm
      refine Finset.prod_subset Finset.inter_subset_left fun q hq hnot => ?_
      have hne5 : q ≠ 5 := fun h => hnot (Finset.mem_inter.mpr ⟨hq, by simp [h]⟩)
      have hne7 : q ≠ 7 := fun h => hnot (Finset.mem_inter.mpr ⟨hq, by simp [h]⟩)
      simp [g, hne5, hne7]
    rw [heq]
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
  rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hg_le (by positivity))

/-- Weighted product upper bound when every `q ∈ Q` satisfies `q = 5 ∨ 13 ≤ q`. -/
lemma prod_ratio_le_of_five_thirteen {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q = 5 ∨ 13 ≤ q) :
    ∏ q ∈ Q, ((1 + (q : ℚ)) / (q : ℚ)) ≤ (14 / 13 : ℚ) ^ Q.card * (39 / 35) := by
  let g : ℕ → ℚ := fun q => if q = 5 then 39 / 35 else 1
  have h1 : ∏ q ∈ Q, ((1 + (q : ℚ)) / (q : ℚ)) ≤ ∏ q ∈ Q, ((14 / 13 : ℚ) * g q) := by
    refine Finset.prod_le_prod (fun q hq => by
      have hpos : (0 : ℚ) < (q : ℚ) := by rcases hQ q hq with rfl | h13 <;> positivity
      positivity) (fun q hq => ?_)
    rcases hQ q hq with rfl | h13
    · norm_num [g]
    · have hne5 : q ≠ 5 := by omega
      have h13q : (13 : ℚ) ≤ (q : ℚ) := by exact_mod_cast h13
      dsimp only [g]
      rw [if_neg hne5, mul_one,
        div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℚ) < 13)]
      linarith
  have hg_le : ∏ q ∈ Q, g q ≤ 39 / 35 := by
    have heq : ∏ q ∈ Q, g q = ∏ q ∈ Q ∩ {5}, g q := by
      symm
      refine Finset.prod_subset Finset.inter_subset_left fun q hq hnot => ?_
      have hne5 : q ≠ 5 := fun h => hnot (Finset.mem_inter.mpr ⟨hq, by simp [h]⟩)
      simp [g, hne5]
    rw [heq]
    by_cases h5m : 5 ∈ Q
    · have hs : Q ∩ {5} = {5} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ h5m, h⟩⟩
      rw [hs]; simp [g]
    · have hs : Q ∩ {5} = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨hx, rfl⟩; exact h5m hx
      rw [hs]; norm_num
  rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hg_le (by positivity))

/-- Subbarao–Warren `v₂(n) ≠ 5` theorem: no unitary perfect number has `padicValNat 2 n = 5`. -/
theorem no_unitary_perfect_v2_eq_five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    padicValNat 2 n ≠ 5 := by
  intro ha5
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := hn.2
  have ha1 : 1 ≤ padicValNat 2 n := by omega
  have hfac2 : n.factorization 2 = 5 := by rw [Nat.factorization_def n Nat.prime_two, ha5]
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha1, hpos.ne'⟩
  have h33dvd : 33 ∣ n := by
    have h1 := (two_pow_add_one_dvd_odd_part hn ha1).trans
      (Nat.div_dvd_of_dvd (pow_padicValNat_dvd (p := 2) (n := n)))
    rw [ha5] at h1
    exact h1
  have h3dvd : 3 ∣ n := (by decide : 3 ∣ 33).trans h33dvd
  have h11dvd : 11 ∣ n := (by decide : 11 ∣ 33).trans h33dvd
  have h3p : Nat.Prime 3 := Nat.prime_three
  have h11p : Nat.Prime 11 := by decide
  let S := n.primeFactors.erase 2
  have h3S : 3 ∈ S := Finset.mem_erase.mpr ⟨by omega, Nat.mem_primeFactors.mpr ⟨h3p, h3dvd, hpos.ne'⟩⟩
  let S' := S.erase 3
  have h11S' : 11 ∈ S' := Finset.mem_erase.mpr ⟨by omega,
    Finset.mem_erase.mpr ⟨by omega, Nat.mem_primeFactors.mpr ⟨h11p, h11dvd, hpos.ne'⟩⟩⟩
  let S'' := S'.erase 11
  have hS''_sub : S'' ⊆ n.primeFactors :=
    (Finset.erase_subset 11 S').trans ((Finset.erase_subset 3 S).trans (Finset.erase_subset 2 _))
  -- Exact rational product equation over S''
  have hprod_rat :
      ((1 + ((3 ^ n.factorization 3 : ℕ) : ℚ)) / ((3 ^ n.factorization 3 : ℕ) : ℚ)) *
      ((1 + ((11 ^ n.factorization 11 : ℕ) : ℚ)) / ((11 ^ n.factorization 11 : ℕ) : ℚ)) *
      ∏ p ∈ S'', ((1 + ((p ^ n.factorization p : ℕ) : ℚ)) / ((p ^ n.factorization p : ℕ) : ℚ)) =
      64 / 33 := by
    have hbal := prod_eq_two_mul hn
    have hself := prod_primeFactors_pow_self hpos.ne'
    have hbal_q : (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) = 2 * (n : ℚ) := by
      exact_mod_cast hbal
    have hself_q : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = (n : ℚ) := by
      exact_mod_cast hself
    have hfull : ∏ p ∈ n.primeFactors,
        (((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)) = 2 := by
      rw [Finset.prod_div_distrib, hbal_q, hself_q]
      have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
      field_simp [hn0]
    rw [← Finset.mul_prod_erase _ _ h2mem] at hfull
    change (((1 + 2 ^ n.factorization 2 : ℕ) : ℚ) / ((2 ^ n.factorization 2 : ℕ) : ℚ)) *
      ∏ p ∈ S, (((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)) = 2 at hfull
    rw [← Finset.mul_prod_erase _ _ h3S] at hfull
    change (((1 + 2 ^ n.factorization 2 : ℕ) : ℚ) / ((2 ^ n.factorization 2 : ℕ) : ℚ)) *
      ((((1 + 3 ^ n.factorization 3 : ℕ) : ℚ) / ((3 ^ n.factorization 3 : ℕ) : ℚ)) *
      ∏ p ∈ S', (((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ))) = 2 at hfull
    rw [← Finset.mul_prod_erase _ _ h11S'] at hfull
    change (((1 + 2 ^ n.factorization 2 : ℕ) : ℚ) / ((2 ^ n.factorization 2 : ℕ) : ℚ)) *
      ((((1 + 3 ^ n.factorization 3 : ℕ) : ℚ) / ((3 ^ n.factorization 3 : ℕ) : ℚ)) *
      ((((1 + 11 ^ n.factorization 11 : ℕ) : ℚ) / ((11 ^ n.factorization 11 : ℕ) : ℚ)) *
      ∏ p ∈ S'', (((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)))) = 2 at hfull
    rw [hfac2] at hfull
    push_cast at hfull ⊢
    linarith
  -- Exact 2-adic budget over S''
  have hv2_eq :
      padicValNat 2 (1 + 3 ^ n.factorization 3) +
      padicValNat 2 (1 + 11 ^ n.factorization 11) +
      ∑ p ∈ S'', padicValNat 2 (1 + p ^ n.factorization p) = 6 := by
    have hsum := sum_padicValNat_two_eq hn ha1
    rw [ha5] at hsum
    change ∑ p ∈ S, padicValNat 2 (1 + p ^ n.factorization p) = 5 + 1 at hsum
    rw [← Finset.add_sum_erase _ _ h3S] at hsum
    change padicValNat 2 (1 + 3 ^ n.factorization 3) +
      ∑ p ∈ S', padicValNat 2 (1 + p ^ n.factorization p) = 5 + 1 at hsum
    rw [← Finset.add_sum_erase _ _ h11S'] at hsum
    change padicValNat 2 (1 + 3 ^ n.factorization 3) +
      (padicValNat 2 (1 + 11 ^ n.factorization 11) +
      ∑ p ∈ S'', padicValNat 2 (1 + p ^ n.factorization p)) = 5 + 1 at hsum
    omega
  have hS''_v1 : ∀ p ∈ S'', 1 ≤ padicValNat 2 (1 + p ^ n.factorization p) := by
    intro p hp
    have hpS := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
    obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hpS
    exact one_le_padicValNat_two_of_odd_prime (Nat.prime_of_mem_primeFactors hpm) hp2
  have hcard_le_sum : S''.card ≤ ∑ p ∈ S'', padicValNat 2 (1 + p ^ n.factorization p) := by
    calc S''.card = ∑ _p ∈ S'', 1 := by simp
      _ ≤ ∑ p ∈ S'', padicValNat 2 (1 + p ^ n.factorization p) := Finset.sum_le_sum hS''_v1
  let Q'' := S''.image (fun p => p ^ n.factorization p)
  have hQ''_card : Q''.card = S''.card := Finset.card_image_of_injOn (prime_pow_injOn hS''_sub)
  have hprod_Q'' :
      ∏ p ∈ S'', ((1 + ((p ^ n.factorization p : ℕ) : ℚ)) / ((p ^ n.factorization p : ℕ) : ℚ)) =
        ∏ q ∈ Q'', ((1 + (q : ℚ)) / (q : ℚ)) := by
    rw [Finset.prod_image (prime_pow_injOn hS''_sub)]
  rw [hprod_Q''] at hprod_rat
  have hQ''_prop : ∀ q ∈ Q'', q = 5 ∨ q = 7 ∨ 13 ≤ q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hp11 : p ≠ 11 := (Finset.mem_erase.mp hp).1
    have hp3 : p ≠ 3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).1
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hS''_sub hp)
    have he1 : 1 ≤ n.factorization p :=
      (hpp.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors (hS''_sub hp))
    have hq_odd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
    have hq5 : 5 ≤ p ^ n.factorization p := by
      have h4 : p ≠ 4 := fun h => by rw [h] at hpp; norm_num at hpp
      have hp5 : 5 ≤ p := by have := hpp.two_le; omega
      exact le_trans hp5 (Nat.le_self_pow (by omega) p)
    have hne9 : p ^ n.factorization p ≠ 9 := by
      intro h9
      have h3d : p ∣ 3 ^ 2 := by simpa [h9] using dvd_pow_self p (by omega : n.factorization p ≠ 0)
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hpp h3p).mp (hpp.dvd_of_dvd_pow h3d))
    have hne11 : p ^ n.factorization p ≠ 11 := by
      intro h11
      have h11d : p ∣ 11 := h11 ▸ dvd_pow_self p (by omega)
      exact hp11 ((Nat.prime_dvd_prime_iff_eq hpp h11p).mp h11d)
    obtain ⟨k, hk⟩ := hq_odd
    omega
  have hv3_ge1 : 1 ≤ padicValNat 2 (1 + 3 ^ n.factorization 3) :=
    one_le_padicValNat_two_of_odd_prime h3p (by omega)
  have hv11_ge1 : 1 ≤ padicValNat 2 (1 + 11 ^ n.factorization 11) :=
    one_le_padicValNat_two_of_odd_prime h11p (by omega)
  have he3_ge1 : 1 ≤ n.factorization 3 := (h3p.dvd_iff_one_le_factorization hpos.ne').mp h3dvd
  have he11_ge1 : 1 ≤ n.factorization 11 := (h11p.dvd_iff_one_le_factorization hpos.ne').mp h11dvd
  have hQ''_pos : (0 : ℚ) < ∏ q ∈ Q'', ((1 + (q : ℚ)) / (q : ℚ)) := by
    refine Finset.prod_pos fun q hq => ?_
    have hqpos : (0 : ℚ) < (q : ℚ) := by rcases hQ''_prop q hq with rfl | rfl | h13 <;> positivity
    positivity
  have h3_le_10_9 : 2 ≤ n.factorization 3 →
      ((1 + ((3 ^ n.factorization 3 : ℕ) : ℚ)) / ((3 ^ n.factorization 3 : ℕ) : ℚ)) ≤ 10 / 9 := by
    intro h2
    have h9 : (9 : ℚ) ≤ ((3 ^ n.factorization 3 : ℕ) : ℚ) := by
      have : 9 ≤ 3 ^ n.factorization 3 := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) h2)
      exact_mod_cast this
    rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℚ) < 9)]
    linarith
  have h11_le_122 : 2 ≤ n.factorization 11 →
      ((1 + ((11 ^ n.factorization 11 : ℕ) : ℚ)) / ((11 ^ n.factorization 11 : ℕ) : ℚ)) ≤ 122 / 121 := by
    intro h2
    have h121 : (121 : ℚ) ≤ ((11 ^ n.factorization 11 : ℕ) : ℚ) := by
      have : 121 ≤ 11 ^ n.factorization 11 := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) h2)
      exact_mod_cast this
    rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℚ) < 121)]
    linarith
  have hv3_eq2 : n.factorization 3 = 1 → padicValNat 2 (1 + 3 ^ n.factorization 3) = 2 := by
    intro h1; rw [h1]
    have h4 : 1 + 3 ^ 1 = 2 ^ 2 := by norm_num
    rw [h4, padicValNat.prime_pow]
  have hv11_eq2 : n.factorization 11 = 1 → padicValNat 2 (1 + 11 ^ n.factorization 11) = 2 := by
    intro h1; rw [h1]
    have h12 : 1 + 11 ^ 1 = 2 ^ 2 * 3 := by norm_num
    rw [h12, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by decide)]
  by_cases h3_1 : n.factorization 3 = 1 <;> by_cases h11_1 : n.factorization 11 = 1
  · -- Case (e3 = 1, e11 = 1)
    have hv3 := hv3_eq2 h3_1
    have hv11 := hv11_eq2 h11_1
    have hsum2 : ∑ p ∈ S'', padicValNat 2 (1 + p ^ n.factorization p) ≤ 2 := by omega
    have hcard2 : S''.card ≤ 2 := by omega
    rw [h3_1, h11_1] at hprod_rat
    have hlb : (4 : ℚ) / 3 ≤ ∏ q ∈ Q'', ((1 + (q : ℚ)) / (q : ℚ)) := by
      have h3eq : ((1 + ((3 ^ 1 : ℕ) : ℚ)) / ((3 ^ 1 : ℕ) : ℚ)) = 4 / 3 := by norm_num
      have h11eq : ((1 + ((11 ^ 1 : ℕ) : ℚ)) / ((11 ^ 1 : ℕ) : ℚ)) = 12 / 11 := by norm_num
      rw [h3eq, h11eq] at hprod_rat
      linarith
    by_cases hc1 : S''.card ≤ 1
    · have hub : ∏ q ∈ Q'', ((1 + (q : ℚ)) / (q : ℚ)) ≤ (6 / 5 : ℚ) ^ Q''.card := by
        calc ∏ q ∈ Q'', ((1 + (q : ℚ)) / (q : ℚ))
            ≤ ∏ _q ∈ Q'', (6 / 5 : ℚ) := by
              refine Finset.prod_le_prod (fun q hq => by
                have hqpos : (0 : ℚ) < (q : ℚ) := by rcases hQ''_prop q hq with rfl | rfl | h13 <;> positivity
                positivity) (fun q hq => ?_)
              have hq5 : (5 : ℚ) ≤ (q : ℚ) := by
                rcases hQ''_prop q hq with rfl | rfl | h13
                · norm_num
                · norm_num
                · exact_mod_cast (by omega : 5 ≤ q)
              rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℚ) < 5)]
              linarith
          _ = (6 / 5 : ℚ) ^ Q''.card := by rw [Finset.prod_const]
      have hpow : (6 / 5 : ℚ) ^ Q''.card ≤ (6 / 5 : ℚ) ^ 1 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    · have hc2 : S''.card = 2 := by omega
      have hall_v1 : ∀ p ∈ S'', padicValNat 2 (1 + p ^ n.factorization p) = 1 := by
        intro p hp
        have hsp := Finset.add_sum_erase S'' (fun x => padicValNat 2 (1 + x ^ n.factorization x)) hp
        have hrest : (S''.erase p).card ≤ ∑ x ∈ S''.erase p, padicValNat 2 (1 + x ^ n.factorization x) := by
          calc (S''.erase p).card = ∑ _x ∈ S''.erase p, 1 := by simp
            _ ≤ _ := Finset.sum_le_sum fun x hx => hS''_v1 x (Finset.mem_of_mem_erase hx)
        have her : (S''.erase p).card = 1 := by rw [Finset.card_erase_of_mem hp, hc2]
        have hv := hS''_v1 p hp
        omega
      have hQ''_5_13 : ∀ q ∈ Q'', q = 5 ∨ 13 ≤ q := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        have hnot4 : ¬ 4 ∣ 1 + p ^ n.factorization p := by
          intro h4
          have h2le : 2 ≤ padicValNat 2 (1 + p ^ n.factorization p) :=
            (padicValNat_dvd_iff_le (by positivity)).mp (by simpa using h4)
          have := hall_v1 p hp
          omega
        rcases hQ''_prop (p ^ n.factorization p) hq with h5 | h7 | h13
        · exact Or.inl h5
        · exfalso; rw [h7] at hnot4; exact hnot4 (by decide)
        · exact Or.inr h13
      have hub := prod_ratio_le_of_five_thirteen hQ''_5_13
      rw [hQ''_card, hc2] at hub
      linarith
  · -- Case (e3 = 1, 2 ≤ e11)
    have hv3 := hv3_eq2 h3_1
    have hsum3 : ∑ p ∈ S'', padicValNat 2 (1 + p ^ n.factorization p) ≤ 3 := by omega
    have hcard3 : S''.card ≤ 3 := by omega
    have h11b := h11_le_122 (by omega)
    rw [h3_1] at hprod_rat
    have hlb : (88 : ℚ) / 61 ≤ ∏ q ∈ Q'', ((1 + (q : ℚ)) / (q : ℚ)) := by
      have hmul : (64 : ℚ) / 33 ≤ (4 / 3) * (122 / 121) * ∏ q ∈ Q'', ((1 + (q : ℚ)) / (q : ℚ)) := by
        rw [← hprod_rat]
        have h3eq : ((1 + ((3 ^ 1 : ℕ) : ℚ)) / ((3 ^ 1 : ℕ) : ℚ)) = 4 / 3 := by norm_num
        rw [h3eq]
        nlinarith
      linarith
    by_cases h7 : 7 ∈ S'' ∧ n.factorization 7 = 1
    · obtain ⟨h7m, h7e⟩ := h7
      have hv7 : padicValNat 2 (1 + 7 ^ n.factorization 7) = 3 := by
        rw [h7e]
        have h8 : 1 + 7 ^ 1 = 2 ^ 3 := by norm_num
        rw [h8, padicValNat.prime_pow]
      have hsp := Finset.add_sum_erase S'' (fun x => padicValNat 2 (1 + x ^ n.factorization x)) h7m
      have hrest : (S''.erase 7).card ≤ ∑ x ∈ S''.erase 7, padicValNat 2 (1 + x ^ n.factorization x) := by
        calc (S''.erase 7).card = ∑ _x ∈ S''.erase 7, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun x hx => hS''_v1 x (Finset.mem_of_mem_erase hx)
      have her0 : (S''.erase 7).card = 0 := by omega
      have hS''_eq : S'' = {7} := by
        have h0 : S''.erase 7 = ∅ := Finset.card_eq_zero.mp her0
        rw [← Finset.insert_erase h7m, h0]; rfl
      have hQ''_eq : Q'' = {7} := by
        dsimp only [Q'']; rw [hS''_eq, Finset.image_singleton, h7e]; norm_num
      rw [hQ''_eq] at hlb
      norm_num at hlb
    · have hQ''_5_13 : ∀ q ∈ Q'', q = 5 ∨ 13 ≤ q := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        rcases hQ''_prop (p ^ n.factorization p) hq with h5 | h7eq | h13
        · exact Or.inl h5
        · exfalso
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hS''_sub hp)
          have he1 : 1 ≤ n.factorization p :=
            (hpp.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors (hS''_sub hp))
          have hp7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp
            (h7eq ▸ dvd_pow_self p (by omega))
          subst hp7
          have he7 : n.factorization 7 = 1 := by
            by_contra hne1
            have : 7 ^ 2 ≤ 7 ^ n.factorization 7 := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          exact h7 ⟨hp, he7⟩
        · exact Or.inr h13
      have hub := prod_ratio_le_of_five_thirteen hQ''_5_13
      have hpow : (14 / 13 : ℚ) ^ Q''.card ≤ (14 / 13 : ℚ) ^ 3 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hcomb : (88 : ℚ) / 61 ≤ (14 / 13 : ℚ) ^ 3 * (39 / 35) := by
        have := mul_le_mul_of_nonneg_right hpow (by norm_num : (0 : ℚ) ≤ 39 / 35)
        linarith
      norm_num at hcomb
  · -- Case (2 ≤ e3, e11 = 1)
    have hv11 := hv11_eq2 h11_1
    have hsum3 : ∑ p ∈ S'', padicValNat 2 (1 + p ^ n.factorization p) ≤ 3 := by omega
    have hcard3 : S''.card ≤ 3 := by omega
    have h3b := h3_le_10_9 (by omega)
    rw [h11_1] at hprod_rat
    have hlb : (8 : ℚ) / 5 ≤ ∏ q ∈ Q'', ((1 + (q : ℚ)) / (q : ℚ)) := by
      have hmul : (64 : ℚ) / 33 ≤ (10 / 9) * (12 / 11) * ∏ q ∈ Q'', ((1 + (q : ℚ)) / (q : ℚ)) := by
        rw [← hprod_rat]
        have h11eq : ((1 + ((11 ^ 1 : ℕ) : ℚ)) / ((11 ^ 1 : ℕ) : ℚ)) = 12 / 11 := by norm_num
        rw [h11eq]
        nlinarith
      linarith
    have hub := prod_ratio_le_of_five_seven_thirteen hQ''_prop
    have hpow : (14 / 13 : ℚ) ^ Q''.card ≤ (14 / 13 : ℚ) ^ 3 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hcomb : (8 : ℚ) / 5 ≤ (14 / 13 : ℚ) ^ 3 * ((39 / 35) * (52 / 49)) := by
      have := mul_le_mul_of_nonneg_right hpow (by norm_num : (0 : ℚ) ≤ (39 / 35) * (52 / 49))
      linarith
    norm_num at hcomb
  · -- Case (2 ≤ e3, 2 ≤ e11)
    have hsum4 : ∑ p ∈ S'', padicValNat 2 (1 + p ^ n.factorization p) ≤ 4 := by omega
    have hcard4 : S''.card ≤ 4 := by omega
    have h3b := h3_le_10_9 (by omega)
    have h11b := h11_le_122 (by omega)
    have h3pos : (0 : ℚ) < ((1 + ((3 ^ n.factorization 3 : ℕ) : ℚ)) / ((3 ^ n.factorization 3 : ℕ) : ℚ)) := by
      positivity
    have hlb : (528 : ℚ) / 305 ≤ ∏ q ∈ Q'', ((1 + (q : ℚ)) / (q : ℚ)) := by
      have hmul : (64 : ℚ) / 33 ≤ (10 / 9) * (122 / 121) * ∏ q ∈ Q'', ((1 + (q : ℚ)) / (q : ℚ)) := by
        rw [← hprod_rat]
        have h1 : ((1 + ((3 ^ n.factorization 3 : ℕ) : ℚ)) / ((3 ^ n.factorization 3 : ℕ) : ℚ)) *
            ((1 + ((11 ^ n.factorization 11 : ℕ) : ℚ)) / ((11 ^ n.factorization 11 : ℕ) : ℚ)) ≤
            (10 / 9) * (122 / 121) :=
          mul_le_mul h3b h11b (by positivity) (by norm_num)
        nlinarith
      linarith
    have hub := prod_ratio_le_of_five_seven_thirteen hQ''_prop
    have hpow : (14 / 13 : ℚ) ^ Q''.card ≤ (14 / 13 : ℚ) ^ 4 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hcomb : (528 : ℚ) / 305 ≤ (14 / 13 : ℚ) ^ 4 * ((39 / 35) * (52 / 49)) := by
      have := mul_le_mul_of_nonneg_right hpow (by norm_num : (0 : ℚ) ≤ (39 / 35) * (52 / 49))
      linarith
    norm_num at hcomb

/-- Simple odd prime chain divisibility and 2-adic budget. -/

lemma two_pow_even_mod_three (m : ℕ) : 2 ^ (2 * m) % 3 = 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by ring
    rw [this, Nat.mul_mod, ih]

/-- Unconditional 3-coprime mod-6 rigidity: whenever `¬ 3 ∣ n`, `padicValNat 2 n` is even and
every odd prime power `q ^ e ∥ n` satisfies `7 ≤ q ^ e` and `q ^ e % 6 = 1`. -/
theorem not_three_dvd_rigidity {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) (hn3 : ¬ 3 ∣ n) :
    Even (padicValNat 2 n) ∧
    ∀ q ∈ n.primeFactors.erase 2, 7 ≤ q ^ n.factorization q ∧ q ^ n.factorization q % 6 = 1 := by
  have hev : Even (padicValNat 2 n) := by
    rcases Nat.even_or_odd (padicValNat 2 n) with h | ⟨m, hm⟩
    · exact h
    · exfalso
      have h3f : 3 ∣ 2 ^ padicValNat 2 n + 1 := by
        rw [hm, pow_succ', Nat.dvd_iff_mod_eq_zero]
        have := two_pow_even_mod_three m
        omega
      have h3n : 3 ∣ n :=
        h3f.trans ((two_pow_add_one_dvd_odd_part hn ha1).trans
          (Nat.div_dvd_of_dvd (pow_padicValNat_dvd (p := 2) (n := n))))
      exact hn3 h3n
  refine ⟨hev, fun q hq => ?_⟩
  obtain ⟨hq2, hqm⟩ := Finset.mem_erase.mp hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hqd : q ∣ n := Nat.dvd_of_mem_primeFactors hqm
  have hq3 : q ≠ 3 := fun h => hn3 (h ▸ hqd)
  have he1 : 1 ≤ n.factorization q := (hqp.dvd_iff_one_le_factorization hn.2.ne').mp hqd
  have hq_odd : Odd (q ^ n.factorization q) := (hqp.odd_of_ne_two hq2).pow
  have hnot0 : q ^ n.factorization q % 3 ≠ 0 := fun h0 => by
    have h3pow : 3 ∣ q ^ n.factorization q := Nat.dvd_of_mod_eq_zero h0
    have h3q : 3 ∣ q := Nat.prime_three.dvd_of_dvd_pow h3pow
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp h3q).symm
  have hnot2 : q ^ n.factorization q % 3 ≠ 2 := fun h2 => by
    have h3add : 3 ∣ 1 + q ^ n.factorization q := by omega
    have hbal := prod_eq_two_mul hn
    have h3_2n : 3 ∣ 2 * n := by
      rw [← hbal, ← Finset.mul_prod_erase _ _ hqm]
      exact h3add.trans (dvd_mul_right _ _)
    exact hn3 ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3_2n)
  have hmod3 : q ^ n.factorization q % 3 = 1 := by omega
  have hmod6 : q ^ n.factorization q % 6 = 1 := by
    obtain ⟨k, hk⟩ := hq_odd
    omega
  have hq5 : 5 ≤ q ^ n.factorization q := by
    have h4 : q ≠ 4 := fun h => by rw [h] at hqp; norm_num at hqp
    have hqge5 : 5 ≤ q := by have := hqp.two_le; omega
    exact le_trans hqge5 (Nat.le_self_pow (by omega) q)
  exact ⟨by omega, hmod6⟩


lemma ratio_le_of_le {m k : ℕ} (hk : 0 < k) (h : k ≤ m) :
    ((1 + m : ℕ) : ℚ) / (m : ℚ) ≤ ((1 + k : ℕ) : ℚ) / (k : ℚ) := by
  have hm : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (lt_of_lt_of_le hk h)
  have hk' : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  rw [div_le_div_iff₀ hm hk']
  have hq : (k : ℚ) ≤ (m : ℚ) := by exact_mod_cast h
  push_cast
  nlinarith

lemma prod_ratio_eq_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors,
      (((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)) = (2 : ℚ) := by
  have hne : n ≠ 0 := hn.2.ne'
  have hnum : (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) = 2 * (n : ℚ) := by
    exact_mod_cast prod_eq_two_mul hn
  have hden : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = (n : ℚ) := by
    exact_mod_cast prod_primeFactors_pow_self hne
  have hn_ne_q : (n : ℚ) ≠ 0 := by exact_mod_cast hne
  rw [Finset.prod_div_distrib, hnum, hden]
  exact mul_div_cancel_right₀ (2 : ℚ) hn_ne_q

/-- Sharp unconditional prime-factor lower bound: every unitary perfect number with
`6 ≤ padicValNat 2 n` has `5 ≤ n.primeFactors.card` (since `≤ 3` odd prime factors cap the
unitary divisor-sum ratio at `(65/64)(4/3)(6/5)(8/7) = 13/7 < 2`). -/
theorem five_le_primeFactors_of_v2_ge_six {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hv6 : 6 ≤ padicValNat 2 n) :
    5 ≤ n.primeFactors.card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : n ≠ 0 := hn.2.ne'
  have ha1 : 1 ≤ padicValNat 2 n := by omega
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha1, hne⟩
  let O : Finset ℕ := n.primeFactors.erase 2
  have hOcard_eq : O.card = n.primeFactors.card - 1 := Finset.card_erase_of_mem h2mem
  by_contra hlt
  have hOle3 : O.card ≤ 3 := by omega
  let m : ℕ := O.card
  let e : Fin m ↪o ℕ := O.orderEmbOfFin rfl
  have he_odd : ∀ i : Fin m, 3 ≤ e i ∧ e i % 2 = 1 ∧ 1 ≤ n.factorization (e i) := by
    intro i
    have hmem : e i ∈ O := Finset.orderEmbOfFin_mem O rfl i
    obtain ⟨hne2, hpn⟩ := Finset.mem_erase.mp hmem
    have hp : (e i).Prime := Nat.prime_of_mem_primeFactors hpn
    have hge2 := hp.two_le
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hne2
    have hfac : 1 ≤ n.factorization (e i) :=
      (hp.dvd_iff_one_le_factorization hne).mp (Nat.dvd_of_mem_primeFactors hpn)
    exact ⟨by omega, by omega, hfac⟩
  have he_ge : ∀ k (hk : k < m), 2 * k + 3 ≤ e ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact (he_odd ⟨0, hk⟩).1
    | succ k ih =>
      intro hk
      have hk' : k < m := Nat.lt_of_succ_lt hk
      have hprev := ih hk'
      have hlt_e : e ⟨k, hk'⟩ < e ⟨k + 1, hk⟩ := e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have hm1 := (he_odd ⟨k, hk'⟩).2.1
      have hm2 := (he_odd ⟨k + 1, hk⟩).2.1
      omega
  let g : ℕ → ℚ := fun x => ((1 + x : ℕ) : ℚ) / (x : ℚ)
  have hprod_two : g (2 ^ n.factorization 2) * ∏ q ∈ O, g (q ^ n.factorization q) = 2 := by
    have h := prod_ratio_eq_two hn
    rw [← Finset.mul_prod_erase n.primeFactors _ h2mem] at h
    exact h
  have hpow2 : 64 ≤ 2 ^ n.factorization 2 := by
    have hfac2 : 6 ≤ n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two]; exact hv6
    calc
      64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) hfac2
  have hg2 : g (2 ^ n.factorization 2) ≤ 65 / 64 := by
    simpa [g] using ratio_le_of_le (by norm_num : 0 < 64) hpow2
  have hprod_O_eq : ∏ q ∈ O, g (q ^ n.factorization q) =
      ∏ i : Fin m, g ((e i) ^ n.factorization (e i)) := by
    symm
    refine Finset.prod_bij (fun i _ => e i) ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.orderEmbOfFin_mem O rfl i
    · intro i₁ _ i₂ _ h
      exact e.injective h
    · intro q hq
      have hq' : q ∈ (O : Set ℕ) := Finset.mem_coe.mpr hq
      rw [← Finset.range_orderEmbOfFin O rfl] at hq'
      obtain ⟨i, hi⟩ := hq'
      exact ⟨i, Finset.mem_univ i, hi⟩
    · intro i _
      rfl
  have hprod_O_le : ∏ i : Fin m, g ((e i) ^ n.factorization (e i)) ≤
      ∏ k ∈ Finset.range m, g (2 * k + 3) := by
    rw [← Fin.prod_univ_eq_prod_range (fun k => g (2 * k + 3)) m]
    refine Finset.prod_le_prod (fun i _ => by dsimp [g]; positivity) (fun i _ => ?_)
    have hle1 : 2 * i.val + 3 ≤ e i := he_ge i.val i.isLt
    have hle2 : e i ≤ (e i) ^ n.factorization (e i) :=
      Nat.le_self_pow (by have := (he_odd i).2.2; omega) (e i)
    exact ratio_le_of_le (by omega) (hle1.trans hle2)
  have htwo_le : (2 : ℚ) ≤ (65 / 64 : ℚ) * ∏ k ∈ Finset.range m, g (2 * k + 3) := by
    rw [← hprod_two, hprod_O_eq]
    exact mul_le_mul hg2 hprod_O_le
      (Finset.prod_nonneg (fun i _ => by dsimp [g]; positivity)) (by norm_num)
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with hm | hm | hm | hm <;>
    rw [hm] at htwo_le <;> norm_num [g, Finset.prod_range_succ] at htwo_le

lemma ratio_pow_six_le_telescope {x : ℕ} (hx : 4 ≤ x) :
    (((1 + x : ℕ) : ℚ) / (x : ℚ)) ^ 6 ≤ ((x + 3 : ℕ) : ℚ) / ((x - 3 : ℕ) : ℚ) := by
  have hxpos : (0 : ℚ) < (x : ℚ) := by exact_mod_cast (by omega : 0 < x)
  have hxm3 : ((x - 3 : ℕ) : ℚ) = (x : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hxm3_pos : (0 : ℚ) < ((x - 3 : ℕ) : ℚ) := by
    rw [hxm3]
    have : (4 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
    linarith
  rw [div_pow, div_le_div_iff₀ (pow_pos hxpos 6) hxm3_pos, hxm3]
  push_cast
  have hdiff : (x : ℚ) ^ 6 * ((x : ℚ) + 3) - (1 + (x : ℚ)) ^ 6 * ((x : ℚ) - 3) =
      3 * (x : ℚ) ^ 5 + 25 * (x : ℚ) ^ 4 + 45 * (x : ℚ) ^ 3 + 39 * (x : ℚ) ^ 2 +
      17 * (x : ℚ) + 3 := by ring
  have hnn : (0 : ℚ) ≤ 3 * (x : ℚ) ^ 5 + 25 * (x : ℚ) ^ 4 + 45 * (x : ℚ) ^ 3 +
      39 * (x : ℚ) ^ 2 + 17 * (x : ℚ) + 3 := by positivity
  linarith

lemma prod_telescope_six {a b : ℕ} (hab : a ≤ b) :
    ∏ i ∈ Finset.Ico a b, (((6 * i + 10 : ℕ) : ℚ) / ((6 * i + 4 : ℕ) : ℚ)) =
      ((6 * b + 4 : ℕ) : ℚ) / ((6 * a + 4 : ℕ) : ℚ) := by
  induction hab with
  | refl =>
    simp only [Finset.Ico_self, Finset.prod_empty]
    have hne : ((6 * a + 4 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 6 * a + 4 ≠ 0)
    exact (div_self hne).symm
  | @step b hab ih =>
    rw [Finset.prod_Ico_succ_top hab, ih]
    have hne : ((6 * b + 4 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 6 * b + 4 ≠ 0)
    have heq : 6 * (b + 1) + 4 = 6 * b + 10 := by omega
    rw [heq, mul_comm]
    exact div_mul_div_cancel₀ hne

lemma not_prime_pow_55 {q k : ℕ} (hq : q.Prime) : q ^ k ≠ 55 := by
  intro h
  have h5 : 5 ∣ q := (by decide : Nat.Prime 5).dvd_of_dvd_pow (h.symm ▸ (by decide : 5 ∣ 55))
  have h11 : 11 ∣ q := (by decide : Nat.Prime 11).dvd_of_dvd_pow (h.symm ▸ (by decide : 11 ∣ 55))
  have hq5 : q = 5 := ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp h5).symm
  have hq11 : q = 11 := ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hq).mp h11).symm
  omega


/-- Every unitary perfect number is even (`1 ≤ padicValNat 2 n`). -/
theorem one_le_padicValNat_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : n ≠ 0 := hn.2.ne'
  by_contra hlt
  have hv0 : padicValNat 2 n = 0 := by omega
  have h2ndvd : ¬ 2 ∣ n := by
    intro h2
    have := one_le_padicValNat_of_dvd hne h2
    omega
  have h2not : 2 ∉ n.primeFactors := fun h => h2ndvd (Nat.dvd_of_mem_primeFactors h)
  have hsum_ge : n.primeFactors.card ≤
      ∑ p ∈ n.primeFactors, padicValNat 2 (1 + p ^ n.factorization p) := by
    calc
      n.primeFactors.card = ∑ _p ∈ n.primeFactors, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors, padicValNat 2 (1 + p ^ n.factorization p) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp2 : p ≠ 2 := fun h => h2not (h ▸ hp)
        exact one_le_padicValNat_two_of_odd_prime hp' hp2
  have hsum_eq : ∑ p ∈ n.primeFactors, padicValNat 2 (1 + p ^ n.factorization p) = 1 := by
    rw [← padicValNat_two_prod (fun p _ => by positivity), prod_eq_two_mul hn,
      padicValNat.mul (by decide : (2 : ℕ) ≠ 0) hne, padicValNat.self (by decide : 1 < 2), hv0]
  have hle1 : n.primeFactors.card ≤ 1 := by omega
  rcases (by omega : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1) with h0 | h1
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    have hprod := prod_eq_two_mul hn
    rw [hemp, Finset.prod_empty] at hprod
    have hpos := hn.2
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hprod := prod_eq_two_mul hn
    have hself := prod_primeFactors_pow_self hne
    rw [hp, Finset.prod_singleton] at hprod hself
    have hn1 : n = 1 := by omega
    rw [hn1] at hp
    simp at hp


/-- Global unconditional proof of Frei's (1978) 3-coprime theorem: every unitary perfect number `n`
with `¬ 3 ∣ n` satisfies `Even (padicValNat 2 n)`, `52 ≤ padicValNat 2 n`, and
`54 ≤ n.primeFactors.card` (with no a priori lower bound on `v₂(n)`). -/
theorem frei_global_fiftytwo_of_not_three_dvd {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hn3 : ¬ 3 ∣ n) :
    Even (padicValNat 2 n) ∧ 52 ≤ padicValNat 2 n ∧ 54 ≤ n.primeFactors.card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : n ≠ 0 := hn.2.ne'
  have ha1 : 1 ≤ padicValNat 2 n := one_le_padicValNat_two hn
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha1, hne⟩
  obtain ⟨hev, hmod6⟩ := not_three_dvd_rigidity hn ha1 hn3
  have ha2 : 2 ≤ padicValNat 2 n := by
    obtain ⟨k, hk⟩ := hev
    omega
  let O : Finset ℕ := n.primeFactors.erase 2
  let Q : Finset ℕ := O.image (fun q => q ^ n.factorization q)
  have hinj : Set.InjOn (fun q => q ^ n.factorization q) (O : Set ℕ) :=
    prime_pow_injOn (Finset.erase_subset 2 n.primeFactors)
  have hQcard : Q.card = O.card := Finset.card_image_of_injOn hinj
  let m : ℕ := Q.card
  let e : Fin m ↪o ℕ := Q.orderEmbOfFin rfl
  have he_prop : ∀ i : Fin m, 7 ≤ e i ∧ e i % 6 = 1 ∧ e i ≠ 55 := by
    intro i
    have hmem : e i ∈ Q := Finset.orderEmbOfFin_mem Q rfl i
    obtain ⟨q, hqO, hqeq⟩ := Finset.mem_image.mp hmem
    obtain ⟨hge7, hm6⟩ := hmod6 q hqO
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hqO)
    have hne55 : q ^ n.factorization q ≠ 55 := not_prime_pow_55 hqp
    rw [hqeq] at hge7 hm6 hne55
    exact ⟨hge7, hm6, hne55⟩
  have he_ge_base : ∀ k (hk : k < m), 6 * k + 7 ≤ e ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact (he_prop ⟨0, hk⟩).1
    | succ k ih =>
      intro hk
      have hk' : k < m := Nat.lt_of_succ_lt hk
      have hprev := ih hk'
      have hlt_e : e ⟨k, hk'⟩ < e ⟨k + 1, hk⟩ := e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have hm1 := (he_prop ⟨k, hk'⟩).2.1
      have hm2 := (he_prop ⟨k + 1, hk⟩).2.1
      omega
  have he_ge_shift : ∀ k (hk : k < m), 8 ≤ k → 6 * k + 13 ≤ e ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _ h8; omega
    | succ k ih =>
      intro hk h8
      by_cases hk8 : k = 7
      · subst hk8
        have hbase := he_ge_base (7 + 1) hk
        have hmod := (he_prop ⟨7 + 1, hk⟩).2.1
        have hne55 := (he_prop ⟨7 + 1, hk⟩).2.2
        omega
      · have hk' : k < m := Nat.lt_of_succ_lt hk
        have hprev := ih hk' (by omega)
        have hlt_e : e ⟨k, hk'⟩ < e ⟨k + 1, hk⟩ :=
          e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
        have hm1 := (he_prop ⟨k, hk'⟩).2.1
        have hm2 := (he_prop ⟨k + 1, hk⟩).2.1
        omega
  let g : ℕ → ℚ := fun x => ((1 + x : ℕ) : ℚ) / (x : ℚ)
  have hprod_two : g (2 ^ n.factorization 2) * ∏ i : Fin m, g (e i) = 2 := by
    have h := prod_ratio_eq_two hn
    rw [← Finset.mul_prod_erase n.primeFactors _ h2mem] at h
    have hQprod : ∏ q ∈ O, g (q ^ n.factorization q) = ∏ x ∈ Q, g x := by
      dsimp [Q]
      rw [Finset.prod_image (fun a ha b hb hab => hinj ha hb hab)]
    have heprod : ∏ x ∈ Q, g x = ∏ i : Fin m, g (e i) := by
      symm
      refine Finset.prod_bij (fun i _ => e i) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.orderEmbOfFin_mem Q rfl i
      · intro i₁ _ i₂ _ h
        exact e.injective h
      · intro x hx
        have hx' : x ∈ (Q : Set ℕ) := Finset.mem_coe.mpr hx
        rw [← Finset.range_orderEmbOfFin Q rfl] at hx'
        obtain ⟨i, hi⟩ := hx'
        exact ⟨i, Finset.mem_univ i, hi⟩
      · intro i _
        rfl
    change g (2 ^ n.factorization 2) * ∏ q ∈ O, g (q ^ n.factorization q) = 2 at h
    rw [hQprod, heprod] at h
    exact h
  have hpow6_eq : (g (2 ^ n.factorization 2)) ^ 6 * ∏ i : Fin m, (g (e i)) ^ 6 = (64 : ℚ) := by
    have h6 := congrArg (fun z : ℚ => z ^ 6) hprod_two
    rw [mul_pow, ← Finset.prod_pow] at h6
    norm_num at h6
    exact h6
  -- Stage 1 global bootstrap: v₂(n) ≥ 2 gives (1 + 2^a)/2^a ≤ 5/4, forcing m ≥ 11 and v₂(n) ≥ 10.
  have hm11 : 11 ≤ m := by
    have hpow2 : 4 ≤ 2 ^ n.factorization 2 := by
      have hfac2 : 2 ≤ n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two]; exact ha2
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) hfac2
    have hg2 : (g (2 ^ n.factorization 2)) ^ 6 ≤ (5 / 4 : ℚ) ^ 6 :=
      pow_le_pow_left₀ (by dsimp [g]; positivity)
        (by simpa [g] using ratio_le_of_le (by norm_num : 0 < 4) hpow2) 6
    have hprod_le : ∏ i : Fin m, (g (e i)) ^ 6 ≤ ((6 * m + 4 : ℕ) : ℚ) / 4 := by
      calc
        ∏ i : Fin m, (g (e i)) ^ 6
          ≤ ∏ i : Fin m, (((6 * i.val + 10 : ℕ) : ℚ) / ((6 * i.val + 4 : ℕ) : ℚ)) := by
            refine Finset.prod_le_prod (fun i _ => by dsimp [g]; positivity) (fun i _ => ?_)
            have h1 : g (e i) ≤ g (6 * i.val + 7) :=
              ratio_le_of_le (by omega) (he_ge_base i.val i.isLt)
            have h2 : (g (e i)) ^ 6 ≤ (g (6 * i.val + 7)) ^ 6 :=
              pow_le_pow_left₀ (by dsimp [g]; positivity) h1 6
            have h3 := ratio_pow_six_le_telescope (x := 6 * i.val + 7) (by omega)
            have ha10 : 6 * i.val + 7 + 3 = 6 * i.val + 10 := by omega
            have hs4 : 6 * i.val + 7 - 3 = 6 * i.val + 4 := by omega
            rw [ha10, hs4] at h3
            exact h2.trans h3
        _ = ∏ k ∈ Finset.Ico 0 m, (((6 * k + 10 : ℕ) : ℚ) / ((6 * k + 4 : ℕ) : ℚ)) := by
            rw [Nat.Ico_zero_eq_range]
            exact Fin.prod_univ_eq_prod_range
              (fun k => (((6 * k + 10 : ℕ) : ℚ) / ((6 * k + 4 : ℕ) : ℚ))) m
        _ = ((6 * m + 4 : ℕ) : ℚ) / 4 := by
            simpa using prod_telescope_six (Nat.zero_le m)
    have h64_le : (64 : ℚ) ≤ (5 / 4 : ℚ) ^ 6 * (((6 * m + 4 : ℕ) : ℚ) / 4) := by
      conv_lhs => rw [← hpow6_eq]
      exact mul_le_mul hg2 hprod_le
        (Finset.prod_nonneg (fun i _ => by dsimp [g]; positivity)) (by norm_num)
    by_contra hlt
    have hmle : m ≤ 10 := by omega
    have hnum_le : (((6 * m + 4 : ℕ) : ℚ) / 4) ≤ (64 / 4 : ℚ) := by
      have : ((6 * m + 4 : ℕ) : ℚ) ≤ 64 := by exact_mod_cast (by omega : 6 * m + 4 ≤ 64)
      linarith
    have hcontra : (64 : ℚ) ≤ (5 / 4 : ℚ) ^ 6 * (64 / 4 : ℚ) :=
      h64_le.trans (mul_le_mul_of_nonneg_left hnum_le (by positivity))
    norm_num at hcontra
  have hv10 : 10 ≤ padicValNat 2 n := by
    have hle := card_odd_primeFactors_le hn ha1
    change O.card ≤ padicValNat 2 n + 1 at hle
    omega
  -- Stage 2 bootstrap: v₂(n) ≥ 10 (2^10 = 1024 ≥ 1000) and skipping 55 forces m ≥ 53, v₂(n) ≥ 52.
  have hm53 : 53 ≤ m := by
    have hpow2 : 1000 ≤ 2 ^ n.factorization 2 := by
      have hfac2 : 10 ≤ n.factorization 2 := by
        rw [Nat.factorization_def n Nat.prime_two]; exact hv10
      calc
        1000 ≤ 2 ^ 10 := by norm_num
        _ ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) hfac2
    have hg2 : (g (2 ^ n.factorization 2)) ^ 6 ≤ (1001 / 1000 : ℚ) ^ 6 :=
      pow_le_pow_left₀ (by dsimp [g]; positivity)
        (by simpa [g] using ratio_le_of_le (by norm_num : 0 < 1000) hpow2) 6
    let hval : ℕ → ℚ := fun k => if hk : k < m then (g (e ⟨k, hk⟩)) ^ 6 else 1
    have hprod_Ico : ∏ i : Fin m, (g (e i)) ^ 6 = ∏ k ∈ Finset.Ico 0 m, hval k := by
      rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range hval m]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp [hval, i.isLt]
    have hsplit1 : ∏ k ∈ Finset.Ico 0 m, hval k =
        (∏ k ∈ Finset.Ico 0 2, hval k) * (∏ k ∈ Finset.Ico 2 m, hval k) :=
      (Finset.prod_Ico_consecutive hval (by omega) (by omega)).symm
    have hsplit2 : ∏ k ∈ Finset.Ico 2 m, hval k =
        (∏ k ∈ Finset.Ico 2 8, hval k) * (∏ k ∈ Finset.Ico 8 m, hval k) :=
      (Finset.prod_Ico_consecutive hval (by omega) (by omega)).symm
    have hval_nn : ∀ k, (0 : ℚ) ≤ hval k := fun k => by
      dsimp [hval]
      split_ifs
      · dsimp [g]; positivity
      · norm_num
    have hpart01 : ∏ k ∈ Finset.Ico 0 2, hval k ≤ (8 / 7 : ℚ) ^ 6 * (14 / 13 : ℚ) ^ 6 := by
      have hI02 : Finset.Ico 0 2 = ({0, 1} : Finset ℕ) := by decide
      rw [hI02, Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)]
      have h0 : hval 0 ≤ (8 / 7 : ℚ) ^ 6 := by
        dsimp [hval]
        rw [dif_pos (by omega)]
        exact pow_le_pow_left₀ (by dsimp [g]; positivity)
          (by simpa [g] using ratio_le_of_le (by norm_num : 0 < 7) (he_ge_base 0 (by omega))) 6
      have h1 : hval 1 ≤ (14 / 13 : ℚ) ^ 6 := by
        dsimp [hval]
        rw [dif_pos (by omega)]
        exact pow_le_pow_left₀ (by dsimp [g]; positivity)
          (by simpa [g] using ratio_le_of_le (by norm_num : 0 < 13) (he_ge_base 1 (by omega))) 6
      exact mul_le_mul h0 h1 (hval_nn 1) (by positivity)
    have hpart28 : ∏ k ∈ Finset.Ico 2 8, hval k ≤ (52 / 16 : ℚ) := by
      calc
        ∏ k ∈ Finset.Ico 2 8, hval k
          ≤ ∏ k ∈ Finset.Ico 2 8, (((6 * k + 10 : ℕ) : ℚ) / ((6 * k + 4 : ℕ) : ℚ)) := by
            refine Finset.prod_le_prod (fun k _ => hval_nn k) (fun k hk => ?_)
            have hkm : k < m := lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 (by omega)
            dsimp [hval]
            rw [dif_pos hkm]
            have h1 : g (e ⟨k, hkm⟩) ≤ g (6 * k + 7) :=
              ratio_le_of_le (by omega) (he_ge_base k hkm)
            have h2 := pow_le_pow_left₀ (by dsimp [g]; positivity) h1 6
            have h3 := ratio_pow_six_le_telescope (x := 6 * k + 7) (by omega)
            have ha10 : 6 * k + 7 + 3 = 6 * k + 10 := by omega
            have hs4 : 6 * k + 7 - 3 = 6 * k + 4 := by omega
            rw [ha10, hs4] at h3
            exact h2.trans h3
        _ = (52 / 16 : ℚ) := by
            simpa using prod_telescope_six (by omega : 2 ≤ 8)
    have hpart8m : ∏ k ∈ Finset.Ico 8 m, hval k ≤ ((6 * m + 10 : ℕ) : ℚ) / 58 := by
      calc
        ∏ k ∈ Finset.Ico 8 m, hval k
          ≤ ∏ k ∈ Finset.Ico 8 m, (((6 * (k + 1) + 10 : ℕ) : ℚ) / ((6 * (k + 1) + 4 : ℕ) : ℚ)) := by
            refine Finset.prod_le_prod (fun k _ => hval_nn k) (fun k hk => ?_)
            obtain ⟨hk8, hkm⟩ := Finset.mem_Ico.mp hk
            dsimp [hval]
            rw [dif_pos hkm]
            have h1 : g (e ⟨k, hkm⟩) ≤ g (6 * k + 13) :=
              ratio_le_of_le (by omega) (he_ge_shift k hkm hk8)
            have h2 := pow_le_pow_left₀ (by dsimp [g]; positivity) h1 6
            have h3 := ratio_pow_six_le_telescope (x := 6 * k + 13) (by omega)
            have ha10 : 6 * k + 13 + 3 = 6 * (k + 1) + 10 := by omega
            have hs4 : 6 * k + 13 - 3 = 6 * (k + 1) + 4 := by omega
            rw [ha10, hs4] at h3
            exact h2.trans h3
        _ = ∏ j ∈ Finset.Ico 9 (m + 1), (((6 * j + 10 : ℕ) : ℚ) / ((6 * j + 4 : ℕ) : ℚ)) := by
            have hshift := Finset.prod_Ico_add (fun j => (((6 * j + 10 : ℕ) : ℚ) / ((6 * j + 4 : ℕ) : ℚ))) 8 m 1
            simpa [Nat.add_comm] using hshift
        _ = ((6 * m + 10 : ℕ) : ℚ) / 58 := by
            have htel := prod_telescope_six (by omega : 9 ≤ m + 1)
            have heq1 : 6 * (m + 1) + 4 = 6 * m + 10 := by omega
            have heq2 : 6 * 9 + 4 = 58 := by norm_num
            rw [heq1, heq2] at htel
            exact htel
    have hprod_all : ∏ i : Fin m, (g (e i)) ^ 6 ≤
        ((8 / 7 : ℚ) ^ 6 * (14 / 13 : ℚ) ^ 6) * ((52 / 16 : ℚ) * (((6 * m + 10 : ℕ) : ℚ) / 58)) := by
      rw [hprod_Ico, hsplit1, hsplit2]
      have h2m : (∏ k ∈ Finset.Ico 2 8, hval k) * (∏ k ∈ Finset.Ico 8 m, hval k) ≤
          (52 / 16 : ℚ) * (((6 * m + 10 : ℕ) : ℚ) / 58) :=
        mul_le_mul hpart28 hpart8m (Finset.prod_nonneg (fun k _ => hval_nn k)) (by norm_num)
      exact mul_le_mul hpart01 h2m
        (mul_nonneg (Finset.prod_nonneg (fun k _ => hval_nn k))
          (Finset.prod_nonneg (fun k _ => hval_nn k))) (by positivity)
    have h64_le : (64 : ℚ) ≤ (1001 / 1000 : ℚ) ^ 6 *
        (((8 / 7 : ℚ) ^ 6 * (14 / 13 : ℚ) ^ 6) * ((52 / 16 : ℚ) * (((6 * m + 10 : ℕ) : ℚ) / 58))) := by
      conv_lhs => rw [← hpow6_eq]
      exact mul_le_mul hg2 hprod_all
        (Finset.prod_nonneg (fun i _ => by dsimp [g]; positivity)) (by positivity)
    by_contra hlt
    have hmle : m ≤ 52 := by omega
    have hnum_le : (((6 * m + 10 : ℕ) : ℚ) / 58) ≤ (322 / 58 : ℚ) := by
      have : ((6 * m + 10 : ℕ) : ℚ) ≤ 322 := by exact_mod_cast (by omega : 6 * m + 10 ≤ 322)
      linarith
    have hinner : ((52 / 16 : ℚ) * (((6 * m + 10 : ℕ) : ℚ) / 58)) ≤ (52 / 16 : ℚ) * (322 / 58 : ℚ) :=
      mul_le_mul_of_nonneg_left hnum_le (by norm_num)
    have hmid : ((8 / 7 : ℚ) ^ 6 * (14 / 13 : ℚ) ^ 6) * ((52 / 16 : ℚ) * (((6 * m + 10 : ℕ) : ℚ) / 58)) ≤
        ((8 / 7 : ℚ) ^ 6 * (14 / 13 : ℚ) ^ 6) * ((52 / 16 : ℚ) * (322 / 58 : ℚ)) :=
      mul_le_mul_of_nonneg_left hinner (by positivity)
    have hcontra : (64 : ℚ) ≤ (1001 / 1000 : ℚ) ^ 6 *
        (((8 / 7 : ℚ) ^ 6 * (14 / 13 : ℚ) ^ 6) * ((52 / 16 : ℚ) * (322 / 58 : ℚ))) :=
      h64_le.trans (mul_le_mul_of_nonneg_left hmid (by positivity))
    norm_num at hcontra
  have hv52 : 52 ≤ padicValNat 2 n := by
    have hle := card_odd_primeFactors_le hn ha1
    change O.card ≤ padicValNat 2 n + 1 at hle
    omega
  have hω54 : 54 ≤ n.primeFactors.card := by
    have her : O.card = n.primeFactors.card - 1 := Finset.card_erase_of_mem h2mem
    omega
  exact ⟨hev, hv52, hω54⟩

theorem main : H1 → H2 → H3 → type_of% @Erdos1052.erdos_1052 := by
  intro h1 h2 h3
  have hfin_small : ({6, 60, 90} : Set ℕ).Finite :=
    ((Set.finite_singleton 90).insert 60).insert 6
  refine ((hfin_small.union h2).union h3).subset ?_
  intro n hn
  have ha1 : 1 ≤ padicValNat 2 n := one_le_padicValNat_two hn
  have hseed := two_pow_add_one_dvd_odd_part hn ha1
  have hbal := sum_padicValNat_two_eq hn ha1
  by_cases h3dvd : 3 ∣ n
  · by_cases hv3 : padicValNat 2 n ≤ 3
    · left; left
      rcases h1 n hn h3dvd hv3 with rfl | rfl | rfl <;> simp
    · have hne4 := no_unitary_perfect_v2_eq_four hn
      have hne5 := no_unitary_perfect_v2_eq_five hn
      have hv6 : 6 ≤ padicValNat 2 n := by omega
      have hω5 := five_le_primeFactors_of_v2_ge_six hn hv6
      left; right
      exact ⟨hn, h3dvd, hv6, hω5, hseed, hbal⟩
  · right
    obtain ⟨hev, hv52, hω54⟩ := frei_global_fiftytwo_of_not_three_dvd hn h3dvd
    obtain ⟨_, hmod6⟩ := not_three_dvd_rigidity hn ha1 h3dvd
    exact ⟨hn, h3dvd, hv52, hev, hω54, hmod6, hseed, hbal⟩

end OMA.R_Erdos1052_erdos_1052_R12
