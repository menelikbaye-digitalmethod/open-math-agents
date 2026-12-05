import OMAReductions.R_Erdos1052_erdos_1052_R11
import Mathlib

-- Reduction Erdos1052.erdos_1052.R11.H2.R1 of step Erdos1052.erdos_1052.R11.H2

/-!
# 5-Adic Parity Dichotomy, Mod-5/10 Prime-Power Obstructions, and Bounded-`v_2` Finiteness for `R11.H2`

Reduces `Erdos1052.erdos_1052.R11.H2` (finiteness of unitary perfect numbers that are either
divisible by `5` or satisfy the `5`-free rigidity conditions with `4 ≤ padicValNat 2 n`) by
establishing unconditionally:

1. **Unitary divisor product, 2-adic conservation, and Egyptian-fraction bounded-`v_2` finiteness**:
   every unitary perfect number `n` satisfies `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`,
   `2 ∣ n`, `1 + 2 ^ n.factorization 2 ∣ n`, `(n.primeFactors.erase 2).card ≤ n.factorization 2 + 1`,
   and `{n | Erdos1052.IsUnitaryPerfect n ∧ n.factorization 2 ≤ B}.Finite` for every `B : ℕ`.
2. **5-adic parity dichotomy when `5 ∣ n`**:
   - **`Odd (n.factorization 5)`**: forces `5 ^ v_5(n) % 3 = 2`, `3 ∣ (1 + 5 ^ v_5(n)) / 2 ∣ n`,
     `(1 + 5 ^ v_5(n)) % 4 = 2`, and `30 ∣ n` (`H1`).
   - **`Even (n.factorization 5)`**: forces `2 ≤ v_5(n)`, `50 ∣ n`, `(1 + 5 ^ v_5(n)) % 8 = 2`,
     `(1 + 5 ^ v_5(n)) / 2 ∣ n`, `Nat.Coprime ((1 + 5 ^ v_5(n)) / 2) 30`, and quadratic-residue
     rigidity (`q % 4 = 1 ∧ 13 ≤ q` for every prime `q ∣ (1 + 5 ^ v_5(n)) / 2`, with existence of
     such a `q ∈ n.primeFactors`) (`H2`).
3. **Mod-5 and mod-10 exponent obstructions in the `5`-free regime (`¬ 5 ∣ n`)**:
   - Every prime `p ∈ n.primeFactors` with `p % 5 = 4` must have `Even (n.factorization p)` and
     `(1 + p ^ n.factorization p) % 8 = 2`.
   - Every odd prime `p ∈ n.primeFactors` with `p % 5 ∈ {2, 3}` satisfies `n.factorization p % 4 ≠ 2`.
   - Every simple odd prime `p ∥ n` satisfies `p % 10 ∈ {1, 3, 7}` (`H3`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R11_H2_R1

open Finset
open scoped BigOperators

/-- Uniform bound on `v_2(n)` for unitary perfect numbers with `5 ∣ n` and `Odd (v_5(n))`,
carrying `30 ∣ n`, `3 ∣ (1 + 5 ^ v_5(n)) / 2 ∣ n`, `(1 + 5 ^ v_5(n)) % 4 = 2`,
`1 + 2 ^ v_2(n) ∣ n`, and `(n.primeFactors.erase 2).card ≤ v_2(n) + 1`. -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    5 ∣ n → Odd (n.factorization 5) → 30 ∣ n →
    (1 + 5 ^ n.factorization 5) % 4 = 2 →
    3 ∣ (1 + 5 ^ n.factorization 5) / 2 →
    (1 + 5 ^ n.factorization 5) / 2 ∣ n →
    1 + 2 ^ n.factorization 2 ∣ n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    n.factorization 2 ≤ A₁

/-- Uniform bound on `v_2(n)` for unitary perfect numbers with `5 ∣ n` and `Even (v_5(n))`,
carrying `50 ∣ n`, `(1 + 5 ^ v_5(n)) % 8 = 2`, `(1 + 5 ^ v_5(n)) / 2 ∣ n`,
coprimality of `(1 + 5 ^ v_5(n)) / 2` to `30`, quadratic-residue rigidity
(`q % 4 = 1 ∧ 13 ≤ q` for every prime `q ∣ (1 + 5 ^ v_5(n)) / 2`, with existence of such a `q`),
`1 + 2 ^ v_2(n) ∣ n`, and `(n.primeFactors.erase 2).card ≤ v_2(n) + 1`. -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    50 ∣ n → Even (n.factorization 5) → 2 ≤ n.factorization 5 →
    (1 + 5 ^ n.factorization 5) % 8 = 2 →
    (1 + 5 ^ n.factorization 5) / 2 ∣ n →
    Nat.Coprime ((1 + 5 ^ n.factorization 5) / 2) 30 →
    (∀ q : ℕ, q.Prime → q ∣ (1 + 5 ^ n.factorization 5) / 2 →
      q ∈ n.primeFactors ∧ q % 4 = 1 ∧ 13 ≤ q) →
    (∃ q ∈ n.primeFactors, q ∣ (1 + 5 ^ n.factorization 5) / 2 ∧ q % 4 = 1 ∧ 13 ≤ q) →
    1 + 2 ^ n.factorization 2 ∣ n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    n.factorization 2 ≤ A₂

/-- Uniform bound on `v_2(n)` for `5`-free unitary perfect numbers with `4 ≤ v_2(n)` and
`v_2(n) % 4 ≠ 2`, carrying `1 + 2 ^ v_2(n) ∣ n`, `(n.primeFactors.erase 2).card ≤ v_2(n) + 1`,
mod-5 exponent obstructions (`p % 5 = 4 → Even (v_p(n)) ∧ (1 + p ^ v_p(n)) % 8 = 2`,
`(p % 5 = 2 ∨ p % 5 = 3) → v_p(n) % 4 ≠ 2`), and mod-10 simple odd prime restriction
(`p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7`). -/
def H3 : Prop :=
  ∃ A₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ 5 ∣ n → 4 ≤ n.factorization 2 → n.factorization 2 % 4 ≠ 2 →
    1 + 2 ^ n.factorization 2 ∣ n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 5 ≠ 4) →
    (∀ p ∈ n.primeFactors, p % 5 = 4 →
      Even (n.factorization p) ∧ (1 + p ^ n.factorization p) % 8 = 2) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → (p % 5 = 2 ∨ p % 5 = 3) →
      n.factorization p % 4 ≠ 2) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 →
      p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7) →
    n.factorization 2 ≤ A₃

/- ### Section 1: Unitary divisor product identity and 2-adic conservation -/

lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

lemma self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

lemma proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

lemma factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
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
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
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
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

lemma prod_unitary_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := hn
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [← Finset.sum_erase_add _ _ (self_mem_udiv hpos.ne'), ← proper_eq_erase, hs]
    ring
  rw [← hsum, Finset.prod_one_add]
  exact (Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hpos.ne'))
    (fun S hS => ppart_mem_udiv hpos.ne' (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)).symm

lemma prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

lemma two_dvd_of_isUnitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∣ n := by
  have hprod := prod_unitary_eq_two_mul hn
  have hpos := hn.2
  by_contra h2
  have hnot2 : 2 ∉ n.primeFactors := fun hm => h2 (Nat.dvd_of_mem_primeFactors hm)
  have hcard : n.primeFactors.card ≤ 1 := by
    have hfac := congrArg (fun m => m.factorization 2) hprod
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd h2, add_zero] at hfac
    have hle : ∑ _p ∈ n.primeFactors, 1 ≤
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := fun he => hnot2 (he ▸ hp)
      obtain ⟨k, hk⟩ := (hpp.odd_of_ne_two hp2).pow (n := n.factorization p)
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩
    simpa [hfac] using hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · have hpe : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    have hn1 : n = 1 := by
      have hself := prod_primeFactors_pow_self hpos.ne'
      rw [hpe, Finset.prod_empty] at hself
      exact hself.symm
    rw [hpe, Finset.prod_empty, hn1] at hprod
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hpe : p ^ n.factorization p = n := by
      have hself := prod_primeFactors_pow_self hpos.ne'
      rw [hp, Finset.prod_singleton] at hself
      exact hself
    rw [hp, Finset.prod_singleton] at hprod
    rw [hpe] at hprod
    have hge2 : 2 ≤ n := by
      have hpm : p ∈ n.primeFactors := by rw [hp]; simp
      have := (Nat.prime_of_mem_primeFactors hpm).two_le
      have := Nat.le_of_dvd hpos (Nat.dvd_of_mem_primeFactors hpm)
      omega
    omega

lemma card_odd_le_a_add_one {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hprod := prod_unitary_eq_two_mul hn
  have hfac := congrArg (fun m => m.factorization 2) hprod
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self,
    ← Finset.add_sum_erase _ (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem] at hfac
  have hle : (n.primeFactors.erase 2).card ≤
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    have h1 : ∑ _p ∈ n.primeFactors.erase 2, 1 ≤
        ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
      have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
      obtain ⟨k, hk⟩ := (hpp.odd_of_ne_two hp2).pow (n := n.factorization p)
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩
    simpa using h1
  omega

lemma one_add_two_pow_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 + 2 ^ n.factorization 2 ∣ n := by
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have ha1 : 1 ≤ n.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mp (two_dvd_of_isUnitaryPerfect hn)
  have hdvd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← prod_unitary_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ h2mem
  have hcop : Nat.Coprime (1 + 2 ^ n.factorization 2) 2 := by
    rw [Nat.coprime_two_right]
    have h2e : Even (2 ^ n.factorization 2) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨k, hk⟩ := h2e
    exact ⟨k, by omega⟩
  exact hcop.dvd_of_dvd_mul_left hdvd

/- ### Section 2: Unconditional Egyptian-fraction finiteness for bounded `v_2(n)` -/

lemma finite_finsets_prod_one_add_inv (k : ℕ) : ∀ r : ℝ,
    {T : Finset ℕ | T.card = k ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + (q : ℝ)⁻¹) = r}.Finite := by
  induction k with
  | zero =>
    intro r
    refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
    rintro T ⟨hT, -, -⟩
    exact Set.mem_singleton_iff.mpr (Finset.card_eq_zero.mp hT)
  | succ k ih =>
    intro r
    by_cases hr : 1 < r
    · have hlim : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) + (m : ℝ)⁻¹) ^ (k + 1))
          Filter.atTop (nhds 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using this.pow (k + 1)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr))
      refine (Set.Finite.biUnion (Set.finite_lt_nat N) fun m _ =>
        (ih (r / (1 + (m : ℝ)⁻¹))).image (insert m)).subset ?_
      rintro T ⟨hcard, hpos, hprod⟩
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      set m := T.min' hne
      have hmT : m ∈ T := Finset.min'_mem T hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hfac : (0 : ℝ) < 1 + (m : ℝ)⁻¹ := by positivity
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨m, ?_, T.erase m, ⟨?_, ?_, ?_⟩, Finset.insert_erase hmT⟩
      · by_contra hlt
        have hle : r ≤ (1 + (m : ℝ)⁻¹) ^ (k + 1) := by
          rw [← hprod, ← hcard, ← Finset.prod_const]
          refine Finset.prod_le_prod (fun q hq => by positivity) (fun q hq => ?_)
          have : (m : ℝ) ≤ q := by exact_mod_cast Finset.min'_le T q hq
          linarith [inv_anti₀ hm0 this]
        exact absurd (hN m (by omega)) (not_lt.mpr hle)
      · rw [Finset.card_erase_of_mem hmT, hcard]; rfl
      · exact fun q hq => hpos q (Finset.mem_of_mem_erase hq)
      · rw [eq_div_iff hfac.ne', mul_comm, hsplit, hprod]
    · refine Set.Finite.subset Set.finite_empty ?_
      rintro T ⟨hcard, hpos, hprod⟩
      exfalso
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmT⟩ := hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      have h1 : 1 ≤ ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) :=
        Finset.one_le_prod fun q _ => by
          have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
          linarith
      have h2 : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
      have : 1 < (1 + (m : ℝ)⁻¹) * ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) := by nlinarith
      rw [hsplit, hprod] at this
      exact hr this

lemma finite_of_primeFactors_card (k : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}.Finite := by
  have hfin := (finite_finsets_prod_one_add_inv k 2).image (fun T : Finset ℕ => ∏ q ∈ T, q)
  refine hfin.subset ?_
  rintro n ⟨hn, hcard⟩
  have hpos := hn.2
  have hprod := prod_unitary_eq_two_mul hn
  have hself := prod_primeFactors_pow_self hpos.ne'
  set f : ℕ → ℕ := fun p => p ^ n.factorization p
  have hinj : Set.InjOn f (n.primeFactors : Set ℕ) := by
    intro p hp q hq hpq
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hpe : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp))
    have hdvd : p ∣ q ^ n.factorization q := by
      change p ∣ f q
      rw [← hpq]
      exact dvd_pow_self p (by omega)
    exact (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hdvd)
  refine ⟨n.primeFactors.image f, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hcard]
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact Nat.pos_of_ne_zero (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  · rw [Finset.prod_image (fun p hp q hq h => hinj hp hq h)]
    have hreal : (∏ p ∈ n.primeFactors, (1 + (f p : ℝ))) =
        2 * (∏ p ∈ n.primeFactors, (f p : ℝ)) := by
      have hcast : ((∏ p ∈ n.primeFactors, (1 + f p) : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) := by
        exact_mod_cast hprod
      rw [Nat.cast_prod, Nat.cast_mul, Nat.cast_ofNat] at hcast
      conv_rhs at hcast => rw [← hself, Nat.cast_prod]
      simpa [f] using hcast
    have hden : (∏ p ∈ n.primeFactors, (f p : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => by
        exact_mod_cast pow_ne_zero (n.factorization p) (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hdiv : (∏ p ∈ n.primeFactors, (1 + (f p : ℝ)⁻¹)) *
        (∏ p ∈ n.primeFactors, (f p : ℝ)) = ∏ p ∈ n.primeFactors, (1 + (f p : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hfp : (f p : ℝ) ≠ 0 := by
        exact_mod_cast pow_ne_zero (n.factorization p) (Nat.prime_of_mem_primeFactors hp).ne_zero
      field_simp [hfp]
      ring
    exact mul_right_cancel₀ hden (hdiv.trans hreal)
  · dsimp only
    rw [Finset.prod_image (fun p hp q hq h => hinj hp hq h)]
    exact hself

lemma finite_of_v2_le (B : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.factorization 2 ≤ B}.Finite := by
  have hfin : (⋃ k ∈ Finset.range (B + 3),
      {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => finite_of_primeFactors_card k
  refine hfin.subset ?_
  rintro n ⟨hn, hle⟩
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hcard_eq : (n.primeFactors.erase 2).card + 1 = n.primeFactors.card :=
    Finset.card_erase_add_one h2mem
  have hodd := card_odd_le_a_add_one hn
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
  exact ⟨n.primeFactors.card, by omega, hn, rfl⟩

/- ### Section 3: 5-adic parity dichotomy and quadratic-residue cofactor rigidity -/

lemma one_add_even_pow_mod_eight {q e : ℕ} (hq : Odd q) (he : Even e) :
    (1 + q ^ e) % 8 = 2 := by
  obtain ⟨m, rfl⟩ := he
  obtain ⟨t, rfl⟩ := hq
  have hsq : (2 * t + 1) ^ 2 % 8 = 1 := by
    have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    rw [this]
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self t
    omega
  have hpow : ∀ k : ℕ, (2 * t + 1) ^ (2 * k) % 8 = 1 := by
    intro k
    rw [pow_mul]
    induction k with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih, hsq]
  have hm := hpow m
  rw [show m + m = 2 * m by omega]
  omega

lemma five_pow_mod_four (e : ℕ) : 5 ^ e % 4 = 1 := by
  induction e with
  | zero => simp
  | succ i ih => rw [pow_succ, Nat.mul_mod, ih]

lemma five_pow_odd_mod_three {e : ℕ} (he : Odd e) : 5 ^ e % 3 = 2 := by
  obtain ⟨k, rfl⟩ := he
  have hsq : 5 ^ 2 % 3 = 1 := by decide
  induction k with
  | zero => decide
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add, Nat.mul_mod, ih, hsq]

lemma five_pow_even_mod_three {e : ℕ} (he : Even e) : 5 ^ e % 3 = 1 := by
  obtain ⟨k, rfl⟩ := he
  rw [← two_mul, pow_mul]
  have hsq : 5 ^ 2 % 3 = 1 := by decide
  induction k with
  | zero => simp
  | succ j ih => rw [pow_succ, Nat.mul_mod, ih, hsq]

lemma prime_mod_four_eq_one_of_dvd_one_add_sq {q x : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hdvd : q ∣ 1 + x ^ 2) : q % 4 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hzero : ((1 + x ^ 2 : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff (1 + x ^ 2) q).mpr hdvd
  have hsq : (-1 : ZMod q) = (x : ZMod q) * (x : ZMod q) := by
    push_cast at hzero
    linear_combination -hzero
  have hne3 : q % 4 ≠ 3 :=
    ZMod.exists_sq_eq_neg_one_iff.mp ⟨(x : ZMod q), hsq⟩
  obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq2
  omega

lemma prime_ge_thirteen_of_mod4_one_ne_five {q : ℕ}
    (hq : q.Prime) (hm4 : q % 4 = 1) (hne5 : q ≠ 5) : 13 ≤ q := by
  have h2 : 2 ≤ q := hq.two_le
  have hnot9 : ¬ Nat.Prime 9 := by decide
  by_contra hlt
  have hcases : q = 9 := by omega
  exact hnot9 (hcases ▸ hq)

lemma half_one_add_five_pow_dvd {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h5m : 5 ∈ n.primeFactors) :
    (1 + 5 ^ n.factorization 5) / 2 ∣ n := by
  have hdvd2n : 1 + 5 ^ n.factorization 5 ∣ 2 * n := by
    rw [← prod_unitary_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ h5m
  have hmod4 := five_pow_mod_four (n.factorization 5)
  have h2mul : 2 * ((1 + 5 ^ n.factorization 5) / 2) = 1 + 5 ^ n.factorization 5 := by omega
  rw [← h2mul] at hdvd2n
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd2n

lemma coprime_half_one_add_five_pow_thirty {e : ℕ}
    (he2 : 2 ≤ e) (hmod8 : (1 + 5 ^ e) % 8 = 2) (hmod3 : 5 ^ e % 3 = 1) :
    Nat.Coprime ((1 + 5 ^ e) / 2) 30 := by
  have hhalf_dvd : (1 + 5 ^ e) / 2 ∣ 1 + 5 ^ e := ⟨2, by omega⟩
  have hcop2 : Nat.Coprime ((1 + 5 ^ e) / 2) 2 := by
    rw [Nat.coprime_two_right]
    exact ⟨(1 + 5 ^ e) / 4, by omega⟩
  have hcop3 : Nat.Coprime ((1 + 5 ^ e) / 2) 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h3
    have h3' : 3 ∣ 1 + 5 ^ e := dvd_trans h3 hhalf_dvd
    omega
  have hcop5 : Nat.Coprime ((1 + 5 ^ e) / 2) 5 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)]
    intro h5
    have h5' : 5 ∣ 1 + 5 ^ e := dvd_trans h5 hhalf_dvd
    have h5pow : 5 ∣ 5 ^ e := dvd_pow_self 5 (by omega)
    omega
  have hcop6 : Nat.Coprime ((1 + 5 ^ e) / 2) 6 := by
    simpa using hcop2.mul_right hcop3
  simpa using hcop6.mul_right hcop5

lemma prime_of_dvd_half_one_add_five_pow {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h5ev : Even (n.factorization 5))
    (hhalf_dvd_n : (1 + 5 ^ n.factorization 5) / 2 ∣ n)
    (hmod8 : (1 + 5 ^ n.factorization 5) % 8 = 2)
    (hcop30 : Nat.Coprime ((1 + 5 ^ n.factorization 5) / 2) 30) :
    ∀ q : ℕ, q.Prime → q ∣ (1 + 5 ^ n.factorization 5) / 2 →
      q ∈ n.primeFactors ∧ q % 4 = 1 ∧ 13 ≤ q := by
  intro q hqp hqdvd
  have hqn : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hqp, dvd_trans hqdvd hhalf_dvd_n, hn.2.ne'⟩
  have hhalf_dvd : (1 + 5 ^ n.factorization 5) / 2 ∣ 1 + 5 ^ n.factorization 5 := ⟨2, by omega⟩
  have hqdvd_full : q ∣ 1 + 5 ^ n.factorization 5 := dvd_trans hqdvd hhalf_dvd
  have hqne2 : q ≠ 2 := by
    intro h2
    subst h2
    have := Nat.dvd_gcd hqdvd (by decide : 2 ∣ 30)
    rw [hcop30.gcd_eq_one] at this
    omega
  have hqne5 : q ≠ 5 := by
    intro h5
    subst h5
    have := Nat.dvd_gcd hqdvd (by decide : 5 ∣ 30)
    rw [hcop30.gcd_eq_one] at this
    omega
  obtain ⟨m, hm⟩ := h5ev
  have hqdvd_sq : q ∣ 1 + (5 ^ m) ^ 2 := by
    have hsq : 1 + (5 ^ m) ^ 2 = 1 + 5 ^ n.factorization 5 := by
      rw [← pow_mul, mul_comm, two_mul, ← hm]
    rw [hsq]
    exact hqdvd_full
  have hqm4 : q % 4 = 1 := prime_mod_four_eq_one_of_dvd_one_add_sq hqp hqne2 hqdvd_sq
  have hq13 : 13 ≤ q := prime_ge_thirteen_of_mod4_one_ne_five hqp hqm4 hqne5
  exact ⟨hqn, hqm4, hq13⟩

/- ### Section 4: Mod-5 and mod-10 exponent obstructions for the 5-free regime -/

lemma even_of_mod5_four {p e : ℕ} (hp : p % 5 = 4) (hpow : p ^ e % 5 ≠ 4) : Even e := by
  by_contra hnot
  obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hnot
  have hsq : p ^ 2 % 5 = 1 := by simp [sq, Nat.mul_mod, hp]
  have hmod : ∀ m : ℕ, p ^ (2 * m + 1) % 5 = 4 := by
    intro m
    induction m with
    | zero => simpa using hp
    | succ j ih =>
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add, Nat.mul_mod, ih, hsq]
  exact hpow (hmod k)

lemma mod4_ne_two_of_mod5_two_or_three {p e : ℕ}
    (hp : p % 5 = 2 ∨ p % 5 = 3) (hpow : p ^ e % 5 ≠ 4) : e % 4 ≠ 2 := by
  intro he
  have hsq : p ^ 2 % 5 = 4 := by
    rcases hp with h2 | h3
    · simp [sq, Nat.mul_mod, h2]
    · simp [sq, Nat.mul_mod, h3]
  have hf : p ^ 4 % 5 = 1 := by
    have h4 : p ^ 4 = p ^ 2 * p ^ 2 := by ring
    simp [h4, Nat.mul_mod, hsq]
  have h4k : ∀ k : ℕ, (p ^ 4) ^ k % 5 = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih, hf]
  have heq : e = 4 * (e / 4) + 2 := by omega
  have hval : p ^ e % 5 = 4 := by
    rw [heq, pow_add, pow_mul, Nat.mul_mod, h4k (e / 4), hsq]
  exact hpow hval

/- ### Section 5: Assembly -/

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R11.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine (finite_of_v2_le (max A1 (max A2 A3))).subset ?_
  rintro n ⟨hn, hbranch⟩
  have h2dvd : 2 ∣ n := two_dvd_of_isUnitaryPerfect hn
  have h12a : 1 + 2 ^ n.factorization 2 ∣ n := one_add_two_pow_dvd hn
  have hodd_card : (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 :=
    card_odd_le_a_add_one hn
  refine ⟨hn, ?_⟩
  by_cases h5 : 5 ∣ n
  · have h5p : Nat.Prime 5 := by decide
    have h5m : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h5p, h5, hn.2.ne'⟩
    have h5ge1 : 1 ≤ n.factorization 5 :=
      (h5p.dvd_iff_one_le_factorization hn.2.ne').mp h5
    have hhalf_dvd_n : (1 + 5 ^ n.factorization 5) / 2 ∣ n := half_one_add_five_pow_dvd hn h5m
    rcases Nat.even_or_odd (n.factorization 5) with h5ev | h5odd
    · have h5ge2 : 2 ≤ n.factorization 5 := by
        obtain ⟨k, hk⟩ := h5ev
        omega
      have h25 : 25 ∣ n := by
        have := (h5p.pow_dvd_iff_le_factorization hn.2.ne').mpr h5ge2
        simpa using this
      have h50 : 50 ∣ n := by
        have := (by decide : Nat.Coprime 2 25).mul_dvd_of_dvd_of_dvd h2dvd h25
        simpa using this
      have hmod8 : (1 + 5 ^ n.factorization 5) % 8 = 2 :=
        one_add_even_pow_mod_eight (by decide) h5ev
      have hmod3 : 5 ^ n.factorization 5 % 3 = 1 := five_pow_even_mod_three h5ev
      have hcop30 : Nat.Coprime ((1 + 5 ^ n.factorization 5) / 2) 30 :=
        coprime_half_one_add_five_pow_thirty h5ge2 hmod8 hmod3
      have hprim := prime_of_dvd_half_one_add_five_pow hn h5ev hhalf_dvd_n hmod8 hcop30
      have h25pow : 25 ≤ 5 ^ n.factorization 5 := by
        calc
          25 = 5 ^ 2 := by norm_num
          _ ≤ 5 ^ n.factorization 5 := Nat.pow_le_pow_right (by decide) h5ge2
      have hne1 : (1 + 5 ^ n.factorization 5) / 2 ≠ 1 := by omega
      set q := ((1 + 5 ^ n.factorization 5) / 2).minFac
      have hqp : q.Prime := Nat.minFac_prime hne1
      have hqdvd : q ∣ (1 + 5 ^ n.factorization 5) / 2 := Nat.minFac_dvd _
      obtain ⟨hqn, hqm4, hq13⟩ := hprim q hqp hqdvd
      have hqwit : ∃ q ∈ n.primeFactors,
          q ∣ (1 + 5 ^ n.factorization 5) / 2 ∧ q % 4 = 1 ∧ 13 ≤ q :=
        ⟨q, hqn, hqdvd, hqm4, hq13⟩
      exact (hA2 n hn h50 h5ev h5ge2 hmod8 hhalf_dvd_n hcop30 hprim hqwit h12a hodd_card).trans
        ((le_max_left A2 A3).trans (le_max_right A1 _))
    · have hmod4 : (1 + 5 ^ n.factorization 5) % 4 = 2 := by
        have := five_pow_mod_four (n.factorization 5)
        omega
      have h3full : 3 ∣ 1 + 5 ^ n.factorization 5 := by
        have := five_pow_odd_mod_three h5odd
        omega
      have h3half : 3 ∣ (1 + 5 ^ n.factorization 5) / 2 := by
        have h2mul : 2 * ((1 + 5 ^ n.factorization 5) / 2) = 1 + 5 ^ n.factorization 5 := by omega
        rw [← h2mul] at h3full
        exact (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3full
      have h3dvd : 3 ∣ n := dvd_trans h3half hhalf_dvd_n
      have h6dvd : 6 ∣ n := by
        have := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2dvd h3dvd
        simpa using this
      have h30dvd : 30 ∣ n := by
        have := (by decide : Nat.Coprime 6 5).mul_dvd_of_dvd_of_dvd h6dvd h5
        simpa using this
      exact (hA1 n hn h5 h5odd h30dvd hmod4 h3half hhalf_dvd_n h12a hodd_card).trans
        (le_max_left A1 _)
  · rcases hbranch with h5' | ⟨ha4_pad, hamod4_pad, hmod5⟩
    · exact absurd h5' h5
    · have hpad : padicValNat 2 n = n.factorization 2 :=
        (Nat.factorization_def n Nat.prime_two).symm
      rw [hpad] at ha4_pad hamod4_pad
      have hmod5_4 : ∀ p ∈ n.primeFactors, p % 5 = 4 →
          Even (n.factorization p) ∧ (1 + p ^ n.factorization p) % 8 = 2 := by
        intro p hp hp4
        have hp2 : p ≠ 2 := by omega
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hev := even_of_mod5_four hp4 (hmod5 p hp hp2)
        exact ⟨hev, one_add_even_pow_mod_eight (hpp.odd_of_ne_two hp2) hev⟩
      have hmod5_23 : ∀ p ∈ n.primeFactors, p ≠ 2 → (p % 5 = 2 ∨ p % 5 = 3) →
          n.factorization p % 4 ≠ 2 := by
        intro p hp hp2 hp23
        exact mod4_ne_two_of_mod5_two_or_three hp23 (hmod5 p hp hp2)
      have hsimple10 : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 →
          p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 := by
        intro p hp hp2 hp1
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hne5 : p ≠ 5 := fun h => h5 (h ▸ Nat.dvd_of_mem_primeFactors hp)
        have hndvd5 : ¬ 5 ∣ p := fun h =>
          hne5 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hpp).mp h).symm
        have hmod5_ne0 : p % 5 ≠ 0 := fun h => hndvd5 (Nat.dvd_of_mod_eq_zero h)
        have hmod5_ne4 : p % 5 ≠ 4 := by
          have := hmod5 p hp hp2
          simpa [hp1] using this
        obtain ⟨k, hk⟩ := hpp.odd_of_ne_two hp2
        omega
      exact (hA3 n hn h5 ha4_pad hamod4_pad h12a hodd_card hmod5 hmod5_4 hmod5_23 hsimple10).trans
        ((le_max_right A2 A3).trans (le_max_right A1 _))

end OMA.R_Erdos1052_erdos_1052_R11_H2_R1
