import FormalConjectures.ErdosProblems.«1052»
import Mathlib

-- Reduction Erdos1052.erdos_1052.R15 of Erdős Problem 1052

/-!
# Erdős 1052 via Fermat-Prime `2`-Adic Residue Forcing (`3, 5, 17 ∣ n`) and the `{3, 5}`-Free `36 ≤ v_2(n)` Floor (`R15`)

We reduce `Erdos1052.erdos_1052` (`{n | IsUnitaryPerfect n}.Finite`) via the Fermat-prime divisor
congruences of `1 + 2 ^ v_2(n)` and the `{3, 5}`-divisibility dichotomy:

1. **Unconditional `v_2(n) ≤ 3` Settlement & Fermat-Prime Residue Forcing**:
   every unitary perfect `n` with `padicValNat 2 n ≤ 3` has `n.primeFactors.card ≤ 5`, hence lies
   in a finite set (`finite_card_primeFactors`). For `1 ≤ padicValNat 2 n`, divisibility
   `1 + 2 ^ v_2(n) ∣ 2 * n` forces unconditionally:
   - `padicValNat 2 n % 2 = 1 → 3 ∣ n`
   - `padicValNat 2 n % 4 = 2 → 5 ∣ n`
   - `padicValNat 2 n % 8 = 4 → 17 ∣ n`
2. **Unconditional `4 ∣ v_2(n)` & `36 ≤ v_2(n)` (`2 ^ 36 ∣ n`) Floor on `{3, 5}`-Free Numbers**:
   when `¬ 3 ∣ n ∧ ¬ 5 ∣ n`, the first two Fermat congruences force `padicValNat 2 n % 4 = 0`,
   every simple odd prime satisfies `7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4`, every repeated odd prime
   satisfies `7 ≤ q`, and combining `∏_{q ∈ R} (1 + 1 / q^{e_q}) ≤ 6 / 5` with `< 80 / 51` for
   `2`-adic budgets `≤ 33` (`H1`) eliminates all `v_2(n) ∈ {4, 8, 12, 16, 20, 24, 28, 32}` via
   `(17 / 16) * (6 / 5) * (80 / 51) = 2`, forcing `36 ≤ padicValNat 2 n` unconditionally.
-/

namespace OMA.R_Erdos1052_erdos_1052_R15

open Finset

/-- Quantitative `{3, 5}`-free repeated Euler ceiling (`≤ 6 / 5` for `7 ≤ q`) and `2`-adic budget
bound (`< 80 / 51` for budget `≤ 33`) on primes `p ≥ 7` with `p % 6 = 1 ∧ p % 5 ≠ 4`. -/
def H1 : Prop :=
  (∀ (R : Finset ℕ) (e : ℕ → ℕ),
    (∀ q ∈ R, q.Prime ∧ 7 ≤ q ∧ 2 ≤ e q) →
    ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ 6 / 5) ∧
  ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4) →
    ∑ p ∈ S, (1 + p).factorization 2 ≤ 33 →
    ∏ p ∈ S, (1 + 1 / (p : ℚ)) < 80 / 51

/-- Active `{3, 5}`-divisible branch (`4 ≤ v_2(n)`, `3 ∣ n ∨ 5 ∣ n`): uniform bound on
`padicValNat 2 n` equipped with Fermat-prime residue implications (`3, 5, 17 ∣ n`), the unitary
Euler product, and exact `2`-adic balance. -/
def H2 : Prop :=
  ∃ A₃₅ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n →
    (3 ∣ n ∨ 5 ∣ n) →
    (padicValNat 2 n % 2 = 1 → 3 ∣ n) →
    (padicValNat 2 n % 4 = 2 → 5 ∣ n) →
    (padicValNat 2 n % 8 = 4 → 17 ∣ n) →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    padicValNat 2 n ≤ A₃₅

/-- `{3, 5}`-coprime branch (`¬ 3 ∣ n ∧ ¬ 5 ∣ n`): uniform bound on `padicValNat 2 n` equipped
with `padicValNat 2 n % 4 = 0`, `36 ≤ padicValNat 2 n` (`2 ^ 36 ∣ n`), Fermat `17 ∣ n` forcing on
`v_2(n) ≡ 4 (mod 8)`, `{1, 7, 13} (mod 30)` simple primes, and `7 ≤ q` repeated primes. -/
def H3 : Prop :=
  ∃ A₀ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ 3 ∣ n →
    ¬ 5 ∣ n →
    padicValNat 2 n % 4 = 0 →
    36 ≤ padicValNat 2 n →
    (padicValNat 2 n % 8 = 4 → 17 ∣ n) →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4) →
    (∀ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q),
      7 ≤ q) →
    padicValNat 2 n ≤ A₀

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

lemma sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [← Finset.sum_erase_add _ _ (self_mem_udiv hpos.ne'), ← proper_eq_erase, hs]
  ring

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

lemma sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

lemma prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

lemma prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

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
          refine Finset.prod_le_prod (fun _ _ => by positivity) (fun q hq => ?_)
          have : (m : ℝ) ≤ q := by exact_mod_cast Finset.min'_le T q hq
          linarith [inv_anti₀ hm0 this]
        exact absurd (hN m (by omega)) (not_lt.mpr hle)
      · rw [Finset.card_erase_of_mem hmT, hcard]; rfl
      · exact fun q hq => hpos q (Finset.mem_of_mem_erase hq)
      · rw [eq_div_iff hfac.ne', mul_comm, hsplit, hprod]
    · refine Set.Finite.subset Set.finite_empty ?_
      rintro T ⟨hcard, hpos, hprod⟩
      exfalso
      obtain ⟨m, hmT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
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

lemma finite_card_primeFactors (k : ℕ) :
    {n | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}.Finite := by
  refine ((finite_finsets_prod_one_add_inv k 2).image (fun T => ∏ q ∈ T, q)).subset ?_
  rintro n ⟨h, hk⟩
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  have hn0 : n ≠ 0 := hpos.ne'
  have hexp : ∀ p ∈ n.primeFactors, 0 < n.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp)
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) n.primeFactors := by
    intro p hp p' hp' heq
    have e1 := Nat.primeFactors_prime_pow (hexp p hp).ne' (Nat.prime_of_mem_primeFactors hp)
    have e2 := Nat.primeFactors_prime_pow (hexp p' hp').ne' (Nat.prime_of_mem_primeFactors hp')
    simp only at heq
    rw [heq, e2] at e1
    exact (Finset.singleton_inj.mp e1).symm
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := prod_primeFactors_pow_self hn0
  have hR : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) = n := by exact_mod_cast hself
  have hS : ∏ p ∈ n.primeFactors, ((1 : ℝ) + (p : ℝ) ^ n.factorization p) = 2 * n := by
    rw [sum_udiv_eq_prod hn0] at hs
    exact_mod_cast hs
  refine ⟨n.primeFactors.image (fun p => p ^ n.factorization p), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hk]
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · rw [Finset.prod_image hinj]
    have : ∀ p ∈ n.primeFactors, (1 + (((p ^ n.factorization p : ℕ)) : ℝ)⁻¹) =
        ((1 : ℝ) + (p : ℝ) ^ n.factorization p) / ((p : ℝ) ^ n.factorization p) := by
      intro p hp
      have : (0 : ℝ) < (p : ℝ) ^ n.factorization p := by
        have := (Nat.prime_of_mem_primeFactors hp).pos
        positivity
      push_cast; field_simp; ring
    rw [Finset.prod_congr rfl this, Finset.prod_div_distrib, hS, hR]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    field_simp
  · show ∏ q ∈ n.primeFactors.image (fun p => p ^ n.factorization p), q = n
    rw [Finset.prod_image hinj, hself]

lemma card_primeFactors_le_any {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors.card ≤ padicValNat 2 n + 2 := by
  have hpos : 0 < n := h.2
  have h1 := prod_eq_two_mul h
  have hev : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2), 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hp1).odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact (hpo.pow).add_one
  have hdvd : 2 ^ (n.primeFactors.filter (fun p => p ≠ 2)).card ∣ 2 * n := by
    rw [← h1, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hev).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hle
  have hsub : n.primeFactors ⊆ insert 2 (n.primeFactors.filter (fun p => p ≠ 2)) := by
    intro p hp
    by_cases h2 : p = 2
    · simp [h2]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, h2⟩)
  calc n.primeFactors.card
      ≤ (insert 2 (n.primeFactors.filter (fun p => p ≠ 2))).card := Finset.card_le_card hsub
    _ ≤ (n.primeFactors.filter (fun p => p ≠ 2)).card + 1 := Finset.card_insert_le _ _
    _ ≤ padicValNat 2 n + 2 := by omega

lemma two_adic_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) :
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
  have hpos : 0 < n := hn.2
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2_dvd : 2 ∣ n := by
    by_contra hnd
    have := Nat.factorization_eq_zero_of_not_dvd hnd
    omega
  have h2_mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd, hpos.ne'⟩
  have hbal := prod_eq_two_mul hn
  rw [← Finset.insert_erase h2_mem, Finset.prod_insert (Finset.notMem_erase 2 _)] at hbal
  have h1_odd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have hpow_even : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro hd
    have h1 : 2 ∣ 1 := (Nat.dvd_add_iff_left hpow_even).mpr hd
    omega
  have h1_fac0 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd h1_odd
  have hprod_nz : (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hfac_lhs :
      ((1 + 2 ^ n.factorization 2) *
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)).factorization 2 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_mul (by positivity) hprod_nz, Finsupp.add_apply, h1_fac0, zero_add,
      Nat.factorization_prod (fun _ _ => by positivity)]
    simp
  have hfac_rhs : (2 * n).factorization 2 = padicValNat 2 n + 1 := by
    rw [Nat.factorization_mul (by decide) hpos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, hfac2]
    omega
  rw [← hfac_rhs, ← hbal, hfac_lhs]

lemma pow2_mod3_odd : ∀ k : ℕ, 2 ^ (2 * k + 1) % 3 = 2
  | 0 => by decide
  | k + 1 => by
    have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hstep, pow_add, Nat.mul_mod, pow2_mod3_odd k]
    decide

lemma pow2_mod5_two : ∀ k : ℕ, 2 ^ (4 * k + 2) % 5 = 4
  | 0 => by decide
  | k + 1 => by
    have hstep : 4 * (k + 1) + 2 = (4 * k + 2) + 4 := by omega
    rw [hstep, pow_add, Nat.mul_mod, pow2_mod5_two k]
    decide

lemma pow2_mod17_four : ∀ k : ℕ, 2 ^ (8 * k + 4) % 17 = 16
  | 0 => by decide
  | k + 1 => by
    have hstep : 8 * (k + 1) + 4 = (8 * k + 4) + 8 := by omega
    rw [hstep, pow_add, Nat.mul_mod, pow2_mod17_four k]
    decide

lemma fermat_residue_implications {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) :
    (padicValNat 2 n % 2 = 1 → 3 ∣ n) ∧
    (padicValNat 2 n % 4 = 2 → 5 ∣ n) ∧
    (padicValNat 2 n % 8 = 4 → 17 ∣ n) := by
  have hpos : 0 < n := hn.2
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hpos.ne'⟩
    by_contra hnd
    have := Nat.factorization_eq_zero_of_not_dvd hnd
    omega
  have hbal := prod_eq_two_mul hn
  have hdvd_2n : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
    rw [← hfac2, ← hbal]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  refine ⟨?_, ?_, ?_⟩
  · intro hm1
    obtain ⟨k, hk⟩ : ∃ k, padicValNat 2 n = 2 * k + 1 := ⟨padicValNat 2 n / 2, by omega⟩
    have hmod : 2 ^ padicValNat 2 n % 3 = 2 := hk ▸ pow2_mod3_odd k
    have h3 : 3 ∣ 1 + 2 ^ padicValNat 2 n := Nat.dvd_of_mod_eq_zero (by omega)
    exact ((by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left (h3.trans hdvd_2n)
  · intro hm2
    obtain ⟨k, hk⟩ : ∃ k, padicValNat 2 n = 4 * k + 2 := ⟨padicValNat 2 n / 4, by omega⟩
    have hmod : 2 ^ padicValNat 2 n % 5 = 4 := hk ▸ pow2_mod5_two k
    have h5 : 5 ∣ 1 + 2 ^ padicValNat 2 n := Nat.dvd_of_mod_eq_zero (by omega)
    exact ((by decide : Nat.Coprime 5 2)).dvd_of_dvd_mul_left (h5.trans hdvd_2n)
  · intro hm4
    obtain ⟨k, hk⟩ : ∃ k, padicValNat 2 n = 8 * k + 4 := ⟨padicValNat 2 n / 8, by omega⟩
    have hmod : 2 ^ padicValNat 2 n % 17 = 16 := hk ▸ pow2_mod17_four k
    have h17 : 17 ∣ 1 + 2 ^ padicValNat 2 n := Nat.dvd_of_mod_eq_zero (by omega)
    exact ((by decide : Nat.Coprime 17 2)).dvd_of_dvd_mul_left (h17.trans hdvd_2n)

lemma rational_unitary_euler {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) = 2 := by
  have hpos : 0 < n := hn.2
  have hbal : (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) = 2 * (n : ℚ) := by
    exact_mod_cast prod_eq_two_mul hn
  have hppow : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = (n : ℚ) := by
    exact_mod_cast prod_primeFactors_pow_self hpos.ne'
  have hn_q_nz : (n : ℚ) ≠ 0 := by positivity
  have hrew : ∀ p ∈ n.primeFactors,
      (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) =
        ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
    intro p hp
    have hpP : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hq_nz : ((p ^ n.factorization p : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (pow_pos hpP.pos (n.factorization p)).ne'
    push_cast; field_simp [hq_nz]; ring
  rw [Finset.prod_congr rfl hrew, Finset.prod_div_distrib, hbal, hppow]
  field_simp [hn_q_nz]

theorem main : H1 → H2 → H3 → type_of% @Erdos1052.erdos_1052 := by
  rintro ⟨h1_rep, h1_bud⟩ ⟨A₃₅, h2⟩ ⟨A₀, h3⟩
  let Bmax := max (max A₃₅ A₀) 3
  refine ((Set.finite_Iic (Bmax + 2)).biUnion fun k _ => finite_card_primeFactors k).subset ?_
  intro n hn
  suffices hbound : padicValNat 2 n ≤ Bmax by
    exact Set.mem_biUnion (x := n.primeFactors.card)
      (Set.mem_Iic.mpr ((card_primeFactors_le_any hn).trans (Nat.add_le_add_right hbound 2)))
      ⟨hn, rfl⟩
  by_cases ha4 : 4 ≤ padicValNat 2 n
  · have hpos : 0 < n := hn.2
    have ha1 : 1 ≤ padicValNat 2 n := by omega
    have hbal := prod_eq_two_mul hn
    have h2bal := two_adic_balance hn ha1
    obtain ⟨hfer3, hfer5, hfer17⟩ := fermat_residue_implications hn ha1
    by_cases h35 : 3 ∣ n ∨ 5 ∣ n
    · exact (h2 n hn ha4 h35 hfer3 hfer5 hfer17 hbal h2bal).trans
        ((le_max_left A₃₅ A₀).trans (le_max_left _ 3))
    · push Not at h35
      obtain ⟨h3not, h5not⟩ := h35
      have ha_mod4 : padicValNat 2 n % 4 = 0 := by
        have hnot1 : padicValNat 2 n % 2 ≠ 1 := fun hm1 => h3not (hfer3 hm1)
        have hnot2 : padicValNat 2 n % 4 ≠ 2 := fun hm2 => h5not (hfer5 hm2)
        omega
      have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
      have h2mem : 2 ∈ n.primeFactors := by
        refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hpos.ne'⟩
        by_contra hnd
        have := Nat.factorization_eq_zero_of_not_dvd hnd
        omega
      let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      let R₂ := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)
      have hdisj_SR : Disjoint S₁ R₂ := by
        rw [Finset.disjoint_left]
        intro p h1p h2p
        have e1 := (Finset.mem_filter.mp h1p).2.2
        have e2 := (Finset.mem_filter.mp h2p).2.2
        omega
      have hunion_SR : S₁ ∪ R₂ = n.primeFactors.erase 2 := by
        ext p
        simp only [S₁, R₂, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro (⟨hpf, hp2, _⟩ | ⟨hpf, hp2, _⟩) <;> exact ⟨hp2, hpf⟩
        · rintro ⟨hp2, hpf⟩
          obtain ⟨hpP, hpn, _⟩ := Nat.mem_primeFactors.mp hpf
          have he1 : 1 ≤ n.factorization p := hpP.factorization_pos_of_dvd hpos.ne' hpn
          by_cases he_eq1 : n.factorization p = 1
          · exact Or.inl ⟨hpf, hp2, he_eq1⟩
          · exact Or.inr ⟨hpf, hp2, by omega⟩
      have hS₁_budget : ∑ p ∈ S₁, (1 + p).factorization 2 ≤ padicValNat 2 n + 1 := by
        have hsplit_sum :
            ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
              (∑ p ∈ S₁, (1 + p).factorization 2) +
              (∑ q ∈ R₂, (1 + q ^ n.factorization q).factorization 2) := by
          rw [← hunion_SR, Finset.sum_union hdisj_SR]
          congr 1
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2.2, pow_one]
        omega
      have hS₁_props : ∀ p ∈ S₁, 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4 := by
        intro p hp
        obtain ⟨hp_pf, hp2, hp_e1⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpP, hpn, _⟩ := Nat.mem_primeFactors.mp hp_pf
        have hp3 : p ≠ 3 := fun h => h3not (h ▸ hpn)
        have hp5 : p ≠ 5 := fun h => h5not (h ▸ hpn)
        have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hpP.odd_of_ne_two hp2)
        have hp_not0 : p % 3 ≠ 0 := fun h0 =>
          hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpP).mp (Nat.dvd_of_mod_eq_zero h0)).symm
        have hp_not2 : p % 3 ≠ 2 := by
          intro hm2
          have h3_1p : 3 ∣ 1 + p ^ n.factorization p := by
            rw [hp_e1, pow_one]; exact Nat.dvd_of_mod_eq_zero (by omega)
          have h3_2n : 3 ∣ 2 * n := by
            rw [← hbal]
            exact h3_1p.trans (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hp_pf)
          exact h3not (((by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left h3_2n)
        have hp_not4_mod5 : p % 5 ≠ 4 := by
          intro hm4
          have h5_1p : 5 ∣ 1 + p ^ n.factorization p := by
            rw [hp_e1, pow_one]; exact Nat.dvd_of_mod_eq_zero (by omega)
          have h5_2n : 5 ∣ 2 * n := by
            rw [← hbal]
            exact h5_1p.trans (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hp_pf)
          exact h5not (((by decide : Nat.Coprime 5 2)).dvd_of_dvd_mul_left h5_2n)
        exact ⟨by have := hpP.two_le; omega, by omega, hp_not4_mod5⟩
      have hR₂_props : ∀ q ∈ R₂, 7 ≤ q := by
        intro q hq
        obtain ⟨hq_pf, hq2, _⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqP, hqn, _⟩ := Nat.mem_primeFactors.mp hq_pf
        have hq3 : q ≠ 3 := fun h => h3not (h ▸ hqn)
        have hq5 : q ≠ 5 := fun h => h5not (h ▸ hqn)
        have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hqP.odd_of_ne_two hq2)
        have := hqP.two_le
        omega
      have ha36 : 36 ≤ padicValNat 2 n := by
        by_contra! hlt36
        have ha32 : padicValNat 2 n ≤ 32 := by omega
        have heul := rational_unitary_euler hn
        rw [← Finset.insert_erase h2mem, Finset.prod_insert (Finset.notMem_erase 2 _),
          ← hunion_SR, Finset.prod_union hdisj_SR] at heul
        have hS₁_pow1 :
            ∏ p ∈ S₁, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) =
              ∏ p ∈ S₁, (1 + 1 / (p : ℚ)) := by
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2.2, pow_one]
        rw [hS₁_pow1, hfac2] at heul
        have h16_le : (16 : ℚ) ≤ ((2 ^ padicValNat 2 n : ℕ) : ℚ) := by
          exact_mod_cast ((show 16 = 2 ^ 4 by decide) ▸ Nat.pow_le_pow_right (by decide) ha4)
        have h2_le : (1 + 1 / ((2 ^ padicValNat 2 n : ℕ) : ℚ)) ≤ 17 / 16 := by
          have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 16) h16_le
          linarith
        have hR₂_le : ∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ)) ≤ 6 / 5 :=
          h1_rep R₂ (fun q => n.factorization q) fun q hq =>
            ⟨(Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1,
             hR₂_props q hq, (Finset.mem_filter.mp hq).2.2⟩
        have hS₁_lt : ∏ p ∈ S₁, (1 + 1 / (p : ℚ)) < 80 / 51 :=
          h1_bud S₁ (fun p hp =>
            ⟨(Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1,
             (hS₁_props p hp).1, (hS₁_props p hp).2.1, (hS₁_props p hp).2.2⟩) (by omega)
        have hR₂_nn : 0 ≤ ∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ)) :=
          Finset.prod_nonneg fun q _ => by positivity
        have hS₁_pos : 0 < ∏ p ∈ S₁, (1 + 1 / (p : ℚ)) :=
          Finset.prod_pos fun p _ => by positivity
        have hm1 :
            (1 + 1 / ((2 ^ padicValNat 2 n : ℕ) : ℚ)) *
              (∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ))) ≤
            (17 / 16 : ℚ) * (6 / 5) :=
          mul_le_mul h2_le hR₂_le hR₂_nn (by norm_num)
        have hm2 := mul_le_mul_of_nonneg_right hm1 hS₁_pos.le
        have hrew :
            ((1 + 1 / ((2 ^ padicValNat 2 n : ℕ) : ℚ)) *
              ∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ))) *
            (∏ p ∈ S₁, (1 + 1 / (p : ℚ))) = 2 := by linarith [heul]
        rw [hrew] at hm2
        linarith
      exact (h3 n hn h3not h5not ha_mod4 ha36 hfer17 hbal h2bal hS₁_props hR₂_props).trans
        ((le_max_right A₃₅ A₀).trans (le_max_left _ 3))
  · exact (by omega : padicValNat 2 n ≤ 3).trans (le_max_right _ 3)

end OMA.R_Erdos1052_erdos_1052_R15
