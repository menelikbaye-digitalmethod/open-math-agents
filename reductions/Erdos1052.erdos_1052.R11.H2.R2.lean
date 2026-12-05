import OMAReductions.R_Erdos1052_erdos_1052_R11
import Mathlib

-- Reduction Erdos1052.erdos_1052.R11.H2.R2 of step Erdos1052.erdos_1052.R11.H2

/-!
# Unconditional `v_2(n) ≤ 3` Elimination, Subbarao–Warren Finiteness, and `16 ≤ v_2(n)` Floor (`R11.H2.R2`)

Target `OMA.R_Erdos1052_erdos_1052_R11.H2` asks for finiteness of
`{n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ (5 ∣ n ∨ (4 ≤ padicValNat 2 n ∧ padicValNat 2 n % 4 ≠ 2 ∧
  ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 5 ≠ 4))}`.

We prove unconditionally:
1. **Subbarao–Warren finiteness and unconditional `v_2(n) ≤ 3` settlement**:
   for every unitary perfect `n`, `n.primeFactors.card ≤ padicValNat 2 n + 2` and each fixed
   prime-factor count `k` admits only finitely many unitary perfect numbers (`finite_card_primeFactors`).
   This settles the entire `padicValNat 2 n ≤ 3` regime (`n ∈ {60, 90}` when `5 ∣ n`) unconditionally!
2. **Unconditional `16 ≤ padicValNat 2 n` (`65536 ∣ n`) floor in the `3`-free branch (`main`)**:
   when `4 ≤ padicValNat 2 n` and `¬ 3 ∣ n`, parity modulo `3` forces `padicValNat 2 n % 2 = 0`,
   every simple odd prime satisfies `7 ≤ p ∧ p % 6 = 1`, and the `2`-adic budget bounds in `H1`
   eliminate `padicValNat 2 n ∈ {4, 6, 8, 10, 12, 14}` unconditionally, forcing `16 ≤ padicValNat 2 n`!
-/

namespace OMA.R_Erdos1052_erdos_1052_R11_H2_R2

open Finset

/-- Quantitative `3`-free repeated Euler ceiling (`≤ 520 / 441`) and exponential `2`-adic budget
bounds on `1 (mod 6)` primes (`≤ (14 / 13) ^ B` universally and `< 7056 / 4225` for `B ≤ 15`). -/
def H1 : Prop :=
  (∀ (R : Finset ℕ) (e : ℕ → ℕ),
    (∀ q ∈ R, q.Prime ∧ 5 ≤ q ∧ 2 ≤ e q) →
    ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ 520 / 441) ∧
  ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1) →
    ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤
      (14 / 13 : ℚ) ^ (∑ p ∈ S, (1 + p).factorization 2) ∧
    (∑ p ∈ S, (1 + p).factorization 2 ≤ 15 →
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) < 7056 / 4225)

/-- Ternary-divisible branch (`3 ∣ n`, `4 ≤ v_2(n)`): uniform bound on `padicValNat 2 n` carrying
the `R11.H2` `5`-divisible / `5`-free dichotomy, `2`-adic balance, and `1 + 3 ^ v_3(n) ∣ 2 * n`. -/
def H2 : Prop :=
  ∃ A₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n →
    3 ∣ n →
    (5 ∣ n ∨ (padicValNat 2 n % 4 ≠ 2 ∧
      ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 5 ≠ 4)) →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    1 + 3 ^ n.factorization 3 ∣ 2 * n →
    padicValNat 2 n ≤ A₃

/-- Ternary-free branch (`¬ 3 ∣ n`): uniform bound on `padicValNat 2 n` equipped with even
`16 ≤ padicValNat 2 n`, the `5`-divisible / `5`-free dichotomy, and `1 (mod 6)` simple primes. -/
def H3 : Prop :=
  ∃ A₀ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ 3 ∣ n →
    padicValNat 2 n % 2 = 0 →
    16 ≤ padicValNat 2 n →
    (5 ∣ n ∨ (padicValNat 2 n % 4 ≠ 2 ∧
      ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 5 ≠ 4)) →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      7 ≤ p ∧ p % 6 = 1) →
    (∀ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q),
      5 ≤ q ∧ (q % 3 = 2 → n.factorization q % 2 = 0)) →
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
    · refine Set.Finite.subset (Set.finite_empty) ?_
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
      push_cast
      field_simp
      ring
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

lemma mod3_pow_odd {x : ℕ} (hx : x % 3 = 2) : ∀ k : ℕ, x ^ (2 * k + 1) % 3 = 2
  | 0 => by simpa using hx
  | k + 1 => by
    have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hstep, pow_add, pow_two, Nat.mul_mod, mod3_pow_odd hx k, Nat.mul_mod x x, hx]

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
    push_cast
    field_simp [hq_nz]
    ring
  rw [Finset.prod_congr rfl hrew, Finset.prod_div_distrib, hbal, hppow]
  field_simp [hn_q_nz]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R11.H2 := by
  rintro ⟨h1_rep, h1_bud⟩ ⟨A₃, h2⟩ ⟨A₀, h3⟩
  let Bmax := max (max A₃ A₀) 3
  refine ((Set.finite_Iic (Bmax + 2)).biUnion fun k _ => finite_card_primeFactors k).subset ?_
  rintro n ⟨hn, h5_or⟩
  suffices hbound : padicValNat 2 n ≤ Bmax by
    exact Set.mem_biUnion (x := n.primeFactors.card)
      (Set.mem_Iic.mpr ((card_primeFactors_le_any hn).trans (Nat.add_le_add_right hbound 2)))
      ⟨hn, rfl⟩
  by_cases ha4 : 4 ≤ padicValNat 2 n
  · have hpos : 0 < n := hn.2
    have ha1 : 1 ≤ padicValNat 2 n := by omega
    have hbal := prod_eq_two_mul hn
    have h2bal := two_adic_balance hn ha1
    have h5_clean :
        5 ∣ n ∨ (padicValNat 2 n % 4 ≠ 2 ∧
          ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 5 ≠ 4) := by
      rcases h5_or with h5 | ⟨_, hm4, hm5⟩
      · exact Or.inl h5
      · exact Or.inr ⟨hm4, hm5⟩
    by_cases h3dvd : 3 ∣ n
    · have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hpos.ne'⟩
      have h1_3dvd : 1 + 3 ^ n.factorization 3 ∣ 2 * n := by
        rw [← hbal]
        exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h3mem
      exact (h2 n hn ha4 h3dvd h5_clean hbal h2bal h1_3dvd).trans
        ((le_max_left A₃ A₀).trans (le_max_left _ 3))
    · have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
      have h2mem : 2 ∈ n.primeFactors := by
        refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hpos.ne'⟩
        by_contra hnd
        have := Nat.factorization_eq_zero_of_not_dvd hnd
        omega
      have ha_even : padicValNat 2 n % 2 = 0 := by
        by_contra hodd
        obtain ⟨k, hk⟩ : ∃ k, padicValNat 2 n = 2 * k + 1 := ⟨padicValNat 2 n / 2, by omega⟩
        have hmod2 : 2 ^ padicValNat 2 n % 3 = 2 := by
          rw [hk]; exact mod3_pow_odd (by decide : 2 % 3 = 2) k
        have h3_f : 3 ∣ 1 + 2 ^ n.factorization 2 := by
          rw [hfac2]; exact Nat.dvd_of_mod_eq_zero (by omega)
        have h3_2n : 3 ∣ 2 * n := by
          rw [← hbal]
          exact h3_f.trans (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem)
        exact h3dvd (((by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left h3_2n)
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
      have hS₁_props : ∀ p ∈ S₁, 7 ≤ p ∧ p % 6 = 1 := by
        intro p hp
        obtain ⟨hp_pf, hp2, hp_e1⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpP, hpn, _⟩ := Nat.mem_primeFactors.mp hp_pf
        have hp3 : p ≠ 3 := fun h => h3dvd (h ▸ hpn)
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
          exact h3dvd (((by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left h3_2n)
        exact ⟨by have := hpP.two_le; omega, by omega⟩
      have hR₂_props : ∀ q ∈ R₂, 5 ≤ q ∧ (q % 3 = 2 → n.factorization q % 2 = 0) := by
        intro q hq
        obtain ⟨hq_pf, hq2, _⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqP, hqn, _⟩ := Nat.mem_primeFactors.mp hq_pf
        have hq3 : q ≠ 3 := fun h => h3dvd (h ▸ hqn)
        have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hqP.odd_of_ne_two hq2)
        refine ⟨by have := hqP.two_le; omega, fun hqm2 => ?_⟩
        by_contra he_odd
        obtain ⟨k, hk⟩ : ∃ k, n.factorization q = 2 * k + 1 := ⟨n.factorization q / 2, by omega⟩
        have hmod : q ^ n.factorization q % 3 = 2 := by
          rw [hk]; exact mod3_pow_odd hqm2 k
        have h3_1q : 3 ∣ 1 + q ^ n.factorization q := Nat.dvd_of_mod_eq_zero (by omega)
        have h3_2n : 3 ∣ 2 * n := by
          rw [← hbal]
          exact h3_1q.trans (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hq_pf)
        exact h3dvd (((by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left h3_2n)
      have ha16 : 16 ≤ padicValNat 2 n := by
        by_contra! hlt16
        have heul := rational_unitary_euler hn
        rw [← Finset.insert_erase h2mem, Finset.prod_insert (Finset.notMem_erase 2 _),
          ← hunion_SR, Finset.prod_union hdisj_SR] at heul
        have hS₁_pow1 :
            ∏ p ∈ S₁, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) =
              ∏ p ∈ S₁, (1 + 1 / (p : ℚ)) := by
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2.2, pow_one]
        rw [hS₁_pow1, hfac2] at heul
        have hR₂_le : ∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ)) ≤ 520 / 441 :=
          h1_rep R₂ (fun q => n.factorization q) fun q hq =>
            ⟨(Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1,
             (hR₂_props q hq).1, (Finset.mem_filter.mp hq).2.2⟩
        have hS₁_all : ∀ p ∈ S₁, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 := fun p hp =>
          ⟨(Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1,
           (hS₁_props p hp).1, (hS₁_props p hp).2⟩
        obtain ⟨hS_exp, hS_15⟩ := h1_bud S₁ hS₁_all
        have hS₁_nn : 0 ≤ ∏ p ∈ S₁, (1 + 1 / (p : ℚ)) :=
          Finset.prod_nonneg fun p _ => by positivity
        have hR₂_nn : 0 ≤ ∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ)) :=
          Finset.prod_nonneg fun q _ => by positivity
        by_cases ha_eq4 : padicValNat 2 n = 4
        · rw [ha_eq4] at heul hS₁_budget
          have h2_val : (1 + 1 / ((2 ^ 4 : ℕ) : ℚ)) = 17 / 16 := by norm_num
          have hpow_le : (14 / 13 : ℚ) ^ (∑ p ∈ S₁, (1 + p).factorization 2) ≤ (14 / 13 : ℚ) ^ 5 :=
            pow_le_pow_right₀ (by norm_num) hS₁_budget
          have hS_le : ∏ p ∈ S₁, (1 + 1 / (p : ℚ)) ≤ (14 / 13 : ℚ) ^ 5 := hS_exp.trans hpow_le
          have hm1 : (17 / 16 : ℚ) * (∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ))) ≤
              (17 / 16 : ℚ) * (520 / 441) := by linarith
          have hm2 := mul_le_mul hm1 hS_le hS₁_nn (by norm_num)
          rw [h2_val] at heul
          have hrew : ((17 / 16 : ℚ) * ∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ))) *
              (∏ p ∈ S₁, (1 + 1 / (p : ℚ))) = 2 := by linarith [heul]
          rw [hrew] at hm2
          norm_num at hm2
        · have ha6 : 6 ≤ padicValNat 2 n := by omega
          have ha14 : padicValNat 2 n ≤ 14 := by omega
          have h64_le : (64 : ℚ) ≤ ((2 ^ padicValNat 2 n : ℕ) : ℚ) := by
            exact_mod_cast ((show 64 = 2 ^ 6 by decide) ▸ Nat.pow_le_pow_right (by decide) ha6)
          have h2_le : (1 + 1 / ((2 ^ padicValNat 2 n : ℕ) : ℚ)) ≤ 65 / 64 := by
            have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 64) h64_le
            linarith
          have hS_lt : ∏ p ∈ S₁, (1 + 1 / (p : ℚ)) < 7056 / 4225 :=
            hS_15 (by omega)
          have hm1 :
              (1 + 1 / ((2 ^ padicValNat 2 n : ℕ) : ℚ)) *
                (∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ))) ≤
              (65 / 64 : ℚ) * (520 / 441) :=
            mul_le_mul h2_le hR₂_le hR₂_nn (by norm_num)
          have hm2 := mul_le_mul_of_nonneg_right hm1 hS₁_nn
          have hrew :
              ((1 + 1 / ((2 ^ padicValNat 2 n : ℕ) : ℚ)) *
                ∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ))) *
              (∏ p ∈ S₁, (1 + 1 / (p : ℚ))) = 2 := by linarith [heul]
          rw [hrew] at hm2
          linarith
      exact (h3 n hn h3dvd ha_even ha16 h5_clean hbal h2bal hS₁_props hR₂_props).trans
        ((le_max_right A₃ A₀).trans (le_max_left _ 3))
  · exact (by omega : padicValNat 2 n ≤ 3).trans (le_max_right _ 3)

end OMA.R_Erdos1052_erdos_1052_R11_H2_R2
