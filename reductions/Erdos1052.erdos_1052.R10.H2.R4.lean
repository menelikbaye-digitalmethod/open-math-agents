import OMAReductions.R_Erdos1052_erdos_1052_R10
import Mathlib.Tactic

-- Reduction Erdos1052.erdos_1052.R10.H2.R4 of step Erdos1052.erdos_1052.R10.H2
-- Credit: @JustinFleenor

/-!
# `5`-Adic Valuation Conservation, Unconditional Mod-10 Exclusion, and `5`-Divisibility Split (`R10.H2.R4`)

Reduces `OMA.R_Erdos1052_erdos_1052_R10.H2` (finiteness of unitary perfect numbers with
`5 ≤ padicValNat 2 n`) along the `5`-adic dichotomy (`5 ∣ n` vs `¬ 5 ∣ n`), completely orthogonal
to `3`-divisibility / Frei trichotomy and small-cluster harmonic reductions:

Unconditionally proved below:
1. Full unitary-divisor Euler product `prod_eq_two_mul`, Subbarao–Warren support bound
   `card_primeFactors_le` (`n.primeFactors.card ≤ padicValNat 2 n + 2`), and fixed-support
   finiteness `finite_card_primeFactors` — reducing `.Finite` directly to bounding `padicValNat 2 n`.
2. Exact `5`-adic valuation conservation `val_five_balance` in the `5 ∣ n` branch:
   `n.factorization 5 = (1 + 2 ^ padicValNat 2 n).factorization 5 + ∑ p ∈ (n.primeFactors.erase 2).erase 5, (1 + p ^ n.factorization p).factorization 5`.
3. Unconditional mod-4 and mod-10 exclusion `not_five_dvd_mod_ten` in the `¬ 5 ∣ n` branch:
   every unitary perfect `n` coprime to `5` satisfies `padicValNat 2 n % 4 ≠ 2` and forces every
   odd prime power `p ^ n.factorization p` (`p ∈ n.primeFactors.erase 2`) into `{1, 3, 7} (mod 10)`.

This splits `R10.H2` into:
- `H1`: in the `5 ∣ n` branch, `1 ≤ n.factorization 5` and the count of odd primes `p ∉ {2, 5}`
  with `p ^ v_p(n) % 5 = 4` plus `(if v_2(n) % 4 = 2 then 1 else 0)` is at most `n.factorization 5`.
- `H2`: uniform `2`-adic exponent bound `padicValNat 2 n ≤ A₁` on the `5 ∣ n` branch (`5 ≤ v_2(n)`).
- `H3`: uniform `2`-adic exponent bound `padicValNat 2 n ≤ A₂` on the `¬ 5 ∣ n` branch (`5 ≤ v_2(n)`,
  `v_2(n) % 4 ≠ 2`, and odd prime powers restricted to `{1, 3, 7} (mod 10)`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R10_H2_R4

open scoped Classical BigOperators

/-- `5`-adic prime-count cap for unitary perfect numbers divisible by `5` with `5 ≤ padicValNat 2 n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ padicValNat 2 n → 5 ∣ n →
    n.factorization 5 =
      (1 + 2 ^ padicValNat 2 n).factorization 5 +
        ∑ p ∈ (n.primeFactors.erase 2).erase 5, (1 + p ^ n.factorization p).factorization 5 →
    1 ≤ n.factorization 5 ∧
    (((n.primeFactors.erase 2).erase 5).filter
        (fun p => p ^ n.factorization p % 5 = 4)).card +
      (if padicValNat 2 n % 4 = 2 then 1 else 0) ≤ n.factorization 5

/-- Core (`5 ∣ n` branch): uniform `2`-adic valuation bound `padicValNat 2 n ≤ A₁` given
`5 ≤ padicValNat 2 n`, exact `5`-adic valuation conservation, and the `H1` prime-count cap. -/
def H2 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ padicValNat 2 n → 5 ∣ n →
    1 ≤ n.factorization 5 →
    n.factorization 5 =
      (1 + 2 ^ padicValNat 2 n).factorization 5 +
        ∑ p ∈ (n.primeFactors.erase 2).erase 5, (1 + p ^ n.factorization p).factorization 5 →
    (((n.primeFactors.erase 2).erase 5).filter
        (fun p => p ^ n.factorization p % 5 = 4)).card +
      (if padicValNat 2 n % 4 = 2 then 1 else 0) ≤ n.factorization 5 →
    padicValNat 2 n ≤ A₁

/-- Core (`¬ 5 ∣ n` branch): uniform `2`-adic valuation bound `padicValNat 2 n ≤ A₂` given
`5 ≤ padicValNat 2 n`, `padicValNat 2 n % 4 ≠ 2`, and `{1, 3, 7} (mod 10)` odd prime-power rigidity. -/
def H3 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ padicValNat 2 n → ¬ 5 ∣ n →
    padicValNat 2 n % 4 ≠ 2 →
    (∀ p ∈ n.primeFactors.erase 2,
      p ^ n.factorization p % 10 = 1 ∨
        p ^ n.factorization p % 10 = 3 ∨
        p ^ n.factorization p % 10 = 7) →
    padicValNat 2 n ≤ A₂

theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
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

theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [← Finset.sum_erase_add _ _ (self_mem_udiv hpos.ne'), ← proper_eq_erase, hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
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

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈
      Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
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

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

theorem finite_finsets_prod_one_add_inv (k : ℕ) : ∀ r : ℝ,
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

theorem finite_card_primeFactors (k : ℕ) :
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
  have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  refine ⟨n.primeFactors.image (fun p => p ^ n.factorization p), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hk]
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · rw [Finset.prod_image hinj]
    have hterm : ∀ p ∈ n.primeFactors, (1 + (((p ^ n.factorization p : ℕ)) : ℝ)⁻¹) =
        ((1 : ℝ) + (p : ℝ) ^ n.factorization p) / ((p : ℝ) ^ n.factorization p) := by
      intro p hp
      have : (0 : ℝ) < (p : ℝ) ^ n.factorization p := by
        have := (Nat.prime_of_mem_primeFactors hp).pos
        positivity
      push_cast; field_simp; ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, hS, hR]
    field_simp
  · show ∏ q ∈ n.primeFactors.image (fun p => p ^ n.factorization p), q = n
    rw [Finset.prod_image hinj, hself]

theorem card_odd_primeFactors_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1 := by
  have hpos : 0 < n := h.2
  have h1 := prod_eq_two_mul h
  have hev : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2), 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hp1).odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact hpo.pow.add_one
  have hdvd : 2 ^ (n.primeFactors.filter (fun p => p ≠ 2)).card ∣ 2 * n := by
    rw [← h1, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hev).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hle
  omega

theorem card_primeFactors_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors.card ≤ padicValNat 2 n + 2 := by
  have hT := card_odd_primeFactors_le h
  have hsub : n.primeFactors ⊆ insert 2 (n.primeFactors.filter (fun p => p ≠ 2)) := by
    intro p hp
    by_cases h2 : p = 2
    · simp [h2]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, h2⟩)
  calc n.primeFactors.card
      ≤ (insert 2 (n.primeFactors.filter (fun p => p ≠ 2))).card := Finset.card_le_card hsub
    _ ≤ (n.primeFactors.filter (fun p => p ≠ 2)).card + 1 := Finset.card_insert_le _ _
    _ ≤ padicValNat 2 n + 2 := by omega

/-- Exact `5`-adic valuation conservation for unitary perfect numbers divisible by `5`. -/
theorem val_five_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha5 : 5 ≤ padicValNat 2 n) (h5 : 5 ∣ n) :
    n.factorization 5 =
      (1 + 2 ^ padicValNat 2 n).factorization 5 +
        ∑ p ∈ (n.primeFactors.erase 2).erase 5, (1 + p ^ n.factorization p).factorization 5 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega), hn0⟩
  have hp5 : Nat.Prime 5 := by decide
  have h5mem : 5 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨hp5, h5, hn0⟩⟩
  have hprod := prod_eq_two_mul h
  have hnz : ∀ r ∈ n.primeFactors, 1 + r ^ n.factorization r ≠ 0 := fun _ _ => by positivity
  have hf := congrArg (fun x => x.factorization 5) hprod
  rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply,
    Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2), zero_add] at hf
  rw [← Finset.add_sum_erase _ _ h2mem, ← Finset.add_sum_erase _ _ h5mem] at hf
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hf5_zero : (1 + 5 ^ n.factorization 5).factorization 5 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have he_pos : 0 < n.factorization 5 := hp5.factorization_pos_of_dvd hn0 h5
    have hpow : 5 ∣ 5 ^ n.factorization 5 := dvd_pow_self 5 he_pos.ne'
    exact hp5.not_dvd_one ((Nat.dvd_add_iff_left hpow).mpr hd)
  rw [hf2, hf5_zero, zero_add] at hf
  exact hf.symm

/-- Unconditional mod-4 and mod-10 rigidity for unitary perfect numbers not divisible by `5`. -/
theorem not_five_dvd_mod_ten {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha5 : 5 ≤ padicValNat 2 n) (h5 : ¬ 5 ∣ n) :
    padicValNat 2 n % 4 ≠ 2 ∧
    ∀ p ∈ n.primeFactors.erase 2,
      p ^ n.factorization p % 10 = 1 ∨
        p ^ n.factorization p % 10 = 3 ∨
        p ^ n.factorization p % 10 = 7 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega), hn0⟩
  have hprod := prod_eq_two_mul h
  have hp5 : Nat.Prime 5 := by decide
  have hnot_factor_dvd : ∀ r ∈ n.primeFactors, ¬ 5 ∣ 1 + r ^ n.factorization r := by
    intro r hr hd5
    have hd_prod : 1 + r ^ n.factorization r ∣ 2 * n := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem _ hr
    have hd_2n : 5 ∣ 2 * n := hd5.trans hd_prod
    rcases hp5.dvd_mul.mp hd_2n with h52 | h5n
    · exact absurd h52 (by decide)
    · exact h5 h5n
  refine ⟨?_, ?_⟩
  · intro hmod2
    have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    let q := padicValNat 2 n / 4
    have ha_eq : padicValNat 2 n = 4 * q + 2 := by
      have := Nat.div_add_mod (padicValNat 2 n) 4
      omega
    have hpow4 : (2 ^ 4) ^ q % 5 = 1 := by
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [pow_succ, Nat.mul_mod, ih]
        decide
    have hd5 : 5 ∣ 1 + 2 ^ n.factorization 2 := by
      rw [hf2, ha_eq, pow_add, pow_mul]
      refine Nat.dvd_of_mod_eq_zero ?_
      rw [Nat.add_mod, Nat.mul_mod, hpow4]
      decide
    exact hnot_factor_dvd 2 h2mem hd5
  · intro p hp
    obtain ⟨hp_ne2, hp_mem⟩ := Finset.mem_erase.mp hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_odd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp_ne2).pow
    have hmod2 : p ^ n.factorization p % 2 = 1 := Nat.odd_iff.mp hp_odd
    have hmod5_ne4 : p ^ n.factorization p % 5 ≠ 4 := by
      intro h4
      apply hnot_factor_dvd p hp_mem
      refine Nat.dvd_of_mod_eq_zero ?_
      rw [Nat.add_mod, h4]
    have hmod5_ne0 : p ^ n.factorization p % 5 ≠ 0 := by
      intro h0
      have hd5_pow : 5 ∣ p ^ n.factorization p := Nat.dvd_of_mod_eq_zero h0
      have hd5_p : 5 ∣ p := hp5.dvd_of_dvd_pow hd5_pow
      exact h5 (hd5_p.trans (Nat.dvd_of_mem_primeFactors hp_mem))
    have hdm10 := Nat.div_add_mod (p ^ n.factorization p) 10
    have hlt10 : p ^ n.factorization p % 10 < 10 := Nat.mod_lt _ (by norm_num)
    omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R10.H2 := by
  intro h1 h2 h3
  obtain ⟨A₁, hA₁⟩ := h2
  obtain ⟨A₂, hA₂⟩ := h3
  refine ((Set.finite_Iic (max A₁ A₂ + 2)).biUnion fun k _ => finite_card_primeFactors k).subset ?_
  rintro n ⟨hn, ha5⟩
  have ha_le : padicValNat 2 n ≤ max A₁ A₂ := by
    by_cases h5 : 5 ∣ n
    · have hbal5 := val_five_balance hn ha5 h5
      obtain ⟨hv5_pos, hcap5⟩ := h1 n hn ha5 h5 hbal5
      exact (hA₁ n hn ha5 h5 hv5_pos hbal5 hcap5).trans (le_max_left A₁ A₂)
    · obtain ⟨hmod4, hmod10⟩ := not_five_dvd_mod_ten hn ha5 h5
      exact (hA₂ n hn ha5 h5 hmod4 hmod10).trans (le_max_right A₁ A₂)
  exact Set.mem_biUnion (x := n.primeFactors.card)
    (Set.mem_Iic.mpr ((card_primeFactors_le hn).trans (Nat.add_le_add_right ha_le 2))) ⟨hn, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R10_H2_R4
