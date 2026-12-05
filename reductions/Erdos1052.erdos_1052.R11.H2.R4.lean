import OMAReductions.R_Erdos1052_erdos_1052_R11
import Mathlib.Tactic

-- Reduction Erdos1052.erdos_1052.R11.H2.R4 of step Erdos1052.erdos_1052.R11.H2
-- Credit: @JustinFleenor

/-!
# Exact `5`-Adic Valuation Balance, Mod-10 Exponent Rigidity, and `v_2(n)` Reduction (`R11.H2.R4`)

Reduces `OMA.R_Erdos1052_erdos_1052_R11.H2` (finiteness of unitary perfect numbers that are either
divisible by `5` or lie in the `5`-free congruence family with `4 ≤ padicValNat 2 n`) to separate
`2`-adic valuation bounds `padicValNat 2 n ≤ A` on the `5 ∣ n` family and the `5 ∤ n` family:

Unconditionally proved below:
1. Full unitary-divisor product formula `prod_eq_two_mul`, Subbarao–Warren support bound
   `card_primeFactors_le` (`n.primeFactors.card ≤ padicValNat 2 n + 2`), and fixed-support
   finiteness `finite_card_primeFactors` — reducing `.Finite` directly to `padicValNat 2 n ≤ A`.
2. Exact `5`-adic valuation conservation `val_five_balance`: for every unitary perfect number `n`
   divisible by `5`,
   `n.factorization 5 = (1 + 2 ^ padicValNat 2 n).factorization 5 + ∑ p ∈ (n.primeFactors.erase 2).erase 5, (1 + p ^ n.factorization p).factorization 5`.

This splits `R11.H2` into:
- `H1`: in the `5 ∣ n` branch, `padicValNat 2 n % 4 = 2 ↔ 5 ∣ 2 ^ padicValNat 2 n + 1`, and the
  count of primes `p ∉ {2, 5}` with `p ^ v_p(n) % 5 = 4` plus `(if a % 4 = 2 then 1 else 0)` is
  at most `n.factorization 5`.
- `H2`: in the `5 ∤ n` branch, every odd prime power `p ^ e ∥ n` lies in `{1, 3, 7} (mod 10)`,
  excluding `e % 4 = 2` whenever `p % 5 ∈ {2, 3}` and forcing `Even e` whenever `p % 5 = 4`.
- `H3`: uniform `2`-adic exponent bound `padicValNat 2 n ≤ A₁` on the `5 ∣ n` branch equipped with
  exact `5`-adic valuation balance and the `H1` prime-count cap.
- `H4`: uniform `2`-adic exponent bound `padicValNat 2 n ≤ A₂` on the `5 ∤ n` branch equipped with
  the `H2` mod-10 and exponent-parity rigidity.
-/

namespace OMA.R_Erdos1052_erdos_1052_R11_H2_R4

open scoped Classical BigOperators

/-- `5`-adic prime-count cap and `2 ^ a + 1` mod-4 characterization for `5 ∣ n` unitary perfects. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ∣ n →
    n.factorization 5 =
      (1 + 2 ^ padicValNat 2 n).factorization 5 +
        ∑ p ∈ (n.primeFactors.erase 2).erase 5, (1 + p ^ n.factorization p).factorization 5 →
    1 ≤ n.factorization 5 ∧
    (padicValNat 2 n % 4 = 2 ↔ 5 ∣ 2 ^ padicValNat 2 n + 1) ∧
    (((n.primeFactors.erase 2).erase 5).filter
        (fun p => p ^ n.factorization p % 5 = 4)).card +
      (if padicValNat 2 n % 4 = 2 then 1 else 0) ≤ n.factorization 5

/-- Mod-10 prime-power classification and exponent congruence restrictions when `5 ∤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 5 ≠ 4) →
    ∀ p ∈ n.primeFactors.erase 2,
      (p ^ n.factorization p % 10 = 1 ∨
        p ^ n.factorization p % 10 = 3 ∨
        p ^ n.factorization p % 10 = 7) ∧
      ((p % 5 = 2 ∨ p % 5 = 3) → n.factorization p % 4 ≠ 2) ∧
      (p % 5 = 4 → Even (n.factorization p))

/-- Core (`5 ∣ n` branch): uniform `2`-adic valuation bound `padicValNat 2 n ≤ A₁` given exact
`5`-adic valuation conservation and the mod-5 prime-count cap. -/
def H3 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ∣ n →
    1 ≤ n.factorization 5 →
    n.factorization 5 =
      (1 + 2 ^ padicValNat 2 n).factorization 5 +
        ∑ p ∈ (n.primeFactors.erase 2).erase 5, (1 + p ^ n.factorization p).factorization 5 →
    (((n.primeFactors.erase 2).erase 5).filter
        (fun p => p ^ n.factorization p % 5 = 4)).card +
      (if padicValNat 2 n % 4 = 2 then 1 else 0) ≤ n.factorization 5 →
    padicValNat 2 n ≤ A₁

/-- Core (`5 ∤ n` branch): uniform `2`-adic valuation bound `padicValNat 2 n ≤ A₂` given
`4 ≤ padicValNat 2 n`, `padicValNat 2 n % 4 ≠ 2`, and mod-10 / exponent-parity rigidity. -/
def H4 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 5 ∣ n →
    4 ≤ padicValNat 2 n → padicValNat 2 n % 4 ≠ 2 →
    (∀ p ∈ n.primeFactors.erase 2,
      (p ^ n.factorization p % 10 = 1 ∨
        p ^ n.factorization p % 10 = 3 ∨
        p ^ n.factorization p % 10 = 7) ∧
      ((p % 5 = 2 ∨ p % 5 = 3) → n.factorization p % 4 ≠ 2) ∧
      (p % 5 = 4 → Even (n.factorization p))) →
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

theorem one_le_padicValNat_two {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n := by
  by_contra hlt
  have ha0 : padicValNat 2 n = 0 := by omega
  have hn0 : n ≠ 0 := h.2.ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnot2 : ¬ 2 ∣ n := by
    rcases (padicValNat.eq_zero_iff (p := 2) (n := n)).mp ha0 with h21 | h0 | hnd
    · norm_num at h21
    · exact absurd h0 hn0
    · exact hnd
  have h2notmem : 2 ∉ n.primeFactors := fun hm => hnot2 (Nat.dvd_of_mem_primeFactors hm)
  have hfilt : n.primeFactors.filter (fun p => p ≠ 2) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    rintro hp rfl
    exact h2notmem hp
  have hcard : n.primeFactors.card ≤ 1 := by
    have hc := card_odd_primeFactors_le h
    rwa [hfilt, ha0] at hc
  have hbal := prod_eq_two_mul h
  interval_cases hkc : n.primeFactors.card
  · rw [Finset.card_eq_zero.mp hkc, Finset.prod_empty] at hbal
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hkc
    have hself := prod_primeFactors_pow_self hn0
    rw [hp, Finset.prod_singleton] at hbal hself
    have hn1 : n = 1 := by omega
    subst hn1
    simp at hkc

/-- Exact `5`-adic valuation balance for unitary perfect numbers divisible by `5`. -/
theorem val_five_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h5 : 5 ∣ n) :
    n.factorization 5 =
      (1 + 2 ^ padicValNat 2 n).factorization 5 +
        ∑ p ∈ (n.primeFactors.erase 2).erase 5, (1 + p ^ n.factorization p).factorization 5 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have ha1 := one_le_padicValNat_two h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha1, hn0⟩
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R11.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨A₁, hA₁⟩ := h3
  obtain ⟨A₂, hA₂⟩ := h4
  refine ((Set.finite_Iic (max A₁ A₂ + 2)).biUnion fun k _ => finite_card_primeFactors k).subset ?_
  rintro n ⟨hn, hbranch⟩
  have ha_le : padicValNat 2 n ≤ max A₁ A₂ := by
    by_cases h5 : 5 ∣ n
    · have hbal5 := val_five_balance hn h5
      obtain ⟨hv5_pos, _, hcap5⟩ := h1 n hn h5 hbal5
      exact (hA₁ n hn h5 hv5_pos hbal5 hcap5).trans (le_max_left A₁ A₂)
    · rcases hbranch with h5' | ⟨ha4, hmod4, hno4⟩
      · exact absurd h5' h5
      · have hmod10 := h2 n hn h5 hno4
        exact (hA₂ n hn h5 ha4 hmod4 hmod10).trans (le_max_right A₁ A₂)
  exact Set.mem_biUnion (x := n.primeFactors.card)
    (Set.mem_Iic.mpr ((card_primeFactors_le hn).trans (Nat.add_le_add_right ha_le 2))) ⟨hn, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R11_H2_R4
