import OMAReductions.R_oeis_a306631_R1
import Mathlib

namespace OMA.P_oeis_a306631_R1_H1

open Complex Real Filter Topology BigOperators Finset Set
open scoped PowerSeries.WithPiTopology

/-! ### Section 1: Partition generating function, pentagonal identity, and Dedekind eta transform -/

private abbrev partCard (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- Partition generating function as a formal power series over `R`. -/
private noncomputable def partFPS (R : Type*) [CommRing R] : PowerSeries R :=
  Nat.Partition.genFun (fun _ _ => (1 : R))

private lemma coeff_partFPS (R : Type*) [CommRing R] (n : ℕ) :
    (partFPS R).coeff n = (partCard n : R) := by
  simp [partFPS, partCard, Nat.Partition.coeff_genFun]

private lemma genFun_factor_mul_one_sub (R : Type*) [CommRing R] (i : ℕ) :
    let _ : TopologicalSpace R := ⊥
    ((1 : PowerSeries R) + ∑' j : ℕ, (1 : R) • (PowerSeries.X : PowerSeries R) ^ ((i + 1) * (j + 1))) *
      (1 - PowerSeries.X ^ (i + 1)) = 1 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  let a : PowerSeries R :=
    1 + ∑' j : ℕ, (1 : R) • (PowerSeries.X : PowerSeries R) ^ ((i + 1) * (j + 1))
  have ha_coeff : ∀ d : ℕ, a.coeff d = if i + 1 ∣ d then (1 : R) else 0 := by
    intro d
    have hsum : HasSum (fun j : ℕ => (1 : R) • (PowerSeries.X : PowerSeries R) ^ ((i + 1) * (j + 1)))
        (∑' j : ℕ, (1 : R) • (PowerSeries.X : PowerSeries R) ^ ((i + 1) * (j + 1))) :=
      (Nat.Partition.summable_genFun_term (fun _ _ => (1 : R)) i).hasSum
    have hc : HasSum (fun j : ℕ => ((PowerSeries.X : PowerSeries R) ^ ((i + 1) * (j + 1))).coeff d)
        ((∑' j : ℕ, (1 : R) • (PowerSeries.X : PowerSeries R) ^ ((i + 1) * (j + 1))).coeff d) := by
      have h1 := hsum.map (PowerSeries.coeff d) (PowerSeries.WithPiTopology.continuous_coeff R d)
      convert h1 using 1
      ext j
      simp
    change (1 : PowerSeries R).coeff d +
        (∑' j : ℕ, (1 : R) • (PowerSeries.X : PowerSeries R) ^ ((i + 1) * (j + 1))).coeff d =
      if i + 1 ∣ d then 1 else 0
    by_cases hd0 : d = 0
    · subst hd0
      have hz : ∀ j : ℕ, ((PowerSeries.X : PowerSeries R) ^ ((i + 1) * (j + 1))).coeff 0 = 0 := by
        intro j
        rw [PowerSeries.coeff_X_pow]
        simp
      have hc0 : HasSum (fun _ : ℕ => (0 : R))
          ((∑' j : ℕ, (1 : R) • (PowerSeries.X : PowerSeries R) ^ ((i + 1) * (j + 1))).coeff 0) := by
        simpa [hz] using hc
      rw [hc0.unique (hasSum_zero (α := R) (β := ℕ))]
      simp
    · rw [PowerSeries.coeff_one, if_neg hd0, zero_add]
      by_cases hdvd : i + 1 ∣ d
      · obtain ⟨k, hk⟩ := hdvd
        have hk0 : k ≠ 0 := by
          intro h
          rw [h, mul_zero] at hk
          exact hd0 hk
        have hsingle : HasSum
            (fun j : ℕ => ((PowerSeries.X : PowerSeries R) ^ ((i + 1) * (j + 1))).coeff d) 1 := by
          convert hasSum_ite_eq (k - 1) (1 : R) using 1
          ext j
          rw [PowerSeries.coeff_X_pow]
          by_cases hj : j = k - 1
          · subst hj
            have h1 : k - 1 + 1 = k := by omega
            rw [if_pos rfl, if_pos (by rw [h1, ← hk])]
          · rw [if_neg hj, if_neg]
            intro heq
            apply hj
            have h1 : (i + 1) * (j + 1) = (i + 1) * k := heq.symm.trans hk
            have h2 : j + 1 = k := mul_left_cancel₀ (Nat.succ_ne_zero i) h1
            omega
        rw [if_pos ⟨k, hk⟩]
        exact hc.unique hsingle
      · have hz : ∀ j : ℕ, ((PowerSeries.X : PowerSeries R) ^ ((i + 1) * (j + 1))).coeff d = 0 := by
          intro j
          rw [PowerSeries.coeff_X_pow, if_neg]
          intro heq
          exact hdvd ⟨j + 1, heq⟩
        rw [if_neg hdvd]
        have hc0 : HasSum (fun _ : ℕ => (0 : R))
            ((∑' j : ℕ, (1 : R) • (PowerSeries.X : PowerSeries R) ^ ((i + 1) * (j + 1))).coeff d) := by
          simpa [hz] using hc
        exact hc0.unique (hasSum_zero (α := R) (β := ℕ))
  ext d
  change (a * (1 - PowerSeries.X ^ (i + 1))).coeff d = (1 : PowerSeries R).coeff d
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', ha_coeff d]
  by_cases hd0 : d = 0
  · subst hd0
    simp
  · rw [PowerSeries.coeff_one, if_neg hd0]
    by_cases hle : i + 1 ≤ d
    · rw [if_pos hle, ha_coeff (d - (i + 1))]
      have hiff : (i + 1 ∣ d) ↔ (i + 1 ∣ d - (i + 1)) := by
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨k - 1, ?_⟩
          have : 1 ≤ k := by
            rcases k with _ | k
            · simp at hk; omega
            · omega
          zify [hle, this]
          have hk' : (d : ℤ) = ((i + 1 : ℕ) : ℤ) * (k : ℤ) := by exact_mod_cast hk
          linarith
        · rintro ⟨k, hk⟩
          refine ⟨k + 1, ?_⟩
          have hk' : d - (i + 1) = (i + 1) * k := hk
          have h1 : d = (i + 1) * k + (i + 1) := by omega
          linarith
      by_cases hdvd : i + 1 ∣ d
      · simp [hdvd, hiff.mp hdvd]
      · simp [hdvd, mt hiff.mpr hdvd]
    · rw [if_neg hle, sub_zero, if_neg]
      intro hdvd
      exact hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hdvd)

private lemma partFPS_mul_pentagonalSeries (R : Type*) [CommRing R] :
    partFPS R * PowerSeries.pentagonalSeries R = 1 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have h1 := Nat.Partition.hasProd_genFun (R := R) (fun _ _ => (1 : R))
  have h2 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R
  have hmul := h1.mul h2
  have heq : (fun b : ℕ =>
      ((1 : PowerSeries R) + ∑' j : ℕ, (1 : R) • (PowerSeries.X : PowerSeries R) ^ ((b + 1) * (j + 1))) *
      (1 - PowerSeries.X ^ (b + 1))) = fun _ : ℕ => (1 : PowerSeries R) :=
    funext (genFun_factor_mul_one_sub R)
  rw [heq] at hmul
  exact hmul.unique (hasProd_one (α := PowerSeries R) (β := ℕ))

private lemma euler_pentagonal_antidiagonal (R : Type*) [CommRing R] (N : ℕ) :
    ∑ x ∈ HasAntidiagonal.antidiagonal N, (partCard x.1 : R) * (PowerSeries.pentagonalSeries R).coeff x.2 =
      if N = 0 then 1 else 0 := by
  have h := congr_arg (PowerSeries.coeff N) (partFPS_mul_pentagonalSeries R)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at h
  simpa [coeff_partFPS] using h

/-- Partitions of `n` whose parts are all at most `M`. -/
private def partLeCard (M n : ℕ) : ℕ :=
  (Nat.Partition.restricted n (fun a => a ≤ M)).card

private lemma partLeCard_le (M n : ℕ) : partLeCard M n ≤ partCard n := by
  unfold partLeCard partCard
  exact Finset.card_le_univ _

private lemma partLeCard_eq_of_le {M n : ℕ} (h : n ≤ M) : partLeCard M n = partCard n := by
  unfold partLeCard partCard Nat.Partition.restricted
  congr 1
  ext pt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact fun a ha => (Nat.Partition.le_of_mem_parts ha).trans h

private lemma partLeCard_zero (n : ℕ) : partLeCard 0 n = if n = 0 then 1 else 0 := by
  unfold partLeCard Nat.Partition.restricted
  rcases n with _ | n
  · simp
  · rw [if_neg (Nat.succ_ne_zero n)]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun pt _ hle => ?_)
    have hsum : pt.parts.sum = n + 1 := pt.parts_sum
    have hzero : pt.parts.sum = 0 := Multiset.sum_eq_zero fun a ha => by
      have hpos := pt.parts_pos ha
      have := hle a ha
      omega
    omega

private lemma partLeCard_succ (M n : ℕ) :
    partLeCard (M + 1) n =
      ∑ x ∈ HasAntidiagonal.antidiagonal n,
        partLeCard M x.1 * (if M + 1 ∣ x.2 then 1 else 0) := by
  let S := Nat.Partition.restricted n (fun a => a ≤ M + 1)
  let T := (HasAntidiagonal.antidiagonal n).sigma (fun x =>
    if M + 1 ∣ x.2 then Nat.Partition.restricted x.1 (fun a => a ≤ M) else ∅)
  have hcard : S.card = T.card := by
    refine Finset.card_bij
      (fun pt _ =>
        ⟨(n - Multiset.count (M + 1) pt.parts * (M + 1), Multiset.count (M + 1) pt.parts * (M + 1)),
          { parts := pt.parts.filter (· ≠ M + 1)
            parts_pos := fun ha => pt.parts_pos (Multiset.mem_of_mem_filter ha)
            parts_sum := by
              have hsplit := congr_arg Multiset.sum (Multiset.filter_add_not (· = M + 1) pt.parts)
              rw [Multiset.sum_add, pt.parts_sum, Multiset.filter_eq', Multiset.sum_replicate, smul_eq_mul] at hsplit
              change (Multiset.filter (fun x => ¬ x = M + 1) pt.parts).sum = _
              omega }⟩) ?_ ?_ ?_
    · intro pt hpt
      simp only [S, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hpt
      have hsplit := congr_arg Multiset.sum (Multiset.filter_add_not (· = M + 1) pt.parts)
      rw [Multiset.sum_add, pt.parts_sum, Multiset.filter_eq', Multiset.sum_replicate, smul_eq_mul] at hsplit
      have hle : Multiset.count (M + 1) pt.parts * (M + 1) ≤ n := by omega
      simp only [T, Finset.mem_sigma, HasAntidiagonal.mem_antidiagonal]
      refine ⟨by omega, ?_⟩
      rw [if_pos ⟨Multiset.count (M + 1) pt.parts, mul_comm _ _⟩]
      simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      intro a ha
      have ha1 := hpt a (Multiset.mem_of_mem_filter ha)
      have ha2 : a ≠ M + 1 := (Multiset.mem_filter.mp ha).2
      omega
    · intro pt₁ _ pt₂ _ heq
      simp only [Sigma.mk.inj_iff, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨_, hcnt⟩, hrest⟩
      have hcnt' : Multiset.count (M + 1) pt₁.parts = Multiset.count (M + 1) pt₂.parts :=
        mul_right_cancel₀ (Nat.succ_ne_zero M) hcnt
      have hparts_eq : pt₁.parts.filter (· ≠ M + 1) = pt₂.parts.filter (· ≠ M + 1) := by
        have h1 : ∀ {k₁ k₂ : ℕ} (p₁ : Nat.Partition k₁) (p₂ : Nat.Partition k₂),
            k₁ = k₂ → HEq p₁ p₂ → p₁.parts = p₂.parts := by
          rintro k _ p₁ p₂ rfl h
          cases eq_of_heq h
          rfl
        exact h1 _ _ (by rw [hcnt']) hrest
      ext : 1
      have h1 := Multiset.filter_add_not (· = M + 1) pt₁.parts
      have h2 := Multiset.filter_add_not (· = M + 1) pt₂.parts
      rw [← h1, ← h2, Multiset.filter_eq', Multiset.filter_eq', hcnt', hparts_eq]
    · intro ⟨⟨a, b⟩, pt'⟩ hmem
      simp only [T, Finset.mem_sigma, HasAntidiagonal.mem_antidiagonal] at hmem
      rcases hmem with ⟨hab, hmem2⟩
      by_cases hdvd : M + 1 ∣ b
      · rw [if_pos hdvd] at hmem2
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hmem2
        obtain ⟨k, hk⟩ := hdvd
        let pt : Nat.Partition n :=
          { parts := Multiset.replicate k (M + 1) + pt'.parts
            parts_pos := fun ha => by
              rcases Multiset.mem_add.mp ha with h1 | h2
              · rw [Multiset.eq_of_mem_replicate h1]; positivity
              · exact pt'.parts_pos h2
            parts_sum := by
              rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, pt'.parts_sum]
              change k * (M + 1) + a = n
              linarith }
        have hnotmem : M + 1 ∉ pt'.parts := fun h => by
          have := hmem2 (M + 1) h
          omega
        have hcnt : Multiset.count (M + 1) pt.parts = k := by
          simp [pt, Multiset.count_add, Multiset.count_replicate_self,
            Multiset.count_eq_zero_of_notMem hnotmem]
        have hfilt : pt.parts.filter (· ≠ M + 1) = pt'.parts := by
          simp only [pt, Multiset.filter_add]
          have h1 : (Multiset.replicate k (M + 1)).filter (· ≠ M + 1) = 0 := by
            rw [Multiset.filter_eq_nil]
            intro x hx
            simp [Multiset.eq_of_mem_replicate hx]
          have h2 : pt'.parts.filter (· ≠ M + 1) = pt'.parts := by
            rw [Multiset.filter_eq_self]
            intro x hx hEq
            exact hnotmem (hEq ▸ hx)
          rw [h1, h2, zero_add]
        refine ⟨pt, ?_, ?_⟩
        · simp only [S, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
          intro x hx
          rcases Multiset.mem_add.mp hx with h1 | h2
          · rw [Multiset.eq_of_mem_replicate h1]
          · exact (hmem2 x h2).trans (Nat.le_succ M)
        · have hb : k * (M + 1) = b := by linarith
          have ha : n - k * (M + 1) = a := by omega
          refine Sigma.ext (Prod.ext (by dsimp only; rw [hcnt, ha]) (by dsimp only; rw [hcnt, hb])) ?_
          have hheq : ∀ {k₁ k₂ : ℕ} (p₁ : Nat.Partition k₁) (p₂ : Nat.Partition k₂),
              k₁ = k₂ → p₁.parts = p₂.parts → HEq p₁ p₂ := by
            rintro k _ p₁ p₂ rfl hp
            have : p₁ = p₂ := by cases p₁; cases p₂; simp at hp; subst hp; rfl
            rw [this]
          exact hheq _ _ (by dsimp only; rw [hcnt, ha]) hfilt
      · rw [if_neg hdvd] at hmem2
        simp at hmem2
  rw [partLeCard, hcard, Finset.card_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hdvd : M + 1 ∣ x.2
  · simp [partLeCard, hdvd]
  · simp [hdvd]

/-- Finite Euler product `∏_{m=1}^M (1 - z^m)⁻¹`. -/
private noncomputable def partGenFin (M : ℕ) (z : ℂ) : ℂ :=
  ∏ m ∈ Finset.range M, (1 - z ^ (m + 1))⁻¹

private lemma partGenFin_eq_tsum (M : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => ‖(partLeCard M n : ℂ) * z ^ n‖) ∧
      partGenFin M z = ∑' n : ℕ, (partLeCard M n : ℂ) * z ^ n := by
  induction M with
  | zero =>
    refine ⟨?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      have hn0 : n ≠ 0 := by simpa using hn
      simp [partLeCard_zero, hn0]
    · simp only [partGenFin, Finset.prod_range_zero]
      rw [tsum_eq_single 0]
      · simp [partLeCard_zero]
      · intro n hn
        simp [partLeCard_zero, hn]
  | succ M ih =>
    rcases ih with ⟨hsumM, heqM⟩
    have hzM : ‖z ^ (M + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) hz (Nat.succ_ne_zero M)
    let g : ℕ → ℂ := fun n => (if M + 1 ∣ n then (1 : ℂ) else 0) * z ^ n
    have hg_norm : Summable (fun n : ℕ => ‖g n‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (summable_geometric_of_lt_one (norm_nonneg z) hz)
      intro n
      dsimp only [g]
      by_cases h : M + 1 ∣ n <;> simp [h, norm_pow]
    have hg_sum : (1 - z ^ (M + 1))⁻¹ = ∑' n : ℕ, g n := by
      have hgeom := hasSum_geometric_of_norm_lt_one hzM
      have hinj : Function.Injective (fun j : ℕ => (M + 1) * j) :=
        fun a b h => mul_left_cancel₀ (Nat.succ_ne_zero M) h
      have hcomp' : HasSum (g ∘ fun j : ℕ => (M + 1) * j) (1 - z ^ (M + 1))⁻¹ := by
        have heq : (g ∘ fun j : ℕ => (M + 1) * j) = fun j : ℕ => (z ^ (M + 1)) ^ j := by
          ext j
          simp only [Function.comp_apply, g, dvd_mul_right, ↓reduceIte, one_mul, pow_mul]
        rwa [heq]
      have hcomp : HasSum g (1 - z ^ (M + 1))⁻¹ := by
        refine (Function.Injective.hasSum_iff hinj ?_).mp hcomp'
        intro n hn
        have hndvd : ¬ (M + 1 ∣ n) := by
          rintro ⟨j, rfl⟩
          exact hn ⟨j, rfl⟩
        simp [g, hndvd]
      exact hcomp.tsum_eq.symm
    have hprod_norm : Summable (fun n : ℕ =>
        ‖∑ x ∈ HasAntidiagonal.antidiagonal n, ((partLeCard M x.1 : ℂ) * z ^ x.1) * g x.2‖) :=
      summable_norm_sum_mul_antidiagonal_of_summable_norm
        (f := fun k => (partLeCard M k : ℂ) * z ^ k) (g := g) hsumM hg_norm
    have hterm_eq : ∀ n : ℕ,
        ∑ x ∈ HasAntidiagonal.antidiagonal n, ((partLeCard M x.1 : ℂ) * z ^ x.1) * g x.2 =
          (partLeCard (M + 1) n : ℂ) * z ^ n := by
      intro n
      rw [partLeCard_succ, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx_sum : x.1 + x.2 = n := HasAntidiagonal.mem_antidiagonal.mp hx
      dsimp only [g]
      rw [← hx_sum, pow_add]
      by_cases hdvd : M + 1 ∣ x.2
      · simp [hdvd]; ring
      · simp [hdvd]
    refine ⟨by simpa only [hterm_eq] using hprod_norm, ?_⟩
    rw [partGenFin, Finset.prod_range_succ, ← partGenFin, heqM, hg_sum,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsumM hg_norm]
    simp_rw [hterm_eq]

private lemma inv_one_sub_le_exp {t : ℝ} (ht1 : t < 1) :
    (1 - t)⁻¹ ≤ Real.exp (t / (1 - t)) := by
  have h1 : 0 < 1 - t := sub_pos.mpr ht1
  have h2 : (1 - t)⁻¹ = t / (1 - t) + 1 := by
    field_simp [h1.ne']
    ring
  rw [h2]
  exact Real.add_one_le_exp _

private lemma partGenFin_real_le_exp (M : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (partGenFin M (r : ℂ)).re ≤ Real.exp (r / (1 - r) ^ 2) := by
  have hreal : partGenFin M (r : ℂ) = ((∏ m ∈ Finset.range M, (1 - r ^ (m + 1))⁻¹ : ℝ) : ℂ) := by
    unfold partGenFin
    push_cast
    rfl
  rw [hreal, Complex.ofReal_re]
  have hle1 : ∏ m ∈ Finset.range M, (1 - r ^ (m + 1))⁻¹ ≤
      ∏ m ∈ Finset.range M, Real.exp (r ^ (m + 1) / (1 - r)) := by
    refine Finset.prod_le_prod (fun m _ => inv_nonneg.mpr (sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le))) ?_
    intro m _
    have hrm1 : r ^ (m + 1) < 1 := pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero m)
    have hrm0 : 0 ≤ r ^ (m + 1) := pow_nonneg hr0 _
    refine (inv_one_sub_le_exp hrm1).trans (Real.exp_le_exp.mpr ?_)
    have hden : 1 - r ≤ 1 - r ^ (m + 1) := sub_le_sub_left (pow_le_of_le_one hr0 hr1.le (Nat.succ_ne_zero m)) 1
    exact div_le_div_of_nonneg_left hrm0 (sub_pos.mpr hr1) hden
  refine hle1.trans ?_
  rw [← Real.exp_sum, ← Finset.sum_div]
  refine Real.exp_le_exp.mpr ?_
  have hgeom : ∑ m ∈ Finset.range M, r ^ (m + 1) ≤ r / (1 - r) := by
    have hsum := hasSum_geometric_of_lt_one hr0 hr1
    have h1 : ∑ m ∈ Finset.range M, r ^ (m + 1) = r * ∑ m ∈ Finset.range M, r ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [h1, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hr0
    exact (hsum.summable.sum_le_tsum (Finset.range M) (fun m _ => pow_nonneg hr0 m)).trans_eq hsum.tsum_eq
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [sq, ← div_div]
  exact div_le_div_of_nonneg_right hgeom h1r.le

/-- Analytic partition generating function `P(z) = ∑' n, p(n) z^n`. -/
private noncomputable def partGen (z : ℂ) : ℂ :=
  ∑' n : ℕ, (partCard n : ℂ) * z ^ n

private lemma hasSum_partGenFin_real (N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => (partLeCard N n : ℝ) * r ^ n) (partGenFin N (r : ℂ)).re := by
  have hnorm : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hr0]
  obtain ⟨hsumN, heqN⟩ := partGenFin_eq_tsum N hnorm
  have h1 := (Summable.of_norm hsumN).hasSum
  rw [← heqN] at h1
  have h2 := h1.map Complex.reCLM Complex.reCLM.continuous
  convert h2 using 1
  · ext n
    have hcast : ((partLeCard N n : ℂ) * (r : ℂ) ^ n) = (((partLeCard N n : ℝ) * r ^ n : ℝ) : ℂ) := by
      push_cast; rfl
    simp only [Function.comp_apply, Complex.reCLM_apply, hcast, Complex.ofReal_re]
  · simp [Complex.reCLM_apply]

private lemma summable_partCard_mul_pow_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (partCard n : ℝ) * r ^ n) := by
  refine summable_of_sum_range_le (c := Real.exp (r / (1 - r) ^ 2)) (fun n => by positivity) ?_
  intro N
  have hreal_sum := hasSum_partGenFin_real N hr0 hr1
  have hle : ∑ n ∈ Finset.range N, (partCard n : ℝ) * r ^ n ≤
      ∑ n ∈ Finset.range N, (partLeCard N n : ℝ) * r ^ n := by
    refine Finset.sum_le_sum fun n hn => ?_
    rw [partLeCard_eq_of_le (Nat.le_of_lt (Finset.mem_range.mp hn))]
  refine hle.trans ?_
  refine (hreal_sum.summable.sum_le_tsum (Finset.range N) (fun n _ => by positivity)).trans ?_
  rw [hreal_sum.tsum_eq]
  exact partGenFin_real_le_exp N hr0 hr1

private lemma summable_norm_partCard_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => ‖(partCard n : ℂ) * z ^ n‖) := by
  simpa only [norm_mul, Complex.norm_natCast, norm_pow] using
    summable_partCard_mul_pow_real (norm_nonneg z) hz

private lemma partGen_real_le_exp {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (partGen (r : ℂ)).re ≤ Real.exp (r / (1 - r) ^ 2) := by
  have hnorm : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hr0]
  have hsum : HasSum (fun n : ℕ => (partCard n : ℝ) * r ^ n) (partGen (r : ℂ)).re := by
    have h1 := (Summable.of_norm (summable_norm_partCard_mul_pow hnorm)).hasSum
    have h2 := h1.map Complex.reCLM Complex.reCLM.continuous
    convert h2 using 1
    · ext n
      have hcast : ((partCard n : ℂ) * (r : ℂ) ^ n) = (((partCard n : ℝ) * r ^ n : ℝ) : ℂ) := by
        push_cast; rfl
      simp only [Function.comp_apply, Complex.reCLM_apply, hcast, Complex.ofReal_re]
    · simp [Complex.reCLM_apply, partGen]
  rw [← hsum.tsum_eq]
  refine Real.tsum_le_of_sum_range_le (fun n => by positivity) ?_
  intro N
  have hreal_sum := hasSum_partGenFin_real N hr0 hr1
  have hle : ∑ n ∈ Finset.range N, (partCard n : ℝ) * r ^ n ≤
      ∑ n ∈ Finset.range N, (partLeCard N n : ℝ) * r ^ n := by
    refine Finset.sum_le_sum fun n hn => ?_
    rw [partLeCard_eq_of_le (Nat.le_of_lt (Finset.mem_range.mp hn))]
  refine hle.trans ((hreal_sum.summable.sum_le_tsum (Finset.range N) (fun n _ => by positivity)).trans ?_)
  rw [hreal_sum.tsum_eq]
  exact partGenFin_real_le_exp N hr0 hr1

private lemma tendsto_partGenFin {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun M => partGenFin M z) atTop (nhds (partGen z)) := by
  have hsumR := summable_partCard_mul_pow_real (norm_nonneg z) hz
  have htail : Tendsto (fun M => ∑' n : ℕ, (partCard (n + M) : ℝ) * ‖z‖ ^ (n + M)) atTop (nhds 0) :=
    tendsto_sum_nat_add (fun n => (partCard n : ℝ) * ‖z‖ ^ n)
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.tendsto_nhds] at htail
  filter_upwards [htail ε hε] with M hM
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => by positivity)] at hM
  rw [dist_comm, dist_eq_norm]
  obtain ⟨hsumM, heqM⟩ := partGenFin_eq_tsum M hz
  have hdiff : partGen z - partGenFin M z =
      ∑' n : ℕ, ((partCard n : ℂ) - (partLeCard M n : ℂ)) * z ^ n := by
    rw [partGen, heqM, ← (Summable.of_norm (summable_norm_partCard_mul_pow hz)).tsum_sub (Summable.of_norm hsumM)]
    refine tsum_congr fun n => by ring
  have hnorm_le : ‖partGen z - partGenFin M z‖ ≤
      ∑' n : ℕ, (partCard (n + M) : ℝ) * ‖z‖ ^ (n + M) := by
    rw [hdiff]
    have hsub_norm : Summable (fun n : ℕ => ‖((partCard n : ℂ) - (partLeCard M n : ℂ)) * z ^ n‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hsumR
      intro n
      rw [norm_mul, norm_pow]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg z) n)
      have hle := partLeCard_le M n
      have heq : ((partCard n : ℂ) - (partLeCard M n : ℂ)) = ((partCard n - partLeCard M n : ℕ) : ℂ) := by
        rw [Nat.cast_sub hle]
      rw [heq, Complex.norm_natCast]
      exact_mod_cast Nat.sub_le _ _
    refine (norm_tsum_le_tsum_norm hsub_norm).trans ?_
    have hsplit := hsub_norm.sum_add_tsum_nat_add M
    have hzero : ∑ n ∈ Finset.range M, ‖((partCard n : ℂ) - (partLeCard M n : ℂ)) * z ^ n‖ = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [partLeCard_eq_of_le (Nat.le_of_lt (Finset.mem_range.mp hn))]
      simp
    rw [hzero, zero_add] at hsplit
    rw [← hsplit]
    refine Summable.tsum_le_tsum ?_ (hsub_norm.comp_injective (add_left_injective M))
      (hsumR.comp_injective (add_left_injective M))
    intro n
    rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg z) _)
    have hle := partLeCard_le M (n + M)
    have heq : ((partCard (n + M) : ℂ) - (partLeCard M (n + M) : ℂ)) =
        ((partCard (n + M) - partLeCard M (n + M) : ℕ) : ℂ) := by
      rw [Nat.cast_sub hle]
    rw [heq, Complex.norm_natCast]
    exact_mod_cast Nat.sub_le _ _
  exact hnorm_le.trans_lt hM

/-- Key elementary factor inequality for the `k = 1` minor-arc bound:
`(1 - ‖w‖) / ‖1 - w‖ ≤ exp (w.re - ‖w‖)` for `‖w‖ < 1`. -/
private lemma one_sub_norm_div_norm_one_sub_le_exp {w : ℂ} (hw : ‖w‖ < 1) :
    (1 - ‖w‖) / ‖1 - w‖ ≤ Real.exp (w.re - ‖w‖) := by
  have h1w : 1 - w ≠ 0 := by
    intro h
    have : w = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hw
    exact lt_irrefl 1 hw
  have h1n : 0 < 1 - ‖w‖ := sub_pos.mpr hw
  have h1wn : 0 < ‖1 - w‖ := norm_pos_iff.mpr h1w
  rw [← Real.log_le_iff_le_exp (div_pos h1n h1wn), Real.log_div h1n.ne' h1wn.ne']
  have hlogw : HasSum (fun n : ℕ => (w ^ n / (n : ℂ)).re) (-Real.log ‖1 - w‖) := by
    have h1 := (Complex.hasSum_taylorSeries_neg_log hw).map Complex.reCLM Complex.reCLM.continuous
    convert h1 using 1
    · ext n; rfl
    · simp [Complex.reCLM_apply, Complex.log_re]
  have hlogr : HasSum (fun n : ℕ => ‖w‖ ^ n / (n : ℝ)) (-Real.log (1 - ‖w‖)) := by
    have hw' : ‖(‖w‖ : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w)]
    have h1 := (Complex.hasSum_taylorSeries_neg_log hw').map Complex.reCLM Complex.reCLM.continuous
    convert h1 using 1
    · ext n
      have hcast : ((‖w‖ : ℂ) ^ n / (n : ℂ)) = ((‖w‖ ^ n / (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      simp only [Function.comp_apply, Complex.reCLM_apply, hcast, Complex.ofReal_re]
    · simp only [Complex.reCLM_apply, Complex.neg_re, Complex.log_re]
      have hcast : (1 : ℂ) - (‖w‖ : ℂ) = ((1 - ‖w‖ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg h1n.le]
  have hdiff : HasSum (fun n : ℕ => (w ^ n / (n : ℂ)).re - ‖w‖ ^ n / (n : ℝ))
      (Real.log (1 - ‖w‖) - Real.log ‖1 - w‖) := by
    have hsub := hlogw.sub hlogr
    rw [show -Real.log ‖1 - w‖ - -Real.log (1 - ‖w‖) = Real.log (1 - ‖w‖) - Real.log ‖1 - w‖ by ring] at hsub
    exact hsub
  rw [← hdiff.tsum_eq]
  have hsingle : HasSum (fun n : ℕ => if n = 1 then w.re - ‖w‖ else 0) (w.re - ‖w‖) :=
    hasSum_ite_eq 1 (w.re - ‖w‖)
  rw [← hsingle.tsum_eq]
  refine Summable.tsum_le_tsum ?_ hdiff.summable hsingle.summable
  intro n
  rcases n with _ | _ | n
  · simp
  · simp
  · rw [if_neg (by omega : n + 2 ≠ 1)]
    have hcast : (w ^ (n + 2) / ((n + 2 : ℕ) : ℂ)).re = (w ^ (n + 2)).re / ((n + 2 : ℕ) : ℝ) := by
      rw [show (w ^ (n + 2) / ((n + 2 : ℕ) : ℂ)) = (w ^ (n + 2)) * ((((n + 2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) by
            rw [div_eq_mul_inv]; push_cast; rfl,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
    rw [hcast, sub_nonpos]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact (Complex.re_le_norm (w ^ (n + 2))).trans_eq (norm_pow w (n + 2))

/-- Elementary `k = 1` minor-arc upper bound on `‖P(z)‖` for `‖z‖ < 1`. -/
private lemma norm_partGen_le_mul_exp {z : ℂ} (hz : ‖z‖ < 1) :
    ‖partGen z‖ ≤ (partGen (‖z‖ : ℂ)).re * Real.exp ((z / (1 - z)).re - ‖z‖ / (1 - ‖z‖)) := by
  have hr : ‖(‖z‖ : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
  have h_fin : ∀ M : ℕ, ‖partGenFin M z‖ ≤
      (partGenFin M (‖z‖ : ℂ)).re * Real.exp (∑ m ∈ Finset.range M, ((z ^ (m + 1)).re - ‖z‖ ^ (m + 1))) := by
    intro M
    have hreal : (partGenFin M (‖z‖ : ℂ)).re = ∏ m ∈ Finset.range M, (1 - ‖z‖ ^ (m + 1))⁻¹ := by
      have : partGenFin M (‖z‖ : ℂ) = ((∏ m ∈ Finset.range M, (1 - ‖z‖ ^ (m + 1))⁻¹ : ℝ) : ℂ) := by
        unfold partGenFin; push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [partGenFin, norm_prod, hreal, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun m _ => ?_
    rw [norm_inv, inv_mul_eq_div]
    have hwm : ‖z ^ (m + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (Nat.succ_ne_zero m)
    have h := one_sub_norm_div_norm_one_sub_le_exp hwm
    rw [norm_pow] at h
    have hpos : 0 < 1 - ‖z‖ ^ (m + 1) := sub_pos.mpr (pow_lt_one₀ (norm_nonneg z) hz (Nat.succ_ne_zero m))
    have hpos2 : 0 < ‖1 - z ^ (m + 1)‖ := norm_pos_iff.mpr (by
      intro heq
      have h1 : z ^ (m + 1) = 1 := (sub_eq_zero.mp heq).symm
      rw [h1, norm_one] at hwm
      exact lt_irrefl 1 hwm)
    rw [le_div_iff₀ hpos, inv_mul_eq_div, div_le_iff₀ hpos2]
    have h' := (div_le_iff₀ hpos2).mp h
    linarith
  have hlhs : Tendsto (fun M => ‖partGenFin M z‖) atTop (nhds ‖partGen z‖) :=
    (tendsto_partGenFin hz).norm
  have hsum_z : Tendsto (fun M => ∑ m ∈ Finset.range M, (z ^ (m + 1)).re) atTop (nhds (z / (1 - z)).re) := by
    have hg : HasSum (fun m : ℕ => z ^ (m + 1)) (z / (1 - z)) := by
      have h1 := (hasSum_geometric_of_norm_lt_one hz).mul_left z
      have heq : (fun m : ℕ => z * z ^ m) = (fun m : ℕ => z ^ (m + 1)) := by ext m; ring
      rw [heq, ← div_eq_mul_inv] at h1
      exact h1
    exact (hg.map Complex.reCLM Complex.reCLM.continuous).tendsto_sum_nat
  have hsum_r : Tendsto (fun M => ∑ m ∈ Finset.range M, ‖z‖ ^ (m + 1)) atTop (nhds (‖z‖ / (1 - ‖z‖))) := by
    have hg : HasSum (fun m : ℕ => ‖z‖ ^ (m + 1)) (‖z‖ / (1 - ‖z‖)) := by
      have h1 := (hasSum_geometric_of_lt_one (norm_nonneg z) hz).mul_left ‖z‖
      have heq : (fun m : ℕ => ‖z‖ * ‖z‖ ^ m) = (fun m : ℕ => ‖z‖ ^ (m + 1)) := by ext m; ring
      rw [heq, ← div_eq_mul_inv] at h1
      exact h1
    exact hg.tendsto_sum_nat
  have hrhs : Tendsto
      (fun M => (partGenFin M (‖z‖ : ℂ)).re * Real.exp (∑ m ∈ Finset.range M, ((z ^ (m + 1)).re - ‖z‖ ^ (m + 1))))
      atTop (nhds ((partGen (‖z‖ : ℂ)).re * Real.exp ((z / (1 - z)).re - ‖z‖ / (1 - ‖z‖)))) := by
    refine ((Complex.continuous_re.tendsto _).comp (tendsto_partGenFin hr)).mul
      (Real.continuous_exp.continuousAt.tendsto.comp ?_)
    simpa only [Finset.sum_sub_distrib] using hsum_z.sub hsum_r
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall h_fin)

/-- Euler pentagonal series `E(z) = ∑' m, (pentagonalSeries ℂ).coeff m * z^m`. -/
private noncomputable def eulerSeries (z : ℂ) : ℂ :=
  ∑' m : ℕ, (PowerSeries.pentagonalSeries ℂ).coeff m * z ^ m

private lemma norm_coeff_pentagonalSeries_le (m : ℕ) :
    ‖(PowerSeries.pentagonalSeries ℂ).coeff m‖ ≤ 1 := by
  by_cases h : m ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal]
    rcases Int.even_or_odd k with hk | hk
    · rw [Int.negOnePow_even _ hk]; simp
    · rw [Int.negOnePow_odd _ hk]; simp
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℂ h, norm_zero]
    exact zero_le_one

private lemma summable_norm_eulerSeries {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun m : ℕ => ‖(PowerSeries.pentagonalSeries ℂ).coeff m * z ^ m‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (summable_geometric_of_lt_one (norm_nonneg z) hz)
  intro m
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) m) (norm_coeff_pentagonalSeries_le m)

private lemma partGen_mul_eulerSeries {z : ℂ} (hz : ‖z‖ < 1) :
    partGen z * eulerSeries z = 1 := by
  rw [partGen, eulerSeries,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_norm_partCard_mul_pow hz) (summable_norm_eulerSeries hz)]
  have hterm : ∀ N : ℕ,
      ∑ x ∈ HasAntidiagonal.antidiagonal N,
        ((partCard x.1 : ℂ) * z ^ x.1) * ((PowerSeries.pentagonalSeries ℂ).coeff x.2 * z ^ x.2) =
        if N = 0 then 1 else 0 := by
    intro N
    have h1 : ∑ x ∈ HasAntidiagonal.antidiagonal N,
        ((partCard x.1 : ℂ) * z ^ x.1) * ((PowerSeries.pentagonalSeries ℂ).coeff x.2 * z ^ x.2) =
        (∑ x ∈ HasAntidiagonal.antidiagonal N,
          (partCard x.1 : ℂ) * (PowerSeries.pentagonalSeries ℂ).coeff x.2) * z ^ N := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← HasAntidiagonal.mem_antidiagonal.mp hx, pow_add]
      ring
    rw [h1, euler_pentagonal_antidiagonal]
    split_ifs with hN
    · subst hN; simp
    · simp
  simp_rw [hterm]
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [hn]

private lemma eulerSeries_eq_tsum_int {z : ℂ} (_hz : ‖z‖ < 1) :
    eulerSeries z = ∑' k : ℤ, (-1 : ℂ) ^ k * z ^ (pentagonal k) := by
  rw [eulerSeries]
  have heq : ∀ k : ℤ,
      (PowerSeries.pentagonalSeries ℂ).coeff (pentagonal k) * z ^ (pentagonal k) =
        (-1 : ℂ) ^ k * z ^ (pentagonal k) := by
    intro k
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal]
    congr 1
    rcases Int.even_or_odd k with hk | hk
    · rw [Int.negOnePow_even _ hk, hk.neg_one_zpow]; simp
    · rw [Int.negOnePow_odd _ hk, hk.neg_one_zpow]; simp
  have hsupp : Function.support (fun m : ℕ => (PowerSeries.pentagonalSeries ℂ).coeff m * z ^ m) ⊆
      Set.range pentagonal := by
    intro m hm
    by_contra h
    exact hm (by dsimp only; rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℂ h, zero_mul])
  rw [← Function.Injective.tsum_eq pentagonal_injective hsupp]
  exact tsum_congr heq

private noncomputable def qMap (τ : ℂ) : ℂ := cexp (2 * π * I * τ)

private lemma norm_qMap (τ : ℂ) : ‖qMap τ‖ = Real.exp (-2 * π * τ.im) := by
  rw [qMap, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private lemma norm_qMap_lt_one {τ : ℂ} (hτ : 0 < τ.im) : ‖qMap τ‖ < 1 := by
  rw [norm_qMap]
  exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])

private lemma neg_inv_im_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hτ (Complex.normSq_pos.mpr (by intro h; rw [h] at hτ; simp at hτ))

private lemma cexp_int_mul_pi_I (k : ℤ) : cexp (π * I * (k : ℂ)) = (-1 : ℂ) ^ k := by
  have h1 : π * I * (k : ℂ) = (k : ℂ) * (π * I) := mul_comm _ _
  rw [h1, Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma eulerSeries_qMap_eq_jacobiTheta₂ {τ : ℂ} (hτ : 0 < τ.im) :
    eulerSeries (qMap τ) = jacobiTheta₂ ((1 - τ) / 2) (3 * τ) := by
  rw [eulerSeries_eq_tsum_int (norm_qMap_lt_one hτ), jacobiTheta₂]
  refine tsum_congr fun k => ?_
  rw [qMap, ← Complex.exp_nat_mul, ← cexp_int_mul_pi_I, ← Complex.exp_add, jacobiTheta₂_term]
  congr 1
  have hp : (2 : ℂ) * (pentagonal k : ℂ) = (k : ℂ) * (3 * (k : ℂ) - 1) := by
    exact_mod_cast two_mul_natCast_pentagonal k
  calc
    π * I * (k : ℂ) + (pentagonal k : ℂ) * (2 * π * I * τ)
      = π * I * (k : ℂ) + (2 * (pentagonal k : ℂ)) * (π * I * τ) := by ring
    _ = π * I * (k : ℂ) + ((k : ℂ) * (3 * (k : ℂ) - 1)) * (π * I * τ) := by rw [hp]
    _ = 2 * π * I * (k : ℂ) * ((1 - τ) / 2) + π * I * (k : ℂ) ^ 2 * (3 * τ) := by ring

private lemma summable_jacobiTheta₂_term_of_im_pos (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun n : ℤ => jacobiTheta₂_term n z τ) := by
  refine Summable.of_norm_bounded (g := fun n : ℤ => (|n| ^ 0 : ℝ) * Real.exp (-π * (τ.im * n ^ 2 - 2 * |z.im| * |n|)))
    (summable_pow_mul_jacobiTheta₂_term_bound |z.im| hτ 0) fun n => ?_
  simpa using norm_jacobiTheta₂_term_le hτ (le_refl |z.im|) (le_refl τ.im) n

/-- Mod-3 reduction of `cexp (π * I / 6) * jacobiTheta₂ ((1 - τ) / 2 / (3 * τ)) (-1 / (3 * τ))`
to `√3 * eulerSeries (qMap (-1 / τ))`. -/
private lemma jacobiTheta₂_mod3_eq_sqrt_three_mul_euler {τ : ℂ} (hτ : 0 < τ.im) :
    cexp (π * I / 6) * jacobiTheta₂ ((1 - τ) / 2 / (3 * τ)) (-1 / (3 * τ)) =
      (Real.sqrt 3 : ℂ) * eulerSeries (qMap (-1 / τ)) := by
  have hτ0 : τ ≠ 0 := by intro h; rw [h] at hτ; simp at hτ
  have hσ : 0 < (-1 / τ).im := neg_inv_im_pos hτ
  have hσ3 : 0 < (-1 / (3 * τ)).im := by
    have : (-1 / (3 * τ)) = (((3 : ℝ)⁻¹ : ℝ) : ℂ) * (-1 / τ) := by push_cast; ring
    rw [this, Complex.im_ofReal_mul]
    exact mul_pos (by positivity) hσ
  let F : ℤ → ℂ := fun n => cexp (π * I / 6) * jacobiTheta₂_term n ((1 - τ) / 2 / (3 * τ)) (-1 / (3 * τ))
  have hsumF : Summable F := (summable_jacobiTheta₂_term_of_im_pos _ hσ3).mul_left _
  have hF_eval : ∀ n : ℤ, F n =
      cexp (π * I * (1 - 2 * (n : ℂ)) / 6) * cexp (π * I * ((n : ℂ) ^ 2 - (n : ℂ)) * (-1 / τ) / 3) := by
    intro n
    dsimp only [F, jacobiTheta₂_term]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp [hτ0]
    ring
  have hsum0 : Summable (fun k : ℤ => F (3 * k)) :=
    hsumF.comp_injective (fun a b h => by omega)
  have hsum1 : Summable (fun k : ℤ => F (1 - 3 * k)) :=
    hsumF.comp_injective (fun a b h => by omega)
  have hsum2 : Summable (fun k : ℤ => F (3 * k + 2)) :=
    hsumF.comp_injective (fun a b h => by omega)
  have hsplit : ∑' n : ℤ, F n =
      (∑' k : ℤ, F (3 * k)) + (∑' k : ℤ, F (1 - 3 * k)) + (∑' k : ℤ, F (3 * k + 2)) := by
    let e : Fin 3 × ℤ ≃ ℤ :=
      { toFun := fun p =>
          match p.1 with
          | 0 => 3 * p.2
          | 1 => 1 - 3 * p.2
          | 2 => 3 * p.2 + 2
        invFun := fun n =>
          if n % 3 = 0 then (0, n / 3)
          else if n % 3 = 1 then (1, -(n / 3))
          else (2, n / 3)
        left_inv := by
          rintro ⟨i, k⟩
          fin_cases i
          · dsimp only
            have hm : (3 * k) % 3 = 0 := by omega
            have hd : (3 * k) / 3 = k := by omega
            simp [hm, hd]
          · dsimp only
            have hm : (1 - 3 * k) % 3 = 1 := by omega
            have hd : (1 - 3 * k) / 3 = -k := by omega
            simp [hm, hd]
          · dsimp only
            have hm : (3 * k + 2) % 3 = 2 := by omega
            have hd : (3 * k + 2) / 3 = k := by omega
            simp [hm, hd]
        right_inv := by
          intro n
          have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
          rcases hmod with h | h | h
          · simp [h]; omega
          · simp [h]; omega
          · simp [h]; omega }
    rw [← e.tsum_eq F]
    have hsum_comp : Summable (fun p : Fin 3 × ℤ => F (e p)) :=
      hsumF.comp_injective e.injective
    rw [hsum_comp.tsum_prod' (fun b => by fin_cases b <;> assumption), tsum_fintype, Fin.sum_univ_three]
    rfl
  have h2_zero : ∑' k : ℤ, F (3 * k + 2) = 0 := by
    have hpair : ∀ k : ℤ, F (3 * (-k - 1) + 2) = -F (3 * k + 2) := by
      intro k
      rw [hF_eval, hF_eval]
      have hquad : (((3 * (-k - 1) + 2 : ℤ) : ℂ) ^ 2 - ((3 * (-k - 1) + 2 : ℤ) : ℂ)) =
          (((3 * k + 2 : ℤ) : ℂ) ^ 2 - ((3 * k + 2 : ℤ) : ℂ)) := by push_cast; ring
      rw [hquad, ← neg_mul]
      congr 1
      have hphase : π * I * (1 - 2 * ((3 * (-k - 1) + 2 : ℤ) : ℂ)) / 6 =
          π * I * (1 - 2 * ((3 * k + 2 : ℤ) : ℂ)) / 6 + π * I * ((2 * k + 1 : ℤ) : ℂ) := by
        push_cast; ring
      rw [hphase, Complex.exp_add, cexp_int_mul_pi_I]
      have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
      rw [hodd.neg_one_zpow]
      ring
    let heqv : Equiv.Perm ℤ :=
      { toFun := fun k => -k - 1
        invFun := fun k => -k - 1
        left_inv := fun k => by ring
        right_inv := fun k => by ring }
    have h1 : ∑' k : ℤ, F (3 * k + 2) = ∑' k : ℤ, F (3 * (-k - 1) + 2) :=
      (heqv.tsum_eq (fun k => F (3 * k + 2))).symm
    have h2 : ∑' k : ℤ, F (3 * (-k - 1) + 2) = -(∑' k : ℤ, F (3 * k + 2)) := by
      simp_rw [hpair, tsum_neg]
    have h3 : (2 : ℂ) * (∑' k : ℤ, F (3 * k + 2)) = 0 := by
      calc (2 : ℂ) * (∑' k : ℤ, F (3 * k + 2))
          = (∑' k : ℤ, F (3 * k + 2)) + (∑' k : ℤ, F (3 * k + 2)) := by ring
        _ = (∑' k : ℤ, F (3 * k + 2)) + -(∑' k : ℤ, F (3 * k + 2)) := by rw [← h2, ← h1]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp h3).resolve_left two_ne_zero
  have hcos : cexp (π * I / 6) + cexp (-(π * I / 6)) = (Real.sqrt 3 : ℂ) := by
    have h1 : Complex.cos ((π / 6 : ℝ) : ℂ) = (cexp (((π / 6 : ℝ) : ℂ) * I) + cexp (-((π / 6 : ℝ) : ℂ) * I)) / 2 := by
      rw [Complex.cos]
    have h2 : Complex.cos ((π / 6 : ℝ) : ℂ) = ((Real.cos (π / 6) : ℝ) : ℂ) :=
      (Complex.ofReal_cos (π / 6)).symm
    rw [h2, Real.cos_pi_div_six] at h1
    have h3 : ((π / 6 : ℝ) : ℂ) * I = π * I / 6 := by push_cast; ring
    have h4 : -((π / 6 : ℝ) : ℂ) * I = -(π * I / 6) := by push_cast; ring
    rw [h3, h4] at h1
    have h5 : ((Real.sqrt 3 / 2 : ℝ) : ℂ) = (Real.sqrt 3 : ℂ) / 2 := by push_cast; rfl
    rw [h5] at h1
    linear_combination -2 * h1
  have h01 : ∀ k : ℤ, F (3 * k) + F (1 - 3 * k) =
      (Real.sqrt 3 : ℂ) * ((-1 : ℂ) ^ k * qMap (-1 / τ) ^ (pentagonal k)) := by
    intro k
    rw [hF_eval, hF_eval]
    have hquad : (((1 - 3 * k : ℤ) : ℂ) ^ 2 - ((1 - 3 * k : ℤ) : ℂ)) =
        (((3 * k : ℤ) : ℂ) ^ 2 - ((3 * k : ℤ) : ℂ)) := by push_cast; ring
    rw [hquad, ← add_mul]
    have hp : (2 : ℂ) * (pentagonal k : ℂ) = (k : ℂ) * (3 * (k : ℂ) - 1) := by
      exact_mod_cast two_mul_natCast_pentagonal k
    have hexp : cexp (π * I * (((3 * k : ℤ) : ℂ) ^ 2 - ((3 * k : ℤ) : ℂ)) * (-1 / τ) / 3) =
        qMap (-1 / τ) ^ (pentagonal k) := by
      rw [qMap, ← Complex.exp_nat_mul]
      congr 1
      calc
        π * I * (((3 * k : ℤ) : ℂ) ^ 2 - ((3 * k : ℤ) : ℂ)) * (-1 / τ) / 3
          = ((k : ℂ) * (3 * (k : ℂ) - 1)) * (π * I * (-1 / τ)) := by push_cast; ring
        _ = (2 * (pentagonal k : ℂ)) * (π * I * (-1 / τ)) := by rw [← hp]
        _ = (pentagonal k : ℂ) * (2 * π * I * (-1 / τ)) := by ring
    have hneg_one_inv : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
      rcases Int.even_or_odd k with hk | hk
      · rw [hk.neg_one_zpow, hk.neg.neg_one_zpow]
      · rw [hk.neg_one_zpow, hk.neg.neg_one_zpow]
    have hp0 : cexp (π * I * (1 - 2 * ((3 * k : ℤ) : ℂ)) / 6) = cexp (π * I / 6) * (-1 : ℂ) ^ k := by
      rw [← hneg_one_inv, ← cexp_int_mul_pi_I (-k), ← Complex.exp_add]
      congr 1; push_cast; ring
    have hp1 : cexp (π * I * (1 - 2 * ((1 - 3 * k : ℤ) : ℂ)) / 6) =
        cexp (-(π * I / 6)) * (-1 : ℂ) ^ k := by
      rw [← cexp_int_mul_pi_I k, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hexp, hp0, hp1, ← add_mul, hcos]
    ring
  rw [jacobiTheta₂, ← tsum_mul_left]
  change ∑' n : ℤ, F n = _
  rw [hsplit, h2_zero, add_zero, ← hsum0.tsum_add hsum1]
  simp_rw [h01, tsum_mul_left, ← eulerSeries_eq_tsum_int (norm_qMap_lt_one hσ)]

/-- Scaling a complex square root by a positive real factor. -/
private lemma cpow_half_ofReal_mul {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : w ≠ 0) :
    ((a : ℂ) * w) ^ (1 / 2 : ℂ) = (Real.sqrt a : ℂ) * w ^ (1 / 2 : ℂ) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero haC hw), Complex.cpow_def_of_ne_zero hw]
  have hlog : Complex.log ((a : ℂ) * w) = (Real.log a : ℂ) + Complex.log w := by
    apply Complex.ext
    · simp [Complex.log_re, Complex.norm_real, Real.norm_of_nonneg ha.le,
        Real.log_mul ha.ne' (norm_ne_zero_iff.mpr hw)]
    · simp [Complex.log_im, Complex.arg_real_mul w ha]
  rw [hlog, add_mul, Complex.exp_add]
  congr 1
  have hsqrt : (Real.sqrt a : ℂ) = cexp ((Real.log a : ℂ) * (1 / 2 : ℂ)) := by
    rw [show (Real.log a : ℂ) * (1 / 2 : ℂ) = ((Real.log a * (1 / 2) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_exp]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha]
  exact hsqrt.symm

/-- Modular transformation law of the partition generating function on the upper half-plane:
`P(q(τ)) = (-i τ)^(1/2) * exp(π i (τ + 1/τ) / 12) * P(q(-1/τ))`. -/
private lemma partGen_modular_transform {τ : ℂ} (hτ : 0 < τ.im) :
    partGen (qMap τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * (τ + 1 / τ) / 12) * partGen (qMap (-1 / τ)) := by
  have hτ0 : τ ≠ 0 := by intro h; rw [h] at hτ; simp at hτ
  have hσ : 0 < (-1 / τ).im := neg_inv_im_pos hτ
  have hpos_re : 0 < (-I * τ).re := by
    simp [Complex.mul_re, hτ]
  have hw0 : -I * τ ≠ 0 := by intro h; rw [h] at hpos_re; simp at hpos_re
  have hcpow3 : (-I * (3 * τ)) ^ (1 / 2 : ℂ) = (Real.sqrt 3 : ℂ) * (-I * τ) ^ (1 / 2 : ℂ) := by
    have hmul : -I * (3 * τ) = ((3 : ℝ) : ℂ) * (-I * τ) := by push_cast; ring
    rw [hmul, cpow_half_ofReal_mul (by norm_num : (0 : ℝ) < 3) hw0]
  have hfe := jacobiTheta₂_functional_equation ((1 - τ) / 2) (3 * τ)
  have heta : cexp (π * I * τ / 12) * eulerSeries (qMap τ) =
      1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * (-1 / τ) / 12) * eulerSeries (qMap (-1 / τ)) := by
    rw [eulerSeries_qMap_eq_jacobiTheta₂ hτ, hfe, hcpow3]
    have hsqrt_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    have hexp_eq : cexp (π * I * τ / 12) * cexp (-π * I * ((1 - τ) / 2) ^ 2 / (3 * τ)) =
        cexp (π * I * (-1 / τ) / 12) * cexp (π * I / 6) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      field_simp [hτ0]
      ring
    calc
      cexp (π * I * τ / 12) *
          (1 / ((Real.sqrt 3 : ℂ) * (-I * τ) ^ (1 / 2 : ℂ)) *
            cexp (-π * I * ((1 - τ) / 2) ^ 2 / (3 * τ)) *
            jacobiTheta₂ ((1 - τ) / 2 / (3 * τ)) (-1 / (3 * τ)))
        = 1 / ((Real.sqrt 3 : ℂ) * (-I * τ) ^ (1 / 2 : ℂ)) *
            (cexp (π * I * τ / 12) * cexp (-π * I * ((1 - τ) / 2) ^ 2 / (3 * τ))) *
            jacobiTheta₂ ((1 - τ) / 2 / (3 * τ)) (-1 / (3 * τ)) := by ring
      _ = 1 / ((Real.sqrt 3 : ℂ) * (-I * τ) ^ (1 / 2 : ℂ)) *
            cexp (π * I * (-1 / τ) / 12) *
            (cexp (π * I / 6) * jacobiTheta₂ ((1 - τ) / 2 / (3 * τ)) (-1 / (3 * τ))) := by
          rw [hexp_eq]; ring
      _ = 1 / ((Real.sqrt 3 : ℂ) * (-I * τ) ^ (1 / 2 : ℂ)) *
            cexp (π * I * (-1 / τ) / 12) *
            ((Real.sqrt 3 : ℂ) * eulerSeries (qMap (-1 / τ))) := by
          rw [jacobiTheta₂_mod3_eq_sqrt_three_mul_euler hτ]
      _ = 1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * (-1 / τ) / 12) * eulerSeries (qMap (-1 / τ)) := by
          field_simp [hsqrt_ne]
  have hcpow_ne : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨h1, _⟩
    exact hw0 h1
  have h1 := partGen_mul_eulerSeries (norm_qMap_lt_one hτ)
  have h2 := partGen_mul_eulerSeries (norm_qMap_lt_one hσ)
  have hmul := congr_arg (fun x => partGen (qMap τ) * partGen (qMap (-1 / τ)) * (-I * τ) ^ (1 / 2 : ℂ) * x) heta
  have hlhs : partGen (qMap τ) * partGen (qMap (-1 / τ)) * (-I * τ) ^ (1 / 2 : ℂ) *
      (cexp (π * I * τ / 12) * eulerSeries (qMap τ)) =
      partGen (qMap (-1 / τ)) * (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * τ / 12) := by
    calc _ = (partGen (qMap τ) * eulerSeries (qMap τ)) * partGen (qMap (-1 / τ)) *
              (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * τ / 12) := by ring
      _ = _ := by rw [h1, one_mul]
  have hrhs : partGen (qMap τ) * partGen (qMap (-1 / τ)) * (-I * τ) ^ (1 / 2 : ℂ) *
      (1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * (-1 / τ) / 12) * eulerSeries (qMap (-1 / τ))) =
      partGen (qMap τ) * cexp (π * I * (-1 / τ) / 12) := by
    have hc : (-I * τ) ^ (1 / 2 : ℂ) * (1 / (-I * τ) ^ (1 / 2 : ℂ)) = 1 := by
      field_simp [hcpow_ne]
    calc _ = partGen (qMap τ) * (partGen (qMap (-1 / τ)) * eulerSeries (qMap (-1 / τ))) *
              ((-I * τ) ^ (1 / 2 : ℂ) * (1 / (-I * τ) ^ (1 / 2 : ℂ))) *
              cexp (π * I * (-1 / τ) / 12) := by ring
      _ = _ := by rw [h2, hc]; ring
  rw [hlhs, hrhs] at hmul
  have hexp_inv : cexp (π * I * τ / 12) * cexp (-(π * I * (-1 / τ) / 12)) =
      cexp (π * I * (τ + 1 / τ) / 12) := by
    rw [← Complex.exp_add]
    congr 1; ring
  calc
    partGen (qMap τ)
      = partGen (qMap τ) * cexp (π * I * (-1 / τ) / 12) * cexp (-(π * I * (-1 / τ) / 12)) := by
        rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    _ = partGen (qMap (-1 / τ)) * (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * τ / 12) *
          cexp (-(π * I * (-1 / τ) / 12)) := by rw [← hmul]
    _ = (-I * τ) ^ (1 / 2 : ℂ) * (cexp (π * I * τ / 12) * cexp (-(π * I * (-1 / τ) / 12))) *
          partGen (qMap (-1 / τ)) := by ring
    _ = (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * (τ + 1 / τ) / 12) * partGen (qMap (-1 / τ)) := by
        rw [hexp_inv]


/-! ### Section 2: Explicit holomorphic antiderivative and 4-piece contour identity -/

private lemma cexp_I_mul_ofReal_re (a : ℝ) : (cexp (I * (a : ℂ))).re = Real.cos a := by
  rw [show I * (a : ℂ) = (a : ℂ) * I by ring, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

private lemma cexp_I_mul_ofReal_im (a : ℝ) : (cexp (I * (a : ℂ))).im = Real.sin a := by
  rw [show I * (a : ℂ) = (a : ℂ) * I by ring, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]

private noncomputable def partIntegrand (n : ℕ) (τ : ℂ) : ℂ :=
  partGen (qMap τ) * cexp (-2 * π * I * (n : ℂ) * τ)

private noncomputable def partAntiderivTerm (n m : ℕ) (τ : ℂ) : ℂ :=
  if m = n then 0
  else ((partCard m : ℂ) / (2 * π * I * ((m : ℂ) - (n : ℂ)))) *
    cexp (2 * π * I * ((m : ℂ) - (n : ℂ)) * τ)

private noncomputable def partAntideriv (n : ℕ) (τ : ℂ) : ℂ :=
  (partCard n : ℂ) * τ + ∑' m : ℕ, partAntiderivTerm n m τ

private lemma partAntideriv_add_one (n : ℕ) (τ : ℂ) :
    partAntideriv n (τ + 1) - partAntideriv n τ = (partCard n : ℂ) := by
  have hper : ∀ m : ℕ, partAntiderivTerm n m (τ + 1) = partAntiderivTerm n m τ := by
    intro m
    unfold partAntiderivTerm
    split_ifs with h
    · rfl
    · congr 1
      have harg : 2 * π * I * ((m : ℂ) - (n : ℂ)) * (τ + 1) =
          2 * π * I * ((m : ℂ) - (n : ℂ)) * τ + (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (2 * π * I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  unfold partAntideriv
  simp_rw [hper]
  ring

private lemma partIntegrand_eq_tsum (n : ℕ) (τ : ℂ) :
    partIntegrand n τ = ∑' m : ℕ, (partCard m : ℂ) * cexp (2 * π * I * ((m : ℂ) - (n : ℂ)) * τ) := by
  rw [partIntegrand, partGen, ← tsum_mul_right]
  refine tsum_congr fun m => ?_
  rw [mul_assoc, qMap, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 2
  ring

private lemma norm_cexp_two_pi_I_sub (n m : ℕ) (z : ℂ) :
    ‖cexp (2 * π * I * ((m : ℂ) - (n : ℂ)) * z)‖ = Real.exp (-2 * π * ((m : ℝ) - (n : ℝ)) * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  have hcast : ((m : ℂ) - (n : ℂ)) = (((m : ℝ) - (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast]
  simp [Complex.mul_re, Complex.mul_im]

private lemma hasDerivAt_partAntideriv (n : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (partAntideriv n) (partIntegrand n τ) τ := by
  let t : Set ℂ := Metric.ball τ (τ.im / 2)
  have ht_open : IsOpen t := Metric.isOpen_ball
  have ht_pre : IsPreconnected t := (convex_ball τ (τ.im / 2)).isPreconnected
  have hτ_mem : τ ∈ t := Metric.mem_ball_self (by linarith)
  let r : ℝ := Real.exp (-π * τ.im)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  let C : ℝ := Real.exp (3 * π * (n : ℝ) * τ.im)
  let u : ℕ → ℝ := fun m => C * ((partCard m : ℝ) * r ^ m)
  have hu : Summable u := (summable_partCard_mul_pow_real hr0 hr1).mul_left C
  let g' : ℕ → ℂ → ℂ := fun m z =>
    if m = n then 0 else (partCard m : ℂ) * cexp (2 * π * I * ((m : ℂ) - (n : ℂ)) * z)
  have hderiv : ∀ m : ℕ, ∀ z ∈ t, HasDerivAt (partAntiderivTerm n m) (g' m z) z := by
    intro m z _
    unfold partAntiderivTerm g'
    split_ifs with h
    · exact hasDerivAt_const z 0
    · have hmn : ((m : ℂ) - (n : ℂ)) ≠ 0 := by
        intro heq
        apply h
        have : (m : ℂ) = (n : ℂ) := sub_eq_zero.mp heq
        exact_mod_cast this
      have hc0 : (2 * π * I * ((m : ℂ) - (n : ℂ))) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero) hmn
      have hlin : HasDerivAt (fun w : ℂ => 2 * π * I * ((m : ℂ) - (n : ℂ)) * w)
          (2 * π * I * ((m : ℂ) - (n : ℂ))) z := by
        simpa using (hasDerivAt_id z).const_mul (2 * π * I * ((m : ℂ) - (n : ℂ)))
      have hmul := hlin.cexp.const_mul ((partCard m : ℂ) / (2 * π * I * ((m : ℂ) - (n : ℂ))))
      have heq_val : ((partCard m : ℂ) / (2 * π * I * ((m : ℂ) - (n : ℂ)))) *
          (cexp (2 * π * I * ((m : ℂ) - (n : ℂ)) * z) * (2 * π * I * ((m : ℂ) - (n : ℂ)))) =
          (partCard m : ℂ) * cexp (2 * π * I * ((m : ℂ) - (n : ℂ)) * z) := by
        field_simp [hc0]
      rwa [heq_val] at hmul
  have hbound : ∀ m : ℕ, ∀ z ∈ t, ‖g' m z‖ ≤ u m := by
    intro m z hz
    have hdist : |z.im - τ.im| < τ.im / 2 := by
      have h1 := Metric.mem_ball.mp hz
      rw [Complex.dist_eq] at h1
      have h2 : |z.im - τ.im| = |(z - τ).im| := by simp
      rw [h2]
      exact (Complex.abs_im_le_norm (z - τ)).trans_lt h1
    have hzim_lo : τ.im / 2 < z.im := by linarith [(abs_lt.mp hdist).1]
    have hzim_hi : z.im < 3 * τ.im / 2 := by linarith [(abs_lt.mp hdist).2]
    unfold g'
    split_ifs with h
    · rw [norm_zero]; dsimp only [u, C]; positivity
    · rw [norm_mul, Complex.norm_natCast, norm_cexp_two_pi_I_sub]
      dsimp only [u, C, r]
      rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
      have hpi : 0 < π := Real.pi_pos
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h1 : -2 * π * (m : ℝ) * z.im ≤ (m : ℝ) * (-π * τ.im) := by
        nlinarith [mul_nonneg hm0 hpi.le]
      have h2 : 2 * π * (n : ℝ) * z.im ≤ 3 * π * (n : ℝ) * τ.im := by
        nlinarith [mul_nonneg hn0 hpi.le]
      linarith
  have hsum_τ : Summable (fun m : ℕ => partAntiderivTerm n m τ) := by
    refine Summable.of_norm_bounded hu fun m => ?_
    unfold partAntiderivTerm
    split_ifs with h
    · rw [norm_zero]; dsimp only [u, C]; positivity
    · rw [norm_mul, norm_div, Complex.norm_natCast, norm_cexp_two_pi_I_sub]
      have hden : 1 ≤ ‖2 * π * I * ((m : ℂ) - (n : ℂ))‖ := by
        have hcast : ((m : ℂ) - (n : ℂ)) = (((m : ℝ) - (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_two, Complex.norm_of_nonneg Real.pi_pos.le,
          Complex.norm_I, mul_one, hcast, Complex.norm_real, Real.norm_eq_abs]
        have habs : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
          have hne : (m : ℤ) ≠ (n : ℤ) := by exact_mod_cast h
          have h1 : (1 : ℤ) ≤ |(m : ℤ) - (n : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne)
          exact_mod_cast h1
        nlinarith [Real.pi_gt_three]
      have hle1 : (partCard m : ℝ) / ‖2 * π * I * ((m : ℂ) - (n : ℂ))‖ ≤ (partCard m : ℝ) :=
        div_le_self (Nat.cast_nonneg _) hden
      have hle2 := hbound m τ hτ_mem
      dsimp only [g'] at hle2
      rw [if_neg h, norm_mul, Complex.norm_natCast, norm_cexp_two_pi_I_sub] at hle2
      exact (mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le).trans hle2
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu ht_open ht_pre hderiv hbound hτ_mem hsum_τ hτ_mem
  have hlin_deriv : HasDerivAt (fun z : ℂ => (partCard n : ℂ) * z) (partCard n : ℂ) τ := by
    simpa using (hasDerivAt_id τ).const_mul (partCard n : ℂ)
  have hadd := hlin_deriv.add htsum_deriv
  have hval : (partCard n : ℂ) + ∑' m : ℕ, g' m τ = partIntegrand n τ := by
    rw [partIntegrand_eq_tsum n τ]
    have hsum_all : Summable (fun m : ℕ => (partCard m : ℂ) * cexp (2 * π * I * ((m : ℂ) - (n : ℂ)) * τ)) := by
      refine Summable.of_norm_bounded hu fun m => ?_
      by_cases hm : m = n
      · subst hm
        simp only [sub_self, mul_zero, zero_mul, Complex.exp_zero, mul_one, Complex.norm_natCast]
        dsimp only [u, C, r]
        rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
        refine le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_exp ?_)
        have hpos : 0 ≤ π * (m : ℝ) * τ.im := by positivity
        linarith
      · have hle := hbound m τ hτ_mem
        dsimp only [g'] at hle
        rwa [if_neg hm] at hle
    have hsplit : (∑' m : ℕ, (partCard m : ℂ) * cexp (2 * π * I * ((m : ℂ) - (n : ℂ)) * τ)) -
        (∑' m : ℕ, g' m τ) = (partCard n : ℂ) := by
      have hsum_g' : Summable (fun m : ℕ => g' m τ) := Summable.of_norm_bounded hu (fun m => hbound m τ hτ_mem)
      rw [← hsum_all.tsum_sub hsum_g']
      rw [tsum_eq_single n]
      · simp [g']
      · intro m hm; simp [g', hm]
    linear_combination -hsplit
  rw [hval] at hadd
  exact hadd

private lemma continuousOn_partIntegrand (n : ℕ) :
    ContinuousOn (partIntegrand n) {τ : ℂ | 0 < τ.im} := by
  intro τ hτ
  have hτ' : 0 < τ.im := hτ
  let t : Set ℂ := Metric.ball τ (τ.im / 2)
  let r : ℝ := Real.exp (-π * τ.im)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  let C : ℝ := Real.exp (3 * π * (n : ℝ) * τ.im)
  let u : ℕ → ℝ := fun m => C * ((partCard m : ℝ) * r ^ m)
  have hu : Summable u := (summable_partCard_mul_pow_real hr0 hr1).mul_left C
  have hcont_ball : ContinuousOn
      (fun z : ℂ => ∑' m : ℕ, (partCard m : ℂ) * cexp (2 * π * I * ((m : ℂ) - (n : ℂ)) * z)) t := by
    refine continuousOn_tsum (u := u) (fun m => by fun_prop) hu fun m z hz => ?_
    have hdist : |z.im - τ.im| < τ.im / 2 := by
      have h1 := Metric.mem_ball.mp hz
      rw [Complex.dist_eq] at h1
      exact (Complex.abs_im_le_norm (z - τ)).trans_lt h1
    have hzim_lo : τ.im / 2 < z.im := by linarith [(abs_lt.mp hdist).1]
    have hzim_hi : z.im < 3 * τ.im / 2 := by linarith [(abs_lt.mp hdist).2]
    rw [norm_mul, Complex.norm_natCast, norm_cexp_two_pi_I_sub]
    dsimp only [u, C, r]
    rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
    have h1 : -2 * π * (m : ℝ) * z.im ≤ (m : ℝ) * (-π * τ.im) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) Real.pi_pos.le]
    have h2 : 2 * π * (n : ℝ) * z.im ≤ 3 * π * (n : ℝ) * τ.im := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) Real.pi_pos.le]
    linarith
  have hmem : t ∈ nhds τ := Metric.ball_mem_nhds τ (by linarith)
  have hca : ContinuousAt (fun z : ℂ => ∑' m : ℕ, (partCard m : ℂ) * cexp (2 * π * I * ((m : ℂ) - (n : ℂ)) * z)) τ :=
    hcont_ball.continuousAt hmem
  have heq : partIntegrand n =ᶠ[nhds τ] (fun z : ℂ => ∑' m : ℕ, (partCard m : ℂ) * cexp (2 * π * I * ((m : ℂ) - (n : ℂ)) * z)) :=
    Eventually.of_forall (partIntegrand_eq_tsum n)
  exact (hca.congr heq.symm).continuousWithinAt

private lemma integral_partIntegrand_horiz (n : ℕ) {y : ℝ} (hy : 0 < y) (a b : ℝ) :
    ∫ x in a..b, partIntegrand n ((x : ℂ) + (y : ℂ) * I) =
      partAntideriv n ((b : ℂ) + (y : ℂ) * I) - partAntideriv n ((a : ℂ) + (y : ℂ) * I) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => partAntideriv n ((t : ℂ) + (y : ℂ) * I))
        (partIntegrand n ((x : ℂ) + (y : ℂ) * I)) x := by
    intro x _
    have him : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simp [hy]
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) 1 x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
    have h3 := (hasDerivAt_partAntideriv n him).comp x h2
    rw [mul_one] at h3
    exact h3
  have hint : IntervalIntegrable (fun x : ℝ => partIntegrand n ((x : ℂ) + (y : ℂ) * I))
      MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_partIntegrand n).comp (by fun_prop) fun x _ => ?_
    simp [hy]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma integral_partIntegrand_vert (n : ℕ) (x : ℝ) {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    I * (∫ t in a..b, partIntegrand n ((x : ℂ) + (t : ℂ) * I)) =
      partAntideriv n ((x : ℂ) + (b : ℂ) * I) - partAntideriv n ((x : ℂ) + (a : ℂ) * I) := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ => partAntideriv n ((x : ℂ) + (s : ℂ) * I))
        (partIntegrand n ((x : ℂ) + (t : ℂ) * I) * I) t := by
    intro t ht
    rw [Set.uIcc_of_le hb] at ht
    have him : 0 < ((x : ℂ) + (t : ℂ) * I).im := by simp; linarith [ht.1]
    have h2 : HasDerivAt (fun s : ℝ => (x : ℂ) + (s : ℂ) * I) I t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (x : ℂ)
    exact (hasDerivAt_partAntideriv n him).comp t h2
  have hint : IntervalIntegrable (fun t : ℝ => partIntegrand n ((x : ℂ) + (t : ℂ) * I) * I)
      MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ((continuousOn_partIntegrand n).comp (by fun_prop) fun t ht => ?_).mul continuousOn_const
    rw [Set.uIcc_of_le hb] at ht
    simp; linarith [ht.1]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [← hftc, intervalIntegral.integral_mul_const, mul_comm]

private lemma integral_partIntegrand_arc (n : ℕ) {y : ℝ} (hy : 0 < y) :
    ∫ θ in (-(π / 3))..(π / 3),
        partIntegrand n (I * (y : ℂ) * cexp (I * (θ : ℂ))) * ((y : ℂ) * cexp (I * (θ : ℂ))) =
      partAntideriv n (((Real.sqrt 3 / 2 * y : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I) -
      partAntideriv n (((-(Real.sqrt 3 / 2 * y) : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I) := by
  have hle : -(π / 3) ≤ π / 3 := by linarith [Real.pi_pos]
  let γ : ℝ → ℂ := fun θ => I * (y : ℂ) * cexp (I * (θ : ℂ))
  have hγ_re_im : ∀ θ : ℝ, (γ θ).re = -(y * Real.sin θ) ∧ (γ θ).im = y * Real.cos θ := by
    intro θ
    dsimp only [γ]
    constructor <;> simp [Complex.mul_re, Complex.mul_im, cexp_I_mul_ofReal_re, cexp_I_mul_ofReal_im]
  have hγ_im : ∀ θ ∈ Set.Icc (-(π / 3)) (π / 3), 0 < (γ θ).im := by
    intro θ hθ
    rw [(hγ_re_im θ).2]
    have hcos : (1 / 2 : ℝ) ≤ Real.cos θ := by
      have h1 : |θ| ≤ π / 3 := abs_le.mpr hθ
      rw [← Real.cos_abs θ, ← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg θ, h1.trans (by linarith [Real.pi_pos])⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h1
    nlinarith
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ (-(y : ℂ) * cexp (I * (θ : ℂ))) θ := by
    intro θ
    have h1 : HasDerivAt (fun t : ℝ => I * (t : ℂ)) I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul I
    have h2 := h1.cexp.const_mul (I * (y : ℂ))
    have heq : I * (y : ℂ) * (cexp (I * (θ : ℂ)) * I) = -(y : ℂ) * cexp (I * (θ : ℂ)) := by
      calc I * (y : ℂ) * (cexp (I * (θ : ℂ)) * I)
          = (I * I) * (y : ℂ) * cexp (I * (θ : ℂ)) := by ring
        _ = -(y : ℂ) * cexp (I * (θ : ℂ)) := by rw [Complex.I_mul_I]; ring
    rwa [heq] at h2
  have hderiv : ∀ θ ∈ Set.uIcc (-(π / 3)) (π / 3),
      HasDerivAt (fun t : ℝ => -partAntideriv n (γ t))
        (partIntegrand n (γ θ) * ((y : ℂ) * cexp (I * (θ : ℂ)))) θ := by
    intro θ hθ
    rw [Set.uIcc_of_le hle] at hθ
    have h1 := ((hasDerivAt_partAntideriv n (hγ_im θ hθ)).comp θ (hγ_deriv θ)).neg
    have heq : -(partIntegrand n (γ θ) * (-(y : ℂ) * cexp (I * (θ : ℂ)))) =
        partIntegrand n (γ θ) * ((y : ℂ) * cexp (I * (θ : ℂ))) := by ring
    rwa [heq] at h1
  have hint : IntervalIntegrable
      (fun θ : ℝ => partIntegrand n (γ θ) * ((y : ℂ) * cexp (I * (θ : ℂ))))
      MeasureTheory.volume (-(π / 3)) (π / 3) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ((continuousOn_partIntegrand n).comp (by fun_prop) fun θ hθ => ?_).mul (by fun_prop)
    rw [Set.uIcc_of_le hle] at hθ
    exact hγ_im θ hθ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hγ_neg : γ (-(π / 3)) = ((Real.sqrt 3 / 2 * y : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I := by
    apply Complex.ext
    · rw [(hγ_re_im _).1, Real.sin_neg, Real.sin_pi_div_three]; simp; ring
    · rw [(hγ_re_im _).2, Real.cos_neg, Real.cos_pi_div_three]; simp; ring
  have hγ_pos : γ (π / 3) = ((-(Real.sqrt 3 / 2 * y) : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I := by
    apply Complex.ext
    · rw [(hγ_re_im _).1, Real.sin_pi_div_three]; simp; ring
    · rw [(hγ_re_im _).2, Real.cos_pi_div_three]; simp; ring
  rw [hftc, hγ_pos, hγ_neg]
  ring

/-- 9-piece exact contour decomposition of `p(n)` via `partAntideriv`. -/
private lemma partCard_eq_contour_sum (n : ℕ) {y : ℝ} (hy : 0 < y) :
    let x₀ : ℝ := Real.sqrt 3 / 2 * y
    let x₁ : ℝ := 3 / 2 * y
    let x₂ : ℝ := 4 * y
    (partCard n : ℂ) =
      (∫ θ in (-(π / 3))..(π / 3),
          partIntegrand n (I * (y : ℂ) * cexp (I * (θ : ℂ))) * ((y : ℂ) * cexp (I * (θ : ℂ)))) -
      I * (∫ t in (y / 2)..y, partIntegrand n (((-x₀ : ℝ) : ℂ) + (t : ℂ) * I)) +
      I * (∫ t in (y / 2)..y, partIntegrand n ((x₀ : ℂ) + (t : ℂ) * I)) +
      (∫ x in (-x₁)..(-x₀), partIntegrand n ((x : ℂ) + (y : ℂ) * I)) +
      (∫ x in x₀..x₁, partIntegrand n ((x : ℂ) + (y : ℂ) * I)) +
      (∫ x in (-x₂)..(-x₁), partIntegrand n ((x : ℂ) + (y : ℂ) * I)) +
      (∫ x in x₁..x₂, partIntegrand n ((x : ℂ) + (y : ℂ) * I)) +
      (∫ x in (-(1 / 2 : ℝ))..(-x₂), partIntegrand n ((x : ℂ) + (y : ℂ) * I)) +
      (∫ x in x₂..(1 / 2 : ℝ), partIntegrand n ((x : ℂ) + (y : ℂ) * I)) := by
  intro x₀ x₁ x₂
  have hy2 : 0 < y / 2 := by linarith
  have hyle : y / 2 ≤ y := by linarith
  have h_arc := integral_partIntegrand_arc n hy
  have h_vL := integral_partIntegrand_vert n (-x₀) hy2 hyle
  have h_vR := integral_partIntegrand_vert n x₀ hy2 hyle
  have h_m1L := integral_partIntegrand_horiz n hy (-x₁) (-x₀)
  have h_m1R := integral_partIntegrand_horiz n hy x₀ x₁
  have h_m2L := integral_partIntegrand_horiz n hy (-x₂) (-x₁)
  have h_m2R := integral_partIntegrand_horiz n hy x₁ x₂
  have h_minL := integral_partIntegrand_horiz n hy (-(1 / 2 : ℝ)) (-x₂)
  have h_minR := integral_partIntegrand_horiz n hy x₂ (1 / 2 : ℝ)
  have h_per := partAntideriv_add_one n (((-(1 / 2 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)
  have h_shift : (((-(1 / 2 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) + 1 = (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) := by
    push_cast; ring
  rw [h_shift] at h_per
  rw [h_arc, h_vL, h_vR, h_m1L, h_m1R, h_m2L, h_m2R, h_minL, h_minR, ← h_per]
  change _ = _
  have hx0_cast : ((-(Real.sqrt 3 / 2 * y) : ℝ) : ℂ) = ((-x₀ : ℝ) : ℂ) := rfl
  have hx0_cast' : ((Real.sqrt 3 / 2 * y : ℝ) : ℂ) = (x₀ : ℂ) := rfl
  rw [hx0_cast, hx0_cast']
  ring

/-! ### Section 3: Circle-arc main term, explicit arc bounds, and asymptotic proof (`n ≥ 450`) -/

private lemma norm_partGen_sub_one_le {w : ℂ} {ρ : ℝ} (hw : ‖w‖ ≤ ρ) (hρ : ρ ≤ 1 / 4) :
    ‖partGen w - 1‖ ≤ 4 * ρ := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg w).trans hw
  have hρ1 : ρ < 1 := by linarith
  have hw1 : ‖w‖ < 1 := hw.trans_lt hρ1
  have hsum_w := summable_norm_partCard_mul_pow hw1
  have hsum_ρ := summable_partCard_mul_pow_real hρ0 hρ1
  have hsplit_w : partGen w - 1 = ∑' n : ℕ, (partCard (n + 1) : ℂ) * w ^ (n + 1) := by
    rw [partGen, (Summable.of_norm hsum_w).tsum_eq_zero_add]
    simp
  have hsplit_ρ : (partGen (ρ : ℂ)).re - 1 = ∑' n : ℕ, (partCard (n + 1) : ℝ) * ρ ^ (n + 1) := by
    have hnormρ : ‖(ρ : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hρ0]
    have h1 := (Summable.of_norm (summable_norm_partCard_mul_pow hnormρ)).hasSum
    have h2 := h1.map Complex.reCLM Complex.reCLM.continuous
    have hsum_eq : (partGen (ρ : ℂ)).re = ∑' n : ℕ, (partCard n : ℝ) * ρ ^ n := by
      have h3 : HasSum (fun n : ℕ => (partCard n : ℝ) * ρ ^ n) (partGen (ρ : ℂ)).re := by
        convert h2 using 1
        · ext n
          have hcast : ((partCard n : ℂ) * (ρ : ℂ) ^ n) = (((partCard n : ℝ) * ρ ^ n : ℝ) : ℂ) := by
            push_cast; rfl
          simp only [Function.comp_apply, Complex.reCLM_apply, hcast, Complex.ofReal_re]
        · simp [Complex.reCLM_apply, partGen]
      exact h3.tsum_eq.symm
    rw [hsum_eq, hsum_ρ.tsum_eq_zero_add]
    simp
  have hle1 : ‖partGen w - 1‖ ≤ (partGen (ρ : ℂ)).re - 1 := by
    rw [hsplit_w, hsplit_ρ]
    have hsum1 : Summable (fun n : ℕ => ‖(partCard (n + 1) : ℂ) * w ^ (n + 1)‖) :=
      hsum_w.comp_injective Nat.succ_injective
    have hsum2 : Summable (fun n : ℕ => (partCard (n + 1) : ℝ) * ρ ^ (n + 1)) :=
      hsum_ρ.comp_injective Nat.succ_injective
    refine (norm_tsum_le_tsum_norm hsum1).trans (Summable.tsum_le_tsum ?_ hsum1 hsum2)
    intro n
    rw [norm_mul, Complex.norm_natCast, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw _) (Nat.cast_nonneg _)
  have hle2 : (partGen (ρ : ℂ)).re - 1 ≤ Real.exp (ρ / (1 - ρ) ^ 2) - 1 :=
    sub_le_sub_right (partGen_real_le_exp hρ0 hρ1) 1
  have hu : ρ / (1 - ρ) ^ 2 ≤ 2 * ρ := by
    have h1 : (9 / 16 : ℝ) ≤ (1 - ρ) ^ 2 := by nlinarith
    have h2 : 0 < (1 - ρ) ^ 2 := by positivity
    rw [div_le_iff₀ h2]
    nlinarith
  have hexp_bound : Real.exp (2 * ρ) - 1 ≤ 4 * ρ := by
    have h1 : 1 - 2 * ρ ≤ Real.exp (-(2 * ρ)) := by linarith [Real.add_one_le_exp (-(2 * ρ))]
    have hpos : 0 < 1 - 2 * ρ := by linarith
    have h2 : Real.exp (2 * ρ) ≤ (1 - 2 * ρ)⁻¹ := by
      have h3 : (Real.exp (2 * ρ))⁻¹ = Real.exp (-(2 * ρ)) := (Real.exp_neg (2 * ρ)).symm
      rw [← inv_inv (Real.exp (2 * ρ)), h3, inv_le_inv₀ (Real.exp_pos _) hpos]
      exact h1
    have h3 : (1 - 2 * ρ)⁻¹ - 1 ≤ 4 * ρ := by
      have h4 : (1 - 2 * ρ)⁻¹ - 1 = 2 * ρ / (1 - 2 * ρ) := by
        field_simp [hpos.ne']; ring
      rw [h4, div_le_iff₀ hpos]
      nlinarith
    linarith
  exact hle1.trans (hle2.trans ((sub_le_sub_right (Real.exp_le_exp.mpr hu) 1).trans hexp_bound))

private lemma norm_partGen_le_two {w : ℂ} {ρ : ℝ} (hw : ‖w‖ ≤ ρ) (hρ : ρ ≤ 1 / 4) :
    ‖partGen w‖ ≤ 2 := by
  have h := norm_partGen_sub_one_le hw hρ
  have htri : ‖partGen w‖ ≤ ‖partGen w - 1‖ + ‖(1 : ℂ)‖ := by
    simpa using norm_add_le (partGen w - 1) 1
  rw [norm_one] at htri
  linarith

private lemma exp_neg_le_quarter {x : ℝ} (hx : 2 ≤ x) : Real.exp (-x) ≤ 1 / 4 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos x) (by norm_num : (0 : ℝ) < 1 / 4)]
  have h1 : (1 : ℝ) + x + x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ x) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  nlinarith

private lemma norm_cpow_half {w : ℂ} (hw : w ≠ 0) :
    ‖w ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖w‖ := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp]
  have hre : (Complex.log w * (1 / 2 : ℂ)).re = Real.log ‖w‖ * (1 / 2) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re]
  rw [hre, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]

/-- Exact Gaussian reduction on `[-1/2, 1/2]` via integration by parts. -/
private lemma gaussian_arc_integral_bound {L : ℝ} (hL : 1 ≤ L) :
    |(∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (1 - 4 * t ^ 2) * Real.exp (-2 * L * t ^ 2)) -
      (1 - 1 / L) * Real.sqrt (π / (2 * L))| ≤ (1 / L) * Real.exp (-L / 2) := by
  have hLpos : 0 < L := by linarith
  have h2L : 0 < 2 * L := by linarith
  have hibp : ∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (1 / L - 4 * t ^ 2) * Real.exp (-2 * L * t ^ 2) =
      (1 / L) * Real.exp (-L / 2) := by
    have hderiv : ∀ t ∈ Set.uIcc (-(1 / 2 : ℝ)) (1 / 2 : ℝ),
        HasDerivAt (fun s : ℝ => (s / L) * Real.exp (-2 * L * s ^ 2))
          ((1 / L - 4 * t ^ 2) * Real.exp (-2 * L * t ^ 2)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => s / L) (1 / L) t := by
        simpa using (hasDerivAt_id t).div_const L
      have h2 : HasDerivAt (fun s : ℝ => -2 * L * s ^ 2) (-4 * L * t) t := by
        have hp := (hasDerivAt_pow 2 t).const_mul (-2 * L)
        have heq : -2 * L * ((2 : ℕ) * t ^ (2 - 1)) = -4 * L * t := by norm_num; ring
        rwa [heq] at hp
      have h3 := h1.mul h2.exp
      have heq2 : 1 / L * Real.exp (-2 * L * t ^ 2) +
          t / L * (Real.exp (-2 * L * t ^ 2) * (-4 * L * t)) =
          (1 / L - 4 * t ^ 2) * Real.exp (-2 * L * t ^ 2) := by
        field_simp [hLpos.ne']; ring
      rwa [heq2] at h3
    have hint : IntervalIntegrable
        (fun t : ℝ => (1 / L - 4 * t ^ 2) * Real.exp (-2 * L * t ^ 2))
        MeasureTheory.volume (-(1 / 2 : ℝ)) (1 / 2 : ℝ) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsq1 : -2 * L * (1 / 2 : ℝ) ^ 2 = -L / 2 := by ring
    have hsq2 : -2 * L * (-(1 / 2 : ℝ)) ^ 2 = -L / 2 := by ring
    rw [hsq1, hsq2]
    ring
  have hdecomp : (∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (1 - 4 * t ^ 2) * Real.exp (-2 * L * t ^ 2)) =
      (1 - 1 / L) * (∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), Real.exp (-2 * L * t ^ 2)) +
        (1 / L) * Real.exp (-L / 2) := by
    have hint1 : IntervalIntegrable (fun t : ℝ => (1 - 1 / L) * Real.exp (-2 * L * t ^ 2))
        MeasureTheory.volume (-(1 / 2 : ℝ)) (1 / 2 : ℝ) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun t : ℝ => (1 / L - 4 * t ^ 2) * Real.exp (-2 * L * t ^ 2))
        MeasureTheory.volume (-(1 / 2 : ℝ)) (1 / 2 : ℝ) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have heq : (fun t : ℝ => (1 - 4 * t ^ 2) * Real.exp (-2 * L * t ^ 2)) =
        fun t : ℝ => (1 - 1 / L) * Real.exp (-2 * L * t ^ 2) +
          (1 / L - 4 * t ^ 2) * Real.exp (-2 * L * t ^ 2) := by
      ext t; ring
    rw [heq, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul, hibp]
  let g : ℝ → ℝ := fun t => Real.exp (-(2 * L) * t ^ 2)
  have hg_int : MeasureTheory.Integrable g MeasureTheory.volume :=
    integrable_exp_neg_mul_sq h2L
  have hg_full : ∫ t : ℝ, g t = Real.sqrt (π / (2 * L)) := integral_gaussian (2 * L)
  have hsplit_R : ∫ t : ℝ, g t =
      (∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), g t) + 2 * (∫ t in Set.Ioi (1 / 2 : ℝ), g t) := by
    have hR1 : ∫ t : ℝ, g t = (∫ t in Set.Iic (1 / 2 : ℝ), g t) + ∫ t in Set.Ioi (1 / 2 : ℝ), g t := by
      rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hg_int.integrableOn hg_int.integrableOn, Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ]
    have hR2 : ∫ t in Set.Iic (1 / 2 : ℝ), g t =
        (∫ t in Set.Iic (-(1 / 2 : ℝ)), g t) + ∫ t in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ), g t := by
      have hdisj : Disjoint (Set.Iic (-(1 / 2 : ℝ))) (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)) :=
        Set.disjoint_left.mpr fun x hx1 hx2 => not_lt.mpr hx1 hx2.1
      have hunion : Set.Iic (-(1 / 2 : ℝ)) ∪ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) = Set.Iic (1 / 2 : ℝ) := by
        ext x
        simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc]
        constructor
        · rintro (h | ⟨_, h⟩) <;> linarith
        · intro h
          by_cases hx : x ≤ -(1 / 2 : ℝ)
          · exact Or.inl hx
          · exact Or.inr ⟨lt_of_not_ge hx, h⟩
      rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
        hg_int.integrableOn hg_int.integrableOn]
    have heven : ∫ t in Set.Iic (-(1 / 2 : ℝ)), g t = ∫ t in Set.Ioi (1 / 2 : ℝ), g t := by
      rw [← MeasureTheory.integral_indicator measurableSet_Iic,
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
      have hcomp := MeasureTheory.integral_neg_eq_self
        (fun t : ℝ => (Set.Iic (-(1 / 2 : ℝ))).indicator g t) MeasureTheory.volume
      rw [← hcomp]
      have hae : (fun t : ℝ => (Set.Iic (-(1 / 2 : ℝ))).indicator g (-t)) =ᵐ[MeasureTheory.volume]
          (fun t : ℝ => (Set.Ioi (1 / 2 : ℝ)).indicator g t) := by
        have hIci : Set.Ioi (1 / 2 : ℝ) =ᵐ[MeasureTheory.volume] Set.Ici (1 / 2 : ℝ) :=
          MeasureTheory.Ioi_ae_eq_Ici
        filter_upwards [hIci] with t ht
        have hiff : (-t ≤ -(1 / 2 : ℝ)) ↔ (1 / 2 ≤ t) := by constructor <;> intro h <;> linarith
        have hmem : t ∈ Set.Ioi (1 / 2 : ℝ) ↔ t ∈ Set.Ici (1 / 2 : ℝ) := iff_of_eq ht
        by_cases h : (1 / 2 : ℝ) ≤ t
        · have h1 : -t ∈ Set.Iic (-(1 / 2 : ℝ)) := hiff.mpr h
          have h2 : t ∈ Set.Ioi (1 / 2 : ℝ) := hmem.mpr h
          simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, g, neg_sq]
        · have h1 : -t ∉ Set.Iic (-(1 / 2 : ℝ)) := fun h' => h (hiff.mp h')
          have h2 : t ∉ Set.Ioi (1 / 2 : ℝ) := fun h' => h (hmem.mp h')
          simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      exact MeasureTheory.integral_congr_ae hae
    have hIoc : ∫ t in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ), g t =
        ∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), g t :=
      (intervalIntegral.integral_of_le (by norm_num)).symm
    linarith
  let T : ℝ := ∫ t in Set.Ioi (1 / 2 : ℝ), g t
  have hT_nonneg : 0 ≤ T :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le
  have hT_upper : T ≤ (1 / (2 * L)) * Real.exp (-L / 2) := by
    let h' : ℝ → ℝ := fun t => (2 * t) * Real.exp (-2 * L * t ^ 2)
    have hh'_int : MeasureTheory.IntegrableOn h' (Set.Ioi (1 / 2 : ℝ)) MeasureTheory.volume := by
      have hdom : MeasureTheory.Integrable (fun t : ℝ => (1 + 1 / L) * Real.exp (-L * t ^ 2)) MeasureTheory.volume :=
        (integrable_exp_neg_mul_sq hLpos).const_mul (1 + 1 / L)
      refine hdom.integrableOn.mono' (by fun_prop : Continuous h').aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans (by norm_num) ht
      dsimp only [h']
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
      have h1 : 2 * t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
      have h2 : L * t ^ 2 ≤ Real.exp (L * t ^ 2) := by linarith [Real.add_one_le_exp (L * t ^ 2)]
      have h3 : (1 + t ^ 2) * Real.exp (-L * t ^ 2) ≤ 1 + 1 / L := by
        have he1 : Real.exp (-L * t ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
        have he2 : t ^ 2 * Real.exp (-L * t ^ 2) ≤ 1 / L := by
          rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hLpos]
          linarith
        nlinarith
      have h4 : Real.exp (-2 * L * t ^ 2) = Real.exp (-L * t ^ 2) * Real.exp (-L * t ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h4]
      calc (2 * t) * (Real.exp (-L * t ^ 2) * Real.exp (-L * t ^ 2))
          ≤ (1 + t ^ 2) * (Real.exp (-L * t ^ 2) * Real.exp (-L * t ^ 2)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((1 + t ^ 2) * Real.exp (-L * t ^ 2)) * Real.exp (-L * t ^ 2) := by ring
        _ ≤ (1 + 1 / L) * Real.exp (-L * t ^ 2) :=
            mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    have hftc : ∫ t in Set.Ioi (1 / 2 : ℝ), h' t = (1 / (2 * L)) * Real.exp (-L / 2) := by
      let f : ℝ → ℝ := fun t => -(1 / (2 * L)) * Real.exp (-2 * L * t ^ 2)
      have hf_cont : ContinuousWithinAt f (Set.Ici (1 / 2 : ℝ)) (1 / 2 : ℝ) :=
        (by fun_prop : Continuous f).continuousWithinAt
      have hf_deriv : ∀ t ∈ Set.Ioi (1 / 2 : ℝ), HasDerivAt f (h' t) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => -2 * L * s ^ 2) (-4 * L * t) t := by
          have hp := (hasDerivAt_pow 2 t).const_mul (-2 * L)
          have heq : -2 * L * ((2 : ℕ) * t ^ (2 - 1)) = -4 * L * t := by norm_num; ring
          rwa [heq] at hp
        have h2 := h1.exp.const_mul (-(1 / (2 * L)))
        have heq2 : -(1 / (2 * L)) * (Real.exp (-2 * L * t ^ 2) * (-4 * L * t)) = h' t := by
          dsimp only [h']; field_simp [hLpos.ne']; ring
        rwa [heq2] at h2
      have hf_lim : Tendsto f atTop (nhds 0) := by
        have hsq : Tendsto (fun t : ℝ => -2 * L * t ^ 2) atTop atBot := by
          have h1 : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
          have h2 : Tendsto (fun t : ℝ => (2 * L) * t ^ 2) atTop atTop := h1.const_mul_atTop h2L
          have h3 : Tendsto (fun t : ℝ => -((2 * L) * t ^ 2)) atTop atBot :=
            tendsto_neg_atTop_atBot.comp h2
          simpa only [neg_mul] using h3
        have h3 := (Real.tendsto_exp_atBot.comp hsq).const_mul (-(1 / (2 * L)))
        simpa [f] using h3
      have hres := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hf_cont hf_deriv hh'_int hf_lim
      rw [hres]
      dsimp only [f]
      have hsq : -2 * L * (1 / 2 : ℝ) ^ 2 = -L / 2 := by ring
      rw [hsq]; ring
    rw [← hftc]
    refine MeasureTheory.setIntegral_mono_on hg_int.integrableOn hh'_int measurableSet_Ioi fun t ht => ?_
    dsimp only [g, h']
    rw [show -(2 * L) * t ^ 2 = -2 * L * t ^ 2 by ring]
    have ht1 : 1 ≤ 2 * t := by linarith [Set.mem_Ioi.mp ht]
    exact le_mul_of_one_le_left (Real.exp_pos _).le ht1
  have hg_eq : (∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), Real.exp (-2 * L * t ^ 2)) =
      Real.sqrt (π / (2 * L)) - 2 * T := by
    have h1 : (∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), Real.exp (-2 * L * t ^ 2)) =
        ∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), g t := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp only [g]; congr 1; ring
    linarith [hsplit_R, hg_full]
  rw [hdecomp, hg_eq]
  have hdiff_eq : (1 - 1 / L) * (Real.sqrt (π / (2 * L)) - 2 * T) + 1 / L * Real.exp (-L / 2) -
      (1 - 1 / L) * Real.sqrt (π / (2 * L)) =
      (1 / L) * Real.exp (-L / 2) - (1 - 1 / L) * (2 * T) := by ring
  rw [hdiff_eq]
  have h1L0 : 0 ≤ 1 - 1 / L := by rw [sub_nonneg, div_le_one hLpos]; exact hL
  have h1L1 : 1 - 1 / L ≤ 1 := by
    have : 0 < 1 / L := by positivity
    linarith
  have h2T_hi : 2 * T ≤ (1 / L) * Real.exp (-L / 2) := by
    calc 2 * T ≤ 2 * ((1 / (2 * L)) * Real.exp (-L / 2)) := by linarith [hT_upper]
      _ = (1 / L) * Real.exp (-L / 2) := by field_simp [hLpos.ne']
  have h2T_lo : 0 ≤ 2 * T := by linarith
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h1L1 h2T_lo, mul_le_mul_of_nonneg_left h2T_hi h1L0]
  · nlinarith [mul_nonneg h1L0 h2T_lo]

/-- Pointwise bound on `‖partIntegrand n τ‖` via Dedekind eta transform. -/
private lemma norm_partIntegrand_modular_le (n : ℕ) {τ : ℂ} (hτ : 0 < τ.im)
    (hdual : 2 ≤ 2 * π * (-1 / τ).im) :
    ‖partIntegrand n τ‖ ≤
      2 * Real.sqrt ‖τ‖ * Real.exp (2 * π * ((n : ℝ) - 1 / 24) * τ.im + π / 12 * (-1 / τ).im) := by
  have hτ0 : τ ≠ 0 := by intro h; rw [h] at hτ; simp at hτ
  have hq : ‖qMap (-1 / τ)‖ ≤ 1 / 4 := by
    rw [norm_qMap, show -2 * π * (-1 / τ).im = -(2 * π * (-1 / τ).im) by ring]
    exact exp_neg_le_quarter hdual
  have hP : ‖partGen (qMap (-1 / τ))‖ ≤ 2 := norm_partGen_le_two (le_refl _) hq
  have hcpow_norm : ‖(-I * τ) ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖τ‖ := by
    have hw : -I * τ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hτ0
    rw [norm_cpow_half hw, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hexp_norm : ‖cexp (π * I * (τ + 1 / τ) / 12) * cexp (-2 * π * I * (n : ℂ) * τ)‖ =
      Real.exp (2 * π * ((n : ℝ) - 1 / 24) * τ.im + π / 12 * (-1 / τ).im) := by
    rw [← Complex.exp_add, Complex.norm_exp]
    congr 1
    have h1 : (π * I * (τ + 1 / τ) / 12 + -2 * π * I * (n : ℂ) * τ) =
        (((2 * π * ((n : ℝ) - 1 / 24) : ℝ) : ℂ) * (-I * τ)) +
        (((π / 12 : ℝ) : ℂ) * (-I * (-1 / τ))) := by push_cast; ring
    rw [h1, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    simp [Complex.mul_re]
  rw [partIntegrand, partGen_modular_transform hτ]
  calc ‖(-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * (τ + 1 / τ) / 12) *
          partGen (qMap (-1 / τ)) * cexp (-2 * π * I * (n : ℂ) * τ)‖
      = ‖partGen (qMap (-1 / τ))‖ * ‖(-I * τ) ^ (1 / 2 : ℂ)‖ *
          ‖cexp (π * I * (τ + 1 / τ) / 12) * cexp (-2 * π * I * (n : ℂ) * τ)‖ := by
        simp only [norm_mul]; ring
    _ ≤ 2 * Real.sqrt ‖τ‖ *
          Real.exp (2 * π * ((n : ℝ) - 1 / 24) * τ.im + π / 12 * (-1 / τ).im) := by
        rw [hcpow_norm, hexp_norm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (Real.sqrt_nonneg _)) (Real.exp_pos _).le

/-- Algebraic identity for the `k = 1` minor-arc exponential saving. -/
private lemma re_div_one_sub_sub_real {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let z : ℂ := (r : ℂ) * cexp (2 * π * I * (x : ℂ))
    (z / (1 - z)).re - r / (1 - r) =
      -(2 * r * (1 + r) * (Real.sin (π * x)) ^ 2) /
        ((1 - r) * ((1 - r) ^ 2 + 4 * r * (Real.sin (π * x)) ^ 2)) := by
  intro z
  have hz_eq : z = (r : ℂ) * cexp (I * ((2 * π * x : ℝ) : ℂ)) := by
    dsimp only [z]; congr 2; push_cast; ring
  have hz_re : z.re = r * Real.cos (2 * π * x) := by
    rw [hz_eq, Complex.re_ofReal_mul, cexp_I_mul_ofReal_re]
  have hz_im : z.im = r * Real.sin (2 * π * x) := by
    rw [hz_eq, Complex.im_ofReal_mul, cexp_I_mul_ofReal_im]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hcos2 : 1 - Real.cos (2 * π * x) = 2 * (Real.sin (π * x)) ^ 2 := by
    rw [show 2 * π * x = 2 * (π * x) by ring, Real.cos_two_mul']
    have h := Real.sin_sq_add_cos_sq (π * x)
    linarith
  have hnormSq : Complex.normSq (1 - z) = (1 - r) ^ 2 + 4 * r * (Real.sin (π * x)) ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
      hz_re, hz_im]
    have hsc := Real.sin_sq_add_cos_sq (2 * π * x)
    nlinarith [hcos2]
  have hden_pos : 0 < (1 - r) ^ 2 + 4 * r * (Real.sin (π * x)) ^ 2 := by positivity
  have hdiv_re : (z / (1 - z)).re = (r * Real.cos (2 * π * x) - r ^ 2) / Complex.normSq (1 - z) := by
    rw [Complex.div_re, hz_re, hz_im]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
      hz_re, hz_im]
    have hsc := Real.sin_sq_add_cos_sq (2 * π * x)
    rw [← add_div]
    congr 1
    nlinarith
  rw [hdiv_re, hnormSq]
  field_simp [h1r.ne', hden_pos.ne']
  nlinarith [hcos2]

/-- Trig substitution `u = sin(θ/2)` for the circle-arc main integral. -/
private lemma circle_arc_main_re_eq (y L : ℝ) :
    (∫ θ in (-(π / 3))..(π / 3),
        ((y * Real.sqrt y : ℝ) : ℂ) * cexp (I * ((3 * θ / 2 : ℝ) : ℂ)) *
          ((Real.exp (L * Real.cos θ) : ℝ) : ℂ)).re =
      2 * (y * Real.sqrt y) * Real.exp L *
        ∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (1 - 4 * t ^ 2) * Real.exp (-2 * L * t ^ 2) := by
  let mainF : ℝ → ℂ := fun θ =>
    ((y * Real.sqrt y : ℝ) : ℂ) * cexp (I * ((3 * θ / 2 : ℝ) : ℂ)) * ((Real.exp (L * Real.cos θ) : ℝ) : ℂ)
  have hmain_int : IntervalIntegrable mainF MeasureTheory.volume (-(π / 3)) (π / 3) :=
    (by fun_prop : Continuous mainF).intervalIntegrable _ _
  have hre_comm : (∫ θ in (-(π / 3))..(π / 3), mainF θ).re =
      ∫ θ in (-(π / 3))..(π / 3), (mainF θ).re := by
    have h1 := ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hmain_int
    simpa [Complex.reCLM_apply] using h1.symm
  rw [hre_comm]
  have hre_pt : ∀ θ : ℝ, (mainF θ).re =
      (2 * (y * Real.sqrt y) * Real.exp L *
        ((1 - 4 * (Real.sin (θ / 2)) ^ 2) * Real.exp (-2 * L * (Real.sin (θ / 2)) ^ 2))) *
        ((1 / 2) * Real.cos (θ / 2)) := by
    intro θ
    have h1 : (mainF θ).re = (y * Real.sqrt y) * Real.cos (3 * θ / 2) * Real.exp (L * Real.cos θ) := by
      dsimp only [mainF]
      rw [mul_right_comm, ← Complex.ofReal_mul, Complex.re_ofReal_mul, cexp_I_mul_ofReal_re]
      ring
    rw [h1]
    have hcos3 : Real.cos (3 * θ / 2) = Real.cos (θ / 2) * (1 - 4 * (Real.sin (θ / 2)) ^ 2) := by
      have h2 : 3 * θ / 2 = 3 * (θ / 2) := by ring
      rw [h2, Real.cos_three_mul]
      have h3 := Real.sin_sq_add_cos_sq (θ / 2)
      have h4 : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := by linarith
      calc 4 * Real.cos (θ / 2) ^ 3 - 3 * Real.cos (θ / 2)
          = Real.cos (θ / 2) * (4 * Real.cos (θ / 2) ^ 2 - 3) := by ring
        _ = Real.cos (θ / 2) * (4 * (1 - Real.sin (θ / 2) ^ 2) - 3) := by rw [h4]
        _ = Real.cos (θ / 2) * (1 - 4 * Real.sin (θ / 2) ^ 2) := by ring
    have hcos1 : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have h2 : Real.cos (2 * (θ / 2)) = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 :=
        Real.cos_two_mul' (θ / 2)
      have h3 : 2 * (θ / 2) = θ := by ring
      rw [h3] at h2
      have h4 := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    rw [hcos3, hcos1,
      show L * (1 - 2 * (Real.sin (θ / 2)) ^ 2) = L + -2 * L * (Real.sin (θ / 2)) ^ 2 by ring,
      Real.exp_add]
    ring
  simp_rw [hre_pt]
  have hcomp := intervalIntegral.integral_comp_mul_deriv
    (a := -(π / 3)) (b := π / 3)
    (f := fun θ : ℝ => Real.sin (θ / 2))
    (f' := fun θ : ℝ => (1 / 2) * Real.cos (θ / 2))
    (g := fun t : ℝ => 2 * (y * Real.sqrt y) * Real.exp L * ((1 - 4 * t ^ 2) * Real.exp (-2 * L * t ^ 2)))
    (fun θ _ => by
      have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) θ := by
        simpa using (hasDerivAt_id θ).div_const 2
      have h2 := (Real.hasDerivAt_sin (θ / 2)).comp θ h1
      rwa [mul_comm] at h2)
    (by fun_prop : Continuous _).continuousOn (by fun_prop)
  have hs1 : Real.sin (-(π / 3) / 2) = -(1 / 2 : ℝ) := by
    rw [show -(π / 3) / 2 = -(π / 6) by ring, Real.sin_neg, Real.sin_pi_div_six]
  have hs2 : Real.sin ((π / 3) / 2) = 1 / 2 := by
    rw [show (π / 3) / 2 = π / 6 by ring, Real.sin_pi_div_six]
  rw [hs1, hs2, intervalIntegral.integral_const_mul] at hcomp
  exact hcomp

/-- Saddle-point parameters `m = n - 1/24`, `L = π √(2m/3)`, `y = 1 / (2 √(6m))`. -/
private noncomputable def sadM (n : ℕ) : ℝ := (n : ℝ) - 1 / 24
private noncomputable def sadL (n : ℕ) : ℝ := π * Real.sqrt (2 * sadM n / 3)
private noncomputable def sadY (n : ℕ) : ℝ := 1 / (2 * Real.sqrt (6 * sadM n))

private lemma sadM_pos {n : ℕ} (hn : 450 ≤ n) : 0 < sadM n := by
  have : (450 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold sadM; linarith

private lemma sadL_ge_54 {n : ℕ} (hn : 450 ≤ n) : (54 : ℝ) ≤ sadL n := by
  have hnR : (450 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold sadL sadM
  have hrt : (17.29 : ℝ) ≤ Real.sqrt (2 * ((n : ℝ) - 1 / 24) / 3) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  nlinarith [Real.pi_gt_d6]

private lemma sadL_pos {n : ℕ} (hn : 450 ≤ n) : 0 < sadL n := by linarith [sadL_ge_54 hn]

private lemma sadY_pos {n : ℕ} (hn : 450 ≤ n) : 0 < sadY n := by
  have := sadM_pos hn; unfold sadY; positivity

private lemma sadY_eq {n : ℕ} (hn : 450 ≤ n) : sadY n = π / (6 * sadL n) := by
  have hm := sadM_pos hn
  have h2m3 : 0 < 2 * sadM n / 3 := by linarith
  have hsqrt_rel : Real.sqrt (6 * sadM n) = 3 * Real.sqrt (2 * sadM n / 3) := by
    rw [show 6 * sadM n = 9 * (2 * sadM n / 3) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  unfold sadY sadL
  rw [hsqrt_rel]
  field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr h2m3).ne']
  norm_num

private lemma sad_two_pi_m_y {n : ℕ} (hn : 450 ≤ n) : 2 * π * sadM n * sadY n = sadL n / 2 := by
  have hm := sadM_pos hn
  have h2m3 : 0 < 2 * sadM n / 3 := by linarith
  have hsqrt_rel : Real.sqrt (6 * sadM n) = 3 * Real.sqrt (2 * sadM n / 3) := by
    rw [show 6 * sadM n = 9 * (2 * sadM n / 3) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  unfold sadY sadL
  rw [hsqrt_rel]
  have hsq := Real.sq_sqrt h2m3.le
  field_simp [(Real.sqrt_pos.mpr h2m3).ne']
  nlinarith

private lemma sad_pi_div_12y {n : ℕ} (hn : 450 ≤ n) : π / (12 * sadY n) = sadL n / 2 := by
  have hL := sadL_pos hn
  rw [sadY_eq hn]
  field_simp [Real.pi_pos.ne', hL.ne']
  norm_num

private lemma sad_fm_eq {n : ℕ} (hn : 450 ≤ n) :
    OMA.S_oeis_a306631.f (sadM n) =
      2 * (sadY n * Real.sqrt (sadY n)) * Real.exp (sadL n) * Real.sqrt (π / (2 * sadL n)) := by
  have hm := sadM_pos hn
  have hL := sadL_pos hn
  have hy := sadY_pos hn
  have h6m : 0 < 6 * sadM n := by linarith
  unfold OMA.S_oeis_a306631.f
  change Real.exp (sadL n) / (4 * sadM n * Real.sqrt 3) = _
  have h1 : Real.sqrt (sadY n) * Real.sqrt (π / (2 * sadL n)) = Real.sqrt 3 * sadY n := by
    rw [← Real.sqrt_mul hy.le, sadY_eq hn]
    have h2 : π / (6 * sadL n) * (π / (2 * sadL n)) = 3 * (π / (6 * sadL n)) ^ 2 := by
      field_simp [hL.ne']; ring
    rw [h2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
      Real.sqrt_sq (by positivity : 0 ≤ π / (6 * sadL n))]
  have hysq : sadY n ^ 2 = 1 / (24 * sadM n) := by
    unfold sadY; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt h6m.le]; ring
  have h2 : 2 * (sadY n * Real.sqrt (sadY n)) * Real.sqrt (π / (2 * sadL n)) =
      1 / (4 * sadM n * Real.sqrt 3) := by
    calc 2 * (sadY n * Real.sqrt (sadY n)) * Real.sqrt (π / (2 * sadL n))
        = 2 * sadY n * (Real.sqrt (sadY n) * Real.sqrt (π / (2 * sadL n))) := by ring
      _ = 2 * Real.sqrt 3 * sadY n ^ 2 := by rw [h1]; ring
      _ = 2 * Real.sqrt 3 * (1 / (24 * sadM n)) := by rw [hysq]
      _ = 1 / (4 * sadM n * Real.sqrt 3) := by
          have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
          field_simp [hm.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']; linarith
  calc Real.exp (sadL n) / (4 * sadM n * Real.sqrt 3)
      = (1 / (4 * sadM n * Real.sqrt 3)) * Real.exp (sadL n) := by ring
    _ = 2 * (sadY n * Real.sqrt (sadY n)) * Real.exp (sadL n) * Real.sqrt (π / (2 * sadL n)) := by
        rw [← h2]; ring

private lemma sad_yy_eq {n : ℕ} (hn : 450 ≤ n) :
    (sadY n * Real.sqrt (sadY n)) * Real.exp (sadL n) =
      OMA.S_oeis_a306631.f (sadM n) * Real.sqrt (sadL n / (2 * π)) := by
  have hL := sadL_pos hn
  rw [sad_fm_eq hn]
  have h1 : Real.sqrt (π / (2 * sadL n)) * Real.sqrt (sadL n / (2 * π)) = 1 / 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    have h2 : π / (2 * sadL n) * (sadL n / (2 * π)) = (1 / 2 : ℝ) ^ 2 := by
      field_simp [Real.pi_pos.ne', hL.ne']
    rw [h2, Real.sqrt_sq (by norm_num)]
  calc (sadY n * Real.sqrt (sadY n)) * Real.exp (sadL n)
      = 2 * (sadY n * Real.sqrt (sadY n)) * Real.exp (sadL n) * (1 / 2) := by ring
    _ = _ := by rw [← h1]; ring

private lemma circle_arc_eval {n : ℕ} (hn : 450 ≤ n) :
    |(∫ θ in (-(π / 3))..(π / 3),
        partIntegrand n (I * (sadY n : ℂ) * cexp (I * (θ : ℂ))) * ((sadY n : ℂ) * cexp (I * (θ : ℂ)))).re -
      OMA.S_oeis_a306631.f (sadM n) * (1 - 1 / sadL n)| ≤
      OMA.S_oeis_a306631.f (sadM n) *
        (Real.exp (-sadL n / 2) + 8 * Real.sqrt (sadL n) * Real.exp (-6 * sadL n)) := by
  have hL_ge := sadL_ge_54 hn
  have hL_pos := sadL_pos hn
  have hy_pos := sadY_pos hn
  have hy_eq := sadY_eq hn
  have h2pmy := sad_two_pi_m_y hn
  have hpi12y := sad_pi_div_12y hn
  have hfm_eq := sad_fm_eq hn
  let γ : ℝ → ℂ := fun θ => I * (sadY n : ℂ) * cexp (I * (θ : ℂ))
  have hle_pi3 : -(π / 3) ≤ π / 3 := by linarith [Real.pi_pos]
  have hγ_im_eq : ∀ θ : ℝ, (γ θ).im = sadY n * Real.cos θ := by
    intro θ; dsimp only [γ]
    simp [Complex.mul_re, Complex.mul_im, cexp_I_mul_ofReal_re, cexp_I_mul_ofReal_im]
  have hcos_ge_half : ∀ θ ∈ Set.Icc (-(π / 3)) (π / 3), (1 / 2 : ℝ) ≤ Real.cos θ := by
    intro θ hθ
    have h1 : |θ| ≤ π / 3 := abs_le.mpr hθ
    rw [← Real.cos_abs θ, ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg θ, h1.trans (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h1
  have hinvγ : ∀ θ : ℝ, 1 / γ θ = (-I / (sadY n : ℂ)) * cexp (-(I * (θ : ℂ))) := by
    intro θ; dsimp only [γ]
    rw [Complex.exp_neg]
    have hyC : (sadY n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
    have heC : cexp (I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    field_simp [Complex.I_ne_zero, hyC, heC]
    rw [Complex.I_sq]; ring
  have hintegrand_eq : ∀ θ ∈ Set.Icc (-(π / 3)) (π / 3),
      partIntegrand n (γ θ) * ((sadY n : ℂ) * cexp (I * (θ : ℂ))) =
        ((sadY n * Real.sqrt (sadY n) : ℝ) : ℂ) * cexp (I * ((3 * θ / 2 : ℝ) : ℂ)) *
          ((Real.exp (sadL n * Real.cos θ) : ℝ) : ℂ) * partGen (qMap (-1 / γ θ)) := by
    intro θ hθ
    have hγ_im : 0 < (γ θ).im := by rw [hγ_im_eq]; nlinarith [hcos_ge_half θ hθ]
    have hnegIγ : -I * γ θ = (sadY n : ℂ) * cexp (I * (θ : ℂ)) := by
      dsimp only [γ]
      calc -I * (I * (sadY n : ℂ) * cexp (I * (θ : ℂ)))
          = -(I * I) * (sadY n : ℂ) * cexp (I * (θ : ℂ)) := by ring
        _ = (sadY n : ℂ) * cexp (I * (θ : ℂ)) := by rw [Complex.I_mul_I]; ring
    have hcpow : (-I * γ θ) ^ (1 / 2 : ℂ) = (Real.sqrt (sadY n) : ℂ) * cexp (I * ((θ / 2 : ℝ) : ℂ)) := by
      rw [hnegIγ, cpow_half_ofReal_mul hy_pos (Complex.exp_ne_zero _)]
      congr 1
      rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _)]
      have hlog : Complex.log (cexp (I * (θ : ℂ))) = I * (θ : ℂ) := by
        refine Complex.log_exp ?_ ?_
        · simp; linarith [hθ.1, Real.pi_pos]
        · simp; linarith [hθ.2, Real.pi_pos]
      rw [hlog]; congr 1; push_cast; ring
    have hexp_real : cexp (π * I * (γ θ + 1 / γ θ) / 12) * cexp (-2 * π * I * (n : ℂ) * γ θ) =
        ((Real.exp (sadL n * Real.cos θ) : ℝ) : ℂ) := by
      rw [← Complex.exp_add, Complex.ofReal_exp]
      congr 1
      have hmC : (sadM n : ℂ) = (n : ℂ) - 1 / 24 := by unfold sadM; push_cast; ring
      have hcosC : cexp (I * (θ : ℂ)) + cexp (-(I * (θ : ℂ))) = 2 * ((Real.cos θ : ℝ) : ℂ) := by
        have hc : Complex.cos (θ : ℂ) = (cexp ((θ : ℂ) * I) + cexp (-(θ : ℂ) * I)) / 2 := by
          rw [Complex.cos]
        rw [← Complex.ofReal_cos] at hc
        have h1 : (θ : ℂ) * I = I * (θ : ℂ) := by ring
        have h2 : -(θ : ℂ) * I = -(I * (θ : ℂ)) := by ring
        rw [h1, h2] at hc
        linear_combination -2 * hc
      have h2pmyC : (2 * π * (sadM n : ℂ) * (sadY n : ℂ)) = (sadL n : ℂ) / 2 := by exact_mod_cast h2pmy
      have hpi12yC : (π : ℂ) / (12 * (sadY n : ℂ)) = (sadL n : ℂ) / 2 := by exact_mod_cast hpi12y
      calc π * I * (γ θ + 1 / γ θ) / 12 + -2 * π * I * (n : ℂ) * γ θ
          = 2 * π * (sadM n : ℂ) * (-I * γ θ) + π * I * (1 / γ θ) / 12 := by rw [hmC]; ring
        _ = (2 * π * (sadM n : ℂ) * (sadY n : ℂ)) * cexp (I * (θ : ℂ)) +
              ((π : ℂ) / (12 * (sadY n : ℂ))) * cexp (-(I * (θ : ℂ))) := by
            rw [hnegIγ, hinvγ θ]
            have hI2 : I * (-I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
            calc 2 * π * (sadM n : ℂ) * ((sadY n : ℂ) * cexp (I * (θ : ℂ))) +
                  π * I * (-I / (sadY n : ℂ) * cexp (-(I * (θ : ℂ)))) / 12
                = (2 * π * (sadM n : ℂ) * (sadY n : ℂ)) * cexp (I * (θ : ℂ)) +
                  (I * (-I)) * ((π : ℂ) / (12 * (sadY n : ℂ))) * cexp (-(I * (θ : ℂ))) := by ring
              _ = _ := by rw [hI2, one_mul]
        _ = (sadL n : ℂ) / 2 * (cexp (I * (θ : ℂ)) + cexp (-(I * (θ : ℂ)))) := by
            rw [h2pmyC, hpi12yC]; ring
        _ = ((sadL n * Real.cos θ : ℝ) : ℂ) := by rw [hcosC]; push_cast; ring
    rw [partIntegrand, partGen_modular_transform hγ_im]
    have hcomb : ((-I * γ θ) ^ (1 / 2 : ℂ) * ((sadY n : ℂ) * cexp (I * (θ : ℂ)))) =
        ((sadY n * Real.sqrt (sadY n) : ℝ) : ℂ) * cexp (I * ((3 * θ / 2 : ℝ) : ℂ)) := by
      rw [hcpow]
      have hexp3 : cexp (I * ((θ / 2 : ℝ) : ℂ)) * cexp (I * (θ : ℂ)) =
          cexp (I * ((3 * θ / 2 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [Complex.ofReal_mul]
      calc (Real.sqrt (sadY n) : ℂ) * cexp (I * ((θ / 2 : ℝ) : ℂ)) * ((sadY n : ℂ) * cexp (I * (θ : ℂ)))
          = (sadY n : ℂ) * (Real.sqrt (sadY n) : ℂ) * (cexp (I * ((θ / 2 : ℝ) : ℂ)) * cexp (I * (θ : ℂ))) := by ring
        _ = (sadY n : ℂ) * (Real.sqrt (sadY n) : ℂ) * cexp (I * ((3 * θ / 2 : ℝ) : ℂ)) := by rw [hexp3]
    calc (-I * γ θ) ^ (1 / 2 : ℂ) * cexp (π * I * (γ θ + 1 / γ θ) / 12) *
            partGen (qMap (-1 / γ θ)) * cexp (-2 * π * I * (n : ℂ) * γ θ) *
            ((sadY n : ℂ) * cexp (I * (θ : ℂ)))
        = ((-I * γ θ) ^ (1 / 2 : ℂ) * ((sadY n : ℂ) * cexp (I * (θ : ℂ)))) *
            (cexp (π * I * (γ θ + 1 / γ θ) / 12) * cexp (-2 * π * I * (n : ℂ) * γ θ)) *
            partGen (qMap (-1 / γ θ)) := by ring
      _ = ((sadY n * Real.sqrt (sadY n) : ℝ) : ℂ) * cexp (I * ((3 * θ / 2 : ℝ) : ℂ)) *
            ((Real.exp (sadL n * Real.cos θ) : ℝ) : ℂ) * partGen (qMap (-1 / γ θ)) := by
          rw [hcomb, hexp_real]
  let mainF : ℝ → ℂ := fun θ =>
    ((sadY n * Real.sqrt (sadY n) : ℝ) : ℂ) * cexp (I * ((3 * θ / 2 : ℝ) : ℂ)) *
      ((Real.exp (sadL n * Real.cos θ) : ℝ) : ℂ)
  let dualF : ℝ → ℂ := fun θ => mainF θ * (partGen (qMap (-1 / γ θ)) - 1)
  have hmain_int : IntervalIntegrable mainF MeasureTheory.volume (-(π / 3)) (π / 3) :=
    (by fun_prop : Continuous mainF).intervalIntegrable _ _
  have hdual_cont : ContinuousOn dualF (Set.Icc (-(π / 3)) (π / 3)) := by
    have hγ_cont : ContinuousOn γ (Set.Icc (-(π / 3)) (π / 3)) := by
      dsimp only [γ]; fun_prop
    have hdiv_cont : ContinuousOn (fun θ : ℝ => (-1 : ℂ) / γ θ) (Set.Icc (-(π / 3)) (π / 3)) :=
      continuousOn_const.div hγ_cont fun θ _ => by
        dsimp only [γ]
        exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne'))
          (Complex.exp_ne_zero _)
    have hcont_P : ContinuousOn (fun θ : ℝ => partGen (qMap (-1 / γ θ))) (Set.Icc (-(π / 3)) (π / 3)) := by
      refine ContinuousOn.congr ((continuousOn_partIntegrand 0).comp hdiv_cont
        fun θ hθ => neg_inv_im_pos (by rw [hγ_im_eq]; nlinarith [hcos_ge_half θ hθ]))
        fun θ _ => by simp [partIntegrand]
    exact (by fun_prop : Continuous mainF).continuousOn.mul (hcont_P.sub continuousOn_const)
  have hdual_int : IntervalIntegrable dualF MeasureTheory.volume (-(π / 3)) (π / 3) :=
    (hdual_cont.mono (by rw [Set.uIcc_of_le hle_pi3])).intervalIntegrable
  have hI_split : (∫ θ in (-(π / 3))..(π / 3),
      partIntegrand n (γ θ) * ((sadY n : ℂ) * cexp (I * (θ : ℂ)))) =
      (∫ θ in (-(π / 3))..(π / 3), mainF θ) + ∫ θ in (-(π / 3))..(π / 3), dualF θ := by
    rw [← intervalIntegral.integral_add hmain_int hdual_int]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le hle_pi3] at hθ
    dsimp only [dualF]; rw [hintegrand_eq θ hθ]; dsimp only [mainF]; ring
  have hmain_err : |(∫ θ in (-(π / 3))..(π / 3), mainF θ).re - OMA.S_oeis_a306631.f (sadM n) * (1 - 1 / sadL n)| ≤
      OMA.S_oeis_a306631.f (sadM n) * Real.exp (-sadL n / 2) := by
    rw [circle_arc_main_re_eq (sadY n) (sadL n), hfm_eq]
    have hfac : 2 * (sadY n * Real.sqrt (sadY n)) * Real.exp (sadL n) *
        (∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (1 - 4 * t ^ 2) * Real.exp (-2 * sadL n * t ^ 2)) -
        2 * (sadY n * Real.sqrt (sadY n)) * Real.exp (sadL n) * Real.sqrt (π / (2 * sadL n)) * (1 - 1 / sadL n) =
        (2 * (sadY n * Real.sqrt (sadY n)) * Real.exp (sadL n)) *
          ((∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (1 - 4 * t ^ 2) * Real.exp (-2 * sadL n * t ^ 2)) -
            (1 - 1 / sadL n) * Real.sqrt (π / (2 * sadL n))) := by ring
    rw [hfac, abs_mul, abs_of_pos (by positivity)]
    have hg := gaussian_arc_integral_bound (by linarith : 1 ≤ sadL n)
    refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_
    have hcoeff : 1 / sadL n ≤ Real.sqrt (π / (2 * sadL n)) := by
      have hsq : (1 / sadL n) ^ 2 ≤ π / (2 * sadL n) := by
        rw [div_pow, one_pow, div_le_div_iff₀ (sq_pos_of_pos hL_pos) (by positivity)]
        nlinarith [Real.pi_gt_three]
      exact (Real.le_sqrt (by positivity) (by positivity)).mpr hsq
    calc 2 * (sadY n * Real.sqrt (sadY n)) * Real.exp (sadL n) * (1 / sadL n * Real.exp (-sadL n / 2))
        = (2 * (sadY n * Real.sqrt (sadY n)) * Real.exp (sadL n) * (1 / sadL n)) * Real.exp (-sadL n / 2) := by ring
      _ ≤ (2 * (sadY n * Real.sqrt (sadY n)) * Real.exp (sadL n) * Real.sqrt (π / (2 * sadL n))) *
            Real.exp (-sadL n / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff (by positivity)) (Real.exp_pos _).le
  have hdual_err : ‖∫ θ in (-(π / 3))..(π / 3), dualF θ‖ ≤
      OMA.S_oeis_a306631.f (sadM n) * (8 * Real.sqrt (sadL n) * Real.exp (-6 * sadL n)) := by
    have hpt : ∀ θ ∈ Set.uIoc (-(π / 3)) (π / 3),
        ‖dualF θ‖ ≤ (sadY n * Real.sqrt (sadY n)) * Real.exp (sadL n) * (4 * Real.exp (-6 * sadL n)) := by
      intro θ hθ
      rw [Set.uIoc_of_le hle_pi3] at hθ
      have hcos_ge := hcos_ge_half θ ⟨hθ.1.le, hθ.2⟩
      have hnorm_main : ‖mainF θ‖ ≤ (sadY n * Real.sqrt (sadY n)) * Real.exp (sadL n) := by
        dsimp only [mainF]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          show I * ((3 * θ / 2 : ℝ) : ℂ) = ((3 * θ / 2 : ℝ) : ℂ) * I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Real.cos_le_one θ])) (by positivity)
      have hq_norm : ‖qMap (-1 / γ θ)‖ ≤ Real.exp (-6 * sadL n) := by
        rw [norm_qMap]
        refine Real.exp_le_exp.mpr ?_
        have him_eq : (-1 / γ θ).im = Real.cos θ / sadY n := by
          have h1 : -1 / γ θ = (((sadY n)⁻¹ : ℝ) : ℂ) * (I * cexp (I * ((-θ : ℝ) : ℂ))) := by
            rw [neg_div, hinvγ θ]
            have hneg_arg : -(I * (θ : ℂ)) = I * ((-θ : ℝ) : ℂ) := by push_cast; ring
            rw [hneg_arg, div_eq_mul_inv]; push_cast; ring
          rw [h1, Complex.im_ofReal_mul]
          simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
            cexp_I_mul_ofReal_re, Real.cos_neg, div_eq_inv_mul]
        rw [him_eq, hy_eq]
        have h1 : 2 * π * (Real.cos θ / (π / (6 * sadL n))) = 12 * sadL n * Real.cos θ := by
          field_simp [Real.pi_pos.ne', hL_pos.ne']; ring
        nlinarith
      have hq_quarter : Real.exp (-6 * sadL n) ≤ 1 / 4 := by
        rw [show -6 * sadL n = -(6 * sadL n) by ring]
        exact exp_neg_le_quarter (by linarith)
      have hP_err := norm_partGen_sub_one_le hq_norm hq_quarter
      dsimp only [dualF]; rw [norm_mul]
      exact mul_le_mul hnorm_main hP_err (norm_nonneg _) (by positivity)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |π / 3 - -(π / 3)| = 2 * π / 3 := by
      rw [abs_of_pos (by linarith [Real.pi_pos])]; ring
    rw [hlen] at hint_le
    refine hint_le.trans ?_
    rw [hfm_eq]
    have hpi_bound : (8 * π / 3 : ℝ) ≤ 16 * Real.sqrt (π / 2) := by
      have h2 : (π / 6 : ℝ) ≤ Real.sqrt (π / 2) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        nlinarith [Real.pi_lt_d6, Real.pi_pos]
      linarith
    have hsqrt_split : Real.sqrt (π / (2 * sadL n)) * Real.sqrt (sadL n) = Real.sqrt (π / 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hL_pos.ne']
    calc (sadY n * Real.sqrt (sadY n)) * Real.exp (sadL n) * (4 * Real.exp (-6 * sadL n)) * (2 * π / 3)
        = (sadY n * Real.sqrt (sadY n)) * Real.exp (sadL n) * Real.exp (-6 * sadL n) * (8 * π / 3) := by ring
      _ ≤ (sadY n * Real.sqrt (sadY n)) * Real.exp (sadL n) * Real.exp (-6 * sadL n) * (16 * Real.sqrt (π / 2)) :=
          mul_le_mul_of_nonneg_left hpi_bound (by positivity)
      _ = 2 * (sadY n * Real.sqrt (sadY n)) * Real.exp (sadL n) *
            (Real.sqrt (π / (2 * sadL n)) * Real.sqrt (sadL n)) * (8 * Real.exp (-6 * sadL n)) := by
          rw [hsqrt_split]; ring
      _ = 2 * (sadY n * Real.sqrt (sadY n)) * Real.exp (sadL n) * Real.sqrt (π / (2 * sadL n)) *
            (8 * Real.sqrt (sadL n) * Real.exp (-6 * sadL n)) := by ring
  change |(∫ θ in (-(π / 3))..(π / 3),
      partIntegrand n (γ θ) * ((sadY n : ℂ) * cexp (I * (θ : ℂ)))).re -
      OMA.S_oeis_a306631.f (sadM n) * (1 - 1 / sadL n)| ≤ _
  rw [hI_split, Complex.add_re]
  have htri : |(∫ θ in (-(π / 3))..(π / 3), mainF θ).re + (∫ θ in (-(π / 3))..(π / 3), dualF θ).re -
      OMA.S_oeis_a306631.f (sadM n) * (1 - 1 / sadL n)| ≤
      |(∫ θ in (-(π / 3))..(π / 3), mainF θ).re - OMA.S_oeis_a306631.f (sadM n) * (1 - 1 / sadL n)| +
      |(∫ θ in (-(π / 3))..(π / 3), dualF θ).re| := by
    have h := abs_add_le
      ((∫ θ in (-(π / 3))..(π / 3), mainF θ).re - OMA.S_oeis_a306631.f (sadM n) * (1 - 1 / sadL n))
      (∫ θ in (-(π / 3))..(π / 3), dualF θ).re
    rwa [show (∫ θ in (-(π / 3))..(π / 3), mainF θ).re - OMA.S_oeis_a306631.f (sadM n) * (1 - 1 / sadL n) +
      (∫ θ in (-(π / 3))..(π / 3), dualF θ).re =
      (∫ θ in (-(π / 3))..(π / 3), mainF θ).re + (∫ θ in (-(π / 3))..(π / 3), dualF θ).re -
      OMA.S_oeis_a306631.f (sadM n) * (1 - 1 / sadL n) by ring] at h
  have hre_le : |(∫ θ in (-(π / 3))..(π / 3), dualF θ).re| ≤ ‖∫ θ in (-(π / 3))..(π / 3), dualF θ‖ :=
    Complex.abs_re_le_norm _
  linarith [htri, hmain_err, hre_le, hdual_err]

private lemma norm_ofReal_add_ofReal_mul_I (a b : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * I‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]

private lemma neg_inv_im_ofReal_add_mul_I (a b : ℝ) :
    (-1 / ((a : ℂ) + (b : ℂ) * I)).im = b / (a ^ 2 + b ^ 2) := by
  rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg, Complex.normSq_apply]
  simp [sq]

private lemma sqrt_div_two_pi_le {L : ℝ} (_hL : 0 ≤ L) :
    Real.sqrt (L / (2 * π)) ≤ (2 / 5) * Real.sqrt L := by
  rw [show L / (2 * π) = (1 / (2 * π)) * L by ring, Real.sqrt_mul (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg L)
  rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_gt_d6]

/-- Vertical segment bound for `x = ±(√3 / 2) sadY n`, `t ∈ [sadY n / 2, sadY n]`. -/
private lemma vert_arc_bound {n : ℕ} (hn : 450 ≤ n) {s : ℝ}
    (hs2 : s ^ 2 = (3 / 4) * (sadY n) ^ 2) :
    ‖I * (∫ t in (sadY n / 2)..(sadY n), partIntegrand n ((s : ℂ) + (t : ℂ) * I))‖ ≤
      OMA.S_oeis_a306631.f (sadM n) * (Real.sqrt (sadL n) * Real.exp (-(3 / 14) * sadL n)) := by
  have hm_pos := sadM_pos hn
  have hL_ge := sadL_ge_54 hn
  have hL_pos := sadL_pos hn
  have hy_pos := sadY_pos hn
  have hy_eq := sadY_eq hn
  have h2pmy := sad_two_pi_m_y hn
  have hpi12y := sad_pi_div_12y hn
  have hyy_eq := sad_yy_eq hn
  rw [norm_mul, Complex.norm_I, one_mul]
  have hpt : ∀ t ∈ Set.uIoc (sadY n / 2) (sadY n),
      ‖partIntegrand n ((s : ℂ) + (t : ℂ) * I)‖ ≤
        4 * Real.sqrt (sadY n) * Real.exp ((11 / 14) * sadL n) := by
    intro t ht
    rw [Set.uIoc_of_le (by linarith : sadY n / 2 ≤ sadY n)] at ht
    have ht_lo : sadY n / 2 ≤ t := ht.1.le
    have ht_hi : t ≤ sadY n := ht.2
    have ht_pos : 0 < t := by linarith
    have him : 0 < ((s : ℂ) + (t : ℂ) * I).im := by simp [ht_pos]
    have hden_le : s ^ 2 + t ^ 2 ≤ (7 / 4) * (sadY n) ^ 2 := by nlinarith [hs2]
    have hden_pos : 0 < s ^ 2 + t ^ 2 := by positivity
    have hdual : 2 ≤ 2 * π * (-1 / ((s : ℂ) + (t : ℂ) * I)).im := by
      rw [neg_inv_im_ofReal_add_mul_I]
      have h1 : (2 / (7 * sadY n)) ≤ t / (s ^ 2 + t ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) hden_pos]; nlinarith
      have h2 : 2 * π * (2 / (7 * sadY n)) = 24 / 7 * sadL n := by
        rw [hy_eq]; field_simp [Real.pi_pos.ne', hL_pos.ne']; ring
      nlinarith [Real.pi_pos]
    have hmod := norm_partIntegrand_modular_le n him hdual
    have hrt : Real.sqrt ‖(s : ℂ) + (t : ℂ) * I‖ ≤ 2 * Real.sqrt (sadY n) := by
      rw [norm_ofReal_add_ofReal_mul_I]
      have h1 : Real.sqrt (s ^ 2 + t ^ 2) ≤ 4 * sadY n := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
      exact h2
    have hexp_le : 2 * π * sadM n * t + π / 12 * (-1 / ((s : ℂ) + (t : ℂ) * I)).im ≤ (11 / 14) * sadL n := by
      rw [neg_inv_im_ofReal_add_mul_I]
      let u : ℝ := t / sadY n
      have hu_lo : 1 / 2 ≤ u := by dsimp only [u]; rw [div_le_div_iff₀ (by norm_num) hy_pos]; linarith
      have hu_hi : u ≤ 1 := by dsimp only [u]; rw [div_le_one hy_pos]; linarith
      have htu : t = u * sadY n := by dsimp only [u]; field_simp [hy_pos.ne']
      have h1 : 2 * π * sadM n * t = (sadL n / 2) * u := by
        calc 2 * π * sadM n * t = (2 * π * sadM n * sadY n) * u := by rw [htu]; ring
          _ = (sadL n / 2) * u := by rw [h2pmy]
      have h2 : π / 12 * (t / (s ^ 2 + t ^ 2)) = (sadL n / 2) * (u / (3 / 4 + u ^ 2)) := by
        have hden_eq : s ^ 2 + t ^ 2 = (3 / 4 + u ^ 2) * (sadY n) ^ 2 := by rw [hs2, htu]; ring
        rw [hden_eq, htu]
        have hden_u : 0 < 3 / 4 + u ^ 2 := by positivity
        calc π / 12 * (u * sadY n / ((3 / 4 + u ^ 2) * (sadY n) ^ 2))
            = (π / (12 * sadY n)) * (u / (3 / 4 + u ^ 2)) := by field_simp [hy_pos.ne', hden_u.ne']
          _ = (sadL n / 2) * (u / (3 / 4 + u ^ 2)) := by rw [hpi12y]
      have h3 : u + u / (3 / 4 + u ^ 2) ≤ 11 / 7 := by
        have hden_u : 0 < 3 / 4 + u ^ 2 := by positivity
        rw [← sub_nonneg]
        have hid : 11 / 7 - (u + u / (3 / 4 + u ^ 2)) =
            (1 - u) * (28 * u ^ 2 - 16 * u + 33) / (28 * (3 / 4 + u ^ 2)) := by
          field_simp [hden_u.ne']; ring
        rw [hid]
        have hquad : 0 ≤ 28 * u ^ 2 - 16 * u + 33 := by nlinarith [sq_nonneg (7 * u - 2)]
        exact div_nonneg (mul_nonneg (by linarith) hquad) (by positivity)
      rw [h1, h2]
      nlinarith
    refine hmod.trans ?_
    have him_eq : ((s : ℂ) + (t : ℂ) * I).im = t := by simp
    rw [him_eq]
    have hsm : (n : ℝ) - 1 / 24 = sadM n := rfl
    rw [hsm]
    exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [show |sadY n - sadY n / 2| = sadY n / 2 by rw [abs_of_pos (by linarith)]; ring] at hle
  refine hle.trans ?_
  have hexp_split : Real.exp ((11 / 14) * sadL n) = Real.exp (sadL n) * Real.exp (-(3 / 14) * sadL n) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfm_pos : 0 < OMA.S_oeis_a306631.f (sadM n) := by unfold OMA.S_oeis_a306631.f; positivity
  calc 4 * Real.sqrt (sadY n) * Real.exp ((11 / 14) * sadL n) * (sadY n / 2)
      = 2 * ((sadY n * Real.sqrt (sadY n)) * Real.exp (sadL n)) * Real.exp (-(3 / 14) * sadL n) := by
        rw [hexp_split]; ring
    _ = OMA.S_oeis_a306631.f (sadM n) * (2 * Real.sqrt (sadL n / (2 * π)) * Real.exp (-(3 / 14) * sadL n)) := by
        rw [hyy_eq]; ring
    _ ≤ OMA.S_oeis_a306631.f (sadM n) * (Real.sqrt (sadL n) * Real.exp (-(3 / 14) * sadL n)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hfm_pos.le
        linarith [sqrt_div_two_pi_le hL_pos.le, Real.sqrt_nonneg (sadL n)]

/-- Medium horizontal arc 1: `(√3/2) sadY n ≤ |x| ≤ (3/2) sadY n`. -/
private lemma med1_arc_bound {n : ℕ} (hn : 450 ≤ n) {a b : ℝ} (hab : a ≤ b)
    (hlen : b - a = (3 / 2 - Real.sqrt 3 / 2) * sadY n)
    (hrange : ∀ x ∈ Set.Icc a b, Real.sqrt 3 / 2 * sadY n ≤ |x| ∧ |x| ≤ 3 / 2 * sadY n) :
    ‖∫ x in a..b, partIntegrand n ((x : ℂ) + (sadY n : ℂ) * I)‖ ≤
      OMA.S_oeis_a306631.f (sadM n) * ((3 / 4) * Real.sqrt (sadL n) * Real.exp (-(3 / 14) * sadL n)) := by
  have hm_pos := sadM_pos hn
  have hL_ge := sadL_ge_54 hn
  have hL_pos := sadL_pos hn
  have hy_pos := sadY_pos hn
  have hy_eq := sadY_eq hn
  have h2pmy := sad_two_pi_m_y hn
  have hpi12y := sad_pi_div_12y hn
  have hyy_eq := sad_yy_eq hn
  have hpt : ∀ x ∈ Set.uIoc a b,
      ‖partIntegrand n ((x : ℂ) + (sadY n : ℂ) * I)‖ ≤
        (14 / 5) * Real.sqrt (sadY n) * Real.exp ((11 / 14) * sadL n) := by
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    obtain ⟨hx_lo, hx_hi⟩ := hrange x ⟨hx.1.le, hx.2⟩
    have hx2_lo : (3 / 4) * (sadY n) ^ 2 ≤ x ^ 2 := by
      have h1 : (Real.sqrt 3 / 2 * sadY n) ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ (by positivity) hx_lo 2
      rw [sq_abs, mul_pow, div_pow, Real.sq_sqrt (by norm_num)] at h1; linarith
    have hx2_hi : x ^ 2 ≤ (9 / 4) * (sadY n) ^ 2 := by
      have h1 : |x| ^ 2 ≤ (3 / 2 * sadY n) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx_hi 2
      rw [sq_abs] at h1; linarith
    have him : 0 < ((x : ℂ) + (sadY n : ℂ) * I).im := by simp [hy_pos]
    have hden_pos : 0 < x ^ 2 + (sadY n) ^ 2 := by positivity
    have hdual : 2 ≤ 2 * π * (-1 / ((x : ℂ) + (sadY n : ℂ) * I)).im := by
      rw [neg_inv_im_ofReal_add_mul_I]
      have h1 : (4 / (13 * sadY n)) ≤ sadY n / (x ^ 2 + (sadY n) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) hden_pos]; nlinarith
      have h2 : 2 * π * (4 / (13 * sadY n)) = 48 / 13 * sadL n := by
        rw [hy_eq]; field_simp [Real.pi_pos.ne', hL_pos.ne']; ring
      nlinarith [Real.pi_pos]
    have hmod := norm_partIntegrand_modular_le n him hdual
    have hrt : Real.sqrt ‖(x : ℂ) + (sadY n : ℂ) * I‖ ≤ (7 / 5) * Real.sqrt (sadY n) := by
      rw [norm_ofReal_add_ofReal_mul_I]
      have h1 : Real.sqrt (x ^ 2 + (sadY n) ^ 2) ≤ (49 / 25) * sadY n := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 49 / 25),
        show Real.sqrt (49 / 25) = 7 / 5 by
          rw [show (49 / 25 : ℝ) = (7 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
      exact h2
    have hexp_le : 2 * π * sadM n * sadY n + π / 12 * (-1 / ((x : ℂ) + (sadY n : ℂ) * I)).im ≤
        (11 / 14) * sadL n := by
      rw [neg_inv_im_ofReal_add_mul_I, h2pmy]
      have h1 : sadY n / (x ^ 2 + (sadY n) ^ 2) ≤ (4 / 7) * (1 / sadY n) := by
        rw [div_le_iff₀ hden_pos,
          show (4 / 7) * (1 / sadY n) * (x ^ 2 + (sadY n) ^ 2) = (4 / 7) * (x ^ 2 + (sadY n) ^ 2) / sadY n by ring,
          le_div_iff₀ hy_pos]
        nlinarith
      have h2 : π / 12 * ((4 / 7) * (1 / sadY n)) = (4 / 7) * (sadL n / 2) := by
        rw [show π / 12 * ((4 / 7) * (1 / sadY n)) = (4 / 7) * (π / (12 * sadY n)) by ring, hpi12y]
      nlinarith [Real.pi_pos]
    refine hmod.trans ?_
    have him_eq : ((x : ℂ) + (sadY n : ℂ) * I).im = sadY n := by simp
    rw [him_eq]
    have hsm : (n : ℝ) - 1 / 24 = sadM n := rfl
    rw [hsm]
    exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_nonneg (sub_nonneg.mpr hab), hlen] at hle
  refine hle.trans ?_
  have hlen_le : 3 / 2 - Real.sqrt 3 / 2 ≤ 13 / 20 := by
    have h3 : (17 / 10 : ℝ) ≤ Real.sqrt 3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hexp_split : Real.exp ((11 / 14) * sadL n) = Real.exp (sadL n) * Real.exp (-(3 / 14) * sadL n) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfm_pos : 0 < OMA.S_oeis_a306631.f (sadM n) := by unfold OMA.S_oeis_a306631.f; positivity
  calc (14 / 5) * Real.sqrt (sadY n) * Real.exp ((11 / 14) * sadL n) * ((3 / 2 - Real.sqrt 3 / 2) * sadY n)
      ≤ (14 / 5) * Real.sqrt (sadY n) * Real.exp ((11 / 14) * sadL n) * ((13 / 20) * sadY n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen_le hy_pos.le) (by positivity)
    _ = (91 / 50) * ((sadY n * Real.sqrt (sadY n)) * Real.exp (sadL n)) * Real.exp (-(3 / 14) * sadL n) := by
        rw [hexp_split]; ring
    _ = OMA.S_oeis_a306631.f (sadM n) *
          ((91 / 50) * Real.sqrt (sadL n / (2 * π)) * Real.exp (-(3 / 14) * sadL n)) := by
        rw [hyy_eq]; ring
    _ ≤ OMA.S_oeis_a306631.f (sadM n) *
          ((3 / 4) * Real.sqrt (sadL n) * Real.exp (-(3 / 14) * sadL n)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hfm_pos.le
        linarith [sqrt_div_two_pi_le hL_pos.le, Real.sqrt_nonneg (sadL n)]

/-- Medium horizontal arc 2: `(3/2) sadY n ≤ |x| ≤ 4 sadY n`. -/
private lemma med2_arc_bound {n : ℕ} (hn : 450 ≤ n) {a b : ℝ} (hab : a ≤ b)
    (hlen : b - a = (5 / 2) * sadY n)
    (hrange : ∀ x ∈ Set.Icc a b, 3 / 2 * sadY n ≤ |x| ∧ |x| ≤ 4 * sadY n) :
    ‖∫ x in a..b, partIntegrand n ((x : ℂ) + (sadY n : ℂ) * I)‖ ≤
      OMA.S_oeis_a306631.f (sadM n) * (6 * Real.sqrt (sadL n) * Real.exp (-(9 / 26) * sadL n)) := by
  have hm_pos := sadM_pos hn
  have hL_ge := sadL_ge_54 hn
  have hL_pos := sadL_pos hn
  have hy_pos := sadY_pos hn
  have hy_eq := sadY_eq hn
  have h2pmy := sad_two_pi_m_y hn
  have hpi12y := sad_pi_div_12y hn
  have hyy_eq := sad_yy_eq hn
  have hpt : ∀ x ∈ Set.uIoc a b,
      ‖partIntegrand n ((x : ℂ) + (sadY n : ℂ) * I)‖ ≤
        6 * Real.sqrt (sadY n) * Real.exp ((17 / 26) * sadL n) := by
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    obtain ⟨hx_lo, hx_hi⟩ := hrange x ⟨hx.1.le, hx.2⟩
    have hx2_lo : (9 / 4) * (sadY n) ^ 2 ≤ x ^ 2 := by
      have h1 : (3 / 2 * sadY n) ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ (by positivity) hx_lo 2
      rw [sq_abs] at h1; linarith
    have hx2_hi : x ^ 2 ≤ 16 * (sadY n) ^ 2 := by
      have h1 : |x| ^ 2 ≤ (4 * sadY n) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx_hi 2
      rw [sq_abs] at h1; linarith
    have him : 0 < ((x : ℂ) + (sadY n : ℂ) * I).im := by simp [hy_pos]
    have hden_pos : 0 < x ^ 2 + (sadY n) ^ 2 := by positivity
    have hdual : 2 ≤ 2 * π * (-1 / ((x : ℂ) + (sadY n : ℂ) * I)).im := by
      rw [neg_inv_im_ofReal_add_mul_I]
      have h1 : (1 / (17 * sadY n)) ≤ sadY n / (x ^ 2 + (sadY n) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) hden_pos]; nlinarith
      have h2 : 2 * π * (1 / (17 * sadY n)) = 12 / 17 * sadL n := by
        rw [hy_eq]; field_simp [Real.pi_pos.ne', hL_pos.ne']; ring
      nlinarith [Real.pi_pos]
    have hmod := norm_partIntegrand_modular_le n him hdual
    have hrt : Real.sqrt ‖(x : ℂ) + (sadY n : ℂ) * I‖ ≤ 3 * Real.sqrt (sadY n) := by
      rw [norm_ofReal_add_ofReal_mul_I]
      have h1 : Real.sqrt (x ^ 2 + (sadY n) ^ 2) ≤ 9 * sadY n := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
        show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
      exact h2
    have hexp_le : 2 * π * sadM n * sadY n + π / 12 * (-1 / ((x : ℂ) + (sadY n : ℂ) * I)).im ≤
        (17 / 26) * sadL n := by
      rw [neg_inv_im_ofReal_add_mul_I, h2pmy]
      have h1 : sadY n / (x ^ 2 + (sadY n) ^ 2) ≤ (4 / 13) * (1 / sadY n) := by
        rw [div_le_iff₀ hden_pos,
          show (4 / 13) * (1 / sadY n) * (x ^ 2 + (sadY n) ^ 2) = (4 / 13) * (x ^ 2 + (sadY n) ^ 2) / sadY n by ring,
          le_div_iff₀ hy_pos]
        nlinarith
      have h2 : π / 12 * ((4 / 13) * (1 / sadY n)) = (4 / 13) * (sadL n / 2) := by
        rw [show π / 12 * ((4 / 13) * (1 / sadY n)) = (4 / 13) * (π / (12 * sadY n)) by ring, hpi12y]
      nlinarith [Real.pi_pos]
    refine hmod.trans ?_
    have him_eq : ((x : ℂ) + (sadY n : ℂ) * I).im = sadY n := by simp
    rw [him_eq]
    have hsm : (n : ℝ) - 1 / 24 = sadM n := rfl
    rw [hsm]
    exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_nonneg (sub_nonneg.mpr hab), hlen] at hle
  refine hle.trans ?_
  have hexp_split : Real.exp ((17 / 26) * sadL n) = Real.exp (sadL n) * Real.exp (-(9 / 26) * sadL n) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfm_pos : 0 < OMA.S_oeis_a306631.f (sadM n) := by unfold OMA.S_oeis_a306631.f; positivity
  calc 6 * Real.sqrt (sadY n) * Real.exp ((17 / 26) * sadL n) * ((5 / 2) * sadY n)
      = 15 * ((sadY n * Real.sqrt (sadY n)) * Real.exp (sadL n)) * Real.exp (-(9 / 26) * sadL n) := by
        rw [hexp_split]; ring
    _ = OMA.S_oeis_a306631.f (sadM n) *
          (15 * Real.sqrt (sadL n / (2 * π)) * Real.exp (-(9 / 26) * sadL n)) := by
        rw [hyy_eq]; ring
    _ ≤ OMA.S_oeis_a306631.f (sadM n) *
          (6 * Real.sqrt (sadL n) * Real.exp (-(9 / 26) * sadL n)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hfm_pos.le
        linarith [sqrt_div_two_pi_le hL_pos.le, Real.sqrt_nonneg (sadL n)]

/-- Helper for the minor arc: `P(exp(-2π y)) * exp(2π n y) ≤ 2 √y exp(L)`. -/
private lemma minor_arc_Pr_bound {n : ℕ} (hn : 450 ≤ n) :
    (partGen ((Real.exp (-2 * π * sadY n) : ℝ) : ℂ)).re * Real.exp (2 * π * (n : ℝ) * sadY n) ≤
      2 * Real.sqrt (sadY n) * Real.exp (sadL n) := by
  have hL_ge := sadL_ge_54 hn
  have hL_pos := sadL_pos hn
  have hy_pos := sadY_pos hn
  have hy_eq := sadY_eq hn
  have h2pmy := sad_two_pi_m_y hn
  have hpi12y := sad_pi_div_12y hn
  have him : 0 < ((sadY n : ℂ) * I).im := by simp [hy_pos]
  have hq_eq : qMap ((sadY n : ℂ) * I) = ((Real.exp (-2 * π * sadY n) : ℝ) : ℂ) := by
    rw [qMap, Complex.ofReal_exp]
    congr 1; push_cast
    calc 2 * (π : ℂ) * I * ((sadY n : ℂ) * I)
        = 2 * (π : ℂ) * (sadY n : ℂ) * (I * I) := by ring
      _ = -2 * (π : ℂ) * (sadY n : ℂ) := by rw [Complex.I_mul_I]; ring
  have him_inv : (-1 / ((sadY n : ℂ) * I)).im = 1 / sadY n := by
    have h := neg_inv_im_ofReal_add_mul_I 0 (sadY n)
    simp only [Complex.ofReal_zero, zero_add, zero_pow two_ne_zero] at h
    rw [h]; field_simp [hy_pos.ne']
  have hdual : 2 ≤ 2 * π * (-1 / ((sadY n : ℂ) * I)).im := by
    rw [him_inv, hy_eq]
    have h2 : 2 * π * (1 / (π / (6 * sadL n))) = 12 * sadL n := by
      field_simp [Real.pi_pos.ne', hL_pos.ne']; ring
    linarith
  have hmod := norm_partIntegrand_modular_le n him hdual
  have hnorm_yI : ‖(sadY n : ℂ) * I‖ = sadY n := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy_pos.le, Complex.norm_I, mul_one]
  have hexp_L : 2 * π * ((n : ℝ) - 1 / 24) * ((sadY n : ℂ) * I).im +
      π / 12 * (-1 / ((sadY n : ℂ) * I)).im = sadL n := by
    rw [him_inv]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero]
    have hsm : (n : ℝ) - 1 / 24 = sadM n := rfl
    rw [hsm, show π / 12 * (1 / sadY n) = π / (12 * sadY n) by ring, h2pmy, hpi12y]; ring
  rw [hnorm_yI, hexp_L] at hmod
  have hre_le : (partGen ((Real.exp (-2 * π * sadY n) : ℝ) : ℂ)).re * Real.exp (2 * π * (n : ℝ) * sadY n) ≤
      ‖partIntegrand n ((sadY n : ℂ) * I)‖ := by
    rw [partIntegrand, hq_eq, norm_mul]
    have hexp_n : ‖cexp (-2 * π * I * (n : ℂ) * ((sadY n : ℂ) * I))‖ =
        Real.exp (2 * π * (n : ℝ) * sadY n) := by
      rw [Complex.norm_exp]; congr 1
      have h1 : -2 * (π : ℂ) * I * (n : ℂ) * ((sadY n : ℂ) * I) =
          ((2 * π * (n : ℝ) * sadY n : ℝ) : ℂ) := by
        push_cast
        calc -2 * (π : ℂ) * I * (n : ℂ) * ((sadY n : ℂ) * I)
            = -2 * (π : ℂ) * (n : ℂ) * (sadY n : ℂ) * (I * I) := by ring
          _ = 2 * (π : ℂ) * (n : ℂ) * (sadY n : ℂ) := by rw [Complex.I_mul_I]; ring
      rw [h1, Complex.ofReal_re]
    rw [hexp_n]
    exact mul_le_mul_of_nonneg_right (Complex.re_le_norm _) (Real.exp_pos _).le
  exact hre_le.trans hmod

/-- Helper for the minor arc: exponential saving at `x = 4 sadY n` is at least `sadL n / 4`. -/
private lemma minor_arc_saving_ge {n : ℕ} (hn : 450 ≤ n) :
    let r : ℝ := Real.exp (-2 * π * sadY n)
    sadL n / 4 ≤
      2 * r * (1 + r) * (Real.sin (4 * π * sadY n)) ^ 2 /
        ((1 - r) * ((1 - r) ^ 2 + 4 * r * (Real.sin (4 * π * sadY n)) ^ 2)) := by
  intro r
  have hL_ge := sadL_ge_54 hn
  have hL_pos := sadL_pos hn
  have hy_pos := sadY_pos hn
  have hy_eq := sadY_eq hn
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have h2piy_le : 2 * π * sadY n ≤ 1 / 15 := by
    rw [hy_eq, show 2 * π * (π / (6 * sadL n)) = π ^ 2 / (3 * sadL n) by ring, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d6, Real.pi_pos]
  have h1mr_le : 1 - r ≤ 2 * π * sadY n := by linarith [Real.add_one_le_exp (-2 * π * sadY n)]
  have hr_ge : (14 / 15 : ℝ) ≤ r := by linarith
  have hsin4 : (4 * π * sadY n) * (99 / 100) ≤ Real.sin (4 * π * sadY n) := by
    have h1 := Real.sin_gt_sub_cube (by positivity : 0 < 4 * π * sadY n)
    have h2 : (4 * π * sadY n) ^ 2 ≤ (2 / 15) ^ 2 := by nlinarith [Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hs2_ge : 15 * (π * sadY n) ^ 2 ≤ (Real.sin (4 * π * sadY n)) ^ 2 := by
    have h1 : ((4 * π * sadY n) * (99 / 100)) ^ 2 ≤ (Real.sin (4 * π * sadY n)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin4 2
    nlinarith [sq_nonneg (π * sadY n)]
  set s2 := (Real.sin (4 * π * sadY n)) ^ 2
  have hs2_pos : 0 < s2 := sq_pos_of_pos (lt_of_lt_of_le (by positivity) hsin4)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hden_le : (1 - r) ^ 2 + 4 * r * s2 ≤ (64 / 15) * s2 := by
    have h1 : (1 - r) ^ 2 ≤ 4 * (π * sadY n) ^ 2 := by nlinarith
    have h2 : (1 - r) ^ 2 ≤ (4 / 15) * s2 := by linarith [hs2_ge]
    nlinarith [hr1]
  have h1 : (2 * r * (1 + r)) / ((2 * π * sadY n) * (64 / 15)) ≤
      2 * r * (1 + r) * s2 / ((1 - r) * ((1 - r) ^ 2 + 4 * r * s2)) := by
    have hden_prod : (1 - r) * ((1 - r) ^ 2 + 4 * r * s2) ≤ (2 * π * sadY n) * ((64 / 15) * s2) :=
      mul_le_mul h1mr_le hden_le (by positivity) (by positivity)
    have hnum_eq : 2 * r * (1 + r) / ((2 * π * sadY n) * (64 / 15)) =
        (2 * r * (1 + r) * s2) / ((2 * π * sadY n) * ((64 / 15) * s2)) := by
      field_simp [hs2_pos.ne', (by positivity : (2 * π * sadY n) ≠ 0)]
    rw [hnum_eq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_prod
  have h2 : sadL n / 4 ≤ (2 * r * (1 + r)) / ((2 * π * sadY n) * (64 / 15)) := by
    have hnum : (812 / 225 : ℝ) ≤ 2 * r * (1 + r) := by nlinarith [hr_ge]
    have h2piy_eq : 2 * π * sadY n = π ^ 2 / (3 * sadL n) := by rw [hy_eq]; ring
    rw [h2piy_eq, div_le_div_iff₀ (by norm_num) (by positivity)]
    have hpi2 : π ^ 2 ≤ (3.141593 : ℝ) ^ 2 := by nlinarith [Real.pi_lt_d6, Real.pi_pos]
    have h3 : sadL n * (π ^ 2 / (3 * sadL n) * (64 / 15)) = (64 / 45) * π ^ 2 := by
      field_simp [hL_pos.ne']; ring
    rw [h3]; nlinarith [hnum, hpi2]
  exact h2.trans h1

/-- Minor horizontal arc: `4 sadY n ≤ |x| ≤ 1/2`. -/
private lemma minor_arc_bound {n : ℕ} (hn : 450 ≤ n) {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 1 / 2)
    (hrange : ∀ x ∈ Set.Icc a b, 4 * sadY n ≤ |x| ∧ |x| ≤ 1 / 2) :
    ‖∫ x in a..b, partIntegrand n ((x : ℂ) + (sadY n : ℂ) * I)‖ ≤
      OMA.S_oeis_a306631.f (sadM n) * (sadL n * Real.sqrt (sadL n) * Real.exp (-sadL n / 4)) := by
  have hm_pos := sadM_pos hn
  have hL_ge := sadL_ge_54 hn
  have hL_pos := sadL_pos hn
  have hy_pos := sadY_pos hn
  have hy_eq := sadY_eq hn
  have hyy_eq := sad_yy_eq hn
  let r : ℝ := Real.exp (-2 * π * sadY n)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hPr_bound := minor_arc_Pr_bound hn
  have hsav_ge := minor_arc_saving_ge hn
  have h2piy_le : 2 * π * sadY n ≤ 1 / 15 := by
    rw [hy_eq, show 2 * π * (π / (6 * sadL n)) = π ^ 2 / (3 * sadL n) by ring, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d6, Real.pi_pos]
  have hpt : ∀ x ∈ Set.uIoc a b,
      ‖partIntegrand n ((x : ℂ) + (sadY n : ℂ) * I)‖ ≤
        2 * Real.sqrt (sadY n) * Real.exp (sadL n - sadL n / 4) := by
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    obtain ⟨hx_lo, hx_hi⟩ := hrange x ⟨hx.1.le, hx.2⟩
    have hq_eq : qMap ((x : ℂ) + (sadY n : ℂ) * I) = (r : ℂ) * cexp (2 * π * I * (x : ℂ)) := by
      rw [qMap, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast
      calc 2 * (π : ℂ) * I * ((x : ℂ) + (sadY n : ℂ) * I)
          = 2 * (π : ℂ) * (sadY n : ℂ) * (I * I) + 2 * (π : ℂ) * I * (x : ℂ) := by ring
        _ = -2 * (π : ℂ) * (sadY n : ℂ) + 2 * (π : ℂ) * I * (x : ℂ) := by rw [Complex.I_mul_I]; ring
    have hq_norm : ‖qMap ((x : ℂ) + (sadY n : ℂ) * I)‖ = r := by rw [norm_qMap]; simp [r]
    have hq_lt : ‖qMap ((x : ℂ) + (sadY n : ℂ) * I)‖ < 1 := by rw [hq_norm]; exact hr1
    have hk1 := norm_partGen_le_mul_exp hq_lt
    rw [hq_norm] at hk1
    rw [hq_eq, re_div_one_sub_sub_real hr0.le hr1] at hk1
    have hsin_mono : (Real.sin (4 * π * sadY n)) ^ 2 ≤ (Real.sin (π * x)) ^ 2 := by
      have h1 : Real.sin (4 * π * sadY n) ≤ Real.sin (π * |x|) := by
        refine Real.strictMonoOn_sin.monotoneOn
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          ⟨by nlinarith [Real.pi_pos, abs_nonneg x], by nlinarith [Real.pi_pos]⟩
          (by nlinarith [Real.pi_pos])
      have h2 : (Real.sin (4 * π * sadY n)) ^ 2 ≤ (Real.sin (π * |x|)) ^ 2 :=
        pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])) h1 2
      have h3 : (Real.sin (π * |x|)) ^ 2 = (Real.sin (π * x)) ^ 2 := by
        rcases le_or_gt 0 x with hx0 | hx0
        · rw [abs_of_nonneg hx0]
        · rw [abs_of_neg hx0, mul_neg, Real.sin_neg, neg_sq]
      linarith
    have hsav_x : sadL n / 4 ≤
        2 * r * (1 + r) * (Real.sin (π * x)) ^ 2 /
          ((1 - r) * ((1 - r) ^ 2 + 4 * r * (Real.sin (π * x)) ^ 2)) := by
      have hsav_ge' : sadL n / 4 ≤
          2 * r * (1 + r) * (Real.sin (4 * π * sadY n)) ^ 2 /
            ((1 - r) * ((1 - r) ^ 2 + 4 * r * (Real.sin (4 * π * sadY n)) ^ 2)) := hsav_ge
      refine hsav_ge'.trans ?_
      set u1 := (Real.sin (4 * π * sadY n)) ^ 2
      set u2 := (Real.sin (π * x)) ^ 2
      have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
      have hd1 : 0 < (1 - r) * ((1 - r) ^ 2 + 4 * r * u1) := by positivity
      have hd2 : 0 < (1 - r) * ((1 - r) ^ 2 + 4 * r * u2) := by positivity
      rw [div_le_div_iff₀ hd1 hd2]
      have hdiff : 2 * r * (1 + r) * u2 * ((1 - r) * ((1 - r) ^ 2 + 4 * r * u1)) -
          2 * r * (1 + r) * u1 * ((1 - r) * ((1 - r) ^ 2 + 4 * r * u2)) =
          2 * r * (1 + r) * (1 - r) ^ 3 * (u2 - u1) := by ring
      have hpos : 0 ≤ 2 * r * (1 + r) * (1 - r) ^ 3 * (u2 - u1) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hsin_mono)
      linarith
    have hexp_n : ‖cexp (-2 * π * I * (n : ℂ) * ((x : ℂ) + (sadY n : ℂ) * I))‖ =
        Real.exp (2 * π * (n : ℝ) * sadY n) := by
      rw [Complex.norm_exp]; congr 1
      simp [Complex.mul_re, Complex.mul_im]
    rw [partIntegrand, norm_mul, hexp_n, hq_eq]
    calc ‖partGen ((r : ℂ) * cexp (2 * π * I * (x : ℂ)))‖ * Real.exp (2 * π * (n : ℝ) * sadY n)
        ≤ (partGen (r : ℂ)).re *
            Real.exp (-(2 * r * (1 + r) * (Real.sin (π * x)) ^ 2) /
              ((1 - r) * ((1 - r) ^ 2 + 4 * r * (Real.sin (π * x)) ^ 2))) *
            Real.exp (2 * π * (n : ℝ) * sadY n) :=
          mul_le_mul_of_nonneg_right hk1 (Real.exp_pos _).le
      _ = ((partGen (r : ℂ)).re * Real.exp (2 * π * (n : ℝ) * sadY n)) *
            Real.exp (-(2 * r * (1 + r) * (Real.sin (π * x)) ^ 2 /
              ((1 - r) * ((1 - r) ^ 2 + 4 * r * (Real.sin (π * x)) ^ 2)))) := by
          rw [neg_div]; ring
      _ ≤ (2 * Real.sqrt (sadY n) * Real.exp (sadL n)) * Real.exp (-(sadL n / 4)) :=
          mul_le_mul hPr_bound (Real.exp_le_exp.mpr (neg_le_neg hsav_x)) (Real.exp_pos _).le (by positivity)
      _ = 2 * Real.sqrt (sadY n) * Real.exp (sadL n - sadL n / 4) := by
          rw [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hle
  refine hle.trans ?_
  have hstep1 : 2 * Real.sqrt (sadY n) * Real.exp (sadL n - sadL n / 4) * (b - a) ≤
      Real.sqrt (sadY n) * Real.exp (sadL n) * Real.exp (-sadL n / 4) := by
    have hexp_split : Real.exp (sadL n - sadL n / 4) = Real.exp (sadL n) * Real.exp (-sadL n / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    calc 2 * Real.sqrt (sadY n) * (Real.exp (sadL n) * Real.exp (-sadL n / 4)) * (b - a)
        = (2 * (b - a)) * (Real.sqrt (sadY n) * Real.exp (sadL n) * Real.exp (-sadL n / 4)) := by ring
      _ ≤ 1 * (Real.sqrt (sadY n) * Real.exp (sadL n) * Real.exp (-sadL n / 4)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = Real.sqrt (sadY n) * Real.exp (sadL n) * Real.exp (-sadL n / 4) := one_mul _
  refine hstep1.trans ?_
  have hfm_pos : 0 < OMA.S_oeis_a306631.f (sadM n) := by unfold OMA.S_oeis_a306631.f; positivity
  have hinv_y : (1 / sadY n) * Real.sqrt (sadL n / (2 * π)) ≤ sadL n * Real.sqrt (sadL n) := by
    rw [hy_eq, show 1 / (π / (6 * sadL n)) = (6 / π) * sadL n by field_simp [Real.pi_pos.ne', hL_pos.ne']]
    have h2 : (6 / π) * Real.sqrt (sadL n / (2 * π)) ≤ Real.sqrt (sadL n) := by
      rw [show sadL n / (2 * π) = (1 / (2 * π)) * sadL n by ring, Real.sqrt_mul (by positivity)]
      have h3 : (6 / π) * Real.sqrt (1 / (2 * π)) ≤ 1 := by
        have hsq : ((6 / π) * Real.sqrt (1 / (2 * π))) ^ 2 ≤ 1 := by
          rw [mul_pow, Real.sq_sqrt (by positivity),
            show (6 / π) ^ 2 * (1 / (2 * π)) = 18 / π ^ 3 by ring, div_le_one (by positivity)]
          nlinarith [Real.pi_gt_three, sq_nonneg π]
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 6 / π) (Real.sqrt_nonneg (1 / (2 * π)))]
      nlinarith [Real.sqrt_nonneg (sadL n)]
    nlinarith [h2, hL_pos]
  calc Real.sqrt (sadY n) * Real.exp (sadL n) * Real.exp (-sadL n / 4)
      = (1 / sadY n) * ((sadY n * Real.sqrt (sadY n)) * Real.exp (sadL n)) * Real.exp (-sadL n / 4) := by
        field_simp [hy_pos.ne']
    _ = OMA.S_oeis_a306631.f (sadM n) *
          ((1 / sadY n) * Real.sqrt (sadL n / (2 * π)) * Real.exp (-sadL n / 4)) := by
        rw [hyy_eq]; ring
    _ ≤ OMA.S_oeis_a306631.f (sadM n) *
          (sadL n * Real.sqrt (sadL n) * Real.exp (-sadL n / 4)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv_y (Real.exp_pos _).le) hfm_pos.le

/-- Polynomial tail bound: total relative error is `≤ 0.12 / L` for all `L ≥ 54`. -/
private lemma poly_rel_err_bound {L : ℝ} (hL_ge : (54 : ℝ) ≤ L) :
    (7 / 2) * Real.sqrt L * Real.exp (-(3 / 14) * L) +
      (21 * Real.sqrt L + 2 * L * Real.sqrt L) * Real.exp (-L / 4) ≤ 12 / 100 / L := by
  have hL_pos : 0 < L := by linarith
  have he1_gt : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpoly_exp : ∀ (k : ℕ) (u : ℝ), 0 ≤ u →
      (27 / 10 : ℝ) ^ k * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) ≤ Real.exp ((k : ℝ) + u) := by
    intro k u hu
    rw [Real.exp_add, show ((k : ℕ) : ℝ) = (k : ℝ) * 1 by ring, Real.exp_nat_mul]
    have h1 : (27 / 10 : ℝ) ^ k ≤ (Real.exp 1) ^ k :=
      pow_le_pow_left₀ (by norm_num) he1_gt.le k
    have h2 : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
      have h := Real.sum_le_exp_of_nonneg hu 4
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  set s := Real.sqrt L
  have hs_sq : s ^ 2 = L := Real.sq_sqrt hL_pos.le
  have hs_ge : (7 : ℝ) ≤ s := by rw [Real.le_sqrt (by norm_num) hL_pos.le]; norm_num; linarith
  let u1 : ℝ := (3 / 14) * L - 11
  have hexp1 : (27 / 10 : ℝ) ^ 11 * (1 + u1 + u1 ^ 2 / 2 + u1 ^ 3 / 6) ≤ Real.exp ((3 / 14) * L) := by
    have h := hpoly_exp 11 u1 (by dsimp only [u1]; linarith)
    rwa [show ((11 : ℕ) : ℝ) + u1 = (3 / 14) * L by dsimp only [u1]; norm_num] at h
  let u2 : ℝ := L / 4 - 13
  have hexp2 : (27 / 10 : ℝ) ^ 13 * (1 + u2 + u2 ^ 2 / 2 + u2 ^ 3 / 6) ≤ Real.exp (L / 4) := by
    have h := hpoly_exp 13 u2 (by dsimp only [u2]; linarith)
    rwa [show ((13 : ℕ) : ℝ) + u2 = L / 4 by dsimp only [u2]; norm_num] at h
  have hterm1 : (7 / 2) * s * Real.exp (-(3 / 14) * L) ≤ (2 / 100) / L := by
    rw [show -(3 / 14) * L = -((3 / 14) * L) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.exp_pos _) hL_pos]
    have hpoly1 : (7 / 2) * s * L ≤ (2 / 100) * ((27 / 10 : ℝ) ^ 11 * (1 + u1 + u1 ^ 2 / 2 + u1 ^ 3 / 6)) := by
      dsimp only [u1]
      have hd : 0 ≤ L - 54 := by linarith
      have hsL : s * L ≤ L ^ 2 / 7 := by nlinarith [hs_sq]
      nlinarith [hsL, sq_nonneg (L - 54), mul_nonneg hd (sq_nonneg (L - 54))]
    exact hpoly1.trans (mul_le_mul_of_nonneg_left hexp1 (by norm_num))
  have hterm2 : (21 * s + 2 * L * s) * Real.exp (-L / 4) ≤ (10 / 100) / L := by
    rw [show -L / 4 = -(L / 4) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.exp_pos _) hL_pos]
    have hpoly2 : (21 * s + 2 * L * s) * L ≤
        (10 / 100) * ((27 / 10 : ℝ) ^ 13 * (1 + u2 + u2 ^ 2 / 2 + u2 ^ 3 / 6)) := by
      dsimp only [u2]
      have hd : 0 ≤ L - 54 := by linarith
      have hs_le : s ≤ L / 7 := by nlinarith [hs_sq]
      have hlhs_le : (21 * s + 2 * L * s) * L ≤ (3 * L ^ 2 + (2 / 7) * L ^ 3) := by nlinarith [hs_le]
      nlinarith [hlhs_le, sq_nonneg (L - 54), mul_nonneg hd (sq_nonneg (L - 54))]
    exact hpoly2.trans (mul_le_mul_of_nonneg_left hexp2 (by norm_num))
  linarith [show (2 / 100) / L + (10 / 100) / L = 12 / 100 / L by ring]

/-- Total error bound `|p(n) - f(sadM n) * (1 - 1 / sadL n)| ≤ f(sadM n) * (0.12 / sadL n)`. -/
private lemma partCard_saddle_approx {n : ℕ} (hn : 450 ≤ n) :
    |(partCard n : ℝ) - OMA.S_oeis_a306631.f (sadM n) * (1 - 1 / sadL n)| ≤
      OMA.S_oeis_a306631.f (sadM n) * (12 / 100 / sadL n) := by
  have hm_pos := sadM_pos hn
  have hL_ge := sadL_ge_54 hn
  have hL_pos := sadL_pos hn
  have hy_pos := sadY_pos hn
  have hy_eq := sadY_eq hn
  let x₀ : ℝ := Real.sqrt 3 / 2 * sadY n
  let x₁ : ℝ := 3 / 2 * sadY n
  let x₂ : ℝ := 4 * sadY n
  have hx2_lt_half : x₂ < 1 / 2 := by
    dsimp only [x₂]
    rw [hy_eq, show 4 * (π / (6 * sadL n)) = 2 * π / (3 * sadL n) by ring, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d6]
  have hx0_le_x1 : x₀ ≤ x₁ := by
    dsimp only [x₀, x₁]
    have h3 : Real.sqrt 3 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith
  have hcontour := partCard_eq_contour_sum n hy_pos
  dsimp only at hcontour
  have hre_contour := congr_arg Complex.re hcontour
  simp only [Complex.natCast_re, Complex.add_re, Complex.sub_re] at hre_contour
  have harc := circle_arc_eval hn
  have hvL := vert_arc_bound hn (s := -x₀) (by
    dsimp only [x₀]; rw [neg_sq, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring)
  have hvR := vert_arc_bound hn (s := x₀) (by
    dsimp only [x₀]; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring)
  have hm1L := med1_arc_bound hn (a := -x₁) (b := -x₀) (by linarith) (by dsimp only [x₀, x₁]; ring)
    (fun x hx => by
      have hxneg : x ≤ 0 := by linarith [hx.2, show 0 ≤ x₀ by dsimp only [x₀]; positivity]
      rw [abs_of_nonpos hxneg]; dsimp only [x₀, x₁] at hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have hm1R := med1_arc_bound hn (a := x₀) (b := x₁) hx0_le_x1 (by dsimp only [x₀, x₁]; ring)
    (fun x hx => by
      have hxpos : 0 ≤ x := by linarith [hx.1, show 0 ≤ x₀ by dsimp only [x₀]; positivity]
      rw [abs_of_nonneg hxpos]; dsimp only [x₀, x₁] at hx; exact ⟨hx.1, hx.2⟩)
  have hm2L := med2_arc_bound hn (a := -x₂) (b := -x₁) (by dsimp only [x₁, x₂]; linarith)
    (by dsimp only [x₁, x₂]; ring)
    (fun x hx => by
      have hxneg : x ≤ 0 := by linarith [hx.2, show 0 ≤ x₁ by dsimp only [x₁]; positivity]
      rw [abs_of_nonpos hxneg]; dsimp only [x₁, x₂] at hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have hm2R := med2_arc_bound hn (a := x₁) (b := x₂) (by dsimp only [x₁, x₂]; linarith)
    (by dsimp only [x₁, x₂]; ring)
    (fun x hx => by
      have hxpos : 0 ≤ x := by linarith [hx.1, show 0 ≤ x₁ by dsimp only [x₁]; positivity]
      rw [abs_of_nonneg hxpos]; dsimp only [x₁, x₂] at hx; exact ⟨hx.1, hx.2⟩)
  have hminL := minor_arc_bound hn (a := -(1 / 2 : ℝ)) (b := -x₂) (by linarith) (by dsimp only [x₂]; linarith)
    (fun x hx => by
      have hxneg : x ≤ 0 := by linarith [hx.2, show 0 ≤ x₂ by dsimp only [x₂]; positivity]
      rw [abs_of_nonpos hxneg]; dsimp only [x₂] at hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have hminR := minor_arc_bound hn (a := x₂) (b := 1 / 2) (by linarith) (by dsimp only [x₂]; linarith)
    (fun x hx => by
      have hxpos : 0 ≤ x := by linarith [hx.1, show 0 ≤ x₂ by dsimp only [x₂]; positivity]
      rw [abs_of_nonneg hxpos]; dsimp only [x₂] at hx; exact ⟨hx.1, hx.2⟩)
  have hfm_pos : 0 < OMA.S_oeis_a306631.f (sadM n) := by unfold OMA.S_oeis_a306631.f; positivity
  set a0 := (∫ θ in (-(π / 3))..(π / 3),
    partIntegrand n (I * (sadY n : ℂ) * cexp (I * (θ : ℂ))) * ((sadY n : ℂ) * cexp (I * (θ : ℂ)))).re -
    OMA.S_oeis_a306631.f (sadM n) * (1 - 1 / sadL n)
  set z1 := I * (∫ t in (sadY n / 2)..(sadY n), partIntegrand n (((-x₀ : ℝ) : ℂ) + (t : ℂ) * I))
  set z2 := I * (∫ t in (sadY n / 2)..(sadY n), partIntegrand n ((x₀ : ℂ) + (t : ℂ) * I))
  set z3 := ∫ x in (-x₁)..(-x₀), partIntegrand n ((x : ℂ) + (sadY n : ℂ) * I)
  set z4 := ∫ x in x₀..x₁, partIntegrand n ((x : ℂ) + (sadY n : ℂ) * I)
  set z5 := ∫ x in (-x₂)..(-x₁), partIntegrand n ((x : ℂ) + (sadY n : ℂ) * I)
  set z6 := ∫ x in x₁..x₂, partIntegrand n ((x : ℂ) + (sadY n : ℂ) * I)
  set z7 := ∫ x in (-(1 / 2 : ℝ))..(-x₂), partIntegrand n ((x : ℂ) + (sadY n : ℂ) * I)
  set z8 := ∫ x in x₂..(1 / 2 : ℝ), partIntegrand n ((x : ℂ) + (sadY n : ℂ) * I)
  have heq : (partCard n : ℝ) - OMA.S_oeis_a306631.f (sadM n) * (1 - 1 / sadL n) =
      a0 - z1.re + z2.re + z3.re + z4.re + z5.re + z6.re + z7.re + z8.re := by
    linarith [hre_contour]
  have htri : |(partCard n : ℝ) - OMA.S_oeis_a306631.f (sadM n) * (1 - 1 / sadL n)| ≤
      |a0| + ‖z1‖ + ‖z2‖ + ‖z3‖ + ‖z4‖ + ‖z5‖ + ‖z6‖ + ‖z7‖ + ‖z8‖ := by
    rw [heq]
    have h1 : |a0 - z1.re + z2.re + z3.re + z4.re + z5.re + z6.re + z7.re + z8.re| ≤
        |a0| + |z1.re| + |z2.re| + |z3.re| + |z4.re| + |z5.re| + |z6.re| + |z7.re| + |z8.re| := by
      linarith [abs_add_le (a0 - z1.re + z2.re + z3.re + z4.re + z5.re + z6.re + z7.re) z8.re,
        abs_add_le (a0 - z1.re + z2.re + z3.re + z4.re + z5.re + z6.re) z7.re,
        abs_add_le (a0 - z1.re + z2.re + z3.re + z4.re + z5.re) z6.re,
        abs_add_le (a0 - z1.re + z2.re + z3.re + z4.re) z5.re,
        abs_add_le (a0 - z1.re + z2.re + z3.re) z4.re,
        abs_add_le (a0 - z1.re + z2.re) z3.re,
        abs_add_le (a0 - z1.re) z2.re,
        abs_sub a0 z1.re]
    linarith [h1, Complex.abs_re_le_norm z1, Complex.abs_re_le_norm z2, Complex.abs_re_le_norm z3,
      Complex.abs_re_le_norm z4, Complex.abs_re_le_norm z5, Complex.abs_re_le_norm z6,
      Complex.abs_re_le_norm z7, Complex.abs_re_le_norm z8]
  have he1 : Real.exp (-sadL n / 2) ≤ Real.sqrt (sadL n) * Real.exp (-sadL n / 4) := by
    have h1 : Real.exp (-sadL n / 2) ≤ Real.exp (-sadL n / 4) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 : ℝ) ≤ Real.sqrt (sadL n) := by rw [Real.le_sqrt (by norm_num) hL_pos.le]; linarith
    nlinarith [Real.exp_pos (-sadL n / 4)]
  have he2 : Real.exp (-6 * sadL n) ≤ Real.exp (-sadL n / 4) := Real.exp_le_exp.mpr (by linarith)
  have he3 : Real.exp (-(9 / 26) * sadL n) ≤ Real.exp (-sadL n / 4) := Real.exp_le_exp.mpr (by linarith)
  have hsum_le : |a0| + ‖z1‖ + ‖z2‖ + ‖z3‖ + ‖z4‖ + ‖z5‖ + ‖z6‖ + ‖z7‖ + ‖z8‖ ≤
      OMA.S_oeis_a306631.f (sadM n) *
        ((7 / 2) * Real.sqrt (sadL n) * Real.exp (-(3 / 14) * sadL n) +
         (21 * Real.sqrt (sadL n) + 2 * sadL n * Real.sqrt (sadL n)) * Real.exp (-sadL n / 4)) := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt (sadL n) := Real.sqrt_nonneg _
    have hE : Real.exp (-sadL n / 2) + 8 * Real.sqrt (sadL n) * Real.exp (-6 * sadL n) +
        12 * Real.sqrt (sadL n) * Real.exp (-(9 / 26) * sadL n) ≤
        21 * Real.sqrt (sadL n) * Real.exp (-sadL n / 4) := by
      nlinarith [he1, he2, he3, hsqrt_nonneg]
    have h1 : |a0| + ‖z1‖ + ‖z2‖ + ‖z3‖ + ‖z4‖ + ‖z5‖ + ‖z6‖ + ‖z7‖ + ‖z8‖ ≤
        OMA.S_oeis_a306631.f (sadM n) *
          ((Real.exp (-sadL n / 2) + 8 * Real.sqrt (sadL n) * Real.exp (-6 * sadL n) +
            12 * Real.sqrt (sadL n) * Real.exp (-(9 / 26) * sadL n)) +
           (7 / 2) * Real.sqrt (sadL n) * Real.exp (-(3 / 14) * sadL n) +
           2 * sadL n * Real.sqrt (sadL n) * Real.exp (-sadL n / 4)) := by
      linarith [harc, hvL, hvR, hm1L, hm1R, hm2L, hm2R, hminL, hminR]
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [hE]) hfm_pos.le)
  exact htri.trans (hsum_le.trans (mul_le_mul_of_nonneg_left (poly_rel_err_bound hL_ge) hfm_pos.le))

private lemma exp_neg_le_of_lower {rn Δ : ℝ} (hrn : (21 : ℝ) ≤ rn) (hΔ : (53 / 1000) / rn ≤ Δ) :
    Real.exp (-Δ) ≤ 1 - (50 / 1000) / rn := by
  have hrn_pos : 0 < rn := by linarith
  have h1 : 1 + (53 / 1000) / rn ≤ Real.exp Δ := by linarith [Real.add_one_le_exp Δ, hΔ]
  have hpos : 0 < 1 - (50 / 1000) / rn := by
    have : (50 / 1000) / rn < 1 := by rw [div_lt_one hrn_pos]; linarith
    linarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hpos]
  have h2 : (1 - (50 / 1000) / rn)⁻¹ ≤ 1 + (53 / 1000) / rn := by
    rw [inv_le_comm₀ hpos (by positivity)]
    have h3 : (50 / 1000) * (53 / 1000) / rn ^ 2 ≤ (3 / 1000) / rn := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hrn_pos) hrn_pos]; nlinarith [hrn]
    have h4 : (1 - (50 / 1000) / rn) * (1 + (53 / 1000) / rn) =
        1 + (3 / 1000) / rn - (50 / 1000) * (53 / 1000) / rn ^ 2 := by
      field_simp [hrn_pos.ne']; ring
    have h5 : (1 : ℝ) ≤ (1 - (50 / 1000) / rn) * (1 + (53 / 1000) / rn) := by linarith
    rw [← div_le_iff₀ (by positivity : 0 < 1 + (53 / 1000) / rn), one_div] at h5
    exact h5
  exact h2.trans h1

/-- Bounds on `1 / sadL n` and `π √(2n/3) - sadL n` for `n ≥ 450`. -/
private lemma sadL_gap_bounds {n : ℕ} (hn : 450 ≤ n) :
    let rn : ℝ := Real.sqrt (n : ℝ)
    let Ln : ℝ := π * Real.sqrt (2 / 3) * rn
    (53 / 1000) / rn ≤ Ln - sadL n ∧
    Ln - sadL n ≤ (55 / 1000) / rn ∧
    (389 / 1000) / rn ≤ 1 / sadL n ∧
    1 / sadL n ≤ (391 / 1000) / rn := by
  intro rn Ln
  have hnR : (450 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_pos := sadM_pos hn
  set rm := Real.sqrt (sadM n)
  have hrn_pos : 0 < rn := Real.sqrt_pos.mpr (by linarith)
  have hrm_pos : 0 < rm := Real.sqrt_pos.mpr hm_pos
  have hrn_sq : rn ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
  have hrm_sq : rm ^ 2 = sadM n := Real.sq_sqrt hm_pos.le
  have hrm_lt_rn : rm < rn := Real.sqrt_lt_sqrt hm_pos.le (by unfold sadM; linarith)
  let K : ℝ := π * Real.sqrt (2 / 3)
  have hK_lo : (2565 / 1000 : ℝ) < K := by
    dsimp only [K]
    have h1 : (81649 / 100000 : ℝ) < Real.sqrt (2 / 3) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith [Real.pi_gt_d6]
  have hK_hi : K < (2566 / 1000 : ℝ) := by
    dsimp only [K]
    have h1 : Real.sqrt (2 / 3) < (81650 / 100000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith [Real.pi_lt_d6, Real.pi_pos, Real.sqrt_nonneg (2 / 3)]
  have hL_eq_Krm : sadL n = K * rm := by
    unfold sadL; dsimp only [K, rm]
    rw [show 2 * sadM n / 3 = (2 / 3) * sadM n by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3), mul_assoc]
  have hdiff_r : (rn - rm) * (rn + rm) = 1 / 24 := by unfold sadM at hrm_sq; nlinarith [hrn_sq, hrm_sq]
  have hrm_lo999 : (999 / 1000) * rn ≤ rm := by
    have : ((999 / 1000) * rn) ^ 2 ≤ sadM n := by unfold sadM; nlinarith [hrn_sq, hnR]
    nlinarith [hrm_sq, hrm_pos, hrn_pos]
  have hΔ_lo : (53 / 1000) / rn ≤ Ln - sadL n := by
    change (53 / 1000) / rn ≤ K * rn - sadL n
    rw [hL_eq_Krm, ← mul_sub, div_le_iff₀ hrn_pos]
    have h1 : (1 / 48 : ℝ) ≤ (rn - rm) * rn := by nlinarith [hdiff_r, hrm_lt_rn]
    nlinarith [hK_lo, h1]
  have hΔ_hi : Ln - sadL n ≤ (55 / 1000) / rn := by
    change K * rn - sadL n ≤ (55 / 1000) / rn
    rw [hL_eq_Krm, ← mul_sub, le_div_iff₀ hrn_pos]
    have h1 : (rn - rm) * rn ≤ 1000 / (24 * 1999) := by nlinarith [hdiff_r, hrm_lo999, hrm_lt_rn]
    nlinarith [hK_hi, h1, show (0 : ℝ) ≤ rn - rm by linarith]
  have h1L_hi : 1 / sadL n ≤ (391 / 1000) / rn := by
    rw [hL_eq_Krm, div_le_div_iff₀ (by positivity) hrn_pos]
    nlinarith [hK_lo, hrm_lo999]
  have h1L_lo : (389 / 1000) / rn ≤ 1 / sadL n := by
    rw [hL_eq_Krm, div_le_div_iff₀ hrn_pos (by positivity)]
    nlinarith [hK_hi, hrm_lt_rn]
  exact ⟨hΔ_lo, hΔ_hi, h1L_lo, h1L_hi⟩

/-- Comparison bounds between `f (sadM n)` and `f n` plus `1 / sadL n` bounds for `n ≥ 450`. -/
private lemma f_sadM_comparison {n : ℕ} (hn : 450 ≤ n) :
    let rn : ℝ := Real.sqrt (n : ℝ)
    OMA.S_oeis_a306631.f n * (1 - (55 / 1000) / rn) < OMA.S_oeis_a306631.f (sadM n) ∧
    OMA.S_oeis_a306631.f (sadM n) ≤ OMA.S_oeis_a306631.f n * (1 - (45 / 1000) / rn) ∧
    (389 / 1000) / rn ≤ 1 / sadL n ∧
    1 / sadL n ≤ (391 / 1000) / rn := by
  intro rn
  have hnR : (450 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_pos := sadM_pos hn
  have hfn_pos : 0 < OMA.S_oeis_a306631.f n := by unfold OMA.S_oeis_a306631.f; positivity
  have hrn_pos : 0 < rn := Real.sqrt_pos.mpr (by linarith)
  have hrn_sq : rn ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
  have hrn_ge : (21 : ℝ) ≤ rn := by rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  obtain ⟨hΔ_lo, hΔ_hi, h1L_lo, h1L_hi⟩ := sadL_gap_bounds hn
  set Ln : ℝ := π * Real.sqrt (2 / 3) * rn
  have hfn_eq : OMA.S_oeis_a306631.f n = Real.exp Ln / (4 * (n : ℝ) * Real.sqrt 3) := by
    unfold OMA.S_oeis_a306631.f; dsimp only [Ln, rn]
    rw [show 2 * (n : ℝ) / 3 = (2 / 3) * (n : ℝ) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
      ← mul_assoc]
  have hratio : OMA.S_oeis_a306631.f (sadM n) / OMA.S_oeis_a306631.f n =
      ((n : ℝ) / sadM n) * Real.exp (-(Ln - sadL n)) := by
    have hfm_eq2 : OMA.S_oeis_a306631.f (sadM n) = Real.exp (sadL n) / (4 * sadM n * Real.sqrt 3) := rfl
    rw [hfm_eq2, hfn_eq, Real.exp_neg]
    have hexp_div : Real.exp (sadL n) / Real.exp Ln = (Real.exp (Ln - sadL n))⁻¹ := by
      rw [← Real.exp_sub, ← Real.exp_neg]; congr 1; ring
    have hr3 : (Real.sqrt 3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    calc Real.exp (sadL n) / (4 * sadM n * Real.sqrt 3) / (Real.exp Ln / (4 * (n : ℝ) * Real.sqrt 3))
        = ((n : ℝ) / sadM n) * (Real.exp (sadL n) / Real.exp Ln) := by
          field_simp [hm_pos.ne', (by linarith : (n : ℝ) ≠ 0), hr3]
      _ = ((n : ℝ) / sadM n) * (Real.exp (Ln - sadL n))⁻¹ := by rw [hexp_div]
  have hnm_ge : 1 < (n : ℝ) / sadM n := (one_lt_div hm_pos).mpr (by unfold sadM; linarith)
  have hnm_le : (n : ℝ) / sadM n ≤ 1 + 1 / (20 * (n : ℝ)) := by
    rw [div_le_iff₀ hm_pos, show (1 + 1 / (20 * (n : ℝ))) * sadM n = sadM n + sadM n / (20 * (n : ℝ)) by ring]
    have h2 : (1 / 24 : ℝ) ≤ sadM n / (20 * (n : ℝ)) := by
      rw [le_div_iff₀ (by linarith)]; unfold sadM; linarith
    unfold sadM at h2 ⊢; linarith
  have hexp_neg_lo : 1 - (55 / 1000) / rn ≤ Real.exp (-(Ln - sadL n)) := by
    linarith [Real.add_one_le_exp (-(Ln - sadL n)), hΔ_hi]
  have hexp_neg_hi : Real.exp (-(Ln - sadL n)) ≤ 1 - (50 / 1000) / rn :=
    exp_neg_le_of_lower hrn_ge hΔ_lo
  have hfm_ge : OMA.S_oeis_a306631.f n * (1 - (55 / 1000) / rn) < OMA.S_oeis_a306631.f (sadM n) := by
    have hpos : 0 < 1 - (55 / 1000) / rn := by
      have : (55 / 1000) / rn < 1 := by rw [div_lt_one hrn_pos]; linarith
      linarith
    have h1 : (1 - (55 / 1000) / rn) < ((n : ℝ) / sadM n) * Real.exp (-(Ln - sadL n)) :=
      calc 1 - (55 / 1000) / rn
          = 1 * (1 - (55 / 1000) / rn) := (one_mul _).symm
        _ < ((n : ℝ) / sadM n) * (1 - (55 / 1000) / rn) := mul_lt_mul_of_pos_right hnm_ge hpos
        _ ≤ ((n : ℝ) / sadM n) * Real.exp (-(Ln - sadL n)) :=
            mul_le_mul_of_nonneg_left hexp_neg_lo (by positivity)
    rw [← hratio] at h1
    rw [mul_comm]
    exact (lt_div_iff₀ hfn_pos).mp h1
  have hfm_le : OMA.S_oeis_a306631.f (sadM n) ≤ OMA.S_oeis_a306631.f n * (1 - (45 / 1000) / rn) := by
    have h1 : ((n : ℝ) / sadM n) * Real.exp (-(Ln - sadL n)) ≤ 1 - (45 / 1000) / rn := by
      have h2 := mul_le_mul hnm_le hexp_neg_hi (Real.exp_pos _).le (by positivity)
      refine h2.trans ?_
      have h3 : 1 / (20 * (n : ℝ)) ≤ (5 / 1000) / rn := by
        rw [div_le_div_iff₀ (by linarith) hrn_pos]; nlinarith [hrn_sq, hrn_ge]
      have hprod : 0 ≤ (1 / (20 * (n : ℝ))) * ((50 / 1000) / rn) := by positivity
      have hexp : (1 + 1 / (20 * (n : ℝ))) * (1 - (50 / 1000) / rn) =
          1 + 1 / (20 * (n : ℝ)) - (50 / 1000) / rn - (1 / (20 * (n : ℝ))) * ((50 / 1000) / rn) := by ring
      have hsub : 1 + (5 / 1000) / rn - (50 / 1000) / rn = 1 - (45 / 1000) / rn := by ring
      linarith [hexp, h3, hprod, hsub]
    rw [← hratio] at h1
    rw [mul_comm]
    exact (div_le_iff₀ hfn_pos).mp h1
  exact ⟨hfm_ge, hfm_le, h1L_lo, h1L_hi⟩

/-- Complete asymptotic proof of `OMA.R_oeis_a306631_R1.H1` for all `n ≥ 450`. -/
private lemma H1_of_ge_450 {n : ℕ} (hn : 450 ≤ n) :
    OMA.S_oeis_a306631.f n * (1 - 1 / (2 * Real.sqrt n)) < (partCard n : ℝ) ∧
    (partCard n : ℝ) < OMA.S_oeis_a306631.f n * (1 - 1 / (3 * Real.sqrt n)) := by
  have hnR : (450 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_pos := sadM_pos hn
  have hfm_pos : 0 < OMA.S_oeis_a306631.f (sadM n) := by unfold OMA.S_oeis_a306631.f; positivity
  have hfn_pos : 0 < OMA.S_oeis_a306631.f n := by unfold OMA.S_oeis_a306631.f; positivity
  have htot_err := partCard_saddle_approx hn
  obtain ⟨hfm_ge, hfm_le, h1L_lo, h1L_hi⟩ := f_sadM_comparison hn
  set rn := Real.sqrt (n : ℝ)
  have hrn_pos : 0 < rn := Real.sqrt_pos.mpr (by linarith)
  have hrn_ge : (21 : ℝ) ≤ rn := by rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  obtain ⟨hlo_p, hhi_p⟩ := abs_le.mp htot_err
  constructor
  · have h1 : OMA.S_oeis_a306631.f (sadM n) * (1 - (112 / 100) / sadL n) ≤ (partCard n : ℝ) := by
      linarith [show OMA.S_oeis_a306631.f (sadM n) * (1 - 1 / sadL n) -
        OMA.S_oeis_a306631.f (sadM n) * (12 / 100 / sadL n) =
        OMA.S_oeis_a306631.f (sadM n) * (1 - (112 / 100) / sadL n) by ring]
    have h2 : 1 - (440 / 1000) / rn ≤ 1 - (112 / 100) / sadL n := by
      have : (112 / 100) / sadL n ≤ (440 / 1000) / rn := by
        have h3 := mul_le_mul_of_nonneg_left h1L_hi (by norm_num : (0 : ℝ) ≤ 112 / 100)
        have h4 : (112 / 100) * ((391 / 1000) / rn) ≤ (440 / 1000) / rn := by
          rw [show (112 / 100) * ((391 / 1000) / rn) = ((112 / 100) * (391 / 1000)) / rn by ring]
          exact div_le_div_of_nonneg_right (by norm_num) hrn_pos.le
        linarith [show (112 / 100) / sadL n = (112 / 100) * (1 / sadL n) by ring]
      linarith
    have h3 : 1 - 1 / (2 * rn) < (1 - (55 / 1000) / rn) * (1 - (440 / 1000) / rn) := by
      have h4 : (1 - (55 / 1000) / rn) * (1 - (440 / 1000) / rn) =
          1 - (495 / 1000) / rn + (55 / 1000) * (440 / 1000) / rn ^ 2 := by
        field_simp [hrn_pos.ne']; ring
      rw [h4]
      have h5 : (495 / 1000) / rn < 1 / (2 * rn) := by rw [div_lt_div_iff₀ hrn_pos (by positivity)]; linarith
      have h6 : 0 < (55 / 1000) * (440 / 1000) / rn ^ 2 := by positivity
      linarith
    have h4 : 0 < 1 - (440 / 1000) / rn := by
      have : (440 / 1000) / rn < 1 := by rw [div_lt_one hrn_pos]; linarith
      linarith
    calc OMA.S_oeis_a306631.f n * (1 - 1 / (2 * rn))
        < OMA.S_oeis_a306631.f n * ((1 - (55 / 1000) / rn) * (1 - (440 / 1000) / rn)) :=
          mul_lt_mul_of_pos_left h3 hfn_pos
      _ = (OMA.S_oeis_a306631.f n * (1 - (55 / 1000) / rn)) * (1 - (440 / 1000) / rn) := by ring
      _ < OMA.S_oeis_a306631.f (sadM n) * (1 - (440 / 1000) / rn) := mul_lt_mul_of_pos_right hfm_ge h4
      _ ≤ OMA.S_oeis_a306631.f (sadM n) * (1 - (112 / 100) / sadL n) := mul_le_mul_of_nonneg_left h2 hfm_pos.le
      _ ≤ (partCard n : ℝ) := h1
  · have h1 : (partCard n : ℝ) ≤ OMA.S_oeis_a306631.f (sadM n) * (1 - (88 / 100) / sadL n) := by
      linarith [show OMA.S_oeis_a306631.f (sadM n) * (1 - 1 / sadL n) +
        OMA.S_oeis_a306631.f (sadM n) * (12 / 100 / sadL n) =
        OMA.S_oeis_a306631.f (sadM n) * (1 - (88 / 100) / sadL n) by ring]
    have h2 : 1 - (88 / 100) / sadL n ≤ 1 - (340 / 1000) / rn := by
      have : (340 / 1000) / rn ≤ (88 / 100) / sadL n := by
        have h3 := mul_le_mul_of_nonneg_left h1L_lo (by norm_num : (0 : ℝ) ≤ 88 / 100)
        have h4 : (340 / 1000) / rn ≤ (88 / 100) * ((389 / 1000) / rn) := by
          rw [show (88 / 100) * ((389 / 1000) / rn) = ((88 / 100) * (389 / 1000)) / rn by ring]
          exact div_le_div_of_nonneg_right (by norm_num) hrn_pos.le
        linarith [show (88 / 100) / sadL n = (88 / 100) * (1 / sadL n) by ring]
      linarith
    have h3 : (1 - (45 / 1000) / rn) * (1 - (340 / 1000) / rn) < 1 - 1 / (3 * rn) := by
      have h4 : (1 - (45 / 1000) / rn) * (1 - (340 / 1000) / rn) =
          1 - (385 / 1000) / rn + (45 / 1000) * (340 / 1000) / rn ^ 2 := by
        field_simp [hrn_pos.ne']; ring
      rw [h4]
      have h5 : (45 / 1000) * (340 / 1000) / rn ^ 2 ≤ (10 / 1000) / rn := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hrn_pos) hrn_pos]; nlinarith [hrn_ge]
      have h6 : 1 / (3 * rn) < (375 / 1000) / rn := by rw [div_lt_div_iff₀ (by positivity) hrn_pos]; linarith
      linarith [show (385 / 1000) / rn - (10 / 1000) / rn = (375 / 1000) / rn by ring]
    have h4 : 0 < 1 - (340 / 1000) / rn := by
      have : (340 / 1000) / rn < 1 := by rw [div_lt_one hrn_pos]; linarith
      linarith
    calc (partCard n : ℝ)
        ≤ OMA.S_oeis_a306631.f (sadM n) * (1 - (88 / 100) / sadL n) := h1
      _ ≤ OMA.S_oeis_a306631.f (sadM n) * (1 - (340 / 1000) / rn) := mul_le_mul_of_nonneg_left h2 hfm_pos.le
      _ ≤ (OMA.S_oeis_a306631.f n * (1 - (45 / 1000) / rn)) * (1 - (340 / 1000) / rn) :=
          mul_le_mul_of_nonneg_right hfm_le h4.le
      _ = OMA.S_oeis_a306631.f n * ((1 - (45 / 1000) / rn) * (1 - (340 / 1000) / rn)) := by ring
      _ < OMA.S_oeis_a306631.f n * (1 - 1 / (3 * rn)) := mul_lt_mul_of_pos_left h3 hfn_pos

/-! ### Section 4: Kernel-checked finite verification for `1 ≤ n < 450` -/

private def pentKs : List ℤ :=
  [1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6, 7, -7, 8, -8, 9, -9,
   10, -10, 11, -11, 12, -12, 13, -13, 14, -14, 15, -15, 16, -16, 17, -17]

private lemma pentKs_nodup : pentKs.Nodup := by decide

private lemma pentKs_ne_zero : ∀ k ∈ pentKs, k ≠ 0 := by decide

private lemma mem_pentKs_of_pentagonal_lt {k : ℤ} (hk0 : k ≠ 0) (hpk : pentagonal k < 450) :
    k ∈ pentKs := by
  have h1 : k < 18 := by
    by_contra h
    push Not at h
    have hle : pentagonal 18 ≤ pentagonal k :=
      pentagonal_strictMonoOn.monotoneOn (by norm_num : (0 : ℤ) ≤ 18) (by omega : (0 : ℤ) ≤ k) h
    have h18 : pentagonal 18 = 477 := by decide
    omega
  have h2 : -18 < k := by
    by_contra h
    push Not at h
    have hle : pentagonal (-18) ≤ pentagonal k :=
      pentagonal_strictAntiOn.antitoneOn (by omega : k ≤ 0) (by norm_num : (-18 : ℤ) ≤ 0) h
    have h18 : pentagonal (-18) = 495 := by decide
    omega
  have hmem : ∀ m : ℤ, -17 ≤ m → m ≤ 17 → m ≠ 0 → m ∈ pentKs := by decide
  exact hmem k (by omega) (by omega) hk0

private lemma pentagonal_pos_of_ne_zero {k : ℤ} (hk : k ≠ 0) : 0 < pentagonal k := by
  by_contra h
  push Not at h
  have h0 : pentagonal k = pentagonal 0 := by
    have : pentagonal 0 = 0 := by decide
    omega
  exact hk (pentagonal_injective h0)

private lemma partCard_recurrence_lt_450 {N : ℕ} (hN1 : 1 ≤ N) (hN450 : N < 450) :
    (partCard N : ℤ) =
      (pentKs.map (fun k : ℤ =>
        if pentagonal k ≤ N then -((k.negOnePow : ℤ)) * (partCard (N - pentagonal k) : ℤ) else 0)).sum := by
  have hanti := euler_pentagonal_antidiagonal ℤ N
  rw [if_neg (by omega : N ≠ 0)] at hanti
  have hmem0 : (N, 0) ∈ HasAntidiagonal.antidiagonal N := by
    rw [HasAntidiagonal.mem_antidiagonal]; omega
  rw [← Finset.add_sum_erase _ _ hmem0] at hanti
  have hcoeff0 : (PowerSeries.pentagonalSeries ℤ).coeff 0 = 1 := by
    have h0 : (0 : ℕ) = pentagonal 0 := by decide
    rw [h0, PowerSeries.coeff_pentagonalSeries_pentagonal]
    decide
  rw [hcoeff0, mul_one] at hanti
  let S : Finset ℤ := pentKs.toFinset
  let Sf : Finset ℤ := S.filter (fun k => pentagonal k ≤ N)
  let emb : ℤ → ℕ × ℕ := fun k => (N - pentagonal k, pentagonal k)
  let T : Finset (ℕ × ℕ) := Sf.image emb
  have hsub : T ⊆ (HasAntidiagonal.antidiagonal N).erase (N, 0) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rcases Finset.mem_filter.mp hk with ⟨hkS, hle⟩
    have hk0 : k ≠ 0 := pentKs_ne_zero k (List.mem_toFinset.mp hkS)
    have hpos : 0 < pentagonal k := pentagonal_pos_of_ne_zero hk0
    rw [Finset.mem_erase, HasAntidiagonal.mem_antidiagonal]
    refine ⟨?_, by dsimp only [emb]; omega⟩
    intro heq
    have h2 := congr_arg Prod.snd heq
    dsimp only [emb] at h2
    omega
  have hzero_out : ∀ x ∈ (HasAntidiagonal.antidiagonal N).erase (N, 0), x ∉ T →
      (partCard x.1 : ℤ) * (PowerSeries.pentagonalSeries ℤ).coeff x.2 = 0 := by
    intro x hx hnotT
    have hne0 : x ≠ (N, 0) := (Finset.mem_erase.mp hx).1
    have hsumx : x.1 + x.2 = N := HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
    have hx2_ne0 : x.2 ≠ 0 := by
      intro h
      apply hne0
      ext
      · omega
      · exact h
    by_cases hr : x.2 ∈ Set.range pentagonal
    · exfalso
      obtain ⟨k, hk⟩ := hr
      have hk0 : k ≠ 0 := by
        intro h
        subst h
        have : pentagonal 0 = 0 := by decide
        omega
      have hpk_le : pentagonal k ≤ N := by omega
      have hkS : k ∈ S := List.mem_toFinset.mpr (mem_pentKs_of_pentagonal_lt hk0 (by omega))
      have hkSf : k ∈ Sf := Finset.mem_filter.mpr ⟨hkS, hpk_le⟩
      apply hnotT
      refine Finset.mem_image.mpr ⟨k, hkSf, ?_⟩
      ext
      · dsimp only [emb]; omega
      · dsimp only [emb]; exact hk
    · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hr, mul_zero]
  have hsum_T : ∑ x ∈ (HasAntidiagonal.antidiagonal N).erase (N, 0),
        (partCard x.1 : ℤ) * (PowerSeries.pentagonalSeries ℤ).coeff x.2 =
      ∑ x ∈ T, (partCard x.1 : ℤ) * (PowerSeries.pentagonalSeries ℤ).coeff x.2 :=
    (Finset.sum_subset hsub hzero_out).symm
  have hinj : Set.InjOn emb ↑Sf := by
    intro a _ b _ hab
    exact pentagonal_injective (congr_arg Prod.snd hab)
  have hsum_img : ∑ x ∈ T, (partCard x.1 : ℤ) * (PowerSeries.pentagonalSeries ℤ).coeff x.2 =
      ∑ k ∈ Sf, (partCard (N - pentagonal k) : ℤ) * (k.negOnePow : ℤ) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [emb]
    simp [PowerSeries.coeff_pentagonalSeries_pentagonal]
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : Even (m + m).natAbs := ⟨m.natAbs, by omega⟩
      rw [h1.neg_one_pow, Int.negOnePow_even _ ⟨m, rfl⟩]; rfl
    · have h1 : Odd (2 * m + 1).natAbs := by
        rcases lt_or_ge m 0 with hm | hm
        · exact ⟨(-m - 1).toNat, by omega⟩
        · exact ⟨m.toNat, by omega⟩
      rw [h1.neg_one_pow, Int.negOnePow_odd _ ⟨m, rfl⟩]; rfl
  have hlist_eq : (pentKs.map (fun k : ℤ =>
        if pentagonal k ≤ N then -((k.negOnePow : ℤ)) * (partCard (N - pentagonal k) : ℤ) else 0)).sum =
      -(∑ k ∈ Sf, (partCard (N - pentagonal k) : ℤ) * (k.negOnePow : ℤ)) := by
    have h1 : (pentKs.map (fun k : ℤ =>
        if pentagonal k ≤ N then -((k.negOnePow : ℤ)) * (partCard (N - pentagonal k) : ℤ) else 0)).sum =
        ∑ k ∈ S, if pentagonal k ≤ N then -((k.negOnePow : ℤ)) * (partCard (N - pentagonal k) : ℤ) else 0 := by
      exact (List.sum_toFinset _ pentKs_nodup).symm
    rw [h1, ← Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum_T, hsum_img] at hanti
  linarith [hanti, hlist_eq]

/-- Depth-9 binary range checker (recursion depth 9 instead of 450). -/
private def allRange : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, base, f => f base
  | d + 1, base, f => allRange d base f && allRange d (base + 2 ^ d) f

private lemma allRange_spec (d base : ℕ) (f : ℕ → Bool) (h : allRange d base f = true) :
    ∀ i : ℕ, base ≤ i → i < base + 2 ^ d → f i = true := by
  induction d generalizing base with
  | zero =>
    intro i hlo hhi
    have hi : i = base := by omega
    subst hi
    exact h
  | succ d ih =>
    simp only [allRange, Bool.and_eq_true] at h
    intro i hlo hhi
    by_cases hmid : i < base + 2 ^ d
    · exact ih base h.1 i hlo hmid
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      exact ih (base + 2 ^ d) h.2 i (by omega) (by omega)

/-- Depth-9 binary lookup tree storing `(p(n), ⌊10^8 √n⌋, ⌊10^8 √(6n)⌋)` for `n < 450`. -/
private inductive PTree
  | leaf (p rn s6 : ℕ)
  | node (l r : PTree)

private def PTree.get : ℕ → PTree → ℕ → ℕ × ℕ × ℕ
  | 0, PTree.leaf p rn s6, _ => (p, rn, s6)
  | d + 1, PTree.node l r, i =>
      if i % 2 = 0 then PTree.get d l (i / 2) else PTree.get d r (i / 2)
  | _, _, _ => (0, 0, 0)

private def partTree : PTree :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1 0 0) (.leaf 365749566870782 1600000000 3919183588)) (.node (.leaf 4351078600 1131370849 2771281292) (.leaf 2484305294265418180 1959591794 4800000000))) (.node (.node (.leaf 1741630 800000000 1959591794) (.leaf 37274405776748077 1788854381 4381780460)) (.node (.leaf 1987276856363 1385640646 3394112549) (.leaf 119698712782720205954 2116601048 5184592558)))) (.node (.node (.node (.leaf 8349 565685424 1385640646) (.leaf 3925922161489422 1697056274 4156921938)) (.node (.leaf 107438159466 1264911064 3098386676) (.leaf 17873792969689876004 2039607805 4995998398))) (.node (.node (.leaf 118114304 979795897 2400000000) (.leaf 318555973788329084 1876166303 4595650117)) (.node (.leaf 29454549941750 1496662954 3666060555) (.leaf 0 0 0))))) (.node (.node (.node (.node (.leaf 231 400000000 979795897) (.leaf 1218374349844333 1649242250 4039801975)) (.node (.leaf 22540654445 1200000000 2939387691) (.leaf 6727090051741041926 2000000000 4898979485))) (.node (.node (.leaf 15796476 894427190 2190890230) (.leaf 110307860425292772 1833030277 4489988864)) (.node (.leaf 7840656226137 1442220510 3532704346) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 147273 692820323 1697056274) (.leaf 12269218019229465 1743559577 4270831300)) (.node (.leaf 476715857290 1326649916 3249615361) (.leaf 46647863284229267991 2078460969 5091168824))) (.node (.node (.leaf 761002156 1058300524 2592296279) (.leaf 899175348396088349 1918332609 4698936049)) (.node (.leaf 105882246722733 1549193338 3794733192) (.leaf 0 0 0)))))) (.node (.node (.node (.node (.node (.leaf 22 282842712 692820323) (.leaf 670448123060170 1624807680 3979949748)) (.node (.leaf 10015581680 1166190378 2856571371) (.leaf 4098034535626594791 1979898987 4849742261))) (.node (.node (.leaf 5392783 848528137 2078460969) (.leaf 64325374609114550 1811077027 4436214602)) (.node (.leaf 3972999029388 1414213562 3464101615) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 37338 632455532 1549193338) (.leaf 6965850144195831 1720465053 4214261501)) (.node (.leaf 228204732751 1296148139 3174901573) (.leaf 28938037257084798150 2059126028 5043808085))) (.node (.node (.leaf 304801365 1019803902 2497999199) (.leaf 536679070310691121 1897366596 4647580015)) (.node (.leaf 56138148670947 1523154621 3730951621) (.leaf 0 0 0))))) (.node (.node (.node (.node (.leaf 1575 489897948 1200000000) (.leaf 2195786311682516 1673320053 4098780306)) (.node (.leaf 49686288421 1232882800 3019933774) (.leaf 10990600063775926994 2019900987 4947726750))) (.node (.node (.leaf 44108109 938083151 2297825058) (.leaf 188008647052292980 1854723699 4543126676)) (.node (.leaf 15285151248481 1469693845 3600000000) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 526823 748331477 1833030277) (.leaf 21458096037352891 1766352173 4326661530)) (.node (.leaf 980462880430 1356465996 3322649545) (.leaf 74878248419470886233 2097617696 5138093031))) (.node (.node (.leaf 1844349560 1095445115 2683281572) (.leaf 1498478743590581081 1939071942 4749736834)) (.node (.leaf 197726516681672 1574801574 3857460304) (.leaf 0 0 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 5 200000000 489897948) (.leaf 495741934760846 1612451549 3949683531)) (.node (.leaf 6620830889 1148912529 2814249455) (.leaf 3192707518433532826 1969771560 4824935232))) (.node (.node (.leaf 3087735 824621125 2019900987) (.leaf 49005643635237875 1800000000 4409081537)) (.node (.leaf 2814570987591 1400000000 3429285639) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 17977 600000000 1469693845) (.leaf 5234371069753672 1708800749 4185689907)) (.node (.leaf 156919475295 1280624847 3136877428) (.leaf 22755290216580025259 2049390153 5019960159))) (.node (.node (.leaf 190569292 1000000000 2449489742) (.leaf 413766180933342362 1886796226 4621688003)) (.node (.leaf 40718063627362 1509966887 3698648401) (.leaf 0 0 0))))) (.node (.node (.node (.node (.leaf 627 447213595 1095445115) (.leaf 1637293969337171 1661324772 4069397989)) (.node (.leaf 33549419497 1216552506 2979932885) (.leaf 8603551759348655060 2009975124 4923413450))) (.node (.node (.leaf 26543660 916515138 2244994432) (.leaf 144117936527873832 1843908891 4516635916)) (.node (.leaf 10963707205259 1456021977 3566510900) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 281589 721110255 1766352173) (.leaf 16239786535829663 1754992877 4298837052)) (.node (.leaf 684957390936 1341640786 3286335345) (.leaf 59131714309169618645 2088061301 5114684741))) (.node (.node (.leaf 1188908248 1077032961 2638181191) (.leaf 1161537834849962850 1928730152 4724404724)) (.node (.leaf 144867692496445 1562049935 3826225293) (.leaf 0 0 0)))))) (.node (.node (.node (.node (.node (.leaf 77 346410161 848528137) (.leaf 904760108316360 1637070554 4009987531)) (.node (.leaf 15065878135 1183215956 2898275349) (.leaf 5253665124416975163 1989974874 4874423042))) (.node (.node (.leaf 9289091 871779788 2135415650) (.leaf 84300815636225119 1822086715 4463182720)) (.node (.leaf 5590088317495 1428285685 3498571136) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 75175 663324958 1624807680) (.leaf 9253082936723602 1732050807 4242640687)) (.node (.leaf 330495499613 1311487704 3212475680) (.leaf 36760667241831527309 2068816086 5067543783))) (.node (.node (.leaf 483502844 1039230484 2545584412) (.leaf 695143713458946040 1907878402 4673328578)) (.node (.leaf 77195892663512 1536229149 3762977544) (.leaf 0 0 0))))) (.node (.node (.node (.node (.leaf 3718 529150262 1296148139) (.leaf 2938929793929555 1685229954 4127953488)) (.node (.leaf 73232243759 1248999599 3059411708) (.leaf 14023788883518847344 2029778313 4971921157))) (.node (.node (.leaf 72533807 959166304 2349468024) (.leaf 244904537455382406 1865475810 4569463863)) (.node (.leaf 21248279009367 1483239697 3633180424) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 966467 774596669 1897366596) (.leaf 28305020340996003 1777638883 4354308211)) (.node (.leaf 1398341745571 1371130920 3358571124) (.leaf 94720370257893471820 2107130750 5161395160))) (.node (.node (.leaf 2841940500 1113552872 2727636339) (.leaf 1930656072350465812 1949358868 4774934554)) (.node (.leaf 269232701252579 1587450786 3888444419) (.leaf 0 0 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2 141421356 346410161) (.leaf 425933084409356 1606237840 3934463114)) (.node (.leaf 5371315400 1140175425 2792848008) (.leaf 2816759503217942792 1964688270 4812483766))) (.node (.node (.leaf 2323520 812403840 1989974874) (.leaf 42748078035954696 1794435844 4395452195)) (.node (.leaf 2366022741845 1392838827 3411744421) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 12310 583095189 1428285685) (.leaf 4534253126900886 1702938636 4171330722)) (.node (.leaf 129913904637 1272792206 3117691453) (.leaf 20170183018805933659 2044504830 5007993610))) (.node (.node (.leaf 150198136 989949493 2424871130) (.leaf 363117512048110005 1881488772 4608687448)) (.node (.leaf 34643126322519 1503329637 3682390527) (.leaf 0 0 0))))) (.node (.node (.node (.node (.leaf 385 424264068 1039230484) (.leaf 1412749565173450 1655294535 4054626986)) (.node (.leaf 27517052599 1208304597 2959729717) (.leaf 7608802843339879269 2004993765 4911211663))) (.node (.node (.leaf 20506255 905538513 2218107301) (.leaf 126108517833796355 1838477631 4503332099)) (.node (.leaf 9275102575355 1449137674 3549647869) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 204226 707106781 1732050807) (.leaf 14118662665280005 1749285568 4284857057)) (.node (.leaf 571701605655 1334166406 3268026927) (.leaf 52527070729108240605 2083266665 5102940328))) (.node (.node (.leaf 952050665 1067707825 2615339366) (.leaf 1022141228367345362 1923538406 4711687595)) (.node (.leaf 123888443077259 1555634918 3810511776) (.leaf 0 0 0)))))) (.node (.node (.node (.node (.node (.leaf 42 316227766 774596669) (.leaf 779050629562167 1630950643 3994996871)) (.node (.leaf 12292341831 1174734012 2877498913) (.leaf 4640713124699623515 1984943324 4862098312))) (.node (.node (.leaf 7089500 860232526 2107130750) (.leaf 73653287861850339 1816590212 4449719092)) (.node (.leaf 4714566886083 1421267040 3481379037) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 53174 648074069 1587450786) (.leaf 8030248384943040 1726267650 4228474902)) (.node (.leaf 274768617130 1303840481 3193743884) (.leaf 32620068617410232189 2063976744 5055689863))) (.node (.node (.leaf 384276336 1029563014 2521904042) (.leaf 610898403751884101 1902629759 4660472079)) (.node (.leaf 65851585970275 1529705854 3746998799) (.leaf 0 0 0))))) (.node (.node (.node (.node (.leaf 2436 509901951 1248999599) (.leaf 2540952590045698 1679285562 4113392760)) (.node (.leaf 60356673280 1240967364 3039736830) (.leaf 12416677403151190382 2024845673 4959838707))) (.node (.node (.leaf 56634173 948683298 2323790007) (.leaf 214618299743286299 1860107523 4556314299)) (.node (.leaf 18028182516671 1476482306 3616628264) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 715220 761577310 1865475810) (.leaf 24650106150830490 1772004514 4340506882)) (.node (.leaf 1171432692373 1363818169 3340658617) (.leaf 84227730407729499781 2102379604 5149757275))) (.node (.node (.leaf 2291320912 1104536101 2705549851) (.leaf 1701169427975813525 1944222209 4762352359)) (.node (.leaf 230793554364681 1581138830 3872983346) (.leaf 0 0 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 11 244948974 600000000) (.leaf 576672674947168 1618641405 3964845520)) (.node (.leaf 8149040695 1157583690 2835489375) (.leaf 3617712763867604423 1974841765 4837354648))) (.node (.node (.leaf 4087968 836660026 2049390153) (.leaf 56156602112874289 1805547008 4422668877)) (.node (.leaf 3345365983698 1407124727 3446737587) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 26015 616441400 1509966887) (.leaf 6039763882095515 1714642819 4200000000)) (.node (.leaf 189334822579 1288409872 3155946767) (.leaf 25664640213837714846 2054263858 5031898250))) (.node (.node (.leaf 241265379 1009950493 2473863375) (.leaf 471314064268398780 1892088792 4634652090)) (.node (.leaf 47826239745920 1516575088 3714835124) (.leaf 0 0 0))))) (.node (.node (.node (.node (.leaf 1002 469041575 1148912529) (.leaf 1896564103591584 1667333200 4084115571)) (.node (.leaf 40853235313 1224744871 3000000000) (.leaf 9725512513742021729 2014944167 4935585071))) (.node (.node (.leaf 34262962 927361849 2271563338) (.leaf 164637479165761044 1849324200 4529900661)) (.node (.leaf 12950095925895 1462873883 3583294573) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 386155 734846922 1800000000) (.leaf 18671488299600364 1760681686 4312771730)) (.node (.leaf 819876908323 1349073756 3304542328) (.leaf 66549436566966297367 2092844953 5126402247))) (.node (.node (.leaf 1482074143 1086278049 2660826939) (.leaf 1319510599727473500 1933907960 4737087712)) (.node (.leaf 169296722391554 1568438714 3841874542) (.leaf 0 0 0)))))) (.node (.node (.node (.node (.node (.leaf 135 374165738 916515138) (.leaf 1050197489931117 1643167672 4024922359)) (.node (.leaf 18440293320 1191637528 2918903903) (.leaf 5945790114707874597 1994993734 4886716689))) (.node (.node (.leaf 12132164 883176086 2163330765) (.leaf 96450110192202760 1827566688 4476605857)) (.node (.leaf 6622987708040 1435270009 3515679166) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 105558 678232998 1661324772) (.leaf 10657331232548839 1737814719 4256759330)) (.node (.leaf 397125074750 1319090595 3231098884) (.leaf 41415739207102358378 2073644135 5079370039))) (.node (.node (.leaf 607163746 1048808848 2569046515) (.leaf 790738119649411319 1913112646 4686149805)) (.node (.leaf 90436839668817 1542724862 3778888725) (.leaf 0 0 0))))) (.node (.node (.node (.node (.leaf 5604 547722557 1341640786) (.leaf 3397584011986773 1691153452 4142463035)) (.node (.leaf 88751778802 1256980508 3078960863) (.leaf 15834420884488187770 2034698994 4983974317))) (.node (.node (.leaf 92669720 969535971 2374868417) (.leaf 279363328483702152 1870828693 4582575694)) (.node (.leaf 25025873760111 1489966442 3649657518) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 1300156 787400787 1928730152) (.leaf 32488293351466654 1783255450 4368065933)) (.node (.leaf 1667727404093 1378404875 3376388603) (.leaf 106493051905239118581 2111871208 5173006862))) (.node (.node (.leaf 3519222692 1122497216 2749545416) (.leaf 2190401332423765131 1954482028 4787483681)) (.node (.leaf 313891991306665 1593737745 3903844259) (.leaf 0 0 0))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1 100000000 244948974) (.leaf 394723676655357 1603121954 3926830783)) (.node (.leaf 4835271870 1135781669 2782085548) (.leaf 2645418340688763701 1962141687 4806245936))) (.node (.node (.leaf 2012558 806225774 1974841765) (.leaf 39919565526999991 1791647286 4388621651)) (.node (.leaf 2168627105469 1389244398 3402939905) (.leaf 126891542690981418000 2118962010 5190375708)))) (.node (.node (.node (.leaf 10143 574456264 1407124727) (.leaf 4219388528587095 1700000000 4164132562)) (.node (.leaf 118159068427 1268857754 3108054053) (.leaf 18987964267331664557 2042057785 5001999600))) (.node (.node (.leaf 133230930 984885780 2412467616) (.leaf 340122810048577428 1878829422 4602173399)) (.node (.leaf 31946390696157 1500000000 3674234614) (.leaf 0 0 0))))) (.node (.node (.node (.node (.leaf 297 412310562 1009950493) (.leaf 1312051800816215 1652271164 4047221268)) (.node (.leaf 24908858009 1204159457 2949576240) (.leaf 7154640222653942321 2002498439 4905099387))) (.node (.node (.leaf 18004327 900000000 2204540768) (.leaf 117949491546113972 1835755975 4496665431)) (.node (.leaf 8528581302375 1445683229 3541186241) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 173525 700000000 1714642819) (.leaf 13162217895057704 1746424919 4277849927)) (.node (.leaf 522115831195 1330413469 3258834147) (.leaf 49501890409405150715 2080865204 5097057974))) (.node (.node (.leaf 851376628 1063014581 2603843313) (.leaf 958728697912338045 1920937271 4705316142)) (.node (.leaf 114540884553038 1552417469 3802630668) (.leaf 0 0 0)))))) (.node (.node (.node (.node (.node (.leaf 30 300000000 734846922) (.leaf 722760953690372 1627882059 3987480407)) (.node (.leaf 11097645016 1170469991 2867054237) (.leaf 4361106170762284114 1982422760 4855924216))) (.node (.node (.leaf 6185689 854400374 2092844953) (.leaf 68834885946073850 1813835714 4442971978)) (.node (.leaf 4328363658647 1417744687 3472751070) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 44583 640312423 1568438714) (.leaf 7479565078510584 1723368793 4221374183)) (.node (.leaf 250438925115 1300000000 3184336665) (.leaf 30724985147095051099 2061552812 5049752469))) (.node (.node (.leaf 342325709 1024695076 2509980079) (.leaf 572612058898037559 1900000000 4654030511)) (.node (.leaf 60806135438329 1526433752 3738983819) (.leaf 0 0 0))))) (.node (.node (.node (.node (.leaf 1958 500000000 1224744871) (.leaf 2362219145337711 1676305461 4106093033)) (.node (.leaf 54770336324 1236931687 3029851481) (.leaf 11682316277192317780 2022374841 4953786430))) (.node (.node (.leaf 49995925 943398113 2310844001) (.leaf 200882556287683159 1857417562 4549725266)) (.node (.leaf 16601598107914 1473091986 3608323710) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 614154 754983443 1849324200) (.leaf 23000006655487337 1769180601 4333589736)) (.node (.leaf 1071823774337 1360147050 3331666249) (.leaf 79418069346443402240 2100000000 5143928459))) (.node (.node (.leaf 2056148051 1100000000 2694438717) (.leaf 1596675274490756791 1941648783 4756048780)) (.node (.leaf 213636919820625 1577973383 3865229618) (.leaf 0 0 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 7 223606797 547722557) (.leaf 534715062908609 1615549442 3957271787)) (.node (.leaf 7346629512 1153256259 2824889378) (.leaf 3398704041358160275 1972308292 4831148931))) (.node (.node (.leaf 3554345 830662386 2034698994) (.leaf 52462044228828641 1802775637 4415880433)) (.node (.leaf 3068829878530 1403566884 3438022687) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 21637 608276253 1489966442) (.leaf 5622992691950605 1711724276 4192851058)) (.node (.leaf 172389800255 1284523257 3146426544) (.leaf 24167053021441363961 2051828452 5025932749))) (.node (.node (.leaf 214481126 1004987562 2461706725) (.leaf 441622981929358437 1889444362 4628174586)) (.node (.leaf 44132934884255 1513274595 3706750598) (.leaf 0 0 0))))) (.node (.node (.node (.node (.leaf 792 458257569 1122497216) (.leaf 1762278433057269 1664331697 4076763422)) (.node (.leaf 37027355200 1220655561 2989983277) (.leaf 9147679068859117602 2012461179 4929503017))) (.node (.node (.leaf 30167357 921954445 2258317958) (.leaf 154043597379576030 1846618531 4523273151)) (.node (.leaf 11916681236278 1459451951 3574912586) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 329931 728010988 1783255450) (.leaf 17414180133147295 1757839583 4305810028)) (.node (.leaf 749474411781 1345362404 3295451410) (.leaf 62733071376043079215 2090454496 5120546845))) (.node (.node (.leaf 1327710076 1081665382 2649528259) (.leaf 1238057794119125085 1931320791 4730750469)) (.node (.leaf 156618412527946 1565247584 3834057902) (.leaf 0 0 0)))))) (.node (.node (.node (.node (.node (.leaf 101 360555127 883176086) (.leaf 974834369944625 1640121946 4017461885)) (.node (.leaf 16670689208 1187434208 2908607914) (.leaf 5589233202595404488 1992485884 4880573736))) (.node (.node (.leaf 10619863 877496438 2149418526) (.leaf 90175434980549623 1824828759 4469899327)) (.node (.leaf 6085253859260 1431782106 3507135583) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 89134 670820393 1643167672) (.leaf 9930972392403501 1734935157 4249705872)) (.node (.leaf 362326859895 1315294643 3221800738) (.leaf 39020148000237259665 2071231517 5073460357))) (.node (.node (.leaf 541946240 1044030650 2557342370) (.leaf 741433159884081684 1910497317 4679743582)) (.node (.leaf 83561103925871 1539480431 3770941526) (.leaf 0 0 0))))) (.node (.node (.node (.node (.leaf 4565 538516480 1319090595) (.leaf 3160137867148997 1688194301 4135214625)) (.node (.leaf 80630964769 1252996408 3069201850) (.leaf 14902156290309948968 2032240143 4977951385))) (.node (.node (.leaf 82010177 964365076 2362202362) (.leaf 261578907351144125 1868154169 4576024475)) (.node (.leaf 23061871173849 1486606874 3641428291) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 1121505 781024967 1913112646) (.leaf 30326181989842964 1780449381 4361192497)) (.node (.leaf 1527273599625 1374772708 3367491648) (.leaf 100437544171752847604 2109502310 5167204273))) (.node (.node (.leaf 3163127352 1118033988 2738612787) (.leaf 2056513475336633805 1951922129 4781213235)) (.node (.leaf 290726957916112 1590597372 3896151947) (.leaf 0 0 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3 173205080 424264068) (.leaf 459545750448675 1609347693 3942080668)) (.node (.leaf 5964539504 1144552314 2803569153) (.leaf 2998964447736452194 1967231557 4818713521))) (.node (.node (.leaf 2679689 818535277 2004993765) (.leaf 45772358543578028 1797220075 4402272140)) (.node (.leaf 2580840212973 1396424004 3420526275) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 14883 591607978 1449137674) (.leaf 4872038056472084 1705872210 4178516483)) (.node (.leaf 142798995930 1276714533 3127299154) (.leaf 21424521360255636320 2046948949 5013980454))) (.node (.node (.leaf 169229875 994987437 2437211521) (.leaf 387632532919029223 1884144368 4615192303)) (.node (.leaf 37561133582570 1506651917 3690528417) (.leaf 0 0 0))))) (.node (.node (.node (.node (.leaf 490 435889894 1067707825) (.leaf 1520980492851175 1658312395 4062019202)) (.node (.leaf 30388671978 1212435565 2969848480) (.leaf 8091200276484465581 2007485989 4917316341))) (.node (.node (.leaf 23338469 911043357 2231591360) (.leaf 134819180623301520 1841195263 4509988913)) (.node (.leaf 10085065885767 1452583904 3558089374) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 239943 714142842 1749285568) (.leaf 15142952738857194 1752141546 4291852746)) (.node (.leaf 625846753120 1337908816 3277193921) (.leaf 55733465144636286656 2085665361 5108815909))) (.node (.node (.leaf 1064144451 1072380529 2626785107) (.leaf 1089657644424399782 1926136028 4718050444)) (.node (.leaf 133978259344888 1558845726 3818376618) (.leaf 0 0 0)))))) (.node (.node (.node (.node (.node (.leaf 56 331662479 812403840) (.leaf 839611730366814 1634013463 4002499219)) (.node (.leaf 13610949895 1178982612 2887905815) (.leaf 4937873096788191655 1987460691 4868264577))) (.node (.node (.leaf 8118264 866025403 2121320343) (.leaf 78801255302666615 1819340539 4456455991)) (.node (.leaf 5134205287973 1424780684 3489985673) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 63261 655743852 1606237840) (.leaf 8620496275465025 1729161646 4235563716)) (.node (.leaf 301384802048 1307669683 3203123475) (.leaf 34629700713903575934 2066397831 5061620293))) (.node (.node (.leaf 431149389 1034408043 2533771891) (.leaf 651688879997206959 1905255888 4666904755)) (.node (.leaf 71304185514919 1532970971 3754996671) (.leaf 0 0 0))))) (.node (.node (.node (.node (.leaf 3010 519615242 1272792206) (.leaf 2732873183547535 1682260384 4120679555)) (.node (.leaf 66493182097 1244989959 3049590136) (.leaf 13196258966925435702 2027313493 4965883607))) (.node (.node (.leaf 64112359 953939201 2336664289) (.leaf 229272286871217150 1862793601 4562893818)) (.node (.leaf 19573856161145 1479864858 3624913792) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 831820 768114574 1881488772) (.leaf 26415807633566326 1774823934 4347413023)) (.node (.leaf 1280011042268 1367479433 3349626844) (.leaf 89322956321353645667 2104756517 5155579501))) (.node (.node (.leaf 2552338241 1109053650 2716615541) (.leaf 1812356499739472950 1946792233 4768647607)) (.node (.leaf 249291451168559 1584297951 3880721582) (.leaf 0 0 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 15 264575131 648074069) (.leaf 621837416509615 1621727474 3972404813)) (.node (.leaf 9035836076 1161895003 2846049894) (.leaf 3850538434667429186 1977371993 4843552415))) (.node (.node (.leaf 4697205 842614977 2063976744) (.leaf 60105349839666544 1808314132 4429446918)) (.node (.leaf 3646072432125 1410673597 3455430508) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 31185 624499799 1529705854) (.leaf 6486674127079088 1717556403 4207136793)) (.node (.leaf 207890420102 1292284798 3165438358) (.leaf 27253164546230421739 2056696380 5037856687))) (.node (.node (.leaf 271248950 1014889156 2485960578) (.leaf 502957566506000020 1894729532 4641120554)) (.node (.leaf 51820051838712 1519868415 3722902093) (.leaf 0 0 0))))) (.node (.node (.node (.node (.leaf 1255 479583152 1174734012) (.leaf 2040825852575075 1670329308 4091454509)) (.node (.leaf 45060624582 1228820572 3009983388) (.leaf 10339097267123947241 2017424100 4941659640))) (.node (.node (.leaf 38887673 932737905 2284731931) (.leaf 175943559810422753 1852025917 4536518488)) (.node (.leaf 14070545699287 1466287829 3591656999) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 451276 741619848 1816590212) (.leaf 20017426762576945 1763519208 4319722213)) (.node (.leaf 896684817527 1352774925 3313608305) (.leaf 70593393646562135510 2095232683 5132250968))) (.node (.node (.leaf 1653668665 1090871211 2672077843) (.leaf 1406207446561484054 1936491673 4743416490)) (.node (.leaf 182973889854026 1571623364 3849675310) (.leaf 0 0 0)))))) (.node (.node (.node (.node (.node (.leaf 176 387298334 948683298) (.leaf 1131238503938606 1646207763 4032369030)) (.node (.leaf 20390982757 1195826074 2929163703) (.leaf 6324621482504294325 1997498435 4892851929))) (.node (.node (.leaf 13848650 888819441 2177154105) (.leaf 103151466321735325 1830300521 4483302354)) (.node (.leaf 7206841706490 1438749456 3524202037) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 124754 685565460 1679285562) (.leaf 11435542077822104 1740689518 4263801121)) (.node (.leaf 435157697830 1322875655 3240370349) (.leaf 43955477170518116534 2076053949 5085272854))) (.node (.node (.leaf 679903203 1053565375 2580697580) (.leaf 843250788562528427 1915724406 4692547282)) (.node (.leaf 97862933703585 1545962483 3786819245) (.leaf 0 0 0))))) (.node (.node (.node (.node (.leaf 6842 556776436 1363818169) (.leaf 3652430836071053 1694107434 4149698784)) (.node (.leaf 97662728555 1260952021 3088689042) (.leaf 16823822787139235544 2037154878 4989989979))) (.node (.node (.leaf 104651419 974679434 2387467277) (.leaf 298330063062758076 1873499399 4589117562)) (.node (.leaf 27152408925615 1493318452 3657868231) (.leaf 0 0 0)))) (.node (.node (.node (.leaf 1505499 793725393 1944222209) (.leaf 34800954869440830 1786057109 4374928570)) (.node (.leaf 1820701100652 1382027496 3385262175) (.leaf 112906525199196103354 2114237451 5178802950))) (.node (.node (.leaf 3913864295 1126942766 2760434748) (.leaf 2332821198543892336 1957038579 4793745925)) (.node (.leaf 338854264248680 1596871942 3911521443) (.leaf 0 0 0))))))))))

private def partVal (n : ℕ) : ℕ := (PTree.get 9 partTree n).1
private def rnLoVal (n : ℕ) : ℕ := (PTree.get 9 partTree n).2.1
private def s6LoVal (n : ℕ) : ℕ := (PTree.get 9 partTree n).2.2

private def pentPairs : List (ℕ × ℤ) :=
  pentKs.map (fun k => (pentagonal k, -(k.negOnePow : ℤ)))

private def partRecRHS (n : ℕ) : ℤ :=
  (pentPairs.map (fun p => if p.1 ≤ n then p.2 * (partVal (n - p.1) : ℤ) else 0)).sum

private lemma partVal_zero : partVal 0 = 1 := by decide

private lemma partVal_rec_all :
    allRange 9 0 (fun n => if n == 0 || decide (450 ≤ n) then true else (partVal n : ℤ) == partRecRHS n) = true := by
  decide

private lemma partCard_eq_partVal : ∀ n : ℕ, n < 450 → partCard n = partVal n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn450
    rcases n with _ | n
    · rw [partVal_zero]; unfold partCard; exact Fintype.card_unique
    · have hrec := partCard_recurrence_lt_450 (by omega : 1 ≤ n + 1) hn450
      have hok := allRange_spec 9 0 _ partVal_rec_all (n + 1) (by omega) (by omega)
      have hcond : ((n + 1 == 0) || decide (450 ≤ n + 1)) = false := by
        have h1 : (n + 1 == 0) = false := beq_false_of_ne (by omega)
        have h2 : decide (450 ≤ n + 1) = false := decide_eq_false (by omega)
        rw [h1, h2]; rfl
      rw [hcond] at hok
      have hval_eq : (partVal (n + 1) : ℤ) = partRecRHS (n + 1) := beq_iff_eq.mp hok
      have hrhs_eq : partRecRHS (n + 1) =
          (pentKs.map (fun k : ℤ =>
            if pentagonal k ≤ n + 1 then -((k.negOnePow : ℤ)) * (partCard (n + 1 - pentagonal k) : ℤ) else 0)).sum := by
        unfold partRecRHS pentPairs
        rw [List.map_map]
        congr 1
        refine List.map_congr_left fun k hk => ?_
        dsimp only [Function.comp_apply]
        split_ifs with hle
        · have hpos : 0 < pentagonal k := pentagonal_pos_of_ne_zero (pentKs_ne_zero k hk)
          rw [ih (n + 1 - pentagonal k) (by omega) (by omega)]
        · rfl
      have heqZ : (partCard (n + 1) : ℤ) = (partVal (n + 1) : ℤ) := by
        rw [hrec, hval_eq, hrhs_eq]
      exact_mod_cast heqZ

/-! Fixed-point `ℕ` verifier (scale `10^8`) for `1 ≤ n < 450`. -/

private def fpB : ℕ := 100000000

private def expLoSmall (u : ℕ) : ℕ :=
  let t1 := (fpB * u) / (1 * fpB)
  let t2 := (t1 * u) / (2 * fpB)
  let t3 := (t2 * u) / (3 * fpB)
  let t4 := (t3 * u) / (4 * fpB)
  let t5 := (t4 * u) / (5 * fpB)
  let t6 := (t5 * u) / (6 * fpB)
  let t7 := (t6 * u) / (7 * fpB)
  let t8 := (t7 * u) / (8 * fpB)
  let t9 := (t8 * u) / (9 * fpB)
  fpB + t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9

private def expHiSmall (u : ℕ) : ℕ :=
  let t1 := (fpB * u + 1 * fpB - 1) / (1 * fpB)
  let t2 := (t1 * u + 2 * fpB - 1) / (2 * fpB)
  let t3 := (t2 * u + 3 * fpB - 1) / (3 * fpB)
  let t4 := (t3 * u + 4 * fpB - 1) / (4 * fpB)
  let t5 := (t4 * u + 5 * fpB - 1) / (5 * fpB)
  let t6 := (t5 * u + 6 * fpB - 1) / (6 * fpB)
  let t7 := (t6 * u + 7 * fpB - 1) / (7 * fpB)
  let t8 := (t7 * u + 8 * fpB - 1) / (8 * fpB)
  let t9 := (t8 * u + 9 * fpB - 1) / (9 * fpB)
  let t10 := (t9 * u + 10 * fpB - 1) / (10 * fpB)
  fpB + t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9 + 3 * t10

private def sqNat (a : ℕ) : ℕ := (a * a) / fpB
private def sqCeilNat (a : ℕ) : ℕ := (a * a + fpB - 1) / fpB

private def sq6Lo (a : ℕ) : ℕ := sqNat (sqNat (sqNat (sqNat (sqNat (sqNat a)))))
private def sq6Hi (a : ℕ) : ℕ := sqCeilNat (sqCeilNat (sqCeilNat (sqCeilNat (sqCeilNat (sqCeilNat a)))))

private lemma nat_div_le_real_div (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rw [le_div_iff₀ (by exact_mod_cast hb)]
    exact_mod_cast Nat.div_mul_le_self a b

private lemma real_div_le_nat_ceil_div (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h : a ≤ ((a + b - 1) / b) * b := by
    have h1 := Nat.div_add_mod (a + b - 1) b
    have h2 : (a + b - 1) % b < b := Nat.mod_lt _ hb
    have h3 : ((a + b - 1) / b) * b = b * ((a + b - 1) / b) := mul_comm _ _
    omega
  exact_mod_cast h

private lemma expLo_step (k u t : ℕ) (hk : 1 ≤ k)
    (ht : (t : ℝ) / (fpB : ℝ) ≤ ((u : ℝ) / (fpB : ℝ)) ^ (k - 1) / ((k - 1).factorial : ℝ)) :
    (((t * u) / (k * fpB) : ℕ) : ℝ) / (fpB : ℝ) ≤
      ((u : ℝ) / (fpB : ℝ)) ^ k / (k.factorial : ℝ) := by
  have hBpos : (0 : ℝ) < (fpB : ℝ) := by unfold fpB; positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h1 : (((t * u) / (k * fpB) : ℕ) : ℝ) ≤ ((t * u : ℕ) : ℝ) / ((k * fpB : ℕ) : ℝ) :=
    nat_div_le_real_div _ _
  have h2 : (((t * u) / (k * fpB) : ℕ) : ℝ) / (fpB : ℝ) ≤
      ((t : ℝ) / (fpB : ℝ)) * ((u : ℝ) / (fpB : ℝ)) / (k : ℝ) := by
    refine (div_le_div_of_nonneg_right h1 hBpos.le).trans_eq ?_
    push_cast; field_simp [hBpos.ne', hkpos.ne']
  refine h2.trans ?_
  have h3 : ((t : ℝ) / (fpB : ℝ)) * ((u : ℝ) / (fpB : ℝ)) / (k : ℝ) ≤
      (((u : ℝ) / (fpB : ℝ)) ^ (k - 1) / ((k - 1).factorial : ℝ)) * ((u : ℝ) / (fpB : ℝ)) / (k : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity)) hkpos.le
  refine h3.trans_eq ?_
  have hk1 : k = (k - 1) + 1 := by omega
  have hpow : ((u : ℝ) / (fpB : ℝ)) ^ k = ((u : ℝ) / (fpB : ℝ)) ^ (k - 1) * ((u : ℝ) / (fpB : ℝ)) := by
    conv_lhs => rw [hk1, pow_succ]
  have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    conv_lhs => rw [hk1, Nat.factorial_succ]
    push_cast
    have hkR : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hk1.symm
    rw [hkR]
  rw [hpow, hfac]
  field_simp [hkpos.ne', (by positivity : ((k - 1).factorial : ℝ) ≠ 0)]

private lemma expLoSmall_le (u : ℕ) :
    (expLoSmall u : ℝ) / (fpB : ℝ) ≤ Real.exp ((u : ℝ) / (fpB : ℝ)) := by
  have hBpos : (0 : ℝ) < (fpB : ℝ) := by unfold fpB; positivity
  unfold expLoSmall
  dsimp only
  have h0 : (fpB : ℝ) / (fpB : ℝ) ≤ ((u : ℝ) / (fpB : ℝ)) ^ 0 / ((0 : ℕ).factorial : ℝ) := by
    simp [div_self hBpos.ne']
  have h1 := expLo_step 1 u _ (by omega) h0
  have h2 := expLo_step 2 u _ (by omega) h1
  have h3 := expLo_step 3 u _ (by omega) h2
  have h4 := expLo_step 4 u _ (by omega) h3
  have h5 := expLo_step 5 u _ (by omega) h4
  have h6 := expLo_step 6 u _ (by omega) h5
  have h7 := expLo_step 7 u _ (by omega) h6
  have h8 := expLo_step 8 u _ (by omega) h7
  have h9 := expLo_step 9 u _ (by omega) h8
  have hsum : ∑ i ∈ Finset.range 10, ((u : ℝ) / (fpB : ℝ)) ^ i / (i.factorial : ℝ) ≤
      Real.exp ((u : ℝ) / (fpB : ℝ)) :=
    Real.sum_le_exp_of_nonneg (by positivity) 10
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum
  simp only [Nat.cast_add, add_div]
  linarith

private lemma expHi_step (k u t : ℕ) (hk : 1 ≤ k)
    (ht : ((u : ℝ) / (fpB : ℝ)) ^ (k - 1) / ((k - 1).factorial : ℝ) ≤ (t : ℝ) / (fpB : ℝ)) :
    ((u : ℝ) / (fpB : ℝ)) ^ k / (k.factorial : ℝ) ≤
      (((t * u + k * fpB - 1) / (k * fpB) : ℕ) : ℝ) / (fpB : ℝ) := by
  have hBpos : (0 : ℝ) < (fpB : ℝ) := by unfold fpB; positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkB : 0 < k * fpB := by unfold fpB; omega
  have h1 : ((t * u : ℕ) : ℝ) / ((k * fpB : ℕ) : ℝ) ≤
      (((t * u + k * fpB - 1) / (k * fpB) : ℕ) : ℝ) :=
    real_div_le_nat_ceil_div (t * u) hkB
  have h2 : ((t : ℝ) / (fpB : ℝ)) * ((u : ℝ) / (fpB : ℝ)) / (k : ℝ) ≤
      (((t * u + k * fpB - 1) / (k * fpB) : ℕ) : ℝ) / (fpB : ℝ) := by
    refine le_trans ?_ (div_le_div_of_nonneg_right h1 hBpos.le)
    push_cast; field_simp [hBpos.ne', hkpos.ne']; rfl
  refine le_trans ?_ h2
  have h3 : (((u : ℝ) / (fpB : ℝ)) ^ (k - 1) / ((k - 1).factorial : ℝ)) * ((u : ℝ) / (fpB : ℝ)) / (k : ℝ) ≤
      ((t : ℝ) / (fpB : ℝ)) * ((u : ℝ) / (fpB : ℝ)) / (k : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity)) hkpos.le
  refine le_trans ?_ h3
  have hk1 : k = (k - 1) + 1 := by omega
  have hpow : ((u : ℝ) / (fpB : ℝ)) ^ k = ((u : ℝ) / (fpB : ℝ)) ^ (k - 1) * ((u : ℝ) / (fpB : ℝ)) := by
    conv_lhs => rw [hk1, pow_succ]
  have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    conv_lhs => rw [hk1, Nat.factorial_succ]
    push_cast
    have hkR : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hk1.symm
    rw [hkR]
  rw [hpow, hfac]
  have heq : ((u : ℝ) / (fpB : ℝ)) ^ (k - 1) * ((u : ℝ) / (fpB : ℝ)) / ((k : ℝ) * ((k - 1).factorial : ℝ)) =
      ((u : ℝ) / (fpB : ℝ)) ^ (k - 1) / ((k - 1).factorial : ℝ) * ((u : ℝ) / (fpB : ℝ)) / (k : ℝ) := by
    field_simp [hkpos.ne', (by positivity : ((k - 1).factorial : ℝ) ≠ 0)]
  exact heq.le

private lemma le_expHiSmall {u : ℕ} (hu : u ≤ fpB) :
    Real.exp ((u : ℝ) / (fpB : ℝ)) ≤ (expHiSmall u : ℝ) / (fpB : ℝ) := by
  have hBpos : (0 : ℝ) < (fpB : ℝ) := by unfold fpB; positivity
  have hx0 : 0 ≤ (u : ℝ) / (fpB : ℝ) := by positivity
  have hx1 : (u : ℝ) / (fpB : ℝ) ≤ 1 := (div_le_one hBpos).mpr (by exact_mod_cast hu)
  have hb := Real.exp_bound' hx0 hx1 (n := 10) (by omega)
  unfold expHiSmall
  dsimp only
  have h0 : ((u : ℝ) / (fpB : ℝ)) ^ 0 / ((0 : ℕ).factorial : ℝ) ≤ (fpB : ℝ) / (fpB : ℝ) := by
    simp [div_self hBpos.ne']
  have h1 := expHi_step 1 u _ (by omega) h0
  have h2 := expHi_step 2 u _ (by omega) h1
  have h3 := expHi_step 3 u _ (by omega) h2
  have h4 := expHi_step 4 u _ (by omega) h3
  have h5 := expHi_step 5 u _ (by omega) h4
  have h6 := expHi_step 6 u _ (by omega) h5
  have h7 := expHi_step 7 u _ (by omega) h6
  have h8 := expHi_step 8 u _ (by omega) h7
  have h9 := expHi_step 9 u _ (by omega) h8
  have h10 := expHi_step 10 u _ (by omega) h9
  have hrem : ((u : ℝ) / (fpB : ℝ)) ^ 10 * (((10 : ℕ) : ℝ) + 1) / (((10 : ℕ).factorial : ℝ) * ((10 : ℕ) : ℝ)) ≤
      3 * (((u : ℝ) / (fpB : ℝ)) ^ 10 / ((10 : ℕ).factorial : ℝ)) := by
    rw [show ((u : ℝ) / (fpB : ℝ)) ^ 10 * (((10 : ℕ) : ℝ) + 1) / (((10 : ℕ).factorial : ℝ) * ((10 : ℕ) : ℝ)) =
      (11 / 10 : ℝ) * (((u : ℝ) / (fpB : ℝ)) ^ 10 / ((10 : ℕ).factorial : ℝ)) by push_cast; ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_assoc]
  linarith

private lemma sq_step_lo (a : ℕ) :
    (sqNat a : ℝ) / (fpB : ℝ) ≤ ((a : ℝ) / (fpB : ℝ)) ^ 2 := by
  unfold sqNat
  have hBpos : (0 : ℝ) < (fpB : ℝ) := by unfold fpB; positivity
  have h1 := nat_div_le_real_div (a * a) fpB
  refine (div_le_div_of_nonneg_right h1 hBpos.le).trans_eq ?_
  push_cast; field_simp [hBpos.ne']

private lemma sq_step_hi (a : ℕ) :
    ((a : ℝ) / (fpB : ℝ)) ^ 2 ≤ (sqCeilNat a : ℝ) / (fpB : ℝ) := by
  unfold sqCeilNat
  have hBpos : (0 : ℝ) < (fpB : ℝ) := by unfold fpB; positivity
  have h1 := real_div_le_nat_ceil_div (a * a) (by unfold fpB; omega : 0 < fpB)
  refine le_trans ?_ (div_le_div_of_nonneg_right h1 hBpos.le)
  push_cast; field_simp [hBpos.ne']; rfl

private lemma sq6Lo_le (a : ℕ) :
    (sq6Lo a : ℝ) / (fpB : ℝ) ≤ ((a : ℝ) / (fpB : ℝ)) ^ 64 := by
  unfold sq6Lo
  have h1 := sq_step_lo a
  have h2 := (sq_step_lo _).trans (pow_le_pow_left₀ (by positivity) h1 2)
  have h3 := (sq_step_lo _).trans (pow_le_pow_left₀ (by positivity) h2 2)
  have h4 := (sq_step_lo _).trans (pow_le_pow_left₀ (by positivity) h3 2)
  have h5 := (sq_step_lo _).trans (pow_le_pow_left₀ (by positivity) h4 2)
  have h6 := (sq_step_lo _).trans (pow_le_pow_left₀ (by positivity) h5 2)
  simp only [← pow_mul] at h6
  exact h6

private lemma le_sq6Hi (a : ℕ) :
    ((a : ℝ) / (fpB : ℝ)) ^ 64 ≤ (sq6Hi a : ℝ) / (fpB : ℝ) := by
  unfold sq6Hi
  have h1 := sq_step_hi a
  have h2 := (pow_le_pow_left₀ (by positivity) h1 2).trans (sq_step_hi _)
  have h3 := (pow_le_pow_left₀ (by positivity) h2 2).trans (sq_step_hi _)
  have h4 := (pow_le_pow_left₀ (by positivity) h3 2).trans (sq_step_hi _)
  have h5 := (pow_le_pow_left₀ (by positivity) h4 2).trans (sq_step_hi _)
  have h6 := (pow_le_pow_left₀ (by positivity) h5 2).trans (sq_step_hi _)
  simp only [← pow_mul] at h6
  exact h6

private def piLo : ℕ := 314159200
private def piHi : ℕ := 314159300
private def sqrt3Lo : ℕ := 173205080
private def sqrt3Hi : ℕ := 173205081

private lemma sqrt3_bounds :
    (sqrt3Lo : ℝ) / (fpB : ℝ) ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ (sqrt3Hi : ℝ) / (fpB : ℝ) := by
  unfold sqrt3Lo sqrt3Hi fpB
  push_cast
  constructor
  · rw [div_le_iff₀ (by norm_num), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100000000),
      ← Real.sqrt_mul (by norm_num), Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  · rw [le_div_iff₀ (by norm_num), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100000000),
      ← Real.sqrt_mul (by norm_num), Real.sqrt_le_left (by norm_num)]
    norm_num

private def checkH1Core (n pn rnLo s6Lo : ℕ) : Bool :=
  let rnHi := rnLo + 1
  let s6Hi := s6Lo + 1
  let xLo := (piLo * s6Lo) / (3 * fpB)
  let xHi := (piHi * s6Hi + 3 * fpB - 1) / (3 * fpB)
  let uLo := xLo / 64
  let uHi := (xHi + 63) / 64
  let eLo := sq6Lo (expLoSmall uLo)
  let eHi := sq6Hi (expHiSmall uHi)
  decide (rnLo * rnLo ≤ n * fpB * fpB) &&
  decide (n * fpB * fpB < rnHi * rnHi) &&
  decide (s6Lo * s6Lo ≤ 6 * n * fpB * fpB) &&
  decide (6 * n * fpB * fpB < s6Hi * s6Hi) &&
  decide (uHi ≤ fpB) &&
  decide (fpB ≤ 2 * rnHi) &&
  decide (fpB ≤ 3 * rnLo) &&
  decide (eHi * (2 * rnHi - fpB) < pn * 8 * n * sqrt3Lo * rnLo) &&
  decide (pn * 12 * n * sqrt3Hi * rnHi < eLo * (3 * rnLo - fpB))

private def checkH1 (n : ℕ) : Bool :=
  checkH1Core n (partVal n) (rnLoVal n) (s6LoVal n)

private lemma checkH1_all :
    allRange 9 0 (fun n => if n == 0 || decide (450 ≤ n) then true else checkH1 n) = true := by
  decide

private lemma real_sqrt_of_sq_bounds {m r : ℕ}
    (hlo : r * r ≤ m * fpB * fpB) (hhi : m * fpB * fpB < (r + 1) * (r + 1)) :
    (r : ℝ) / (fpB : ℝ) ≤ Real.sqrt (m : ℝ) ∧ Real.sqrt (m : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / (fpB : ℝ) := by
  have hBpos : (0 : ℝ) < (fpB : ℝ) := by unfold fpB; positivity
  constructor
  · rw [div_le_iff₀ hBpos, ← Real.sqrt_sq hBpos.le, ← Real.sqrt_mul (Nat.cast_nonneg m),
      Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
    have hR : (r : ℝ) * (r : ℝ) ≤ (m : ℝ) * (fpB : ℝ) * (fpB : ℝ) := by exact_mod_cast hlo
    nlinarith
  · rw [le_div_iff₀ hBpos, ← Real.sqrt_sq hBpos.le, ← Real.sqrt_mul (Nat.cast_nonneg m),
      Real.sqrt_le_left (Nat.cast_nonneg _)]
    have hR : (m : ℝ) * (fpB : ℝ) * (fpB : ℝ) < ((r + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
      exact_mod_cast hhi
    nlinarith

private lemma xHi_step_le (s6Lo : ℕ) :
    ((piHi : ℝ) / (fpB : ℝ)) * ((((s6Lo + 1 : ℕ) : ℝ) / (fpB : ℝ)) / 3) ≤
      (((piHi * (s6Lo + 1) + 3 * fpB - 1) / (3 * fpB) : ℕ) : ℝ) / (fpB : ℝ) := by
  have hBpos : (0 : ℝ) < (fpB : ℝ) := by unfold fpB; positivity
  have h1 := real_div_le_nat_ceil_div (piHi * (s6Lo + 1)) (by unfold fpB; omega : 0 < 3 * fpB)
  refine le_trans ?_ (div_le_div_of_nonneg_right h1 hBpos.le)
  push_cast; field_simp [hBpos.ne']; rfl

private lemma uHi_step_le (xHi : ℕ) :
    (xHi : ℝ) / (fpB : ℝ) ≤ (64 : ℝ) * ((((xHi + 63) / 64 : ℕ) : ℝ) / (fpB : ℝ)) := by
  have hBpos : (0 : ℝ) < (fpB : ℝ) := by unfold fpB; positivity
  have hdiv : (xHi : ℝ) / 64 ≤ (((xHi + 63) / 64 : ℕ) : ℝ) := by
    simpa using real_div_le_nat_ceil_div xHi (by norm_num : 0 < 64)
  have hmul : (xHi : ℝ) ≤ (64 : ℝ) * (((xHi + 63) / 64 : ℕ) : ℝ) := by linarith
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hmul hBpos.le

private lemma H1_exp_lo {n s6Lo : ℕ}
    (hs6_lo : (s6Lo : ℝ) / (fpB : ℝ) ≤ Real.sqrt ((6 * n : ℕ) : ℝ)) :
    (sq6Lo (expLoSmall (((piLo * s6Lo) / (3 * fpB)) / 64)) : ℝ) / (fpB : ℝ) ≤
      Real.exp (π * Real.sqrt (2 * (n : ℝ) / 3)) := by
  have hBpos : (0 : ℝ) < (fpB : ℝ) := by unfold fpB; positivity
  have hpi_lo : (piLo : ℝ) / (fpB : ℝ) ≤ π := by
    unfold piLo fpB; norm_num; linarith [Real.pi_gt_d6]
  have hsqrt_2n3 : Real.sqrt (2 * (n : ℝ) / 3) = Real.sqrt ((6 * n : ℕ) : ℝ) / 3 := by
    rw [show ((6 * n : ℕ) : ℝ) = 9 * (2 * (n : ℝ) / 3) by push_cast; ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have hx_lo : (((piLo * s6Lo) / (3 * fpB) : ℕ) : ℝ) / (fpB : ℝ) ≤ π * Real.sqrt (2 * (n : ℝ) / 3) := by
    have h1 := nat_div_le_real_div (piLo * s6Lo) (3 * fpB)
    have h2 : (((piLo * s6Lo) / (3 * fpB) : ℕ) : ℝ) / (fpB : ℝ) ≤
        ((piLo : ℝ) / (fpB : ℝ)) * (((s6Lo : ℝ) / (fpB : ℝ)) / 3) := by
      refine (div_le_div_of_nonneg_right h1 hBpos.le).trans_eq ?_
      push_cast; field_simp [hBpos.ne']
    refine h2.trans ?_
    rw [hsqrt_2n3]
    exact mul_le_mul hpi_lo (div_le_div_of_nonneg_right hs6_lo (by norm_num))
      (div_nonneg (div_nonneg (Nat.cast_nonneg _) hBpos.le) (by norm_num)) Real.pi_pos.le
  have h1 : (sq6Lo (expLoSmall (((piLo * s6Lo) / (3 * fpB)) / 64)) : ℝ) / (fpB : ℝ) ≤
      (Real.exp (((((piLo * s6Lo) / (3 * fpB)) / 64 : ℕ) : ℝ) / (fpB : ℝ))) ^ 64 :=
    (sq6Lo_le (expLoSmall _)).trans
      (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hBpos.le) (expLoSmall_le _) 64)
  rw [← Real.exp_nat_mul] at h1
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hu : (64 : ℝ) * (((((piLo * s6Lo) / (3 * fpB)) / 64 : ℕ) : ℝ) / (fpB : ℝ)) ≤
      (((piLo * s6Lo) / (3 * fpB) : ℕ) : ℝ) / (fpB : ℝ) := by
    have hdiv : ((((piLo * s6Lo) / (3 * fpB)) / 64 : ℕ) : ℝ) ≤
        (((piLo * s6Lo) / (3 * fpB) : ℕ) : ℝ) / 64 := by
      simpa using nat_div_le_real_div ((piLo * s6Lo) / (3 * fpB)) 64
    have hmul : (64 : ℝ) * ((((piLo * s6Lo) / (3 * fpB)) / 64 : ℕ) : ℝ) ≤
        (((piLo * s6Lo) / (3 * fpB) : ℕ) : ℝ) := by linarith
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmul hBpos.le
  exact hu.trans hx_lo

private lemma H1_exp_hi {n s6Lo : ℕ}
    (hs6_hi : Real.sqrt ((6 * n : ℕ) : ℝ) ≤ ((s6Lo + 1 : ℕ) : ℝ) / (fpB : ℝ))
    (huHi_le : (((piHi * (s6Lo + 1) + 3 * fpB - 1) / (3 * fpB) + 63) / 64) ≤ fpB) :
    Real.exp (π * Real.sqrt (2 * (n : ℝ) / 3)) ≤
      (sq6Hi (expHiSmall (((piHi * (s6Lo + 1) + 3 * fpB - 1) / (3 * fpB) + 63) / 64)) : ℝ) / (fpB : ℝ) := by
  have hBpos : (0 : ℝ) < (fpB : ℝ) := by unfold fpB; positivity
  have hpi_hi : π ≤ (piHi : ℝ) / (fpB : ℝ) := by
    unfold piHi fpB; norm_num; linarith [Real.pi_lt_d6]
  have hsqrt_2n3 : Real.sqrt (2 * (n : ℝ) / 3) = Real.sqrt ((6 * n : ℕ) : ℝ) / 3 := by
    rw [show ((6 * n : ℕ) : ℝ) = 9 * (2 * (n : ℝ) / 3) by push_cast; ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have hx_hi : π * Real.sqrt (2 * (n : ℝ) / 3) ≤
      (((piHi * (s6Lo + 1) + 3 * fpB - 1) / (3 * fpB) : ℕ) : ℝ) / (fpB : ℝ) := by
    refine le_trans ?_ (xHi_step_le s6Lo)
    rw [hsqrt_2n3]
    exact mul_le_mul hpi_hi (div_le_div_of_nonneg_right hs6_hi (by norm_num))
      (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
      (div_nonneg (Nat.cast_nonneg _) hBpos.le)
  have h1 : (Real.exp (((((piHi * (s6Lo + 1) + 3 * fpB - 1) / (3 * fpB) + 63) / 64 : ℕ) : ℝ) / (fpB : ℝ))) ^ 64 ≤
      (sq6Hi (expHiSmall (((piHi * (s6Lo + 1) + 3 * fpB - 1) / (3 * fpB) + 63) / 64)) : ℝ) / (fpB : ℝ) :=
    (pow_le_pow_left₀ (Real.exp_pos _).le (le_expHiSmall huHi_le) 64).trans (le_sq6Hi (expHiSmall _))
  rw [← Real.exp_nat_mul] at h1
  exact (Real.exp_le_exp.mpr (hx_hi.trans (uHi_step_le _))).trans h1

private lemma H1_lower_of_bounds {n pn rnLo eHi : ℕ} (hn1 : 1 ≤ n)
    (hrn_lo : (rnLo : ℝ) / (fpB : ℝ) ≤ Real.sqrt (n : ℝ))
    (hrn_hi : Real.sqrt (n : ℝ) ≤ ((rnLo + 1 : ℕ) : ℝ) / (fpB : ℝ))
    (he_hi : Real.exp (π * Real.sqrt (2 * (n : ℝ) / 3)) ≤ (eHi : ℝ) / (fpB : ℝ))
    (h2rn : fpB ≤ 2 * (rnLo + 1))
    (hloN : eHi * (2 * (rnLo + 1) - fpB) < pn * 8 * n * sqrt3Lo * rnLo) :
    OMA.S_oeis_a306631.f n * (1 - 1 / (2 * Real.sqrt n)) < (pn : ℝ) := by
  have hBpos : (0 : ℝ) < (fpB : ℝ) := by unfold fpB; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hrn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hr3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr3_lo := sqrt3_bounds.1
  have hloR : (eHi : ℝ) * ((2 * (rnLo + 1) - fpB : ℕ) : ℝ) <
      (pn : ℝ) * 8 * (n : ℝ) * (sqrt3Lo : ℝ) * (rnLo : ℝ) := by exact_mod_cast hloN
  have hpn8n : 0 ≤ (pn : ℝ) * 8 * (n : ℝ) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num)) hn_pos.le
  set x := π * Real.sqrt (2 * (n : ℝ) / 3)
  have hstep : Real.exp x * (2 * Real.sqrt (n : ℝ) - 1) <
      (pn : ℝ) * 8 * (n : ℝ) * Real.sqrt 3 * Real.sqrt (n : ℝ) := by
    have hlhs : Real.exp x * (2 * Real.sqrt (n : ℝ) - 1) ≤
        ((eHi : ℝ) / (fpB : ℝ)) * (2 * (((rnLo + 1 : ℕ) : ℝ) / (fpB : ℝ)) - 1) := by
      refine mul_le_mul he_hi (by linarith [hrn_hi]) ?_ (div_nonneg (Nat.cast_nonneg _) hBpos.le)
      have : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hn_pos.le]; norm_num; exact_mod_cast hn1
      linarith
    have hrhs : (pn : ℝ) * 8 * (n : ℝ) * ((sqrt3Lo : ℝ) / (fpB : ℝ)) * ((rnLo : ℝ) / (fpB : ℝ)) ≤
        (pn : ℝ) * 8 * (n : ℝ) * Real.sqrt 3 * Real.sqrt (n : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hr3_lo hpn8n) hrn_lo
        (div_nonneg (Nat.cast_nonneg _) hBpos.le) (mul_nonneg hpn8n hr3_pos.le)
    have hmid : ((eHi : ℝ) / (fpB : ℝ)) * (2 * (((rnLo + 1 : ℕ) : ℝ) / (fpB : ℝ)) - 1) <
        (pn : ℝ) * 8 * (n : ℝ) * ((sqrt3Lo : ℝ) / (fpB : ℝ)) * ((rnLo : ℝ) / (fpB : ℝ)) := by
      have hsub : ((2 * (rnLo + 1) - fpB : ℕ) : ℝ) = 2 * ((rnLo + 1 : ℕ) : ℝ) - (fpB : ℝ) := by
        rw [Nat.cast_sub h2rn]; push_cast; rfl
      rw [hsub] at hloR
      have hsqB : (0 : ℝ) < (fpB : ℝ) ^ 2 := sq_pos_of_pos hBpos
      have hdiv := div_lt_div_of_pos_right hloR hsqB
      have hl : ((eHi : ℝ) / (fpB : ℝ)) * (2 * (((rnLo + 1 : ℕ) : ℝ) / (fpB : ℝ)) - 1) =
          (eHi : ℝ) * (2 * ((rnLo + 1 : ℕ) : ℝ) - (fpB : ℝ)) / (fpB : ℝ) ^ 2 := by
        field_simp [hBpos.ne']
      have hr : (pn : ℝ) * 8 * (n : ℝ) * ((sqrt3Lo : ℝ) / (fpB : ℝ)) * ((rnLo : ℝ) / (fpB : ℝ)) =
          (pn : ℝ) * 8 * (n : ℝ) * (sqrt3Lo : ℝ) * (rnLo : ℝ) / (fpB : ℝ) ^ 2 := by
        field_simp [hBpos.ne']
      rw [hl, hr]; exact hdiv
    exact hlhs.trans_lt (hmid.trans_le hrhs)
  have hden : 0 < 8 * (n : ℝ) * Real.sqrt 3 * Real.sqrt (n : ℝ) := by positivity
  unfold OMA.S_oeis_a306631.f
  change Real.exp x / (4 * (n : ℝ) * Real.sqrt 3) * (1 - 1 / (2 * Real.sqrt (n : ℝ))) < (pn : ℝ)
  rw [show Real.exp x / (4 * (n : ℝ) * Real.sqrt 3) * (1 - 1 / (2 * Real.sqrt (n : ℝ))) =
      Real.exp x * (2 * Real.sqrt (n : ℝ) - 1) / (8 * (n : ℝ) * Real.sqrt 3 * Real.sqrt (n : ℝ)) by
    field_simp [hn_pos.ne', hr3_pos.ne', hrn_pos.ne']; ring]
  rw [div_lt_iff₀ hden]
  linarith [hstep]

private lemma H1_upper_of_bounds {n pn rnLo eLo : ℕ} (hn1 : 1 ≤ n)
    (hrn_lo : (rnLo : ℝ) / (fpB : ℝ) ≤ Real.sqrt (n : ℝ))
    (hrn_hi : Real.sqrt (n : ℝ) ≤ ((rnLo + 1 : ℕ) : ℝ) / (fpB : ℝ))
    (he_lo : (eLo : ℝ) / (fpB : ℝ) ≤ Real.exp (π * Real.sqrt (2 * (n : ℝ) / 3)))
    (h3rn : fpB ≤ 3 * rnLo)
    (hhiN : pn * 12 * n * sqrt3Hi * (rnLo + 1) < eLo * (3 * rnLo - fpB)) :
    (pn : ℝ) < OMA.S_oeis_a306631.f n * (1 - 1 / (3 * Real.sqrt n)) := by
  have hBpos : (0 : ℝ) < (fpB : ℝ) := by unfold fpB; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hrn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hr3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr3_hi := sqrt3_bounds.2
  have hhiR : (pn : ℝ) * 12 * (n : ℝ) * (sqrt3Hi : ℝ) * ((rnLo + 1 : ℕ) : ℝ) <
      (eLo : ℝ) * ((3 * rnLo - fpB : ℕ) : ℝ) := by exact_mod_cast hhiN
  have hpn12n : 0 ≤ (pn : ℝ) * 12 * (n : ℝ) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num)) hn_pos.le
  set x := π * Real.sqrt (2 * (n : ℝ) / 3)
  have hstep : (pn : ℝ) * 12 * (n : ℝ) * Real.sqrt 3 * Real.sqrt (n : ℝ) <
      Real.exp x * (3 * Real.sqrt (n : ℝ) - 1) := by
    have hlhs : (pn : ℝ) * 12 * (n : ℝ) * Real.sqrt 3 * Real.sqrt (n : ℝ) ≤
        (pn : ℝ) * 12 * (n : ℝ) * ((sqrt3Hi : ℝ) / (fpB : ℝ)) * (((rnLo + 1 : ℕ) : ℝ) / (fpB : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hr3_hi hpn12n) hrn_hi
        hrn_pos.le (mul_nonneg hpn12n (div_nonneg (Nat.cast_nonneg _) hBpos.le))
    have hrhs : ((eLo : ℝ) / (fpB : ℝ)) * (3 * ((rnLo : ℝ) / (fpB : ℝ)) - 1) ≤
        Real.exp x * (3 * Real.sqrt (n : ℝ) - 1) := by
      refine mul_le_mul he_lo (by linarith [hrn_lo]) ?_ (Real.exp_pos _).le
      have h3R : (fpB : ℝ) ≤ 3 * (rnLo : ℝ) := by exact_mod_cast h3rn
      have h3div : (1 : ℝ) ≤ 3 * ((rnLo : ℝ) / (fpB : ℝ)) := by
        rw [← mul_div_assoc, one_le_div hBpos]; exact h3R
      linarith
    have hmid : (pn : ℝ) * 12 * (n : ℝ) * ((sqrt3Hi : ℝ) / (fpB : ℝ)) * (((rnLo + 1 : ℕ) : ℝ) / (fpB : ℝ)) <
        ((eLo : ℝ) / (fpB : ℝ)) * (3 * ((rnLo : ℝ) / (fpB : ℝ)) - 1) := by
      have hsub : ((3 * rnLo - fpB : ℕ) : ℝ) = 3 * (rnLo : ℝ) - (fpB : ℝ) := by
        rw [Nat.cast_sub h3rn]; push_cast; rfl
      rw [hsub] at hhiR
      have hsqB : (0 : ℝ) < (fpB : ℝ) ^ 2 := sq_pos_of_pos hBpos
      have hdiv := div_lt_div_of_pos_right hhiR hsqB
      have hl : (pn : ℝ) * 12 * (n : ℝ) * ((sqrt3Hi : ℝ) / (fpB : ℝ)) * (((rnLo + 1 : ℕ) : ℝ) / (fpB : ℝ)) =
          (pn : ℝ) * 12 * (n : ℝ) * (sqrt3Hi : ℝ) * ((rnLo + 1 : ℕ) : ℝ) / (fpB : ℝ) ^ 2 := by
        field_simp [hBpos.ne']
      have hr : ((eLo : ℝ) / (fpB : ℝ)) * (3 * ((rnLo : ℝ) / (fpB : ℝ)) - 1) =
          (eLo : ℝ) * (3 * (rnLo : ℝ) - (fpB : ℝ)) / (fpB : ℝ) ^ 2 := by
        field_simp [hBpos.ne']
      rw [hl, hr]; exact hdiv
    exact hlhs.trans_lt (hmid.trans_le hrhs)
  have hden : 0 < 12 * (n : ℝ) * Real.sqrt 3 * Real.sqrt (n : ℝ) := by positivity
  unfold OMA.S_oeis_a306631.f
  change (pn : ℝ) < Real.exp x / (4 * (n : ℝ) * Real.sqrt 3) * (1 - 1 / (3 * Real.sqrt (n : ℝ)))
  rw [show Real.exp x / (4 * (n : ℝ) * Real.sqrt 3) * (1 - 1 / (3 * Real.sqrt (n : ℝ))) =
      Real.exp x * (3 * Real.sqrt (n : ℝ) - 1) / (12 * (n : ℝ) * Real.sqrt 3 * Real.sqrt (n : ℝ)) by
    field_simp [hn_pos.ne', hr3_pos.ne', hrn_pos.ne']; ring]
  rw [lt_div_iff₀ hden]
  linarith [hstep]

private lemma H1_of_cert {n pn rnLo s6Lo : ℕ} (hn1 : 1 ≤ n) (hpn_eq : partCard n = pn)
    (hchk : checkH1Core n pn rnLo s6Lo = true) :
    OMA.S_oeis_a306631.f n * (1 - 1 / (2 * Real.sqrt n)) < (partCard n : ℝ) ∧
    (partCard n : ℝ) < OMA.S_oeis_a306631.f n * (1 - 1 / (3 * Real.sqrt n)) := by
  unfold checkH1Core at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hrn_sq_lo, hrn_sq_hi⟩, hs6_sq_lo⟩, hs6_sq_hi⟩, huHi_le⟩, h2rn⟩, h3rn⟩, hloN⟩, hhiN⟩
  obtain ⟨hrn_lo, hrn_hi⟩ := real_sqrt_of_sq_bounds hrn_sq_lo hrn_sq_hi
  obtain ⟨hs6_lo, hs6_hi⟩ := real_sqrt_of_sq_bounds hs6_sq_lo hs6_sq_hi
  rw [hpn_eq]
  exact ⟨H1_lower_of_bounds hn1 hrn_lo hrn_hi (H1_exp_hi hs6_hi huHi_le) h2rn hloN,
         H1_upper_of_bounds hn1 hrn_lo hrn_hi (H1_exp_lo hs6_lo) h3rn hhiN⟩

private lemma H1_of_lt_450 {n : ℕ} (hn1 : 1 ≤ n) (hn450 : n < 450) :
    OMA.S_oeis_a306631.f n * (1 - 1 / (2 * Real.sqrt n)) < (partCard n : ℝ) ∧
    (partCard n : ℝ) < OMA.S_oeis_a306631.f n * (1 - 1 / (3 * Real.sqrt n)) := by
  have hchk := allRange_spec 9 0 _ checkH1_all n (by omega) (by omega)
  have hcond : ((n == 0) || decide (450 ≤ n)) = false := by
    have h1 : (n == 0) = false := beq_false_of_ne (by omega)
    have h2 : decide (450 ≤ n) = false := decide_eq_false (by omega)
    rw [h1, h2]; rfl
  rw [hcond] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  exact H1_of_cert hn1 (partCard_eq_partVal n hn450) hchk

end OMA.P_oeis_a306631_R1_H1

theorem OMA.solution : OMA.R_oeis_a306631_R1.H1 := by
  intro n hn
  by_cases h : 450 ≤ n
  · exact OMA.P_oeis_a306631_R1_H1.H1_of_ge_450 h
  · exact OMA.P_oeis_a306631_R1_H1.H1_of_lt_450 hn (by omega)
