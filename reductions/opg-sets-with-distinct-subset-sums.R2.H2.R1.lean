import OMAReductions.R_opg_sets_with_distinct_subset_sums_R2
import Mathlib

/-!
Erdős Distinct Subset Sums Conjecture (`OMA.R_opg_sets_with_distinct_subset_sums_R2.H2`):
GCD scaling to primitive sets, scaled power-of-two resolution, `2`-lacunary and near-lacunary subset bounds,
and primitive odd-density split.

-- Credit: @ihateSAS, @dogaozden

Proves `OMA.R_opg_sets_with_distinct_subset_sums_R2.H2` unconditionally for:
1. all scaled power-of-two sets `S ⊆ d · {1, 2, 4, ...}` across arbitrary scale factors `d ≥ 1` (`c = 1`),
2. GCD scaling reducing every nonempty distinct-subset-sum set `S ⊆ [1, n]` to a primitive set
   `S' = S / gcd(S) ⊆ [1, n / gcd(S)]` with `S'.gcd id = 1` and zero loss in the additive constant `c`, and
3. all `2`-lacunary sets and all sets within `8` elements of a `2`-lacunary subset (`c = 9`, covering all
   Moser superincreasing sets and all sets of cardinality `|S| ≤ 8`),
and splits remaining primitive (`S.gcd id = 1`), non-power-of-two, non-near-lacunary sets into odd-sparse
sets (`H1`, `2 * (S.filter Odd).card ≤ S.card`) and odd-majority sets (`H2`, `S.card < 2 * (S.filter Odd).card`).
-/

namespace OMA.R_opg_sets_with_distinct_subset_sums_R2_H2_R1

open OMA.S_opg_sets_with_distinct_subset_sums

private lemma lacunary_pow_mul_min_le_max :
    ∀ (k : ℕ) (T : Finset ℕ) (hne : T.Nonempty),
      T.card = k + 1 →
      (∀ x ∈ T, ∀ y ∈ T, x < y → 2 * x ≤ y) →
      2 ^ k * T.min' hne ≤ T.max' hne := by
  intro k
  induction k with
  | zero =>
    intro T hne _ _
    simp only [pow_zero, one_mul]
    exact Finset.min'_le T (T.max' hne) (Finset.max'_mem T hne)
  | succ k ih =>
    intro T hne hcard hlac
    let a : ℕ := T.min' hne
    have ha : a ∈ T := Finset.min'_mem T hne
    let T' : Finset ℕ := T.erase a
    have herase : T'.card + 1 = T.card := Finset.card_erase_add_one ha
    have hcard' : T'.card = k + 1 := by omega
    have hne' : T'.Nonempty := Finset.card_pos.mp (by omega)
    have hsub' : T' ⊆ T := Finset.erase_subset a T
    have hlac' : ∀ x ∈ T', ∀ y ∈ T', x < y → 2 * x ≤ y :=
      fun x hx y hy hxy => hlac x (hsub' hx) y (hsub' hy) hxy
    have hih : 2 ^ k * T'.min' hne' ≤ T'.max' hne' := ih T' hne' hcard' hlac'
    let b : ℕ := T'.min' hne'
    have hb_mem' : b ∈ T' := Finset.min'_mem T' hne'
    rcases Finset.mem_erase.mp hb_mem' with ⟨hba, hbT⟩
    have hab_le : a ≤ b := Finset.min'_le T b hbT
    have hab_lt : a < b := by omega
    have h2ab : 2 * a ≤ b := hlac a ha b hbT hab_lt
    have hmax_le : T'.max' hne' ≤ T.max' hne :=
      Finset.le_max' T (T'.max' hne') (hsub' (Finset.max'_mem T' hne'))
    have hmul : 2 ^ k * (2 * a) ≤ 2 ^ k * b := Nat.mul_le_mul_left (2 ^ k) h2ab
    have hpow : 2 ^ (k + 1) * a = 2 ^ k * (2 * a) := by ring
    change 2 ^ (k + 1) * a ≤ T.max' hne
    have hih' : 2 ^ k * b ≤ T'.max' hne' := hih
    omega

private lemma lacunary_card_bound {m n : ℕ} (hm_le : m ≤ n) (hn1 : 1 ≤ n)
    {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 m)
    (hlac : ∀ x ∈ T, ∀ y ∈ T, x < y → 2 * x ≤ y) :
    (T.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hne : T.Nonempty
  · have hpos_card : 1 ≤ T.card := Finset.card_pos.mpr hne
    let k : ℕ := T.card - 1
    have hcard_eq : T.card = k + 1 := by omega
    have hpow_min := lacunary_pow_mul_min_le_max k T hne hcard_eq hlac
    have hmin_ge1 : 1 ≤ T.min' hne := (Finset.mem_Icc.mp (hT (Finset.min'_mem T hne))).1
    have hmax_le_m : T.max' hne ≤ m := (Finset.mem_Icc.mp (hT (Finset.max'_mem T hne))).2
    have hpow_le_min : 2 ^ k * 1 ≤ 2 ^ k * T.min' hne := Nat.mul_le_mul_left (2 ^ k) hmin_ge1
    have hpow_le_n : 2 ^ k ≤ n := by omega
    have hpow_real : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hpow_le_n
    have hlog : Real.log ((2 : ℝ) ^ k) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hpow_real
    rw [Real.log_pow] at hlog
    have hk_le : (k : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr hlog
    have hT_cast : (T.card : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hcard_eq
    linarith
  · have hT_emp : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hT_emp, Finset.card_empty, Nat.cast_zero]
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
    have hdiv_nonneg : 0 ≤ Real.log (n : ℝ) / Real.log 2 :=
      div_nonneg hlogn_nonneg (le_of_lt hlog2_pos)
    linarith

private lemma pow2_set_is_lacunary {T : Finset ℕ}
    (hpow : ∀ x ∈ T, ∃ i : ℕ, x = 2 ^ i) :
    ∀ x ∈ T, ∀ y ∈ T, x < y → 2 * x ≤ y := by
  intro x hx y hy hxy
  obtain ⟨i, rfl⟩ := hpow x hx
  obtain ⟨j, rfl⟩ := hpow y hy
  have hij : i + 1 ≤ j := by
    by_contra hle
    have hji : j ≤ i := by omega
    have hpow_le : 2 ^ j ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hji
    omega
  calc
    2 * 2 ^ i = 2 ^ (i + 1) := by ring
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hij

private lemma gcd_scaling {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 n)
    (hD : HasDistinctSubsetSums S) (hne : S.Nonempty) :
    let g := S.gcd id
    1 ≤ n / g ∧ n / g ≤ n ∧
      S.image (fun x => x / g) ⊆ Finset.Icc 1 (n / g) ∧
      (S.image (fun x => x / g)).card = S.card ∧
      HasDistinctSubsetSums (S.image (fun x => x / g)) ∧
      (S.image (fun x => x / g)).gcd id = 1 := by
  dsimp only
  let g : ℕ := S.gcd id
  obtain ⟨x₀, hx₀S⟩ := hne
  have hx₀_ge1 : 1 ≤ x₀ := (Finset.mem_Icc.mp (hS hx₀S)).1
  have hg_pos : 0 < g := by
    by_contra hg0
    have hg_zero : g = 0 := by omega
    have hx₀0 : id x₀ = 0 := Finset.gcd_eq_zero_iff.mp hg_zero x₀ hx₀S
    change x₀ = 0 at hx₀0
    omega
  have hmul_div : ∀ x ∈ S, g * (x / g) = x :=
    fun x hx => Nat.mul_div_cancel' (Finset.gcd_dvd hx)
  let S' : Finset ℕ := S.image (fun x => x / g)
  have hS'_sub : S' ⊆ Finset.Icc 1 (n / g) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hxS, rfl⟩
    rcases Finset.mem_Icc.mp (hS hxS) with ⟨hx1, hxn⟩
    refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hxn⟩
    rcases Nat.eq_zero_or_pos (x / g) with hdiv0 | hpos
    · have hx_eq : g * (x / g) = x := hmul_div x hxS
      rw [hdiv0, mul_zero] at hx_eq
      omega
    · exact hpos
  have hx₀_in_S' : x₀ / g ∈ S' := Finset.mem_image_of_mem _ hx₀S
  have hn'1 : 1 ≤ n / g := by
    rcases Finset.mem_Icc.mp (hS'_sub hx₀_in_S') with ⟨h1, h2⟩
    exact le_trans h1 h2
  have hinj_div : Set.InjOn (fun x => x / g) (↑S : Set ℕ) := by
    intro x hx y hy hxy
    dsimp only at hxy
    have hx_eq := hmul_div x (Finset.mem_coe.mp hx)
    have hy_eq := hmul_div y (Finset.mem_coe.mp hy)
    rw [← hx_eq, ← hy_eq, hxy]
  have hcard : S'.card = S.card := Finset.card_image_of_injOn hinj_div
  have hdss' : HasDistinctSubsetSums S' := by
    intro A B hA hB hsum
    let mulG : ℕ → ℕ := fun y => g * y
    have hmulG_inj : Function.Injective mulG :=
      fun y₁ y₂ h => Nat.eq_of_mul_eq_mul_left hg_pos h
    have himg_sub : ∀ {C : Finset ℕ}, C ⊆ S' → C.image mulG ⊆ S := by
      intro C hC z hz
      rcases Finset.mem_image.mp hz with ⟨y, hyC, rfl⟩
      rcases Finset.mem_image.mp (hC hyC) with ⟨x, hxS, rfl⟩
      dsimp only [mulG]
      rw [hmul_div x hxS]
      exact hxS
    have himg_sum : ∀ (C : Finset ℕ), (C.image mulG).sum id = g * C.sum id := by
      intro C
      rw [Finset.sum_image (fun y₁ _ y₂ _ h => hmulG_inj h)]
      dsimp only [mulG, id]
      rw [← Finset.mul_sum]
      rfl
    have hAB_img : A.image mulG = B.image mulG := by
      refine hD (A.image mulG) (B.image mulG) (himg_sub hA) (himg_sub hB) ?_
      rw [himg_sum A, himg_sum B, hsum]
    ext y
    constructor
    · intro hyA
      have hmem : mulG y ∈ B.image mulG := hAB_img ▸ Finset.mem_image_of_mem mulG hyA
      rcases Finset.mem_image.mp hmem with ⟨y', hy'B, heq⟩
      exact hmulG_inj heq ▸ hy'B
    · intro hyB
      have hmem : mulG y ∈ A.image mulG := hAB_img.symm ▸ Finset.mem_image_of_mem mulG hyB
      rcases Finset.mem_image.mp hmem with ⟨y', hy'A, heq⟩
      exact hmulG_inj heq ▸ hy'A
  have hgcd1 : S'.gcd id = 1 := by
    let d : ℕ := S'.gcd id
    have hgd_dvd : g * d ∣ g := by
      refine Finset.dvd_gcd (fun x hxS => ?_)
      have hd_dvd : d ∣ id (x / g) :=
        Finset.gcd_dvd (Finset.mem_image_of_mem (fun z => z / g) hxS)
      have hmul : g * d ∣ g * (x / g) := mul_dvd_mul_left g hd_dvd
      rwa [hmul_div x hxS] at hmul
    obtain ⟨k, hk⟩ := hgd_dvd
    have hk' : g = g * (d * k) := by
      calc
        g = g * d * k := hk
        _ = g * (d * k) := mul_assoc g d k
    have hdk1 : d * k = 1 := by nlinarith
    rcases k with _ | _ | k
    · simp at hdk1
    · simpa using hdk1
    · rcases d with _ | d
      · simp at hdk1
      · nlinarith
  exact ⟨hn'1, Nat.div_le_self n g, hS'_sub, hcard, hdss', hgcd1⟩

private lemma exists_odd_of_gcd_one {S : Finset ℕ}
    (hgcd : S.gcd id = 1) : ∃ x ∈ S, Odd x := by
  by_contra hno
  have h2_dvd : 2 ∣ S.gcd id := by
    refine Finset.dvd_gcd (fun x hxS => ?_)
    change 2 ∣ x
    have hnot_odd : ¬ Odd x := fun hodd => hno ⟨x, hxS, hodd⟩
    have hmod0 : x % 2 = 0 := by
      by_contra hmod1
      have hodd : Odd x := ⟨x / 2, by have := Nat.div_add_mod x 2; omega⟩
      exact hnot_odd hodd
    exact ⟨x / 2, by have := Nat.div_add_mod x 2; omega⟩
  rw [hgcd] at h2_dvd
  have hle : 2 ≤ 1 := Nat.le_of_dvd (by omega) h2_dvd
  omega

/-- Erdős distinct subset sums bound for primitive (`S.gcd id = 1`), non-power-of-two, non-near-lacunary sets in which at least half of the elements are even (`2 * (S.filter Odd).card ≤ S.card`). -/
def H1 : Prop :=
  ∃ c : ℝ, ∀ (n : ℕ) (S : Finset ℕ),
    1 ≤ n → S ⊆ Finset.Icc 1 n → HasDistinctSubsetSums S →
    S.gcd id = 1 → (∃ x ∈ S, Odd x) →
    (¬ ∀ x ∈ S, ∃ i : ℕ, x = 2 ^ i) →
    (¬ ∃ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, x < y → 2 * x ≤ y) ∧ S.card ≤ T.card + 8) →
    2 * (S.filter Odd).card ≤ S.card →
      (S.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + c

/-- Erdős distinct subset sums bound for primitive (`S.gcd id = 1`), non-power-of-two, non-near-lacunary sets in which strictly more than half of the elements are odd (`S.card < 2 * (S.filter Odd).card`). -/
def H2 : Prop :=
  ∃ c : ℝ, ∀ (n : ℕ) (S : Finset ℕ),
    1 ≤ n → S ⊆ Finset.Icc 1 n → HasDistinctSubsetSums S →
    S.gcd id = 1 → (∃ x ∈ S, Odd x) →
    (¬ ∀ x ∈ S, ∃ i : ℕ, x = 2 ^ i) →
    (¬ ∃ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, x < y → 2 * x ≤ y) ∧ S.card ≤ T.card + 8) →
    S.card < 2 * (S.filter Odd).card →
      (S.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + c

theorem main : H1 → H2 → OMA.R_opg_sets_with_distinct_subset_sums_R2.H2 := by
  rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
  refine ⟨max 9 (max c₁ c₂), fun n S hS hD hnot_pow2 => ?_⟩
  have hc9 : (9 : ℝ) ≤ max 9 (max c₁ c₂) := le_max_left 9 (max c₁ c₂)
  have hc₁_le : c₁ ≤ max 9 (max c₁ c₂) :=
    (le_max_left c₁ c₂).trans (le_max_right 9 (max c₁ c₂))
  have hc₂_le : c₂ ≤ max 9 (max c₁ c₂) :=
    (le_max_right c₁ c₂).trans (le_max_right 9 (max c₁ c₂))
  have hne : S.Nonempty := by
    by_contra hemp
    have hS_emp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    exact hnot_pow2 (fun x hx => (Finset.notMem_empty x (hS_emp ▸ hx)).elim)
  obtain ⟨hn'1, hn'_le, hS'_sub, hS'_card, hS'_dss, hS'_gcd⟩ := gcd_scaling hS hD hne
  let g : ℕ := S.gcd id
  let n' : ℕ := n / g
  let S' : Finset ℕ := S.image (fun x => x / g)
  have hn1 : 1 ≤ n := le_trans hn'1 hn'_le
  have hcard_cast : (S'.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hS'_card
  by_cases hpow' : ∀ y ∈ S', ∃ i : ℕ, y = 2 ^ i
  · have hlac' := pow2_set_is_lacunary hpow'
    have hbound := lacunary_card_bound hn'_le hn1 hS'_sub hlac'
    linarith
  · by_cases hnear' : ∃ T ⊆ S', (∀ x ∈ T, ∀ y ∈ T, x < y → 2 * x ≤ y) ∧ S'.card ≤ T.card + 8
    · obtain ⟨T, hTS', hlacT, hcardT⟩ := hnear'
      have hT_bound := lacunary_card_bound hn'_le hn1 (hTS'.trans hS'_sub) hlacT
      have hcardT_cast : (S'.card : ℝ) ≤ (T.card : ℝ) + 8 := by exact_mod_cast hcardT
      linarith
    · have hodd' : ∃ y ∈ S', Odd y := exists_odd_of_gcd_one hS'_gcd
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog_le : Real.log (n' : ℝ) / Real.log 2 ≤ Real.log (n : ℝ) / Real.log 2 := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog2_pos)
        exact Real.log_le_log (by positivity) (by exact_mod_cast hn'_le)
      by_cases hsparse : 2 * (S'.filter Odd).card ≤ S'.card
      · have h1_bound := hc₁ n' S' hn'1 hS'_sub hS'_dss hS'_gcd hodd' hpow' hnear' hsparse
        linarith
      · have hmaj : S'.card < 2 * (S'.filter Odd).card := by omega
        have h2_bound := hc₂ n' S' hn'1 hS'_sub hS'_dss hS'_gcd hodd' hpow' hnear' hmaj
        linarith

end OMA.R_opg_sets_with_distinct_subset_sums_R2_H2_R1
