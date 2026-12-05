import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R4

/-!
# Low-Crossing Discharge, 3-AP Hyperedge Bijection & Quadratic Count Bounds, and Sumset-Regime Split

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R4.H2` (power-saving
upper bound `|A| ≤ C * n * (1 / 2 ^ m) ^ σ` for `nearMean` 4-AP-free subsets `A ⊆ [1, n]` at first
`r_3`-crossings `2 ^ m * r 3 n = n`) by proving:

1. **Unconditional discharge of all low-crossing levels `m ≤ 3` (`low_crossing_bound`)**:
   For `1 / 2 < σ ≤ 1` and `8 ≤ C`, every crossing level `m ≤ 3` satisfies
   `((1 : ℝ) / 2 ^ m) ^ σ ≥ 1 / 8`, so `(A.card : ℝ) ≤ n ≤ C * n * (1 / 2 ^ m) ^ σ` holds
   unconditionally. Surviving crossings satisfy `4 ≤ m`, `2 ^ m ∣ n`, and `16 ≤ n`.
2. **Exact 3-AP hyperedge bijection and quadratic edge-count sandwich (`edge_card_bounds`)**:
   Proves that `(a, d) ↦ {a, a + d, a + 2 * d}` is injective on
   `{(a, d) ∈ [1, n] × [1, n] : a + 2 * d ≤ n}` (`triple_injOn`) and establishes the explicit
   two-sided count `n ^ 2 ≤ 8 * E.card ∧ 4 * E.card ≤ n ^ 2` for every `16 ≤ n`, pinning down the
   `nearMean` 3-AP count of `A`.
3. **Small-sumset vs. large-sumset dichotomy (`|A + A| ^ 2 ≤ n * |A|` vs. `n * |A| < |A + A| ^ 2`)**:
   Splits surviving high crossings (`4 ≤ m`, `16 ≤ n`, `2 ^ m ∣ n`) into the Freiman-structured
   regime `((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ n * A.card` (`H1`) and the
   Schoen–Sisask large-sumset regime `n * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2`
   (`H2`), recombining exponents via `σ = min (min σ₁ σ₂) 1` and `C = max (max C₁ C₂) 8`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R4_H2_R1

open Erdos142 Finset Real

private lemma low_crossing_bound {m n : ℕ} {σ C : ℝ}
    (hm : m ≤ 3) (_hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hC : 8 ≤ C)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n) :
    (A.card : ℝ) ≤ C * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ σ := by
  have hcard : A.card ≤ n := (Finset.card_le_card hA).trans (by simp)
  have hcard_r : (A.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
  have hpow_le : (2 : ℝ) ^ m ≤ 8 := by
    have hnat : 2 ^ m ≤ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    exact_mod_cast hnat
  have hdiv_ge : (1 / 8 : ℝ) ≤ (1 : ℝ) / 2 ^ m :=
    one_div_le_one_div_of_le (by positivity) hpow_le
  have hdiv_le1 : (1 : ℝ) / 2 ^ m ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity)
  have hrpow : (1 / 8 : ℝ) ≤ ((1 : ℝ) / 2 ^ m) ^ σ := by
    calc (1 / 8 : ℝ) ≤ (1 : ℝ) / 2 ^ m := hdiv_ge
      _ = ((1 : ℝ) / 2 ^ m) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((1 : ℝ) / 2 ^ m) ^ σ :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) hdiv_le1 hσ1
  have hCn : (n : ℝ) ≤ C * (n : ℝ) * (1 / 8 : ℝ) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hmul : C * (n : ℝ) * (1 / 8 : ℝ) ≤ C * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ σ :=
    mul_le_mul_of_nonneg_left hrpow (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; positivity)
  exact hcard_r.trans (hCn.trans hmul)

private lemma triple_injOn (n : ℕ) :
    Set.InjOn (fun ad : ℕ × ℕ => ({ad.1, ad.1 + ad.2, ad.1 + 2 * ad.2} : Finset ℕ))
      (((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun ad => ad.1 + 2 * ad.2 ≤ n) :
        Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  rintro ⟨a₁, d₁⟩ h₁ ⟨a₂, d₂⟩ h₂ heq
  dsimp only at heq
  have hd₁ : 1 ≤ d₁ := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).2).1
  have hd₂ : 1 ≤ d₂ := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).2).1
  have hmem_a : a₁ ∈ ({a₂, a₂ + d₂, a₂ + 2 * d₂} : Finset ℕ) := by
    rw [← heq]; simp
  have hmem_a' : a₂ ∈ ({a₁, a₁ + d₁, a₁ + 2 * d₁} : Finset ℕ) := by
    rw [heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_a hmem_a'
  have ha_eq : a₁ = a₂ := by omega
  subst ha_eq
  have hmem_b : a₁ + d₁ ∈ ({a₁, a₁ + d₂, a₁ + 2 * d₂} : Finset ℕ) := by
    rw [← heq]; simp
  have hmem_b' : a₁ + d₂ ∈ ({a₁, a₁ + d₁, a₁ + 2 * d₁} : Finset ℕ) := by
    rw [heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_b hmem_b'
  exact Prod.ext rfl (by omega)

private lemma sum_range_id_mul_two (k : ℕ) :
    2 * (∑ i ∈ Finset.range k, i) = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases m with
    | zero => simp
    | succ t =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma edge_card_bounds {n : ℕ} (hn16 : 16 ≤ n) :
    let I := Finset.Icc 1 n
    let E : Finset (Finset ℕ) := ((I ×ˢ I).filter (fun ad => ad.1 + 2 * ad.2 ≤ n)).image
      (fun ad => {ad.1, ad.1 + ad.2, ad.1 + 2 * ad.2})
    n ^ 2 ≤ 8 * E.card ∧ 4 * E.card ≤ n ^ 2 := by
  classical
  dsimp only
  set P := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun ad => ad.1 + 2 * ad.2 ≤ n)
  have hcard_eq : (P.image (fun ad => ({ad.1, ad.1 + ad.2, ad.1 + 2 * ad.2} : Finset ℕ))).card =
      P.card := Finset.card_image_of_injOn (triple_injOn n)
  rw [hcard_eq]
  set H := (n - 1) / 2 with hH_def
  -- Biject P with Sigma_{d in Icc 1 H} Icc 1 (n - 2 * d)
  let S := (Finset.Icc 1 H).sigma (fun d => Finset.Icc 1 (n - 2 * d))
  have hbij : P.card = S.card := by
    refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
    · rintro ⟨a, d⟩ hp
      obtain ⟨hprod, hle⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hd⟩ := Finset.mem_product.mp hprod
      rw [Finset.mem_Icc] at ha hd
      rw [Finset.mem_sigma]
      dsimp only
      exact ⟨Finset.mem_Icc.mpr ⟨hd.1, by omega⟩, Finset.mem_Icc.mpr ⟨ha.1, by omega⟩⟩
    · rintro ⟨a₁, d₁⟩ _ ⟨a₂, d₂⟩ _ heq
      dsimp only at heq
      obtain ⟨hd_eq, ha_heq⟩ := Sigma.mk.inj_iff.mp heq
      exact Prod.ext (eq_of_heq ha_heq) hd_eq
    · rintro ⟨d, a⟩ hs
      rw [Finset.mem_sigma] at hs
      dsimp only at hs ⊢
      obtain ⟨hd, ha⟩ := hs
      rw [Finset.mem_Icc] at hd ha
      refine ⟨(a, d), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨ha.1, by omega⟩, Finset.mem_Icc.mpr ⟨hd.1, by omega⟩⟩, by omega⟩, rfl⟩
  rw [hbij, Finset.card_sigma]
  have hinner : ∑ d ∈ Finset.Icc 1 H, (Finset.Icc 1 (n - 2 * d)).card =
      ∑ i ∈ Finset.range H, (n - 2 * (i + 1)) := by
    refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
    · intro d hd; rw [Finset.mem_Icc] at hd; rw [Finset.mem_range]; omega
    · intro d₁ hd₁ d₂ hd₂ heq; rw [Finset.mem_Icc] at hd₁ hd₂; omega
    · intro i hi; rw [Finset.mem_range] at hi
      exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro d hd
      rw [Finset.mem_Icc] at hd
      rw [Nat.card_Icc]
      omega
  rw [hinner]
  have hsum_eq : (∑ i ∈ Finset.range H, (n - 2 * (i + 1))) + H * (H + 1) = H * n := by
    have hle_each : ∀ i ∈ Finset.range H, 2 * (i + 1) ≤ n := by
      intro i hi; rw [Finset.mem_range] at hi; omega
    have hadd : ∑ i ∈ Finset.range H, ((n - 2 * (i + 1)) + 2 * (i + 1)) = ∑ _i ∈ Finset.range H, n :=
      Finset.sum_congr rfl (fun i hi => Nat.sub_add_cancel (hle_each i hi))
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at hadd
    have h2 : ∑ i ∈ Finset.range H, 2 * (i + 1) = H * (H + 1) := by
      have hsplit : ∑ i ∈ Finset.range H, 2 * (i + 1) =
          2 * (∑ i ∈ Finset.range H, i) + ∑ _i ∈ Finset.range H, 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [hsplit, sum_range_id_mul_two, Finset.sum_const, Finset.card_range, smul_eq_mul]
      cases H with
      | zero => simp
      | succ t => simp only [Nat.add_sub_cancel]; ring
    omega
  have hH_lo : 2 * H + 2 ≥ n := by omega
  have hH_hi : 2 * H + 1 ≤ n := by omega
  constructor <;> nlinarith

/-- Small-sumset Freiman-structured regime (`|A + A| ^ 2 ≤ n * |A|`) at high crossings
(`4 ≤ m`, `16 ≤ n`, `2 ^ m ∣ n`) with explicit quadratic bounds on `E.card`. -/
def H1 : Prop :=
  ∃ σ C : ℝ, 1 / 2 < σ ∧ 0 < C ∧ ∀ m n : ℕ, 4 ≤ m → 16 ≤ n → 2 ^ m ∣ n →
    2 ^ m * r 3 n = n → (∀ j, 0 < j → j < n → j < 2 ^ m * r 3 j) →
    let I := Finset.Icc 1 n
    let E : Finset (Finset ℕ) := ((I ×ˢ I).filter (fun ad => ad.1 + 2 * ad.2 ≤ n)).image
      (fun ad => {ad.1, ad.1 + ad.2, ad.1 + 2 * ad.2})
    let nearMean := fun (A : Finset ℕ) =>
      2 * |((E.filter (· ⊆ A)).card : ℤ) * n.choose 3 - (E.card : ℤ) * A.card.choose 3|
        ≤ n.choose 3
    n ^ 2 ≤ 8 * E.card → 4 * E.card ≤ n ^ 2 →
    ∀ A ⊆ I, (A : Set ℕ).IsAPOfLengthFree 4 → nearMean A →
      ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ n * A.card →
      (A.card : ℝ) ≤ C * n * ((1 : ℝ) / 2 ^ m) ^ σ

/-- Large-sumset Schoen–Sisask additive-smoothing regime (`n * |A| < |A + A| ^ 2`) at high crossings
(`4 ≤ m`, `16 ≤ n`, `2 ^ m ∣ n`) with explicit quadratic bounds on `E.card`. -/
def H2 : Prop :=
  ∃ σ C : ℝ, 1 / 2 < σ ∧ 0 < C ∧ ∀ m n : ℕ, 4 ≤ m → 16 ≤ n → 2 ^ m ∣ n →
    2 ^ m * r 3 n = n → (∀ j, 0 < j → j < n → j < 2 ^ m * r 3 j) →
    let I := Finset.Icc 1 n
    let E : Finset (Finset ℕ) := ((I ×ˢ I).filter (fun ad => ad.1 + 2 * ad.2 ≤ n)).image
      (fun ad => {ad.1, ad.1 + ad.2, ad.1 + 2 * ad.2})
    let nearMean := fun (A : Finset ℕ) =>
      2 * |((E.filter (· ⊆ A)).card : ℤ) * n.choose 3 - (E.card : ℤ) * A.card.choose 3|
        ≤ n.choose 3
    n ^ 2 ≤ 8 * E.card → 4 * E.card ≤ n ^ 2 →
    ∀ A ⊆ I, (A : Set ℕ).IsAPOfLengthFree 4 → nearMean A →
      n * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
      (A.card : ℝ) ≤ C * n * ((1 : ℝ) / 2 ^ m) ^ σ

/-- Main reduction bridge. -/
theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R4.H2 := by
  rintro ⟨σ₁, C₁, hσ₁, hC₁, bound1⟩ ⟨σ₂, C₂, hσ₂, hC₂, bound2⟩
  let σ := min (min σ₁ σ₂) 1
  let C := max (max C₁ C₂) 8
  have hσ_gt : 1 / 2 < σ := lt_min (lt_min hσ₁ hσ₂) (by norm_num)
  have hσ_le1 : σ ≤ 1 := min_le_right _ 1
  have hC_ge8 : (8 : ℝ) ≤ C := le_max_right (max C₁ C₂) 8
  refine ⟨σ, C, hσ_gt, by linarith, ?_⟩
  intro m n hn crossing first
  dsimp only
  intro A hA hfree hnear
  by_cases hm3 : m ≤ 3
  · exact low_crossing_bound hm3 (by linarith) hσ_le1 hC_ge8 hA
  · have hm4 : 4 ≤ m := by omega
    have hdvd : 2 ^ m ∣ n := ⟨r 3 n, crossing.symm⟩
    have hn16 : 16 ≤ n := by
      have h16_pow : 16 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm4
      exact le_trans h16_pow (Nat.le_of_dvd hn hdvd)
    obtain ⟨he_lo, he_hi⟩ := edge_card_bounds hn16
    have hy_pos : (0 : ℝ) < (1 : ℝ) / 2 ^ m := by positivity
    have hy_le1 : (1 : ℝ) / 2 ^ m ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity)
    by_cases hsum : ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ n * A.card
    · have hb1 := bound1 m n hm4 hn16 hdvd crossing first he_lo he_hi A hA hfree hnear hsum
      have hσ_le : σ ≤ σ₁ := le_trans (min_le_left _ 1) (min_le_left σ₁ σ₂)
      have hC_le : C₁ ≤ C := le_trans (le_max_left C₁ C₂) (le_max_left _ 8)
      have hrpow : ((1 : ℝ) / 2 ^ m) ^ σ₁ ≤ ((1 : ℝ) / 2 ^ m) ^ σ :=
        Real.rpow_le_rpow_of_exponent_ge hy_pos hy_le1 hσ_le
      calc (A.card : ℝ) ≤ C₁ * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ σ₁ := hb1
        _ ≤ C * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ σ₁ := by
          gcongr
        _ ≤ C * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ σ :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
    · have hb2 := bound2 m n hm4 hn16 hdvd crossing first he_lo he_hi A hA hfree hnear (lt_of_not_ge hsum)
      have hσ_le : σ ≤ σ₂ := le_trans (min_le_left _ 1) (min_le_right σ₁ σ₂)
      have hC_le : C₂ ≤ C := le_trans (le_max_right C₁ C₂) (le_max_left _ 8)
      have hrpow : ((1 : ℝ) / 2 ^ m) ^ σ₂ ≤ ((1 : ℝ) / 2 ^ m) ^ σ :=
        Real.rpow_le_rpow_of_exponent_ge hy_pos hy_le1 hσ_le
      calc (A.card : ℝ) ≤ C₂ * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ σ₂ := hb2
        _ ≤ C * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ σ₂ := by
          gcongr
        _ ≤ C * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ σ :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R4_H2_R1
