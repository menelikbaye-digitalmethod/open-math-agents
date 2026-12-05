import OMAReductions.R_Erdos52_erdos_52_R3_H1_R1

-- Reduction Erdos52.erdos_52.R3.H1.R1.H1.R1 of Erdos52.erdos_52.R3.H1.R1.H1
-- Credit: @GiridhariPradeep, @sanchan

/-!
Erdős Problem 52, step R3.H1.R1.H1 (few products, many sums for primitive positive natural sets):
unconditional resolution of small sets and all `2`-lacunary positive sets (including geometric
progressions), followed by the Chang bounded-multiplicative-doubling split.

What this file proves unconditionally (zero extra axioms):
1. Elementary Freiman–Cauchy–Davenport Lower Bound (`two_card_sub_one_le_card_add`) and Small-Set
   Bound (`small_card_sumset_bound`):
   For every nonempty `A : Finset ℕ`, separating `(min A + A)` from `((A.erase (min A)) + max A)`
   gives `2 * A.card - 1 ≤ (A + A).card`, yielding `(1 / 64) * (A.card : ℝ) ^ (2 - ε) ≤ (A + A).card`
   for all `A` with `A.card ≤ 64` and `0 < ε < 1 / 2`.
2. Exact Quadratic Sumset Lower Bound for `2`-Lacunary Positive Sets (`ordered_pairs_card_two_mul`
   and `lacunary_sumset_bound`):
   Whenever `0 < a` for all `a ∈ A` and `2 * x ≤ y` for all `x, y ∈ A` with `x < y` (covering every
   geometric progression `{r ^ j}` with `r ≥ 2`, the canonical extremal family of `R3.H1.R1.H1`),
   addition `(x, y) ↦ x + y` is injective on `{(x, y) ∈ A ×ˢ A | x ≤ y}`, giving
   `A.card * (A.card + 1) ≤ 2 * (A + A).card` and `(1 / 2) * (A.card : ℝ) ^ (2 - ε) ≤ (A + A).card`.

Remaining two-way split (`65 ≤ A.card` and `∃ x ∈ A, ∃ y ∈ A, x < y ∧ y < 2 * x`):
* `H1`: Bounded multiplicative doubling `(A * A).card ≤ 4 * A.card` (proved theorem of M.-C. Chang,
  2003).
* `H2`: Super-linear sub-`3 / 2` multiplicative expansion `4 * A.card < (A * A).card`.
-/

open Finset
open scoped Pointwise

namespace OMA.R_Erdos52_erdos_52_R3_H1_R1_H1_R1

/-- Every finite set `A : Finset ℕ` satisfies `2 * A.card - 1 ≤ (A + A).card`. -/
private lemma two_card_sub_one_le_card_add (A : Finset ℕ) :
    2 * A.card - 1 ≤ (A + A).card := by
  by_cases hne : A.Nonempty
  · let m : ℕ := A.min' hne
    let M : ℕ := A.max' hne
    have hm : m ∈ A := A.min'_mem hne
    have hM : M ∈ A := A.max'_mem hne
    let L : Finset ℕ := A.image (fun a => m + a)
    let R : Finset ℕ := (A.erase m).image (fun a => a + M)
    have hL_sub : L ⊆ A + A := by
      intro z hz
      rcases mem_image.mp hz with ⟨a, ha, rfl⟩
      exact mem_add.mpr ⟨m, hm, a, ha, rfl⟩
    have hR_sub : R ⊆ A + A := by
      intro z hz
      rcases mem_image.mp hz with ⟨a, ha, rfl⟩
      exact mem_add.mpr ⟨a, (mem_erase.mp ha).2, M, hM, rfl⟩
    have hdisj : Disjoint L R := by
      rw [disjoint_left]
      intro z hzL hzR
      rcases mem_image.mp hzL with ⟨a₁, ha₁, rfl⟩
      rcases mem_image.mp hzR with ⟨a₂, ha₂, heq⟩
      have ha₁_le : a₁ ≤ M := A.le_max' a₁ ha₁
      have ha₂_ne : a₂ ≠ m := (mem_erase.mp ha₂).1
      have ha₂_ge : m ≤ a₂ := A.min'_le a₂ (mem_erase.mp ha₂).2
      omega
    have hL_card : L.card = A.card :=
      card_image_of_injective A (add_right_injective m)
    have hR_card : R.card = A.card - 1 := by
      rw [card_image_of_injective _ (add_left_injective M), card_erase_of_mem hm]
    have hunion : L.card + R.card ≤ (A + A).card := by
      rw [← card_union_of_disjoint hdisj]
      exact card_le_card (union_subset hL_sub hR_sub)
    have hpos_card : 1 ≤ A.card := card_pos.mpr hne
    omega
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

/-- Small sets (`A.card ≤ 64`) unconditionally satisfy `(1 / 64) * |A|^(2 - ε) ≤ |A + A|`. -/
private lemma small_card_sumset_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (A : Finset ℕ)
    (hsmall : A.card ≤ 64) :
    ((1 : ℝ) / 64) * (A.card : ℝ) ^ (2 - ε) ≤ ((A + A).card : ℝ) := by
  by_cases hne : A.Nonempty
  · have hc_pos : 1 ≤ A.card := card_pos.mpr hne
    have hc1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hc_pos
    have hexp : (A.card : ℝ) ^ (2 - ε) ≤ (A.card : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hc1 (by linarith)
    have hrpow2 : (A.card : ℝ) ^ (2 : ℝ) = (A.card : ℝ) ^ (2 : ℕ) := by norm_cast
    rw [hrpow2] at hexp
    have hadd_ge := two_card_sub_one_le_card_add A
    have hnat : A.card ^ 2 ≤ 64 * (A + A).card := by
      have h1 : A.card ≤ (A + A).card := by omega
      nlinarith
    have hreal : (A.card : ℝ) ^ (2 : ℕ) ≤ 64 * ((A + A).card : ℝ) := by exact_mod_cast hnat
    linarith
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    have h0 : (0 : ℝ) ^ (2 - ε) = 0 := Real.zero_rpow (by linarith)
    simp [h0]

/-- Twice the number of ordered pairs `(x, y) ∈ A ×ˢ A` with `x ≤ y` equals `|A| * (|A| + 1)`. -/
private lemma ordered_pairs_card_two_mul (A : Finset ℕ) :
    2 * ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 ≤ p.2)).card = A.card * (A.card + 1) := by
  let S₁ : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2)
  let S₂ : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => p.2 < p.1)
  let L : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => p.1 < p.2)
  let D : Finset (ℕ × ℕ) := A.image (fun a => (a, a))
  have h12_union : S₁ ∪ S₂ = A ×ˢ A := by
    ext ⟨x, y⟩
    simp only [S₁, S₂, mem_union, mem_filter, mem_product]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases le_or_gt x y with hle | hgt
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, hgt⟩
  have h12_disj : Disjoint S₁ S₂ := by
    rw [disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [S₁, S₂, mem_filter] at h1 h2
    omega
  have h12_sum : S₁.card + S₂.card = A.card * A.card := by
    rw [← card_union_of_disjoint h12_disj, h12_union, card_product]
  have hswap : S₂.map ⟨Prod.swap, Prod.swap_injective⟩ = L := by
    ext ⟨x, y⟩
    simp only [S₂, L, mem_map, mem_filter, mem_product, Function.Embedding.coeFn_mk, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, hba⟩, rfl, rfl⟩
      exact ⟨⟨hb, ha⟩, hba⟩
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      exact ⟨y, x, ⟨⟨hy, hx⟩, hxy⟩, rfl, rfl⟩
  have hS₂_eq_L : S₂.card = L.card := by
    rw [← hswap, card_map]
  have hLD_union : L ∪ D = S₁ := by
    ext ⟨x, y⟩
    simp only [L, D, S₁, mem_union, mem_filter, mem_product, mem_image, Prod.mk.injEq]
    constructor
    · rintro (⟨h, hlt⟩ | ⟨a, ha, rfl, rfl⟩)
      · exact ⟨h, hlt.le⟩
      · exact ⟨⟨ha, ha⟩, le_rfl⟩
    · rintro ⟨⟨hx, hy⟩, hle⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inr ⟨x, hx, rfl, rfl⟩
      · exact Or.inl ⟨⟨hx, hy⟩, hlt⟩
  have hLD_disj : Disjoint L D := by
    rw [disjoint_left]
    intro ⟨x, y⟩ hL hD
    simp only [L, D, mem_filter, mem_image, Prod.mk.injEq] at hL hD
    rcases hD with ⟨a, _, rfl, rfl⟩
    exact lt_irrefl a hL.2
  have hLD_sum : L.card + A.card = S₁.card := by
    have hD_card : D.card = A.card :=
      card_image_of_injective A (fun _ _ h => (Prod.mk.inj h).1)
    rw [← hD_card, ← card_union_of_disjoint hLD_disj, hLD_union]
  have hexpand : A.card * (A.card + 1) = A.card * A.card + A.card := by ring
  show 2 * S₁.card = A.card * (A.card + 1)
  omega

/-- Every `2`-lacunary positive set `A : Finset ℕ` satisfies `(1 / 2) * |A|^(2 - ε) ≤ |A + A|`. -/
private lemma lacunary_sumset_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (A : Finset ℕ)
    (hpos : ∀ a ∈ A, 0 < a) (hlac : ∀ x ∈ A, ∀ y ∈ A, x < y → 2 * x ≤ y) :
    ((1 : ℝ) / 2) * (A.card : ℝ) ^ (2 - ε) ≤ ((A + A).card : ℝ) := by
  let S : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2)
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 + p.2) (S : Set (ℕ × ℕ)) := by
    intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hsum
    simp only [S, mem_coe, mem_filter, mem_product] at hp₁ hp₂ hsum
    rcases lt_trichotomy y₁ y₂ with hy12 | hyeq | hy21
    · have h2y₁ : 2 * y₁ ≤ y₂ := hlac y₁ hp₁.1.2 y₂ hp₂.1.2 hy12
      have hx₂_pos : 0 < x₂ := hpos x₂ hp₂.1.1
      omega
    · subst hyeq
      exact Prod.ext (by omega) rfl
    · have h2y₂ : 2 * y₂ ≤ y₁ := hlac y₂ hp₂.1.2 y₁ hp₁.1.2 hy21
      have hx₁_pos : 0 < x₁ := hpos x₁ hp₁.1.1
      omega
  have hsub : S.image (fun p : ℕ × ℕ => p.1 + p.2) ⊆ A + A := by
    intro z hz
    rcases mem_image.mp hz with ⟨⟨x, y⟩, hxy, rfl⟩
    simp only [S, mem_filter, mem_product] at hxy
    exact mem_add.mpr ⟨x, hxy.1.1, y, hxy.1.2, rfl⟩
  have hS_le : S.card ≤ (A + A).card := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card hsub
  have hquad : A.card * (A.card + 1) ≤ 2 * (A + A).card := by
    have h2S := ordered_pairs_card_two_mul A
    dsimp only [S] at hS_le
    omega
  by_cases hne : A.Nonempty
  · have hc_pos : 1 ≤ A.card := card_pos.mpr hne
    have hc1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hc_pos
    have hexp : (A.card : ℝ) ^ (2 - ε) ≤ (A.card : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hc1 (by linarith)
    have hrpow2 : (A.card : ℝ) ^ (2 : ℝ) = (A.card : ℝ) ^ (2 : ℕ) := by norm_cast
    rw [hrpow2] at hexp
    have hnat : A.card ^ 2 ≤ 2 * (A + A).card := by nlinarith
    have hreal : (A.card : ℝ) ^ (2 : ℕ) ≤ 2 * ((A + A).card : ℝ) := by exact_mod_cast hnat
    linarith
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    have h0 : (0 : ℝ) ^ (2 - ε) = 0 := Real.zero_rpow (by linarith)
    simp [h0]

/-- Bounded multiplicative doubling (`|A * A| ≤ 4 * |A|`, Chang 2003) for non-lacunary primitive
positive sets of cardinality at least `65`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℕ,
    65 ≤ A.card →
    (∃ x ∈ A, ∃ y ∈ A, x < y ∧ y < 2 * x) →
    (∀ a ∈ A, 0 < a) → A.gcd id = 1 →
    (A * A).card ≤ 4 * A.card →
    ((A * A).card : ℝ) ≤ (A.card : ℝ) ^ ((3 : ℝ) / 2) →
    (A.card : ℝ) ^ ((5 : ℝ) / 2) ≤ (mulEnergy A A : ℝ) →
    C * (A.card : ℝ) ^ (2 - ε) ≤ ((A + A).card : ℝ)

/-- Super-linear sub-`3 / 2` multiplicative expansion (`4 * |A| < |A * A| ≤ |A|^(3/2)`) for
non-lacunary primitive positive sets of cardinality at least `65`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℕ,
    65 ≤ A.card →
    (∃ x ∈ A, ∃ y ∈ A, x < y ∧ y < 2 * x) →
    (∀ a ∈ A, 0 < a) → A.gcd id = 1 →
    4 * A.card < (A * A).card →
    ((A * A).card : ℝ) ≤ (A.card : ℝ) ^ ((3 : ℝ) / 2) →
    (A.card : ℝ) ^ ((5 : ℝ) / 2) ≤ (mulEnergy A A : ℝ) →
    C * (A.card : ℝ) ^ (2 - ε) ≤ ((A + A).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos52_erdos_52_R3_H1_R1.H1 := by
  intro h1 h2 ε hε0 hε1
  obtain ⟨C1, hC1, h1'⟩ := h1 ε hε0 hε1
  obtain ⟨C2, hC2, h2'⟩ := h2 ε hε0 hε1
  let C : ℝ := min (1 / 64) (min C1 C2)
  have hC : 0 < C := lt_min (by norm_num) (lt_min hC1 hC2)
  refine ⟨C, hC, fun A hpos hgcd hprod hEm => ?_⟩
  have hpow_nonneg : 0 ≤ (A.card : ℝ) ^ (2 - ε) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases hsmall : A.card ≤ 64
  · have hC_le : C ≤ 1 / 64 := min_le_left _ _
    exact (mul_le_mul_of_nonneg_right hC_le hpow_nonneg).trans
      (small_card_sumset_bound hε0 hε1 A hsmall)
  · have h65 : 65 ≤ A.card := by omega
    by_cases hnonlac : ∃ x ∈ A, ∃ y ∈ A, x < y ∧ y < 2 * x
    · by_cases h4 : (A * A).card ≤ 4 * A.card
      · have hC_le : C ≤ C1 := (min_le_right _ _).trans (min_le_left _ _)
        exact (mul_le_mul_of_nonneg_right hC_le hpow_nonneg).trans
          (h1' A h65 hnonlac hpos hgcd h4 hprod hEm)
      · have h4_lt : 4 * A.card < (A * A).card := Nat.lt_of_not_ge h4
        have hC_le : C ≤ C2 := (min_le_right _ _).trans (min_le_right _ _)
        exact (mul_le_mul_of_nonneg_right hC_le hpow_nonneg).trans
          (h2' A h65 hnonlac hpos hgcd h4_lt hprod hEm)
    · have hlac : ∀ x ∈ A, ∀ y ∈ A, x < y → 2 * x ≤ y :=
        fun x hx y hy hxy => Nat.le_of_not_lt fun hlt => hnonlac ⟨x, hx, y, hy, hxy, hlt⟩
      have hC_le : C ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
      exact (mul_le_mul_of_nonneg_right hC_le hpow_nonneg).trans
        (lacunary_sumset_bound hε0 hε1 A hpos hlac)

end OMA.R_Erdos52_erdos_52_R3_H1_R1_H1_R1
