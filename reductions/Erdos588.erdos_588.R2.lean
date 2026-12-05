import FormalConjectures.ErdosProblems.«588»

-- Reduction Erdos588.erdos_588.R2 of Erdős Problem 588
-- Credit: @Oceanswave

/-!
# Projective `ℝ³` Central-Plane Lifting and Iterative Peeling Reduction of Erdős Problem 588

Reduces Erdős Problem 588 (`f_k(n) = o(n^2)` for all `k ≥ 4`) into three components:
1. `H1`: Homogeneous projective lift `p ↦ (p 0, p 1, 1)` sends any `(k + 1)`-free planar point set
   `S` to pairwise linearly independent `V, W ⊆ Fin 3 → ℝ` with `(linesWithPointsFor k S).ncard ≤ |W|`,
   exact `k`-point central planes, `(k + 1)`-plane-freeness, exact star cap `(k - 1) * deg_W(v) ≤ |V| - 1`,
   and pair packing `k * (k - 1) * |W| ≤ |V| * (|V| - 1)`.
2. `H2`: Iterative low-degree peeling extracts a linear-sized minimum-degree `k`-regular core `(V', W')`.
3. `H3`: Sparsity of `(k + 1)`-plane-free, minimum-degree `k`-regular central-plane arrangements in `ℝ³`.
-/

namespace OMA.R_Erdos588_erdos_588_R2

open EuclideanGeometry Filter Asymptotics
open scoped Classical

/-- Homogeneous projective lift of `(k + 1)`-free planar configurations into `ℝ³` central-plane
arrangements with exact `k`-point planes, star degree cap, and pair packing. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ S : Finset ℝ², NonCollinearFor (k + 1) (S : Set ℝ²) →
    ∃ V W : Finset (Fin 3 → ℝ),
      V.card = S.card ∧
      (∀ v ∈ V, v ≠ 0) ∧
      (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) ∧
      (∀ w : Fin 3 → ℝ, w ≠ 0 →
        (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ k) ∧
      (∀ w ∈ W, w ≠ 0 ∧
        (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = k) ∧
      (∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2) ∧
      (∀ v ∈ V, (k - 1) * (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ V.card - 1) ∧
      k * (k - 1) * W.card ≤ V.card * (V.card - 1) ∧
      (linesWithPointsFor k (S : Set ℝ²)).ncard ≤ W.card

/-- Iterative low-degree peeling for dense `k`-regular central-plane arrangements in `ℝ³`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ V W : Finset (Fin 3 → ℝ), N ≤ V.card →
      (∀ v ∈ V, (k - 1) * (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ V.card - 1) →
      (∀ w ∈ W, (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = k) →
      ε * (V.card : ℝ) ^ 2 < (W.card : ℝ) →
      ∃ V' W' : Finset (Fin 3 → ℝ), V' ⊆ V ∧ W' ⊆ W ∧
        η * (V.card : ℝ) ≤ (V'.card : ℝ) ∧
        η * (V'.card : ℝ) ^ 2 < (W'.card : ℝ) ∧
        (∀ w ∈ W', (V'.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = k) ∧
        (∀ v ∈ V', η * (V'.card : ℝ) ≤
          (W'.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card)

/-- Sparsity of `(k + 1)`-plane-free, minimum-degree `k`-regular central-plane arrangements in `ℝ³`. -/
def H3 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ V W : Finset (Fin 3 → ℝ), N ≤ V.card →
      (∀ v ∈ V, v ≠ 0) →
      (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
      (∀ w : Fin 3 → ℝ, w ≠ 0 →
        (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ k) →
      (∀ w ∈ W, w ≠ 0 ∧
        (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = k) →
      (∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2) →
      (∀ v ∈ V, η * (V.card : ℝ) ≤
        (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card) →
      (W.card : ℝ) ≤ η * (V.card : ℝ) ^ 2

theorem main : H1 → H2 → H3 → type_of% @Erdos588.erdos_588 := by
  intro h1 h2 h3 k hk
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨η, hη, N1, hpeel⟩ := h2 k hk ε hε
  obtain ⟨N2, hsparse⟩ := h3 k hk η hη
  let N0 : ℕ := max N1 (⌈(N2 : ℝ) / η⌉₊ + 1)
  filter_upwards [eventually_ge_atTop N0] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hmax : Erdos588.numLinesWithPointsMax k n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
    apply csSup_le'
    rintro b ⟨S, hcard, hfin, hS, rfl⟩
    let T := hfin.toFinset
    have he : (T : Set ℝ²) = S := hfin.coe_toFinset
    have hTcard : T.card = n := (Set.ncard_eq_toFinset_card S hfin).symm.trans hcard
    apply Nat.le_floor
    obtain ⟨V, W, hVcard, hV0, hVind, hlek, hWk, hWind, hstar, _, hlines_le⟩ :=
      h1 k hk T (he ▸ hS)
    have hcast : ((linesWithPointsFor k S).ncard : ℝ) ≤ (W.card : ℝ) := by
      rw [← he]; exact_mod_cast hlines_le
    suffices hWle : (W.card : ℝ) ≤ ε * (n : ℝ) ^ 2 from hcast.trans hWle
    by_contra hgt
    push Not at hgt
    have hVN1 : N1 ≤ V.card := by rw [hVcard, hTcard]; exact (le_max_left _ _).trans hn
    have hWgt : ε * (V.card : ℝ) ^ 2 < (W.card : ℝ) := by rw [hVcard, hTcard]; exact hgt
    obtain ⟨V', W', hV'V, hW'W, hV'ge, hW'gt, hW'k, hmindeg⟩ :=
      hpeel V W hVN1 hstar (fun w hw => (hWk w hw).2) hWgt
    have hV'N2 : N2 ≤ V'.card := by
      have hceil : ⌈(N2 : ℝ) / η⌉₊ ≤ V.card := by
        rw [hVcard, hTcard]
        have := (le_max_right N1 (⌈(N2 : ℝ) / η⌉₊ + 1)).trans hn
        omega
      have h1' : (N2 : ℝ) / η ≤ (V.card : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
      have hmul : (N2 : ℝ) ≤ η * (V.card : ℝ) := by
        have h := mul_le_mul_of_nonneg_left h1' hη.le
        have heq : η * ((N2 : ℝ) / η) = (N2 : ℝ) := by field_simp [hη.ne']
        linarith
      exact_mod_cast hmul.trans hV'ge
    have hle := hsparse V' W' hV'N2
      (fun v hv => hV0 v (hV'V hv))
      (fun u hu v hv => hVind u (hV'V hu) v (hV'V hv))
      (fun w hw0 => (Finset.card_le_card (Finset.filter_subset_filter _ hV'V)).trans (hlek w hw0))
      (fun w hw => ⟨(hWk w (hW'W hw)).1, hW'k w hw⟩)
      (fun w1 hw1 w2 hw2 => hWind w1 (hW'W hw1) w2 (hW'W hw2))
      hmindeg
    linarith
  exact (Nat.cast_le.mpr hmax).trans (Nat.floor_le (mul_nonneg hε.le (sq_nonneg _)))

end OMA.R_Erdos588_erdos_588_R2
