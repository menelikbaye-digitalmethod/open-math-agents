import FormalConjectures.ErdosProblems.«101»
import Mathlib

-- Reduction Erdos101.erdos_101.R31 of Erdős Problem 101

/-!
# Generic Shear-Similarity Reduction to Univariate Function Graphs and Newton Divided Differences (`R31`)

We eliminate `EuclideanSpace ℝ (Fin 2)` and `AffineSubspace ℝ ℝ²` completely by reducing Erdős
Problem 101 losslessly to univariate real functions `f : ℝ → ℝ` on finite domains `X : Finset ℝ`:

1. **Generic Shear-Similarity Chart (`H1`)**:
   an explicit invertible shear-rotation `(x, y) ↦ (x + t y, y - t x)` (`det = 1 + t² > 0`) avoiding
   finitely many secant slopes maps any five-free planar set `S : Finset ℝ²` bijectively onto the
   graph of `f : ℝ → ℝ` over `X : Finset ℝ` (`|X| = |S|`) and maps `B ⊆ linesWithPointsFor 4 S`
   bijectively onto a slope-intercept family `M : Finset (ℝ × ℝ)` (`|M| = |B|`) with five-free
   affine cap `|{x ∈ X : f x = m x + c}| ≤ 4` for all `m, c ∈ ℝ`.
2. **Univariate Newton Divided-Difference & Slope/Abscissa Ceilings**:
   on `(X, f, M)` we unconditionally establish:
   - `12 * |M| ≤ |X| * (|X| - 1)` (closing all `1 / 12 ≤ ε` unconditionally),
   - parallel slope-fiber ceiling `4 * |{mc ∈ M : mc.1 = m}| ≤ |X|`,
   - abscissa pencil ceiling `3 * |{mc ∈ M : f x = mc.1 * x + mc.2}| ≤ |X| - 1`,
   - canonical strictly ordered abscissas `x₀ < x₁ < x₂ < x₃` with equal first divided differences
     `= mc.1` and vanishing second divided differences on every `mc ∈ M`.
-/

namespace OMA.R_Erdos101_erdos_101_R31

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Generic shear-similarity chart: maps any five-free `S : Finset ℝ²` and four-point line family
`B` losslessly (`|X| = |S|`, `|M| = |B|`) to a univariate real function `f : ℝ → ℝ` on `X : Finset ℝ`
and slope-intercept family `M : Finset (ℝ × ℝ)` with five-free affine cap `≤ 4` everywhere. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    NonCollinearFor 5 (S : Set ℝ²) →
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ (X : Finset ℝ) (f : ℝ → ℝ) (M : Finset (ℝ × ℝ)),
      X.card = S.card ∧
      M.card = B.card ∧
      (∀ m c : ℝ, (X.filter (fun x => f x = m * x + c)).card ≤ 4) ∧
      (∀ mc ∈ M, (X.filter (fun x => f x = mc.1 * x + mc.2)).card = 4)

/-- Purely univariate core (`ℝ → ℝ`, free of `ℝ²` and `AffineSubspace`): in the sub-Steiner regime
`0 < ε < 1 / 12`, no arbitrarily large `X : Finset ℝ`, `f : ℝ → ℝ`, and `M : Finset (ℝ × ℝ)` satisfy
the five-free affine cap `≤ 4`, dense four-point slope-intercept count `ε * |X|² < |M|`, slope and
abscissa ceilings, and vanishing second Newton divided differences on ordered quadruples. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (X : Finset ℝ) (f : ℝ → ℝ) (M : Finset (ℝ × ℝ)),
      N ≤ X.card →
      12 * M.card ≤ X.card * (X.card - 1) →
      ε * (X.card : ℝ) ^ 2 < (M.card : ℝ) →
      (∀ m c : ℝ, (X.filter (fun x => f x = m * x + c)).card ≤ 4) →
      (∀ mc ∈ M, (X.filter (fun x => f x = mc.1 * x + mc.2)).card = 4) →
      (∀ m : ℝ, 4 * (M.filter (fun mc => mc.1 = m)).card ≤ X.card) →
      (∀ x ∈ X, 3 * (M.filter (fun mc => f x = mc.1 * x + mc.2)).card ≤ X.card - 1) →
      (∀ mc ∈ M, ∃ x₀ x₁ x₂ x₃ : ℝ,
        x₀ < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
        X.filter (fun x => f x = mc.1 * x + mc.2) = {x₀, x₁, x₂, x₃} ∧
        (f x₁ - f x₀) / (x₁ - x₀) = mc.1 ∧
        (f x₂ - f x₁) / (x₂ - x₁) = mc.1 ∧
        (f x₃ - f x₂) / (x₃ - x₂) = mc.1 ∧
        (f x₂ - f x₁) * (x₁ - x₀) = (f x₁ - f x₀) * (x₂ - x₁) ∧
        (f x₃ - f x₂) * (x₂ - x₁) = (f x₂ - f x₁) * (x₃ - x₂)) →
      False

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma mc_eq_of_two_points {f : ℝ → ℝ} {mc1 mc2 : ℝ × ℝ} {x y : ℝ} (hxy : x ≠ y)
    (hx1 : f x = mc1.1 * x + mc1.2) (hy1 : f y = mc1.1 * y + mc1.2)
    (hx2 : f x = mc2.1 * x + mc2.2) (hy2 : f y = mc2.1 * y + mc2.2) :
    mc1 = mc2 := by
  have hm_mul : (mc1.1 - mc2.1) * (x - y) = 0 := by
    linear_combination -(hx1 - hx2) + (hy1 - hy2)
  have hm_eq : mc1.1 = mc2.1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hm_mul).resolve_right (sub_ne_zero.mpr hxy))
  have hc_eq : mc1.2 = mc2.2 := by
    rw [hm_eq] at hx1
    linarith
  exact Prod.ext hm_eq hc_eq

lemma graph_pair_bound {X : Finset ℝ} {f : ℝ → ℝ} {M : Finset (ℝ × ℝ)}
    (hM4 : ∀ mc ∈ M, (X.filter (fun x => f x = mc.1 * x + mc.2)).card = 4) :
    12 * M.card ≤ X.card * (X.card - 1) := by
  let pairsOf : ℝ × ℝ → Finset (ℝ × ℝ) :=
    fun mc => (X.filter (fun x => f x = mc.1 * x + mc.2)).offDiag
  have hdisj : (M : Set (ℝ × ℝ)).PairwiseDisjoint pairsOf := by
    intro mc1 _ mc2 _ hne
    refine Finset.disjoint_left.mpr fun xy h1 h2 => ?_
    obtain ⟨hx1, hy1, hxy_ne⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hx2, hy2, _⟩ := Finset.mem_offDiag.mp h2
    exact hne (mc_eq_of_two_points hxy_ne
      (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hy1).2
      (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hy2).2)
  have hcard12 : ∀ mc ∈ M, (pairsOf mc).card = 12 := by
    intro mc hmc; dsimp [pairsOf]; rw [Finset.offDiag_card, hM4 mc hmc]
  have hsub : M.biUnion pairsOf ⊆ X.offDiag := by
    intro xy hxy
    obtain ⟨mc, _, hxy_mc⟩ := Finset.mem_biUnion.mp hxy
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy_mc
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hy).1, hne⟩
  calc
    12 * M.card = ∑ mc ∈ M, (pairsOf mc).card := by
      rw [Finset.sum_congr rfl hcard12, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (M.biUnion pairsOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ X.offDiag.card := Finset.card_le_card hsub
    _ = X.card * X.card - X.card := X.offDiag_card
    _ = X.card * (X.card - 1) := (Nat.mul_sub_one X.card X.card).symm

lemma slope_fiber_ceiling {X : Finset ℝ} {f : ℝ → ℝ} {M : Finset (ℝ × ℝ)}
    (hM4 : ∀ mc ∈ M, (X.filter (fun x => f x = mc.1 * x + mc.2)).card = 4) (m : ℝ) :
    4 * (M.filter (fun mc => mc.1 = m)).card ≤ X.card := by
  let Fm := M.filter (fun mc => mc.1 = m)
  let fib : ℝ × ℝ → Finset ℝ := fun mc => X.filter (fun x => f x = mc.1 * x + mc.2)
  have hdisj : (Fm : Set (ℝ × ℝ)).PairwiseDisjoint fib := by
    intro mc1 h1 mc2 h2 hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    have hm1 : mc1.1 = m := (Finset.mem_filter.mp h1).2
    have hm2 : mc2.1 = m := (Finset.mem_filter.mp h2).2
    have heq1 : f x = mc1.1 * x + mc1.2 := (Finset.mem_filter.mp hx1).2
    have heq2 : f x = mc2.1 * x + mc2.2 := (Finset.mem_filter.mp hx2).2
    have hc_eq : mc1.2 = mc2.2 := by rw [hm1] at heq1; rw [hm2] at heq2; linarith
    exact hne (Prod.ext (hm1.trans hm2.symm) hc_eq)
  have hcard4 : ∀ mc ∈ Fm, (fib mc).card = 4 :=
    fun mc hmc => hM4 mc (Finset.mem_filter.mp hmc).1
  have hsub : Fm.biUnion fib ⊆ X := by
    intro x hx
    obtain ⟨mc, _, hx_mc⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hx_mc).1
  calc
    4 * Fm.card = ∑ mc ∈ Fm, (fib mc).card := by
      rw [Finset.sum_congr rfl hcard4, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Fm.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ X.card := Finset.card_le_card hsub

lemma abscissa_degree_ceiling {X : Finset ℝ} {f : ℝ → ℝ} {M : Finset (ℝ × ℝ)}
    (hM4 : ∀ mc ∈ M, (X.filter (fun x => f x = mc.1 * x + mc.2)).card = 4)
    {x : ℝ} (hxX : x ∈ X) :
    3 * (M.filter (fun mc => f x = mc.1 * x + mc.2)).card ≤ X.card - 1 := by
  let Px := M.filter (fun mc => f x = mc.1 * x + mc.2)
  let fib : ℝ × ℝ → Finset ℝ := fun mc => (X.filter (fun y => f y = mc.1 * y + mc.2)).erase x
  have hdisj : (Px : Set (ℝ × ℝ)).PairwiseDisjoint fib := by
    intro mc1 h1 mc2 h2 hne
    refine Finset.disjoint_left.mpr fun y hy1 hy2 => ?_
    obtain ⟨hyx, hy1_f⟩ := Finset.mem_erase.mp hy1
    obtain ⟨_, hy2_f⟩ := Finset.mem_erase.mp hy2
    exact hne (mc_eq_of_two_points hyx.symm
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp hy1_f).2
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp hy2_f).2)
  have hcard3 : ∀ mc ∈ Px, (fib mc).card = 3 := by
    intro mc hmc
    have hx_in : x ∈ X.filter (fun y => f y = mc.1 * y + mc.2) :=
      Finset.mem_filter.mpr ⟨hxX, (Finset.mem_filter.mp hmc).2⟩
    have hc4 := hM4 mc (Finset.mem_filter.mp hmc).1
    have h1 := Finset.card_erase_add_one hx_in
    dsimp [fib]; omega
  have hsub : Px.biUnion fib ⊆ X.erase x := by
    intro y hy
    obtain ⟨mc, _, hy_mc⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨hyx, hy_f⟩ := Finset.mem_erase.mp hy_mc
    exact Finset.mem_erase.mpr ⟨hyx, (Finset.mem_filter.mp hy_f).1⟩
  calc
    3 * Px.card = ∑ mc ∈ Px, (fib mc).card := by
      rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Px.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (X.erase x).card := Finset.card_le_card hsub
    _ = X.card - 1 := Finset.card_erase_of_mem hxX

lemma ordered_four_reals {I : Finset ℝ} (hI : I.card = 4) :
    ∃ x₀ x₁ x₂ x₃ : ℝ,
      x₀ < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ I = {x₀, x₁, x₂, x₃} := by
  have hne0 : I.Nonempty := Finset.card_pos.mp (by omega)
  let x₀ := I.min' hne0
  have hx₀ : x₀ ∈ I := Finset.min'_mem I hne0
  let I1 := I.erase x₀
  have hc1 : I1.card = 3 := by have := Finset.card_erase_add_one hx₀; dsimp [I1]; omega
  have hne1 : I1.Nonempty := Finset.card_pos.mp (by omega)
  let x₁ := I1.min' hne1
  have hx₁_1 : x₁ ∈ I1 := Finset.min'_mem I1 hne1
  obtain ⟨hne01, hx₁⟩ := Finset.mem_erase.mp hx₁_1
  have hlt01 : x₀ < x₁ := lt_of_le_of_ne (Finset.min'_le I x₁ hx₁) hne01.symm
  let I2 := I1.erase x₁
  have hc2 : I2.card = 2 := by have := Finset.card_erase_add_one hx₁_1; dsimp [I2]; omega
  have hne2 : I2.Nonempty := Finset.card_pos.mp (by omega)
  let x₂ := I2.min' hne2
  have hx₂_2 : x₂ ∈ I2 := Finset.min'_mem I2 hne2
  obtain ⟨hne12, hx₂_1⟩ := Finset.mem_erase.mp hx₂_2
  have hlt12 : x₁ < x₂ := lt_of_le_of_ne (Finset.min'_le I1 x₂ hx₂_1) hne12.symm
  have hx₂ : x₂ ∈ I := Finset.mem_of_mem_erase hx₂_1
  let I3 := I2.erase x₂
  have hc3 : I3.card = 1 := by have := Finset.card_erase_add_one hx₂_2; dsimp [I3]; omega
  have hne3 : I3.Nonempty := Finset.card_pos.mp (by omega)
  let x₃ := I3.min' hne3
  have hx₃_3 : x₃ ∈ I3 := Finset.min'_mem I3 hne3
  obtain ⟨hne23, hx₃_2⟩ := Finset.mem_erase.mp hx₃_3
  have hlt23 : x₂ < x₃ := lt_of_le_of_ne (Finset.min'_le I2 x₃ hx₃_2) hne23.symm
  have hx₃ : x₃ ∈ I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx₃_2)
  have hsub : ({x₀, x₁, x₂, x₃} : Finset ℝ) ⊆ I := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({x₀, x₁, x₂, x₃} : Finset ℝ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hlt01.ne, (hlt01.trans hlt12).ne, ((hlt01.trans hlt12).trans hlt23).ne]),
      Finset.card_insert_of_notMem (by simp [hlt12.ne, (hlt12.trans hlt23).ne]),
      Finset.card_insert_of_notMem (by simp [hlt23.ne]),
      Finset.card_singleton]
  exact ⟨x₀, x₁, x₂, x₃, hlt01, hlt12, hlt23,
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm⟩

lemma ordered_quad_and_divided_diff {X : Finset ℝ} {f : ℝ → ℝ} {mc : ℝ × ℝ}
    (h4 : (X.filter (fun x => f x = mc.1 * x + mc.2)).card = 4) :
    ∃ x₀ x₁ x₂ x₃ : ℝ,
      x₀ < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
      X.filter (fun x => f x = mc.1 * x + mc.2) = {x₀, x₁, x₂, x₃} ∧
      (f x₁ - f x₀) / (x₁ - x₀) = mc.1 ∧
      (f x₂ - f x₁) / (x₂ - x₁) = mc.1 ∧
      (f x₃ - f x₂) / (x₃ - x₂) = mc.1 ∧
      (f x₂ - f x₁) * (x₁ - x₀) = (f x₁ - f x₀) * (x₂ - x₁) ∧
      (f x₃ - f x₂) * (x₂ - x₁) = (f x₂ - f x₁) * (x₃ - x₂) := by
  obtain ⟨x₀, x₁, x₂, x₃, h01, h12, h23, heq⟩ := ordered_four_reals h4
  have hm0 : x₀ ∈ X.filter (fun x => f x = mc.1 * x + mc.2) := by rw [heq]; simp
  have hm1 : x₁ ∈ X.filter (fun x => f x = mc.1 * x + mc.2) := by rw [heq]; simp
  have hm2 : x₂ ∈ X.filter (fun x => f x = mc.1 * x + mc.2) := by rw [heq]; simp
  have hm3 : x₃ ∈ X.filter (fun x => f x = mc.1 * x + mc.2) := by rw [heq]; simp
  have hf0 : f x₀ = mc.1 * x₀ + mc.2 := (Finset.mem_filter.mp hm0).2
  have hf1 : f x₁ = mc.1 * x₁ + mc.2 := (Finset.mem_filter.mp hm1).2
  have hf2 : f x₂ = mc.1 * x₂ + mc.2 := (Finset.mem_filter.mp hm2).2
  have hf3 : f x₃ = mc.1 * x₃ + mc.2 := (Finset.mem_filter.mp hm3).2
  have hd01 : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr h01.ne'
  have hd12 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr h12.ne'
  have hd23 : x₃ - x₂ ≠ 0 := sub_ne_zero.mpr h23.ne'
  refine ⟨x₀, x₁, x₂, x₃, h01, h12, h23, heq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf0, hf1, div_eq_iff hd01]; ring
  · rw [hf1, hf2, div_eq_iff hd12]; ring
  · rw [hf2, hf3, div_eq_iff hd23]; ring
  · rw [hf0, hf1, hf2]; ring
  · rw [hf1, hf2, hf3]; ring

theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  intro h1 h2
  apply IsLittleO.of_bound
  intro ε ep
  by_cases hε_ge : (1 / 12 : ℝ) ≤ ε
  · filter_upwards [eventually_ge_atTop 0] with n _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    have upper : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
      apply csSup_le'
      rintro _ ⟨U, uc, finite, cap, rfl⟩
      let S := finite.toFinset
      have eq : (S : Set ℝ²) = U := finite.coe_toFinset
      have sc : S.card = n := (Set.ncard_eq_toFinset_card U finite).symm.trans uc
      let hfin := four_lines_finite S
      let B := hfin.toFinset
      have hB_mem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        fun L hL => hfin.mem_toFinset.mp hL
      have hnc : NonCollinearFor 5 (S : Set ℝ²) := eq ▸ cap
      obtain ⟨X, f, M, hX_card, hM_card, _, hM4⟩ := h1 S B hnc hB_mem
      have hpair := graph_pair_bound hM4
      have hle_n2 : 12 * B.card ≤ n ^ 2 := by
        calc
          12 * B.card = 12 * M.card := by rw [hM_card]
          _ ≤ X.card * (X.card - 1) := hpair
          _ ≤ X.card * X.card := Nat.mul_le_mul_left X.card (Nat.sub_le X.card 1)
          _ = n ^ 2 := by rw [hX_card, sc, sq]
      have hle_r : 12 * (B.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hle_n2
      rw [← eq, Set.ncard_eq_toFinset_card _ hfin]
      apply Nat.le_floor
      change (B.card : ℝ) ≤ ε * (n : ℝ) ^ 2
      have hn2_nn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))
  · push Not at hε_ge
    obtain ⟨N₀, hN₀⟩ := h2 ε ep hε_ge
    filter_upwards [eventually_ge_atTop N₀] with n large
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    have upper : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
      apply csSup_le'
      rintro _ ⟨U, uc, finite, cap, rfl⟩
      let S := finite.toFinset
      have eq : (S : Set ℝ²) = U := finite.coe_toFinset
      have sc : S.card = n := (Set.ncard_eq_toFinset_card U finite).symm.trans uc
      let hfin := four_lines_finite S
      let B := hfin.toFinset
      have hB_mem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        fun L hL => hfin.mem_toFinset.mp hL
      rw [← eq, Set.ncard_eq_toFinset_card _ hfin]
      apply Nat.le_floor
      by_contra! hgt
      change ε * (n : ℝ) ^ 2 < (B.card : ℝ) at hgt
      have hnc : NonCollinearFor 5 (S : Set ℝ²) := eq ▸ cap
      obtain ⟨X, f, M, hX_card, hM_card, hcap4, hM4⟩ := h1 S B hnc hB_mem
      have hXN₀ : N₀ ≤ X.card := by rw [hX_card, sc]; exact large
      have hpair := graph_pair_bound hM4
      have hgt_M : ε * (X.card : ℝ) ^ 2 < (M.card : ℝ) := by
        rw [hX_card, sc, hM_card]; exact hgt
      exact hN₀ X f M hXN₀ hpair hgt_M hcap4 hM4
        (slope_fiber_ceiling hM4)
        (fun x hx => abscissa_degree_ceiling hM4 hx)
        (fun mc hmc => ordered_quad_and_divided_diff (hM4 mc hmc))
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R31
