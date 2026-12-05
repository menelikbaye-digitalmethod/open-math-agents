import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R2
import Mathlib

/-!
# Axis/Diagonal Excision, 3-Slot Pinch, Menelaus & Coordinate Elimination (`R2.H1.R3.H2.R1.H2.R2.H3.R1`)

Previously we needed bounded triangle-ratio extraction `a x z * d x y / b y z ∈ K` (`K : Finset ℝˣ`)
on an uncolored, un-regularized barycentric triple system `T₁` at arbitrary positive density `0 < η₀`,
assuming only non-verticality `(e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0` and carrying three existential unit
tables `a, b, d : S → S → ℝˣ`.

This file proves unconditionally in Lean:
1. Unconditional discharge of the high-density regime `η₀ ≥ 1 / 12` from the line-injective image
   `A` and the pair-packing bound `12 * A.card ≤ S.card * S.card - S.card < S.card ^ 2`.
2. Line-injective horizontal and unit-slope excision (`horiz_triples_le_card`, `diag_triples_le_card`):
   at most `S.card` triples in `T₁` are horizontal (`e.1 1 = e.2.1 1`) and at most `S.card` have
   unit slope (`e.1 0 - e.1 1 = e.2.1 0 - e.2.1 1`), yielding a dense subsystem `T₂ ⊆ T₁` of size
   `≥ (η₀ / 2) * S.card ^ 2` where all three projections (`x₀`, `x₁`, `x₀ - x₁`) are non-degenerate.
3. Simultaneous three-slot upper degree cap (`three_slot_degree_cap`): using point-line degree
   `3 * deg_A(p) ≤ S.card - 1` and line-injectivity, every vertex `x : S` has multiplicity at most
   `(S.card - 1) / 3` in each of the three slots (`f.1 = x`, `f.2.1 = x`, `f.2.2 = x`).
4. Exact 1D barycentric coordinate elimination (`a, b, d` expressed purely in first coordinates),
   collinear-triangle rigidity (`a x z * d x y / b y z = 1`), and the full planar Menelaus theorem
   (`a x z * d x y / b y z = -1` whenever `{p, q, r}` are collinear).

It now suffices to prove:
- `H1`: 3-partite rainbow coloring and simultaneous `(η₁ / 54)` three-slot minimum-degree core
  extraction on `S × S × S`.
- `H2`: Boundedness of explicit first-coordinate cross-ratios strictly on doubly non-collinear
  configurations (`¬ Collinear ℝ {x, y, z}` and `¬ Collinear ℝ {p, q, r}`) in a 3-colored,
  two-sided degree-pinched (`μ * |S| ≤ deg ≤ (|S| - 1) / 3`), three-direction non-degenerate core
  at `0 < μ < 1 / 1296`.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R2_H3_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped Classical BigOperators

/-- Three-partite rainbow coloring and simultaneous three-coordinate minimum-degree core extraction
for pairwise-distinct triples in `S × S × S`. -/
def H1 : Prop :=
  ∀ η₁ : ℝ, 0 < η₁ → ∀ (S : Finset ℝ²) (F : Finset (S × S × S)),
    η₁ * (S.card : ℝ) ^ 2 ≤ (F.card : ℝ) →
    (∀ e ∈ F, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2) →
    ∃ U ⊆ F, (η₁ / 54) * (S.card : ℝ) ^ 2 ≤ (U.card : ℝ) ∧
      (∃ c : S → Fin 3, ∀ e ∈ U, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
      (∀ e ∈ U,
        (η₁ / 54) * (S.card : ℝ) ≤ ((U.filter (fun f => f.1 = e.1)).card : ℝ) ∧
        (η₁ / 54) * (S.card : ℝ) ≤ ((U.filter (fun f => f.2.1 = e.2.1)).card : ℝ) ∧
        (η₁ / 54) * (S.card : ℝ) ≤ ((U.filter (fun f => f.2.2 = e.2.2)).card : ℝ))

/-- Pure first-coordinate cross-ratio boundedness restricted strictly to doubly non-collinear
six-point configurations on a 3-colored, two-sided degree-pinched, three-direction non-degenerate
core at `0 < μ < 1 / 1296`. -/
def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ → μ < 1 / 1296 → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ U : Finset (S × S × S), ExplicitDisjoint U → μ * (S.card : ℝ) ^ 2 ≤ (U.card : ℝ) →
  (U : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
  (∀ e ∈ U, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
    line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
    (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
    (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1) →
  (∃ c : S → Fin 3, ∀ e ∈ U, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
  (∀ e ∈ U,
    μ * (S.card : ℝ) ≤ ((U.filter (fun f => f.1 = e.1)).card : ℝ) ∧
    μ * (S.card : ℝ) ≤ ((U.filter (fun f => f.2.1 = e.2.1)).card : ℝ) ∧
    μ * (S.card : ℝ) ≤ ((U.filter (fun f => f.2.2 = e.2.2)).card : ℝ)) →
  (∀ x : S,
    3 * (U.filter (fun f => f.1 = x)).card ≤ S.card - 1 ∧
    3 * (U.filter (fun f => f.2.1 = x)).card ≤ S.card - 1 ∧
    3 * (U.filter (fun f => f.2.2 = x)).card ≤ S.card - 1) →
  ∃ T : Finset (S × S × S), T ⊆ U ∧ η * (S.card : ℝ) ^ 2 ≤ (T.card : ℝ) ∧
    ∃ K : Finset ℝ, K.card ≤ k ∧ ∀ x y z p q r : S,
      (x, y, p) ∈ T → (x, q, z) ∈ T → (r, y, z) ∈ T →
      ¬ Collinear ℝ ({(x : ℝ²), (y : ℝ²), (z : ℝ²)} : Set ℝ²) →
      ¬ Collinear ℝ ({(p : ℝ²), (q : ℝ²), (r : ℝ²)} : Set ℝ²) →
      (((q : ℝ²) 0 - (z : ℝ²) 0) / ((q : ℝ²) 0 - (x : ℝ²) 0)) *
        (((p : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (p : ℝ²) 0)) /
        (((z : ℝ²) 0 - (r : ℝ²) 0) / ((y : ℝ²) 0 - (r : ℝ²) 0)) ∈ K

lemma r2_ext {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma mem_line_of_barycentric {x y z : ℝ²} {a b : ℝ}
    (hab : a + b = 1) (hxyz : a • x + b • y = z) :
    z ∈ line[ℝ, x, y] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨b, ?_⟩
  rw [AffineMap.lineMap_apply_module']
  have ha : a = 1 - b := by linarith
  apply r2_ext
  · have h0 := congrArg (fun p : ℝ² => p 0) hxyz
    change a * x 0 + b * y 0 = z 0 at h0
    change b * (y 0 - x 0) + x 0 = z 0
    rw [ha] at h0; linarith
  · have h1 := congrArg (fun p : ℝ² => p 1) hxyz
    change a * x 1 + b * y 1 = z 1 at h1
    change b * (y 1 - x 1) + x 1 = z 1
    rw [ha] at h1; linarith

lemma det_zero_of_collinear_triple {p q r : ℝ²}
    (hcol : Collinear ℝ ({p, q, r} : Set ℝ²)) :
    (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, v, hv⟩ := hcol
  obtain ⟨tp, htp⟩ := hv p (by simp)
  obtain ⟨tq, htq⟩ := hv q (by simp)
  obtain ⟨tr, htr⟩ := hv r (by simp)
  have hp0 : p 0 = tp * v 0 + p₀ 0 := congrArg (fun u : ℝ² => u 0) htp
  have hp1 : p 1 = tp * v 1 + p₀ 1 := congrArg (fun u : ℝ² => u 1) htp
  have hq0 : q 0 = tq * v 0 + p₀ 0 := congrArg (fun u : ℝ² => u 0) htq
  have hq1 : q 1 = tq * v 1 + p₀ 1 := congrArg (fun u : ℝ² => u 1) htq
  have hr0 : r 0 = tr * v 0 + p₀ 0 := congrArg (fun u : ℝ² => u 0) htr
  have hr1 : r 1 = tr * v 1 + p₀ 1 := congrArg (fun u : ℝ² => u 1) htr
  rw [hp0, hp1, hq0, hq1, hr0, hr1]
  ring

lemma mem_line_of_det_zero_nonvert {x y z : ℝ²} (hxy0 : x 0 ≠ y 0)
    (hdet : (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0) = 0) :
    z ∈ line[ℝ, x, y] := by
  have hdx : y 0 - x 0 ≠ 0 := sub_ne_zero.mpr hxy0.symm
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨(z 0 - x 0) / (y 0 - x 0), ?_⟩
  rw [AffineMap.lineMap_apply_module']
  apply r2_ext
  · change (z 0 - x 0) / (y 0 - x 0) * (y 0 - x 0) + x 0 = z 0
    field_simp [hdx]
    ring
  · change (z 0 - x 0) / (y 0 - x 0) * (y 1 - x 1) + x 1 = z 1
    field_simp [hdx]
    linarith

lemma horiz_triples_le_card {S : Finset ℝ²} {T₁ : Finset (S × S × S)}
    (hinj : (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    (h0 : ∀ e ∈ T₁, (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0) :
    (T₁.filter (fun e => (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 1)).card ≤ S.card := by
  let H := T₁.filter (fun e => (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 1)
  have hle : H.card ≤ (S.image (fun p : ℝ² => p 1)).card := by
    refine Finset.card_le_card_of_injOn (fun e : S × S × S => (e.1 : ℝ²) 1) ?_ ?_
    · intro e _
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(e.1 : ℝ²), e.1.2, rfl⟩)
    · intro e he f hf hef
      dsimp only at hef
      obtain ⟨heT, he1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
      obtain ⟨hfT, hf1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hf)
      have hf1_on : (f.1 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] :=
        mem_line_of_det_zero_nonvert (h0 e heT) (by rw [← he1, ← hef]; ring)
      have hf2_on : (f.2.1 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] :=
        mem_line_of_det_zero_nonvert (h0 e heT) (by rw [← he1, ← hf1, ← hef]; ring)
      have hf_ne : (f.1 : ℝ²) ≠ (f.2.1 : ℝ²) :=
        fun hEq => h0 f hfT (congrArg (fun u => u 0) hEq)
      have hline : line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)] = line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne hf1_on hf2_on hf_ne
      exact hinj (Finset.mem_coe.mpr heT) (Finset.mem_coe.mpr hfT) hline.symm
  exact hle.trans Finset.card_image_le

lemma diag_triples_le_card {S : Finset ℝ²} {T₁ : Finset (S × S × S)}
    (hinj : (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    (h0 : ∀ e ∈ T₁, (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0) :
    (T₁.filter (fun e => (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1)).card ≤
      S.card := by
  let D := T₁.filter (fun e => (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1)
  have hle : D.card ≤ (S.image (fun p : ℝ² => p 0 - p 1)).card := by
    refine Finset.card_le_card_of_injOn (fun e : S × S × S => (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1) ?_ ?_
    · intro e _
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(e.1 : ℝ²), e.1.2, rfl⟩)
    · intro e he f hf hef
      dsimp only at hef
      obtain ⟨heT, he1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
      obtain ⟨hfT, hf1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hf)
      have he2_y : (e.2.1 : ℝ²) 1 = (e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0 + (e.1 : ℝ²) 1 := by linarith
      have hf1_y : (f.1 : ℝ²) 1 = (f.1 : ℝ²) 0 - (e.1 : ℝ²) 0 + (e.1 : ℝ²) 1 := by linarith
      have hf2_y : (f.2.1 : ℝ²) 1 = (f.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0 + (e.1 : ℝ²) 1 := by linarith
      have hf1_on : (f.1 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] :=
        mem_line_of_det_zero_nonvert (h0 e heT) (by rw [he2_y, hf1_y]; ring)
      have hf2_on : (f.2.1 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] :=
        mem_line_of_det_zero_nonvert (h0 e heT) (by rw [he2_y, hf2_y]; ring)
      have hf_ne : (f.1 : ℝ²) ≠ (f.2.1 : ℝ²) :=
        fun hEq => h0 f hfT (congrArg (fun u => u 0) hEq)
      have hline : line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)] = line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne hf1_on hf2_on hf_ne
      exact hinj (Finset.mem_coe.mpr heT) (Finset.mem_coe.mpr hfT) hline.symm
  exact hle.trans Finset.card_image_le

lemma three_slot_degree_cap {S : Finset ℝ²} {U : Finset (S × S × S)}
    (hDeg : ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)
    (hinjU : (U : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    (hU4 : ∀ e ∈ U, line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) :
    ∀ x : S,
      3 * (U.filter (fun f => f.1 = x)).card ≤ S.card - 1 ∧
      3 * (U.filter (fun f => f.2.1 = x)).card ≤ S.card - 1 ∧
      3 * (U.filter (fun f => f.2.2 = x)).card ≤ S.card - 1 := by
  let AU := U.image (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])
  have hAU4 : ∀ L ∈ AU, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro L hL
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hL
    exact (hU4 e he).1
  intro x
  have hbound : 3 * (AU.filter (fun L => (x : ℝ²) ∈ L)).card ≤ S.card - 1 :=
    hDeg AU hAU4 (x : ℝ²) x.2
  have hc1 : (U.filter (fun f => f.1 = x)).card ≤ (AU.filter (fun L => (x : ℝ²) ∈ L)).card := by
    refine Finset.card_le_card_of_injOn (fun f => line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)]) ?_ ?_
    · intro f hf
      obtain ⟨hfU, hfx⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hf)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨f, hfU, rfl⟩, ?_⟩)
      rw [← hfx]
      exact left_mem_affineSpan_pair ℝ _ _
    · intro a ha b hb hab
      exact hinjU (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1) hab
  have hc2 : (U.filter (fun f => f.2.1 = x)).card ≤ (AU.filter (fun L => (x : ℝ²) ∈ L)).card := by
    refine Finset.card_le_card_of_injOn (fun f => line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)]) ?_ ?_
    · intro f hf
      obtain ⟨hfU, hfx⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hf)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨f, hfU, rfl⟩, ?_⟩)
      rw [← hfx]
      exact right_mem_affineSpan_pair ℝ _ _
    · intro a ha b hb hab
      exact hinjU (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1) hab
  have hc3 : (U.filter (fun f => f.2.2 = x)).card ≤ (AU.filter (fun L => (x : ℝ²) ∈ L)).card := by
    refine Finset.card_le_card_of_injOn (fun f => line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)]) ?_ ?_
    · intro f hf
      obtain ⟨hfU, hfx⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hf)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨f, hfU, rfl⟩, ?_⟩)
      rw [← hfx]
      exact (hU4 f hfU).2
    · intro a ha b hb hab
      exact hinjU (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1) hab
  exact ⟨by omega, by omega, by omega⟩

lemma collinear_line_pair (x y : ℝ²) : Collinear ℝ (line[ℝ, x, y] : Set ℝ²) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨x, x -ᵥ y, fun p hpL => ?_⟩
  have hv' : p -ᵥ x ∈ Submodule.span ℝ ({x -ᵥ y} : Set ℝ²) := by
    simpa only [vectorSpan_pair] using
      vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hpL (left_mem_affineSpan_pair ℝ x y)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hv'
  exact ⟨r, by rw [hr, vsub_vadd]⟩

lemma det_ne_zero_of_not_collinear {x y z : ℝ²} (hxy0 : x 0 ≠ y 0)
    (hncol : ¬ Collinear ℝ ({x, y, z} : Set ℝ²)) :
    (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0) ≠ 0 := by
  intro hdet
  have hzL : z ∈ line[ℝ, x, y] := mem_line_of_det_zero_nonvert hxy0 hdet
  apply hncol
  refine (collinear_line_pair x y).subset ?_
  intro u hu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl
  · exact left_mem_affineSpan_pair ℝ _ _
  · exact right_mem_affineSpan_pair ℝ _ _
  · exact hzL

lemma barycentric_formulas {x y p : ℝ²} {ax byp : ℝ}
    (hxy0 : x 0 ≠ y 0) (hsum : ax + byp = 1) (hpt : ax • x + byp • y = p) :
    ax = (y 0 - p 0) / (y 0 - x 0) ∧ byp = (p 0 - x 0) / (y 0 - x 0) := by
  have hdx : y 0 - x 0 ≠ 0 := sub_ne_zero.mpr hxy0.symm
  have h0 : ax * x 0 + byp * y 0 = p 0 := congrArg (fun u : ℝ² => u 0) hpt
  constructor
  · apply (eq_div_iff hdx).mpr
    have hb : byp = 1 - ax := by linarith
    rw [hb] at h0
    linarith
  · apply (eq_div_iff hdx).mpr
    have ha : ax = 1 - byp := by linarith
    rw [ha] at h0
    linarith

lemma collinear_triangle_ratio_one {S : Finset ℝ²} {T₂ : Finset (S × S × S)}
    (hinj : (T₂ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    {a b d : S → S → ℝˣ}
    (habd : ∀ e ∈ T₂, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
      (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
      d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2)
    {x y z p q : S}
    (hxyp : (x, y, p) ∈ T₂) (hxqz : (x, q, z) ∈ T₂)
    (hxy0 : (x : ℝ²) 0 ≠ (y : ℝ²) 0) (hxz_ne : (x : ℝ²) ≠ (z : ℝ²))
    (hcol : Collinear ℝ ({(x : ℝ²), (y : ℝ²), (z : ℝ²)} : Set ℝ²)) :
    a x z * d x y / b y z = 1 := by
  have hdet : ((y : ℝ²) 0 - (x : ℝ²) 0) * ((z : ℝ²) 1 - (x : ℝ²) 1) -
      ((y : ℝ²) 1 - (x : ℝ²) 1) * ((z : ℝ²) 0 - (x : ℝ²) 0) = 0 :=
    det_zero_of_collinear_triple hcol
  have hz_xy : (z : ℝ²) ∈ line[ℝ, (x : ℝ²), (y : ℝ²)] :=
    mem_line_of_det_zero_nonvert hxy0 hdet
  have hz_xq : (z : ℝ²) ∈ line[ℝ, (x : ℝ²), (q : ℝ²)] :=
    mem_line_of_barycentric (habd (x, q, z) hxqz).1 (habd (x, q, z) hxqz).2.1
  have e1 : line[ℝ, (x : ℝ²), (z : ℝ²)] = line[ℝ, (x : ℝ²), (y : ℝ²)] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hz_xy hxz_ne
  have e2 : line[ℝ, (x : ℝ²), (z : ℝ²)] = line[ℝ, (x : ℝ²), (q : ℝ²)] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hz_xq hxz_ne
  have heq : (x, y, p) = (x, q, z) :=
    hinj (Finset.mem_coe.mpr hxyp) (Finset.mem_coe.mpr hxqz) (e1.symm.trans e2)
  have hpz : p = z := congrArg (fun t => t.2.2) heq
  subst hpz
  rw [(habd (x, y, p) hxyp).2.2]
  apply Units.ext
  have ha_ne : (a x p : ℝ) ≠ 0 := (a x p).ne_zero
  have hb_ne : (b y p : ℝ) ≠ 0 := (b y p).ne_zero
  push_cast
  field_simp [ha_ne, hb_ne]

lemma menelaus_ratio_neg_one {S : Finset ℝ²} {T₂ : Finset (S × S × S)}
    {a b d : S → S → ℝˣ}
    (habd : ∀ e ∈ T₂, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
      (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
      d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2)
    {x y z p q r : S}
    (hxyp : (x, y, p) ∈ T₂) (hxqz : (x, q, z) ∈ T₂) (hryz : (r, y, z) ∈ T₂)
    (hxy0 : (x : ℝ²) 0 ≠ (y : ℝ²) 0)
    (hncol_xyz : ¬ Collinear ℝ ({(x : ℝ²), (y : ℝ²), (z : ℝ²)} : Set ℝ²))
    (hcol_pqr : Collinear ℝ ({(p : ℝ²), (q : ℝ²), (r : ℝ²)} : Set ℝ²)) :
    a x z * d x y / b y z = -1 := by
  obtain ⟨hs1, hpt1, hdxy⟩ := habd (x, y, p) hxyp
  obtain ⟨hs2, hpt2, _⟩ := habd (x, q, z) hxqz
  obtain ⟨hs3, hpt3, _⟩ := habd (r, y, z) hryz
  have hp0 : (p : ℝ²) 0 = (a x p : ℝ) * (x : ℝ²) 0 + (b y p : ℝ) * (y : ℝ²) 0 :=
    (congrArg (fun u : ℝ² => u 0) hpt1).symm
  have hp1 : (p : ℝ²) 1 = (a x p : ℝ) * (x : ℝ²) 1 + (b y p : ℝ) * (y : ℝ²) 1 :=
    (congrArg (fun u : ℝ² => u 1) hpt1).symm
  have hq0 : (b q z : ℝ) * (q : ℝ²) 0 = (z : ℝ²) 0 - (a x z : ℝ) * (x : ℝ²) 0 := by
    have h := congrArg (fun u : ℝ² => u 0) hpt2
    change (a x z : ℝ) * (x : ℝ²) 0 + (b q z : ℝ) * (q : ℝ²) 0 = (z : ℝ²) 0 at h
    linarith
  have hq1 : (b q z : ℝ) * (q : ℝ²) 1 = (z : ℝ²) 1 - (a x z : ℝ) * (x : ℝ²) 1 := by
    have h := congrArg (fun u : ℝ² => u 1) hpt2
    change (a x z : ℝ) * (x : ℝ²) 1 + (b q z : ℝ) * (q : ℝ²) 1 = (z : ℝ²) 1 at h
    linarith
  have hr0 : (a r z : ℝ) * (r : ℝ²) 0 = (z : ℝ²) 0 - (b y z : ℝ) * (y : ℝ²) 0 := by
    have h := congrArg (fun u : ℝ² => u 0) hpt3
    change (a r z : ℝ) * (r : ℝ²) 0 + (b y z : ℝ) * (y : ℝ²) 0 = (z : ℝ²) 0 at h
    linarith
  have hr1 : (a r z : ℝ) * (r : ℝ²) 1 = (z : ℝ²) 1 - (b y z : ℝ) * (y : ℝ²) 1 := by
    have h := congrArg (fun u : ℝ² => u 1) hpt3
    change (a r z : ℝ) * (r : ℝ²) 1 + (b y z : ℝ) * (y : ℝ²) 1 = (z : ℝ²) 1 at h
    linarith
  have hdet_pqr : ((q : ℝ²) 0 - (p : ℝ²) 0) * ((r : ℝ²) 1 - (p : ℝ²) 1) -
      ((q : ℝ²) 1 - (p : ℝ²) 1) * ((r : ℝ²) 0 - (p : ℝ²) 0) = 0 :=
    det_zero_of_collinear_triple hcol_pqr
  have hscaled : ((b q z : ℝ) * (q : ℝ²) 0 - (b q z : ℝ) * (p : ℝ²) 0) *
      ((a r z : ℝ) * (r : ℝ²) 1 - (a r z : ℝ) * (p : ℝ²) 1) -
      ((b q z : ℝ) * (q : ℝ²) 1 - (b q z : ℝ) * (p : ℝ²) 1) *
      ((a r z : ℝ) * (r : ℝ²) 0 - (a r z : ℝ) * (p : ℝ²) 0) = 0 := by
    linear_combination (b q z : ℝ) * (a r z : ℝ) * hdet_pqr
  rw [hq0, hq1, hr0, hr1, hp0, hp1] at hscaled
  have hbyp : (b y p : ℝ) = 1 - (a x p : ℝ) := by linarith
  have hbqz : (b q z : ℝ) = 1 - (a x z : ℝ) := by linarith
  have harz : (a r z : ℝ) = 1 - (b y z : ℝ) := by linarith
  have hfact : ((b y z : ℝ) * (a x p : ℝ) + (a x z : ℝ) * (b y p : ℝ)) *
      (((y : ℝ²) 0 - (x : ℝ²) 0) * ((z : ℝ²) 1 - (x : ℝ²) 1) -
        ((y : ℝ²) 1 - (x : ℝ²) 1) * ((z : ℝ²) 0 - (x : ℝ²) 0)) = 0 := by
    rw [hbyp] at hscaled ⊢
    rw [hbqz, harz] at hscaled
    linear_combination hscaled
  have hdet_ne : ((y : ℝ²) 0 - (x : ℝ²) 0) * ((z : ℝ²) 1 - (x : ℝ²) 1) -
      ((y : ℝ²) 1 - (x : ℝ²) 1) * ((z : ℝ²) 0 - (x : ℝ²) 0) ≠ 0 :=
    det_ne_zero_of_not_collinear hxy0 hncol_xyz
  have hsum_zero : (b y z : ℝ) * (a x p : ℝ) + (a x z : ℝ) * (b y p : ℝ) = 0 :=
    (mul_eq_zero.mp hfact).resolve_right hdet_ne
  rw [hdxy]
  apply Units.ext
  have ha_ne : (a x p : ℝ) ≠ 0 := (a x p).ne_zero
  have hb_ne : (b y z : ℝ) ≠ 0 := (b y z).ne_zero
  push_cast
  field_simp [ha_ne, hb_ne]
  linarith

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R2.H3 := by
  intro hcol hcr hTuran hInc η₀ hη₀
  by_cases hη_ge : 1 / 12 ≤ η₀
  · refine ⟨0, 1, zero_lt_one, 1, ?_⟩
    intro S hS _ T₁ _ hT₁card hinj hel _ _ _ _
    exfalso
    let A := T₁.image (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])
    have hAT : A.card = T₁.card := Finset.card_image_of_injOn hinj
    have hA4 : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
      intro L hL
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hL
      exact (hel e he).2.2.2.1
    have h12 : 12 * A.card ≤ S.card * S.card - S.card := hTuran S A hA4
    have hlt_sq : 12 * T₁.card < S.card ^ 2 := by
      rw [← hAT]
      have hpos_sq : 0 < S.card * S.card := Nat.mul_pos hS hS
      have hsub_lt : S.card * S.card - S.card < S.card * S.card := Nat.sub_lt hpos_sq hS
      have hsq_eq : S.card * S.card = S.card ^ 2 := by ring
      omega
    have hltR : (12 : ℝ) * (T₁.card : ℝ) < (S.card : ℝ) ^ 2 := by exact_mod_cast hlt_sq
    nlinarith
  · have hη_lt : η₀ < 1 / 12 := lt_of_not_ge hη_ge
    let μ : ℝ := (η₀ / 2) / 54
    have hμ_pos : 0 < μ := by dsimp [μ]; positivity
    have hμ_lt : μ < 1 / 1296 := by dsimp [μ]; linarith
    obtain ⟨k₀, η, hη, N₂, hH2⟩ := hcr μ hμ_pos hμ_lt
    let N₀ : ℕ := Nat.ceil (4 / η₀) + 1
    refine ⟨k₀ + 2, η, hη, max N₀ N₂, ?_⟩
    intro S hS hcap T₁ hED hT₁card hinj hel a b d habd
    have hSN0 : N₀ ≤ S.card := (le_max_left N₀ N₂).trans hS
    have hSN2 : N₂ ≤ S.card := (le_max_right N₀ N₂).trans hS
    let H_bad := T₁.filter (fun e => (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 1)
    let D_bad := T₁.filter (fun e => (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1)
    let T₂ := T₁.filter (fun e =>
      (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧ (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1)
    have hT2_sub : T₂ ⊆ T₁ := Finset.filter_subset _ _
    have hcov : T₁ ⊆ T₂ ∪ (H_bad ∪ D_bad) := by
      intro e he
      by_cases hh : (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 1
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hh⟩))
      · by_cases hd : (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hd⟩))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hh, hd⟩)
    have hH_le : H_bad.card ≤ S.card :=
      horiz_triples_le_card hinj (fun e he => (hel e he).2.2.2.2)
    have hD_le : D_bad.card ≤ S.card :=
      diag_triples_le_card hinj (fun e he => (hel e he).2.2.2.2)
    have hcard_cov : T₁.card ≤ T₂.card + 2 * S.card := by
      calc
        T₁.card ≤ (T₂ ∪ (H_bad ∪ D_bad)).card := Finset.card_le_card hcov
        _ ≤ T₂.card + (H_bad ∪ D_bad).card := Finset.card_union_le _ _
        _ ≤ T₂.card + (H_bad.card + D_bad.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ T₂.card + 2 * S.card := by omega
    have hceil : 4 / η₀ ≤ (S.card : ℝ) := by
      calc
        4 / η₀ ≤ (Nat.ceil (4 / η₀) : ℝ) := Nat.le_ceil _
        _ ≤ (N₀ : ℝ) := by dsimp [N₀]; exact_mod_cast Nat.le_add_right _ 1
        _ ≤ (S.card : ℝ) := by exact_mod_cast hSN0
    have h4_le : 4 ≤ η₀ * (S.card : ℝ) := by
      have h4' : 4 ≤ (S.card : ℝ) * η₀ := (div_le_iff₀ hη₀).mp hceil
      linarith
    have h2S_le : 2 * (S.card : ℝ) ≤ (η₀ / 2) * (S.card : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h4_le (Nat.cast_nonneg S.card)
      linarith [show η₀ * (S.card : ℝ) * (S.card : ℝ) = η₀ * (S.card : ℝ) ^ 2 by ring]
    have hT2_card : (η₀ / 2) * (S.card : ℝ) ^ 2 ≤ (T₂.card : ℝ) := by
      have hcovR : (T₁.card : ℝ) ≤ (T₂.card : ℝ) + 2 * (S.card : ℝ) := by exact_mod_cast hcard_cov
      linarith
    obtain ⟨U, hUT₂, hUcard, ⟨c, hc⟩, hUdeg⟩ :=
      hcol (η₀ / 2) (by positivity) S T₂ hT2_card
        (fun e he =>
          let he1 := hT2_sub he
          ⟨(hel e he1).1, (hel e he1).2.1, (hel e he1).2.2.1⟩)
    have hUT₁ : U ⊆ T₁ := hUT₂.trans hT2_sub
    have hEDU : ExplicitDisjoint U :=
      ⟨fun _ _ _ _ h1 h2 => hED.inj₀ (hUT₁ h1) (hUT₁ h2),
       fun _ _ _ _ h1 h2 => hED.inj₁ (hUT₁ h1) (hUT₁ h2),
       fun _ _ _ _ h1 h2 => hED.inj₂ (hUT₁ h1) (hUT₁ h2)⟩
    have hinjU : (U : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) :=
      hinj.mono (Finset.coe_subset.mpr hUT₁)
    have hUgeom : ∀ e ∈ U, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
        (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1 := by
      intro e heU
      have he2 := hUT₂ heU
      obtain ⟨he1, hne1, hne_diag⟩ := Finset.mem_filter.mp he2
      obtain ⟨h1, h2, h3, h4, h5⟩ := hel e he1
      have hmem := mem_line_of_barycentric (habd e he1).1 (habd e he1).2.1
      exact ⟨h1, h2, h3, h4, hmem, h5, hne1, hne_diag⟩
    have hUcap_deg : ∀ x : S,
        3 * (U.filter (fun f => f.1 = x)).card ≤ S.card - 1 ∧
        3 * (U.filter (fun f => f.2.1 = x)).card ≤ S.card - 1 ∧
        3 * (U.filter (fun f => f.2.2 = x)).card ≤ S.card - 1 :=
      three_slot_degree_cap (fun A hA4 => (hInc S A hA4).2) hinjU
        (fun e heU => ⟨(hUgeom e heU).2.2.2.1, (hUgeom e heU).2.2.2.2.1⟩)
    obtain ⟨T, hTU, hTcard, K₀, hK₀card, hK₀prop⟩ :=
      hH2 S hSN2 hcap U hEDU hUcard hinjU hUgeom ⟨c, hc⟩ hUdeg hUcap_deg
    have hTT₁ : T ⊆ T₁ := hTU.trans hUT₁
    let toUnit : ℝ → ℝˣ := fun v => if hv : v ≠ 0 then Units.mk0 v hv else 1
    let K : Finset ℝˣ := insert 1 (insert (-1) (K₀.image toUnit))
    have hKcard : K.card ≤ k₀ + 2 := by
      calc
        K.card ≤ (insert (-1) (K₀.image toUnit)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (K₀.image toUnit).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ K₀.card + 2 := by linarith [Finset.card_image_le (f := toUnit) (s := K₀)]
        _ ≤ k₀ + 2 := Nat.add_le_add_right hK₀card 2
    refine ⟨T, hTT₁, hTcard, K, hKcard, ?_⟩
    intro x y z ⟨p, hxyp⟩ ⟨q, hxqz⟩ ⟨r, hryz⟩
    have hxyp1 := hTT₁ hxyp
    have hxqz1 := hTT₁ hxqz
    have hryz1 := hTT₁ hryz
    have hxy0 : (x : ℝ²) 0 ≠ (y : ℝ²) 0 := (hel (x, y, p) hxyp1).2.2.2.2
    by_cases hcol_xyz : Collinear ℝ ({(x : ℝ²), (y : ℝ²), (z : ℝ²)} : Set ℝ²)
    · have hxz_ne : (x : ℝ²) ≠ (z : ℝ²) := by
        intro hEq
        have hcx : c x = 0 := (hc (x, y, p) (hTU hxyp)).1
        have hcz : c z = 2 := (hc (x, q, z) (hTU hxqz)).2.2
        have hxzS : x = z := Subtype.ext hEq
        rw [hxzS] at hcx
        exact absurd (hcx.symm.trans hcz) (by decide)
      rw [collinear_triangle_ratio_one hinj habd hxyp1 hxqz1 hxy0 hxz_ne hcol_xyz]
      exact Finset.mem_insert_self _ _
    · by_cases hcol_pqr : Collinear ℝ ({(p : ℝ²), (q : ℝ²), (r : ℝ²)} : Set ℝ²)
      · rw [menelaus_ratio_neg_one habd hxyp1 hxqz1 hryz1 hxy0 hcol_xyz hcol_pqr]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have hval_mem :
            (((q : ℝ²) 0 - (z : ℝ²) 0) / ((q : ℝ²) 0 - (x : ℝ²) 0)) *
              (((p : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (p : ℝ²) 0)) /
              (((z : ℝ²) 0 - (r : ℝ²) 0) / ((y : ℝ²) 0 - (r : ℝ²) 0)) ∈ K₀ :=
          hK₀prop x y z p q r hxyp hxqz hryz hcol_xyz hcol_pqr
        obtain ⟨haxp, hbyp⟩ := barycentric_formulas hxy0 (habd (x, y, p) hxyp1).1 (habd (x, y, p) hxyp1).2.1
        obtain ⟨haxz, _⟩ := barycentric_formulas (hel (x, q, z) hxqz1).2.2.2.2
          (habd (x, q, z) hxqz1).1 (habd (x, q, z) hxqz1).2.1
        obtain ⟨_, hbyz⟩ := barycentric_formulas (hel (r, y, z) hryz1).2.2.2.2
          (habd (r, y, z) hryz1).1 (habd (r, y, z) hryz1).2.1
        have hdx_xy : (y : ℝ²) 0 - (x : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr hxy0.symm
        have hyp_ne : (y : ℝ²) 0 - (p : ℝ²) 0 ≠ 0 := by
          intro h0
          apply (a x p).ne_zero
          rw [haxp, h0, zero_div]
        have hdxy_eq : (d x y : ℝ) = ((p : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (p : ℝ²) 0) := by
          rw [(habd (x, y, p) hxyp1).2.2]
          push_cast
          rw [hbyp, haxp]
          field_simp [hdx_xy, hyp_ne]
        set u : ℝˣ := a x z * d x y / b y z
        have hu_val : (u : ℝ) =
            (((q : ℝ²) 0 - (z : ℝ²) 0) / ((q : ℝ²) 0 - (x : ℝ²) 0)) *
              (((p : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (p : ℝ²) 0)) /
              (((z : ℝ²) 0 - (r : ℝ²) 0) / ((y : ℝ²) 0 - (r : ℝ²) 0)) := by
          dsimp [u]
          push_cast
          rw [haxz, hdxy_eq, hbyz]
        have htoU : toUnit (u : ℝ) = u := by
          dsimp [toUnit]
          rw [dif_pos u.ne_zero]
          exact Units.ext rfl
        refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
        exact Finset.mem_image.mpr ⟨(u : ℝ), hu_val ▸ hval_mem, htoU⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R2_H3_R1
