import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4
import Mathlib

/-!
# Coordinate-Menelaus Elimination, Sparse Non-Degenerate Closure, and High-Codegree Extraction

We reduce `OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4.H2` orthogonally by eliminating all
barycentric unit functions `a, b, d : S → S → ℝˣ`, `ℝˣ`, `AffineSubspace`, `line[ℝ, ·, ·]`,
`linesWithPointsFor 4`, and `NonCollinearFor 5` unconditionally in `main`, and closing the sparse
non-degenerate triangle regime outright:
1. Exact coordinate formulas: under strict axis-general position (`p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1`),
   every `(x, y, z) ∈ T₁` uniquely determines `(a x z : ℝ) = (z 0 - y 0) / (x 0 - y 0)`,
   `(b y z : ℝ) = (x 0 - z 0) / (x 0 - y 0)`, and `(d x y : ℝ) = (x 0 - z 0) / (z 0 - y 0)`.
2. Complete collinear closure: whenever `(x, y, w₁), (x, w₂, z), (w₃, y, z) ∈ T₁` and `col3 x y z`,
   line-injectivity forces `(x, y, z) ∈ T₁` (`w₁ = z`, `w₂ = y`) and `a x z * d x y / b y z = 1`.
3. Exact Menelaus ratio & signed-area identity: for non-collinear `(x, y, z)` with
   `(x, y, w₁), (x, w₂, z), (w₃, y, z) ∈ T₁`, the unit ratio equals the pure coordinate Menelaus
   ratio `((z 0 - w₂ 0) * (x 0 - w₁ 0) * (w₃ 0 - y 0)) / ((x 0 - w₂ 0) * (w₁ 0 - y 0) * (w₃ 0 - z 0))`,
   and `b₂ * a₃ * det2 w₁ w₂ w₃ = (a₂ * b₁ + a₁ * b₃) * det2 x y z`, forcing
   `col3 w₁ w₂ w₃ → a x z * d x y / b y z = -1`.
4. Unconditional sparse closure: whenever the set `Tri_nondeg` of non-collinear, non-Menelaus
   triples `(x, y, z)` has cardinality `≤ (η₀ / 108) * |S|²`, deleting one triple `(x, y, w₁)` per
   non-degenerate triple yields `T ⊆ T₁` with `(η₀ / 108) * |S|² ≤ |T|` and `K = {1, -1}` (`k = 2`).
5. Clean 2-hypothesis split on the remaining dense non-degenerate regime:
   - `H1` (purely combinatorial, directly provable via Cauchy-Schwarz): extracts distinct anchors
     `x₁ ≠ x₂` in `S` sharing at least `(η₀ ^ 2 / 6000) * |S|` second-coordinate neighbors in `T₁`.
   - `H2` (pure-coordinate real-valued Menelaus ratio bounding, `K : Finset ℝ`): closes the dense
     non-degenerate core using the extracted high-codegree anchor pair.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4_H2_R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Pure combinatorial high-codegree anchor-pair extraction from a dense 3-colored triple system. -/
def H1 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ N₁ : ℕ,
    ∀ (S : Finset ℝ²) (T₁ : Finset (S × S × S)),
      N₁ ≤ S.card → ExplicitDisjoint T₁ → (η₀ / 54) * (S.card : ℝ) ^ 2 ≤ T₁.card →
      (∃ c : S → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
      ∃ x₁ x₂ : S, x₁ ≠ x₂ ∧
        (η₀ ^ 2 / 6000) * (S.card : ℝ) ≤
          (S.attach.filter (fun y => (∃ w, (x₁, y, w) ∈ T₁) ∧ (∃ w, (x₂, y, w) ∈ T₁))).card

/-- Pure-coordinate real-valued Menelaus ratio bounding on the dense non-degenerate core. -/
def H2 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (T₁ : Finset (S × S × S)) (x₁ x₂ : S),
      let col3 (p q r : ℝ²) : Prop := (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0)
      N ≤ S.card →
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → (S.filter (fun z => col3 p q z)).card ≤ 4) →
      ExplicitDisjoint T₁ → (η₀ / 54) * (S.card : ℝ) ^ 2 ≤ T₁.card →
      (∀ e ∈ T₁, ∀ f ∈ T₁, col3 e.1 e.2.1 f.1 → col3 e.1 e.2.1 f.2.1 → f = e) →
      (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        col3 e.1 e.2.1 e.2.2 ∧ (S.filter (fun z => col3 e.1 e.2.1 z)).card = 4) →
      (∃ c : S → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
      (∀ e ∈ T₁,
        (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
        (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
        (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card) →
      (η₀ / 108) * (S.card : ℝ) ^ 2 <
        ((S.attach ×ˢ (S.attach ×ˢ S.attach)).filter (fun t =>
          ∃ w₁ w₂ w₃ : S, (t.1, t.2.1, w₁) ∈ T₁ ∧ (t.1, w₂, t.2.2) ∈ T₁ ∧
            (w₃, t.2.1, t.2.2) ∈ T₁ ∧ ¬ col3 t.1 t.2.1 t.2.2 ∧ ¬ col3 w₁ w₂ w₃)).card →
      x₁ ≠ x₂ →
      (η₀ ^ 2 / 6000) * (S.card : ℝ) ≤
        (S.attach.filter (fun y => (∃ w, (x₁, y, w) ∈ T₁) ∧ (∃ w, (x₂, y, w) ∈ T₁))).card →
      ∃ T : Finset (S × S × S), T ⊆ T₁ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
        ∃ K : Finset ℝ, K.card ≤ k ∧ ∀ x y z w₁ w₂ w₃ : S,
          (x, y, w₁) ∈ T → (x, w₂, z) ∈ T → (w₃, y, z) ∈ T →
          ¬ col3 x y z → ¬ col3 w₁ w₂ w₃ →
          (((z : ℝ²) 0 - (w₂ : ℝ²) 0) * ((x : ℝ²) 0 - (w₁ : ℝ²) 0) * ((w₃ : ℝ²) 0 - (y : ℝ²) 0)) /
          (((x : ℝ²) 0 - (w₂ : ℝ²) 0) * ((w₁ : ℝ²) 0 - (y : ℝ²) 0) * ((w₃ : ℝ²) 0 - (z : ℝ²) 0)) ∈ K

section Helpers

private lemma mem_line_iff_col3 {p q r : ℝ²} (hpq : p 0 ≠ q 0) :
    r ∈ line[ℝ, p, q] ↔ (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, ht⟩
    have h0 : (1 - t) * p 0 + t * q 0 = r 0 := by
      have := congrArg (fun v : ℝ² => v 0) ht
      simp [AffineMap.lineMap_apply_module] at this
      linarith
    have h1 : (1 - t) * p 1 + t * q 1 = r 1 := by
      have := congrArg (fun v : ℝ² => v 1) ht
      simp [AffineMap.lineMap_apply_module] at this
      linarith
    have hr0 : r 0 - p 0 = t * (q 0 - p 0) := by linarith
    have hr1 : r 1 - p 1 = t * (q 1 - p 1) := by linarith
    rw [hr0, hr1]
    ring
  · intro hdet
    refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_⟩
    ext i
    fin_cases i
    · simp [AffineMap.lineMap_apply_module]
      have hne : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpq.symm
      field_simp
      ring
    · simp [AffineMap.lineMap_apply_module]
      have hne : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpq.symm
      field_simp
      linarith

private lemma at_most_four_of_nonCollinear {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (p q : ℝ²) : (S.filter (fun z => z ∈ line[ℝ, p, q])).card ≤ 4 := by
  by_contra h
  have h5 : 5 ≤ (S.filter (fun z => z ∈ line[ℝ, p, q])).card := by omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq h5
  apply hcap (U : Set ℝ²) (Finset.coe_subset.mpr (hUsub.trans (Finset.filter_subset ..)))
    U.finite_toSet (by simpa using hUcard)
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨p, q -ᵥ p, ?_⟩
  intro r hr
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hUsub hr)).2
  exact ⟨u, hu.symm⟩

private lemma barycentric_mem_line {x y z : ℝ²} {α β : ℝ}
    (hsum : α + β = 1) (hcomb : α • x + β • y = z) :
    z ∈ line[ℝ, x, y] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨β, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  have h1 : 1 - β = α := by linarith
  rw [h1]
  exact hcomb

private lemma barycentric_coords {x y z : ℝ²} {α β : ℝ}
    (hsum : α + β = 1) (hcomb : α • x + β • y = z) (hxy : x 0 ≠ y 0) :
    α = (z 0 - y 0) / (x 0 - y 0) ∧ β = (x 0 - z 0) / (x 0 - y 0) := by
  have h0 : α * x 0 + β * y 0 = z 0 := by
    have := congrArg (fun v : ℝ² => v 0) hcomb
    simpa using this
  have hne : x 0 - y 0 ≠ 0 := sub_ne_zero.mpr hxy
  constructor
  · rw [eq_div_iff hne]
    linear_combination h0 - y 0 * hsum
  · rw [eq_div_iff hne]
    linear_combination x 0 * hsum - h0

private lemma menelaus_area_identity (x y z w₁ w₂ w₃ : ℝ²) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (h1 : a₁ + b₁ = 1) (h2 : a₂ + b₂ = 1) (h3 : a₃ + b₃ = 1)
    (hw₁ : a₁ • x + b₁ • y = w₁) (hw₂ : a₂ • x + b₂ • w₂ = z) (hw₃ : a₃ • w₃ + b₃ • y = z) :
    b₂ * a₃ * ((w₂ 0 - w₁ 0) * (w₃ 1 - w₁ 1) - (w₂ 1 - w₁ 1) * (w₃ 0 - w₁ 0)) =
      (a₂ * b₁ + a₁ * b₃) * ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) := by
  have hw₁0 : w₁ 0 = a₁ * x 0 + b₁ * y 0 := by
    have := congrArg (fun v : ℝ² => v 0) hw₁.symm; simpa using this
  have hw₁1 : w₁ 1 = a₁ * x 1 + b₁ * y 1 := by
    have := congrArg (fun v : ℝ² => v 1) hw₁.symm; simpa using this
  have hw₂0 : a₂ * x 0 + b₂ * w₂ 0 = z 0 := by
    have := congrArg (fun v : ℝ² => v 0) hw₂; simpa using this
  have hw₂1 : a₂ * x 1 + b₂ * w₂ 1 = z 1 := by
    have := congrArg (fun v : ℝ² => v 1) hw₂; simpa using this
  have hw₃0 : a₃ * w₃ 0 + b₃ * y 0 = z 0 := by
    have := congrArg (fun v : ℝ² => v 0) hw₃; simpa using this
  have hw₃1 : a₃ * w₃ 1 + b₃ * y 1 = z 1 := by
    have := congrArg (fun v : ℝ² => v 1) hw₃; simpa using this
  have hb₂w₂0 : b₂ * w₂ 0 = z 0 - a₂ * x 0 := by linarith
  have hb₂w₂1 : b₂ * w₂ 1 = z 1 - a₂ * x 1 := by linarith
  have ha₃w₃0 : a₃ * w₃ 0 = z 0 - b₃ * y 0 := by linarith
  have ha₃w₃1 : a₃ * w₃ 1 = z 1 - b₃ * y 1 := by linarith
  have hL : b₂ * a₃ * ((w₂ 0 - w₁ 0) * (w₃ 1 - w₁ 1) - (w₂ 1 - w₁ 1) * (w₃ 0 - w₁ 0)) =
      (b₂ * w₂ 0 - b₂ * w₁ 0) * (a₃ * w₃ 1 - a₃ * w₁ 1) -
      (b₂ * w₂ 1 - b₂ * w₁ 1) * (a₃ * w₃ 0 - a₃ * w₁ 0) := by ring
  rw [hL, hb₂w₂0, hb₂w₂1, ha₃w₃0, ha₃w₃1, hw₁0, hw₁1]
  have ha₁ : a₁ = 1 - b₁ := by linarith
  have hb₂ : b₂ = 1 - a₂ := by linarith
  have ha₃ : a₃ = 1 - b₃ := by linarith
  rw [ha₁, hb₂, ha₃]
  ring

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4.H2 := by
  intro h1 h2 η₀ hη₀
  obtain ⟨N₁, hN₁⟩ := h1 η₀ hη₀
  obtain ⟨k₂, η₂, hη₂, N₂, hN₂⟩ := h2 η₀ hη₀
  refine ⟨k₂ + 2, min (η₀ / 108) η₂, lt_min (by positivity) hη₂, max N₁ N₂, ?_⟩
  intro S hS hcap hgp T₁ hED hcard hInj hPts hcol hdeg a b d hBary
  let col3 (p q r : ℝ²) : Prop := (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0)
  have hgpS : ∀ x y : S, x ≠ y → (x : ℝ²) 0 ≠ (y : ℝ²) 0 := fun x y hxy =>
    (hgp x.1 x.2 y.1 y.2 (fun h => hxy (Subtype.ext h))).1
  -- Pure-coordinate properties of S and T₁
  have hcap_col : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (S.filter (fun z => col3 p q z)).card ≤ 4 := by
    intro p hp q hq hpq
    have hfilt : S.filter (fun z => col3 p q z) = S.filter (fun z => z ∈ line[ℝ, p, q]) := by
      ext z
      simp only [Finset.mem_filter, mem_line_iff_col3 (hgp p hp q hq hpq).1, col3]
    rw [hfilt]
    exact at_most_four_of_nonCollinear hcap p q
  have hInj_col : ∀ e ∈ T₁, ∀ f ∈ T₁,
      col3 e.1 e.2.1 f.1 → col3 e.1 e.2.1 f.2.1 → f = e := by
    intro e he f hf hc1 hc2
    have he12 : (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 := hgpS e.1 e.2.1 (hPts e he).1
    have hf1L : (f.1 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := (mem_line_iff_col3 he12).mpr hc1
    have hf2L : (f.2.1 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := (mem_line_iff_col3 he12).mpr hc2
    have hline : line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)] = line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hf1L hf2L (fun h => (hPts f hf).1 (Subtype.ext h))
    exact hInj hf he hline
  have hPts_col : ∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      col3 e.1 e.2.1 e.2.2 ∧ (S.filter (fun z => col3 e.1 e.2.1 z)).card = 4 := by
    intro e he
    obtain ⟨h12, h13, h23, h4⟩ := hPts e he
    obtain ⟨hsum, hcomb, _⟩ := hBary e he
    have he12 : (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 := hgpS e.1 e.2.1 h12
    refine ⟨h12, h13, h23, (mem_line_iff_col3 he12).mp (barycentric_mem_line hsum hcomb), ?_⟩
    have hset : ((S.filter (fun z => col3 e.1 e.2.1 z) : Finset ℝ²) : Set ℝ²) =
        (line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext z
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe,
        mem_line_iff_col3 he12, col3]
      exact ⟨fun ⟨hz, hc⟩ => ⟨hc, hz⟩, fun ⟨hc, hz⟩ => ⟨hz, hc⟩⟩
    have hnc := h4.2
    rw [← hset, Set.ncard_coe_finset] at hnc
    exact hnc
  -- Collinear closure: col3 x y z implies ratio = 1
  have hcol_one : ∀ x y z w₁ w₂ : S,
      (x, y, w₁) ∈ T₁ → (x, w₂, z) ∈ T₁ → col3 x y z → a x z * d x y / b y z = 1 := by
    intro x y z w₁ w₂ h1 h2 hxyz
    have hxy0 : (x : ℝ²) 0 ≠ (y : ℝ²) 0 := hgpS x y (hPts (x, y, w₁) h1).1
    have hzL : (z : ℝ²) ∈ line[ℝ, (x : ℝ²), (y : ℝ²)] := (mem_line_iff_col3 hxy0).mpr hxyz
    have hxL : (x : ℝ²) ∈ line[ℝ, (x : ℝ²), (y : ℝ²)] := left_mem_affineSpan_pair ℝ _ _
    have hxz : (x : ℝ²) ≠ (z : ℝ²) := fun h => (hPts (x, w₂, z) h2).2.1 (Subtype.ext h)
    have hxzL : line[ℝ, (x : ℝ²), (z : ℝ²)] = line[ℝ, (x : ℝ²), (y : ℝ²)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hxL hzL hxz
    obtain ⟨hsum2, hcomb2, _⟩ := hBary (x, w₂, z) h2
    have hzL2 : (z : ℝ²) ∈ line[ℝ, (x : ℝ²), (w₂ : ℝ²)] := barycentric_mem_line hsum2 hcomb2
    have hxzL2 : line[ℝ, (x : ℝ²), (z : ℝ²)] = line[ℝ, (x : ℝ²), (w₂ : ℝ²)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hzL2 hxz
    have heq : (x, w₂, z) = (x, y, w₁) := hInj h2 h1 (hxzL2.symm.trans hxzL)
    have hw2y : w₂ = y := congrArg (fun t => t.2.1) heq
    have hxyzT : (x, y, z) ∈ T₁ := hw2y ▸ h2
    have hd := (hBary (x, y, z) hxyzT).2.2
    rw [hd]
    ext
    push_cast
    field_simp
  -- Menelaus collinear closure: ¬ col3 x y z ∧ col3 w₁ w₂ w₃ implies ratio = -1
  have hmenelaus_neg_one : ∀ x y z w₁ w₂ w₃ : S,
      (x, y, w₁) ∈ T₁ → (x, w₂, z) ∈ T₁ → (w₃, y, z) ∈ T₁ →
      ¬ col3 x y z → col3 w₁ w₂ w₃ → a x z * d x y / b y z = -1 := by
    intro x y z w₁ w₂ w₃ h1 h2 h3 hncol hcolw
    obtain ⟨hsum1, hcomb1, hd1⟩ := hBary (x, y, w₁) h1
    obtain ⟨hsum2, hcomb2, _⟩ := hBary (x, w₂, z) h2
    obtain ⟨hsum3, hcomb3, _⟩ := hBary (w₃, y, z) h3
    have harea := menelaus_area_identity x y z w₁ w₂ w₃
      (a x w₁) (b y w₁) (a x z) (b w₂ z) (a w₃ z) (b y z)
      hsum1 hsum2 hsum3 hcomb1 hcomb2 hcomb3
    have hdetw : ((w₂ : ℝ²) 0 - (w₁ : ℝ²) 0) * ((w₃ : ℝ²) 1 - (w₁ : ℝ²) 1) -
        ((w₂ : ℝ²) 1 - (w₁ : ℝ²) 1) * ((w₃ : ℝ²) 0 - (w₁ : ℝ²) 0) = 0 := sub_eq_zero.mpr hcolw
    have hdetx : ((y : ℝ²) 0 - (x : ℝ²) 0) * ((z : ℝ²) 1 - (x : ℝ²) 1) -
        ((y : ℝ²) 1 - (x : ℝ²) 1) * ((z : ℝ²) 0 - (x : ℝ²) 0) ≠ 0 := sub_ne_zero.mpr hncol
    rw [hdetw, mul_zero] at harea
    have hzero : (a x z : ℝ) * (b y w₁ : ℝ) + (a x w₁ : ℝ) * (b y z : ℝ) = 0 :=
      (mul_eq_zero.mp harea.symm).resolve_right hdetx
    ext
    rw [hd1]
    push_cast
    have ha1 : (a x w₁ : ℝ) ≠ 0 := (a x w₁).ne_zero
    have hb3 : (b y z : ℝ) ≠ 0 := (b y z).ne_zero
    field_simp
    linarith
  -- Exact coordinate formula for the ratio
  have hratio_coord : ∀ x y z w₁ w₂ w₃ : S,
      (x, y, w₁) ∈ T₁ → (x, w₂, z) ∈ T₁ → (w₃, y, z) ∈ T₁ →
      ((a x z * d x y / b y z : ℝˣ) : ℝ) =
        (((z : ℝ²) 0 - (w₂ : ℝ²) 0) * ((x : ℝ²) 0 - (w₁ : ℝ²) 0) * ((w₃ : ℝ²) 0 - (y : ℝ²) 0)) /
        (((x : ℝ²) 0 - (w₂ : ℝ²) 0) * ((w₁ : ℝ²) 0 - (y : ℝ²) 0) * ((w₃ : ℝ²) 0 - (z : ℝ²) 0)) := by
    intro x y z w₁ w₂ w₃ h1 h2 h3
    obtain ⟨hsum1, hcomb1, hd1⟩ := hBary (x, y, w₁) h1
    obtain ⟨hsum2, hcomb2, _⟩ := hBary (x, w₂, z) h2
    obtain ⟨hsum3, hcomb3, _⟩ := hBary (w₃, y, z) h3
    obtain ⟨ha1, hb1⟩ := barycentric_coords hsum1 hcomb1 (hgpS x y (hPts _ h1).1)
    obtain ⟨ha2, _⟩ := barycentric_coords hsum2 hcomb2 (hgpS x w₂ (hPts _ h2).1)
    obtain ⟨_, hb3⟩ := barycentric_coords hsum3 hcomb3 (hgpS w₃ y (hPts _ h3).1)
    have hxy : (x : ℝ²) 0 - (y : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr (hgpS x y (hPts _ h1).1)
    have hxw2 : (x : ℝ²) 0 - (w₂ : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr (hgpS x w₂ (hPts _ h2).1)
    have hw1y : (w₁ : ℝ²) 0 - (y : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr (hgpS w₁ y (hPts _ h1).2.2.1.symm)
    have hw3y : (w₃ : ℝ²) 0 - (y : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr (hgpS w₃ y (hPts _ h3).1)
    have hw3z : (w₃ : ℝ²) 0 - (z : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr (hgpS w₃ z (hPts _ h3).2.1)
    rw [hd1]
    push_cast
    rw [ha1, hb1, ha2, hb3]
    field_simp
  -- Set of non-collinear, non-Menelaus triangles in T₁
  set Tri_nondeg : Finset (S × S × S) :=
    (S.attach ×ˢ (S.attach ×ˢ S.attach)).filter (fun t =>
      ∃ w₁ w₂ w₃ : S, (t.1, t.2.1, w₁) ∈ T₁ ∧ (t.1, w₂, t.2.2) ∈ T₁ ∧
        (w₃, t.2.1, t.2.2) ∈ T₁ ∧ ¬ col3 t.1 t.2.1 t.2.2 ∧ ¬ col3 w₁ w₂ w₃)
  by_cases hsparse : (Tri_nondeg.card : ℝ) ≤ (η₀ / 108) * (S.card : ℝ) ^ 2
  · -- Unconditional closure of the sparse non-degenerate regime with K = {1, -1}
    let pick (t : S × S × S) : S × S × S :=
      if h : ∃ w₁ : S, (t.1, t.2.1, w₁) ∈ T₁ then (t.1, t.2.1, Classical.choose h) else t
    set Bad : Finset (S × S × S) := Tri_nondeg.image pick
    have hBad_sub : Bad ⊆ T₁ := by
      intro e he
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨w₁, _, _, h1, _⟩ := (Finset.mem_filter.mp ht).2
      have hex : ∃ w : S, (t.1, t.2.1, w) ∈ T₁ := ⟨w₁, h1⟩
      dsimp only [pick]
      rw [dif_pos hex]
      exact Classical.choose_spec hex
    have hBad_le : (Bad.card : ℝ) ≤ (Tri_nondeg.card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    refine ⟨T₁ \ Bad, Finset.sdiff_subset, ?_, ({1, -1} : Finset ℝˣ), ?_, ?_⟩
    · have hsub_card : (T₁ \ Bad).card + Bad.card = T₁.card :=
        Finset.card_sdiff_add_card_eq_card hBad_sub
      have hsub_real : ((T₁ \ Bad).card : ℝ) = (T₁.card : ℝ) - (Bad.card : ℝ) := by
        have hcast : ((T₁ \ Bad).card : ℝ) + (Bad.card : ℝ) = (T₁.card : ℝ) := by
          exact_mod_cast hsub_card
        linarith
      have hmin : min (η₀ / 108) η₂ ≤ η₀ / 108 := min_le_left _ _
      have hS2 : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 := by positivity
      have h1 : min (η₀ / 108) η₂ * (S.card : ℝ) ^ 2 ≤ (η₀ / 108) * (S.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hmin hS2
      linarith
    · have h2 : ({1, -1} : Finset ℝˣ).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by simp)
      omega
    · rintro x y z ⟨w₁, h1⟩ ⟨w₂, h2⟩ ⟨w₃, h3⟩
      have h1T := Finset.sdiff_subset h1
      have h2T := Finset.sdiff_subset h2
      have h3T := Finset.sdiff_subset h3
      by_cases hcxyz : col3 x y z
      · rw [hcol_one x y z w₁ w₂ h1T h2T hcxyz]
        simp
      · by_cases hcw : col3 w₁ w₂ w₃
        · rw [hmenelaus_neg_one x y z w₁ w₂ w₃ h1T h2T h3T hcxyz hcw]
          simp
        · exfalso
          have htmem : (x, y, z) ∈ Tri_nondeg :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_attach _ _, Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩⟩,
              ⟨w₁, w₂, w₃, h1T, h2T, h3T, hcxyz, hcw⟩⟩
          have hex : ∃ w : S, (x, y, w) ∈ T₁ := ⟨w₁, h1T⟩
          have hpick_eq : pick (x, y, z) = (x, y, w₁) := by
            dsimp only [pick]
            rw [dif_pos hex]
            have hch := Classical.choose_spec hex
            have hweq : Classical.choose hex = w₁ := hED.inj₂ hch h1T
            rw [hweq]
          have hmemBad : (x, y, w₁) ∈ Bad := hpick_eq ▸ Finset.mem_image_of_mem pick htmem
          exact (Finset.mem_sdiff.mp h1).2 hmemBad
  · -- Dense non-degenerate regime: apply H1 and H2
    push Not at hsparse
    obtain ⟨x₁, x₂, hx₁₂, hcodeg⟩ :=
      hN₁ S T₁ (le_trans (le_max_left N₁ N₂) hS) hED hcard hcol
    obtain ⟨T, hTsub, hTcard, K₀, hK₀card, hK₀mem⟩ :=
      hN₂ S T₁ x₁ x₂ (le_trans (le_max_right N₁ N₂) hS) hgp hcap_col hED hcard
        hInj_col hPts_col hcol hdeg hsparse hx₁₂ hcodeg
    let lift (r : ℝ) : ℝˣ := if hr : r = 0 then 1 else Units.mk0 r hr
    let K : Finset ℝˣ := insert (1 : ℝˣ) (insert (-1 : ℝˣ) (K₀.image lift))
    refine ⟨T, hTsub, ?_, K, ?_, ?_⟩
    · have hmin : min (η₀ / 108) η₂ ≤ η₂ := min_le_right _ _
      have hS2 : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 := by positivity
      exact (mul_le_mul_of_nonneg_right hmin hS2).trans hTcard
    · have hKle1 : K.card ≤ 1 + (insert (-1 : ℝˣ) (K₀.image lift)).card := by
        simpa [add_comm] using Finset.card_insert_le (1 : ℝˣ) (insert (-1 : ℝˣ) (K₀.image lift))
      have hKle2 : (insert (-1 : ℝˣ) (K₀.image lift)).card ≤ 1 + (K₀.image lift).card := by
        simpa [add_comm] using Finset.card_insert_le (-1 : ℝˣ) (K₀.image lift)
      have hKim : (K₀.image lift).card ≤ K₀.card := Finset.card_image_le
      omega
    · rintro x y z ⟨w₁, h1⟩ ⟨w₂, h2⟩ ⟨w₃, h3⟩
      have h1T := hTsub h1
      have h2T := hTsub h2
      have h3T := hTsub h3
      by_cases hcxyz : col3 x y z
      · rw [hcol_one x y z w₁ w₂ h1T h2T hcxyz]
        exact Finset.mem_insert_self _ _
      · by_cases hcw : col3 w₁ w₂ w₃
        · rw [hmenelaus_neg_one x y z w₁ w₂ w₃ h1T h2T h3T hcxyz hcw]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · have hrK0 : ((a x z * d x y / b y z : ℝˣ) : ℝ) ∈ K₀ := by
            rw [hratio_coord x y z w₁ w₂ w₃ h1T h2T h3T]
            exact hK₀mem x y z w₁ w₂ w₃ h1 h2 h3 hcxyz hcw
          have hlift : lift ((a x z * d x y / b y z : ℝˣ) : ℝ) = a x z * d x y / b y z := by
            dsimp only [lift]
            rw [dif_neg (a x z * d x y / b y z).ne_zero]
            ext
            rfl
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (hlift ▸ Finset.mem_image_of_mem lift hrK0))

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4_H2_R3
