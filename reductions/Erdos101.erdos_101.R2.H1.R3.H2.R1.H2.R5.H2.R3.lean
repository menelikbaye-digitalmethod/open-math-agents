import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5
import Mathlib

/-!
# Three-Partite Peeling, Coordinate-Menelaus Elimination, and Sparse Non-Degenerate Closure

We reduce `OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5.H2` orthogonally by unconditionally
performing 3-partite coloring extraction, colored minimum-degree peeling, full geometric/unit
elimination, and sparse non-degenerate triangle closure in `main`:
1. 3-partite coloring extraction: via an explicit 27-to-1 `Function.update` bijection on
   `S → Fin 3`, extract `c : S → Fin 3` and `T₀ ⊆ T₂` with `(η₀ / 27) * |S|² ≤ |T₀|`.
2. Colored 3-coordinate minimum-degree peeling: using vertex disjointness across color classes,
   inductively peel low-degree vertices to obtain `T₁ ⊆ T₀` with `(η₀ / 54) * |S|² ≤ |T₁|` and
   degree `≥ (η₀ / 54) * |S|` in all three coordinates at every triple.
3. Full elimination of `a, b, d : S → S → ℝˣ`, `ℝˣ`, `AffineSubspace`, `line[ℝ, ·, ·]`,
   `linesWithPointsFor 4`, and `NonCollinearFor 5` into `col3` (valid for all `p ≠ q`, including
   vertical lines) and the coordinate Menelaus ratio, deriving `e.1 0 ≠ e.2.2 0` and
   `e.2.1 0 ≠ e.2.2 0` from non-verticality `e.1 0 ≠ e.2.1 0` and invertibility of `a, b`.
4. Complete collinear closure (`col3 x y z → ratio = 1`), exact Menelaus signed-area identity
   (`col3 w₁ w₂ w₃ ∧ ¬ col3 x y z → ratio = -1`), and unconditional closure of the sparse
   non-degenerate regime (`|Tri_nondeg| ≤ (η₀ / 108) * |S|²`) via `T := T₁ \ Bad`, `K := {1, -1}`.
5. Clean 2-hypothesis split on the dense non-degenerate 3-partite core:
   - `H1` (purely combinatorial, directly provable via Cauchy-Schwarz): high-codegree anchor-pair
     extraction (`x₁ ≠ x₂` sharing `≥ (η₀ ^ 2 / 6000) * |S|` second-coordinate neighbors).
   - `H2` (pure-coordinate real-valued Menelaus ratio bounding, `K : Finset ℝ`).
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5_H2_R3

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

/-- Pure-coordinate real-valued Menelaus ratio bounding on the dense non-degenerate 3-partite core. -/
def H2 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (T₁ : Finset (S × S × S)) (x₁ x₂ : S),
      let col3 (p q r : ℝ²) : Prop := (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0)
      N ≤ S.card →
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → (S.filter (fun z => col3 p q z)).card ≤ 4) →
      ExplicitDisjoint T₁ → (η₀ / 54) * (S.card : ℝ) ^ 2 ≤ T₁.card →
      (∀ e ∈ T₁, ∀ f ∈ T₁, col3 e.1 e.2.1 f.1 → col3 e.1 e.2.1 f.2.1 → f = e) →
      (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 ∧
        (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 ∧ col3 e.1 e.2.1 e.2.2 ∧
        (S.filter (fun z => col3 e.1 e.2.1 z)).card = 4) →
      (∃ c : S → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
      (∀ e ∈ T₁,
        (η₀ / 54) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
        (η₀ / 54) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
        (η₀ / 54) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card) →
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

private lemma mem_line_iff_col3 {p q r : ℝ²} (hpq : p ≠ q) :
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
    by_cases h0 : p 0 = q 0
    · have h1 : p 1 ≠ q 1 := by
        intro h1eq
        apply hpq
        ext i
        fin_cases i
        · exact h0
        · exact h1eq
      have hne1 : q 1 - p 1 ≠ 0 := sub_ne_zero.mpr h1.symm
      have hr0 : r 0 - p 0 = 0 := by
        have hmul : (q 1 - p 1) * (r 0 - p 0) = 0 := by
          have hz : q 0 - p 0 = 0 := sub_eq_zero.mpr h0.symm
          rw [hz, zero_mul] at hdet
          exact hdet.symm
        exact (mul_eq_zero.mp hmul).resolve_left hne1
      refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_⟩
      ext i
      fin_cases i
      · simp [AffineMap.lineMap_apply_module]
        rw [← h0]
        linarith
      · simp [AffineMap.lineMap_apply_module]
        field_simp
        ring
    · have hne0 : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
      refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_⟩
      ext i
      fin_cases i
      · simp [AffineMap.lineMap_apply_module]
        field_simp
        ring
      · simp [AffineMap.lineMap_apply_module]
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

private lemma exists_three_coloring {S : Finset ℝ²} (T₂ : Finset (S × S × S))
    (hdist : ∀ e ∈ T₂, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2) :
    ∃ c : S → Fin 3,
      T₂.card ≤ 27 * (T₂.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card := by
  have hfiber : ∀ e ∈ T₂,
      27 * (Finset.univ.filter (fun c : S → Fin 3 => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card =
        Fintype.card (S → Fin 3) := by
    intro e he
    obtain ⟨h12, h13, h23⟩ := hdist e he
    let G := Finset.univ.filter (fun c : S → Fin 3 => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)
    let C3 : Finset (Fin 3 × Fin 3 × Fin 3) := Finset.univ
    have hcard_prod : (G ×ˢ C3).card = Fintype.card (S → Fin 3) := by
      rw [← Finset.card_univ (α := S → Fin 3)]
      refine Finset.card_bij
        (fun p _ => Function.update (Function.update (Function.update p.1 e.1 p.2.1) e.2.1 p.2.2.1) e.2.2 p.2.2.2)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro p1 hp1 p2 hp2 heq
        have hp1G := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2
        have hp2G := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2
        have hv3 : p1.2.2.2 = p2.2.2.2 := by
          have := congrFun heq e.2.2; simpa using this
        have hv2 : p1.2.2.1 = p2.2.2.1 := by
          have := congrFun heq e.2.1; simpa [h23] using this
        have hv1 : p1.2.1 = p2.2.1 := by
          have := congrFun heq e.1; simpa [h13, h12] using this
        have hf : p1.1 = p2.1 := by
          funext s
          by_cases hs3 : s = e.2.2
          · subst hs3; rw [hp1G.2.2, hp2G.2.2]
          · by_cases hs2 : s = e.2.1
            · subst hs2; rw [hp1G.2.1, hp2G.2.1]
            · by_cases hs1 : s = e.1
              · subst hs1; rw [hp1G.1, hp2G.1]
              · have := congrFun heq s; simpa [hs3, hs2, hs1] using this
        exact Prod.ext hf (Prod.ext hv1 (Prod.ext hv2 hv3))
      · intro f _
        let g : S → Fin 3 :=
          Function.update (Function.update (Function.update f e.1 0) e.2.1 1) e.2.2 2
        refine ⟨(g, (f e.1, f e.2.1, f e.2.2)), ?_, ?_⟩
        · refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [g]; simp [h13, h12]
          · dsimp only [g]; simp [h23]
          · dsimp only [g]; simp
        · funext s
          dsimp only [g]
          by_cases hs3 : s = e.2.2
          · subst hs3; simp
          · by_cases hs2 : s = e.2.1
            · subst hs2; simp [hs3]
            · by_cases hs1 : s = e.1
              · subst hs1; simp [hs3, hs2]
              · simp [hs3, hs2, hs1]
    rw [Finset.card_product] at hcard_prod
    have hC3 : C3.card = 27 := by decide
    rw [hC3] at hcard_prod
    dsimp only [G] at hcard_prod
    linarith
  have hsum : 27 * ∑ c : S → Fin 3,
      (T₂.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card =
      Fintype.card (S → Fin 3) * T₂.card := by
    calc 27 * ∑ c : S → Fin 3, (T₂.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card
        = 27 * ∑ c : S → Fin 3, ∑ e ∈ T₂, if (c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) then 1 else 0 := by
          rw [Finset.sum_congr rfl fun c _ => Finset.card_filter _ _]
      _ = 27 * ∑ e ∈ T₂, ∑ c : S → Fin 3, if (c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) then 1 else 0 := by
          rw [Finset.sum_comm]
      _ = ∑ e ∈ T₂, 27 * (Finset.univ.filter (fun c : S → Fin 3 => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => by rw [Finset.card_filter]
      _ = ∑ _e ∈ T₂, Fintype.card (S → Fin 3) := Finset.sum_congr rfl hfiber
      _ = Fintype.card (S → Fin 3) * T₂.card := by simp [mul_comm]
  by_contra hall
  push Not at hall
  have hlt : ∑ c : S → Fin 3, 27 * (T₂.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card <
      ∑ _c : S → Fin 3, T₂.card := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro c _
    exact hall c
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
  omega

private lemma min_degree_peel_colored {S : Finset ℝ²} {T₀ : Finset (S × S × S)}
    {c : S → Fin 3} (hcol : ∀ e ∈ T₀, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ T₁ ⊆ T₀, (T₀.card : ℝ) - θ * (S.card : ℝ) ^ 2 ≤ (T₁.card : ℝ) ∧
      ∀ e ∈ T₁,
        θ * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
        θ * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
        θ * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card := by
  let live (U : Finset (S × S × S)) : Finset S :=
    S.attach.filter (fun v => ∃ e ∈ U, e.1 = v ∨ e.2.1 = v ∨ e.2.2 = v)
  have hstep : ∀ n : ℕ, ∀ U : Finset (S × S × S), U.card = n → U ⊆ T₀ →
      ∃ T₁ ⊆ U, (U.card : ℝ) - θ * (S.card : ℝ) * (live U).card ≤ (T₁.card : ℝ) ∧
        ∀ e ∈ T₁,
          θ * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
          θ * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
          θ * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U hUcard hUsub
      by_cases hok : ∀ e ∈ U,
          θ * (S.card : ℝ) ≤ (U.filter (fun f => f.1 = e.1)).card ∧
          θ * (S.card : ℝ) ≤ (U.filter (fun f => f.2.1 = e.2.1)).card ∧
          θ * (S.card : ℝ) ≤ (U.filter (fun f => f.2.2 = e.2.2)).card
      · refine ⟨U, Finset.Subset.refl _, ?_, hok⟩
        have hnonneg : 0 ≤ θ * (S.card : ℝ) * (live U).card := by positivity
        linarith
      · push Not at hok
        obtain ⟨e, heU, hbad⟩ := hok
        have hcol_e := hcol e (hUsub heU)
        by_cases hb1 : ((U.filter (fun f => f.1 = e.1)).card : ℝ) < θ * (S.card : ℝ)
        · let U' := U.filter (fun f => f.1 ≠ e.1)
          have hU'sub : U' ⊆ U := Finset.filter_subset _ _
          have hcard_add : U'.card + (U.filter (fun f => f.1 = e.1)).card = U.card := by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2))]
            congr 1; ext f; by_cases hf : f.1 = e.1 <;> simp [hf]
          have he_in : e ∈ U.filter (fun f => f.1 = e.1) := Finset.mem_filter.mpr ⟨heU, rfl⟩
          have hpos : 0 < (U.filter (fun f => f.1 = e.1)).card := Finset.card_pos.mpr ⟨e, he_in⟩
          have hlt : U'.card < n := by omega
          have hlive_sub : live U' ⊆ (live U).erase e.1 := by
            intro v hv
            obtain ⟨hvA, f, hfU', hfv⟩ := Finset.mem_filter.mp hv
            have hfU : f ∈ U := hU'sub hfU'
            have hfneq : f.1 ≠ e.1 := (Finset.mem_filter.mp hfU').2
            have hcol_f := hcol f (hUsub hfU)
            have hvne : v ≠ e.1 := by
              intro hve
              rcases hfv with h1 | h2 | h3
              · exact hfneq (h1.trans hve)
              · have hc : c f.2.1 = c e.1 := congrArg c (h2.trans hve)
                rw [hcol_f.2.1, hcol_e.1] at hc; exact absurd hc (by decide)
              · have hc : c f.2.2 = c e.1 := congrArg c (h3.trans hve)
                rw [hcol_f.2.2, hcol_e.1] at hc; exact absurd hc (by decide)
            exact Finset.mem_erase.mpr ⟨hvne, Finset.mem_filter.mpr ⟨hvA, f, hfU, hfv⟩⟩
          have he_live : e.1 ∈ live U :=
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, e, heU, Or.inl rfl⟩
          have hlive_le : (live U').card + 1 ≤ (live U).card := by
            have h1 := Finset.card_le_card hlive_sub
            have h2 := Finset.card_erase_add_one he_live
            omega
          obtain ⟨T₁, hT₁U', hT₁card, hT₁deg⟩ := ih U'.card hlt U' rfl (hU'sub.trans hUsub)
          refine ⟨T₁, hT₁U'.trans hU'sub, ?_, hT₁deg⟩
          have hcardR : (U'.card : ℝ) + ((U.filter (fun f => f.1 = e.1)).card : ℝ) = (U.card : ℝ) := by
            exact_mod_cast hcard_add
          have hliveR : ((live U').card : ℝ) + 1 ≤ ((live U).card : ℝ) := by exact_mod_cast hlive_le
          have hmul : θ * (S.card : ℝ) * (((live U').card : ℝ) + 1) ≤
              θ * (S.card : ℝ) * ((live U).card : ℝ) :=
            mul_le_mul_of_nonneg_left hliveR (by positivity)
          linarith
        · push Not at hb1
          by_cases hb2 : ((U.filter (fun f => f.2.1 = e.2.1)).card : ℝ) < θ * (S.card : ℝ)
          · let U' := U.filter (fun f => f.2.1 ≠ e.2.1)
            have hU'sub : U' ⊆ U := Finset.filter_subset _ _
            have hcard_add : U'.card + (U.filter (fun f => f.2.1 = e.2.1)).card = U.card := by
              rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2))]
              congr 1; ext f; by_cases hf : f.2.1 = e.2.1 <;> simp [hf]
            have he_in : e ∈ U.filter (fun f => f.2.1 = e.2.1) := Finset.mem_filter.mpr ⟨heU, rfl⟩
            have hpos : 0 < (U.filter (fun f => f.2.1 = e.2.1)).card := Finset.card_pos.mpr ⟨e, he_in⟩
            have hlt : U'.card < n := by omega
            have hlive_sub : live U' ⊆ (live U).erase e.2.1 := by
              intro v hv
              obtain ⟨hvA, f, hfU', hfv⟩ := Finset.mem_filter.mp hv
              have hfU : f ∈ U := hU'sub hfU'
              have hfneq : f.2.1 ≠ e.2.1 := (Finset.mem_filter.mp hfU').2
              have hcol_f := hcol f (hUsub hfU)
              have hvne : v ≠ e.2.1 := by
                intro hve
                rcases hfv with h1 | h2 | h3
                · have hc : c f.1 = c e.2.1 := congrArg c (h1.trans hve)
                  rw [hcol_f.1, hcol_e.2.1] at hc; exact absurd hc (by decide)
                · exact hfneq (h2.trans hve)
                · have hc : c f.2.2 = c e.2.1 := congrArg c (h3.trans hve)
                  rw [hcol_f.2.2, hcol_e.2.1] at hc; exact absurd hc (by decide)
              exact Finset.mem_erase.mpr ⟨hvne, Finset.mem_filter.mpr ⟨hvA, f, hfU, hfv⟩⟩
            have he_live : e.2.1 ∈ live U :=
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, e, heU, Or.inr (Or.inl rfl)⟩
            have hlive_le : (live U').card + 1 ≤ (live U).card := by
              have h1 := Finset.card_le_card hlive_sub
              have h2 := Finset.card_erase_add_one he_live
              omega
            obtain ⟨T₁, hT₁U', hT₁card, hT₁deg⟩ := ih U'.card hlt U' rfl (hU'sub.trans hUsub)
            refine ⟨T₁, hT₁U'.trans hU'sub, ?_, hT₁deg⟩
            have hcardR : (U'.card : ℝ) + ((U.filter (fun f => f.2.1 = e.2.1)).card : ℝ) = (U.card : ℝ) := by
              exact_mod_cast hcard_add
            have hliveR : ((live U').card : ℝ) + 1 ≤ ((live U).card : ℝ) := by exact_mod_cast hlive_le
            have hmul : θ * (S.card : ℝ) * (((live U').card : ℝ) + 1) ≤
                θ * (S.card : ℝ) * ((live U).card : ℝ) :=
              mul_le_mul_of_nonneg_left hliveR (by positivity)
            linarith
          · push Not at hb2
            have hb3 : ((U.filter (fun f => f.2.2 = e.2.2)).card : ℝ) < θ * (S.card : ℝ) :=
              hbad hb1 hb2
            let U' := U.filter (fun f => f.2.2 ≠ e.2.2)
            have hU'sub : U' ⊆ U := Finset.filter_subset _ _
            have hcard_add : U'.card + (U.filter (fun f => f.2.2 = e.2.2)).card = U.card := by
              rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2))]
              congr 1; ext f; by_cases hf : f.2.2 = e.2.2 <;> simp [hf]
            have he_in : e ∈ U.filter (fun f => f.2.2 = e.2.2) := Finset.mem_filter.mpr ⟨heU, rfl⟩
            have hpos : 0 < (U.filter (fun f => f.2.2 = e.2.2)).card := Finset.card_pos.mpr ⟨e, he_in⟩
            have hlt : U'.card < n := by omega
            have hlive_sub : live U' ⊆ (live U).erase e.2.2 := by
              intro v hv
              obtain ⟨hvA, f, hfU', hfv⟩ := Finset.mem_filter.mp hv
              have hfU : f ∈ U := hU'sub hfU'
              have hfneq : f.2.2 ≠ e.2.2 := (Finset.mem_filter.mp hfU').2
              have hcol_f := hcol f (hUsub hfU)
              have hvne : v ≠ e.2.2 := by
                intro hve
                rcases hfv with h1 | h2 | h3
                · have hc : c f.1 = c e.2.2 := congrArg c (h1.trans hve)
                  rw [hcol_f.1, hcol_e.2.2] at hc; exact absurd hc (by decide)
                · have hc : c f.2.1 = c e.2.2 := congrArg c (h2.trans hve)
                  rw [hcol_f.2.1, hcol_e.2.2] at hc; exact absurd hc (by decide)
                · exact hfneq (h3.trans hve)
              exact Finset.mem_erase.mpr ⟨hvne, Finset.mem_filter.mpr ⟨hvA, f, hfU, hfv⟩⟩
            have he_live : e.2.2 ∈ live U :=
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, e, heU, Or.inr (Or.inr rfl)⟩
            have hlive_le : (live U').card + 1 ≤ (live U).card := by
              have h1 := Finset.card_le_card hlive_sub
              have h2 := Finset.card_erase_add_one he_live
              omega
            obtain ⟨T₁, hT₁U', hT₁card, hT₁deg⟩ := ih U'.card hlt U' rfl (hU'sub.trans hUsub)
            refine ⟨T₁, hT₁U'.trans hU'sub, ?_, hT₁deg⟩
            have hcardR : (U'.card : ℝ) + ((U.filter (fun f => f.2.2 = e.2.2)).card : ℝ) = (U.card : ℝ) := by
              exact_mod_cast hcard_add
            have hliveR : ((live U').card : ℝ) + 1 ≤ ((live U).card : ℝ) := by exact_mod_cast hlive_le
            have hmul : θ * (S.card : ℝ) * (((live U').card : ℝ) + 1) ≤
                θ * (S.card : ℝ) * ((live U).card : ℝ) :=
              mul_le_mul_of_nonneg_left hliveR (by positivity)
            linarith
  obtain ⟨T₁, hT₁sub, hT₁card, hT₁deg⟩ := hstep T₀.card T₀ rfl (Finset.Subset.refl _)
  refine ⟨T₁, hT₁sub, ?_, hT₁deg⟩
  have hlive_le : (live T₀).card ≤ S.card := by
    calc (live T₀).card ≤ S.attach.card := Finset.card_filter_le _ _
      _ = S.card := Finset.card_attach
  have hliveR : ((live T₀).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hlive_le
  have hmul : θ * (S.card : ℝ) * ((live T₀).card : ℝ) ≤ θ * (S.card : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hliveR (show 0 ≤ θ * (S.card : ℝ) by positivity)
    linarith [show θ * (S.card : ℝ) * (S.card : ℝ) = θ * (S.card : ℝ) ^ 2 by ring]
  linarith

private lemma collinear_ratio_one {S : Finset ℝ²} {T₁ : Finset (S × S × S)}
    {a b d : S → S → ℝˣ}
    (hInj : (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    (hPts : ∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2)
    (hBary : ∀ e ∈ T₁, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
      (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
      d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2)
    {x y z w₁ w₂ : S} (h1 : (x, y, w₁) ∈ T₁) (h2 : (x, w₂, z) ∈ T₁)
    (hxyz : ((y : ℝ²) 0 - (x : ℝ²) 0) * ((z : ℝ²) 1 - (x : ℝ²) 1) =
      ((y : ℝ²) 1 - (x : ℝ²) 1) * ((z : ℝ²) 0 - (x : ℝ²) 0)) :
    a x z * d x y / b y z = 1 := by
  have hxy : (x : ℝ²) ≠ (y : ℝ²) := fun h => (hPts (x, y, w₁) h1).1 (Subtype.ext h)
  have hzL : (z : ℝ²) ∈ line[ℝ, (x : ℝ²), (y : ℝ²)] := (mem_line_iff_col3 hxy).mpr hxyz
  have hxL : (x : ℝ²) ∈ line[ℝ, (x : ℝ²), (y : ℝ²)] := left_mem_affineSpan_pair ℝ _ _
  have hxz : (x : ℝ²) ≠ (z : ℝ²) := fun h => (hPts (x, w₂, z) h2).2 (Subtype.ext h)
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

private lemma menelaus_ratio_neg_one {S : Finset ℝ²} {T₁ : Finset (S × S × S)}
    {a b d : S → S → ℝˣ}
    (hBary : ∀ e ∈ T₁, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
      (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
      d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2)
    {x y z w₁ w₂ w₃ : S} (h1 : (x, y, w₁) ∈ T₁) (h2 : (x, w₂, z) ∈ T₁) (h3 : (w₃, y, z) ∈ T₁)
    (hncol : ¬ (((y : ℝ²) 0 - (x : ℝ²) 0) * ((z : ℝ²) 1 - (x : ℝ²) 1) =
      ((y : ℝ²) 1 - (x : ℝ²) 1) * ((z : ℝ²) 0 - (x : ℝ²) 0)))
    (hcolw : ((w₂ : ℝ²) 0 - (w₁ : ℝ²) 0) * ((w₃ : ℝ²) 1 - (w₁ : ℝ²) 1) =
      ((w₂ : ℝ²) 1 - (w₁ : ℝ²) 1) * ((w₃ : ℝ²) 0 - (w₁ : ℝ²) 0)) :
    a x z * d x y / b y z = -1 := by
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

private lemma ratio_eq_coord {S : Finset ℝ²} {T₁ : Finset (S × S × S)}
    {a b d : S → S → ℝˣ}
    (hX : ∀ e ∈ T₁, (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 ∧
      (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0)
    (hBary : ∀ e ∈ T₁, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
      (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
      d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2)
    {x y z w₁ w₂ w₃ : S} (h1 : (x, y, w₁) ∈ T₁) (h2 : (x, w₂, z) ∈ T₁) (h3 : (w₃, y, z) ∈ T₁) :
    ((a x z * d x y / b y z : ℝˣ) : ℝ) =
      (((z : ℝ²) 0 - (w₂ : ℝ²) 0) * ((x : ℝ²) 0 - (w₁ : ℝ²) 0) * ((w₃ : ℝ²) 0 - (y : ℝ²) 0)) /
      (((x : ℝ²) 0 - (w₂ : ℝ²) 0) * ((w₁ : ℝ²) 0 - (y : ℝ²) 0) * ((w₃ : ℝ²) 0 - (z : ℝ²) 0)) := by
  obtain ⟨hsum1, hcomb1, hd1⟩ := hBary (x, y, w₁) h1
  obtain ⟨hsum2, hcomb2, _⟩ := hBary (x, w₂, z) h2
  obtain ⟨hsum3, hcomb3, _⟩ := hBary (w₃, y, z) h3
  have hp1 := hX (x, y, w₁) h1
  have hp2 := hX (x, w₂, z) h2
  have hp3 := hX (w₃, y, z) h3
  obtain ⟨ha1, hb1⟩ := barycentric_coords hsum1 hcomb1 hp1.1
  obtain ⟨ha2, _⟩ := barycentric_coords hsum2 hcomb2 hp2.1
  obtain ⟨_, hb3⟩ := barycentric_coords hsum3 hcomb3 hp3.1
  have hxy : (x : ℝ²) 0 - (y : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr hp1.1
  have hxw2 : (x : ℝ²) 0 - (w₂ : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr hp2.1
  have hw1y : (w₁ : ℝ²) 0 - (y : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr hp1.2.2.symm
  have hw3y : (w₃ : ℝ²) 0 - (y : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr hp3.1
  have hw3z : (w₃ : ℝ²) 0 - (z : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr hp3.2.1
  rw [hd1]
  push_cast
  rw [ha1, hb1, ha2, hb3]
  field_simp

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5.H2 := by
  intro h1 h2 η₀ hη₀
  obtain ⟨N₁, hN₁⟩ := h1 η₀ hη₀
  obtain ⟨k₂, η₂, hη₂, N₂, hN₂⟩ := h2 η₀ hη₀
  refine ⟨k₂ + 2, min (η₀ / 108) η₂, lt_min (by positivity) hη₂, max N₁ N₂, ?_⟩
  intro S hS hcap T₂ hED₂ hcard₂ hInj₂ hPts₂ _hdeg₂ a b d hBary₂
  let col3 (p q r : ℝ²) : Prop := (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0)
  obtain ⟨c, hc27⟩ := exists_three_coloring T₂ (fun e he =>
    ⟨(hPts₂ e he).1, (hPts₂ e he).2.1, (hPts₂ e he).2.2.1⟩)
  let T₀ : Finset (S × S × S) := T₂.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)
  have hT₀sub : T₀ ⊆ T₂ := Finset.filter_subset _ _
  have hcol₀ : ∀ e ∈ T₀, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2 :=
    fun e he => (Finset.mem_filter.mp he).2
  have hT₀card : (η₀ / 27) * (S.card : ℝ) ^ 2 ≤ (T₀.card : ℝ) := by
    have hcR : (T₂.card : ℝ) ≤ 27 * (T₀.card : ℝ) := by exact_mod_cast hc27
    linarith
  obtain ⟨T₁, hT₁sub₀, hT₁peel, hdeg₁⟩ := min_degree_peel_colored hcol₀ (θ := η₀ / 54) (by positivity)
  have hT₁sub : T₁ ⊆ T₂ := hT₁sub₀.trans hT₀sub
  have hT₁card : (η₀ / 54) * (S.card : ℝ) ^ 2 ≤ (T₁.card : ℝ) := by linarith
  have hcol₁ : ∃ c' : S → Fin 3, ∀ e ∈ T₁, c' e.1 = 0 ∧ c' e.2.1 = 1 ∧ c' e.2.2 = 2 :=
    ⟨c, fun e he => hcol₀ e (hT₁sub₀ he)⟩
  have hED₁ : ExplicitDisjoint T₁ :=
    ⟨fun _ _ _ _ ha hb => hED₂.inj₀ (hT₁sub ha) (hT₁sub hb),
     fun _ _ _ _ ha hb => hED₂.inj₁ (hT₁sub ha) (hT₁sub hb),
     fun _ _ _ _ ha hb => hED₂.inj₂ (hT₁sub ha) (hT₁sub hb)⟩
  have hInj₁ : (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) :=
    hInj₂.mono (Finset.coe_subset.mpr hT₁sub)
  have hPts₁ := fun e he => hPts₂ e (hT₁sub he)
  have hBary₁ := fun e he => hBary₂ e (hT₁sub he)
  have hcap_col : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (S.filter (fun z => col3 p q z)).card ≤ 4 := by
    intro p _ q _ hpq
    have hfilt : S.filter (fun z => col3 p q z) = S.filter (fun z => z ∈ line[ℝ, p, q]) := by
      ext z
      simp only [Finset.mem_filter, mem_line_iff_col3 hpq, col3]
    rw [hfilt]
    exact at_most_four_of_nonCollinear hcap p q
  have hInj_col : ∀ e ∈ T₁, ∀ f ∈ T₁,
      col3 e.1 e.2.1 f.1 → col3 e.1 e.2.1 f.2.1 → f = e := by
    intro e he f hf hc1 hc2
    have he12 : (e.1 : ℝ²) ≠ (e.2.1 : ℝ²) := fun h => (hPts₁ e he).1 (Subtype.ext h)
    have hf1L : (f.1 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := (mem_line_iff_col3 he12).mpr hc1
    have hf2L : (f.2.1 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := (mem_line_iff_col3 he12).mpr hc2
    have hline : line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)] = line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hf1L hf2L (fun h => (hPts₁ f hf).1 (Subtype.ext h))
    exact hInj₁ hf he hline
  have hPts_col : ∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 ∧
      (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 ∧ col3 e.1 e.2.1 e.2.2 ∧
      (S.filter (fun z => col3 e.1 e.2.1 z)).card = 4 := by
    intro e he
    obtain ⟨h12, h13, h23, h4, hx0⟩ := hPts₁ e he
    obtain ⟨hsum, hcomb, _⟩ := hBary₁ e he
    obtain ⟨ha, hb⟩ := barycentric_coords hsum hcomb hx0
    have h13_0 : (e.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 := by
      intro h0
      have hbz : (b e.2.1 e.2.2 : ℝ) = 0 := by rw [hb, sub_eq_zero.mpr h0, zero_div]
      exact (b e.2.1 e.2.2).ne_zero hbz
    have h23_0 : (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 := by
      intro h0
      have haz : (a e.1 e.2.2 : ℝ) = 0 := by rw [ha, sub_eq_zero.mpr h0.symm, zero_div]
      exact (a e.1 e.2.2).ne_zero haz
    have he12 : (e.1 : ℝ²) ≠ (e.2.1 : ℝ²) := fun h => h12 (Subtype.ext h)
    refine ⟨h12, h13, h23, hx0, h13_0, h23_0,
      (mem_line_iff_col3 he12).mp (barycentric_mem_line hsum hcomb), ?_⟩
    have hset : ((S.filter (fun z => col3 e.1 e.2.1 z) : Finset ℝ²) : Set ℝ²) =
        (line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext z
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe,
        mem_line_iff_col3 he12, col3]
      exact ⟨fun ⟨hz, hc⟩ => ⟨hc, hz⟩, fun ⟨hc, hz⟩ => ⟨hz, hc⟩⟩
    have hnc := h4.2
    rw [← hset, Set.ncard_coe_finset] at hnc
    exact hnc
  have hcol_one : ∀ x y z w₁ w₂ : S,
      (x, y, w₁) ∈ T₁ → (x, w₂, z) ∈ T₁ → col3 x y z → a x z * d x y / b y z = 1 :=
    fun _ _ _ _ _ h1 h2 hxyz => collinear_ratio_one hInj₁
      (fun e he => ⟨(hPts₁ e he).1, (hPts₁ e he).2.1⟩) hBary₁ h1 h2 hxyz
  have hmenelaus_neg_one : ∀ x y z w₁ w₂ w₃ : S,
      (x, y, w₁) ∈ T₁ → (x, w₂, z) ∈ T₁ → (w₃, y, z) ∈ T₁ →
      ¬ col3 x y z → col3 w₁ w₂ w₃ → a x z * d x y / b y z = -1 :=
    fun _ _ _ _ _ _ h1 h2 h3 hnc hcw => menelaus_ratio_neg_one hBary₁ h1 h2 h3 hnc hcw
  have hratio_coord : ∀ x y z w₁ w₂ w₃ : S,
      (x, y, w₁) ∈ T₁ → (x, w₂, z) ∈ T₁ → (w₃, y, z) ∈ T₁ →
      ((a x z * d x y / b y z : ℝˣ) : ℝ) =
        (((z : ℝ²) 0 - (w₂ : ℝ²) 0) * ((x : ℝ²) 0 - (w₁ : ℝ²) 0) * ((w₃ : ℝ²) 0 - (y : ℝ²) 0)) /
        (((x : ℝ²) 0 - (w₂ : ℝ²) 0) * ((w₁ : ℝ²) 0 - (y : ℝ²) 0) * ((w₃ : ℝ²) 0 - (z : ℝ²) 0)) :=
    fun _ _ _ _ _ _ h1 h2 h3 => ratio_eq_coord
      (fun e he => ⟨(hPts_col e he).2.2.2.1, (hPts_col e he).2.2.2.2.1, (hPts_col e he).2.2.2.2.2.1⟩)
      hBary₁ h1 h2 h3
  let Tri_nondeg : Finset (S × S × S) :=
    (S.attach ×ˢ (S.attach ×ˢ S.attach)).filter (fun t =>
      ∃ w₁ w₂ w₃ : S, (t.1, t.2.1, w₁) ∈ T₁ ∧ (t.1, w₂, t.2.2) ∈ T₁ ∧
        (w₃, t.2.1, t.2.2) ∈ T₁ ∧ ¬ col3 t.1 t.2.1 t.2.2 ∧ ¬ col3 w₁ w₂ w₃)
  by_cases hsparse : (Tri_nondeg.card : ℝ) ≤ (η₀ / 108) * (S.card : ℝ) ^ 2
  · let pick (t : S × S × S) : S × S × S :=
      if h : ∃ w₁ : S, (t.1, t.2.1, w₁) ∈ T₁ then (t.1, t.2.1, Classical.choose h) else t
    let Bad : Finset (S × S × S) := Tri_nondeg.image pick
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
    refine ⟨T₁ \ Bad, Finset.sdiff_subset.trans hT₁sub, ?_, ({1, -1} : Finset ℝˣ), ?_, ?_⟩
    · have hsub_card : (T₁ \ Bad).card + Bad.card = T₁.card :=
        Finset.card_sdiff_add_card_eq_card hBad_sub
      have hsub_real : ((T₁ \ Bad).card : ℝ) = (T₁.card : ℝ) - (Bad.card : ℝ) := by
        have hcast : ((T₁ \ Bad).card : ℝ) + (Bad.card : ℝ) = (T₁.card : ℝ) := by
          exact_mod_cast hsub_card
        linarith
      have hmin : min (η₀ / 108) η₂ ≤ η₀ / 108 := min_le_left _ _
      have h1 : min (η₀ / 108) η₂ * (S.card : ℝ) ^ 2 ≤ (η₀ / 108) * (S.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
      linarith
    · have h2 : ({1, -1} : Finset ℝˣ).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
      omega
    · rintro x y z ⟨w₁, h1⟩ ⟨w₂, h2⟩ ⟨w₃, h3⟩
      have h1T := Finset.sdiff_subset h1
      have h2T := Finset.sdiff_subset h2
      have h3T := Finset.sdiff_subset h3
      by_cases hcxyz : col3 x y z
      · rw [hcol_one x y z w₁ w₂ h1T h2T hcxyz]
        exact Finset.mem_insert_self _ _
      · by_cases hcw : col3 w₁ w₂ w₃
        · rw [hmenelaus_neg_one x y z w₁ w₂ w₃ h1T h2T h3T hcxyz hcw]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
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
            have hweq : Classical.choose hex = w₁ := hED₁.inj₂ hch h1T
            rw [hweq]
          have hmemBad : (x, y, w₁) ∈ Bad := hpick_eq ▸ Finset.mem_image_of_mem pick htmem
          exact (Finset.mem_sdiff.mp h1).2 hmemBad
  · push Not at hsparse
    obtain ⟨x₁, x₂, hx₁₂, hcodeg⟩ :=
      hN₁ S T₁ (le_trans (le_max_left N₁ N₂) hS) hED₁ hT₁card hcol₁
    obtain ⟨T, hTsub, hTcard, K₀, hK₀card, hK₀mem⟩ :=
      hN₂ S T₁ x₁ x₂ (le_trans (le_max_right N₁ N₂) hS) hcap_col hED₁ hT₁card
        hInj_col hPts_col hcol₁ hdeg₁ hsparse hx₁₂ hcodeg
    let lift (r : ℝ) : ℝˣ := if hr : r = 0 then 1 else Units.mk0 r hr
    let K : Finset ℝˣ := insert (1 : ℝˣ) (insert (-1 : ℝˣ) (K₀.image lift))
    refine ⟨T, hTsub.trans hT₁sub, ?_, K, ?_, ?_⟩
    · have hmin : min (η₀ / 108) η₂ ≤ η₂ := min_le_right _ _
      exact (mul_le_mul_of_nonneg_right hmin (sq_nonneg _)).trans hTcard
    · have hKle1 : K.card ≤ (insert (-1 : ℝˣ) (K₀.image lift)).card + 1 :=
        Finset.card_insert_le (1 : ℝˣ) (insert (-1 : ℝˣ) (K₀.image lift))
      have hKle2 := Finset.card_insert_le (-1 : ℝˣ) (K₀.image lift)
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

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5_H2_R3
