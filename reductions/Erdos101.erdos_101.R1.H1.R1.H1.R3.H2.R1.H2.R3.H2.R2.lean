import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R3
import Mathlib

/-!
# Three-Colored Peeling, Coordinate Elimination, and Twelve-Anchor Secant Translation (`R2`)

We reduce `OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R3.H2` orthogonally (slot `.R2`,
distinct from `.R1`) by unconditionally performing in `main`:
1. Dense three-point line to 3-colored uniform-min-degree `ExplicitDisjoint` triple extraction:
   select the 12-anchor-witnessing triple `(p₁, p₂, p₃) ∈ (W \ B)³` per line `L ∈ A'` injectively
   (`|T_all| = |A'| ≥ η |W|²`), extract a 3-coloring `c : W → Fin 3` via a 27-to-1 `Function.update`
   bijection (`|T₀| ≥ (η / 27) |W|²`), inductively peel low-degree vertices (`|T₁| ≥ (η / 54) |W|²`,
   uniform degree `≥ (η / 54) |W|` in all three coordinates), and derive `ExplicitDisjoint T₁`.
2. Full coordinate elimination of `A'`, `AffineSubspace`, `line[ℝ, ·, ·]`, and `NonCollinearFor 5`
   into `col3` (valid for all `p ≠ q`, including vertical `B`-secants!):
   from `({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12`, `List.Nodup`
   yields `a_i ≠ b_i` and `c_i ≠ d_i`, translating `line[ℝ, a, b] ≠ line[ℝ, c, d]`,
   `p ∈ line[ℝ, a, b]`, and `p ∈ line[ℝ, c, d]` losslessly to
   `¬ (col3 a b c ∧ col3 a b d) ∧ col3 a b p ∧ col3 c d p`.
3. Clean 2-hypothesis split:
   - `H1` (directly provable via Cauchy-Schwarz): extracts distinct anchors `x₁ ≠ x₂` in `W` sharing
     at least `(η ^ 2 / 6000) * |W|` second-coordinate neighbors in `T₁`.
   - `H2` (pure-coordinate bounded-degree curve capture on the uniform-min-degree, 3-colored,
     `ExplicitDisjoint`, high-codegree 12-anchor coordinate triple system `T₁`).
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R3_H2_R2

open EuclideanGeometry MvPolynomial SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Pure combinatorial high-codegree anchor-pair extraction from a dense 3-colored triple system. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N₁ : ℕ,
    ∀ (W : Finset ℝ²) (T₁ : Finset (W × W × W)),
      N₁ ≤ W.card → ExplicitDisjoint T₁ → (η / 54) * (W.card : ℝ) ^ 2 ≤ T₁.card →
      (∃ c : W → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
      ∃ x₁ x₂ : W, x₁ ≠ x₂ ∧
        (η ^ 2 / 6000) * (W.card : ℝ) ≤
          (W.attach.filter (fun y => (∃ w, (x₁, y, w) ∈ T₁) ∧ (∃ w, (x₂, y, w) ∈ T₁))).card

/-- Pure-coordinate bounded-degree curve capture on the high-codegree 12-anchor 3-colored core. -/
def H2 : Prop :=
  ∀ C : ℕ, ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (W B : Finset ℝ²) (T₁ : Finset (W × W × W)) (x₁ x₂ : W),
      let col3 (p q r : ℝ²) : Prop := (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0)
      let sec (p a b c d : ℝ²) : Prop := ¬ (col3 a b c ∧ col3 a b d) ∧ col3 a b p ∧ col3 c d p
      N ≤ W.card →
      (∀ p ∈ W, ∀ q ∈ W, p ≠ q → (W.filter (fun z => col3 p q z)).card ≤ 4) →
      B ⊆ W → (B.card : ℝ) ^ 2 ≤ (C : ℝ) * W.card →
      ExplicitDisjoint T₁ → (η / 54) * (W.card : ℝ) ^ 2 ≤ T₁.card →
      (∀ e ∈ T₁, ∀ f ∈ T₁, col3 e.1 e.2.1 f.1 → col3 e.1 e.2.1 f.2.1 → f = e) →
      (∀ e ∈ T₁, (e.1 : ℝ²) ∈ W \ B ∧ (e.2.1 : ℝ²) ∈ W \ B ∧ (e.2.2 : ℝ²) ∈ W \ B ∧
        e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧ col3 e.1 e.2.1 e.2.2 ∧
        (∀ q ∈ B, ¬ col3 e.1 e.2.1 q) ∧
        (∀ p ∈ W, ∀ q ∈ W, col3 e.1 e.2.1 p → col3 e.1 e.2.1 q → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) ∧
        ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²,
          ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) ⊆ B ∧
          ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12 ∧
          sec e.1 a₁ b₁ c₁ d₁ ∧ sec e.2.1 a₂ b₂ c₂ d₂ ∧ sec e.2.2 a₃ b₃ c₃ d₃) →
      (∃ col : W → Fin 3, ∀ e ∈ T₁, col e.1 = 0 ∧ col e.2.1 = 1 ∧ col e.2.2 = 2) →
      (∀ e ∈ T₁,
        (η / 54) * (W.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
        (η / 54) * (W.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
        (η / 54) * (W.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card) →
      x₁ ≠ x₂ →
      (η ^ 2 / 6000) * (W.card : ℝ) ≤
        (W.attach.filter (fun y => (∃ w, (x₁, y, w) ∈ T₁) ∧ (∃ w, (x₂, y, w) ∈ T₁))).card →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * (W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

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

private lemma at_most_four_of_nonCollinear {W : Finset ℝ²} (hcap : NonCollinearFor 5 (W : Set ℝ²))
    (p q : ℝ²) : (W.filter (fun z => z ∈ line[ℝ, p, q])).card ≤ 4 := by
  by_contra h
  have h5 : 5 ≤ (W.filter (fun z => z ∈ line[ℝ, p, q])).card := by omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq h5
  apply hcap (U : Set ℝ²) (Finset.coe_subset.mpr (hUsub.trans (Finset.filter_subset ..)))
    U.finite_toSet (by simpa using hUcard)
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨p, q -ᵥ p, ?_⟩
  intro r hr
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hUsub hr)).2
  exact ⟨u, hu.symm⟩

private lemma pairs_ne_of_card12 {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²}
    (h12 : ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12) :
    a₁ ≠ b₁ ∧ c₁ ≠ d₁ ∧ a₂ ≠ b₂ ∧ c₂ ≠ d₂ ∧ a₃ ≠ b₃ ∧ c₃ ≠ d₃ := by
  let L : List ℝ² := [a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃]
  have htoF : L.toFinset = {a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} := by simp [L]
  have hnodup : L.Nodup := by
    have hcard : L.toFinset.card = L.length := by rw [htoF, h12]; rfl
    rw [List.card_toFinset] at hcard
    exact List.dedup_eq_self.mp (List.Sublist.eq_of_length (List.dedup_sublist L) hcard)
  simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  exact ⟨hnodup.1.1, hnodup.2.2.1.1, hnodup.2.2.2.2.1.1,
    hnodup.2.2.2.2.2.2.1.1, hnodup.2.2.2.2.2.2.2.2.1.1, hnodup.2.2.2.2.2.2.2.2.2.2.1⟩

private lemma secant_to_col3 {p a b c d : ℝ²} (hab : a ≠ b) (hcd : c ≠ d)
    (hne : line[ℝ, a, b] ≠ line[ℝ, c, d]) (hp1 : p ∈ line[ℝ, a, b]) (hp2 : p ∈ line[ℝ, c, d]) :
    ¬ (((b 0 - a 0) * (c 1 - a 1) = (b 1 - a 1) * (c 0 - a 0)) ∧
       ((b 0 - a 0) * (d 1 - a 1) = (b 1 - a 1) * (d 0 - a 0))) ∧
      ((b 0 - a 0) * (p 1 - a 1) = (b 1 - a 1) * (p 0 - a 0)) ∧
      ((d 0 - c 0) * (p 1 - c 1) = (d 1 - c 1) * (p 0 - c 0)) := by
  refine ⟨?_, (mem_line_iff_col3 hab).mp hp1, (mem_line_iff_col3 hcd).mp hp2⟩
  rintro ⟨hc, hd⟩
  have hcL : c ∈ line[ℝ, a, b] := (mem_line_iff_col3 hab).mpr hc
  have hdL : d ∈ line[ℝ, a, b] := (mem_line_iff_col3 hab).mpr hd
  exact hne (affineSpan_pair_eq_of_mem_of_mem_of_ne hcL hdL hcd).symm

private lemma exists_three_coloring {W : Finset ℝ²} (T₂ : Finset (W × W × W))
    (hdist : ∀ e ∈ T₂, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2) :
    ∃ c : W → Fin 3,
      T₂.card ≤ 27 * (T₂.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card := by
  have hfiber : ∀ e ∈ T₂,
      27 * (Finset.univ.filter (fun c : W → Fin 3 => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card =
        Fintype.card (W → Fin 3) := by
    intro e he
    obtain ⟨h12, h13, h23⟩ := hdist e he
    let G := Finset.univ.filter (fun c : W → Fin 3 => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)
    let C3 : Finset (Fin 3 × Fin 3 × Fin 3) := Finset.univ
    have hcard_prod : (G ×ˢ C3).card = Fintype.card (W → Fin 3) := by
      rw [← Finset.card_univ (α := W → Fin 3)]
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
        let g : W → Fin 3 :=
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
  have hsum : 27 * ∑ c : W → Fin 3,
      (T₂.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card =
      Fintype.card (W → Fin 3) * T₂.card := by
    calc 27 * ∑ c : W → Fin 3, (T₂.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card
        = 27 * ∑ c : W → Fin 3, ∑ e ∈ T₂, if (c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) then 1 else 0 := by
          rw [Finset.sum_congr rfl fun c _ => Finset.card_filter _ _]
      _ = 27 * ∑ e ∈ T₂, ∑ c : W → Fin 3, if (c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) then 1 else 0 := by
          rw [Finset.sum_comm]
      _ = ∑ e ∈ T₂, 27 * (Finset.univ.filter (fun c : W → Fin 3 => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => by rw [Finset.card_filter]
      _ = ∑ _e ∈ T₂, Fintype.card (W → Fin 3) := Finset.sum_congr rfl hfiber
      _ = Fintype.card (W → Fin 3) * T₂.card := by simp [mul_comm]
  by_contra hall
  push Not at hall
  have hlt : ∑ c : W → Fin 3, 27 * (T₂.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card <
      ∑ _c : W → Fin 3, T₂.card := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro c _
    exact hall c
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
  omega

private lemma min_degree_peel_colored {W : Finset ℝ²} {T₀ : Finset (W × W × W)}
    {c : W → Fin 3} (hcol : ∀ e ∈ T₀, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ T₁ ⊆ T₀, (T₀.card : ℝ) - θ * (W.card : ℝ) ^ 2 ≤ (T₁.card : ℝ) ∧
      ∀ e ∈ T₁,
        θ * (W.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
        θ * (W.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
        θ * (W.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card := by
  let live (U : Finset (W × W × W)) : Finset W :=
    W.attach.filter (fun v => ∃ e ∈ U, e.1 = v ∨ e.2.1 = v ∨ e.2.2 = v)
  have hstep : ∀ n : ℕ, ∀ U : Finset (W × W × W), U.card = n → U ⊆ T₀ →
      ∃ T₁ ⊆ U, (U.card : ℝ) - θ * (W.card : ℝ) * (live U).card ≤ (T₁.card : ℝ) ∧
        ∀ e ∈ T₁,
          θ * (W.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
          θ * (W.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
          θ * (W.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U hUcard hUsub
      by_cases hok : ∀ e ∈ U,
          θ * (W.card : ℝ) ≤ (U.filter (fun f => f.1 = e.1)).card ∧
          θ * (W.card : ℝ) ≤ (U.filter (fun f => f.2.1 = e.2.1)).card ∧
          θ * (W.card : ℝ) ≤ (U.filter (fun f => f.2.2 = e.2.2)).card
      · refine ⟨U, Finset.Subset.refl _, ?_, hok⟩
        have hnonneg : 0 ≤ θ * (W.card : ℝ) * (live U).card := by positivity
        linarith
      · push Not at hok
        obtain ⟨e, heU, hbad⟩ := hok
        have hcol_e := hcol e (hUsub heU)
        by_cases hb1 : ((U.filter (fun f => f.1 = e.1)).card : ℝ) < θ * (W.card : ℝ)
        · let U' := U.filter (fun f => f.1 ≠ e.1)
          have hU'sub : U' ⊆ U := Finset.filter_subset _ _
          have hcard_add : U'.card + (U.filter (fun f => f.1 = e.1)).card = U.card := by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2))]
            congr 1; ext f; by_cases hf : f.1 = e.1 <;> simp [hf]
          have hpos : 0 < (U.filter (fun f => f.1 = e.1)).card :=
            Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heU, rfl⟩⟩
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
          have hmul : θ * (W.card : ℝ) * (((live U').card : ℝ) + 1) ≤
              θ * (W.card : ℝ) * ((live U).card : ℝ) :=
            mul_le_mul_of_nonneg_left hliveR (by positivity)
          linarith
        · push Not at hb1
          by_cases hb2 : ((U.filter (fun f => f.2.1 = e.2.1)).card : ℝ) < θ * (W.card : ℝ)
          · let U' := U.filter (fun f => f.2.1 ≠ e.2.1)
            have hU'sub : U' ⊆ U := Finset.filter_subset _ _
            have hcard_add : U'.card + (U.filter (fun f => f.2.1 = e.2.1)).card = U.card := by
              rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2))]
              congr 1; ext f; by_cases hf : f.2.1 = e.2.1 <;> simp [hf]
            have hpos : 0 < (U.filter (fun f => f.2.1 = e.2.1)).card :=
              Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heU, rfl⟩⟩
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
            have hmul : θ * (W.card : ℝ) * (((live U').card : ℝ) + 1) ≤
                θ * (W.card : ℝ) * ((live U).card : ℝ) :=
              mul_le_mul_of_nonneg_left hliveR (by positivity)
            linarith
          · push Not at hb2
            have hb3 : ((U.filter (fun f => f.2.2 = e.2.2)).card : ℝ) < θ * (W.card : ℝ) :=
              hbad hb1 hb2
            let U' := U.filter (fun f => f.2.2 ≠ e.2.2)
            have hU'sub : U' ⊆ U := Finset.filter_subset _ _
            have hcard_add : U'.card + (U.filter (fun f => f.2.2 = e.2.2)).card = U.card := by
              rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2))]
              congr 1; ext f; by_cases hf : f.2.2 = e.2.2 <;> simp [hf]
            have hpos : 0 < (U.filter (fun f => f.2.2 = e.2.2)).card :=
              Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heU, rfl⟩⟩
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
            have hmul : θ * (W.card : ℝ) * (((live U').card : ℝ) + 1) ≤
                θ * (W.card : ℝ) * ((live U).card : ℝ) :=
              mul_le_mul_of_nonneg_left hliveR (by positivity)
            linarith
  obtain ⟨T₁, hT₁sub, hT₁card, hT₁deg⟩ := hstep T₀.card T₀ rfl (Finset.Subset.refl _)
  refine ⟨T₁, hT₁sub, ?_, hT₁deg⟩
  have hlive_le : (live T₀).card ≤ W.card := by
    calc (live T₀).card ≤ W.attach.card := Finset.card_filter_le _ _
      _ = W.card := Finset.card_attach
  have hliveR : ((live T₀).card : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hlive_le
  have hmul : θ * (W.card : ℝ) * ((live T₀).card : ℝ) ≤ θ * (W.card : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hliveR (show 0 ≤ θ * (W.card : ℝ) by positivity)
    linarith [show θ * (W.card : ℝ) * (W.card : ℝ) = θ * (W.card : ℝ) ^ 2 by ring]
  linarith

private lemma explicitDisjoint_of_injOn_col {W : Finset ℝ²} {T : Finset (W × W × W)}
    (hInj : (T : Set (W × W × W)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    (hMem : ∀ e ∈ T, e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧ (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) :
    ExplicitDisjoint T := by
  refine ⟨?_, ?_, ?_⟩
  · intro a₁ b c a₂ h1 h2
    have hm1 := hMem _ h1
    have hm2 := hMem _ h2
    have hbc : (b : ℝ²) ≠ (c : ℝ²) := fun heq => hm1.2.1 (Subtype.ext heq)
    have hl1 : line[ℝ, (b : ℝ²), (c : ℝ²)] = line[ℝ, (a₁ : ℝ²), (b : ℝ²)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ _ _) hm1.2.2 hbc
    have hl2 : line[ℝ, (b : ℝ²), (c : ℝ²)] = line[ℝ, (a₂ : ℝ²), (b : ℝ²)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ _ _) hm2.2.2 hbc
    exact congrArg (fun t => t.1) (hInj h1 h2 (hl1.symm.trans hl2))
  · intro a b₁ c b₂ h1 h2
    have hm1 := hMem _ h1
    have hm2 := hMem _ h2
    have hac : (a : ℝ²) ≠ (c : ℝ²) := fun heq => hm1.1 (Subtype.ext heq)
    have hl1 : line[ℝ, (a : ℝ²), (c : ℝ²)] = line[ℝ, (a : ℝ²), (b₁ : ℝ²)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hm1.2.2 hac
    have hl2 : line[ℝ, (a : ℝ²), (c : ℝ²)] = line[ℝ, (a : ℝ²), (b₂ : ℝ²)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hm2.2.2 hac
    exact congrArg (fun t => t.2.1) (hInj h1 h2 (hl1.symm.trans hl2))
  · intro a b c₁ c₂ h1 h2
    exact congrArg (fun t => t.2.2) (hInj h1 h2 rfl)

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R3.H2 := by
  intro h1 h2 C η hη
  obtain ⟨N₁, hN₁⟩ := h1 η hη
  obtain ⟨d, c, hc, N₂, hN₂⟩ := h2 C η hη
  refine ⟨d, c, hc, max N₁ N₂, ?_⟩
  intro W B hW hcap hBW hBC A' hAcard hAprop
  let col3 (p q r : ℝ²) : Prop := (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0)
  let sec (p a b c d : ℝ²) : Prop := ¬ (col3 a b c ∧ col3 a b d) ∧ col3 a b p ∧ col3 c d p
  -- Step 1: Extract witnessing triple per line L ∈ A' injectively
  have hex : ∀ L ∈ A', ∃ e : W × W × W,
      (e.1 : ℝ²) ∈ W \ B ∧ (e.2.1 : ℝ²) ∈ W \ B ∧ (e.2.2 : ℝ²) ∈ W \ B ∧
      e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      L = line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧ (e.2.2 : ℝ²) ∈ L ∧
      ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²,
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) ⊆ B ∧
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12 ∧
        sec e.1 a₁ b₁ c₁ d₁ ∧ sec e.2.1 a₂ b₂ c₂ d₂ ∧ sec e.2.2 a₃ b₃ c₃ d₃ := by
    intro L hL
    obtain ⟨_, _, p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp₃L,
      a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, hsubB, hcard12,
      hne1, hp1a, hp1c, hne2, hp2a, hp2c, hne3, hp3a, hp3c⟩ := hAprop L hL
    obtain ⟨hab1, hcd1, hab2, hcd2, hab3, hcd3⟩ := pairs_ne_of_card12 hcard12
    refine ⟨(⟨p₁, (Finset.mem_sdiff.mp hp₁).1⟩, ⟨p₂, (Finset.mem_sdiff.mp hp₂).1⟩,
      ⟨p₃, (Finset.mem_sdiff.mp hp₃).1⟩), hp₁, hp₂, hp₃,
      fun h => h12 (congrArg Subtype.val h), fun h => h13 (congrArg Subtype.val h),
      fun h => h23 (congrArg Subtype.val h), hLeq, hp₃L,
      a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, hsubB, hcard12,
      secant_to_col3 hab1 hcd1 hne1 hp1a hp1c,
      secant_to_col3 hab2 hcd2 hne2 hp2a hp2c,
      secant_to_col3 hab3 hcd3 hne3 hp3a hp3c⟩
  let pick : {L // L ∈ A'} → W × W × W := fun L => Classical.choose (hex L.1 L.2)
  have hpick_spec := fun L : {L // L ∈ A'} => Classical.choose_spec (hex L.1 L.2)
  have hpick_inj : Function.Injective pick := by
    intro L₁ L₂ h
    have h1 : (L₁ : AffineSubspace ℝ ℝ²) = line[ℝ, ((pick L₁).1 : ℝ²), ((pick L₁).2.1 : ℝ²)] :=
      (hpick_spec L₁).2.2.2.2.2.2.1
    have h2 : (L₂ : AffineSubspace ℝ ℝ²) = line[ℝ, ((pick L₂).1 : ℝ²), ((pick L₂).2.1 : ℝ²)] :=
      (hpick_spec L₂).2.2.2.2.2.2.1
    rw [h] at h1
    exact Subtype.ext (h1.trans h2.symm)
  let T_all : Finset (W × W × W) := A'.attach.image pick
  have hT_all_card : T_all.card = A'.card := by
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_attach]
  have hT_all_inj : (T_all : Set (W × W × W)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) := by
    intro e₁ he₁ e₂ he₂ hline
    obtain ⟨L₁, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨L₂, _, rfl⟩ := Finset.mem_image.mp he₂
    have hL : L₁ = L₂ := Subtype.ext
      ((hpick_spec L₁).2.2.2.2.2.2.1.trans (hline.trans (hpick_spec L₂).2.2.2.2.2.2.1.symm))
    rw [hL]
  have hT_all_mem : ∀ e ∈ T_all,
      (e.1 : ℝ²) ∈ W \ B ∧ (e.2.1 : ℝ²) ∈ W \ B ∧ (e.2.2 : ℝ²) ∈ W \ B ∧
      e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ A' ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
      ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²,
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) ⊆ B ∧
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12 ∧
        sec e.1 a₁ b₁ c₁ d₁ ∧ sec e.2.1 a₂ b₂ c₂ d₂ ∧ sec e.2.2 a₃ b₃ c₃ d₃ := by
    intro e he
    obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨h1, h2, h3, h4, h5, h6, hLeq, hzL, h12⟩ := hpick_spec L
    exact ⟨h1, h2, h3, h4, h5, h6, hLeq ▸ L.2, hLeq ▸ hzL, h12⟩
  -- Step 2: 3-coloring + colored min-degree peeling + ExplicitDisjoint
  obtain ⟨cW, hc27⟩ := exists_three_coloring T_all (fun e he =>
    ⟨(hT_all_mem e he).2.2.2.1, (hT_all_mem e he).2.2.2.2.1, (hT_all_mem e he).2.2.2.2.2.1⟩)
  let T₀ : Finset (W × W × W) := T_all.filter (fun e => cW e.1 = 0 ∧ cW e.2.1 = 1 ∧ cW e.2.2 = 2)
  have hT₀sub : T₀ ⊆ T_all := Finset.filter_subset _ _
  have hcol₀ : ∀ e ∈ T₀, cW e.1 = 0 ∧ cW e.2.1 = 1 ∧ cW e.2.2 = 2 :=
    fun e he => (Finset.mem_filter.mp he).2
  have hT₀card : (η / 27) * (W.card : ℝ) ^ 2 ≤ (T₀.card : ℝ) := by
    have hA_eq : (T_all.card : ℝ) = (A'.card : ℝ) := by exact_mod_cast hT_all_card
    have hcR : (T_all.card : ℝ) ≤ 27 * (T₀.card : ℝ) := by exact_mod_cast hc27
    linarith
  obtain ⟨T₁, hT₁sub₀, hT₁peel, hdeg₁⟩ :=
    min_degree_peel_colored hcol₀ (θ := η / 54) (by positivity)
  have hT₁sub : T₁ ⊆ T_all := hT₁sub₀.trans hT₀sub
  have hT₁card : (η / 54) * (W.card : ℝ) ^ 2 ≤ (T₁.card : ℝ) := by linarith
  have hInj₁ : (T₁ : Set (W × W × W)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) :=
    hT_all_inj.mono (Finset.coe_subset.mpr hT₁sub)
  have hMem₁ := fun e he => hT_all_mem e (hT₁sub he)
  have hED₁ : ExplicitDisjoint T₁ :=
    explicitDisjoint_of_injOn_col hInj₁
      (fun e he => ⟨(hMem₁ e he).2.2.2.2.1, (hMem₁ e he).2.2.2.2.2.1, (hMem₁ e he).2.2.2.2.2.2.2.1⟩)
  have hcol₁ : ∃ col : W → Fin 3, ∀ e ∈ T₁, col e.1 = 0 ∧ col e.2.1 = 1 ∧ col e.2.2 = 2 :=
    ⟨cW, fun e he => hcol₀ e (hT₁sub₀ he)⟩
  -- Step 3: Coordinate translation of cap, injectivity, and 12-anchor triple properties
  have hcap_col : ∀ p ∈ W, ∀ q ∈ W, p ≠ q → (W.filter (fun z => col3 p q z)).card ≤ 4 := by
    intro p _ q _ hpq
    have hfilt : W.filter (fun z => col3 p q z) = W.filter (fun z => z ∈ line[ℝ, p, q]) := by
      ext z
      simp only [Finset.mem_filter, mem_line_iff_col3 hpq, col3]
    rw [hfilt]
    exact at_most_four_of_nonCollinear hcap p q
  have hInj_col : ∀ e ∈ T₁, ∀ f ∈ T₁,
      col3 e.1 e.2.1 f.1 → col3 e.1 e.2.1 f.2.1 → f = e := by
    intro e he f hf hc1 hc2
    have he12 : (e.1 : ℝ²) ≠ (e.2.1 : ℝ²) := fun h => (hMem₁ e he).2.2.2.1 (Subtype.ext h)
    have hf12 : (f.1 : ℝ²) ≠ (f.2.1 : ℝ²) := fun h => (hMem₁ f hf).2.2.2.1 (Subtype.ext h)
    have hf1L : (f.1 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := (mem_line_iff_col3 he12).mpr hc1
    have hf2L : (f.2.1 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := (mem_line_iff_col3 he12).mpr hc2
    have hline : line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)] = line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hf1L hf2L hf12
    exact hInj₁ hf he hline
  have hPts_col : ∀ e ∈ T₁, (e.1 : ℝ²) ∈ W \ B ∧ (e.2.1 : ℝ²) ∈ W \ B ∧ (e.2.2 : ℝ²) ∈ W \ B ∧
      e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧ col3 e.1 e.2.1 e.2.2 ∧
      (∀ q ∈ B, ¬ col3 e.1 e.2.1 q) ∧
      (∀ p ∈ W, ∀ q ∈ W, col3 e.1 e.2.1 p → col3 e.1 e.2.1 q → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) ∧
      ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²,
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) ⊆ B ∧
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12 ∧
        sec e.1 a₁ b₁ c₁ d₁ ∧ sec e.2.1 a₂ b₂ c₂ d₂ ∧ sec e.2.2 a₃ b₃ c₃ d₃ := by
    intro e he
    obtain ⟨hm1, hm2, hm3, h12, h13, h23, hLA, hzL, h12a⟩ := hMem₁ e he
    obtain ⟨hnotB, hob, _⟩ := hAprop _ hLA
    have he12 : (e.1 : ℝ²) ≠ (e.2.1 : ℝ²) := fun h => h12 (Subtype.ext h)
    refine ⟨hm1, hm2, hm3, h12, h13, h23, (mem_line_iff_col3 he12).mp hzL, ?_, ?_, h12a⟩
    · intro q hqB hcolq
      exact hnotB q hqB ((mem_line_iff_col3 he12).mpr hcolq)
    · intro p hpW q hqW hcp hcq hpq
      exact hob p hpW q hqW ((mem_line_iff_col3 he12).mpr hcp) ((mem_line_iff_col3 he12).mpr hcq) hpq
  obtain ⟨x₁, x₂, hx₁₂, hcodeg⟩ :=
    hN₁ W T₁ (le_trans (le_max_left N₁ N₂) hW) hED₁ hT₁card hcol₁
  exact hN₂ W B T₁ x₁ x₂ (le_trans (le_max_right N₁ N₂) hW) hcap_col hBW hBC hED₁ hT₁card
    hInj_col hPts_col hcol₁ hdeg₁ hx₁₂ hcodeg

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R3_H2_R2
