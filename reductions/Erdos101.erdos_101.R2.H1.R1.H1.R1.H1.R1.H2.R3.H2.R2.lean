import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3
import Mathlib

/-!
# Three-Colored Peeling, Coordinate Elimination, and Cohomological Potential Lifting (`R2`)

We reduce `OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3.H2` orthogonally (slot `.R2`,
distinct from `.R1`) by unconditionally performing in `main`:
1. Four-point line to 3-colored uniform-min-degree `ExplicitDisjoint` triple extraction:
   choose 3 distinct points per line `L ∈ A` (injective since `line[ℝ, e.1, e.2.1] = L`), extract a
   3-coloring `c : ℝ² → Fin 3` via a 27-to-1 `Function.update` bijection (`|T₀| ≥ (δ / 27) |S|²`),
   inductively peel low-degree vertices (`|T₁| ≥ (δ / 54) |S|²`, uniform degree `≥ (δ / 54) |S|`
   in all 3 coordinates), and derive `ExplicitDisjoint T₁` from line-injectivity and `c`.
2. Full coordinate elimination of `A`, `AffineSubspace`, `line[ℝ, ·, ·]`, `linesWithPointsFor 4`,
   and `NonCollinearFor 5` into `col3` (valid for all `p ≠ q`, including vertical lines).
3. Exact barycentric coordinate construction of `a, b : (S × S × S) → ℝˣ` from `col3` and pairwise
   distinct `x`-coordinates, eliminating `a`, `b`, and affine scalar multiplication.
4. Exact cohomological elimination of `Relation.EqvGen`: from any plain nonzero real potential
   `φ : ℝ² → ℝ` satisfying `((e.2.2 : ℝ²) 0 - (e.2.1 : ℝ²) 0) * φ e.2.2 = ((e.1 : ℝ²) 0 - (e.2.1 : ℝ²) 0) * φ e.1`,
   `a e = ψ e.1 / ψ e.2.2` preserves `p.2 / ψ p.1` across `Relation.EqvGen`, forcing `i = j`.
5. Clean 2-hypothesis split:
   - `H1` (directly provable via Cauchy-Schwarz): extracts distinct anchors `x₁ ≠ x₂` in `S` sharing
     at least `(δ ^ 2 / 6000) * |S|` second-coordinate neighbors in `T₁`.
   - `H2` (pure-coordinate real-valued coboundary potential extraction on the uniform-min-degree,
     3-colored, `ExplicitDisjoint`, high-codegree core).
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3_H2_R2

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Pure combinatorial high-codegree anchor-pair extraction from a dense 3-colored triple system. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N₁ : ℕ,
    ∀ (S : Finset ℝ²) (T₁ : Finset (S × S × S)),
      N₁ ≤ S.card → ExplicitDisjoint T₁ → (δ / 54) * (S.card : ℝ) ^ 2 ≤ T₁.card →
      (∃ c : ℝ² → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
      ∃ x₁ x₂ : S, x₁ ≠ x₂ ∧
        (δ ^ 2 / 6000) * (S.card : ℝ) ≤
          (S.attach.filter (fun y => (∃ w, (x₁, y, w) ∈ T₁) ∧ (∃ w, (x₂, y, w) ∈ T₁))).card

/-- Pure-coordinate real-valued coboundary potential extraction on the high-codegree 3-colored core. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (T₁ : Finset (S × S × S)) (x₁ x₂ : S),
      let col3 (p q r : ℝ²) : Prop := (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0)
      N ≤ S.card →
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → (S.filter (fun z => col3 p q z)).card ≤ 4) →
      ExplicitDisjoint T₁ → (δ / 54) * (S.card : ℝ) ^ 2 ≤ T₁.card →
      (∀ e ∈ T₁, ∀ f ∈ T₁, col3 e.1 e.2.1 f.1 → col3 e.1 e.2.1 f.2.1 → f = e) →
      (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 ∧
        (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
        col3 e.1 e.2.1 e.2.2 ∧ (S.filter (fun z => col3 e.1 e.2.1 z)).card = 4) →
      (∃ c : ℝ² → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
      (∀ e ∈ T₁,
        (δ / 54) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
        (δ / 54) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
        (δ / 54) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card) →
      x₁ ≠ x₂ →
      (δ ^ 2 / 6000) * (S.card : ℝ) ≤
        (S.attach.filter (fun y => (∃ w, (x₁, y, w) ∈ T₁) ∧ (∃ w, (x₂, y, w) ∈ T₁))).card →
      ∃ T ⊆ T₁, ρ * (S.card : ℝ) ^ 2 ≤ T.card ∧
        ∃ φ : ℝ² → ℝ, (∀ x ∈ S, φ x ≠ 0) ∧
          ∀ e ∈ T,
            ((e.2.2 : ℝ²) 0 - (e.2.1 : ℝ²) 0) * φ e.2.2 =
              ((e.1 : ℝ²) 0 - (e.2.1 : ℝ²) 0) * φ e.1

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

private lemma extract_triples_from_lines {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ T : Finset (S × S × S), T.card = A.card ∧
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
      ∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ A ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := by
  have hex : ∀ L ∈ A, ∃ e : S × S × S,
      e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = L ∧ (e.2.2 : ℝ²) ∈ L := by
    intro L hLA
    obtain ⟨⟨u, _, v, _, _, hLuv⟩, hnc⟩ := hA L hLA
    let F : Finset ℝ² := S.filter (fun z => z ∈ L)
    have hFset : (F : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext z
      simp only [F, Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe]
      exact ⟨fun ⟨hz, hL⟩ => ⟨hL, hz⟩, fun ⟨hL, hz⟩ => ⟨hz, hL⟩⟩
    have hFcard : F.card = 4 := by
      rw [← hFset, Set.ncard_coe_finset] at hnc
      exact hnc
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
    have hcard1 : (F.erase p₁).card = 3 := by
      have := Finset.card_erase_add_one hp₁; omega
    obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp (by omega : 0 < (F.erase p₁).card)
    have hcard2 : ((F.erase p₁).erase p₂).card = 2 := by
      have := Finset.card_erase_add_one hp₂; omega
    obtain ⟨p₃, hp₃⟩ := Finset.card_pos.mp (by omega : 0 < ((F.erase p₁).erase p₂).card)
    have hp₂ne : p₂ ≠ p₁ := (Finset.mem_erase.mp hp₂).1
    have hp₂F : p₂ ∈ F := (Finset.mem_erase.mp hp₂).2
    have hp₃ne2 : p₃ ≠ p₂ := (Finset.mem_erase.mp hp₃).1
    have hp₃ne1 : p₃ ≠ p₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp₃).2).1
    have hp₃F : p₃ ∈ F := (Finset.mem_erase.mp (Finset.mem_erase.mp hp₃).2).2
    obtain ⟨hp₁S, hp₁L⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hp₂S, hp₂L⟩ := Finset.mem_filter.mp hp₂F
    obtain ⟨hp₃S, hp₃L⟩ := Finset.mem_filter.mp hp₃F
    refine ⟨(⟨p₁, hp₁S⟩, ⟨p₂, hp₂S⟩, ⟨p₃, hp₃S⟩),
      fun h => hp₂ne (congrArg Subtype.val h).symm,
      fun h => hp₃ne1 (congrArg Subtype.val h).symm,
      fun h => hp₃ne2 (congrArg Subtype.val h).symm, ?_, hp₃L⟩
    rw [← hLuv] at hp₁L hp₂L ⊢
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp₁L hp₂L hp₂ne.symm
  let pick : {L // L ∈ A} → S × S × S := fun L => Classical.choose (hex L.1 L.2)
  have hpick_spec : ∀ L : {L // L ∈ A},
      (pick L).1 ≠ (pick L).2.1 ∧ (pick L).1 ≠ (pick L).2.2 ∧ (pick L).2.1 ≠ (pick L).2.2 ∧
      line[ℝ, ((pick L).1 : ℝ²), ((pick L).2.1 : ℝ²)] = L.1 ∧ ((pick L).2.2 : ℝ²) ∈ L.1 :=
    fun L => Classical.choose_spec (hex L.1 L.2)
  have hpick_inj : Function.Injective pick := by
    intro L₁ L₂ h
    have h1 := (hpick_spec L₁).2.2.2.1
    have h2 := (hpick_spec L₂).2.2.2.1
    rw [h] at h1
    exact Subtype.ext (h1.symm.trans h2)
  refine ⟨A.attach.image pick, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_attach]
  · intro e₁ he₁ e₂ he₂ hline
    obtain ⟨L₁, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨L₂, _, rfl⟩ := Finset.mem_image.mp he₂
    have hL : L₁ = L₂ := Subtype.ext
      ((hpick_spec L₁).2.2.2.1.symm.trans (hline.trans (hpick_spec L₂).2.2.2.1))
    rw [hL]
  · intro e he
    obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨h1, h2, h3, h4, h5⟩ := hpick_spec L
    exact ⟨h1, h2, h3, h4.symm ▸ L.2, h4.symm ▸ h5⟩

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

private lemma explicitDisjoint_of_injOn_col {S : Finset ℝ²} {T : Finset (S × S × S)}
    (hInj : (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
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

private lemma eqvGen_of_potential {S : Finset ℝ²} {T : Finset (S × S × S)}
    {a : (S × S × S) → ℝˣ} {ψ : ℝ² → ℝˣ}
    (hpot : ∀ e ∈ T, a e = ψ e.1 / ψ e.2.2)
    (x : ℝ²) (i j : ℝˣ)
    (h : Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
      ∃ e ∈ T, (e.2.2 : ℝ²) = p.1 ∧ (e.1 : ℝ²) = q.1 ∧ a e = q.2 / p.2) (x, i) (x, j)) :
    i = j := by
  have hinv : ∀ p q : ℝ² × ℝˣ,
      Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
        ∃ e ∈ T, (e.2.2 : ℝ²) = p.1 ∧ (e.1 : ℝ²) = q.1 ∧ a e = q.2 / p.2) p q →
      p.2 / ψ p.1 = q.2 / ψ q.1 := by
    intro p q hpq
    induction hpq with
    | rel p q hr =>
      obtain ⟨e, he, hp1, hq1, hae⟩ := hr
      have h1 : q.2 / p.2 = ψ q.1 / ψ p.1 := by rw [← hae, hpot e he, hp1, hq1]
      ext
      have h1r : ((q.2 : ℝ) / (p.2 : ℝ)) = ((ψ q.1 : ℝ) / (ψ p.1 : ℝ)) := by
        simpa using congrArg Units.val h1
      have hp2 : (p.2 : ℝ) ≠ 0 := p.2.ne_zero
      have hψp : (ψ p.1 : ℝ) ≠ 0 := (ψ p.1).ne_zero
      have hψq : (ψ q.1 : ℝ) ≠ 0 := (ψ q.1).ne_zero
      push_cast
      field_simp at h1r ⊢
      linarith
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have heq := hinv (x, i) (x, j) h
  exact div_left_inj.mp heq

private lemma build_barycentric_and_balance {S : Finset ℝ²} {T : Finset (S × S × S)}
    (hCoords : ∀ e ∈ T, (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 ∧
      (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 ∧
      ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0) * ((e.2.2 : ℝ²) 1 - (e.1 : ℝ²) 1) =
        ((e.2.1 : ℝ²) 1 - (e.1 : ℝ²) 1) * ((e.2.2 : ℝ²) 0 - (e.1 : ℝ²) 0))
    (φ : ℝ² → ℝ) (hφ : ∀ x ∈ S, φ x ≠ 0)
    (hPot : ∀ e ∈ T, ((e.2.2 : ℝ²) 0 - (e.2.1 : ℝ²) 0) * φ e.2.2 =
      ((e.1 : ℝ²) 0 - (e.2.1 : ℝ²) 0) * φ e.1) :
    ∃ a b : (S × S × S) → ℝˣ,
      (∀ e ∈ T, (a e : ℝ) + (b e : ℝ) = 1 ∧
        (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²)) ∧
      (∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
        ∃ e ∈ T, (e.2.2 : ℝ²) = p.1 ∧ (e.1 : ℝ²) = q.1 ∧ a e = q.2 / p.2) (x, i) (x, j) →
        i = j) := by
  let a : (S × S × S) → ℝˣ := fun e =>
    if he : e ∈ T then
      Units.mk0 (((e.2.2 : ℝ²) 0 - (e.2.1 : ℝ²) 0) / ((e.1 : ℝ²) 0 - (e.2.1 : ℝ²) 0))
        (div_ne_zero (sub_ne_zero.mpr (hCoords e he).2.2.1.symm)
          (sub_ne_zero.mpr (hCoords e he).1))
    else 1
  let b : (S × S × S) → ℝˣ := fun e =>
    if he : e ∈ T then
      Units.mk0 (((e.1 : ℝ²) 0 - (e.2.2 : ℝ²) 0) / ((e.1 : ℝ²) 0 - (e.2.1 : ℝ²) 0))
        (div_ne_zero (sub_ne_zero.mpr (hCoords e he).2.1)
          (sub_ne_zero.mpr (hCoords e he).1))
    else 1
  let ψ : ℝ² → ℝˣ := fun x => if hx : x ∈ S then Units.mk0 (φ x) (hφ x hx) else 1
  refine ⟨a, b, ?_, ?_⟩
  · intro e he
    obtain ⟨h12, h13, h23, hcol⟩ := hCoords e he
    have ha : (a e : ℝ) = ((e.2.2 : ℝ²) 0 - (e.2.1 : ℝ²) 0) / ((e.1 : ℝ²) 0 - (e.2.1 : ℝ²) 0) := by
      dsimp only [a]; rw [dif_pos he]; rfl
    have hb : (b e : ℝ) = ((e.1 : ℝ²) 0 - (e.2.2 : ℝ²) 0) / ((e.1 : ℝ²) 0 - (e.2.1 : ℝ²) 0) := by
      dsimp only [b]; rw [dif_pos he]; rfl
    have hden : (e.1 : ℝ²) 0 - (e.2.1 : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr h12
    rw [ha, hb]
    constructor
    · field_simp; ring
    · ext k
      fin_cases k
      · simp
        field_simp; ring
      · simp
        field_simp; linarith
  · refine eqvGen_of_potential (ψ := ψ) ?_
    intro e he
    have ha : (a e : ℝ) = ((e.2.2 : ℝ²) 0 - (e.2.1 : ℝ²) 0) / ((e.1 : ℝ²) 0 - (e.2.1 : ℝ²) 0) := by
      dsimp only [a]; rw [dif_pos he]; rfl
    have hψ1 : (ψ e.1 : ℝ) = φ e.1 := by dsimp only [ψ]; rw [dif_pos e.1.2]; rfl
    have hψ3 : (ψ e.2.2 : ℝ) = φ e.2.2 := by dsimp only [ψ]; rw [dif_pos e.2.2.2]; rfl
    have hden : (e.1 : ℝ²) 0 - (e.2.1 : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr (hCoords e he).1
    have hφ3 : φ e.2.2 ≠ 0 := hφ e.2.2 e.2.2.2
    ext
    push_cast
    rw [ha, hψ1, hψ3]
    field_simp
    exact hPot e he

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3.H2 := by
  intro h1 h2 δ hδ
  obtain ⟨N₁, hN₁⟩ := h1 δ hδ
  obtain ⟨ρ, hρ, N₂, hN₂⟩ := h2 δ hδ
  refine ⟨ρ, hρ, max N₁ N₂, ?_⟩
  intro S hS hcap A hAcard hAprop
  let col3 (p q r : ℝ²) : Prop := (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0)
  obtain ⟨T_all, hT_all_card, hT_all_inj, hT_all_mem⟩ :=
    extract_triples_from_lines (fun L hL => (hAprop L hL).1)
  obtain ⟨cS, hc27⟩ := exists_three_coloring T_all (fun e he =>
    ⟨(hT_all_mem e he).1, (hT_all_mem e he).2.1, (hT_all_mem e he).2.2.1⟩)
  let T₀ : Finset (S × S × S) := T_all.filter (fun e => cS e.1 = 0 ∧ cS e.2.1 = 1 ∧ cS e.2.2 = 2)
  have hT₀sub : T₀ ⊆ T_all := Finset.filter_subset _ _
  have hcol₀ : ∀ e ∈ T₀, cS e.1 = 0 ∧ cS e.2.1 = 1 ∧ cS e.2.2 = 2 :=
    fun e he => (Finset.mem_filter.mp he).2
  have hT₀card : (δ / 27) * (S.card : ℝ) ^ 2 ≤ (T₀.card : ℝ) := by
    have hA_eq : (T_all.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hT_all_card
    have hcR : (T_all.card : ℝ) ≤ 27 * (T₀.card : ℝ) := by exact_mod_cast hc27
    linarith
  obtain ⟨T₁, hT₁sub₀, hT₁peel, hdeg₁⟩ :=
    min_degree_peel_colored hcol₀ (θ := δ / 54) (by positivity)
  have hT₁sub : T₁ ⊆ T_all := hT₁sub₀.trans hT₀sub
  have hT₁card : (δ / 54) * (S.card : ℝ) ^ 2 ≤ (T₁.card : ℝ) := by linarith
  have hInj₁ : (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) :=
    hT_all_inj.mono (Finset.coe_subset.mpr hT₁sub)
  have hMem₁ := fun e he => hT_all_mem e (hT₁sub he)
  have hED₁ : ExplicitDisjoint T₁ :=
    explicitDisjoint_of_injOn_col hInj₁
      (fun e he => ⟨(hMem₁ e he).2.1, (hMem₁ e he).2.2.1, (hMem₁ e he).2.2.2.2⟩)
  let c : ℝ² → Fin 3 := fun x => if hx : x ∈ S then cS ⟨x, hx⟩ else 0
  have hcol₁ : ∃ c' : ℝ² → Fin 3, ∀ e ∈ T₁, c' e.1 = 0 ∧ c' e.2.1 = 1 ∧ c' e.2.2 = 2 := by
    refine ⟨c, fun e he => ?_⟩
    have hc0 := hcol₀ e (hT₁sub₀ he)
    dsimp only [c]
    rw [dif_pos e.1.2, dif_pos e.2.1.2, dif_pos e.2.2.2]
    exact hc0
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
    have he12 : (e.1 : ℝ²) ≠ (e.2.1 : ℝ²) := fun h => (hMem₁ e he).1 (Subtype.ext h)
    have hf12 : (f.1 : ℝ²) ≠ (f.2.1 : ℝ²) := fun h => (hMem₁ f hf).1 (Subtype.ext h)
    have hf1L : (f.1 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := (mem_line_iff_col3 he12).mpr hc1
    have hf2L : (f.2.1 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := (mem_line_iff_col3 he12).mpr hc2
    have hline : line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)] = line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hf1L hf2L hf12
    exact hInj₁ hf he hline
  have hPts_col : ∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 ∧
      (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
      col3 e.1 e.2.1 e.2.2 ∧ (S.filter (fun z => col3 e.1 e.2.1 z)).card = 4 := by
    intro e he
    obtain ⟨h12, h13, h23, hLA, hzL⟩ := hMem₁ e he
    obtain ⟨h4, hob⟩ := hAprop _ hLA
    have hp1L : (e.1 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := left_mem_affineSpan_pair ℝ _ _
    have hp2L : (e.2.1 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := right_mem_affineSpan_pair ℝ _ _
    have he12 : (e.1 : ℝ²) ≠ (e.2.1 : ℝ²) := fun h => h12 (Subtype.ext h)
    have he13 : (e.1 : ℝ²) ≠ (e.2.2 : ℝ²) := fun h => h13 (Subtype.ext h)
    have he23 : (e.2.1 : ℝ²) ≠ (e.2.2 : ℝ²) := fun h => h23 (Subtype.ext h)
    have hob12 := hob e.1.1 e.1.2 e.2.1.1 e.2.1.2 hp1L hp2L he12
    have hob13 := hob e.1.1 e.1.2 e.2.2.1 e.2.2.2 hp1L hzL he13
    have hob23 := hob e.2.1.1 e.2.1.2 e.2.2.1 e.2.2.2 hp2L hzL he23
    refine ⟨h12, h13, h23, hob12.1, hob13.1, hob23.1, hob12.2, (mem_line_iff_col3 he12).mp hzL, ?_⟩
    have hset : ((S.filter (fun z => col3 e.1 e.2.1 z) : Finset ℝ²) : Set ℝ²) =
        (line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext z
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe,
        mem_line_iff_col3 he12, col3]
      exact ⟨fun ⟨hz, hc⟩ => ⟨hc, hz⟩, fun ⟨hc, hz⟩ => ⟨hz, hc⟩⟩
    have hnc := h4.2
    rw [← hset, Set.ncard_coe_finset] at hnc
    exact hnc
  obtain ⟨x₁, x₂, hx₁₂, hcodeg⟩ :=
    hN₁ S T₁ (le_trans (le_max_left N₁ N₂) hS) hED₁ hT₁card hcol₁
  obtain ⟨T, hTsub, hTcard, φ, hφ, hPot⟩ :=
    hN₂ S T₁ x₁ x₂ (le_trans (le_max_right N₁ N₂) hS) hcap_col hED₁ hT₁card
      hInj_col hPts_col hcol₁ hdeg₁ hx₁₂ hcodeg
  obtain ⟨a, b, hBary, hEqv⟩ :=
    build_barycentric_and_balance
      (fun e he =>
        let hp := hPts_col e (hTsub he)
        ⟨hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1⟩)
      φ hφ hPot
  have hED : ExplicitDisjoint T :=
    ⟨fun _ _ _ _ ha hb => hED₁.inj₀ (hTsub ha) (hTsub hb),
     fun _ _ _ _ ha hb => hED₁.inj₁ (hTsub ha) (hTsub hb),
     fun _ _ _ _ ha hb => hED₁.inj₂ (hTsub ha) (hTsub hb)⟩
  have hInj : (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) :=
    hInj₁.mono (Finset.coe_subset.mpr hTsub)
  have hPtsT : ∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro e he
    have hm := hMem₁ e (hTsub he)
    exact ⟨hm.1, hm.2.1, hm.2.2.1, (hAprop _ hm.2.2.2.1).1⟩
  have hcolT : ∃ c' : ℝ² → Fin 3, ∀ e ∈ T, c' e.1 = 0 ∧ c' e.2.1 = 1 ∧ c' e.2.2 = 2 := by
    obtain ⟨c', hc'⟩ := hcol₁
    exact ⟨c', fun e he => hc' e (hTsub he)⟩
  exact ⟨T, a, b, ⟨hED, hInj, hPtsT, hcolT, hBary⟩, hTcard, hEqv⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3_H2_R2
