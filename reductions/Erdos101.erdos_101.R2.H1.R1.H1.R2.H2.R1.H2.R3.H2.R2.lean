import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R3
import Mathlib

/-!
# Minimum-Degree Peeling, Coordinate Elimination, and Decoupled Real Weighting (`R2`)

We reduce `OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R3.H2` orthogonally (slot `.R2`,
distinct from `.R1`) by unconditionally performing in `main`:
1. Colored 3-coordinate minimum-degree peeling on disjoint `(S1, S2, S3)`: extract `T₁ ⊆ T'` with
   `(ρ / 2) * |S|² ≤ |T₁|` and all three coordinate degrees `≥ (ρ / 2) * |S|`.
2. Pair-to-third uniqueness (`ExplicitDisjoint T₁`) from line-injectivity and disjointness of
   `S1, S2, S3`.
3. Full elimination of `NonCollinearFor 5`, `AffineSubspace`, `line[ℝ, ·, ·]`, and
   `linesWithPointsFor 4` into the coordinate determinant `col3` (valid for all `p ≠ q`, including
   vertical lines).
4. Complete elimination of `ℝˣ`, `∀ x ∈ S, s x ≠ 1`, `∀ t : ℝ`, and affine scalar multiplication
   `(1 - t) • x + t • y`: given plain nonzero real functions `f, g` on `S1`, `c` on `S2`, and `d`
   on `S3` satisfying the decoupled coordinate-ratio identities on `U`, finite rescaling
   `lam := 1 + ∑ x ∈ S1, |(g x)⁻¹|` enforces `|lam * g x| > 1` (hence `lam * g x ≠ 1`), allowing
   piecewise construction of `h, s : ℝ² → ℝˣ` on pairwise disjoint `S1, S2, S3`.
5. Clean 2-hypothesis split:
   - `H1` (directly provable via Cauchy-Schwarz): extracts distinct anchors `x₁ ≠ x₂` in `S` sharing
     at least `(ρ ^ 2 / 8) * |S|` second-coordinate neighbors in `T₁`.
   - `H2` (pure-coordinate decoupled real-valued weighting on the uniform-min-degree,
     `ExplicitDisjoint`, high-codegree core).
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R3_H2_R2

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Pure combinatorial high-codegree anchor-pair extraction from a dense `ExplicitDisjoint` family. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ N₁ : ℕ,
    ∀ (S : Finset ℝ²) (T₁ : Finset (S × S × S)),
      N₁ ≤ S.card → ExplicitDisjoint T₁ → (ρ / 2) * (S.card : ℝ) ^ 2 ≤ T₁.card →
      ∃ x₁ x₂ : S, x₁ ≠ x₂ ∧
        (ρ ^ 2 / 8) * (S.card : ℝ) ≤
          (S.attach.filter (fun y => (∃ w, (x₁, y, w) ∈ T₁) ∧ (∃ w, (x₂, y, w) ∈ T₁))).card

/-- Pure-coordinate decoupled real weighting on the uniform-min-degree high-codegree core. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ (S S1 S2 S3 : Finset ℝ²) (T₁ : Finset (S × S × S)) (x₁ x₂ : S),
      let col3 (p q r : ℝ²) : Prop := (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0)
      N ≤ S.card →
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → (S.filter (fun z => col3 p q z)).card ≤ 4) →
      S1 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧ Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
      ExplicitDisjoint T₁ → (ρ / 2) * (S.card : ℝ) ^ 2 ≤ T₁.card →
      (∀ e ∈ T₁, ∀ f ∈ T₁, col3 e.1 e.2.1 f.1 → col3 e.1 e.2.1 f.2.1 → f = e) →
      (∀ e ∈ T₁, (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
        col3 e.1 e.2.1 e.2.2 ∧ (S.filter (fun z => col3 e.1 e.2.1 z)).card = 4) →
      (∀ e ∈ T₁,
        (ρ / 2) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
        (ρ / 2) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
        (ρ / 2) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card) →
      x₁ ≠ x₂ →
      (ρ ^ 2 / 8) * (S.card : ℝ) ≤
        (S.attach.filter (fun y => (∃ w, (x₁, y, w) ∈ T₁) ∧ (∃ w, (x₂, y, w) ∈ T₁))).card →
      ∃ U ⊆ T₁, η * (S.card : ℝ) ^ 2 ≤ U.card ∧
        ∃ f g c d : ℝ² → ℝ,
          (∀ x ∈ S1, f x ≠ 0 ∧ g x ≠ 0) ∧ (∀ y ∈ S2, c y ≠ 0) ∧ (∀ z ∈ S3, d z ≠ 0) ∧
          ∀ e ∈ U,
            ((e.2.1 : ℝ²) 0 - (e.2.2 : ℝ²) 0) * d e.2.2 =
              ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0) * f e.1 ∧
            ((e.2.2 : ℝ²) 0 - (e.1 : ℝ²) 0) * d e.2.2 =
              ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0) * g e.1 * c e.2.1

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

private lemma explicitDisjoint_of_injOn {S S1 S2 S3 : Finset ℝ²} {T : Finset (S × S × S)}
    (hd13 : Disjoint S1 S3) (hd23 : Disjoint S2 S3)
    (hInj : (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    (hMem : ∀ e ∈ T, (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) :
    ExplicitDisjoint T := by
  refine ⟨?_, ?_, ?_⟩
  · intro a₁ b c a₂ h1 h2
    have hm1 := hMem _ h1
    have hm2 := hMem _ h2
    have hbc : (b : ℝ²) ≠ (c : ℝ²) := fun heq =>
      Finset.disjoint_left.mp hd23 hm1.2.1 (heq ▸ hm1.2.2.1)
    have hl1 : line[ℝ, (b : ℝ²), (c : ℝ²)] = line[ℝ, (a₁ : ℝ²), (b : ℝ²)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ _ _) hm1.2.2.2 hbc
    have hl2 : line[ℝ, (b : ℝ²), (c : ℝ²)] = line[ℝ, (a₂ : ℝ²), (b : ℝ²)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ _ _) hm2.2.2.2 hbc
    have heq := hInj h1 h2 (hl1.symm.trans hl2)
    exact congrArg (fun t => t.1) heq
  · intro a b₁ c b₂ h1 h2
    have hm1 := hMem _ h1
    have hm2 := hMem _ h2
    have hac : (a : ℝ²) ≠ (c : ℝ²) := fun heq =>
      Finset.disjoint_left.mp hd13 hm1.1 (heq ▸ hm1.2.2.1)
    have hl1 : line[ℝ, (a : ℝ²), (c : ℝ²)] = line[ℝ, (a : ℝ²), (b₁ : ℝ²)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hm1.2.2.2 hac
    have hl2 : line[ℝ, (a : ℝ²), (c : ℝ²)] = line[ℝ, (a : ℝ²), (b₂ : ℝ²)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hm2.2.2.2 hac
    have heq := hInj h1 h2 (hl1.symm.trans hl2)
    exact congrArg (fun t => t.2.1) heq
  · intro a b c₁ c₂ h1 h2
    have heq := hInj h1 h2 rfl
    exact congrArg (fun t => t.2.2) heq

private lemma min_degree_peel_disjoint {S S1 S2 S3 : Finset ℝ²} {T₀ : Finset (S × S × S)}
    (hd12 : Disjoint S1 S2) (hd13 : Disjoint S1 S3) (hd23 : Disjoint S2 S3)
    (hMem : ∀ e ∈ T₀, (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3)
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
        have hme := hMem e (hUsub heU)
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
            have hmf := hMem f (hUsub hfU)
            have hvne : v ≠ e.1 := by
              intro hve
              rcases hfv with h1 | h2 | h3
              · exact hfneq (h1.trans hve)
              · exact Finset.disjoint_left.mp hd12 hme.1 ((congrArg Subtype.val (h2.trans hve)) ▸ hmf.2.1)
              · exact Finset.disjoint_left.mp hd13 hme.1 ((congrArg Subtype.val (h3.trans hve)) ▸ hmf.2.2)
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
              have hmf := hMem f (hUsub hfU)
              have hvne : v ≠ e.2.1 := by
                intro hve
                rcases hfv with h1 | h2 | h3
                · exact Finset.disjoint_left.mp hd12 hmf.1 ((congrArg Subtype.val (h1.trans hve)).symm ▸ hme.2.1)
                · exact hfneq (h2.trans hve)
                · exact Finset.disjoint_left.mp hd23 hme.2.1 ((congrArg Subtype.val (h3.trans hve)) ▸ hmf.2.2)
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
              have hmf := hMem f (hUsub hfU)
              have hvne : v ≠ e.2.2 := by
                intro hve
                rcases hfv with h1 | h2 | h3
                · exact Finset.disjoint_left.mp hd13 hmf.1 ((congrArg Subtype.val (h1.trans hve)).symm ▸ hme.2.2)
                · exact Finset.disjoint_left.mp hd23 hmf.2.1 ((congrArg Subtype.val (h2.trans hve)).symm ▸ hme.2.2)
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

private lemma build_units_from_real_weights {S S1 S2 S3 : Finset ℝ²} {U : Finset (S × S × S)}
    (hd12 : Disjoint S1 S2) (hd13 : Disjoint S1 S3) (hd23 : Disjoint S2 S3)
    (hMem : ∀ e ∈ U, (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
      (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0)
    (f g c d : ℝ² → ℝ)
    (hfg : ∀ x ∈ S1, f x ≠ 0 ∧ g x ≠ 0) (hc : ∀ y ∈ S2, c y ≠ 0) (hd : ∀ z ∈ S3, d z ≠ 0)
    (hEq : ∀ e ∈ U,
      ((e.2.1 : ℝ²) 0 - (e.2.2 : ℝ²) 0) * d e.2.2 = ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0) * f e.1 ∧
      ((e.2.2 : ℝ²) 0 - (e.1 : ℝ²) 0) * d e.2.2 = ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0) * g e.1 * c e.2.1) :
    ∃ h s : ℝ² → ℝˣ, (∀ x ∈ S, s x ≠ 1) ∧
      ∀ e ∈ U, ∀ t : ℝ,
        (e.2.2 : ℝ²) = (1 - t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) →
        (h e.2.2 : ℝ) = (1 - (s e.1 : ℝ)) * (h e.1 : ℝ) + (s e.1 : ℝ) * (h e.2.1 : ℝ) ∧
        t * (h e.2.2 : ℝ) = (s e.1 : ℝ) * (h e.2.1 : ℝ) := by
  let lam : ℝ := 1 + ∑ x ∈ S1, |(g x)⁻¹|
  have hsum_nn : 0 ≤ ∑ x ∈ S1, |(g x)⁻¹| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  have hlam_ne1 : ∀ x ∈ S1, lam * g x ≠ 1 := by
    intro x hx heq
    have hle : |(g x)⁻¹| ≤ ∑ y ∈ S1, |(g y)⁻¹| :=
      Finset.single_le_sum (f := fun y => |(g y)⁻¹|) (fun y _ => abs_nonneg _) hx
    have hlt : |(g x)⁻¹| < lam := by dsimp only [lam]; linarith
    have hgx : 0 < |g x| := abs_pos.mpr (hfg x hx).2
    have h1 : 1 < lam * |g x| := by
      have hmul := mul_lt_mul_of_pos_right hlt hgx
      rw [abs_inv, inv_mul_cancel₀ (ne_of_gt hgx)] at hmul
      exact hmul
    have h2 : |lam * g x| = lam * |g x| := by rw [abs_mul, abs_of_pos hlam_pos]
    rw [heq, abs_one] at h2
    linarith
  let s : ℝ² → ℝˣ := fun x =>
    if hx : x ∈ S1 then Units.mk0 (lam * g x) (mul_ne_zero hlam_ne (hfg x hx).2) else -1
  let h : ℝ² → ℝˣ := fun x =>
    if hx1 : x ∈ S1 then
      Units.mk0 (f x / (1 - lam * g x))
        (div_ne_zero (hfg x hx1).1 (sub_ne_zero.mpr (Ne.symm (hlam_ne1 x hx1))))
    else if hx2 : x ∈ S2 then
      Units.mk0 (lam⁻¹ * c x) (mul_ne_zero (inv_ne_zero hlam_ne) (hc x hx2))
    else if hx3 : x ∈ S3 then
      Units.mk0 (d x) (hd x hx3)
    else 1
  refine ⟨h, s, ?_, ?_⟩
  · intro x _ heq
    have hval : (s x : ℝ) = 1 := congrArg Units.val heq
    dsimp only [s] at hval
    by_cases hx : x ∈ S1
    · rw [dif_pos hx] at hval
      exact hlam_ne1 x hx hval
    · rw [dif_neg hx] at hval
      norm_num at hval
  · intro e he t ht
    obtain ⟨hx1, hy2, hz3, hxy0⟩ := hMem e he
    obtain ⟨heq1, heq2⟩ := hEq e he
    have hy1 : (e.2.1 : ℝ²) ∉ S1 := Finset.disjoint_right.mp hd12 hy2
    have hz1 : (e.2.2 : ℝ²) ∉ S1 := Finset.disjoint_right.mp hd13 hz3
    have hz2 : (e.2.2 : ℝ²) ∉ S2 := Finset.disjoint_right.mp hd23 hz3
    have hsx : (s e.1 : ℝ) = lam * g e.1 := by dsimp only [s]; rw [dif_pos hx1]; rfl
    have hhx : (h e.1 : ℝ) = f e.1 / (1 - lam * g e.1) := by dsimp only [h]; rw [dif_pos hx1]; rfl
    have hhy : (h e.2.1 : ℝ) = lam⁻¹ * c e.2.1 := by
      dsimp only [h]; rw [dif_neg hy1, dif_pos hy2]; rfl
    have hhz : (h e.2.2 : ℝ) = d e.2.2 := by
      dsimp only [h]; rw [dif_neg hz1, dif_neg hz2, dif_pos hz3]; rfl
    have ht0 : (e.2.2 : ℝ²) 0 = (1 - t) * (e.1 : ℝ²) 0 + t * (e.2.1 : ℝ²) 0 := by
      have := congrArg (fun v : ℝ² => v 0) ht
      simpa using this
    have hΔ : (e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr hxy0.symm
    have h1mlam : 1 - lam * g e.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (hlam_ne1 e.1 hx1))
    rw [hsx, hhx, hhy, hhz]
    have ht_mul : t * ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0) = (e.2.2 : ℝ²) 0 - (e.1 : ℝ²) 0 := by linarith
    have h1mt_mul : (1 - t) * ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0) = (e.2.1 : ℝ²) 0 - (e.2.2 : ℝ²) 0 := by
      linarith
    constructor
    · apply mul_right_cancel₀ hΔ
      have hLHS : d e.2.2 * ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0) =
          ((e.2.1 : ℝ²) 0 - (e.2.2 : ℝ²) 0) * d e.2.2 + ((e.2.2 : ℝ²) 0 - (e.1 : ℝ²) 0) * d e.2.2 := by
        ring
      rw [hLHS, heq1, heq2, mul_div_cancel₀ _ h1mlam]
      field_simp
    · apply mul_right_cancel₀ hΔ
      have hLHS : t * d e.2.2 * ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0) =
          (t * ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0)) * d e.2.2 := by ring
      rw [hLHS, ht_mul, heq2]
      field_simp

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R3.H2 := by
  intro h1 h2 ρ hρ
  obtain ⟨N₁, hN₁⟩ := h1 ρ hρ
  obtain ⟨η, hη, N₂, hN₂⟩ := h2 ρ hρ
  refine ⟨η, hη, max N₁ N₂, ?_⟩
  intro S hS hcap S1 S2 S3 ⟨hS1, hS2, hS3, hd12, hd13, hd23⟩ T' hT'card hT'inj hT'mem
  let col3 (p q r : ℝ²) : Prop := (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0)
  obtain ⟨T₁, hT₁sub, hT₁peel, hdeg₁⟩ :=
    min_degree_peel_disjoint hd12 hd13 hd23
      (fun e he => ⟨(hT'mem e he).1, (hT'mem e he).2.1, (hT'mem e he).2.2.1⟩)
      (θ := ρ / 2) (by positivity)
  have hT₁card : (ρ / 2) * (S.card : ℝ) ^ 2 ≤ (T₁.card : ℝ) := by linarith
  have hInj₁ : (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) :=
    hT'inj.mono (Finset.coe_subset.mpr hT₁sub)
  have hMem₁ := fun e he => hT'mem e (hT₁sub he)
  have hED₁ : ExplicitDisjoint T₁ :=
    explicitDisjoint_of_injOn hd13 hd23 hInj₁
      (fun e he => ⟨(hMem₁ e he).1, (hMem₁ e he).2.1, (hMem₁ e he).2.2.1, (hMem₁ e he).2.2.2.2.1⟩)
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
    have he12 : (e.1 : ℝ²) ≠ (e.2.1 : ℝ²) := fun h =>
      (hMem₁ e he).2.2.2.2.2.1 (congrArg (fun v : ℝ² => v 0) h)
    have hf12 : (f.1 : ℝ²) ≠ (f.2.1 : ℝ²) := fun h =>
      (hMem₁ f hf).2.2.2.2.2.1 (congrArg (fun v : ℝ² => v 0) h)
    have hf1L : (f.1 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := (mem_line_iff_col3 he12).mpr hc1
    have hf2L : (f.2.1 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := (mem_line_iff_col3 he12).mpr hc2
    have hline : line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)] = line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hf1L hf2L hf12
    exact hInj₁ hf he hline
  have hPts_col : ∀ e ∈ T₁, (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
      (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
      col3 e.1 e.2.1 e.2.2 ∧ (S.filter (fun z => col3 e.1 e.2.1 z)).card = 4 := by
    intro e he
    obtain ⟨h1, h2, h3, h4, hzL, hx0, hx1⟩ := hMem₁ e he
    have he12 : (e.1 : ℝ²) ≠ (e.2.1 : ℝ²) := fun h => hx0 (congrArg (fun v : ℝ² => v 0) h)
    refine ⟨h1, h2, h3, hx0, hx1, (mem_line_iff_col3 he12).mp hzL, ?_⟩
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
    hN₁ S T₁ (le_trans (le_max_left N₁ N₂) hS) hED₁ hT₁card
  obtain ⟨U, hUsub, hUcard, f, g, c, d, hfg, hc, hd, hEq⟩ :=
    hN₂ S S1 S2 S3 T₁ x₁ x₂ (le_trans (le_max_right N₁ N₂) hS) hcap_col
      ⟨hS1, hS2, hS3, hd12, hd13, hd23⟩ hED₁ hT₁card hInj_col hPts_col hdeg₁ hx₁₂ hcodeg
  obtain ⟨h, s, hs1, hUeq⟩ :=
    build_units_from_real_weights hd12 hd13 hd23
      (fun e he => ⟨(hMem₁ e (hUsub he)).1, (hMem₁ e (hUsub he)).2.1,
        (hMem₁ e (hUsub he)).2.2.1, (hMem₁ e (hUsub he)).2.2.2.2.2.1⟩)
      f g c d hfg hc hd hEq
  exact ⟨U, hUsub.trans hT₁sub, hUcard, h, s, hs1, hUeq⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R3_H2_R2
