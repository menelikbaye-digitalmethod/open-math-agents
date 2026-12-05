import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R2
import Mathlib

/-!
# Melchior Off-Anchor Ordinary-Secant Core & Regime Excision (`R2.H1.R1.H1.R3.H2.R3.H3.R2.H2.R1`)

Previously we needed reciprocal affine co-weights `(u, t)` with center-ratio constancy on a dense
family `A` of sixteen-anchor-disjoint four-point lines of `W` at arbitrary `C : ℕ` and `0 < η`,
given only the cardinal inequality `(linesWithPointsFor 4 W).ncard ≤ (linesWithPointsFor 2 W).ncard`.

This file proves unconditionally in Lean:
1. Anchor-nonemptiness discharge of `C = 0` (`1 ≤ C`) and off-anchor Turán pair-packing bound
   `12 * A.card ≤ (W \ B).card * ((W \ B).card - 1) < W.card ^ 2`, unconditionally discharging
   the entire regime `η ≥ 1 / 12`.
2. Explicit `Finset` realization of `linesWithPointsFor 4 W` and `linesWithPointsFor 2 W` via
   `W.offDiag`, converting Melchior's `Set.ncard` premise into `A.card ≤ O_all.card`.
3. Anchor-incident ordinary-line bound `O_hit.card ≤ B.card * W.card ≤ (η / 2) * W.card ^ 2`
   (for `W.card ≥ ⌈16 * C / η ^ 2⌉ + 5`), extracting at least `(η / 2) * W.card ^ 2` ordinary
   two-point lines `O` completely disjoint from the anchor set `B`.
4. Symmetric directed off-anchor ordinary-secant bijection `E_ord.card = 2 * O.card ≥ η * W.card ^ 2`
   on `(W \ B).offDiag`, where every `(p, q) ∈ E_ord` satisfies `line[ℝ, p, q] ∩ W = {p, q}` and
   avoids `B`.

It now suffices to prove:
- `H1`: Iterative low-degree vertex-deletion core on symmetric directed pairs `E ⊆ V.offDiag`,
  retaining `(η / 2) * n ^ 2` pairs with minimum out-degree `≥ (η / 4) * n`.
- `H2`: Reciprocal co-weight extraction in `1 ≤ C` and `0 < η < 1 / 12` equipped with a
  high-minimum-degree off-anchor ordinary-secant core `(U, E')` on `W \ B`.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R2_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped Classical BigOperators

/-- Minimum-degree induced subgraph extraction on symmetric off-diagonal directed pairs:
from at least `η * n ^ 2` symmetric directed pairs in `V.offDiag` (`V.card ≤ n`), extract a
vertex subset `U ⊆ V` retaining `(η / 2) * n ^ 2` induced directed pairs where every `v ∈ U`
has out-degree at least `(η / 4) * n` inside `U`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ (n : ℕ) (V : Finset ℝ²) (E : Finset (ℝ² × ℝ²)),
    V.card ≤ n → E ⊆ V.offDiag → (∀ p q, (p, q) ∈ E → (q, p) ∈ E) →
    η * (n : ℝ) ^ 2 ≤ (E.card : ℝ) →
    ∃ U ⊆ V,
      let E' := E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)
      (η / 2) * (n : ℝ) ^ 2 ≤ (E'.card : ℝ) ∧
      ∀ v ∈ U, (η / 4) * (n : ℝ) ≤ ((E'.filter (fun e => e.1 = v)).card : ℝ)

/-- Reciprocal co-weight extraction in the non-vacuous regime `1 ≤ C` and `0 < η < 1 / 12`,
equipped with an explicit high-minimum-degree off-anchor ordinary-secant core `(U, E')`. -/
def H2 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∀ η : ℝ, 0 < η → η < 1 / 12 → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
  ∀ W B U : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
  B ⊆ W → (B.card : ℝ)^2 ≤ (C : ℝ) * W.card → U ⊆ W \ B →
  ∀ E' : Finset (ℝ² × ℝ²), E' ⊆ U.offDiag → (η / 2) * (W.card : ℝ)^2 ≤ E'.card →
  (∀ v ∈ U, (η / 4) * (W.card : ℝ) ≤ (E'.filter (fun e => e.1 = v)).card) →
  (∀ e ∈ E', (∀ b ∈ B, b ∉ line[ℝ, e.1, e.2]) ∧
    ∀ r ∈ W, r ∈ line[ℝ, e.1, e.2] → r = e.1 ∨ r = e.2) →
  ∀ A : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ)^2 ≤ A.card →
  (∀ T₀ : Finset (W × W × W), (T₀ : Set (W × W × W)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    η * (W.card : ℝ)^2 ≤ T₀.card → ∀ x : W, (T₀.filter (fun e => e.1 = x)).card ≤ W.card) →
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q ∈ B, q ∉ L) ∧
    ∃ p : Fin 4 → ℝ², Function.Injective p ∧ (∀ i, p i ∈ W \ B ∧ p i ∈ L) ∧
      ∃ g : Fin 4 → Fin 4 → ℝ², (∀ i j, g i j ∈ B) ∧
        (Finset.univ.image (fun ij : Fin 4 × Fin 4 => g ij.1 ij.2)).card = 16 ∧
        ∀ i : Fin 4, line[ℝ, g i 0, g i 1] ≠ line[ℝ, g i 2, g i 3] ∧
          p i ∈ line[ℝ, g i 0, g i 1] ∧ p i ∈ line[ℝ, g i 2, g i 3]) →
  ∃ T : Finset (W × W × W), ExplicitDisjoint T ∧ ρ * (W.card : ℝ)^2 ≤ T.card ∧
    (T : Set (W × W × W)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
    (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ A) ∧
    ∃ u : ℝ² → ℝˣ, ∃ t : (W × W × W) → ℝ,
      (∀ e ∈ T, (e.2.2 : ℝ²) = (1 - t e) • (e.1 : ℝ²) + (t e) • (e.2.1 : ℝ²) ∧
        (u (e.2.2 : ℝ²) : ℝ) = (1 - t e) * (u (e.1 : ℝ²) : ℝ) + (t e) * (u (e.2.1 : ℝ²) : ℝ)) ∧
      (∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁.1 = e₂.1 →
        t e₁ * (u (e₁.2.1 : ℝ²) : ℝ) * (u (e₂.2.2 : ℝ²) : ℝ) =
          t e₂ * (u (e₂.2.1 : ℝ²) : ℝ) * (u (e₁.2.2 : ℝ²) : ℝ))

lemma line_eq_of_mem_pair {a b p q : ℝ²} (hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) :
    line[ℝ, p, q] = line[ℝ, a, b] := by
  have hle : line[ℝ, p, q] ≤ line[ℝ, a, b] := affineSpan_pair_le_of_mem_of_mem hp hq
  refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ ⟨p, left_mem_affineSpan_pair ℝ p q⟩ hle
  apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
  rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair,
    finrank_span_singleton (vsub_ne_zero.mpr hpq), finrank_span_singleton (vsub_ne_zero.mpr hab)]

lemma line_comm (p q : ℝ²) : line[ℝ, p, q] = line[ℝ, q, p] := by
  rw [Set.pair_comm]

lemma filter_card_eq_ncard (W : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    (W.filter (fun p => p ∈ L)).card = ((L : Set ℝ²) ∩ (W : Set ℝ²)).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp [and_comm]

lemma finset_lines_coe_eq (W : Finset ℝ²) (k : ℕ) :
    (((W.offDiag.image (fun p => line[ℝ, p.1, p.2])).filter
        (fun L => (W.filter (fun p => p ∈ L)).card = k) : Finset (AffineSubspace ℝ ℝ²)) :
        Set (AffineSubspace ℝ ℝ²)) =
      linesWithPointsFor k (W : Set ℝ²) := by
  ext L
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_image, Finset.mem_offDiag,
    EuclideanGeometry.linesWithPointsFor, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨p, q⟩, ⟨hp, hq, hpq⟩, rfl⟩, hcard⟩
    refine ⟨⟨p, hp, q, hq, hpq, rfl⟩, ?_⟩
    rw [← filter_card_eq_ncard]
    exact hcard
  · rintro ⟨⟨p, hp, q, hq, hpq, rfl⟩, hncard⟩
    refine ⟨⟨(p, q), ⟨hp, hq, hpq⟩, rfl⟩, ?_⟩
    rw [filter_card_eq_ncard]
    exact hncard

lemma off_anchor_turan_four {W B : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q ∈ B, q ∉ L)) :
    12 * A.card ≤ (W \ B).card * ((W \ B).card - 1) := by
  have c4 : ∀ L ∈ A, ((W \ B).filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have h1 := (hA L hL).1
    have h2 := (hA L hL).2
    have heq : (W \ B).filter (fun p => p ∈ L) = W.filter (fun p => p ∈ L) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun ⟨⟨hpW, _⟩, hpL⟩ => ⟨hpW, hpL⟩,
        fun ⟨hpW, hpL⟩ => ⟨⟨hpW, fun hpB => h2 p hpB hpL⟩, hpL⟩⟩
    rw [heq, filter_card_eq_ncard]
    simp only [EuclideanGeometry.linesWithPointsFor, Set.mem_ofPred_eq] at h1
    exact h1.2
  have hsub : A.biUnion (fun L => ((W \ B).filter (fun p => p ∈ L)).offDiag) ⊆ (W \ B).offDiag := by
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_filter] at hx ⊢
    obtain ⟨L, -, hx1, hx2, hne⟩ := hx
    exact ⟨hx1.1, hx2.1, hne⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion (by
      intro L₁ h1 L₂ h2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_offDiag, Finset.mem_filter] at hx hy
      have hL1 := (hA L₁ (Finset.mem_coe.mp h1)).1
      have hL2 := (hA L₂ (Finset.mem_coe.mp h2)).1
      simp only [EuclideanGeometry.linesWithPointsFor, Set.mem_ofPred_eq] at hL1 hL2
      obtain ⟨⟨a₁, -, b₁, -, hab₁, rfl⟩, -⟩ := hL1
      obtain ⟨⟨a₂, -, b₂, -, hab₂, rfl⟩, -⟩ := hL2
      exact hne ((line_eq_of_mem_pair hab₁ hx.2.2 hx.1.2 hx.2.1.2).symm.trans
        (line_eq_of_mem_pair hab₂ hx.2.2 hy.1.2 hy.2.1.2))),
    Finset.offDiag_card] at hc
  have hs : ∑ L ∈ A, (((W \ B).filter (fun p => p ∈ L)).offDiag).card = ∑ _L ∈ A, 12 :=
    Finset.sum_congr rfl (fun L hL => by rw [Finset.offDiag_card, c4 L hL])
  rw [hs, Finset.sum_const, smul_eq_mul] at hc
  have hrhs : (W \ B).card * (W \ B).card - (W \ B).card = (W \ B).card * ((W \ B).card - 1) := by
    rcases (W \ B).card with _ | m
    · simp
    · simp [Nat.mul_succ]
  omega

lemma ordinary_hit_anchor_bound {W B : Finset ℝ²} (hBW : B ⊆ W) :
    let O_all := (W.offDiag.image (fun p => line[ℝ, p.1, p.2])).filter
      (fun L => (W.filter (fun p => p ∈ L)).card = 2)
    ((O_all.filter (fun L => ¬ ∀ b ∈ B, b ∉ L)).card) ≤ B.card * W.card := by
  intro O_all
  have hsub : O_all.filter (fun L => ¬ ∀ b ∈ B, b ∉ L) ⊆
      (B ×ˢ W).image (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2]) := by
    intro L hL
    obtain ⟨hLO, hhit⟩ := Finset.mem_filter.mp hL
    push Not at hhit
    obtain ⟨b, hbB, hbL⟩ := hhit
    obtain ⟨hdet, hcard2⟩ := Finset.mem_filter.mp hLO
    obtain ⟨⟨a₁, a₂⟩, ha12, rfl⟩ := Finset.mem_image.mp hdet
    have ha_ne : a₁ ≠ a₂ := (Finset.mem_offDiag.mp ha12).2.2
    have hb_mem : b ∈ W.filter (fun p => p ∈ line[ℝ, a₁, a₂]) :=
      Finset.mem_filter.mpr ⟨hBW hbB, hbL⟩
    have herase_card : ((W.filter (fun p => p ∈ line[ℝ, a₁, a₂])).erase b).card = 1 := by
      rw [Finset.card_erase_of_mem hb_mem, hcard2]
    obtain ⟨q, hq_erase⟩ := Finset.card_pos.mp (by omega : 0 < ((W.filter (fun p => p ∈ line[ℝ, a₁, a₂])).erase b).card)
    obtain ⟨hq_ne_b, hq_filt⟩ := Finset.mem_erase.mp hq_erase
    obtain ⟨hqW, hqL⟩ := Finset.mem_filter.mp hq_filt
    refine Finset.mem_image.mpr ⟨(b, q), Finset.mem_product.mpr ⟨hbB, hqW⟩, ?_⟩
    exact line_eq_of_mem_pair ha_ne hq_ne_b.symm hbL hqL
  calc
    (O_all.filter (fun L => ¬ ∀ b ∈ B, b ∉ L)).card ≤
        ((B ×ˢ W).image (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2])).card :=
      Finset.card_le_card hsub
    _ ≤ (B ×ˢ W).card := Finset.card_image_le
    _ = B.card * W.card := Finset.card_product B W

lemma ordinary_secant_edges_props {W B : Finset ℝ²} :
    let O_all := (W.offDiag.image (fun p => line[ℝ, p.1, p.2])).filter
      (fun L => (W.filter (fun p => p ∈ L)).card = 2)
    let O := O_all.filter (fun L => ∀ b ∈ B, b ∉ L)
    let E_ord := ((W \ B).offDiag).filter (fun pq => line[ℝ, pq.1, pq.2] ∈ O)
    (∀ p q, (p, q) ∈ E_ord → (q, p) ∈ E_ord) ∧
    E_ord.card = 2 * O.card ∧
    (∀ e ∈ E_ord, (∀ b ∈ B, b ∉ line[ℝ, e.1, e.2]) ∧
      ∀ r ∈ W, r ∈ line[ℝ, e.1, e.2] → r = e.1 ∨ r = e.2) := by
  intro O_all O E_ord
  refine ⟨?_, ?_, ?_⟩
  · intro p q hpq
    obtain ⟨hod, hLO⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hod
    refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hq, hp, hne.symm⟩, ?_⟩
    rw [line_comm q p]
    exact hLO
  · have hbi : E_ord = O.biUnion (fun L => ((W \ B).filter (fun p => p ∈ L)).offDiag) := by
      ext ⟨p, q⟩
      simp only [E_ord, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨hp, hq, hne⟩, hLO⟩
        exact ⟨line[ℝ, p, q], hLO, ⟨hp, left_mem_affineSpan_pair ℝ p q⟩,
          ⟨hq, right_mem_affineSpan_pair ℝ p q⟩, hne⟩
      · rintro ⟨L, hLO, ⟨hp, hpL⟩, ⟨hq, hqL⟩, hne⟩
        obtain ⟨hLO_all, _⟩ := Finset.mem_filter.mp hLO
        obtain ⟨hdet, _⟩ := Finset.mem_filter.mp hLO_all
        obtain ⟨⟨a₁, a₂⟩, ha12, rfl⟩ := Finset.mem_image.mp hdet
        have ha_ne : a₁ ≠ a₂ := (Finset.mem_offDiag.mp ha12).2.2
        have hEq : line[ℝ, p, q] = line[ℝ, a₁, a₂] := line_eq_of_mem_pair ha_ne hne hpL hqL
        exact ⟨⟨hp, hq, hne⟩, hEq ▸ hLO⟩
    rw [hbi, Finset.card_biUnion]
    · have hs : ∑ L ∈ O, (((W \ B).filter (fun p => p ∈ L)).offDiag).card = ∑ _L ∈ O, 2 := by
        refine Finset.sum_congr rfl fun L hLO => ?_
        obtain ⟨hLO_all, hnoB⟩ := Finset.mem_filter.mp hLO
        obtain ⟨_, hcard2⟩ := Finset.mem_filter.mp hLO_all
        have heq : (W \ B).filter (fun p => p ∈ L) = W.filter (fun p => p ∈ L) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨fun ⟨⟨hxW, _⟩, hxL⟩ => ⟨hxW, hxL⟩,
            fun ⟨hxW, hxL⟩ => ⟨⟨hxW, fun hxB => hnoB x hxB hxL⟩, hxL⟩⟩
        rw [Finset.offDiag_card, heq, hcard2]
      rw [hs, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    · intro L₁ h1 L₂ h2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨p, q⟩ hx hy
      simp only [Finset.mem_offDiag, Finset.mem_filter] at hx hy
      obtain ⟨h1_all, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
      obtain ⟨h2_all, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
      obtain ⟨⟨a₁, b₁⟩, hab₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1_all).1
      obtain ⟨⟨a₂, b₂⟩, hab₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2_all).1
      exact hne ((line_eq_of_mem_pair (Finset.mem_offDiag.mp hab₁).2.2 hx.2.2 hx.1.2 hx.2.1.2).symm.trans
        (line_eq_of_mem_pair (Finset.mem_offDiag.mp hab₂).2.2 hx.2.2 hy.1.2 hy.2.1.2))
  · rintro ⟨p, q⟩ he
    obtain ⟨hod, hLO⟩ := Finset.mem_filter.mp he
    obtain ⟨hpWB, hqWB, hpq_ne⟩ := Finset.mem_offDiag.mp hod
    obtain ⟨hLO_all, hnoB⟩ := Finset.mem_filter.mp hLO
    obtain ⟨_, hcard2⟩ := Finset.mem_filter.mp hLO_all
    refine ⟨hnoB, fun r hrW hrL => ?_⟩
    have hpair_sub : ({p, q} : Finset ℝ²) ⊆ W.filter (fun x => x ∈ line[ℝ, p, q]) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxq
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hpWB).1, left_mem_affineSpan_pair ℝ _ _⟩
      · rw [Finset.mem_singleton.mp hxq]
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hqWB).1, right_mem_affineSpan_pair ℝ _ _⟩
    have hpair_card : ({p, q} : Finset ℝ²).card = 2 := Finset.card_pair hpq_ne
    have hEq_set : ({p, q} : Finset ℝ²) = W.filter (fun x => x ∈ line[ℝ, p, q]) :=
      Finset.eq_of_subset_of_card_le hpair_sub (by rw [hpair_card]; exact hcard2.le)
    have hr_mem : r ∈ ({p, q} : Finset ℝ²) := hEq_set ▸ Finset.mem_filter.mpr ⟨hrW, hrL⟩
    rcases Finset.mem_insert.mp hr_mem with rfl | hrq
    · exact Or.inl rfl
    · exact Or.inr (Finset.mem_singleton.mp hrq)

lemma pack_sixteen_anchors {B L_set : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    {p₁ p₂ p₃ p₄ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ a₄ b₄ c₄ d₄ : ℝ²}
    (hp1 : p₁ ∈ L_set) (hp2 : p₂ ∈ L_set) (hp3 : p₃ ∈ L_set) (hp4 : p₄ ∈ L_set)
    (hpcard : ({p₁, p₂, p₃, p₄} : Finset ℝ²).card = 4)
    (hp1L : p₁ ∈ L) (hp2L : p₂ ∈ L) (hp3L : p₃ ∈ L) (hp4L : p₄ ∈ L)
    (hsubB : ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²) ⊆ B)
    (hcard16 : ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²).card = 16)
    (hl1 : line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁])
    (hl2 : line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂])
    (hl3 : line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃])
    (hl4 : line[ℝ, a₄, b₄] ≠ line[ℝ, c₄, d₄] ∧ p₄ ∈ line[ℝ, a₄, b₄] ∧ p₄ ∈ line[ℝ, c₄, d₄]) :
    ∃ p : Fin 4 → ℝ², Function.Injective p ∧ (∀ i, p i ∈ L_set ∧ p i ∈ L) ∧
      ∃ g : Fin 4 → Fin 4 → ℝ², (∀ i j, g i j ∈ B) ∧
        (Finset.univ.image (fun ij : Fin 4 × Fin 4 => g ij.1 ij.2)).card = 16 ∧
        ∀ i : Fin 4, line[ℝ, g i 0, g i 1] ≠ line[ℝ, g i 2, g i 3] ∧
          p i ∈ line[ℝ, g i 0, g i 1] ∧ p i ∈ line[ℝ, g i 2, g i 3] := by
  let p : Fin 4 → ℝ² := ![p₁, p₂, p₃, p₄]
  have hp_sub : ({p₁, p₂, p₃, p₄} : Finset ℝ²) ⊆ Finset.univ.image p := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
  have hp_card_img : (Finset.univ.image p).card = (Finset.univ : Finset (Fin 4)).card :=
    le_antisymm Finset.card_image_le (by
      have := Finset.card_le_card hp_sub
      rw [hpcard] at this
      simpa using this)
  have hp_inj : Function.Injective p := by
    intro i j hij
    exact (Finset.card_image_iff (s := Finset.univ)).mp hp_card_img
      (Finset.mem_coe.mpr (Finset.mem_univ i)) (Finset.mem_coe.mpr (Finset.mem_univ j)) hij
  let g : Fin 4 → Fin 4 → ℝ² := fun i =>
    match i with
    | 0 => ![a₁, b₁, c₁, d₁]
    | 1 => ![a₂, b₂, c₂, d₂]
    | 2 => ![a₃, b₃, c₃, d₃]
    | 3 => ![a₄, b₄, c₄, d₄]
  have hg_sub : ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²) ⊆
      Finset.univ.image (fun ij : Fin 4 × Fin 4 => g ij.1 ij.2) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨(0, 0), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨(0, 1), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨(0, 2), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨(0, 3), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨(1, 0), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨(1, 1), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨(1, 2), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨(1, 3), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨(2, 0), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨(2, 1), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨(2, 2), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨(2, 3), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨(3, 0), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨(3, 1), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨(3, 2), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨(3, 3), Finset.mem_univ _, rfl⟩
  have hg_B : ∀ i j, g i j ∈ B := by
    intro i j
    apply hsubB
    fin_cases i <;> fin_cases j <;> simp [g]
  have hg_card : (Finset.univ.image (fun ij : Fin 4 × Fin 4 => g ij.1 ij.2)).card = 16 := by
    apply le_antisymm
    · exact Finset.card_image_le.trans (by decide)
    · have := Finset.card_le_card hg_sub
      rwa [hcard16] at this
  refine ⟨p, hp_inj, ?_, g, hg_B, hg_card, ?_⟩
  · intro i; fin_cases i <;> dsimp [p] <;> exact ⟨by assumption, by assumption⟩
  · intro i; fin_cases i <;> dsimp [p, g] <;> assumption

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R2.H2 := by
  intro hCore hMain C η hη
  by_cases hC0 : C = 0
  · refine ⟨1, zero_lt_one, 1, ?_⟩
    intro W B hW1 _ _ _ hBsq A hAcard _ _ hA
    exfalso
    have hWpos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hW1))
    have hApos : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (by positivity) hAcard
    have hAnon : A.Nonempty := Finset.card_pos.mp (by exact_mod_cast hApos)
    obtain ⟨L, hLA⟩ := hAnon
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄, hsubB, hcard16, _⟩ := hA L hLA
    have h16_le_B : 16 ≤ B.card := hcard16 ▸ Finset.card_le_card hsubB
    have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast (by omega : 0 < B.card)
    have hB0 : (B.card : ℝ) ^ 2 ≤ 0 := by simpa [hC0] using hBsq
    have hBpos_sq : 0 < (B.card : ℝ) ^ 2 := sq_pos_of_pos hB_pos
    linarith
  · have hC1 : 1 ≤ C := Nat.one_le_iff_ne_zero.mpr hC0
    by_cases hη_hi : 1 / 12 ≤ η
    · refine ⟨1, zero_lt_one, 1, ?_⟩
      intro W B hW1 _ _ _ _ A hAcard _ _ hA
      exfalso
      have hturan : 12 * A.card ≤ (W \ B).card * ((W \ B).card - 1) :=
        off_anchor_turan_four (fun L hL => ⟨(hA L hL).1, (hA L hL).2.1⟩)
      have hWB_le : (W \ B).card ≤ W.card := Finset.card_le_card Finset.sdiff_subset
      have hmul_lt : (W \ B).card * ((W \ B).card - 1) < W.card * W.card := by
        rcases eq_or_ne (W \ B).card 0 with hz | hnz
        · rw [hz, zero_mul]; exact Nat.mul_pos hW1 hW1
        · calc
            (W \ B).card * ((W \ B).card - 1) < (W \ B).card * (W \ B).card :=
              Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.pos_of_ne_zero hnz) zero_lt_one) (Nat.pos_of_ne_zero hnz)
            _ ≤ W.card * W.card := Nat.mul_le_mul hWB_le hWB_le
      have h12A_lt : (12 : ℝ) * (A.card : ℝ) < (W.card : ℝ) ^ 2 := by
        have hnat : 12 * A.card < W.card * W.card := lt_of_le_of_lt hturan hmul_lt
        have hreal : ((12 * A.card : ℕ) : ℝ) < ((W.card * W.card : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hreal
        linarith [show (W.card : ℝ) * (W.card : ℝ) = (W.card : ℝ) ^ 2 by ring]
      have hWsq_pos : 0 ≤ (W.card : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    · have hη_hi : η < 1 / 12 := lt_of_not_ge hη_hi
      obtain ⟨ρ, hρ, N₁, hStep⟩ := hMain C hC1 η hη hη_hi
      let N₀ : ℕ := Nat.ceil (16 * (C : ℝ) / η ^ 2) + 5
      refine ⟨ρ, hρ, max N₁ N₀, ?_⟩
      intro W B hWN h5 hMel hBW hBsq A hAcard _ hCap hA
      have hWN1 : N₁ ≤ W.card := (le_max_left N₁ N₀).trans hWN
      have hWN0 : N₀ ≤ W.card := (le_max_right N₁ N₀).trans hWN
      have hW5 : 5 ≤ W.card := by dsimp [N₀] at hWN0; omega
      let L4 := (W.offDiag.image (fun p => line[ℝ, p.1, p.2])).filter
        (fun L => (W.filter (fun p => p ∈ L)).card = 4)
      let O_all := (W.offDiag.image (fun p => line[ℝ, p.1, p.2])).filter
        (fun L => (W.filter (fun p => p ∈ L)).card = 2)
      have hL4_ncard : L4.card = (linesWithPointsFor 4 (W : Set ℝ²)).ncard := by
        rw [← Set.ncard_coe_finset L4, finset_lines_coe_eq W 4]
      have hOall_ncard : O_all.card = (linesWithPointsFor 2 (W : Set ℝ²)).ncard := by
        rw [← Set.ncard_coe_finset O_all, finset_lines_coe_eq W 2]
      have hA_sub_L4 : A ⊆ L4 := by
        intro L hLA
        have hL_in : L ∈ (L4 : Set (AffineSubspace ℝ ℝ²)) := by
          rw [finset_lines_coe_eq W 4]
          exact (hA L hLA).1
        exact Finset.mem_coe.mp hL_in
      have hA_le_Oall : A.card ≤ O_all.card := by
        calc
          A.card ≤ L4.card := Finset.card_le_card hA_sub_L4
          _ = (linesWithPointsFor 4 (W : Set ℝ²)).ncard := hL4_ncard
          _ ≤ (linesWithPointsFor 2 (W : Set ℝ²)).ncard := hMel hW5
          _ = O_all.card := hOall_ncard.symm
      let O := O_all.filter (fun L => ∀ b ∈ B, b ∉ L)
      let O_hit := O_all.filter (fun L => ¬ ∀ b ∈ B, b ∉ L)
      have hpart : O.card + O_hit.card = O_all.card :=
        Finset.card_filter_add_card_filter_not _
      have hhit_le_BW : O_hit.card ≤ B.card * W.card := ordinary_hit_anchor_bound hBW
      have hceil : 16 * (C : ℝ) / η ^ 2 ≤ (W.card : ℝ) := by
        calc
          16 * (C : ℝ) / η ^ 2 ≤ (Nat.ceil (16 * (C : ℝ) / η ^ 2) : ℝ) := Nat.le_ceil _
          _ ≤ (N₀ : ℝ) := by dsimp [N₀]; exact_mod_cast Nat.le_add_right _ 5
          _ ≤ (W.card : ℝ) := by exact_mod_cast hWN0
      have h16C : 16 * (C : ℝ) ≤ η ^ 2 * (W.card : ℝ) := by
        have hceil' : 16 * (C : ℝ) ≤ (W.card : ℝ) * η ^ 2 := (div_le_iff₀ (sq_pos_of_pos hη)).mp hceil
        linarith
      have hBW_sq : ((B.card : ℝ) * (W.card : ℝ)) ^ 2 ≤ ((η / 2) * (W.card : ℝ) ^ 2) ^ 2 := by
        have h1 : (B.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 ≤ (C : ℝ) * (W.card : ℝ) ^ 3 := by
          have := mul_le_mul_of_nonneg_right hBsq (sq_nonneg (W.card : ℝ))
          linarith [show (C : ℝ) * (W.card : ℝ) * (W.card : ℝ) ^ 2 = (C : ℝ) * (W.card : ℝ) ^ 3 by ring]
        have h2 : 16 * ((C : ℝ) * (W.card : ℝ) ^ 3) ≤ (η ^ 2 * (W.card : ℝ)) * (W.card : ℝ) ^ 3 := by
          have := mul_le_mul_of_nonneg_right h16C (by positivity : (0 : ℝ) ≤ (W.card : ℝ) ^ 3)
          linarith
        nlinarith [show ((B.card : ℝ) * (W.card : ℝ)) ^ 2 = (B.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 by ring,
          show ((η / 2) * (W.card : ℝ) ^ 2) ^ 2 = (η ^ 2 * (W.card : ℝ) * (W.card : ℝ) ^ 3) / 4 by ring,
          sq_nonneg (η * (W.card : ℝ) ^ 2)]
      have hBW_le_half : (B.card : ℝ) * (W.card : ℝ) ≤ (η / 2) * (W.card : ℝ) ^ 2 := by
        by_contra hlt
        have hlt' : (η / 2) * (W.card : ℝ) ^ 2 < (B.card : ℝ) * (W.card : ℝ) := lt_of_not_ge hlt
        have hpos1 : 0 ≤ (η / 2) * (W.card : ℝ) ^ 2 := by positivity
        have hsq_lt : ((η / 2) * (W.card : ℝ) ^ 2) ^ 2 < ((B.card : ℝ) * (W.card : ℝ)) ^ 2 := by
          nlinarith
        linarith
      have hOhit_real : (O_hit.card : ℝ) ≤ (η / 2) * (W.card : ℝ) ^ 2 :=
        (show (O_hit.card : ℝ) ≤ (B.card : ℝ) * (W.card : ℝ) by exact_mod_cast hhit_le_BW).trans hBW_le_half
      have hOall_real : η * (W.card : ℝ) ^ 2 ≤ (O_all.card : ℝ) :=
        hAcard.trans (by exact_mod_cast hA_le_Oall)
      have hO_real : (η / 2) * (W.card : ℝ) ^ 2 ≤ (O.card : ℝ) := by
        have hp_real : (O.card : ℝ) + (O_hit.card : ℝ) = (O_all.card : ℝ) := by exact_mod_cast hpart
        linarith
      let E_ord := ((W \ B).offDiag).filter (fun pq => line[ℝ, pq.1, pq.2] ∈ O)
      obtain ⟨hsym, hEcard2, hEsec⟩ := ordinary_secant_edges_props (W := W) (B := B)
      change (∀ p q, (p, q) ∈ E_ord → (q, p) ∈ E_ord) at hsym
      change E_ord.card = 2 * O.card at hEcard2
      change (∀ e ∈ E_ord, (∀ b ∈ B, b ∉ line[ℝ, e.1, e.2]) ∧
        ∀ r ∈ W, r ∈ line[ℝ, e.1, e.2] → r = e.1 ∨ r = e.2) at hEsec
      have hE_dense : η * (W.card : ℝ) ^ 2 ≤ (E_ord.card : ℝ) := by
        have h2O : (E_ord.card : ℝ) = 2 * (O.card : ℝ) := by exact_mod_cast hEcard2
        linarith
      obtain ⟨U, hU_sub, hE'_dense, hE'_deg⟩ := hCore η hη W.card (W \ B) E_ord
        (Finset.card_le_card Finset.sdiff_subset) (Finset.filter_subset _ _) hsym hE_dense
      let E' := E_ord.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)
      have hE'_sub_U : E' ⊆ U.offDiag := by
        intro e he
        obtain ⟨he_ord, he1U, he2U⟩ := Finset.mem_filter.mp he
        have he_neq : e.1 ≠ e.2 := (Finset.mem_offDiag.mp (Finset.mem_filter.mp he_ord).1).2.2
        exact Finset.mem_offDiag.mpr ⟨he1U, he2U, he_neq⟩
      have hE'_sec : ∀ e ∈ E', (∀ b ∈ B, b ∉ line[ℝ, e.1, e.2]) ∧
          ∀ r ∈ W, r ∈ line[ℝ, e.1, e.2] → r = e.1 ∨ r = e.2 :=
        fun e he => hEsec e (Finset.mem_filter.mp he).1
      have hA_packed : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q ∈ B, q ∉ L) ∧
          ∃ p : Fin 4 → ℝ², Function.Injective p ∧ (∀ i, p i ∈ W \ B ∧ p i ∈ L) ∧
            ∃ g : Fin 4 → Fin 4 → ℝ², (∀ i j, g i j ∈ B) ∧
              (Finset.univ.image (fun ij : Fin 4 × Fin 4 => g ij.1 ij.2)).card = 16 ∧
              ∀ i : Fin 4, line[ℝ, g i 0, g i 1] ≠ line[ℝ, g i 2, g i 3] ∧
                p i ∈ line[ℝ, g i 0, g i 1] ∧ p i ∈ line[ℝ, g i 2, g i 3] := by
        intro L hLA
        obtain ⟨hL4, hnoB, p₁, hp1, p₂, hp2, p₃, hp3, p₄, hp4, hpcard, hp1L, hp2L, hp3L, hp4L,
          a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄,
          hsubB, hcard16, hl1a, hl1b, hl1c, hl2a, hl2b, hl2c, hl3a, hl3b, hl3c, hl4a, hl4b, hl4c⟩ := hA L hLA
        exact ⟨hL4, hnoB, pack_sixteen_anchors hp1 hp2 hp3 hp4 hpcard hp1L hp2L hp3L hp4L
          hsubB hcard16 ⟨hl1a, hl1b, hl1c⟩ ⟨hl2a, hl2b, hl2c⟩ ⟨hl3a, hl3b, hl3c⟩ ⟨hl4a, hl4b, hl4c⟩⟩
      exact hStep W B U hWN1 h5 hBW hBsq hU_sub E' hE'_sub_U hE'_dense hE'_deg hE'_sec A hAcard hCap hA_packed

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R2_H2_R1
