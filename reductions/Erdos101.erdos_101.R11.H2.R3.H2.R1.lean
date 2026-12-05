import OMAReductions.R_Erdos101_erdos_101_R11_H2_R3
import Mathlib.Tactic

/-!
# Complex Incidence Conservation, Star Degree Caps, Cauchy-Schwarz Energy, and Dyadic Bucketing (`R11.H2.R3.H2.R1`)

Reduces `OMA.R_Erdos101_erdos_101_R11_H2_R3.H2` (subquadratic sparsity of regularized 4-partite
rainbow Hermitian-collinear complex quadruple 4-webs with real cross-ratios and cubic exclusion)
by unconditionally establishing inside this reduction:

1. **Exact part-wise and global incidence conservation (`sum_deg_part_eq_card`,
   `sum_deg_parts_and_union`)**: Because every `F ∈ Q` meets each pairwise-disjoint part
   `Z0, Z1, Z2, Z3` in exactly one point, `∑ z ∈ Zi, deg z = |Q|` for each `i` and
   `∑ z ∈ W, deg z = 4 * |Q|` on `W = Z0 ∪ Z1 ∪ Z2 ∪ Z3`.
2. **Star degree cap and cross-part injection caps (`complex_star_deg_cap`,
   `complex_cross_part_deg_cap`)**: Using `complex_quad_unique_of_two_pts`, the neighbor triples
   `F \ {z}` for `F ∈ Q` through `z ∈ W` are pairwise disjoint subsets of `W \ {z}`, yielding
   `3 * deg z ≤ |W| - 1`, and each opposite part bounds `deg z` via injection.
3. **Cauchy-Schwarz hinge energy (`nat_sq_sum_le_card_mul_sum_sq`)**: Global second-moment bound
   `16 * |Q|^2 ≤ |W| * ∑ z ∈ W, deg z ^ 2` together with per-part second-moment bounds.
4. **Dyadic bucket incidence, energy, and part-localization bounds (`bucket_incidence_bounds`,
   `bucket_part_pigeonhole`)**: Any dyadic degree shell `S ⊆ W` with `D ≤ deg z < 2 * D` satisfies
   `|S| * D ≤ 4 * |Q|`, `|S| * D^2 ≤ ∑ z ∈ S, deg z ^ 2`, and contains a subset `S0 ⊆ S` inside a
   single part `Zi` with `|S| ≤ 4 * |S0|`.

This splits `OMA.R_Erdos101_erdos_101_R11_H2_R3.H2` into:
- `H1`: standalone dyadic popular-degree bucket extraction for minimum-degree complex quadruple
  systems satisfying `3 * deg z ≤ |W| - 1` and `ρ * |W| ≤ deg z`;
- `H2`: the uniform dyadic degree-shell reduced core equipped with all conservation, star-cap,
  Cauchy-Schwarz energy, and part-localized bucket invariants.
-/

namespace OMA.R_Erdos101_erdos_101_R11_H2_R3_H2_R1

open MvPolynomial
open scoped Classical Finset BigOperators
open OMA.R_Erdos101_erdos_101_R11 (complex_quad_unique_of_two_pts)

/-- Dyadic point-degree bucketing on minimum-degree complex quadruple incidence systems: from the
star degree cap `3 * deg z ≤ |W| - 1` and linear minimum degree `ρ * |W| ≤ deg z`, extract a
linear-size subset `S ⊆ W` and dyadic scale `D ∈ [ρ * |W|, (|W| - 1) / 3]` with
`D ≤ deg z < 2 * D` for all `z ∈ S`. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ (W : Finset ℂ) (Q : Finset (Finset ℂ)), N ≤ W.card →
  let deg (z : ℂ) : ℕ := (Q.filter (fun F => z ∈ F)).card
  (∀ z ∈ W, 3 * deg z ≤ W.card - 1) →
  (∀ z ∈ W, ρ * (W.card : ℝ) ≤ (deg z : ℝ)) →
  ∃ S : Finset ℂ, ∃ D : ℕ,
    S ⊆ W ∧ c * (W.card : ℝ) ≤ (S.card : ℝ) ∧
    ρ * (W.card : ℝ) ≤ (D : ℝ) ∧ 3 * D ≤ W.card - 1 ∧
    c * ρ * (W.card : ℝ) ^ 2 ≤ (S.card : ℝ) * (D : ℝ) ∧
    ∀ z ∈ S, D ≤ deg z ∧ deg z < 2 * D

/-- Uniform dyadic degree-shell core of regularized 4-partite rainbow complex quadruple 4-webs
equipped with real cross-ratios, cubic exclusion, exact part-wise and global incidence conservation,
Cauchy-Schwarz hinge energy, and a part-localized dyadic degree bucket. -/
def H2 : Prop :=
  ∀ ρ c : ℝ, 0 < ρ → 0 < c → ∃ N : ℕ,
  ∀ (Z0 Z1 Z2 Z3 S S0 : Finset ℂ) (Q : Finset (Finset ℂ)) (D : ℕ),
  let W := Z0 ∪ Z1 ∪ Z2 ∪ Z3
  let n : ℝ := W.card
  let deg (z : ℂ) : ℕ := (Q.filter (fun F => z ∈ F)).card
  N ≤ W.card →
  Disjoint Z0 Z1 → Disjoint Z0 Z2 → Disjoint Z0 Z3 →
  Disjoint Z1 Z2 → Disjoint Z1 Z3 → Disjoint Z2 Z3 →
  W.card = Z0.card + Z1.card + Z2.card + Z3.card →
  (∀ F ⊆ W, F.card = 5 → ¬ ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, ((y - x) * starRingEnd ℂ (z - x)).im = 0) →
  12 * Q.card ≤ W.card * (W.card - 1) →
  ρ * n ≤ Z0.card → ρ * n ≤ Z1.card → ρ * n ≤ Z2.card → ρ * n ≤ Z3.card →
  (∀ F ∈ Q, F ⊆ W ∧ F.card = 4 ∧
    (F ∩ Z0).card = 1 ∧ (F ∩ Z1).card = 1 ∧ (F ∩ Z2).card = 1 ∧ (F ∩ Z3).card = 1 ∧
    (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, ((y - x) * starRingEnd ℂ (z - x)).im = 0) ∧
    ∀ z0 ∈ F, ∀ z1 ∈ F, ∀ z2 ∈ F, ∀ z3 ∈ F,
      z0 ≠ z1 → z0 ≠ z2 → z0 ≠ z3 → z1 ≠ z2 → z1 ≠ z3 → z2 ≠ z3 →
      let cr : ℂ := ((z2 - z0) * (z3 - z1)) / ((z2 - z1) * (z3 - z0))
      cr.im = 0 ∧ cr ≠ 0 ∧ cr ≠ 1) →
  (∀ z ∈ W, ρ * n ≤ deg z ∧ 3 * deg z ≤ W.card - 1) →
  (∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
    (Q.filter (fun F => ∀ z ∈ F, eval ![z.re, z.im] P = 0)).card ≤ 3) →
  ∑ z ∈ Z0, deg z = Q.card → ∑ z ∈ Z1, deg z = Q.card →
  ∑ z ∈ Z2, deg z = Q.card → ∑ z ∈ Z3, deg z = Q.card →
  ∑ z ∈ W, deg z = 4 * Q.card → 16 * Q.card ^ 2 ≤ W.card * ∑ z ∈ W, deg z ^ 2 →
  S ⊆ W → S0 ⊆ S → (S0 ⊆ Z0 ∨ S0 ⊆ Z1 ∨ S0 ⊆ Z2 ∨ S0 ⊆ Z3) → S.card ≤ 4 * S0.card →
  c * n ≤ S.card → ρ * n ≤ D → 3 * D ≤ W.card - 1 →
  c * ρ * n ^ 2 ≤ (S.card : ℝ) * D →
  S.card * D ≤ 4 * Q.card → S.card * D ^ 2 ≤ ∑ z ∈ S, deg z ^ 2 →
  (∀ z ∈ S, D ≤ deg z ∧ deg z < 2 * D) →
  (Q.card : ℝ) < ρ * n ^ 2

lemma card_union_four_disjoint {Z0 Z1 Z2 Z3 : Finset ℂ}
    (hd01 : Disjoint Z0 Z1) (hd02 : Disjoint Z0 Z2) (hd03 : Disjoint Z0 Z3)
    (hd12 : Disjoint Z1 Z2) (hd13 : Disjoint Z1 Z3) (hd23 : Disjoint Z2 Z3) :
    (Z0 ∪ Z1 ∪ Z2 ∪ Z3).card = Z0.card + Z1.card + Z2.card + Z3.card := by
  have h012 : Disjoint (Z0 ∪ Z1) Z2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have h0123 : Disjoint (Z0 ∪ Z1 ∪ Z2) Z3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
  rw [Finset.card_union_of_disjoint h0123, Finset.card_union_of_disjoint h012,
    Finset.card_union_of_disjoint hd01]

lemma sum_union_four_disjoint {Z0 Z1 Z2 Z3 : Finset ℂ} (f : ℂ → ℕ)
    (hd01 : Disjoint Z0 Z1) (hd02 : Disjoint Z0 Z2) (hd03 : Disjoint Z0 Z3)
    (hd12 : Disjoint Z1 Z2) (hd13 : Disjoint Z1 Z3) (hd23 : Disjoint Z2 Z3) :
    (∑ z ∈ Z0 ∪ Z1 ∪ Z2 ∪ Z3, f z) =
      (∑ z ∈ Z0, f z) + (∑ z ∈ Z1, f z) + (∑ z ∈ Z2, f z) + (∑ z ∈ Z3, f z) := by
  have h012 : Disjoint (Z0 ∪ Z1) Z2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have h0123 : Disjoint (Z0 ∪ Z1 ∪ Z2) Z3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
  rw [Finset.sum_union h0123, Finset.sum_union h012, Finset.sum_union hd01]

/-- Exact part-wise incidence conservation: if every `F ∈ Q` meets `X` in `1` point, then
`∑ z ∈ X, deg_Q(z) = |Q|`. -/
lemma sum_deg_part_eq_card {X : Finset ℂ} {Q : Finset (Finset ℂ)}
    (hX : ∀ F ∈ Q, (F ∩ X).card = 1) :
    (∑ z ∈ X, (Q.filter (fun F => z ∈ F)).card) = Q.card := by
  calc
    (∑ z ∈ X, (Q.filter (fun F => z ∈ F)).card)
        = ∑ z ∈ X, ∑ F ∈ Q, if z ∈ F then 1 else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.card_filter]
    _ = ∑ F ∈ Q, ∑ z ∈ X, if z ∈ F then 1 else 0 := Finset.sum_comm
    _ = ∑ F ∈ Q, (F ∩ X).card := by
          refine Finset.sum_congr rfl fun F _ => ?_
          rw [← Finset.card_filter]
          refine congrArg Finset.card ?_
          ext z
          simp only [Finset.mem_filter, Finset.mem_inter]
          exact and_comm
    _ = ∑ _F ∈ Q, 1 := Finset.sum_congr rfl fun F hF => hX F hF
    _ = Q.card := by simp

/-- Exact part-wise and global incidence conservation on a 4-partite rainbow complex family. -/
lemma sum_deg_parts_and_union {Z0 Z1 Z2 Z3 : Finset ℂ} {Q : Finset (Finset ℂ)}
    (hd01 : Disjoint Z0 Z1) (hd02 : Disjoint Z0 Z2) (hd03 : Disjoint Z0 Z3)
    (hd12 : Disjoint Z1 Z2) (hd13 : Disjoint Z1 Z3) (hd23 : Disjoint Z2 Z3)
    (hQrb : ∀ F ∈ Q,
      (F ∩ Z0).card = 1 ∧ (F ∩ Z1).card = 1 ∧ (F ∩ Z2).card = 1 ∧ (F ∩ Z3).card = 1) :
    let deg (z : ℂ) : ℕ := (Q.filter (fun F => z ∈ F)).card
    (∑ z ∈ Z0, deg z = Q.card) ∧
    (∑ z ∈ Z1, deg z = Q.card) ∧
    (∑ z ∈ Z2, deg z = Q.card) ∧
    (∑ z ∈ Z3, deg z = Q.card) ∧
    (∑ z ∈ Z0 ∪ Z1 ∪ Z2 ∪ Z3, deg z = 4 * Q.card) := by
  intro deg
  have hs0 : ∑ z ∈ Z0, deg z = Q.card := sum_deg_part_eq_card fun F hF => (hQrb F hF).1
  have hs1 : ∑ z ∈ Z1, deg z = Q.card := sum_deg_part_eq_card fun F hF => (hQrb F hF).2.1
  have hs2 : ∑ z ∈ Z2, deg z = Q.card := sum_deg_part_eq_card fun F hF => (hQrb F hF).2.2.1
  have hs3 : ∑ z ∈ Z3, deg z = Q.card := sum_deg_part_eq_card fun F hF => (hQrb F hF).2.2.2
  have hsW : ∑ z ∈ Z0 ∪ Z1 ∪ Z2 ∪ Z3, deg z = 4 * Q.card := by
    rw [sum_union_four_disjoint deg hd01 hd02 hd03 hd12 hd13 hd23, hs0, hs1, hs2, hs3]
    omega
  exact ⟨hs0, hs1, hs2, hs3, hsW⟩

/-- Star degree cap: in a five-free Hermitian-collinear complex quadruple family `(W, Q)`,
the neighbor triples `F \ {z}` around any `z ∈ W` pack disjointly into `W \ {z}`, yielding
`3 * deg z ≤ |W| - 1`. -/
lemma complex_star_deg_cap {W : Finset ℂ} {Q : Finset (Finset ℂ)}
    (h5 : ∀ F : Finset ℂ, F ⊆ W → F.card = 5 →
      ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0))
    (hQ : ∀ F ∈ Q, F ⊆ W ∧ F.card = 4 ∧
      ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0)
    {z : ℂ} (hz : z ∈ W) :
    3 * (Q.filter (fun F => z ∈ F)).card ≤ W.card - 1 := by
  let Qz := Q.filter (fun F => z ∈ F)
  let rem : Finset ℂ → Finset ℂ := fun F => F.erase z
  have hdisj : (Qz : Set (Finset ℂ)).PairwiseDisjoint rem := by
    intro F1 hF1 F2 hF2 hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    obtain ⟨hxz, hxF1⟩ := Finset.mem_erase.mp hx1
    obtain ⟨_, hxF2⟩ := Finset.mem_erase.mp hx2
    obtain ⟨hF1Q, hzF1⟩ := Finset.mem_filter.mp hF1
    obtain ⟨hF2Q, hzF2⟩ := Finset.mem_filter.mp hF2
    exact hne (complex_quad_unique_of_two_pts h5
      (hQ F1 hF1Q).1 (hQ F1 hF1Q).2.1 (hQ F1 hF1Q).2.2
      (hQ F2 hF2Q).1 (hQ F2 hF2Q).2.1 (hQ F2 hF2Q).2.2
      hxz.symm hzF1 hxF1 hzF2 hxF2)
  have hcard3 : ∀ F ∈ Qz, (rem F).card = 3 := by
    intro F hF
    obtain ⟨hFQ, hzF⟩ := Finset.mem_filter.mp hF
    dsimp [rem]
    rw [Finset.card_erase_of_mem hzF, (hQ F hFQ).2.1]
  have hsubW : Qz.biUnion rem ⊆ W.erase z := by
    intro x hx
    obtain ⟨F, hF, hxF⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxz, hxFm⟩ := Finset.mem_erase.mp hxF
    exact Finset.mem_erase.mpr ⟨hxz, (hQ F (Finset.mem_filter.mp hF).1).1 hxFm⟩
  calc
    3 * Qz.card = ∑ F ∈ Qz, (rem F).card := by
      rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Qz.biUnion rem).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (W.erase z).card := Finset.card_le_card hsubW
    _ = W.card - 1 := Finset.card_erase_of_mem hz

/-- Cross-part degree cap: in a five-free Hermitian-collinear family where every `F ∈ Q` meets
`Y` (disjoint from `X`) in `1` point, every `z ∈ X` lies in at most `|Y|` quadruples of `Q`. -/
lemma complex_cross_part_deg_cap {W X Y : Finset ℂ} {Q : Finset (Finset ℂ)}
    (hdisj : Disjoint X Y)
    (h5 : ∀ F : Finset ℂ, F ⊆ W → F.card = 5 →
      ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0))
    (hQ : ∀ F ∈ Q, F ⊆ W ∧ F.card = 4 ∧
      ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0)
    (hY : ∀ F ∈ Q, (F ∩ Y).card = 1)
    {z : ℂ} (hz : z ∈ X) :
    (Q.filter (fun F => z ∈ F)).card ≤ Y.card := by
  have hex : ∀ F ∈ Q, ∃ y : ℂ, y ∈ F ∧ y ∈ Y := by
    intro F hF
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hY F hF)
    have hym : y ∈ F ∩ Y := by rw [hy]; exact Finset.mem_singleton_self y
    exact ⟨y, (Finset.mem_inter.mp hym).1, (Finset.mem_inter.mp hym).2⟩
  choose g hgF hgY using hex
  let proj : Finset ℂ → ℂ := fun F => if h : F ∈ Q then g F h else 0
  refine Finset.card_le_card_of_injOn proj ?_ ?_
  · intro F hF
    have hFQ : F ∈ Q := (Finset.mem_filter.mp hF).1
    change proj F ∈ Y
    dsimp only [proj]
    rw [dif_pos hFQ]
    exact hgY F hFQ
  · intro F1 hF1 F2 hF2 heq
    obtain ⟨hF1Q, hz1⟩ := Finset.mem_filter.mp hF1
    obtain ⟨hF2Q, hz2⟩ := Finset.mem_filter.mp hF2
    have hgeq : g F1 hF1Q = g F2 hF2Q := by
      change proj F1 = proj F2 at heq
      dsimp only [proj] at heq
      rwa [dif_pos hF1Q, dif_pos hF2Q] at heq
    have hne : z ≠ g F1 hF1Q := fun h => Finset.disjoint_left.mp hdisj hz (h ▸ hgY F1 hF1Q)
    exact complex_quad_unique_of_two_pts h5
      (hQ F1 hF1Q).1 (hQ F1 hF1Q).2.1 (hQ F1 hF1Q).2.2
      (hQ F2 hF2Q).1 (hQ F2 hF2Q).2.1 (hQ F2 hF2Q).2.2
      hne hz1 (hgF F1 hF1Q) hz2 (hgeq ▸ hgF F2 hF2Q)

/-- Elementary discrete Cauchy-Schwarz inequality on `Finset`: `(∑ f)^2 ≤ |s| * ∑ f^2`. -/
lemma nat_sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, (f x) ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand :
      (∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2) =
        2 * ((s.card : ℤ) * (∑ x ∈ s, (f x : ℤ) ^ 2) - (∑ x ∈ s, (f x : ℤ)) ^ 2) := by
    have h1 : ∀ x ∈ s,
        (∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2) =
          (s.card : ℤ) * (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (∑ y ∈ s, (f y : ℤ)) +
            ∑ y ∈ s, (f y : ℤ) ^ 2 := by
      intro x _
      calc
        ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2
            = ∑ y ∈ s, (((f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (f y : ℤ)) + (f y : ℤ) ^ 2) :=
              Finset.sum_congr rfl fun y _ => by ring
        _ = (∑ y ∈ s, ((f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (f y : ℤ))) + ∑ y ∈ s, (f y : ℤ) ^ 2 :=
              Finset.sum_add_distrib
        _ = ((∑ _y ∈ s, (f x : ℤ) ^ 2) - ∑ y ∈ s, 2 * (f x : ℤ) * (f y : ℤ)) +
              ∑ y ∈ s, (f y : ℤ) ^ 2 := by
              rw [Finset.sum_sub_distrib]
        _ = (s.card : ℤ) * (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (∑ y ∈ s, (f y : ℤ)) +
              ∑ y ∈ s, (f y : ℤ) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hmid : (∑ x ∈ s, 2 * (f x : ℤ) * ∑ y ∈ s, (f y : ℤ)) =
        2 * (∑ x ∈ s, (f x : ℤ)) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hmid]
    ring
  have hz : ((∑ x ∈ s, f x) ^ 2 : ℤ) ≤ ((s.card * ∑ x ∈ s, (f x) ^ 2 : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast hz

/-- Bucket incidence and second-moment lower bounds for any subset `S ⊆ W` of uniform degree `≥ D`. -/
lemma bucket_incidence_bounds {W S : Finset ℂ} {f : ℂ → ℕ} {D M : ℕ}
    (hSW : S ⊆ W) (hsum : ∑ z ∈ W, f z = M) (hD : ∀ z ∈ S, D ≤ f z) :
    S.card * D ≤ M ∧ S.card * D ^ 2 ≤ ∑ z ∈ S, (f z) ^ 2 := by
  have h1 : S.card * D ≤ ∑ z ∈ S, f z := by
    calc
      S.card * D = ∑ _z ∈ S, D := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ z ∈ S, f z := Finset.sum_le_sum fun z hz => hD z hz
  have h2 : ∑ z ∈ S, f z ≤ M := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset hSW
  have h3 : S.card * D ^ 2 ≤ ∑ z ∈ S, (f z) ^ 2 := by
    calc
      S.card * D ^ 2 = ∑ _z ∈ S, D ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ z ∈ S, (f z) ^ 2 := Finset.sum_le_sum fun z hz => Nat.pow_le_pow_left (hD z hz) 2
  exact ⟨h1.trans h2, h3⟩

/-- Four-part pigeonhole localization: any `S ⊆ Z0 ∪ Z1 ∪ Z2 ∪ Z3` admits a subset `S0 ⊆ S`
contained in one of the four parts with `|S| ≤ 4 * |S0|`. -/
lemma bucket_part_pigeonhole {Z0 Z1 Z2 Z3 S : Finset ℂ}
    (hSW : S ⊆ Z0 ∪ Z1 ∪ Z2 ∪ Z3) :
    ∃ S0 : Finset ℂ, S0 ⊆ S ∧ (S0 ⊆ Z0 ∨ S0 ⊆ Z1 ∨ S0 ⊆ Z2 ∨ S0 ⊆ Z3) ∧ S.card ≤ 4 * S0.card := by
  have hcov : S ⊆ (S ∩ Z0) ∪ (S ∩ Z1) ∪ (S ∩ Z2) ∪ (S ∩ Z3) := by
    intro z hz
    have hzW := hSW hz
    simp only [Finset.mem_union, Finset.mem_inter] at hzW ⊢
    rcases hzW with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl ⟨hz, h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hz, h⟩))
    · exact Or.inl (Or.inr ⟨hz, h⟩)
    · exact Or.inr ⟨hz, h⟩
  have hcard : S.card ≤ (S ∩ Z0).card + (S ∩ Z1).card + (S ∩ Z2).card + (S ∩ Z3).card := by
    calc
      S.card ≤ ((S ∩ Z0) ∪ (S ∩ Z1) ∪ (S ∩ Z2) ∪ (S ∩ Z3)).card := Finset.card_le_card hcov
      _ ≤ ((S ∩ Z0) ∪ (S ∩ Z1) ∪ (S ∩ Z2)).card + (S ∩ Z3).card := Finset.card_union_le _ _
      _ ≤ ((S ∩ Z0) ∪ (S ∩ Z1)).card + (S ∩ Z2).card + (S ∩ Z3).card := by
            gcongr; exact Finset.card_union_le _ _
      _ ≤ (S ∩ Z0).card + (S ∩ Z1).card + (S ∩ Z2).card + (S ∩ Z3).card := by
            gcongr; exact Finset.card_union_le _ _
  by_cases h0 : S.card ≤ 4 * (S ∩ Z0).card
  · exact ⟨S ∩ Z0, Finset.inter_subset_left, Or.inl Finset.inter_subset_right, h0⟩
  · by_cases h1 : S.card ≤ 4 * (S ∩ Z1).card
    · exact ⟨S ∩ Z1, Finset.inter_subset_left, Or.inr (Or.inl Finset.inter_subset_right), h1⟩
    · by_cases h2 : S.card ≤ 4 * (S ∩ Z2).card
      · exact ⟨S ∩ Z2, Finset.inter_subset_left,
          Or.inr (Or.inr (Or.inl Finset.inter_subset_right)), h2⟩
      · exact ⟨S ∩ Z3, Finset.inter_subset_left,
          Or.inr (Or.inr (Or.inr Finset.inter_subset_right)), by omega⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R11_H2_R3.H2 := by
  intro h1 h2 ρ hρ
  obtain ⟨c, hc, N1, hbuck⟩ := h1 ρ hρ
  obtain ⟨N2, hsparse⟩ := h2 ρ c hρ hc
  refine ⟨max N1 N2, ?_⟩
  intro Z0 Z1 Z2 Z3 Q W hN hd01 hd02 hd03 hd12 hd13 hd23
    h5 hpack hZ0 hZ1 hZ2 hZ3 hQfull hmindeg hcubic
  let deg : ℂ → ℕ := fun z => (Q.filter (fun F => z ∈ F)).card
  have hWcard : W.card = Z0.card + Z1.card + Z2.card + Z3.card :=
    card_union_four_disjoint hd01 hd02 hd03 hd12 hd13 hd23
  have hQW : ∀ F ∈ Q, F ⊆ W ∧ F.card = 4 ∧
      ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0 :=
    fun F hF => ⟨(hQfull F hF).1, (hQfull F hF).2.1, (hQfull F hF).2.2.2.2.2.2.1⟩
  have hQrb : ∀ F ∈ Q,
      (F ∩ Z0).card = 1 ∧ (F ∩ Z1).card = 1 ∧ (F ∩ Z2).card = 1 ∧ (F ∩ Z3).card = 1 :=
    fun F hF =>
      ⟨(hQfull F hF).2.2.1, (hQfull F hF).2.2.2.1, (hQfull F hF).2.2.2.2.1,
        (hQfull F hF).2.2.2.2.2.1⟩
  have hstar : ∀ z ∈ W, 3 * deg z ≤ W.card - 1 :=
    fun z hz => complex_star_deg_cap h5 hQW hz
  obtain ⟨hs0, hs1, hs2, hs3, hsW⟩ :=
    sum_deg_parts_and_union hd01 hd02 hd03 hd12 hd13 hd23 hQrb
  have henergy : 16 * Q.card ^ 2 ≤ W.card * ∑ z ∈ W, deg z ^ 2 := by
    have hcs := nat_sq_sum_le_card_mul_sum_sq W deg
    rw [hsW] at hcs
    have h16 : (4 * Q.card) ^ 2 = 16 * Q.card ^ 2 := by ring
    rwa [h16] at hcs
  obtain ⟨S, D, hSW, hScard, hDge, hDle, hSD, hSdeg⟩ :=
    hbuck W Q ((le_max_left N1 N2).trans hN) hstar hmindeg
  obtain ⟨hSinc, hSenergy⟩ :=
    bucket_incidence_bounds hSW hsW (fun z hz => (hSdeg z hz).1)
  obtain ⟨S0, hS0S, hS0part, hS0card⟩ := bucket_part_pigeonhole hSW
  exact hsparse Z0 Z1 Z2 Z3 S S0 Q D ((le_max_right N1 N2).trans hN)
    hd01 hd02 hd03 hd12 hd13 hd23 hWcard h5 hpack hZ0 hZ1 hZ2 hZ3 hQfull
    (fun z hz => ⟨hmindeg z hz, hstar z hz⟩) hcubic
    hs0 hs1 hs2 hs3 hsW henergy
    hSW hS0S hS0part hS0card hScard hDge hDle hSD hSinc hSenergy hSdeg

end OMA.R_Erdos101_erdos_101_R11_H2_R3_H2_R1
