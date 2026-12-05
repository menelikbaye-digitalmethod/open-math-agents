import OMAReductions.R_Erdos101_erdos_101_R13_H2_R2
import Mathlib.Tactic

/-!
# Polar Incidence Conservation, Star Degree Caps, Cauchy-Schwarz Hinge Energy, and Dyadic Bucketing (`R13.H2.R2.H2.R2`)

Reduces `OMA.R_Erdos101_erdos_101_R13_H2_R2.H2` (subquadratic sparsity of regularized 4-partite
rainbow unit dot-product `⟨p, q⟩ = 1` 4-webs with cubic curve exclusion) orthogonally to cubic
concentration by unconditionally establishing inside this reduction:

1. **Exact four-regularity and part-wise/global incidence conservation (`polar_four_regular_on_U`,
   `sum_polar_deg_parts_and_union`)**: Every `q ∈ Q` has exactly `4` neighbors in
   `U = P0 ∪ P1 ∪ P2 ∪ P3`, every part satisfies `∑ p ∈ Pi, deg p = |Q|`, and
   `∑ p ∈ U, deg p = 4 * |Q|`.
2. **Polar star degree cap and cross-part injection cap (`polar_star_deg_cap`,
   `polar_cross_part_deg_cap`)**: Using `polar_unique_of_two_pts`, the 3-element punctured polar
   fibers around any `p ∈ U` pack disjointly into `U \ {p}`, yielding `3 * deg p ≤ |U| - 1`, and
   each opposite part bounds `deg p` by injection.
3. **Cauchy-Schwarz hinge energy (`nat_sq_sum_le_card_mul_sum_sq`)**: Global second-moment bound
   `16 * |Q|^2 ≤ |U| * ∑ p ∈ U, deg p ^ 2`.
4. **Dyadic bucket incidence, energy, and part-localization (`bucket_incidence_bounds`,
   `bucket_part_pigeonhole`)**: Any dyadic degree shell `W ⊆ U` with `D ≤ deg p < 2 * D` satisfies
   `|W| * D ≤ 4 * |Q|`, `|W| * D^2 ≤ ∑ p ∈ W, deg p ^ 2`, and contains `W0 ⊆ W` inside one part
   `Pi` with `|W| ≤ 4 * |W0|`.

This splits `OMA.R_Erdos101_erdos_101_R13_H2_R2.H2` into:
- `H1`: standalone dyadic popular-degree bucket extraction for minimum-degree polar unit
  dot-product incidence systems satisfying `3 * deg p ≤ |U| - 1` and `ρ * |U| ≤ deg p`;
- `H2`: the uniform dyadic degree-shell core equipped with all conservation, star-cap,
  Cauchy-Schwarz hinge energy, and part-localized bucket invariants.
-/

namespace OMA.R_Erdos101_erdos_101_R13_H2_R2_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical Finset BigOperators
open OMA.R_Erdos101_erdos_101_R13 (polar_unique_of_two_pts)

/-- Dyadic point-degree bucketing on minimum-degree polar unit dot-product systems: from the star
degree cap `3 * deg p ≤ |U| - 1` and linear minimum degree `ρ * |U| ≤ deg p`, extract a linear-size
subset `W ⊆ U` and dyadic degree scale `D ∈ [ρ * |U|, (|U| - 1) / 3]` with `D ≤ deg p < 2 * D` on
all of `W`. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ (U Q : Finset ℝ²), N ≤ U.card →
  let deg (p : ℝ²) : ℕ := (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card
  (∀ p ∈ U, 3 * deg p ≤ U.card - 1) →
  (∀ p ∈ U, ρ * (U.card : ℝ) ≤ (deg p : ℝ)) →
  ∃ W : Finset ℝ², ∃ D : ℕ,
    W ⊆ U ∧ c * (U.card : ℝ) ≤ (W.card : ℝ) ∧
    ρ * (U.card : ℝ) ≤ (D : ℝ) ∧ 3 * D ≤ U.card - 1 ∧
    c * ρ * (U.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (D : ℝ) ∧
    ∀ p ∈ W, D ≤ deg p ∧ deg p < 2 * D

/-- Uniform dyadic degree-shell core of regularized 4-partite rainbow unit dot-product 4-webs
equipped with cubic curve exclusion, exact part-wise and global incidence conservation,
Cauchy-Schwarz hinge energy, and a part-localized dyadic degree bucket. -/
def H2 : Prop :=
  ∀ ρ c : ℝ, 0 < ρ → 0 < c → ∃ N : ℕ,
  ∀ (P0 P1 P2 P3 W W0 Q : Finset ℝ²) (D : ℕ),
  let U := P0 ∪ P1 ∪ P2 ∪ P3
  let n : ℝ := U.card
  let inc (p q : ℝ²) : Prop := p 0 * q 0 + p 1 * q 1 = 1
  let deg (p : ℝ²) : ℕ := (Q.filter (fun q => inc p q)).card
  N ≤ U.card →
  Disjoint P0 P1 → Disjoint P0 P2 → Disjoint P0 P3 →
  Disjoint P1 P2 → Disjoint P1 P3 → Disjoint P2 P3 →
  U.card = P0.card + P1.card + P2.card + P3.card →
  (∀ q : ℝ², (U.filter (fun p => inc p q)).card ≤ 4) →
  12 * Q.card ≤ U.card * (U.card - 1) →
  ρ * n ≤ P0.card → ρ * n ≤ P1.card → ρ * n ≤ P2.card → ρ * n ≤ P3.card →
  (∀ q ∈ Q,
    (P0.filter (fun p => inc p q)).card = 1 ∧ (P1.filter (fun p => inc p q)).card = 1 ∧
    (P2.filter (fun p => inc p q)).card = 1 ∧ (P3.filter (fun p => inc p q)).card = 1) →
  (∀ p ∈ U, ρ * n ≤ deg p ∧ 3 * deg p ≤ U.card - 1) →
  (∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ 3 →
    (Q.filter (fun q => ∀ p ∈ U, inc p q → eval (fun i => p i) F = 0)).card ≤ 3) →
  ∑ p ∈ P0, deg p = Q.card → ∑ p ∈ P1, deg p = Q.card →
  ∑ p ∈ P2, deg p = Q.card → ∑ p ∈ P3, deg p = Q.card →
  ∑ p ∈ U, deg p = 4 * Q.card → 16 * Q.card ^ 2 ≤ U.card * ∑ p ∈ U, deg p ^ 2 →
  W ⊆ U → W0 ⊆ W → (W0 ⊆ P0 ∨ W0 ⊆ P1 ∨ W0 ⊆ P2 ∨ W0 ⊆ P3) → W.card ≤ 4 * W0.card →
  c * n ≤ W.card → ρ * n ≤ D → 3 * D ≤ U.card - 1 →
  c * ρ * n ^ 2 ≤ (W.card : ℝ) * D →
  W.card * D ≤ 4 * Q.card → W.card * D ^ 2 ≤ ∑ p ∈ W, deg p ^ 2 →
  (∀ p ∈ W, D ≤ deg p ∧ deg p < 2 * D) →
  (Q.card : ℝ) < ρ * n ^ 2

lemma card_union_four_disjoint {P0 P1 P2 P3 : Finset ℝ²}
    (hd01 : Disjoint P0 P1) (hd02 : Disjoint P0 P2) (hd03 : Disjoint P0 P3)
    (hd12 : Disjoint P1 P2) (hd13 : Disjoint P1 P3) (hd23 : Disjoint P2 P3) :
    (P0 ∪ P1 ∪ P2 ∪ P3).card = P0.card + P1.card + P2.card + P3.card := by
  have h012 : Disjoint (P0 ∪ P1) P2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have h0123 : Disjoint (P0 ∪ P1 ∪ P2) P3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
  rw [Finset.card_union_of_disjoint h0123, Finset.card_union_of_disjoint h012,
    Finset.card_union_of_disjoint hd01]

lemma sum_union_four_disjoint {P0 P1 P2 P3 : Finset ℝ²} (f : ℝ² → ℕ)
    (hd01 : Disjoint P0 P1) (hd02 : Disjoint P0 P2) (hd03 : Disjoint P0 P3)
    (hd12 : Disjoint P1 P2) (hd13 : Disjoint P1 P3) (hd23 : Disjoint P2 P3) :
    (∑ p ∈ P0 ∪ P1 ∪ P2 ∪ P3, f p) =
      (∑ p ∈ P0, f p) + (∑ p ∈ P1, f p) + (∑ p ∈ P2, f p) + (∑ p ∈ P3, f p) := by
  have h012 : Disjoint (P0 ∪ P1) P2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have h0123 : Disjoint (P0 ∪ P1 ∪ P2) P3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
  rw [Finset.sum_union h0123, Finset.sum_union h012, Finset.sum_union hd01]

lemma polar_four_regular_on_U {P0 P1 P2 P3 : Finset ℝ²}
    (hd01 : Disjoint P0 P1) (hd02 : Disjoint P0 P2) (hd03 : Disjoint P0 P3)
    (hd12 : Disjoint P1 P2) (hd13 : Disjoint P1 P3) (hd23 : Disjoint P2 P3)
    {q : ℝ²}
    (hc0 : (P0.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1)
    (hc1 : (P1.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1)
    (hc2 : (P2.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1)
    (hc3 : (P3.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1) :
    ((P0 ∪ P1 ∪ P2 ∪ P3).filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4 := by
  have hflt : (P0 ∪ P1 ∪ P2 ∪ P3).filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) =
      P0.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ∪
      P1.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ∪
      P2.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ∪
      P3.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have hdf : ∀ {X Y : Finset ℝ²}, Disjoint X Y →
      Disjoint (X.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1))
        (Y.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)) :=
    fun hXY => hXY.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
  rw [hflt, card_union_four_disjoint (hdf hd01) (hdf hd02) (hdf hd03) (hdf hd12) (hdf hd13) (hdf hd23),
    hc0, hc1, hc2, hc3]

/-- Exact part-wise incidence conservation for unit dot-product systems. -/
lemma sum_polar_deg_part_eq_card {X Q : Finset ℝ²}
    (hX : ∀ q ∈ Q, (X.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1) :
    (∑ p ∈ X, (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card) = Q.card := by
  calc
    (∑ p ∈ X, (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card)
        = ∑ p ∈ X, ∑ q ∈ Q, if p 0 * q 0 + p 1 * q 1 = 1 then 1 else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_filter]
    _ = ∑ q ∈ Q, ∑ p ∈ X, if p 0 * q 0 + p 1 * q 1 = 1 then 1 else 0 := Finset.sum_comm
    _ = ∑ q ∈ Q, (X.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card := by
          refine Finset.sum_congr rfl fun q _ => (Finset.card_filter _ _).symm
    _ = ∑ _q ∈ Q, 1 := Finset.sum_congr rfl fun q hq => hX q hq
    _ = Q.card := by simp

lemma sum_polar_deg_parts_and_union {P0 P1 P2 P3 Q : Finset ℝ²}
    (hd01 : Disjoint P0 P1) (hd02 : Disjoint P0 P2) (hd03 : Disjoint P0 P3)
    (hd12 : Disjoint P1 P2) (hd13 : Disjoint P1 P3) (hd23 : Disjoint P2 P3)
    (hQrb : ∀ q ∈ Q,
      (P0.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
      (P1.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
      (P2.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
      (P3.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1) :
    let deg (p : ℝ²) : ℕ := (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card
    (∑ p ∈ P0, deg p = Q.card) ∧
    (∑ p ∈ P1, deg p = Q.card) ∧
    (∑ p ∈ P2, deg p = Q.card) ∧
    (∑ p ∈ P3, deg p = Q.card) ∧
    (∑ p ∈ P0 ∪ P1 ∪ P2 ∪ P3, deg p = 4 * Q.card) := by
  intro deg
  have hs0 : ∑ p ∈ P0, deg p = Q.card := sum_polar_deg_part_eq_card fun q hq => (hQrb q hq).1
  have hs1 : ∑ p ∈ P1, deg p = Q.card := sum_polar_deg_part_eq_card fun q hq => (hQrb q hq).2.1
  have hs2 : ∑ p ∈ P2, deg p = Q.card := sum_polar_deg_part_eq_card fun q hq => (hQrb q hq).2.2.1
  have hs3 : ∑ p ∈ P3, deg p = Q.card := sum_polar_deg_part_eq_card fun q hq => (hQrb q hq).2.2.2
  have hsU : ∑ p ∈ P0 ∪ P1 ∪ P2 ∪ P3, deg p = 4 * Q.card := by
    rw [sum_union_four_disjoint deg hd01 hd02 hd03 hd12 hd13 hd23, hs0, hs1, hs2, hs3]
    omega
  exact ⟨hs0, hs1, hs2, hs3, hsU⟩

/-- Star degree cap for four-regular polar unit dot-product systems: `3 * deg p ≤ |U| - 1`. -/
lemma polar_star_deg_cap {U Q : Finset ℝ²}
    (hQ4 : ∀ q ∈ Q, (U.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4)
    {p : ℝ²} (hp : p ∈ U) :
    3 * (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card ≤ U.card - 1 := by
  let Qp := Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)
  let rem : ℝ² → Finset ℝ² := fun q => (U.filter (fun x => x 0 * q 0 + x 1 * q 1 = 1)).erase p
  have hdisj : (Qp : Set ℝ²).PairwiseDisjoint rem := by
    intro q1 hq1 q2 hq2 hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    obtain ⟨hxp, hxF1⟩ := Finset.mem_erase.mp hx1
    obtain ⟨_, hxF2⟩ := Finset.mem_erase.mp hx2
    exact hne (polar_unique_of_two_pts hxp.symm
      (Finset.mem_filter.mp hq1).2 (Finset.mem_filter.mp hxF1).2
      (Finset.mem_filter.mp hq2).2 (Finset.mem_filter.mp hxF2).2)
  have hcard3 : ∀ q ∈ Qp, (rem q).card = 3 := by
    intro q hq
    obtain ⟨hqQ, hpq⟩ := Finset.mem_filter.mp hq
    have hpF : p ∈ U.filter (fun x => x 0 * q 0 + x 1 * q 1 = 1) := Finset.mem_filter.mpr ⟨hp, hpq⟩
    dsimp [rem]
    rw [Finset.card_erase_of_mem hpF, hQ4 q hqQ]
  have hsubU : Qp.biUnion rem ⊆ U.erase p := by
    intro x hx
    obtain ⟨q, _, hxq⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxp, hxF⟩ := Finset.mem_erase.mp hxq
    exact Finset.mem_erase.mpr ⟨hxp, (Finset.mem_filter.mp hxF).1⟩
  calc
    3 * Qp.card = ∑ q ∈ Qp, (rem q).card := by
      rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Qp.biUnion rem).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (U.erase p).card := Finset.card_le_card hsubU
    _ = U.card - 1 := Finset.card_erase_of_mem hp

/-- Cross-part degree cap for polar systems: if `X, Y` are disjoint and every `q ∈ Q` meets `Y`
in `1` point, then every `p ∈ X` satisfies `deg p ≤ |Y|`. -/
lemma polar_cross_part_deg_cap {X Y Q : Finset ℝ²}
    (hdisj : Disjoint X Y)
    (hY : ∀ q ∈ Q, (Y.filter (fun y => y 0 * q 0 + y 1 * q 1 = 1)).card = 1)
    {p : ℝ²} (hp : p ∈ X) :
    (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card ≤ Y.card := by
  have hex : ∀ q ∈ Q, ∃ y : ℝ², y ∈ Y ∧ y 0 * q 0 + y 1 * q 1 = 1 := by
    intro q hq
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hY q hq)
    have hym : y ∈ Y.filter (fun y => y 0 * q 0 + y 1 * q 1 = 1) := by
      rw [hy]; exact Finset.mem_singleton_self y
    exact ⟨y, (Finset.mem_filter.mp hym).1, (Finset.mem_filter.mp hym).2⟩
  choose g hgY hginc using hex
  let proj : ℝ² → ℝ² := fun q => if h : q ∈ Q then g q h else 0
  refine Finset.card_le_card_of_injOn proj ?_ ?_
  · intro q hq
    have hqQ : q ∈ Q := (Finset.mem_filter.mp hq).1
    change proj q ∈ Y
    dsimp only [proj]
    rw [dif_pos hqQ]
    exact hgY q hqQ
  · intro q1 hq1 q2 hq2 heq
    obtain ⟨hq1Q, hp1⟩ := Finset.mem_filter.mp hq1
    obtain ⟨hq2Q, hp2⟩ := Finset.mem_filter.mp hq2
    have hgeq : g q1 hq1Q = g q2 hq2Q := by
      change proj q1 = proj q2 at heq
      dsimp only [proj] at heq
      rwa [dif_pos hq1Q, dif_pos hq2Q] at heq
    have hne : p ≠ g q1 hq1Q := fun h => Finset.disjoint_left.mp hdisj hp (h ▸ hgY q1 hq1Q)
    exact polar_unique_of_two_pts hne hp1 (hginc q1 hq1Q) hp2 (hgeq ▸ hginc q2 hq2Q)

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

lemma bucket_incidence_bounds {U W : Finset ℝ²} {f : ℝ² → ℕ} {D M : ℕ}
    (hWU : W ⊆ U) (hsum : ∑ p ∈ U, f p = M) (hD : ∀ p ∈ W, D ≤ f p) :
    W.card * D ≤ M ∧ W.card * D ^ 2 ≤ ∑ p ∈ W, (f p) ^ 2 := by
  have h1 : W.card * D ≤ ∑ p ∈ W, f p := by
    calc
      W.card * D = ∑ _p ∈ W, D := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ W, f p := Finset.sum_le_sum fun p hp => hD p hp
  have h2 : ∑ p ∈ W, f p ≤ M := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset hWU
  have h3 : W.card * D ^ 2 ≤ ∑ p ∈ W, (f p) ^ 2 := by
    calc
      W.card * D ^ 2 = ∑ _p ∈ W, D ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ W, (f p) ^ 2 := Finset.sum_le_sum fun p hp => Nat.pow_le_pow_left (hD p hp) 2
  exact ⟨h1.trans h2, h3⟩

lemma bucket_part_pigeonhole {P0 P1 P2 P3 W : Finset ℝ²}
    (hWU : W ⊆ P0 ∪ P1 ∪ P2 ∪ P3) :
    ∃ W0 : Finset ℝ², W0 ⊆ W ∧ (W0 ⊆ P0 ∨ W0 ⊆ P1 ∨ W0 ⊆ P2 ∨ W0 ⊆ P3) ∧ W.card ≤ 4 * W0.card := by
  have hcov : W ⊆ (W ∩ P0) ∪ (W ∩ P1) ∪ (W ∩ P2) ∪ (W ∩ P3) := by
    intro p hp
    have hpU := hWU hp
    simp only [Finset.mem_union, Finset.mem_inter] at hpU ⊢
    rcases hpU with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl ⟨hp, h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hp, h⟩))
    · exact Or.inl (Or.inr ⟨hp, h⟩)
    · exact Or.inr ⟨hp, h⟩
  have hcard : W.card ≤ (W ∩ P0).card + (W ∩ P1).card + (W ∩ P2).card + (W ∩ P3).card := by
    calc
      W.card ≤ ((W ∩ P0) ∪ (W ∩ P1) ∪ (W ∩ P2) ∪ (W ∩ P3)).card := Finset.card_le_card hcov
      _ ≤ ((W ∩ P0) ∪ (W ∩ P1) ∪ (W ∩ P2)).card + (W ∩ P3).card := Finset.card_union_le _ _
      _ ≤ ((W ∩ P0) ∪ (W ∩ P1)).card + (W ∩ P2).card + (W ∩ P3).card := by
            gcongr; exact Finset.card_union_le _ _
      _ ≤ (W ∩ P0).card + (W ∩ P1).card + (W ∩ P2).card + (W ∩ P3).card := by
            gcongr; exact Finset.card_union_le _ _
  by_cases h0 : W.card ≤ 4 * (W ∩ P0).card
  · exact ⟨W ∩ P0, Finset.inter_subset_left, Or.inl Finset.inter_subset_right, h0⟩
  · by_cases h1 : W.card ≤ 4 * (W ∩ P1).card
    · exact ⟨W ∩ P1, Finset.inter_subset_left, Or.inr (Or.inl Finset.inter_subset_right), h1⟩
    · by_cases h2 : W.card ≤ 4 * (W ∩ P2).card
      · exact ⟨W ∩ P2, Finset.inter_subset_left,
          Or.inr (Or.inr (Or.inl Finset.inter_subset_right)), h2⟩
      · exact ⟨W ∩ P3, Finset.inter_subset_left,
          Or.inr (Or.inr (Or.inr Finset.inter_subset_right)), by omega⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R13_H2_R2.H2 := by
  intro h1 h2 ρ hρ
  obtain ⟨c, hc, N1, hbuck⟩ := h1 ρ hρ
  obtain ⟨N2, hsparse⟩ := h2 ρ c hρ hc
  refine ⟨max N1 N2, ?_⟩
  intro P0 P1 P2 P3 Q U hN hd01 hd02 hd03 hd12 hd13 hd23
    hno5 hpack hP0 hP1 hP2 hP3 hQrb hmindeg hcubic
  let deg : ℝ² → ℕ := fun p => (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card
  have hUcard : U.card = P0.card + P1.card + P2.card + P3.card :=
    card_union_four_disjoint hd01 hd02 hd03 hd12 hd13 hd23
  have hQ4U : ∀ q ∈ Q, (U.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4 :=
    fun q hq => polar_four_regular_on_U hd01 hd02 hd03 hd12 hd13 hd23
      (hQrb q hq).1 (hQrb q hq).2.1 (hQrb q hq).2.2.1 (hQrb q hq).2.2.2
  have hstar : ∀ p ∈ U, 3 * deg p ≤ U.card - 1 :=
    fun p hp => polar_star_deg_cap hQ4U hp
  obtain ⟨hs0, hs1, hs2, hs3, hsU⟩ :=
    sum_polar_deg_parts_and_union hd01 hd02 hd03 hd12 hd13 hd23 hQrb
  have henergy : 16 * Q.card ^ 2 ≤ U.card * ∑ p ∈ U, deg p ^ 2 := by
    have hcs := nat_sq_sum_le_card_mul_sum_sq U deg
    rw [hsU] at hcs
    have h16 : (4 * Q.card) ^ 2 = 16 * Q.card ^ 2 := by ring
    rwa [h16] at hcs
  obtain ⟨W, D, hWU, hWcard, hDge, hDle, hWD, hWdeg⟩ :=
    hbuck U Q ((le_max_left N1 N2).trans hN) hstar hmindeg
  obtain ⟨hWinc, hWenergy⟩ :=
    bucket_incidence_bounds hWU hsU (fun p hp => (hWdeg p hp).1)
  obtain ⟨W0, hW0W, hW0part, hW0card⟩ := bucket_part_pigeonhole hWU
  exact hsparse P0 P1 P2 P3 W W0 Q D ((le_max_right N1 N2).trans hN)
    hd01 hd02 hd03 hd12 hd13 hd23 hUcard hno5 hpack hP0 hP1 hP2 hP3 hQrb
    (fun p hp => ⟨hmindeg p hp, hstar p hp⟩) hcubic
    hs0 hs1 hs2 hs3 hsU henergy
    hWU hW0W hW0part hW0card hWcard hDge hDle hWD hWinc hWenergy hWdeg

end OMA.R_Erdos101_erdos_101_R13_H2_R2_H2_R2
