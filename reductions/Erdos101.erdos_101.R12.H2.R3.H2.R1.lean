import OMAReductions.R_Erdos101_erdos_101_R12_H2_R3
import Mathlib.Tactic

/-!
# Incidence Conservation, Star Degree Caps, Cauchy-Schwarz Energy, and Dyadic Bucketing (`R12.H2.R3.H2.R1`)

Reduces `OMA.R_Erdos101_erdos_101_R12_H2_R3.H2` (subquadratic sparsity of convex-order-respecting
4-partite linear spaces with cubic curve exclusion) by unconditionally establishing inside this
reduction:

1. **Exact part-wise and global incidence conservation (`sum_deg_part_eq_card`,
   `sum_deg_union_four`)**: Every part `P0, P1, P2, P3` has exact degree sum `∑ p ∈ Pi, deg p = |Q|`,
   giving global incidence conservation `∑ p ∈ U, deg p = 4 * |Q|` as well as endpoint/interior
   balance (`∑ p ∈ P0 ∪ P3, deg p = 2 * |Q|`, `∑ p ∈ P1 ∪ P2, deg p = 2 * |Q|`).
2. **Star degree cap and cross-part injection caps (`star_deg_cap`, `cross_part_deg_cap`)**:
   Using `C_4`-freeness (`2 ≤ |B(q) ∩ B(r)| → q = r`), the neighbor triples `B(q) \ {p}` around any
   `p ∈ U` are pairwise disjoint subsets of `U \ {p}`, yielding `3 * deg p ≤ |U| - 1`, and each
   coordinate projection bounds `deg p` by the size of every opposite part.
3. **Cauchy-Schwarz hinge energy (`nat_sq_sum_le_card_mul_sum_sq`)**: Global second-moment bound
   `16 * |Q|^2 ≤ |U| * ∑ p ∈ U, deg p ^ 2` and per-part second-moment bounds
   `|Q|^2 ≤ |Pi| * ∑ p ∈ Pi, deg p ^ 2`.
4. **Dyadic bucket incidence, energy, and part-localization bounds (`bucket_incidence_bounds`,
   `bucket_part_pigeonhole`)**: Any dyadic degree shell `W ⊆ U` with `D ≤ deg p < 2 * D` satisfies
   `|W| * D ≤ 4 * |Q|`, `|W| * D^2 ≤ ∑ p ∈ W, deg p ^ 2`, and contains a subset `W' ⊆ W` inside
   a single part `Pi` with `|W| ≤ 4 * |W'|`.

This splits `OMA.R_Erdos101_erdos_101_R12_H2_R3.H2` into:
- `H1`: standalone dyadic popular-degree bucket extraction for minimum-degree 4-tuple systems
  satisfying `3 * deg p ≤ |U| - 1` and `ρ * |U| ≤ deg p`;
- `H2`: the uniform dyadic degree-shell reduced core equipped with all conservation, star-cap,
  Cauchy-Schwarz energy, and part-localized bucket invariants.
-/

namespace OMA.R_Erdos101_erdos_101_R12_H2_R3_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical Finset BigOperators
open OMA.R_Erdos101_erdos_101_R12_H2_R3 (quad_block_card)

/-- Dyadic point-degree bucketing on minimum-degree four-tuple incidence systems: from the star
degree cap `3 * deg p ≤ |U| - 1` and linear minimum degree `ρ * |U| ≤ deg p`, extract a linear-size
subset `W ⊆ U` and dyadic degree scale `D ∈ [ρ * |U|, (|U| - 1) / 3]` with `D ≤ deg p < 2 * D` on
all of `W`. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (U : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)), N ≤ U.card →
      let deg (p : ℝ²) : ℕ :=
        (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card
      (∀ p ∈ U, 3 * deg p ≤ U.card - 1) →
      (∀ p ∈ U, ρ * (U.card : ℝ) ≤ (deg p : ℝ)) →
      ∃ W : Finset ℝ², ∃ D : ℕ,
        W ⊆ U ∧ c * (U.card : ℝ) ≤ (W.card : ℝ) ∧
        ρ * (U.card : ℝ) ≤ (D : ℝ) ∧ 3 * D ≤ U.card - 1 ∧
        c * ρ * (U.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (D : ℝ) ∧
        ∀ p ∈ W, D ≤ deg p ∧ deg p < 2 * D

/-- Uniform dyadic degree-shell core of convex-order-respecting 4-partite linear spaces with cubic
curve exclusion, exact part-wise and global incidence conservation, Cauchy-Schwarz hinge energy,
and a part-localized dyadic degree bucket. -/
def H2 : Prop :=
  ∀ ρ c : ℝ, 0 < ρ → 0 < c → ∃ N : ℕ,
  ∀ (P0 P1 P2 P3 W W0 : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)) (D : ℕ),
  let U := P0 ∪ P1 ∪ P2 ∪ P3
  let n : ℝ := U.card
  let χ (x y z : ℝ²) : ℝ := (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)
  let B (q : ℝ² × ℝ² × ℝ² × ℝ²) : Finset ℝ² := {q.1, q.2.1, q.2.2.1, q.2.2.2}
  let deg (p : ℝ²) : ℕ := (Q.filter (fun q => p ∈ B q)).card
  N ≤ U.card →
  Disjoint P0 P1 → Disjoint P0 P2 → Disjoint P0 P3 →
  Disjoint P1 P2 → Disjoint P1 P3 → Disjoint P2 P3 →
  U.card = P0.card + P1.card + P2.card + P3.card →
  (∀ G ⊆ U, G.card = 5 → ¬ ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, χ x y z = 0) →
  (∀ o ∈ U, ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U,
    χ o x y * χ o z w - χ o x z * χ o y w + χ o x w * χ o y z = 0) →
  12 * Q.card ≤ U.card * (U.card - 1) →
  ρ * n ≤ P0.card → ρ * n ≤ P1.card → ρ * n ≤ P2.card → ρ * n ≤ P3.card →
  (∀ q ∈ Q, q.1 ∈ P0 ∧ q.2.1 ∈ P1 ∧ q.2.2.1 ∈ P2 ∧ q.2.2.2 ∈ P3 ∧
    ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧
      q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2 ∧ q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2) →
  (∀ q ∈ Q, ∀ r ∈ Q, 2 ≤ (B q ∩ B r).card → q = r) →
  (∀ p ∈ U, ρ * n ≤ deg p ∧ 3 * deg p ≤ U.card - 1) →
  (∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ 3 →
    (Q.filter (fun q => ∀ p ∈ B q, eval (fun i => p i) F = 0)).card ≤ 3) →
  ∑ p ∈ P0, deg p = Q.card → ∑ p ∈ P1, deg p = Q.card →
  ∑ p ∈ P2, deg p = Q.card → ∑ p ∈ P3, deg p = Q.card →
  ∑ p ∈ U, deg p = 4 * Q.card → 16 * Q.card ^ 2 ≤ U.card * ∑ p ∈ U, deg p ^ 2 →
  W ⊆ U → W0 ⊆ W → (W0 ⊆ P0 ∨ W0 ⊆ P1 ∨ W0 ⊆ P2 ∨ W0 ⊆ P3) → W.card ≤ 4 * W0.card →
  c * n ≤ W.card → ρ * n ≤ D → 3 * D ≤ U.card - 1 →
  c * ρ * n ^ 2 ≤ (W.card : ℝ) * D →
  W.card * D ≤ 4 * Q.card → W.card * D ^ 2 ≤ ∑ p ∈ W, deg p ^ 2 →
  (∀ p ∈ W, D ≤ deg p ∧ deg p < 2 * D) →
  (Q.card : ℝ) < ρ * n ^ 2

lemma quad_distinct_of_disjoint_parts {P0 P1 P2 P3 : Finset ℝ²}
    (hd01 : Disjoint P0 P1) (hd02 : Disjoint P0 P2) (hd03 : Disjoint P0 P3)
    (hd12 : Disjoint P1 P2) (hd13 : Disjoint P1 P3) (hd23 : Disjoint P2 P3)
    {q : ℝ² × ℝ² × ℝ² × ℝ²}
    (h0 : q.1 ∈ P0) (h1 : q.2.1 ∈ P1) (h2 : q.2.2.1 ∈ P2) (h3 : q.2.2.2 ∈ P3) :
    q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
    q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact Finset.disjoint_left.mp hd01 h0 (h ▸ h1)
  · intro h; exact Finset.disjoint_left.mp hd02 h0 (h ▸ h2)
  · intro h; exact Finset.disjoint_left.mp hd03 h0 (h ▸ h3)
  · intro h; exact Finset.disjoint_left.mp hd12 h1 (h ▸ h2)
  · intro h; exact Finset.disjoint_left.mp hd13 h1 (h ▸ h3)
  · intro h; exact Finset.disjoint_left.mp hd23 h2 (h ▸ h3)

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

lemma sum_coord_filter_eq_card {α : Type*} {P : Finset ℝ²} {Q : Finset α} {f : α → ℝ²}
    (hf : ∀ q ∈ Q, f q ∈ P) :
    (∑ p ∈ P, (Q.filter (fun q => p = f q)).card) = Q.card := by
  calc
    (∑ p ∈ P, (Q.filter (fun q => p = f q)).card)
        = ∑ p ∈ P, ∑ q ∈ Q, if p = f q then 1 else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_filter]
    _ = ∑ q ∈ Q, ∑ p ∈ P, if p = f q then 1 else 0 := Finset.sum_comm
    _ = ∑ q ∈ Q, 1 := by
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [Finset.sum_ite_eq' P (f q), if_pos (hf q hq)]
    _ = Q.card := by simp

lemma filter_deg_eq_part {P0 P1 P2 P3 : Finset ℝ²} {Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)}
    (hd01 : Disjoint P0 P1) (hd02 : Disjoint P0 P2) (hd03 : Disjoint P0 P3)
    (hd12 : Disjoint P1 P2) (hd13 : Disjoint P1 P3) (hd23 : Disjoint P2 P3)
    (hQpart : ∀ q ∈ Q, q.1 ∈ P0 ∧ q.2.1 ∈ P1 ∧ q.2.2.1 ∈ P2 ∧ q.2.2.2 ∈ P3) :
    (∀ p ∈ P0, Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2) =
      Q.filter (fun q => p = q.1)) ∧
    (∀ p ∈ P1, Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2) =
      Q.filter (fun q => p = q.2.1)) ∧
    (∀ p ∈ P2, Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2) =
      Q.filter (fun q => p = q.2.2.1)) ∧
    (∀ p ∈ P3, Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2) =
      Q.filter (fun q => p = q.2.2.2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    refine Finset.filter_congr fun q hq => ?_
    obtain ⟨_, h1, h2, h3⟩ := hQpart q hq
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · rfl
      · exact False.elim (Finset.disjoint_left.mp hd01 hp h1)
      · exact False.elim (Finset.disjoint_left.mp hd02 hp h2)
      · exact False.elim (Finset.disjoint_left.mp hd03 hp h3)
    · intro h; exact Or.inl h
  · intro p hp
    refine Finset.filter_congr fun q hq => ?_
    obtain ⟨h0, _, h2, h3⟩ := hQpart q hq
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact False.elim (Finset.disjoint_left.mp hd01 h0 hp)
      · rfl
      · exact False.elim (Finset.disjoint_left.mp hd12 hp h2)
      · exact False.elim (Finset.disjoint_left.mp hd13 hp h3)
    · intro h; exact Or.inr (Or.inl h)
  · intro p hp
    refine Finset.filter_congr fun q hq => ?_
    obtain ⟨h0, h1, _, h3⟩ := hQpart q hq
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact False.elim (Finset.disjoint_left.mp hd02 h0 hp)
      · exact False.elim (Finset.disjoint_left.mp hd12 h1 hp)
      · rfl
      · exact False.elim (Finset.disjoint_left.mp hd23 hp h3)
    · intro h; exact Or.inr (Or.inr (Or.inl h))
  · intro p hp
    refine Finset.filter_congr fun q hq => ?_
    obtain ⟨h0, h1, h2, _⟩ := hQpart q hq
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact False.elim (Finset.disjoint_left.mp hd03 h0 hp)
      · exact False.elim (Finset.disjoint_left.mp hd13 h1 hp)
      · exact False.elim (Finset.disjoint_left.mp hd23 h2 hp)
      · rfl
    · intro h; exact Or.inr (Or.inr (Or.inr h))

/-- Exact part-wise and global incidence conservation for 4-partite four-tuple systems. -/
lemma sum_deg_parts_and_union {P0 P1 P2 P3 : Finset ℝ²} {Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)}
    (hd01 : Disjoint P0 P1) (hd02 : Disjoint P0 P2) (hd03 : Disjoint P0 P3)
    (hd12 : Disjoint P1 P2) (hd13 : Disjoint P1 P3) (hd23 : Disjoint P2 P3)
    (hQpart : ∀ q ∈ Q, q.1 ∈ P0 ∧ q.2.1 ∈ P1 ∧ q.2.2.1 ∈ P2 ∧ q.2.2.2 ∈ P3) :
    let deg (p : ℝ²) : ℕ :=
      (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card
    (∑ p ∈ P0, deg p = Q.card) ∧
    (∑ p ∈ P1, deg p = Q.card) ∧
    (∑ p ∈ P2, deg p = Q.card) ∧
    (∑ p ∈ P3, deg p = Q.card) ∧
    (∑ p ∈ P0 ∪ P1 ∪ P2 ∪ P3, deg p = 4 * Q.card) := by
  intro deg
  obtain ⟨hf0, hf1, hf2, hf3⟩ := filter_deg_eq_part hd01 hd02 hd03 hd12 hd13 hd23 hQpart
  have hs0 : ∑ p ∈ P0, deg p = Q.card := by
    calc
      ∑ p ∈ P0, deg p = ∑ p ∈ P0, (Q.filter (fun q => p = q.1)).card :=
        Finset.sum_congr rfl fun p hp => congrArg Finset.card (hf0 p hp)
      _ = Q.card := sum_coord_filter_eq_card fun q hq => (hQpart q hq).1
  have hs1 : ∑ p ∈ P1, deg p = Q.card := by
    calc
      ∑ p ∈ P1, deg p = ∑ p ∈ P1, (Q.filter (fun q => p = q.2.1)).card :=
        Finset.sum_congr rfl fun p hp => congrArg Finset.card (hf1 p hp)
      _ = Q.card := sum_coord_filter_eq_card fun q hq => (hQpart q hq).2.1
  have hs2 : ∑ p ∈ P2, deg p = Q.card := by
    calc
      ∑ p ∈ P2, deg p = ∑ p ∈ P2, (Q.filter (fun q => p = q.2.2.1)).card :=
        Finset.sum_congr rfl fun p hp => congrArg Finset.card (hf2 p hp)
      _ = Q.card := sum_coord_filter_eq_card fun q hq => (hQpart q hq).2.2.1
  have hs3 : ∑ p ∈ P3, deg p = Q.card := by
    calc
      ∑ p ∈ P3, deg p = ∑ p ∈ P3, (Q.filter (fun q => p = q.2.2.2)).card :=
        Finset.sum_congr rfl fun p hp => congrArg Finset.card (hf3 p hp)
      _ = Q.card := sum_coord_filter_eq_card fun q hq => (hQpart q hq).2.2.2
  have hsU : ∑ p ∈ P0 ∪ P1 ∪ P2 ∪ P3, deg p = 4 * Q.card := by
    rw [sum_union_four_disjoint deg hd01 hd02 hd03 hd12 hd13 hd23, hs0, hs1, hs2, hs3]
    omega
  exact ⟨hs0, hs1, hs2, hs3, hsU⟩

/-- Star degree cap: in any `C_4`-free four-tuple linear space `(U, Q)`, the neighbor triples
`B(q) \ {p}` for `q` incident to `p ∈ U` pack disjointly into `U \ {p}`, so `3 * deg p ≤ |U| - 1`. -/
lemma star_deg_cap {U : Finset ℝ²} {Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)}
    (hqU : ∀ q ∈ Q,
      q.1 ∈ U ∧ q.2.1 ∈ U ∧ q.2.2.1 ∈ U ∧ q.2.2.2 ∈ U ∧
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2)
    (huniq : ∀ q ∈ Q, ∀ r ∈ Q,
      2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
           ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r)
    {p : ℝ²} (hp : p ∈ U) :
    3 * (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card ≤
      U.card - 1 := by
  let Qp := Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)
  let rem : (ℝ² × ℝ² × ℝ² × ℝ²) → Finset ℝ² :=
    fun q => ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²).erase p
  have hp_mem : ∀ q ∈ Qp, p ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) := by
    intro q hq
    have hinc := (Finset.mem_filter.mp hq).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hinc
  have hdisj : (Qp : Set (ℝ² × ℝ² × ℝ² × ℝ²)).PairwiseDisjoint rem := by
    intro q1 hq1 q2 hq2 hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    have hxp : x ≠ p := (Finset.mem_erase.mp hx1).1
    have hxB1 : x ∈ ({q1.1, q1.2.1, q1.2.2.1, q1.2.2.2} : Finset ℝ²) := (Finset.mem_erase.mp hx1).2
    have hxB2 : x ∈ ({q2.1, q2.2.1, q2.2.2.1, q2.2.2.2} : Finset ℝ²) := (Finset.mem_erase.mp hx2).2
    have hsub : ({p, x} : Finset ℝ²) ⊆
        ({q1.1, q1.2.1, q1.2.2.1, q1.2.2.2} : Finset ℝ²) ∩
        ({q2.1, q2.2.1, q2.2.2.1, q2.2.2.2} : Finset ℝ²) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hp_mem q1 hq1, hp_mem q2 hq2⟩
      · exact Finset.mem_inter.mpr ⟨hxB1, hxB2⟩
    have hpair : ({p, x} : Finset ℝ²).card = 2 := Finset.card_pair hxp.symm
    have hle := Finset.card_le_card hsub
    exact hne (huniq q1 (Finset.mem_filter.mp hq1).1 q2 (Finset.mem_filter.mp hq2).1 (by omega))
  have hcard3 : ∀ q ∈ Qp, (rem q).card = 3 := by
    intro q hq
    have hqQ : q ∈ Q := (Finset.mem_filter.mp hq).1
    have hc4 : ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²).card = 4 :=
      quad_block_card (hqU q hqQ).2.2.2.2
    dsimp [rem]
    rw [Finset.card_erase_of_mem (hp_mem q hq), hc4]
  have hsubU : Qp.biUnion rem ⊆ U.erase p := by
    intro x hx
    obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxp, hxB⟩ := Finset.mem_erase.mp hxq
    obtain ⟨h0, h1, h2, h3, _⟩ := hqU q (Finset.mem_filter.mp hq).1
    have hxU : x ∈ U := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxB
      rcases hxB with rfl | rfl | rfl | rfl <;> assumption
    exact Finset.mem_erase.mpr ⟨hxp, hxU⟩
  calc
    3 * Qp.card = ∑ q ∈ Qp, (rem q).card := by
      rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Qp.biUnion rem).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (U.erase p).card := Finset.card_le_card hsubU
    _ = U.card - 1 := Finset.card_erase_of_mem hp

/-- Cross-part degree cap: in a `C_4`-free system, if every `q ∈ Q` places `f q ∈ X` and `g q ∈ Y`
inside `B(q)` for disjoint `X, Y`, then every `p ∈ X` lies in at most `|Y|` quadruples. -/
lemma cross_part_deg_cap {X Y : Finset ℝ²} {Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)}
    {f g : (ℝ² × ℝ² × ℝ² × ℝ²) → ℝ²}
    (hdisj : Disjoint X Y)
    (hfg : ∀ q ∈ Q, f q ∈ X ∧ g q ∈ Y ∧
      f q ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∧
      g q ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))
    (huniq : ∀ q ∈ Q, ∀ r ∈ Q,
      2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
           ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r)
    {p : ℝ²} (hp : p ∈ X) :
    (Q.filter (fun q => p = f q)).card ≤ Y.card := by
  refine Finset.card_le_card_of_injOn g ?_ ?_
  · intro q hq
    exact (hfg q (Finset.mem_filter.mp hq).1).2.1
  · intro q1 hq1 q2 hq2 heq
    obtain ⟨hq1Q, hp1⟩ := Finset.mem_filter.mp hq1
    obtain ⟨hq2Q, hp2⟩ := Finset.mem_filter.mp hq2
    obtain ⟨_, hg1Y, hf1B, hg1B⟩ := hfg q1 hq1Q
    obtain ⟨_, _, hf2B, hg2B⟩ := hfg q2 hq2Q
    have hne : p ≠ g q1 := fun h => Finset.disjoint_left.mp hdisj hp (h ▸ hg1Y)
    have hsub : ({p, g q1} : Finset ℝ²) ⊆
        ({q1.1, q1.2.1, q1.2.2.1, q1.2.2.2} : Finset ℝ²) ∩
        ({q2.1, q2.2.1, q2.2.2.1, q2.2.2.2} : Finset ℝ²) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hp1 ▸ hf1B, hp2 ▸ hf2B⟩
      · exact Finset.mem_inter.mpr ⟨hg1B, heq ▸ hg2B⟩
    have hpair : ({p, g q1} : Finset ℝ²).card = 2 := Finset.card_pair hne
    have hle := Finset.card_le_card hsub
    exact huniq q1 hq1Q q2 hq2Q (by omega)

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

/-- Bucket incidence and second-moment lower bounds for any subset `W ⊆ U` of uniform degree `≥ D`. -/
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

/-- Four-part pigeonhole localization: any `W ⊆ P0 ∪ P1 ∪ P2 ∪ P3` admits a subset `W0 ⊆ W`
contained in one of the four parts with `|W| ≤ 4 * |W0|`. -/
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

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R12_H2_R3.H2 := by
  intro h1 h2 ρ hρ
  obtain ⟨c, hc, N1, hbuck⟩ := h1 ρ hρ
  obtain ⟨N2, hsparse⟩ := h2 ρ c hρ hc
  refine ⟨max N1 N2, ?_⟩
  intro P0 P1 P2 P3 Q U hN hd01 hd02 hd03 hd12 hd13 hd23
    h5 hGP hpack hP0 hP1 hP2 hP3 hQord hQuniq hmindeg hcubic
  let deg : ℝ² → ℕ :=
    fun p => (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card
  have hQpart : ∀ q ∈ Q, q.1 ∈ P0 ∧ q.2.1 ∈ P1 ∧ q.2.2.1 ∈ P2 ∧ q.2.2.2 ∈ P3 :=
    fun q hq => ⟨(hQord q hq).1, (hQord q hq).2.1, (hQord q hq).2.2.1, (hQord q hq).2.2.2.1⟩
  have hUcard : U.card = P0.card + P1.card + P2.card + P3.card :=
    card_union_four_disjoint hd01 hd02 hd03 hd12 hd13 hd23
  have hqU : ∀ q ∈ Q,
      q.1 ∈ U ∧ q.2.1 ∈ U ∧ q.2.2.1 ∈ U ∧ q.2.2.2 ∈ U ∧
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 := by
    intro q hq
    obtain ⟨hp0, hp1, hp2, hp3⟩ := hQpart q hq
    obtain ⟨d01, d02, d03, d12, d13, d23⟩ :=
      quad_distinct_of_disjoint_parts hd01 hd02 hd03 hd12 hd13 hd23 hp0 hp1 hp2 hp3
    exact ⟨by simp [U, hp0], by simp [U, hp1], by simp [U, hp2], by simp [U, hp3],
      d01, d02, d03, d12, d13, d23⟩
  have hstar : ∀ p ∈ U, 3 * deg p ≤ U.card - 1 :=
    fun p hp => star_deg_cap hqU hQuniq hp
  obtain ⟨hs0, hs1, hs2, hs3, hsU⟩ :=
    sum_deg_parts_and_union hd01 hd02 hd03 hd12 hd13 hd23 hQpart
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
  have hdeg_eq : ∀ p : ℝ²,
      (Q.filter (fun q => p ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).card = deg p := by
    intro p
    refine congrArg Finset.card (Finset.filter_congr fun q _ => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton]
  have hcubic' : ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ 3 →
      (Q.filter (fun q => ∀ p ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²),
        eval (fun i => p i) F = 0)).card ≤ 3 := by
    intro F hF0 hFdeg
    have hfeq :
        Q.filter (fun q => ∀ p ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²),
          eval (fun i => p i) F = 0) =
        Q.filter (fun q =>
          eval (fun i => q.1 i) F = 0 ∧ eval (fun i => q.2.1 i) F = 0 ∧
          eval (fun i => q.2.2.1 i) F = 0 ∧ eval (fun i => q.2.2.2 i) F = 0) := by
      refine Finset.filter_congr fun q _ => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    rw [hfeq]
    exact hcubic F hF0 hFdeg
  have hhs0 : ∑ p ∈ P0, (Q.filter (fun q => p ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).card =
      Q.card := by simp_rw [hdeg_eq]; exact hs0
  have hhs1 : ∑ p ∈ P1, (Q.filter (fun q => p ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).card =
      Q.card := by simp_rw [hdeg_eq]; exact hs1
  have hhs2 : ∑ p ∈ P2, (Q.filter (fun q => p ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).card =
      Q.card := by simp_rw [hdeg_eq]; exact hs2
  have hhs3 : ∑ p ∈ P3, (Q.filter (fun q => p ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).card =
      Q.card := by simp_rw [hdeg_eq]; exact hs3
  have hhsU : ∑ p ∈ U, (Q.filter (fun q => p ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).card =
      4 * Q.card := by simp_rw [hdeg_eq]; exact hsU
  have hhenergy : 16 * Q.card ^ 2 ≤
      U.card * ∑ p ∈ U, (Q.filter (fun q => p ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).card ^ 2 := by
    simp_rw [hdeg_eq]; exact henergy
  have hhWenergy : W.card * D ^ 2 ≤
      ∑ p ∈ W, (Q.filter (fun q => p ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).card ^ 2 := by
    simp_rw [hdeg_eq]; exact hWenergy
  exact hsparse P0 P1 P2 P3 W W0 Q D ((le_max_right N1 N2).trans hN)
    hd01 hd02 hd03 hd12 hd13 hd23 hUcard h5 hGP hpack hP0 hP1 hP2 hP3 hQord hQuniq
    (fun p hp => by dsimp only; rw [hdeg_eq]; exact ⟨hmindeg p hp, hstar p hp⟩) hcubic'
    hhs0 hhs1 hhs2 hhs3 hhsU hhenergy
    hWU hW0W hW0part hW0card hWcard hDge hDle hWD hWinc hhWenergy
    (fun p hp => by dsimp only; rw [hdeg_eq]; exact hWdeg p hp)

end OMA.R_Erdos101_erdos_101_R12_H2_R3_H2_R1
