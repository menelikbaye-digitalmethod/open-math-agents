import OMAReductions.R_Erdos101_erdos_101_R4

/-!
# Four-partite rainbow pair-packing, Cauchy-Schwarz degree energy, and dyadic V0-bucketing

Reduces `OMA.R_Erdos101_erdos_101_R4.H2` (regularized four-partite rainbow four-point-line
sparsity) via pure extremal incidence inequalities and dyadic degree bucketing, without any
coordinate change.

Unconditionally proved below:
1. `rainbow_star_le_part`: for every `p ∈ V0`, distinct rainbow lines `L ∈ A` through `p` hit
   distinct points of `V1`, `V2`, and `V3`, giving
   `(A.filter (fun L => p ∈ L)).card ≤ min V1.card (min V2.card V3.card)`.
2. `rainbow_double_count_V0`: exact rainbow incidence sum
   `∑ p ∈ V0, (A.filter (fun L => p ∈ L)).card = A.card`, hence `A.card ≤ V0.card * V1.card`.
3. `rainbow_cauchy_schwarz_energy`: exact second-moment degree-energy lower bound
   `(A.card : ℝ) ^ 2 ≤ (V0.card : ℝ) * ∑ p ∈ V0, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2`.

This splits `OMA.R_Erdos101_erdos_101_R4.H2` into:
- `H1`: dyadic `V0`-degree bucketing (`∃ B0 ⊆ V0, ∃ D : ℕ` with `η |V| ≤ D`,
  `D ≤ min |V1| (min |V2| |V3|)`, `c |V| ≤ |B0|`, `c |V|² ≤ |B0| * D`, and
  `D ≤ deg_A(p) < 2 * D` for every `p ∈ B0`);
- `H2`: subquadratic sparsity of dyadic `D`-near-regular four-partite rainbow configurations
  satisfying the exact bipartite product cap `|A| ≤ |V0| * |V1|` and Cauchy-Schwarz degree-energy
  inequality `|A|² ≤ |V0| * ∑ p ∈ V0, deg_A(p)²`.
-/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R4

open EuclideanGeometry
open scoped Classical Finset

/-- Dyadic `V0`-degree bucketing for regularized four-partite rainbow four-point lines. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ V V0 V1 V2 V3 : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V → V3 ⊆ V →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      η * (V.card : ℝ) ≤ V0.card → η * (V.card : ℝ) ≤ V1.card →
      η * (V.card : ℝ) ≤ V2.card → η * (V.card : ℝ) ≤ V3.card →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ V0 ∪ V1 ∪ V2 ∪ V3, η * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) →
        η * (V.card : ℝ) ^ 2 ≤ A.card →
        ∃ (B0 : Finset ℝ²) (D : ℕ), B0 ⊆ V0 ∧
          c * (V.card : ℝ) ≤ B0.card ∧
          η * (V.card : ℝ) ≤ D ∧
          D ≤ V1.card ∧ D ≤ V2.card ∧ D ≤ V3.card ∧
          c * (V.card : ℝ) ^ 2 ≤ (B0.card : ℝ) * (D : ℝ) ∧
          ∀ p ∈ B0, D ≤ (A.filter (fun L => p ∈ L)).card ∧
            (A.filter (fun L => p ∈ L)).card < 2 * D

/-- Subquadratic sparsity of dyadic `D`-near-regular four-partite rainbow four-point-line
configurations equipped with the exact bipartite product cap `|A| ≤ |V0| * |V1|` and
Cauchy-Schwarz degree-energy lower bound `|A|² ≤ |V0| * ∑ p ∈ V0, deg_A(p)²`. -/
def H2 : Prop :=
  ∀ η c : ℝ, 0 < η → 0 < c → ∃ N : ℕ,
    ∀ (V V0 V1 V2 V3 B0 : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (D : ℕ),
      N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V → V3 ⊆ V → B0 ⊆ V0 →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      η * (V.card : ℝ) ≤ V0.card → η * (V.card : ℝ) ≤ V1.card →
      η * (V.card : ℝ) ≤ V2.card → η * (V.card : ℝ) ≤ V3.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        (V0.filter (fun p => p ∈ L)).card = 1 ∧
        (V1.filter (fun p => p ∈ L)).card = 1 ∧
        (V2.filter (fun p => p ∈ L)).card = 1 ∧
        (V3.filter (fun p => p ∈ L)).card = 1) →
      (∀ p ∈ V0 ∪ V1 ∪ V2 ∪ V3, η * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) →
      A.card ≤ V0.card * V1.card →
      (A.card : ℝ) ^ 2 ≤ (V0.card : ℝ) *
        ∑ p ∈ V0, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
      c * (V.card : ℝ) ≤ B0.card →
      η * (V.card : ℝ) ≤ D →
      D ≤ V1.card → D ≤ V2.card → D ≤ V3.card →
      c * (V.card : ℝ) ^ 2 ≤ (B0.card : ℝ) * (D : ℝ) →
      (∀ p ∈ B0, D ≤ (A.filter (fun L => p ∈ L)).card ∧
        (A.filter (fun L => p ∈ L)).card < 2 * D) →
      (A.card : ℝ) < η * (V.card : ℝ) ^ 2

/-- Distinct rainbow lines through a fixed point `p ∈ V0` intersect any disjoint part `Vj`
in pairwise distinct points, yielding `(A.filter (fun L => p ∈ L)).card ≤ Vj.card`. -/
theorem rainbow_star_le_part {V V0 Vj : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hdisj : Disjoint V0 Vj)
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ (Vj.filter (fun q => q ∈ L)).card = 1)
    {p : ℝ²} (hp : p ∈ V0) :
    (A.filter (fun L => p ∈ L)).card ≤ Vj.card := by
  let P := A.filter (fun L => p ∈ L)
  have hex : ∀ L ∈ P, ∃ q ∈ Vj, q ∈ L := by
    intro L hL
    have h1 := (hA L (Finset.mem_filter.mp hL).1).2
    have hpos : 0 < (Vj.filter (fun q => q ∈ L)).card := by omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
    exact ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  let qOf (L : AffineSubspace ℝ ℝ²) : ℝ² :=
    if hL : L ∈ P then (hex L hL).choose else 0
  have hspec : ∀ L (hL : L ∈ P), qOf L ∈ Vj ∧ qOf L ∈ L := by
    intro L hL
    dsimp only [qOf]; rw [dif_pos hL]
    exact (hex L hL).choose_spec
  have hinj : Set.InjOn qOf (P : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 heq
    have s1 := hspec L1 hL1
    have s2 := hspec L2 hL2
    have hne : p ≠ qOf L1 := fun h => Finset.disjoint_left.mp hdisj hp (h ▸ s1.1)
    have hqL2 : qOf L1 ∈ L2 := heq ▸ s2.2
    have hpL1 : p ∈ L1 := (Finset.mem_filter.mp hL1).2
    have hpL2 : p ∈ L2 := (Finset.mem_filter.mp hL2).2
    exact (OMA.R_Erdos101_erdos_101_R4.line_through (hA L1 (Finset.mem_filter.mp hL1).1).1 hpL1 s1.2 hne).symm.trans
      (OMA.R_Erdos101_erdos_101_R4.line_through (hA L2 (Finset.mem_filter.mp hL2).1).1 hpL2 hqL2 hne)
  have hsub : P.image qOf ⊆ Vj := by
    intro q hq
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hq
    exact (hspec L hL).1
  calc
    P.card = (P.image qOf).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Vj.card := Finset.card_le_card hsub

/-- Exact rainbow incidence sum on `V0`: `∑ p ∈ V0, (A.filter (fun L => p ∈ L)).card = A.card`. -/
theorem rainbow_double_count_V0 {V0 : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (h1 : ∀ L ∈ A, (V0.filter (fun p => p ∈ L)).card = 1) :
    ∑ p ∈ V0, (A.filter (fun L => p ∈ L)).card = A.card := by
  calc
    ∑ p ∈ V0, (A.filter (fun L => p ∈ L)).card
      = ∑ p ∈ V0, ∑ L ∈ A, if p ∈ L then 1 else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_filter]
    _ = ∑ L ∈ A, ∑ p ∈ V0, if p ∈ L then 1 else 0 := Finset.sum_comm
    _ = ∑ L ∈ A, (V0.filter (fun p => p ∈ L)).card := by
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [Finset.card_filter]
    _ = ∑ L ∈ A, 1 := Finset.sum_congr rfl h1
    _ = A.card := by simp

/-- Exact rainbow bipartite product cap `A.card ≤ V0.card * V1.card`. -/
theorem rainbow_bipartite_product_cap {V V0 V1 : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hdisj : Disjoint V0 V1)
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      (V0.filter (fun p => p ∈ L)).card = 1 ∧ (V1.filter (fun p => p ∈ L)).card = 1) :
    A.card ≤ V0.card * V1.card := by
  calc
    A.card = ∑ p ∈ V0, (A.filter (fun L => p ∈ L)).card :=
      (rainbow_double_count_V0 fun L hL => (hA L hL).2.1).symm
    _ ≤ ∑ _p ∈ V0, V1.card :=
      Finset.sum_le_sum fun p hp =>
        rainbow_star_le_part hdisj (fun L hL => ⟨(hA L hL).1, (hA L hL).2.2⟩) hp
    _ = V0.card * V1.card := by rw [Finset.sum_const, smul_eq_mul]

/-- Exact Cauchy-Schwarz rainbow degree-energy lower bound
`(A.card : ℝ) ^ 2 ≤ (V0.card : ℝ) * ∑ p ∈ V0, deg_A(p) ^ 2`. -/
theorem rainbow_cauchy_schwarz_energy {V0 : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (h1 : ∀ L ∈ A, (V0.filter (fun p => p ∈ L)).card = 1) :
    (A.card : ℝ) ^ 2 ≤ (V0.card : ℝ) *
      ∑ p ∈ V0, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 := by
  have hsum : (∑ p ∈ V0, ((A.filter (fun L => p ∈ L)).card : ℝ)) = (A.card : ℝ) := by
    exact_mod_cast rainbow_double_count_V0 h1
  have hcs := sq_sum_le_card_mul_sum_sq (s := V0)
    (f := fun p => ((A.filter (fun L => p ∈ L)).card : ℝ))
  rw [hsum] at hcs
  exact hcs

/-- Main reduction: dyadic `V0`-degree bucketing (`H1`) and dyadic near-regular rainbow
product/energy sparsity (`H2`) imply `OMA.R_Erdos101_erdos_101_R4.H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4.H2 := by
  intro h1 h2 η hη
  obtain ⟨c, hc, N1, hbucket⟩ := h1 η hη
  obtain ⟨N2, hsparse⟩ := h2 η c hη hc
  refine ⟨max N1 N2, fun V V0 V1 V2 V3 hVN h5 h0 h1s h2s h3s d01 d02 d03 d12 d13 d23
    c0 c1 c2 c3 A hA hdeg => ?_⟩
  by_contra hge
  push Not at hge
  obtain ⟨B0, D, hB0V0, hB0card, hDge, hD1, hD2, hD3, hB0D, hB0deg⟩ :=
    hbucket V V0 V1 V2 V3 ((le_max_left _ _).trans hVN) h5 h0 h1s h2s h3s
      d01 d02 d03 d12 d13 d23 c0 c1 c2 c3 A hA hdeg hge
  have hprod := rainbow_bipartite_product_cap d01 (fun L hL => ⟨(hA L hL).1, (hA L hL).2.1, (hA L hL).2.2.1⟩)
  have hcs := rainbow_cauchy_schwarz_energy (fun L hL => (hA L hL).2.1)
  have hlt := hsparse V V0 V1 V2 V3 B0 A D ((le_max_right _ _).trans hVN) h5
    h0 h1s h2s h3s hB0V0 d01 d02 d03 d12 d13 d23 c0 c1 c2 c3 hA hdeg hprod hcs
    hB0card hDge hD1 hD2 hD3 hB0D hB0deg
  exact hlt.not_ge hge

end OMA.R_Erdos101_erdos_101_R4_H2_R4
