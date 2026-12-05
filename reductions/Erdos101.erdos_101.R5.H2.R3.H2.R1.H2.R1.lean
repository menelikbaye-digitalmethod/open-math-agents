import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R1
import Mathlib

-- Reduction Erdos101.erdos_101.R5.H2.R3.H2.R1.H2.R1 of step Erdos101.erdos_101.R5.H2.R3.H2.R1.H2

/-!
# Four-Partite Secant Bijection, Heavy-Point Trimming, and Dyadic Degree-Shell Reduction

Reduces `Erdos101.erdos_101.R5.H2.R3.H2.R1.H2` (endpoint-pair sparsity in the ordered
four-part complete-quadrangle focal web) by proving unconditionally:

1. **Part separation and exact four-point secant characterization**:
   The strictly ordered sets `S 0, S 1, S 2, S 3 ⊆ V` are pairwise disjoint. Together with
   `NonCollinearFor 5 (V : Set ℝ²)`, every good secant pair `e = (u, v) ∈ E ⊆ S 0 ×ˢ S 3`
   determines a genuine four-point line `line[ℝ, u, v] ∈ linesWithPointsFor 4 (V : Set ℝ²)`
   meeting each part `S i` (`i : Fin 4`) in a unique point.
2. **Endpoint-to-line bijection and fiberwise degree conservation**:
   The secant map `e ↦ line[ℝ, e.1, e.2]` is injective on `E`, so the resulting four-point
   line family `B := E.image (fun e => line[ℝ, e.1, e.2])` has exact size `B.card = E.card`
   and partitions cleanly across `S j`:
   `∑ p ∈ S j, (B.filter (fun L => p ∈ L)).card = B.card`.
3. **Pencil degree bound, heavy-point trimming, and complete-quadrangle coordinates**:
   Every `p ∈ S j` satisfies `3 * deg_B(p) ≤ V.card - 1`, `p 0 ≠ 0`, `p 1 ≠ 0`, and
   `p 0 + p 1 ≠ 1`. Whenever `η * |V|² ≤ |E|`, the heavy subset
   `W := (S j).filter (fun p => (η / 2) * |V| ≤ deg_B(p))` retains linear size
   `(η / 2) * |V| ≤ |W|` alongside all four pairwise-disjoint bijective focal pencils.

This splits `Erdos101.erdos_101.R5.H2.R3.H2.R1.H2` cleanly into:
- `H1`: Pure finite dyadic degree-shell extraction (provable by constant-bucket dyadic
  pigeonhole on `W` and `deg_B(p) ∈ [τ |V|, (|V| - 1) / 3]`);
- `H2`: Uniform dyadic degree-shell four-partite complete-quadrangle sparsity (carrying
  pairwise-disjoint `S i`, linear `W ⊆ S j` with `D ≤ deg_B(p) < 2 * D`, `c * |V| ≤ D`,
  `3 * D ≤ |V|`, coordinate non-degeneracy, and four pairwise-disjoint bijective focal pencils).
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R1_H2_R1

open EuclideanGeometry Finset
open scoped Classical BigOperators

/-- Pure finite dyadic degree-shell extraction: given a linear-sized point set `W ⊆ V` whose
incident line degrees in `B` all lie in `[τ * |V|, (|V| - 1) / 3]`, there exist a linear-sized
subset `W' ⊆ W` and a dyadic scale `D` (`c * |V| ≤ D`, `3 * D ≤ |V|`) such that every `p ∈ W'`
has degree in `[D, 2 * D)`. -/
def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (V W : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ V.card → W ⊆ V →
      τ * (V.card : ℝ) ≤ W.card →
      (∀ p ∈ W, τ * (V.card : ℝ) ≤ (B.filter (fun L => p ∈ L)).card ∧
        3 * (B.filter (fun L => p ∈ L)).card ≤ V.card - 1) →
      ∃ W' ⊆ W, ∃ D : ℕ,
        c * (V.card : ℝ) ≤ W'.card ∧
        c * (V.card : ℝ) ≤ D ∧
        3 * D ≤ V.card ∧
        ∀ p ∈ W', D ≤ (B.filter (fun L => p ∈ L)).card ∧
          (B.filter (fun L => p ∈ L)).card < 2 * D

/-- Uniform dyadic degree-shell four-partite complete-quadrangle sparsity: no sufficiently large
set `V` without five collinear points supports a linear-sized subset `W ⊆ S j` of one part of
four pairwise-disjoint parts `S i ⊆ V`, off all six side lines of a normalized complete
quadrangle with four pairwise-disjoint bijective focal pencils, whose uniform dyadic degree in
a four-partite focus-disjoint four-point line family `B` lies in `[D, 2 * D)` with `c * |V| ≤ D`
and `3 * D ≤ |V|`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ,
    ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ q : Fin 4 → ℝ², q 0 = !₂[0, 0] → q 1 = !₂[1, 0] → q 2 = !₂[0, 1] →
      (q 3) 0 ≠ 0 → (q 3) 1 ≠ 0 → (q 3) 0 + (q 3) 1 ≠ 1 →
      (∀ i, q i ∈ V) →
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear ℝ ({q i, q j, q k} : Set ℝ²)) →
    ∀ (S : Fin 4 → Finset ℝ²) (j : Fin 4) (W : Finset ℝ²)
      (B : Finset (AffineSubspace ℝ ℝ²)) (D : ℕ),
      (∀ i, S i ⊆ V) →
      (∀ i k, i ≠ k → Disjoint (S i) (S k)) →
      W ⊆ S j →
      c * (V.card : ℝ) ≤ D →
      3 * D ≤ V.card →
      (∀ p ∈ W, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
        (∀ a b, a ≠ b → p ∉ line[ℝ, q a, q b]) ∧
        (∀ a, line[ℝ, q a, p] ∈ linesWithPointsFor 4 (V : Set ℝ²))) →
      (∀ a, (W.image (fun p => line[ℝ, q a, p])).card = W.card) →
      (∀ a b, a ≠ b →
        Disjoint (W.image (fun p => line[ℝ, q a, p]))
          (W.image (fun p => line[ℝ, q b, p]))) →
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        (∀ a, q a ∉ L) ∧
        (∀ i, ((S i).filter (fun x => x ∈ L)).card = 1)) →
      (∀ p ∈ W, D ≤ (B.filter (fun L => p ∈ L)).card ∧
        (B.filter (fun L => p ∈ L)).card < 2 * D) →
      (W.card : ℝ) < c * (V.card : ℝ)

/- ### Section 1: Part separation and five-point non-collinearity on lines -/

lemma part_disjoint {f : ℝ² →ₗ[ℝ] ℝ} {S : Fin 4 → Finset ℝ²}
    (hord : ∀ i k, i < k → ∀ x ∈ S i, ∀ y ∈ S k, f x < f y)
    {i k : Fin 4} (hik : i ≠ k) :
    Disjoint (S i) (S k) := by
  rw [Finset.disjoint_left]
  intro x hxi hxk
  rcases lt_or_gt_of_ne hik with hlt | hgt
  · exact (hord i k hlt x hxi x hxk).ne rfl
  · exact (hord k i hgt x hxk x hxi).ne rfl

lemma part_ne {f : ℝ² →ₗ[ℝ] ℝ} {S : Fin 4 → Finset ℝ²}
    (hord : ∀ i k, i < k → ∀ x ∈ S i, ∀ y ∈ S k, f x < f y)
    {i k : Fin 4} (hik : i ≠ k) {x y : ℝ²} (hx : x ∈ S i) (hy : y ∈ S k) :
    x ≠ y := by
  intro hEq
  subst hEq
  exact Finset.disjoint_left.mp (part_disjoint hord hik) hx hy

lemma collinear_of_subset_line {u v : ℝ²} {A : Set ℝ²}
    (hA : ∀ p ∈ A, p ∈ line[ℝ, u, v]) : Collinear ℝ A := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨u, v -ᵥ u, fun p hp => ?_⟩
  obtain ⟨r, hr⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq (k := ℝ)).mp (hA p hp)
  exact ⟨r, by simpa [AffineMap.lineMap_apply] using hr.symm⟩

lemma card_filter_line_le_four {V : Finset ℝ²} (hnc : NonCollinearFor 5 (V : Set ℝ²))
    (u v : ℝ²) :
    (V.filter (fun p => p ∈ line[ℝ, u, v])).card ≤ 4 := by
  by_contra hgt
  have h5 : 5 ≤ (V.filter (fun p => p ∈ line[ℝ, u, v])).card := by omega
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq h5
  have hAV : (A : Set ℝ²) ⊆ (V : Set ℝ²) := by
    intro p hp
    exact (Finset.mem_filter.mp (hAsub hp)).1
  have hAline : ∀ p ∈ (A : Set ℝ²), p ∈ line[ℝ, u, v] := by
    intro p hp
    exact (Finset.mem_filter.mp (hAsub hp)).2
  have hAncard : (A : Set ℝ²).ncard = 5 := by
    rw [Set.ncard_coe_finset, hAcard]
  exact hnc (A : Set ℝ²) hAV A.finite_toSet hAncard (collinear_of_subset_line hAline)

/- ### Section 2: Exact four-point secant characterization and endpoint bijection -/

lemma secant_exact_quadruple {V : Finset ℝ²} (hnc : NonCollinearFor 5 (V : Set ℝ²))
    {f : ℝ² →ₗ[ℝ] ℝ} {S : Fin 4 → Finset ℝ²}
    (hSV : ∀ i, S i ⊆ V)
    (hord : ∀ i k, i < k → ∀ x ∈ S i, ∀ y ∈ S k, f x < f y)
    {u x y v : ℝ²} (hu : u ∈ S 0) (hx : x ∈ S 1) (hy : y ∈ S 2) (hv : v ∈ S 3)
    (hxL : x ∈ line[ℝ, u, v]) (hyL : y ∈ line[ℝ, u, v]) :
    V.filter (fun p => p ∈ line[ℝ, u, v]) = {u, x, y, v} ∧
      line[ℝ, u, v] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      ∀ i : Fin 4, ((S i).filter (fun p => p ∈ line[ℝ, u, v])).card = 1 := by
  have hux : u ≠ x := part_ne hord (by decide) hu hx
  have huy : u ≠ y := part_ne hord (by decide) hu hy
  have huv : u ≠ v := part_ne hord (by decide) hu hv
  have hxy : x ≠ y := part_ne hord (by decide) hx hy
  have hxv : x ≠ v := part_ne hord (by decide) hx hv
  have hyv : y ≠ v := part_ne hord (by decide) hy hv
  have hQsub : ({u, x, y, v} : Finset ℝ²) ⊆ V.filter (fun p => p ∈ line[ℝ, u, v]) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hSV 0 hu, left_mem_affineSpan_pair ℝ p v⟩
    · exact Finset.mem_filter.mpr ⟨hSV 1 hx, hxL⟩
    · exact Finset.mem_filter.mpr ⟨hSV 2 hy, hyL⟩
    · exact Finset.mem_filter.mpr ⟨hSV 3 hv, right_mem_affineSpan_pair ℝ u p⟩
  have hQcard : ({u, x, y, v} : Finset ℝ²).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hux, huy, huv]),
      Finset.card_insert_of_notMem (by simp [hxy, hxv]),
      Finset.card_insert_of_notMem (by simp [hyv]),
      Finset.card_singleton]
  have hle4 : (V.filter (fun p => p ∈ line[ℝ, u, v])).card ≤ 4 :=
    card_filter_line_le_four hnc u v
  have hEq : V.filter (fun p => p ∈ line[ℝ, u, v]) = {u, x, y, v} :=
    (Finset.eq_of_subset_of_card_le hQsub (by omega)).symm
  have hfour : line[ℝ, u, v] ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
    refine ⟨⟨u, hSV 0 hu, v, hSV 3 hv, huv, rfl⟩, ?_⟩
    have hinter : ((line[ℝ, u, v] : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ (V : Set ℝ²) =
        ((V.filter (fun p => p ∈ line[ℝ, u, v]) : Finset ℝ²) : Set ℝ²) := by
      ext p
      simp [and_comm]
    rw [hinter, Set.ncard_coe_finset, hEq, hQcard]
  have hpart : ∀ i : Fin 4, ((S i).filter (fun p => p ∈ line[ℝ, u, v])).card = 1 := by
    intro i
    fin_cases i
    · change ((S 0).filter (fun p => p ∈ line[ℝ, u, v])).card = 1
      have hflt : (S 0).filter (fun p => p ∈ line[ℝ, u, v]) = {u} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hp0, hpL⟩
          have hpV : p ∈ V.filter (fun q => q ∈ line[ℝ, u, v]) :=
            Finset.mem_filter.mpr ⟨hSV 0 hp0, hpL⟩
          rw [hEq] at hpV
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpV
          rcases hpV with rfl | rfl | rfl | rfl
          · rfl
          · exact absurd rfl (part_ne hord (by decide) hp0 hx)
          · exact absurd rfl (part_ne hord (by decide) hp0 hy)
          · exact absurd rfl (part_ne hord (by decide) hp0 hv)
        · rintro rfl
          exact ⟨hu, left_mem_affineSpan_pair ℝ p v⟩
      rw [hflt, Finset.card_singleton]
    · change ((S 1).filter (fun p => p ∈ line[ℝ, u, v])).card = 1
      have hflt : (S 1).filter (fun p => p ∈ line[ℝ, u, v]) = {x} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hp1, hpL⟩
          have hpV : p ∈ V.filter (fun q => q ∈ line[ℝ, u, v]) :=
            Finset.mem_filter.mpr ⟨hSV 1 hp1, hpL⟩
          rw [hEq] at hpV
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpV
          rcases hpV with rfl | rfl | rfl | rfl
          · exact absurd rfl (part_ne hord (by decide) hp1 hu)
          · rfl
          · exact absurd rfl (part_ne hord (by decide) hp1 hy)
          · exact absurd rfl (part_ne hord (by decide) hp1 hv)
        · rintro rfl
          exact ⟨hx, hxL⟩
      rw [hflt, Finset.card_singleton]
    · change ((S 2).filter (fun p => p ∈ line[ℝ, u, v])).card = 1
      have hflt : (S 2).filter (fun p => p ∈ line[ℝ, u, v]) = {y} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hp2, hpL⟩
          have hpV : p ∈ V.filter (fun q => q ∈ line[ℝ, u, v]) :=
            Finset.mem_filter.mpr ⟨hSV 2 hp2, hpL⟩
          rw [hEq] at hpV
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpV
          rcases hpV with rfl | rfl | rfl | rfl
          · exact absurd rfl (part_ne hord (by decide) hp2 hu)
          · exact absurd rfl (part_ne hord (by decide) hp2 hx)
          · rfl
          · exact absurd rfl (part_ne hord (by decide) hp2 hv)
        · rintro rfl
          exact ⟨hy, hyL⟩
      rw [hflt, Finset.card_singleton]
    · change ((S 3).filter (fun p => p ∈ line[ℝ, u, v])).card = 1
      have hflt : (S 3).filter (fun p => p ∈ line[ℝ, u, v]) = {v} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hp3, hpL⟩
          have hpV : p ∈ V.filter (fun q => q ∈ line[ℝ, u, v]) :=
            Finset.mem_filter.mpr ⟨hSV 3 hp3, hpL⟩
          rw [hEq] at hpV
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpV
          rcases hpV with rfl | rfl | rfl | rfl
          · exact absurd rfl (part_ne hord (by decide) hp3 hu)
          · exact absurd rfl (part_ne hord (by decide) hp3 hx)
          · exact absurd rfl (part_ne hord (by decide) hp3 hy)
          · rfl
        · rintro rfl
          exact ⟨hv, right_mem_affineSpan_pair ℝ u p⟩
      rw [hflt, Finset.card_singleton]
  exact ⟨hEq, hfour, hpart⟩

lemma secant_injOn {V : Finset ℝ²} (hnc : NonCollinearFor 5 (V : Set ℝ²))
    {f : ℝ² →ₗ[ℝ] ℝ} {S : Fin 4 → Finset ℝ²}
    (hSV : ∀ i, S i ⊆ V)
    (hord : ∀ i k, i < k → ∀ x ∈ S i, ∀ y ∈ S k, f x < f y)
    {E : Finset (ℝ² × ℝ²)}
    (hE : ∀ e ∈ E, e.1 ∈ S 0 ∧ e.2 ∈ S 3 ∧
      (∃ x ∈ S 1, x ∈ line[ℝ, e.1, e.2]) ∧ (∃ y ∈ S 2, y ∈ line[ℝ, e.1, e.2])) :
    Set.InjOn (fun e : ℝ² × ℝ² => line[ℝ, e.1, e.2]) (E : Set (ℝ² × ℝ²)) := by
  intro e he e' he' hline
  dsimp only at hline
  obtain ⟨hu, hv, ⟨x, hx, hxL⟩, ⟨y, hy, hyL⟩⟩ := hE e he
  obtain ⟨hu', hv', -, -⟩ := hE e' he'
  obtain ⟨hEq, -, -⟩ := secant_exact_quadruple hnc hSV hord hu hx hy hv hxL hyL
  have hu'_mem : e'.1 ∈ V.filter (fun p => p ∈ line[ℝ, e.1, e.2]) :=
    Finset.mem_filter.mpr ⟨hSV 0 hu', hline ▸ left_mem_affineSpan_pair ℝ e'.1 e'.2⟩
  have hv'_mem : e'.2 ∈ V.filter (fun p => p ∈ line[ℝ, e.1, e.2]) :=
    Finset.mem_filter.mpr ⟨hSV 3 hv', hline ▸ right_mem_affineSpan_pair ℝ e'.1 e'.2⟩
  rw [hEq] at hu'_mem hv'_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu'_mem hv'_mem
  have h1 : e'.1 = e.1 := by
    rcases hu'_mem with h | h | h | h
    · exact h
    · exact absurd h (part_ne hord (by decide) hu' hx)
    · exact absurd h (part_ne hord (by decide) hu' hy)
    · exact absurd h (part_ne hord (by decide) hu' hv)
  have h2 : e'.2 = e.2 := by
    rcases hv'_mem with h | h | h | h
    · exact absurd h (part_ne hord (by decide) hv' hu)
    · exact absurd h (part_ne hord (by decide) hv' hx)
    · exact absurd h (part_ne hord (by decide) hv' hy)
    · exact h
  exact Prod.ext h1.symm h2.symm

/- ### Section 3: Degree conservation, heavy-point trimming, and complete-quadrangle coordinates -/

lemma sum_deg_part_eq_card {S_j : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (huniq : ∀ L ∈ B, (S_j.filter (fun p => p ∈ L)).card = 1) :
    ∑ p ∈ S_j, (B.filter (fun L => p ∈ L)).card = B.card := by
  have hcount : (∑ p ∈ S_j, (B.filter (fun L => p ∈ L)).card) =
      ∑ L ∈ B, (S_j.filter (fun p => p ∈ L)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p L => p ∈ L)
  rw [hcount, Finset.sum_congr rfl huniq]
  simp

lemma heavy_subset_card {V S_j : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)} {η : ℝ}
    (hSV : S_j ⊆ V) (hVpos : 0 < V.card) (hη : 0 < η)
    (hBdense : η * (V.card : ℝ) ^ 2 ≤ B.card)
    (hsum : ∑ p ∈ S_j, (B.filter (fun L => p ∈ L)).card = B.card)
    (hcap : ∀ p ∈ S_j, 3 * (B.filter (fun L => p ∈ L)).card ≤ V.card - 1) :
    (η / 2) * (V.card : ℝ) ≤
      ((S_j.filter (fun p => (η / 2) * (V.card : ℝ) ≤
        (B.filter (fun L => p ∈ L)).card)).card : ℝ) := by
  set W := S_j.filter (fun p => (η / 2) * (V.card : ℝ) ≤ (B.filter (fun L => p ∈ L)).card)
  set U := S_j.filter (fun p => ¬ ((η / 2) * (V.card : ℝ) ≤ (B.filter (fun L => p ∈ L)).card))
  have hsplit_nat : ∑ p ∈ W, (B.filter (fun L => p ∈ L)).card +
      ∑ p ∈ U, (B.filter (fun L => p ∈ L)).card = B.card := by
    rw [← hsum]
    exact Finset.sum_filter_add_sum_filter_not S_j _ _
  have hsplit : (∑ p ∈ W, ((B.filter (fun L => p ∈ L)).card : ℝ)) +
      (∑ p ∈ U, ((B.filter (fun L => p ∈ L)).card : ℝ)) = (B.card : ℝ) := by
    exact_mod_cast hsplit_nat
  have hU_sum : ∑ p ∈ U, ((B.filter (fun L => p ∈ L)).card : ℝ) ≤
      (η / 2) * (V.card : ℝ) ^ 2 := by
    have h1 : ∑ p ∈ U, ((B.filter (fun L => p ∈ L)).card : ℝ) ≤
        ∑ _p ∈ U, ((η / 2) * (V.card : ℝ)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hlt : ¬ ((η / 2) * (V.card : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) :=
        (Finset.mem_filter.mp hp).2
      linarith
    have hUcard : (U.card : ℝ) ≤ (V.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card ((Finset.filter_subset _ _).trans hSV))
    have hmul : (U.card : ℝ) * ((η / 2) * (V.card : ℝ)) ≤
        (V.card : ℝ) * ((η / 2) * (V.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hUcard (by positivity)
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    linarith [h1, hmul, show (V.card : ℝ) * ((η / 2) * (V.card : ℝ)) =
      (η / 2) * (V.card : ℝ) ^ 2 by ring]
  have hW_sum : ∑ p ∈ W, ((B.filter (fun L => p ∈ L)).card : ℝ) ≤
      (W.card : ℝ) * (V.card : ℝ) := by
    have h1 : ∑ p ∈ W, ((B.filter (fun L => p ∈ L)).card : ℝ) ≤ ∑ _p ∈ W, (V.card : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have h3 := hcap p (Finset.mem_filter.mp hp).1
      exact_mod_cast (show (B.filter (fun L => p ∈ L)).card ≤ V.card by omega)
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have hVreal : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hVpos
  nlinarith

lemma focal_vertices_ne {q : Fin 4 → ℝ²}
    (htri : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear ℝ ({q i, q j, q k} : Set ℝ²))
    {a b : Fin 4} (hab : a ≠ b) : q a ≠ q b := by
  have hex : ∃ c : Fin 4, c ≠ a ∧ c ≠ b := by
    have hall : ∀ x y : Fin 4, x ≠ y → ∃ c : Fin 4, c ≠ x ∧ c ≠ y := by decide
    exact hall a b hab
  obtain ⟨c, hca, hcb⟩ := hex
  exact (OMA.R_Erdos101_erdos_101_R5.focal_vertices_pairwise_ne
    (htri a b c hab hcb.symm hca.symm)).1

lemma coords_ne_of_avoid_sides {q : Fin 4 → ℝ²}
    (h0 : q 0 = !₂[0, 0]) (h1 : q 1 = !₂[1, 0]) (h2 : q 2 = !₂[0, 1])
    {p : ℝ²} (hside : ∀ a b, a ≠ b → p ∉ line[ℝ, q a, q b]) :
    p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hp0
    have hm : p ∈ line[ℝ, q 0, q 2] := by
      rw [h0, h2]
      exact (OMA.R_Erdos101_erdos_101_R5_H2_R3.mem_line_origin_e2 p).mpr hp0
    exact hside 0 2 (by decide) hm
  · intro hp1
    have hm : p ∈ line[ℝ, q 0, q 1] := by
      rw [h0, h1]
      exact (OMA.R_Erdos101_erdos_101_R5_H2_R3.mem_line_origin_e1 p).mpr hp1
    exact hside 0 1 (by decide) hm
  · intro hsum
    have hm : p ∈ line[ℝ, q 1, q 2] := by
      rw [h1, h2]
      exact (OMA.R_Erdos101_erdos_101_R5_H2_R3.mem_line_e1_e2 p).mpr hsum
    exact hside 1 2 (by decide) hm

/- ### Section 4: Assembly -/

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R1.H2 := by
  intro hbuck hcore η hη
  obtain ⟨c, hc, N1, hN1⟩ := hbuck (η / 2) (half_pos hη)
  obtain ⟨N2, hN2⟩ := hcore c hc
  refine ⟨max (max N1 N2) 1, ?_⟩
  intro V hVcard hnc q h0 h1 h2 hx hy hxy hqV htri f S j hSV hord hweb hinj
  by_contra! hlarge
  set E := ((S 0) ×ˢ (S 3)).filter (fun e =>
    (∃ x ∈ S 1, x ∈ line[ℝ, e.1, e.2]) ∧
    (∃ y ∈ S 2, y ∈ line[ℝ, e.1, e.2]) ∧
    ∀ a, q a ∉ line[ℝ, e.1, e.2])
  have hEprops : ∀ e ∈ E, e.1 ∈ S 0 ∧ e.2 ∈ S 3 ∧
      (∃ x ∈ S 1, x ∈ line[ℝ, e.1, e.2]) ∧ (∃ y ∈ S 2, y ∈ line[ℝ, e.1, e.2]) := by
    intro e he
    obtain ⟨hprod, hx1, hy2, -⟩ := Finset.mem_filter.mp he
    obtain ⟨he1, he2⟩ := Finset.mem_product.mp hprod
    exact ⟨he1, he2, hx1, hy2⟩
  set B := E.image (fun e => line[ℝ, e.1, e.2])
  have hBcard_eq : B.card = E.card :=
    Finset.card_image_of_injOn (secant_injOn hnc hSV hord hEprops)
  have hBdense : η * (V.card : ℝ) ^ 2 ≤ (B.card : ℝ) := by
    rw [hBcard_eq]
    exact hlarge
  have hBprops : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      (∀ a, q a ∉ L) ∧ (∀ i : Fin 4, ((S i).filter (fun p => p ∈ L)).card = 1) := by
    intro L hL
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨hprod, ⟨x, hx, hxL⟩, ⟨y, hy, hyL⟩, havoid⟩ := Finset.mem_filter.mp he
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hprod
    obtain ⟨-, hfour, hpart⟩ := secant_exact_quadruple hnc hSV hord hu hx hy hv hxL hyL
    exact ⟨hfour, havoid, hpart⟩
  have hBfour : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
    fun L hL => (hBprops L hL).1
  have hsum : ∑ p ∈ S j, (B.filter (fun L => p ∈ L)).card = B.card :=
    sum_deg_part_eq_card (fun L hL => (hBprops L hL).2.2 j)
  have hcap : ∀ p ∈ S j, 3 * (B.filter (fun L => p ∈ L)).card ≤ V.card - 1 :=
    fun p hp => OMA.R_Erdos101_erdos_101_R5.pencil_bound hBfour (hSV j hp)
  have hVpos : 0 < V.card := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ 1).trans hVcard)
  set W := (S j).filter (fun p => (η / 2) * (V.card : ℝ) ≤ (B.filter (fun L => p ∈ L)).card)
  have hWSj : W ⊆ S j := Finset.filter_subset _ _
  have hWV : W ⊆ V := hWSj.trans (hSV j)
  have hWcard : (η / 2) * (V.card : ℝ) ≤ (W.card : ℝ) :=
    heavy_subset_card (hSV j) hVpos hη hBdense hsum hcap
  have hWdeg : ∀ p ∈ W, (η / 2) * (V.card : ℝ) ≤ (B.filter (fun L => p ∈ L)).card ∧
      3 * (B.filter (fun L => p ∈ L)).card ≤ V.card - 1 := by
    intro p hp
    exact ⟨(Finset.mem_filter.mp hp).2, hcap p (hWSj hp)⟩
  have hV_N1 : N1 ≤ V.card := ((le_max_left N1 N2).trans (le_max_left _ 1)).trans hVcard
  have hV_N2 : N2 ≤ V.card := ((le_max_right N1 N2).trans (le_max_left _ 1)).trans hVcard
  obtain ⟨W', hW'W, D, hW'card, hD_lb, hD_ub, hW'deg⟩ :=
    hN1 V W B hV_N1 hWV hWcard hWdeg
  have hW'Sj : W' ⊆ S j := hW'W.trans hWSj
  have hW'web : ∀ p ∈ W', p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
      (∀ a b, a ≠ b → p ∉ line[ℝ, q a, q b]) ∧
      (∀ a, line[ℝ, q a, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) := by
    intro p hp
    obtain ⟨hside, hlines⟩ := hweb p (hW'Sj hp)
    obtain ⟨hp0, hp1, hp01⟩ := coords_ne_of_avoid_sides h0 h1 h2 hside
    exact ⟨hp0, hp1, hp01, hside, hlines⟩
  have hW'bij : ∀ a, (W'.image (fun p => line[ℝ, q a, p])).card = W'.card :=
    fun a => Finset.card_image_of_injOn ((hinj a).mono (Finset.coe_subset.mpr hW'Sj))
  have hW'disj : ∀ a b, a ≠ b →
      Disjoint (W'.image (fun p => line[ℝ, q a, p])) (W'.image (fun p => line[ℝ, q b, p])) := by
    intro a b hab
    exact OMA.R_Erdos101_erdos_101_R5.focal_pencils_disjoint (focal_vertices_ne htri hab)
      (fun p hp => (hweb p (hW'Sj hp)).1 a b hab)
  have hlt := hN2 V hV_N2 hnc q h0 h1 h2 hx hy hxy hqV htri S j W' B D
    hSV (fun i k hik => part_disjoint hord hik) hW'Sj hD_lb hD_ub
    hW'web hW'bij hW'disj hBprops hW'deg
  exact hlt.not_ge hW'card

end OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R1_H2_R1
