import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1
import Mathlib

/-!
Off-base rich fans and 3-edge path uniqueness for Erdős Problem 827

We reduce `OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1.H2` by proving:
1. From the 2/5-packing bounds, the size-13 fan `F s` has a matching `M_s` of card at least 6,
   and at least 4 pairs of `M_s` are disjoint from the shared base edge `D`.
2. Since `|C| = 3`, there is a rich radius `r₁ ∈ C` distinct from both `s` and the base-triangle
   radius `r₀`, carrying a matching `M₁` of card at least 4.
3. For any 3-edge path `b₁ - b₂ - b₃ - b₄` in `F r a`, either `b₁ + b₃ = b₂ + b₄` (a parallelogram
   forcing two opposite circumradius collisions among `{b₁, b₂, b₃, b₄}`) or `a` is the unique vertex
   of `X` realizing that 3-edge path at radius `r`.
4. Combining with the global `(k, Def', EX)` trichotomy reduces the target cleanly to the high-excess case.
-/

open Erdos827 EuclideanGeometry Finset OMA.CircumradiusFanPacking
open scoped Classical

namespace OMA.CircumradiusFanGeometry

private lemma ext2 {u v : ℝ²} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma matching_disjoint_sub {α : Type*} [DecidableEq α] {M : Finset (Finset α)}
    (hdisj : (M : Set (Finset α)).PairwiseDisjoint id) (hM : 6 ≤ M.card)
    {D : Finset α} (hD : D.card = 2) :
    4 ≤ (M.filter (Disjoint D)).card := by
  let B := M.filter (fun P => ¬ Disjoint D P)
  have hsub : B ⊆ D.biUnion (fun x => M.filter (x ∈ ·)) := by
    intro P hP
    obtain ⟨hPM, hnd⟩ := mem_filter.mp hP
    obtain ⟨x, hxD, hxP⟩ := not_disjoint_iff.mp hnd
    exact mem_biUnion.mpr ⟨x, hxD, mem_filter.mpr ⟨hPM, hxP⟩⟩
  have hper : ∀ x ∈ D, (M.filter (x ∈ ·)).card ≤ 1 := by
    intro x _
    apply card_le_one.mpr
    intro P₁ h1 P₂ h2
    by_contra hne
    exact disjoint_left.mp (hdisj (mem_filter.mp h1).1 (mem_filter.mp h2).1 hne)
      (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hB : B.card ≤ 2 := by
    calc B.card ≤ (D.biUnion (fun x => M.filter (x ∈ ·))).card := card_le_card hsub
      _ ≤ ∑ x ∈ D, (M.filter (x ∈ ·)).card := card_biUnion_le
      _ ≤ ∑ _x ∈ D, 1 := sum_le_sum hper
      _ = D.card := by simp
      _ = 2 := hD
  have hpart := card_filter_add_card_filter_not (s := M) (Disjoint D)
  change (M.filter (Disjoint D)).card + B.card = M.card at hpart
  omega

lemma off_base_rich_radius {C : Finset ℝ} (hC : C.card = 3) (r₀ s : ℝ) :
    ∃ r₁ ∈ C, r₁ ≠ r₀ ∧ r₁ ≠ s := by
  have hle2 : ({r₀, s} : Finset ℝ).card ≤ 2 := card_le_two
  have hsub : C.card - ({r₀, s} : Finset ℝ).card ≤ (C \ {r₀, s}).card :=
    le_card_sdiff {r₀, s} C
  have hpos : 0 < (C \ {r₀, s}).card := by omega
  obtain ⟨r₁, hr₁⟩ := card_pos.mp hpos
  obtain ⟨hr₁C, hr₁n⟩ := mem_sdiff.mp hr₁
  exact ⟨r₁, hr₁C, fun e => hr₁n (e ▸ by simp), fun e => hr₁n (e ▸ by simp)⟩

private lemma two_circles_inter_le_two {u v p q w : ℝ²} {r : ℝ}
    (huv : u ≠ v) (hpq : p ≠ q)
    (hpu : dist p u = r) (hqu : dist q u = r) (hwu : dist w u = r)
    (hpv : dist p v = r) (hqv : dist q v = r) (hwv : dist w v = r) :
    w = p ∨ w = q :=
  eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) huv hpq hpu hqu hwu hpv hqv hwv

private lemma path_shift_dist {a b₂ b₃ b₄ u₁ u₂ u₃ : ℝ²} {r : ℝ}
    (s12 : u₁ + u₂ = a + b₂) (s23 : u₂ + u₃ = a + b₃) (hu3 : dist b₄ u₃ = r) :
    dist (b₂ + b₄ - b₃) u₁ = r := by
  have hu10 : u₁ 0 + u₂ 0 = a 0 + b₂ 0 := by simpa using congrArg (fun z : ℝ² => z 0) s12
  have hu11 : u₁ 1 + u₂ 1 = a 1 + b₂ 1 := by simpa using congrArg (fun z : ℝ² => z 1) s12
  have hu20 : u₂ 0 + u₃ 0 = a 0 + b₃ 0 := by simpa using congrArg (fun z : ℝ² => z 0) s23
  have hu21 : u₂ 1 + u₃ 1 = a 1 + b₃ 1 := by simpa using congrArg (fun z : ℝ² => z 1) s23
  have heq : b₂ + b₄ - b₃ - u₁ = b₄ - u₃ := by
    apply ext2 <;> simp <;> linarith [hu10, hu11, hu20, hu21]
  rw [dist_eq_norm, heq, ← dist_eq_norm]
  exact hu3

theorem three_edge_path_apex {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {a b₁ b₂ b₃ b₄ : ℝ²} {r : ℝ}
    (ha : a ∈ X) (hb1 : b₁ ∈ X) (hb2 : b₂ ∈ X) (hb3 : b₃ ∈ X) (hb4 : b₄ ∈ X)
    (ab1 : a ≠ b₁) (ab2 : a ≠ b₂) (ab3 : a ≠ b₃) (ab4 : a ≠ b₄)
    (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃) (h24 : b₂ ≠ b₄) (h34 : b₃ ≠ b₄)
    (c12 : OnCircleOfRadius {a, b₁, b₂} r)
    (c23 : OnCircleOfRadius {a, b₂, b₃} r)
    (c34 : OnCircleOfRadius {a, b₃, b₄} r)
    (hnp : b₁ + b₃ ≠ b₂ + b₄)
    {a' : ℝ²} (ha' : a' ∈ X)
    (a'b1 : a' ≠ b₁) (a'b2 : a' ≠ b₂) (a'b3 : a' ≠ b₃) (a'b4 : a' ≠ b₄)
    (c12' : OnCircleOfRadius {a', b₁, b₂} r)
    (c23' : OnCircleOfRadius {a', b₂, b₃} r)
    (c34' : OnCircleOfRadius {a', b₃, b₄} r) :
    a' = a := by
  obtain ⟨u₁, hu₁⟩ := c12
  obtain ⟨u₂, hu₂⟩ := c23
  obtain ⟨u₃, hu₃⟩ := c34
  obtain ⟨u₁', hu₁'⟩ := c12'
  obtain ⟨u₂', hu₂'⟩ := c23'
  obtain ⟨u₃', hu₃'⟩ := c34'
  have nu12 : u₁ ≠ u₂ := by
    rintro rfl
    exact no_center_four gp ha hb1 hb2 hb3 ab1 ab2 ab3 h12 h13 h23
      (hu₁ a (by simp)) (hu₁ b₁ (by simp)) (hu₁ b₂ (by simp)) (hu₂ b₃ (by simp))
  have nu23 : u₂ ≠ u₃ := by
    rintro rfl
    exact no_center_four gp ha hb2 hb3 hb4 ab2 ab3 ab4 h23 h24 h34
      (hu₂ a (by simp)) (hu₂ b₂ (by simp)) (hu₂ b₃ (by simp)) (hu₃ b₄ (by simp))
  have nu12' : u₁' ≠ u₂' := by
    rintro rfl
    exact no_center_four gp ha' hb1 hb2 hb3 a'b1 a'b2 a'b3 h12 h13 h23
      (hu₁' a' (by simp)) (hu₁' b₁ (by simp)) (hu₁' b₂ (by simp)) (hu₂' b₃ (by simp))
  have nu23' : u₂' ≠ u₃' := by
    rintro rfl
    exact no_center_four gp ha' hb2 hb3 hb4 a'b2 a'b3 a'b4 h23 h24 h34
      (hu₂' a' (by simp)) (hu₂' b₂ (by simp)) (hu₂' b₃ (by simp)) (hu₃' b₄ (by simp))
  have s12 : u₁ + u₂ = a + b₂ :=
    centers_sum ab2 nu12
      ((dist_comm u₁ a).trans (hu₁ a (by simp))) ((dist_comm u₁ b₂).trans (hu₁ b₂ (by simp)))
      ((dist_comm u₂ a).trans (hu₂ a (by simp))) ((dist_comm u₂ b₂).trans (hu₂ b₂ (by simp)))
  have s23 : u₂ + u₃ = a + b₃ :=
    centers_sum ab3 nu23
      ((dist_comm u₂ a).trans (hu₂ a (by simp))) ((dist_comm u₂ b₃).trans (hu₂ b₃ (by simp)))
      ((dist_comm u₃ a).trans (hu₃ a (by simp))) ((dist_comm u₃ b₃).trans (hu₃ b₃ (by simp)))
  have s12' : u₁' + u₂' = a' + b₂ :=
    centers_sum a'b2 nu12'
      ((dist_comm u₁' a').trans (hu₁' a' (by simp))) ((dist_comm u₁' b₂).trans (hu₁' b₂ (by simp)))
      ((dist_comm u₂' a').trans (hu₂' a' (by simp))) ((dist_comm u₂' b₂).trans (hu₂' b₂ (by simp)))
  have s23' : u₂' + u₃' = a' + b₃ :=
    centers_sum a'b3 nu23'
      ((dist_comm u₂' a').trans (hu₂' a' (by simp))) ((dist_comm u₂' b₃).trans (hu₂' b₃ (by simp)))
      ((dist_comm u₃' a').trans (hu₃' a' (by simp))) ((dist_comm u₃' b₃).trans (hu₃' b₃ (by simp)))
  let p := b₂ + b₄ - b₃
  have hpu1 : dist p u₁ = r := path_shift_dist s12 s23 (hu₃ b₄ (by simp))
  have hpu1' : dist p u₁' = r := path_shift_dist s12' s23' (hu₃' b₄ (by simp))
  have hp1 : p ≠ b₁ := by
    intro e
    apply hnp
    have e0 : b₂ 0 + b₄ 0 - b₃ 0 = b₁ 0 := by simpa [p] using congrArg (fun z : ℝ² => z 0) e
    have e1 : b₂ 1 + b₄ 1 - b₃ 1 = b₁ 1 := by simpa [p] using congrArg (fun z : ℝ² => z 1) e
    apply ext2 <;> simp <;> linarith [e0, e1]
  have hp2 : p ≠ b₂ := by
    intro e
    apply h34
    have e0 : b₂ 0 + b₄ 0 - b₃ 0 = b₂ 0 := by simpa [p] using congrArg (fun z : ℝ² => z 0) e
    have e1 : b₂ 1 + b₄ 1 - b₃ 1 = b₂ 1 := by simpa [p] using congrArg (fun z : ℝ² => z 1) e
    apply ext2 <;> linarith [e0, e1]
  have hu1eq : u₁ = u₁' := by
    by_contra hne
    rcases two_circles_inter_le_two hne h12
        (hu₁ b₁ (by simp)) (hu₁ b₂ (by simp)) hpu1
        (hu₁' b₁ (by simp)) (hu₁' b₂ (by simp)) hpu1' with h | h
    · exact hp1 h
    · exact hp2 h
  by_contra haa'
  exact no_center_four gp ha ha' hb1 hb2 (Ne.symm haa') ab1 ab2 a'b1 a'b2 h12
    (hu₁ a (by simp)) (hu1eq ▸ hu₁' a' (by simp)) (hu₁ b₁ (by simp)) (hu₁ b₂ (by simp))

lemma half_turn_triple {p₁ p₂ p₃ p₄ : ℝ²} {r : ℝ}
    (hpar : p₁ + p₃ = p₂ + p₄) (h : OnCircleOfRadius {p₁, p₂, p₃} r) :
    OnCircleOfRadius {p₃, p₄, p₁} r := by
  obtain ⟨o, ho⟩ := h
  refine ⟨p₁ + p₃ - o, ?_⟩
  have h0 : p₁ 0 + p₃ 0 = p₂ 0 + p₄ 0 := by simpa using congrArg (fun z : ℝ² => z 0) hpar
  have h1 : p₁ 1 + p₃ 1 = p₂ 1 + p₄ 1 := by simpa using congrArg (fun z : ℝ² => z 1) hpar
  intro z hz
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with hp3 | hp4 | hp1
  · rw [hp3]
    have hd : p₃ - (p₁ + p₃ - o) = o - p₁ := by apply ext2 <;> simp <;> linarith
    rw [dist_eq_norm, hd, ← dist_eq_norm, dist_comm]
    exact ho p₁ (by simp)
  · rw [hp4]
    have hd : p₄ - (p₁ + p₃ - o) = o - p₂ := by apply ext2 <;> simp <;> linarith [h0, h1]
    rw [dist_eq_norm, hd, ← dist_eq_norm, dist_comm]
    exact ho p₂ (by simp)
  · rw [hp1]
    have hd : p₁ - (p₁ + p₃ - o) = o - p₃ := by apply ext2 <;> simp <;> linarith
    rw [dist_eq_norm, hd, ← dist_eq_norm, dist_comm]
    exact ho p₃ (by simp)

theorem parallelogram_equal_radii {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {b₁ b₂ b₃ b₄ : ℝ²}
    (hb1 : b₁ ∈ X) (hb2 : b₂ ∈ X) (hb3 : b₃ ∈ X) (hb4 : b₄ ∈ X)
    (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃) (h24 : b₂ ≠ b₄) (h34 : b₃ ≠ b₄)
    (hpar : b₁ + b₃ = b₂ + b₄) :
    ∃ c₁ c₂ : ℝ,
      (OnCircleOfRadius {b₁, b₂, b₃} c₁ ∧ OnCircleOfRadius {b₃, b₄, b₁} c₁) ∧
      (OnCircleOfRadius {b₂, b₃, b₄} c₂ ∧ OnCircleOfRadius {b₄, b₁, b₂} c₂) := by
  obtain ⟨c, track, _⟩ := OMA.CircumradiusOverlap.radius_coloring X gp
  have hsub1 : ({b₁, b₂, b₃} : Finset ℝ²) ⊆ X := fun z hz => by
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard1 : ({b₁, b₂, b₃} : Finset ℝ²).card = 3 :=
    card_eq_three.mpr ⟨b₁, b₂, b₃, h12, h13, h23, rfl⟩
  have hsub2 : ({b₂, b₃, b₄} : Finset ℝ²) ⊆ X := fun z hz => by
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard2 : ({b₂, b₃, b₄} : Finset ℝ²).card = 3 :=
    card_eq_three.mpr ⟨b₂, b₃, b₄, h23, h24, h34, rfl⟩
  have hc1 := (track {b₁, b₂, b₃} hsub1 hcard1 (c {b₁, b₂, b₃})).mp rfl
  have hc2 := (track {b₂, b₃, b₄} hsub2 hcard2 (c {b₂, b₃, b₄})).mp rfl
  refine ⟨c {b₁, b₂, b₃}, c {b₂, b₃, b₄}, ⟨hc1, half_turn_triple hpar hc1⟩, ?_⟩
  have hpar' : b₂ + b₄ = b₃ + b₁ := by
    rw [← hpar, add_comm b₁ b₃]
  exact ⟨hc2, half_turn_triple hpar' hc2⟩

end OMA.CircumradiusFanGeometry

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1
open Erdos827 EuclideanGeometry Finset OMA.CircumradiusFanGeometry
open scoped Classical

/-- The convex hull exterior count is linearly controlled by edge-pair deficit. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤
    222 + ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)

/-- Either a rainbow five-set exists or excess vertex-pair incidence meets the linear threshold. -/
def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  (∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y) ∨
  23310 + 21 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
    ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)

/-- The bounded-excess regime with at most 16 hull points and deficit at most 412 yields a rainbow 5-set. -/
def H3 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  23310 + 21 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
    ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12) →
  (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤ 16 →
  (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤ 412 →
  (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) ≤ 31968 →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- High-excess case with large disjoint matchings and 3-edge-path apex uniqueness or parallelogram collisions. -/
def H4 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  let EX := ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)
  let Def' := ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)
  31969 ≤ EX → 23310 + 21 * Def' ≤ EX →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤ 222 + Def' →
  ∀ a ∈ X, let F (r : ℝ) := (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r))
  ∀ (s : ℝ), 13 ≤ (F s).card → ∀ D ∈ (X.erase a).powersetCard 2, ∀ C : Finset ℝ, C.card = 3 →
  (∀ r ∈ C, 9 ≤ (F r).card ∧ D ⊆ (F r).biUnion id) →
  ∀ r₀ ∈ C, OnCircleOfRadius (insert a D) r₀ →
  (∀ r ∈ insert s C, ¬ ∃ Q ⊆ X, Q.card = 4 ∧ a ∈ Q ∧ ∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r) →
  (∃ M_s ⊆ F s, (M_s : Set (Finset ℝ²)).PairwiseDisjoint id ∧
    6 ≤ M_s.card ∧ 4 ≤ (M_s.filter (Disjoint D)).card) →
  (∃ r₁ ∈ C, r₁ ≠ r₀ ∧ r₁ ≠ s ∧ ∃ M₁ ⊆ F r₁, (M₁ : Set (Finset ℝ²)).PairwiseDisjoint id ∧ 4 ≤ M₁.card) →
  (∀ b₁ ∈ X.erase a, ∀ b₂ ∈ X.erase a, ∀ b₃ ∈ X.erase a, ∀ b₄ ∈ X.erase a,
    b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ → b₂ ≠ b₄ → b₃ ≠ b₄ → ∀ r : ℝ,
    OnCircleOfRadius {a, b₁, b₂} r → OnCircleOfRadius {a, b₂, b₃} r → OnCircleOfRadius {a, b₃, b₄} r →
    b₁ + b₃ = b₂ + b₄ ∨
    ∀ a' ∈ X, a' ≠ b₁ → a' ≠ b₂ → a' ≠ b₃ → a' ≠ b₄ →
      OnCircleOfRadius {a', b₁, b₂} r → OnCircleOfRadius {a', b₂, b₃} r →
      OnCircleOfRadius {a', b₃, b₄} r → a' = a) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1.H2 := by
  classical
  intro hull excess bounded high X hX gp a ha
  dsimp only
  intro s hs D hD C hC hCr haD hnoQ hmatch
  rcases excess X hX gp with hY | hex
  · exact hY
  · have hhull := hull X hX gp
    by_cases hle :
        (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
          (((X.powersetCard 3).filter (fun U => a ∈ U ∧
            ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) ≤ 31968
    · have hDef :
          (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
            ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
              ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤ 412 := by
        omega
      have hk : (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤ 16 := by
        omega
      exact bounded X hX gp hex hk hDef hle
    · have h31969 :
          31969 ≤ ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
            (((X.powersetCard 3).filter (fun U => a ∈ U ∧
              ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12) := by
        omega
      obtain ⟨r₀, hr₀C, hr₀⟩ := haD
      obtain ⟨M_s, hMs_sub, hMs_disj, hMs_len⟩ := hmatch s (mem_insert_self s C)
      have hMs6 : 6 ≤ M_s.card := by omega
      have hMs4 : 4 ≤ (M_s.filter (Disjoint D)).card :=
        matching_disjoint_sub hMs_disj hMs6 (mem_powersetCard.mp hD).2
      obtain ⟨r₁, hr₁C, hr₁0, hr₁s⟩ := off_base_rich_radius hC r₀ s
      obtain ⟨M₁, hM₁_sub, hM₁_disj, hM₁_len⟩ := hmatch r₁ (mem_insert_of_mem hr₁C)
      have hM₁_9 := (hCr r₁ hr₁C).1
      have hM₁4 : 4 ≤ M₁.card := by omega
      have hapex : ∀ b₁ ∈ X.erase a, ∀ b₂ ∈ X.erase a, ∀ b₃ ∈ X.erase a, ∀ b₄ ∈ X.erase a,
          b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ → b₂ ≠ b₄ → b₃ ≠ b₄ → ∀ r : ℝ,
          OnCircleOfRadius {a, b₁, b₂} r → OnCircleOfRadius {a, b₂, b₃} r → OnCircleOfRadius {a, b₃, b₄} r →
          b₁ + b₃ = b₂ + b₄ ∨
          ∀ a' ∈ X, a' ≠ b₁ → a' ≠ b₂ → a' ≠ b₃ → a' ≠ b₄ →
            OnCircleOfRadius {a', b₁, b₂} r → OnCircleOfRadius {a', b₂, b₃} r →
            OnCircleOfRadius {a', b₃, b₄} r → a' = a := by
        intro b₁ hb₁ b₂ hb₂ b₃ hb₃ b₄ hb₄ h12 h13 h23 h24 h34 r c12 c23 c34
        by_cases hpar : b₁ + b₃ = b₂ + b₄
        · exact Or.inl hpar
        · refine Or.inr (fun a' ha' a'1 a'2 a'3 a'4 c12' c23' c34' => ?_)
          exact three_edge_path_apex gp ha (mem_erase.mp hb₁).2 (mem_erase.mp hb₂).2
            (mem_erase.mp hb₃).2 (mem_erase.mp hb₄).2
            (mem_erase.mp hb₁).1.symm (mem_erase.mp hb₂).1.symm
            (mem_erase.mp hb₃).1.symm (mem_erase.mp hb₄).1.symm
            h12 h13 h23 h24 h34 c12 c23 c34 hpar ha' a'1 a'2 a'3 a'4 c12' c23' c34'
      exact high X hX gp h31969 hex hhull a ha s hs D hD C hC hCr r₀ hr₀C hr₀ hnoQ
        ⟨M_s, hMs_sub, hMs_disj, hMs6, hMs4⟩ ⟨r₁, hr₁C, hr₁0, hr₁s, M₁, hM₁_sub, hM₁_disj, hM₁4⟩ hapex

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1
