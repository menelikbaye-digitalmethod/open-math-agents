import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3

/-!
The parent establishes disjoint anchor witnesses along each individual side.
A pair of witnesses overlapping across sides determines two carrier lines
once their common corner is specified. A four-point cap leaves at most
sixteen choices of the two other corners. This makes all cross-side
collisions negligible at cubic scale when the anchor set has square-root size.
The four-point cap and anchor-pencil argument build on @barislabs and the
reduction of @Masselorc in PR 40754.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2

open EuclideanGeometry
open scoped Classical

/-- A finite bound for triples admitting a collision across two spokes. -/
def H1 : Prop :=
  ∀ (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²),
    NonCollinearFor 5 (T : Set ℝ²) →
    (∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
    let clash (s : Finset ℝ²) : Prop :=
        ∃ v ∈ T, ∃ x ∈ T, ∃ y ∈ T, s = {v, x, y} ∧
        ∃ p ∈ T \ B, ∃ q ∈ T \ B, v ≠ p ∧ v ≠ q ∧ p ≠ q ∧
          p ∈ line[ℝ, v, x] ∧ q ∈ line[ℝ, v, y] ∧ ¬ Disjoint (W p) (W q)
    ((T.powersetCard 3).filter clash).card ≤ 256 * B.card * T.card ^ 2

/-- Bound the triangles whose witnesses are disjoint across as well as along sides. -/
def H2 : Prop :=
  ∀ c C : ℕ, 0 < c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        let clash (s : Finset ℝ²) : Prop :=
            ∃ v ∈ T, ∃ x ∈ T, ∃ y ∈ T, s = {v, x, y} ∧
            ∃ p ∈ T \ B, ∃ q ∈ T \ B, v ≠ p ∧ v ≠ q ∧ p ≠ q ∧
              p ∈ line[ℝ, v, x] ∧ q ∈ line[ℝ, v, y] ∧ ¬ Disjoint (W p) (W q)
        c * (((T.powersetCard 3).filter (fun s : Finset ℝ² =>
          ¬ Collinear ℝ (s : Set ℝ²) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))).filter (fun s => ¬ clash s)).card < T.card ^ 3

theorem at_most_four (T : Finset ℝ²) (cap : NonCollinearFor 5 (T : Set ℝ²)) (a b : ℝ²) :
    (T.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  classical
  by_contra h
  have large : 5 ≤ (T.filter (fun p => p ∈ line[ℝ, a, b])).card := by omega
  obtain ⟨U, sub, five⟩ := Finset.exists_subset_card_eq large
  apply cap (U : Set ℝ²) (Finset.coe_subset.mpr (sub.trans (Finset.filter_subset ..)))
    U.finite_toSet (by simpa using five)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (sub hp)).2
  exact ⟨u, hu.symm⟩

private lemma union_bound {ι α : Type*} [DecidableEq α] (I : Finset ι)
    (F : ι → Finset α) (k : ℕ) (bound : ∀ i ∈ I, (F i).card ≤ k) :
    (I.biUnion F).card ≤ I.card * k :=
  calc
    _ ≤ ∑ i ∈ I, (F i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ I, k := Finset.sum_le_sum bound
    _ = _ := by simp

theorem cross_side_bound : H1 := by
  intro T B W cap valid
  classical
  let onLine (a b : ℝ²) := T.filter fun p => p ∈ line[ℝ, a, b]
  let endpoints (v q x : ℝ²) := (onLine v q).image fun y => ({v, x, y} : Finset ℝ²)
  let corners (v p q : ℝ²) := (onLine v p).biUnion (endpoints v q)
  let mates (v p a b : ℝ²) := (onLine a b).biUnion (corners v p)
  let pencil (v p a : ℝ²) := B.biUnion (mates v p a)
  let atPoint (v p : ℝ²) := (W p).biUnion (pencil v p)
  let atCorner (v : ℝ²) := (T \ B).biUnion (atPoint v)
  let catalog := T.biUnion atCorner
  have cover (q : ℝ²) (hq : q ∈ T \ B) (a : ℝ²) (ha : a ∈ W q) :
      ∃ b ∈ B, q ∈ line[ℝ, a, b] := by
    obtain ⟨u, hu, z, hz, i, hi, j, hj, eq, _, _, _, left, right⟩ := valid q hq
    rw [eq] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨z, hz, left⟩
    · exact ⟨u, hu, by simpa only [Set.pair_comm a u] using left⟩
    · exact ⟨j, hj, right⟩
    · exact ⟨i, hi, by simpa only [Set.pair_comm a i] using right⟩
  have swap_spoke {v x p : ℝ²} (vp : v ≠ p) (hp : p ∈ line[ℝ, v, x]) :
      x ∈ line[ℝ, v, p] := by
    rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ v x) hp vp]
    exact right_mem_affineSpan_pair ..
  let family := (T.powersetCard 3).filter fun s =>
    ∃ v ∈ T, ∃ x ∈ T, ∃ y ∈ T, s = {v, x, y} ∧
    ∃ p ∈ T \ B, ∃ q ∈ T \ B, v ≠ p ∧ v ≠ q ∧ p ≠ q ∧
      p ∈ line[ℝ, v, x] ∧ q ∈ line[ℝ, v, y] ∧ ¬ Disjoint (W p) (W q)
  have incl : family ⊆ catalog := by
    intro s hs
    obtain ⟨v, hv, x, hx, y, hy, rfl, p, hp, q, hq, vp, vq, _, px, qy, bad⟩ :=
      (Finset.mem_filter.mp hs).2
    obtain ⟨a, ap, aq⟩ := Finset.not_disjoint_iff.mp bad
    obtain ⟨b, hb, qb⟩ := cover q hq a aq
    apply Finset.mem_biUnion.mpr
    refine ⟨v, hv, Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr ⟨a, ap, ?_⟩⟩⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨b, hb, Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1, qb⟩, ?_⟩⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨x, Finset.mem_filter.mpr ⟨hx, swap_spoke vp px⟩, Finset.mem_image.mpr ?_⟩
    exact ⟨y, Finset.mem_filter.mpr ⟨hy, swap_spoke vq qy⟩, rfl⟩
  have four (a b : ℝ²) : (onLine a b).card ≤ 4 := at_most_four T cap a b
  have cornerCount (v p q : ℝ²) : (corners v p q).card ≤ 16 := by
    exact (union_bound _ _ 4 (fun _ _ => Finset.card_image_le.trans (four v q))).trans
      (Nat.mul_le_mul_right 4 (four v p))
  have mateCount (v p a b : ℝ²) : (mates v p a b).card ≤ 64 := by
    exact (union_bound _ _ 16 (fun q _ => cornerCount v p q)).trans
      (Nat.mul_le_mul_right 16 (four a b))
  have pointCount (v p : ℝ²) (hp : p ∈ T \ B) : (atPoint v p).card ≤ 256 * B.card := by
    obtain ⟨u, _, z, _, i, _, j, _, eq, _⟩ := valid p hp
    have size : (W p).card ≤ 4 := by
      rw [eq]
      calc
        _ ≤ (({z, i, j} : Finset ℝ²).card + 1) := Finset.card_insert_le ..
        _ ≤ (({i, j} : Finset ℝ²).card + 1) + 1 := by gcongr; exact Finset.card_insert_le ..
        _ ≤ 4 := by have := Finset.card_le_two (a := i) (b := j); omega
    calc
      _ ≤ (W p).card * (B.card * 64) := union_bound _ _ _ fun a _ =>
        union_bound B (mates v p a) 64 fun b _ => mateCount v p a b
      _ ≤ 4 * (B.card * 64) := Nat.mul_le_mul_right _ size
      _ = _ := by ring
  have vertexCount (v : ℝ²) : (atCorner v).card ≤ T.card * (256 * B.card) :=
    (union_bound _ _ _ (pointCount v)).trans
      (Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset))
  calc
    family.card ≤ catalog.card := Finset.card_le_card incl
    _ ≤ T.card * (T.card * (256 * B.card)) := union_bound _ _ _ fun v _ => vertexCount v
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3.H2 := by
  intro bounded clean c C hc
  obtain ⟨K, N, sparse⟩ := clean (2 * c) C (by omega)
  let m := 512 * c
  refine ⟨K, max N (m ^ 2 * C + 1), ?_⟩
  intro T B hN cap sub size many W valid
  classical
  let clash (s : Finset ℝ²) : Prop :=
      ∃ v ∈ T, ∃ x ∈ T, ∃ y ∈ T, s = {v, x, y} ∧
      ∃ p ∈ T \ B, ∃ q ∈ T \ B, v ≠ p ∧ v ≠ q ∧ p ≠ q ∧
        p ∈ line[ℝ, v, x] ∧ q ∈ line[ℝ, v, y] ∧ ¬ Disjoint (W p) (W q)
  let family := ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
          ¬ Collinear ℝ (s : Set ℝ²) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q))))
  have few := sparse T B (le_trans (le_max_left ..) hN) cap sub size many W valid
  change 2 * c * (family.filter (fun s => ¬ clash s)).card < T.card ^ 3 at few
  have collision : (family.filter clash).card ≤ 256 * B.card * T.card ^ 2 := by
    apply le_trans _ (bounded T B W cap valid)
    apply Finset.card_le_card
    intro s hs
    obtain ⟨hs, h⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, h⟩
  have large : m ^ 2 * C < T.card := by
    have := le_trans (le_max_right ..) hN
    omega
  have small : m * B.card ≤ T.card := by
    by_contra! h
    have lower := Nat.pow_le_pow_left h.le 2
    have upper := Nat.mul_le_mul_left (m ^ 2) size
    have strict := Nat.mul_lt_mul_of_pos_right large (by omega : 0 < T.card)
    nlinarith
  have cost : 2 * c * (family.filter clash).card ≤ T.card ^ 3 := calc
    _ ≤ (2 * c) * (256 * B.card * T.card ^ 2) := Nat.mul_le_mul_left _ collision
    _ = (m * B.card) * T.card ^ 2 := by dsimp [m]; ring
    _ ≤ T.card * T.card ^ 2 := Nat.mul_le_mul_right _ small
    _ = _ := by ring
  have split := Finset.card_filter_add_card_filter_not (s := family) clash
  change c * family.card < T.card ^ 3
  have total := Nat.add_lt_add_of_le_of_lt cost few
  rw [← Nat.mul_add, split, Nat.mul_assoc] at total
  omega

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2
