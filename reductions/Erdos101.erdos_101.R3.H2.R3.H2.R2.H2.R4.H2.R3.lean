import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4

/-!
# Four-point line bounds inside and outside the core hull

Every triangle has a side whose endpoints agree on membership in the convex
hull of the core. Counting triples through those sides gives the reduction.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R3

open EuclideanGeometry
open scoped BigOperators Classical

private theorem thirdPoint {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.card = 3) {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    ∃ z ∈ s, x ≠ z ∧ y ≠ z ∧ s = {x, y, z} := by
  have hy' : y ∈ s.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  have hc : ((s.erase x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx, hs]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
  have hz' : z ∈ (s.erase x).erase y := by simp [hz]
  obtain ⟨hzy, hz'⟩ := Finset.mem_erase.mp hz'
  obtain ⟨hzx, hzs⟩ := Finset.mem_erase.mp hz'
  refine ⟨z, hzs, hzx.symm, hzy.symm, ?_⟩
  calc
    s = insert x (s.erase x) := (Finset.insert_erase hx).symm
    _ = insert x (insert y ((s.erase x).erase y)) := by rw [Finset.insert_erase hy']
    _ = {x, y, z} := by rw [hz]

private theorem sameSidePair {α : Type*} [DecidableEq α] (I : Set α)
    {s : Finset α} (hs : s.card = 3) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧
      ((x ∈ I ∧ y ∈ I) ∨ (x ∉ I ∧ y ∉ I)) := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hc := Finset.card_erase_of_mem hx
  obtain ⟨y, hy'⟩ := Finset.card_pos.mp (show 0 < (s.erase x).card by omega)
  obtain ⟨hyx, hy⟩ := Finset.mem_erase.mp hy'
  obtain ⟨z, hz, hxz, hyz, _⟩ := thirdPoint hs hx hy hyx.symm
  by_cases hxI : x ∈ I <;> by_cases hyI : y ∈ I <;> by_cases hzI : z ∈ I <;>
    first
    | exact ⟨x, hx, y, hy, hyx.symm, Or.inl ⟨hxI, hyI⟩⟩
    | exact ⟨x, hx, z, hz, hxz, Or.inl ⟨hxI, hzI⟩⟩
    | exact ⟨y, hy, z, hz, hyz, Or.inl ⟨hyI, hzI⟩⟩
    | exact ⟨x, hx, y, hy, hyx.symm, Or.inr ⟨hxI, hyI⟩⟩
    | exact ⟨x, hx, z, hz, hxz, Or.inr ⟨hxI, hzI⟩⟩
    | exact ⟨y, hy, z, hz, hyz, Or.inr ⟨hyI, hzI⟩⟩

private theorem finiteFourLines (T : Finset ℝ²) :
    (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
  refine (Set.finite_range
    (fun z : ↥T × ↥T => line[ℝ, (z.1 : ℝ²), (z.2 : ℝ²)])).subset ?_
  intro L hL
  rcases hL with ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩
  exact ⟨(⟨p, hp⟩, ⟨q, hq⟩), rfl⟩

private theorem tripleCoverBound {T : Finset ℝ²}
    (F : Finset (AffineSubspace ℝ ℝ²)) (A : Finset (Finset ℝ²))
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (hA : ∀ s ∈ A, s ⊆ T ∧ s.card = 3 ∧
      ∃ L ∈ F, ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x ∈ L ∧ y ∈ L) :
    A.card ≤ 16 * F.card * T.card := by
  classical
  let onLine (L : AffineSubspace ℝ ℝ²) := T.filter (fun p => p ∈ L)
  let cover (L : AffineSubspace ℝ ℝ²) :=
    (((onLine L).product (onLine L)).product T).image
      (fun z : (ℝ² × ℝ²) × ℝ² => ({z.1.1, z.1.2, z.2} : Finset ℝ²))
  have hsize (L : AffineSubspace ℝ ℝ²) (hL : L ∈ F) : (onLine L).card = 4 := by
    have h := (hF L hL).2
    change ((L : Set ℝ²) ∩ (T : Set ℝ²)).ncard = 4 at h
    have hcoe : (↑(onLine L) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
      ext p
      simp [onLine, and_comm]
    rwa [← hcoe, Set.ncard_coe_finset] at h
  have hsub : A ⊆ F.biUnion cover := by
    intro s hs
    obtain ⟨hsT, hs3, L, hLF, x, hx, y, hy, hxy, hxL, hyL⟩ := hA s hs
    obtain ⟨z, hz, _, _, hxyz⟩ := thirdPoint hs3 hx hy hxy
    refine Finset.mem_biUnion.mpr ⟨L, hLF, ?_⟩
    change s ∈ (((onLine L).product (onLine L)).product T).image
      (fun z : (ℝ² × ℝ²) × ℝ² => ({z.1.1, z.1.2, z.2} : Finset ℝ²))
    exact Finset.mem_image.mpr ⟨((x, y), z),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hsT hx, hxL⟩,
          Finset.mem_filter.mpr ⟨hsT hy, hyL⟩⟩, hsT hz⟩, hxyz.symm⟩
  have hcover (L : AffineSubspace ℝ ℝ²) (hL : L ∈ F) :
      (cover L).card ≤ 16 * T.card := by
    let pairs := (onLine L).product (onLine L)
    have hpairs : pairs.card = (onLine L).card * (onLine L).card := by
      first | exact Finset.card_product _ _ | exact Finset.card_product
    calc
      (cover L).card ≤ (pairs.product T).card := by
        first | exact Finset.card_image_le | exact?
      _ = pairs.card * T.card := by
        first | exact Finset.card_product _ _ | exact Finset.card_product
      _ = 16 * T.card := by rw [hpairs, hsize L hL]
  calc
    A.card ≤ (F.biUnion cover).card := Finset.card_le_card hsub
    _ ≤ ∑ L ∈ F, (cover L).card := by
      first | exact Finset.card_biUnion_le | exact Finset.card_biUnion_le F cover | exact?
    _ ≤ ∑ _L ∈ F, 16 * T.card := Finset.sum_le_sum hcover
    _ = 16 * F.card * T.card := by
      simp [Finset.sum_const, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

def H1 : Prop :=
  ∀ d C : ℕ, 0 < d →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      (∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ u ∈ B, ∃ v ∈ B,
        a ≠ b ∧ u ≠ v ∧ line[ℝ, a, b] ≠ line[ℝ, u, v] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, u, v]) →
      d * ({L : AffineSubspace ℝ ℝ² |
        L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ b ∈ B, b ∉ L) ∧
        ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ x ∈ L ∧ y ∈ L ∧
          x ∈ convexHull ℝ (B : Set ℝ²) ∧
          y ∈ convexHull ℝ (B : Set ℝ²)}).ncard < T.card ^ 2

def H2 : Prop :=
  ∀ d C : ℕ, 0 < d →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      (∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ u ∈ B, ∃ v ∈ B,
        a ≠ b ∧ u ≠ v ∧ line[ℝ, a, b] ≠ line[ℝ, u, v] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, u, v]) →
      d * ({L : AffineSubspace ℝ ℝ² |
        L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ b ∈ B, b ∉ L) ∧
        ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ x ∈ L ∧ y ∈ L ∧
          x ∉ convexHull ℝ (B : Set ℝ²) ∧
          y ∉ convexHull ℝ (B : Set ℝ²)}).ncard < T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4.H2 := by
  classical
  intro h₁ h₂ c C hc
  obtain ⟨K₁, N₁, g₁⟩ := h₁ (2 * (16 * c)) C (by omega)
  obtain ⟨K₂, N₂, g₂⟩ := h₂ (2 * (16 * c)) C (by omega)
  refine ⟨max K₁ K₂, max 1 (max N₁ N₂), ?_⟩
  intro T B hN hnc hgp hBT hB hK W hW
  have hN' : max N₁ N₂ ≤ T.card := (le_max_right _ _).trans hN
  have hpos : 0 < T.card := (le_max_left 1 (max N₁ N₂)).trans hN
  have hK₁ : K₁ * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard :=
    (Nat.mul_le_mul_right T.card (le_max_left K₁ K₂)).trans_lt hK
  have hK₂ : K₂ * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard :=
    (Nat.mul_le_mul_right T.card (le_max_right K₁ K₂)).trans_lt hK
  have hsec : ∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ u ∈ B, ∃ v ∈ B,
      a ≠ b ∧ u ≠ v ∧ line[ℝ, a, b] ≠ line[ℝ, u, v] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, u, v] := by
    intro p hp
    obtain ⟨a, ha, b, hb, u, hu, v, hv, _, hab, huv, hne, hp₁, hp₂⟩ := hW p hp
    exact ⟨a, ha, b, hb, u, hu, v, hv, hab, huv, hne, hp₁, hp₂⟩
  let I : Set ℝ² := convexHull ℝ (B : Set ℝ²)
  let family (D : Set ℝ²) : Set (AffineSubspace ℝ ℝ²) :=
    {L | L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ b ∈ B, b ∉ L) ∧
      ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ x ∈ L ∧ y ∈ L ∧ x ∈ D ∧ y ∈ D}
  have hfinite (D : Set ℝ²) : (family D).Finite :=
    (finiteFourLines T).subset (fun _ hL => hL.1)
  let U (D : Set ℝ²) := (hfinite D).toFinset
  have hU (D : Set ℝ²) (L : AffineSubspace ℝ ℝ²) : L ∈ U D ↔ L ∈ family D := by
    simp [U]
  have hcard (D : Set ℝ²) : (family D).ncard = (U D).card := by
    have hcoe : (↑(U D) : Set (AffineSubspace ℝ ℝ²)) = family D := by
      ext L
      exact hU D L
    rw [← hcoe, Set.ncard_coe_finset]
  have hb₁ : (2 * (16 * c)) * (family I).ncard < T.card ^ 2 :=
    g₁ T B ((le_max_left _ _).trans hN') hnc hgp hBT hB hK₁ hsec
  have hb₂ : (2 * (16 * c)) * (family Iᶜ).ncard < T.card ^ 2 :=
    g₂ T B ((le_max_right _ _).trans hN') hnc hgp hBT hB hK₂ hsec
  rw [hcard I] at hb₁
  rw [hcard Iᶜ] at hb₂
  have hsmall : (16 * c) * ((U I).card + (U Iᶜ).card) < T.card ^ 2 := by
    rw [Nat.mul_add]
    have hleft : 2 * ((16 * c) * (U I).card) < T.card ^ 2 := by
      simpa only [Nat.mul_assoc] using hb₁
    have hright : 2 * ((16 * c) * (U Iᶜ).card) < T.card ^ 2 := by
      simpa only [Nat.mul_assoc] using hb₂
    omega
  let F := U I ∪ U Iᶜ
  let A := (T.powersetCard 3).filter (fun s : Finset ℝ² =>
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ b ∈ B, b ∉ line[ℝ, x, y]))
  have hcover : A.card ≤ 16 * F.card * T.card := by
    refine tripleCoverBound (T := T) F A ?_ ?_
    · intro L hL
      change L ∈ U I ∪ U Iᶜ at hL
      rcases Finset.mem_union.mp hL with hL | hL
      · exact ((hU I L).mp hL).1
      · exact ((hU Iᶜ L).mp hL).1
    · intro s hs
      obtain ⟨hsp, hsides⟩ := Finset.mem_filter.mp hs
      obtain ⟨hsT, hs3⟩ := Finset.mem_powersetCard.mp hsp
      obtain ⟨x, hx, y, hy, hxy, hpair⟩ := sameSidePair I hs3
      obtain ⟨hL, hLB⟩ := hsides x hx y hy hxy
      have hxL : x ∈ line[ℝ, x, y] := subset_affineSpan ℝ _ (by simp)
      have hyL : y ∈ line[ℝ, x, y] := subset_affineSpan ℝ _ (by simp)
      refine ⟨hsT, hs3, line[ℝ, x, y], ?_, x, hx, y, hy, hxy, hxL, hyL⟩
      change line[ℝ, x, y] ∈ U I ∪ U Iᶜ
      rcases hpair with ⟨hxI, hyI⟩ | ⟨hxI, hyI⟩
      · exact Finset.mem_union.mpr (Or.inl ((hU I _).mpr
          ⟨hL, hLB, x, hsT hx, y, hsT hy, hxy, hxL, hyL, hxI, hyI⟩))
      · exact Finset.mem_union.mpr (Or.inr ((hU Iᶜ _).mpr
          ⟨hL, hLB, x, hsT hx, y, hsT hy, hxy, hxL, hyL, hxI, hyI⟩))
  have hUnion : F.card ≤ (U I).card + (U Iᶜ).card := Finset.card_union_le _ _
  have hA : c * A.card < T.card ^ 3 := by
    calc
      c * A.card ≤ c * (16 * F.card * T.card) := Nat.mul_le_mul_left c hcover
      _ ≤ c * (16 * ((U I).card + (U Iᶜ).card) * T.card) :=
        Nat.mul_le_mul_left c
          (Nat.mul_le_mul_right T.card (Nat.mul_le_mul_left 16 hUnion))
      _ = (16 * c) * ((U I).card + (U Iᶜ).card) * T.card := by ac_rfl
      _ < T.card ^ 2 * T.card := Nat.mul_lt_mul_of_pos_right hsmall hpos
      _ = T.card ^ 3 := (pow_succ T.card 2).symm
  dsimp only
  refine lt_of_le_of_lt (Nat.mul_le_mul_left c (Finset.card_le_card ?_)) hA
  intro s hs
  obtain ⟨hs', _⟩ := Finset.mem_filter.mp hs
  obtain ⟨hsp, _, hsides⟩ := Finset.mem_filter.mp hs'
  refine Finset.mem_filter.mpr ⟨hsp, ?_⟩
  intro x hx y hy hxy
  obtain ⟨hL, hLB, _⟩ := hsides x hx y hy hxy
  exact ⟨hL, hLB⟩

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R3
