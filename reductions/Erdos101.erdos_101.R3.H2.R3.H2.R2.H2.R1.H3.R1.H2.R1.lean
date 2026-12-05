import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R1_H3_R1

/-!
The non-clash condition gives pairwise disjoint witness blocks across all
points on the three sides of each surviving triangle. The support has at
most twelve points, and each witness block has at most four anchors.
Finite coloring extraction and the colored incidence bound then suffice.
-/

-- Reduction Erdos101.erdos_101.R3.H2.R3.H2.R2.H2.R1.H3.R1.H2.R1
-- Credit: @Max-Henning-Junghans

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R1_H3_R1_H2_R1

open EuclideanGeometry
open scoped Classical BigOperators

private theorem swap_line {a b p : ℝ²} (hp : p ∈ line[ℝ, a, b]) :
    p ∈ line[ℝ, b, a] := by
  rw [Set.pair_comm]
  exact hp

private theorem four_card {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (T.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) =
      (L : Set ℝ²) ∩ (T : Set ℝ²) := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact h.2

private theorem triangle_support_card {T s : Finset ℝ²} (hcard : s.card = 3)
    (hRich : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (T.filter (fun p => ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ p ∈ line[ℝ, x, y])).card ≤ 12 := by
  let P := s.powersetCard 2
  let G (t : Finset ℝ²) := T.filter (fun p => ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ p ∈ line[ℝ, x, y])
  have hP : P.card = 3 := by simp [P, hcard]
  have hGC : ∀ t ∈ P, (G t).card ≤ 4 := by
    intro t ht
    obtain ⟨hsub, htc⟩ := Finset.mem_powersetCard.mp ht
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp htc
    have ha : a ∈ s := hsub (Finset.mem_insert_self a {b})
    have hb : b ∈ s := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    rw [← four_card (hRich a ha b hb hab)]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hpT, x, hx, y, hy, hne, hline⟩ := Finset.mem_filter.mp hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    apply Finset.mem_filter.mpr
    refine ⟨hpT, ?_⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · exact hline
    · exact swap_line hline
    · exact (hne rfl).elim
  have hCover : T.filter (fun p => ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ p ∈ line[ℝ, x, y]) ⊆
      P.biUnion G := by
    intro p hp
    obtain ⟨hpT, x, hx, y, hy, hne, hline⟩ := Finset.mem_filter.mp hp
    let e : Finset ℝ² := {x, y}
    have he : e ∈ P := Finset.mem_powersetCard.mpr
      ⟨by intro z hz; simp only [e, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hx
          · exact hy,
        Finset.card_pair hne⟩
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr
      ⟨hpT, x, by simp [e], y, by simp [e], hne, hline⟩⟩
  calc
    _ ≤ (P.biUnion G).card := Finset.card_le_card hCover
    _ ≤ ∑ t ∈ P, (G t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ P, 4 := Finset.sum_le_sum hGC
    _ = 12 := by simp [hP]

private theorem pair_overlap {s : Finset ℝ²} (hs : s.card = 3)
    {x y u v : ℝ²} (hx : x ∈ s) (hy : y ∈ s) (hu : u ∈ s) (hv : v ∈ s)
    (hxy : x ≠ y) (huv : u ≠ v) : x = u ∨ x = v ∨ y = u ∨ y = v := by
  by_contra! h
  have hsub : ({x, y, u, v} : Finset ℝ²) ⊆ s := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hu
    · exact hv
  have hb := Finset.card_le_card hsub
  simp [hs, hxy, h.1, h.2.1, h.2.2.1, h.2.2.2, huv] at hb

private theorem triangle_support_disjoint {T B s : Finset ℝ²} {W : ℝ² → Finset ℝ²}
    (hs : s ⊆ T) (hcard : s.card = 3)
    (hSide : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      ∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
        p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q))
    (hNo : ¬ ∃ v ∈ T, ∃ x ∈ T, ∃ y ∈ T, s = {v, x, y} ∧
      ∃ p ∈ T \ B, ∃ q ∈ T \ B, v ≠ p ∧ v ≠ q ∧ p ≠ q ∧
        p ∈ line[ℝ, v, x] ∧ q ∈ line[ℝ, v, y] ∧ ¬ Disjoint (W p) (W q))
    {p q : ℝ²} (hp : p ∈ T \ B) (hq : q ∈ T \ B) (hpq : p ≠ q)
    (hP : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ p ∈ line[ℝ, x, y])
    (hQ : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ q ∈ line[ℝ, x, y]) :
    Disjoint (W p) (W q) := by
  have at_vertex {v x y : ℝ²} (hv : v ∈ s) (hx : x ∈ s) (hy : y ∈ s)
      (hvx : v ≠ x) (hvy : v ≠ y) (hpL : p ∈ line[ℝ, v, x])
      (hqL : q ∈ line[ℝ, v, y]) : Disjoint (W p) (W q) := by
    by_cases hxy : x = y
    · subst y
      exact hSide v hv x hx hvx p hp q hq hpq hpL hqL
    by_cases hvp : v = p
    · subst p
      exact hSide v hv y hy hvy v hp q hq hpq (left_mem_affineSpan_pair _ _ _) hqL
    by_cases hvq : v = q
    · subst q
      exact hSide v hv x hx hvx p hp v hq hpq hpL (left_mem_affineSpan_pair _ _ _)
    have hsub : ({v, x, y} : Finset ℝ²) ⊆ s := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hv
      · exact hx
      · exact hy
    have he : s = {v, x, y} :=
      (Finset.eq_of_subset_of_card_le hsub (by simp [hcard, hvx, hvy, hxy])).symm
    by_contra h
    exact hNo ⟨v, hs hv, x, hs hx, y, hs hy, he, p, hp, q, hq, hvp, hvq, hpq, hpL, hqL, h⟩
  obtain ⟨x, hx, y, hy, hxy, hpL⟩ := hP
  obtain ⟨u, hu, v, hv, huv, hqL⟩ := hQ
  rcases pair_overlap hcard hx hy hu hv hxy huv with h | h | h | h
  · subst u
    exact at_vertex hx hy hv hxy huv hpL hqL
  · subst v
    exact at_vertex hx hy hu hxy huv.symm hpL (swap_line hqL)
  · subst u
    exact at_vertex hy hx hv hxy.symm huv (swap_line hpL) hqL
  · subst v
    exact at_vertex hy hx hu hxy.symm huv.symm (swap_line hpL) (swap_line hqL)

/-- Retain a fixed fraction of a finite family of supports by making all
witness blocks monochromatic, with distinct colors within each support. -/
def H1 : Prop :=
  ∀ (P A : Type) [DecidableEq P] [DecidableEq A] (B : Finset P) (F : Finset A)
    (U : A → Finset P) (W : P → Finset P),
    (∀ s ∈ F, (U s).card ≤ 12 ∧ (∀ p ∈ U s, W p ⊆ B ∧ (W p).card ≤ 4) ∧
      (∀ p ∈ U s, ∀ q ∈ U s, p ≠ q → Disjoint (W p) (W q))) →
    ∃ color : P → Fin 12, ∃ G : Finset A, G ⊆ F ∧ F.card ≤ 12 ^ 48 * G.card ∧
      ∀ s ∈ G, ∃ tag : P → Fin 12, Set.InjOn tag (U s : Set P) ∧
        ∀ p ∈ U s, ∀ a ∈ W p, color a = tag p

/-- Bound the triangles after fixing a common coloring of the anchor points. -/
def H2 : Prop :=
  ∀ c C : ℕ, 0 < c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        (T \ B).card ≤ B.card ^ 4 →
        let U := fun s : Finset ℝ² =>
          T.filter (fun p => ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ p ∈ line[ℝ, x, y])
        ∀ G : Finset (Finset ℝ²), G ⊆ T.powersetCard 3 →
        (∀ s ∈ G, ¬ Collinear ℝ (s : Set ℝ²) ∧
          (∀ x ∈ s, ∀ y ∈ s, x ≠ y → x 0 ≠ y 0 ∧ x 1 ≠ y 1) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y])) →
        ∀ color : ℝ² → Fin 12,
          (∀ s ∈ G, ∃ tag : ℝ² → Fin 12, Set.InjOn tag (U s : Set ℝ²) ∧
            ∀ p ∈ U s, ∀ a ∈ W p, color a = tag p) → c * G.card < T.card ^ 3

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R1_H3_R1.H2 := by
  intro hColor hInc c C hc
  obtain ⟨K, N, hBound⟩ := hInc (c * 12 ^ 48) C (Nat.mul_pos hc (by positivity))
  refine ⟨K, N, ?_⟩
  intro T B hN hNon hBT hBudget hOrd W hW hCap clash
  let good := fun s : Finset ℝ² =>
    ¬ Collinear ℝ (s : Set ℝ²) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → x 0 ≠ y 0 ∧ x 1 ≠ y 1) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
        (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
          p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q))
  let F := ((T.powersetCard 3).filter good).filter (fun s => ¬ clash s)
  let U := fun s : Finset ℝ² => T.filter
    (fun p => ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ p ∈ line[ℝ, x, y])
  have triData {s : Finset ℝ²} (hs : s ∈ F) : s ∈ T.powersetCard 3 ∧ good s ∧ ¬ clash s := by
    obtain ⟨hsg, hsc⟩ := Finset.mem_filter.mp hs
    obtain ⟨hst, hgood⟩ := Finset.mem_filter.mp hsg
    exact ⟨hst, hgood, hsc⟩
  have pointData {s : Finset ℝ²} (hs : good s) {p : ℝ²} (hp : p ∈ U s) :
      p ∈ T \ B := by
    obtain ⟨hpT, x, hx, y, hy, hne, hline⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hpT, fun hpB => (hs.2.2 x hx y hy hne).2.1 p hpB hline⟩
  have hEach : ∀ s ∈ F, (U s).card ≤ 12 ∧ (∀ p ∈ U s, W p ⊆ B ∧ (W p).card ≤ 4) ∧
      (∀ p ∈ U s, ∀ q ∈ U s, p ≠ q → Disjoint (W p) (W q)) := by
    intro s hs
    obtain ⟨hst, hg, hclash⟩ := triData hs
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hst
    refine ⟨triangle_support_card hcard (fun x hx y hy h => (hg.2.2 x hx y hy h).1), ?_, ?_⟩
    · intro p hp
      obtain ⟨x, hx, y, hy, z, hz, v, hv, hWP, _⟩ := hW p (pointData hg hp)
      rw [hWP]
      constructor
      · intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact hx
        · exact hy
        · exact hz
        · exact hv
      · have h₁ := Finset.card_insert_le x ({y, z, v} : Finset ℝ²)
        have h₂ := Finset.card_insert_le y ({z, v} : Finset ℝ²)
        have h₃ := Finset.card_insert_le z ({v} : Finset ℝ²)
        simp only [Finset.card_singleton] at h₃
        omega
    · intro p hp q hq hn
      exact triangle_support_disjoint hsub hcard (fun x hx y hy h => (hg.2.2 x hx y hy h).2.2)
        hclash (pointData hg hp) (pointData hg hq) hn (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  obtain ⟨color, G, hGF, hCount, hTags⟩ := hColor ℝ² (Finset ℝ²) B F U W hEach
  have hG : G ⊆ T.powersetCard 3 := fun _ hs => (triData (hGF hs)).1
  have hLines (s : Finset ℝ²) (hs : s ∈ G) :=
    (triData (hGF hs)).2.1
  have hFinal := hBound T B hN hNon hBT hBudget hOrd W hW hCap G hG
    (fun s hs => ⟨(hLines s hs).1, (hLines s hs).2.1, fun x hx y hy h =>
      ⟨((hLines s hs).2.2 x hx y hy h).1, ((hLines s hs).2.2 x hx y hy h).2.1⟩⟩) color hTags
  change c * F.card < T.card ^ 3
  exact (Nat.mul_le_mul_left c hCount).trans_lt (by simpa only [Nat.mul_assoc] using hFinal)

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R1_H3_R1_H2_R1
