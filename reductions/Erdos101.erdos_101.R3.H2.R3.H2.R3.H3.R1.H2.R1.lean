import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1
import Mathlib

/-! A second moment for four-point-line triangles via a common side. Cauchy–Schwarz at
each root replaces two arbitrary triangles at that root by two triangles sharing a side.
A four-point cap bounds all
pairs of tips with a common witness. The remaining estimates count diamonds according to
whether the sixth joining line is also a four-point line. -/
namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Both triangles share a side, and the two tips themselves span a four-point line. -/
def H1 : Prop :=
  ∀ c C : ℕ, 0 < c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      (5 ≤ T.card → (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (T : Set ℝ²)).ncard) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        let Δ := ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
          ¬ Collinear ℝ (s : Set ℝ²) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
        let V := T \ B
        let L (v x : ℝ²) := V.filter (fun y => {v,x,y} ∈ Δ)
        let E (v x : ℝ²) := ((L v x) ×ˢ (L v x)).filter (fun yz => Disjoint (W yz.1) (W yz.2))
        c^2 * (∑ v ∈ V, ∑ x ∈ V, ((E v x).filter (fun yz => line[ℝ,yz.1,yz.2] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card) ≤ T.card^4

/-- The tips span a line of smaller occupancy, so five of the six joining lines are rich. -/
def H2 : Prop :=
  ∀ c C : ℕ, 0 < c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      (5 ≤ T.card → (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (T : Set ℝ²)).ncard) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        let Δ := ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
          ¬ Collinear ℝ (s : Set ℝ²) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
        let V := T \ B
        let L (v x : ℝ²) := V.filter (fun y => {v,x,y} ∈ Δ)
        let E (v x : ℝ²) := ((L v x) ×ˢ (L v x)).filter (fun yz => Disjoint (W yz.1) (W yz.2))
        c^2 * (∑ v ∈ V, ∑ x ∈ V, ((E v x).filter (fun yz => ¬ (line[ℝ,yz.1,yz.2] ∈ linesWithPointsFor 4 (T : Set ℝ²)))).card) ≤ T.card^4

/-- Cover the triangles at a fixed vertex by the ordered pairs presenting them. -/
theorem root_le_sum_tips {α : Type*} [DecidableEq α] (V : Finset α) (Δ : Finset (Finset α))
    (hΔ : Δ ⊆ V.powersetCard 3) (v : α) :
    (Δ.filter (fun s => v ∈ s)).card ≤ ∑ x ∈ V, (V.filter (fun y => {v,x,y} ∈ Δ)).card := by
  classical
  let E := (V ×ˢ V).filter (fun p => {v,p.1,p.2} ∈ Δ)
  have cover : Δ.filter (fun s => v ∈ s) ⊆ E.image (fun p => {v,p.1,p.2}) := by
    intro s hs
    obtain ⟨ht,hv⟩ := mem_filter.mp hs
    obtain ⟨hsub,hthree⟩ := mem_powersetCard.mp (hΔ ht)
    have he : (s.erase v).card = 2 := by rw [card_erase_of_mem hv,hthree]
    obtain ⟨x,y,_,hp⟩ := card_eq_two.mp he
    have hs' : {v,x,y} = s := by rw [← hp, insert_erase hv]
    have hx : x ∈ V := hsub (by rw [← hs']; simp)
    have hy : y ∈ V := hsub (by rw [← hs']; simp)
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hs' ▸ ht⟩,hs'⟩
  calc _ ≤ (E.image (fun p => {v,p.1,p.2})).card := card_le_card cover
       _ ≤ E.card := card_image_le
       _ = ∑ x ∈ V, (E.filter (fun p => p.1 = x)).card :=
         card_eq_sum_card_fiberwise (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
       _ = _ := by
         apply sum_congr rfl
         intro x hx
         apply card_nbij' Prod.snd (fun y => (x,y))
         · rintro ⟨z,y⟩ h
           obtain ⟨hE,rfl⟩ := mem_filter.mp h
           obtain ⟨hz,ht⟩ := mem_filter.mp hE
           exact mem_filter.mpr ⟨(mem_product.mp hz).2,ht⟩
         · intro y hy
           obtain ⟨hy,ht⟩ := mem_filter.mp hy
           exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,ht⟩,rfl⟩
         · rintro ⟨z,y⟩ h
           have hzx : z=x := (mem_filter.mp h).2
           simp [hzx]
         · intro y _; rfl

/-- Count ordered pairs of tips on each spine. A pair failing the predicate is charged to
its two tips, independently of the spine. -/
theorem root_second_moment {α : Type*} [DecidableEq α] (V : Finset α) (Δ : Finset (Finset α))
    (hΔ : Δ ⊆ V.powersetCard 3) (P : α × α → Prop) [DecidablePred P] :
    let L (v x : α) := V.filter (fun y => {v,x,y} ∈ Δ)
    ∑ v ∈ V, (Δ.filter (fun s => v ∈ s)).card ^ 2 ≤
      V.card * ((∑ v ∈ V, ∑ x ∈ V, (((L v x) ×ˢ (L v x)).filter P).card) +
        V.card^2 * ((V ×ˢ V).filter (fun yz => ¬P yz)).card) := by
  classical
  intro L
  let bad := ((V ×ˢ V).filter (fun yz => ¬ P yz)).card
  let good (v x : α) := (((L v x) ×ˢ (L v x)).filter P).card
  have split (v x : α) : (L v x).card^2 ≤ good v x + bad := by
    rw [pow_two, ← card_product, ← card_filter_add_card_filter_not P]
    apply Nat.add_le_add_left
    apply card_le_card
    intro p hp
    obtain ⟨ht,hp'⟩ := mem_filter.mp hp
    obtain ⟨hy,hz⟩ := mem_product.mp ht
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hz).1⟩,hp'⟩
  calc _ ≤ ∑ v ∈ V, (∑ x ∈ V, (L v x).card)^2 :=
         sum_le_sum fun v _ => Nat.pow_le_pow_left (root_le_sum_tips V Δ hΔ v) 2
       _ ≤ ∑ v ∈ V, V.card * ∑ x ∈ V, (L v x).card^2 :=
         sum_le_sum fun v _ => sq_sum_le_card_mul_sum_sq
       _ ≤ ∑ v ∈ V, V.card * ∑ x ∈ V, (good v x + bad) :=
         sum_le_sum fun v _ => Nat.mul_le_mul_left _ (sum_le_sum fun x _ => split v x)
       _ = _ := by simp [← mul_sum, sum_add_distrib, good, bad, pow_two, Nat.mul_assoc]

/-- A line contains at most four points of a no-five-collinear set. This is the
four-point bound of @barislabs used in @Masselorc's reduction (PR 40754). -/
theorem line_cap (T : Finset ℝ²) (cap : NonCollinearFor 5 (T : Set ℝ²)) (a b : ℝ²) :
    (T.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4 := by
  classical
  by_contra! large
  obtain ⟨U,sub,five⟩ := exists_subset_card_eq (show 5 ≤ _ from large)
  apply cap (U : Set ℝ²) (coe_subset.mpr (sub.trans (filter_subset ..))) U.finite_toSet
    (by simpa using five)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b -ᵥ a,?_⟩
  intro p hp
  obtain ⟨u,hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp (sub hp)).2
  exact ⟨u,hu.symm⟩

/-- Charge an ordered pair of colliding tips to a witness of the first tip and a
second base point on a carrier of the second tip. -/
theorem collision_pairs (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²)
    (cap : NonCollinearFor 5 (T : Set ℝ²))
    (size : ∀ p ∈ T \ B, (W p).card = 4)
    (cover : ∀ q ∈ T \ B, ∀ a ∈ W q, ∃ b ∈ B, q ∈ line[ℝ,a,b]) :
    let V := T \ B
    ((V ×ˢ V).filter (fun yz => ¬ Disjoint (W yz.1) (W yz.2))).card ≤ V.card*(16*B.card) := by
  classical
  intro V
  let E := (V ×ˢ V).filter (fun yz => ¬ Disjoint (W yz.1) (W yz.2))
  let pencil (a : ℝ²) := B.biUnion (fun b => T.filter (fun q => q ∈ line[ℝ,a,b]))
  have hpencil (a : ℝ²) : (pencil a).card ≤ B.card*4 := by
    calc _ ≤ ∑ b ∈ B, (T.filter (fun q => q ∈ line[ℝ,a,b])).card := card_biUnion_le
         _ ≤ ∑ _ ∈ B, 4 := sum_le_sum fun b _ => line_cap T cap a b
         _ = _ := by simp
  change E.card ≤ _
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := V) (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)]
  calc _ ≤ ∑ _ ∈ V, 16*B.card := by
         apply sum_le_sum
         intro p hp
         have hproj : Set.InjOn Prod.snd (((E.filter (fun z => z.1=p)) : Finset _) : Set (ℝ² × ℝ²)) := by
           intro z hz w hw he
           exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) he
         rw [← card_image_of_injOn hproj]
         have sub : (E.filter (fun z => z.1=p)).image Prod.snd ⊆ (W p).biUnion pencil := by
           intro q hq
           obtain ⟨⟨v,q⟩,hz,rfl⟩ := mem_image.mp hq
           obtain ⟨he,hv⟩ := mem_filter.mp hz
           obtain ⟨hvv,hbad⟩ := mem_filter.mp he
           have hqV := (mem_product.mp hvv).2
           obtain ⟨a,ha,hqa⟩ := not_disjoint_iff.mp hbad
           obtain ⟨b,hb,hline⟩ := cover q hqV a hqa
           refine mem_biUnion.mpr ⟨a, ?_, mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨(mem_sdiff.mp hqV).1,hline⟩⟩⟩
           simpa only [← hv] using ha
         calc _ ≤ ((W p).biUnion pencil).card := card_le_card sub
              _ ≤ ∑ a ∈ W p, (pencil a).card := card_biUnion_le
              _ ≤ ∑ _ ∈ W p, B.card*4 := sum_le_sum fun a _ => hpencil a
              _ = _ := by simp [size p hp]; ring
       _ = _ := by simp

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1.H2 := by
  classical
  intro h1 h2 c C hc
  obtain ⟨K₁,N₁, hrich⟩ := h1 c C hc
  obtain ⟨K₂,N₂, hthin⟩ := h2 c C hc
  let m := 16*c^2
  refine ⟨max K₁ K₂,max (m^2*C+1) (max N₁ N₂),?_⟩
  intro T B hN hcap hmel hBT hsize hord W hW
  let V := T \ B
  let Δ := ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
          ¬ Collinear ℝ (s : Set ℝ²) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
  let P : ℝ² × ℝ² → Prop := fun yz => Disjoint (W yz.1) (W yz.2)
  let L (v x : ℝ²) := V.filter (fun y => {v,x,y} ∈ Δ)
  let G := ∑ v ∈ V, ∑ x ∈ V, (((L v x) ×ˢ (L v x)).filter P).card
  let B₂ := ((V ×ˢ V).filter (fun yz => ¬P yz)).card
  let M := ∑ v ∈ V, (Δ.filter (fun s => v ∈ s)).card^2
  let pages (v x : ℝ²) := ((L v x) ×ˢ (L v x)).filter P
  let rich := fun yz : ℝ² × ℝ² => line[ℝ,yz.1,yz.2] ∈ linesWithPointsFor 4 (T : Set ℝ²)
  let G₁ := ∑ v ∈ V, ∑ x ∈ V, ((pages v x).filter rich).card
  let G₂ := ∑ v ∈ V, ∑ x ∈ V, ((pages v x).filter (fun yz => ¬ rich yz)).card
  have ho₁ := (Nat.mul_le_mul_right T.card (le_max_left K₁ K₂)).trans_lt hord
  have ho₂ := (Nat.mul_le_mul_right T.card (le_max_right K₁ K₂)).trans_lt hord
  have hG₁ : c^2*G₁ ≤ T.card^4 := hrich T B (by omega) hcap hmel hBT hsize ho₁ W hW
  have hG₂ : c^2*G₂ ≤ T.card^4 := hthin T B (by omega) hcap hmel hBT hsize ho₂ W hW
  have eq : G₁+G₂ = G := by
    simp only [G₁,G₂,← sum_add_distrib,card_filter_add_card_filter_not]
    rfl
  have hG : c^2*G ≤ 2*T.card^4 := by
    rw [← eq,Nat.mul_add]; omega
  have pencil : B₂ ≤ V.card*(16*B.card) := by
    apply collision_pairs T B W hcap (fun p hp => (hW p hp).1)
    intro q hq a ha
    obtain ⟨u,hu,z,hz,i,hi,j,hj,eq,_,_,_,left,right⟩ := (hW q hq).2
    rw [eq] at ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨z,hz,left⟩
    · exact ⟨u,hu,by simpa only [Set.pair_comm a u] using left⟩
    · exact ⟨j,hj,right⟩
    · exact ⟨i,hi,by simpa only [Set.pair_comm a i] using right⟩
  have hV : V.card ≤ T.card := card_le_card sdiff_subset
  have large : m^2*C < T.card := by omega
  have small : m*B.card ≤ T.card := by
    by_contra! tooLarge
    have lower := Nat.pow_le_pow_left tooLarge.le 2
    have upper := Nat.mul_le_mul_left (m^2) hsize
    have strict := Nat.mul_lt_mul_of_pos_right large (by omega : 0 < T.card)
    nlinarith
  have hB : c^2*B₂ ≤ T.card^2 := by
    calc _ ≤ c^2*(V.card*(16*B.card)) := Nat.mul_le_mul_left _ pencil
         _ = V.card*(m*B.card) := by dsimp [m]; ring
         _ ≤ T.card*T.card := Nat.mul_le_mul hV small
         _ = _ := by ring
  have hΔ : Δ ⊆ V.powersetCard 3 := filter_subset _ _
  have hM : M ≤ V.card*(G + V.card^2*B₂) := root_second_moment V Δ hΔ P
  have hpos : 0 < T.card^5 := pow_pos (by omega) 5
  change c^2*M < 9*T.card^5
  calc c^2*M ≤ c^2*(V.card*(G + V.card^2*B₂)) := Nat.mul_le_mul_left _ hM
       _ ≤ c^2*(T.card*(G + T.card^2*B₂)) := by gcongr
       _ = T.card*(c^2*G + T.card^2*(c^2*B₂)) := by ring
       _ ≤ T.card*(2*T.card^4 + T.card^2*T.card^2) := by gcongr
       _ = 3*T.card^5 := by ring
       _ < _ := by omega

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1
