import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R3

/-! The bad-line charge and prescribed support coloring follow @bennybuoy (#81097). -/
open EuclideanGeometry
open scoped Classical Finset
namespace SupportColor
noncomputable section
theorem result : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R3.H2 := by
  classical
  intro T U A S D hA hS hD
  let meet p a := (U.filter fun q => a ∈ S q).image (fun q => line[ℝ,p,q])
  let bad := U.biUnion fun p => (S p).biUnion (meet p)
  have hb : bad.card ≤ 4*D*U.card := by
    rw [mul_comm _ U.card]
    apply Finset.card_biUnion_le_card_mul
    intro p hp
    exact (Finset.card_biUnion_le_card_mul _ _ D fun a _ => Finset.card_image_le.trans (hD a)).trans
      (Nat.mul_le_mul_right D (hS p hp))
  let G := A \ bad
  let B := U.biUnion S
  let Colors := Finset.univ (α := ↥B → Fin 4)
  let extend (f : ↥B → Fin 4) (a : ℝ²) := if h : a ∈ B then f ⟨a,h⟩ else 0
  let ok (f : ↥B → Fin 4) (L : AffineSubspace ℝ ℝ²) :=
    ∀ i, ∃ p ∈ U, p ∈ L ∧ ∀ a ∈ S p, extend f a = i
  have count L (hL : L ∈ G) : Colors.card ≤ 4^16 * (Colors.filter fun f => ok f L).card := by
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hL
    let P := U.filter fun p => p ∈ L
    let e : ↥P ≃ Fin 4 := Finset.equivFinOfCardEq (hA L ha).2
    let p (i : Fin 4) := (e.symm i).val
    have spec i : p i ∈ U ∧ p i ∈ L := Finset.mem_filter.mp (e.symm i).property
    have unique {i j} {a} (hi : a ∈ S (p i)) (hj : a ∈ S (p j)) : i = j := by
      by_contra h
      have hp : p i ≠ p j := fun he => h (e.symm.injective (Subtype.ext he))
      obtain ⟨⟨_,_,_,_,_,hspan⟩,_⟩ := (hA L ha).1
      have hl : line[ℝ,p i,p j] = L := by
        have hi := (spec i).2
        have hj := (spec j).2
        rw [← hspan] at hi hj ⊢
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hi hj hp
      apply hn
      exact Finset.mem_biUnion.mpr ⟨p i,(spec i).1,Finset.mem_biUnion.mpr ⟨a,hi,
        Finset.mem_image.mpr ⟨p j,Finset.mem_filter.mpr ⟨(spec j).1,hj⟩,hl⟩⟩⟩
    let M := Finset.univ.biUnion fun i => S (p i)
    have ms : M ⊆ B := by
      intro a ha
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_biUnion.mpr ⟨p i,(spec i).1,hi⟩
    have mc : M.card ≤ 16 := by
      simpa using (Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin 4)) (fun i => S (p i)) 4
        (fun i _ => hS _ (spec i).1))
    let color (a : ℝ²) := if h : ∃ i, a ∈ S (p i) then h.choose else (0 : Fin 4)
    let free := B \ M
    let lift (g : ↥free → Fin 4) (a : ↥B) := if h : a.val ∈ free then g ⟨a.val,h⟩ else color a
    have liftok g : ok (lift g) L := by
      intro i
      refine ⟨p i,(spec i).1,(spec i).2,?_⟩
      intro a ha
      have hm : a ∈ M := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩
      have hfree : a ∉ free := fun h => (Finset.mem_sdiff.mp h).2 hm
      have he : ∃ j, a ∈ S (p j) := ⟨i,ha⟩
      simpa [extend,ms hm,lift,hfree,color,he] using (unique he.choose_spec ha)
    have card := Finset.card_le_card_of_injOn (s := Finset.univ (α := ↥free → Fin 4))
      (t := Colors.filter fun f => ok f L) lift (fun g _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,liftok g⟩)
      (by
        intro g _ k _ he
        funext a
        have h := congrFun he ⟨a.val,(Finset.mem_sdiff.mp a.property).1⟩
        simpa [lift,a.property] using h)
    have hcard : 4^free.card ≤ (Colors.filter fun f => ok f L).card := by simpa using card
    have sum : B.card = M.card + free.card := by
      dsimp [free]
      rw [Finset.card_sdiff_of_subset ms]
      have := Finset.card_le_card ms
      omega
    change (Finset.univ (α := ↥B → Fin 4)).card ≤ _
    simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    rw [sum,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) mc) hcard
  have dbl := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Colors) (t := G) ok
  simp only [Finset.bipartiteAbove,Finset.bipartiteBelow] at dbl
  have hs := Finset.sum_le_sum count
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,← dbl,Finset.mul_sum] at hs
  obtain ⟨f,hf,h⟩ := Finset.exists_le_of_sum_le (s := Colors) (f := fun _ => G.card)
    (g := fun f => 4^16*(G.filter (ok f)).card) Finset.univ_nonempty (by simpa [mul_comm] using hs)
  refine ⟨extend f,G.filter (ok f),(Finset.filter_subset ..).trans Finset.sdiff_subset,?_,
    fun L hL => (Finset.mem_filter.mp hL).2⟩
  have hh := Finset.card_le_card_sdiff_add_card (s := A) (t := bad)
  change A.card ≤ G.card + bad.card at hh
  omega
end
end SupportColor
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R3.H2 := SupportColor.result
