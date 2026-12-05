import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R1

/-!
# Curve capture from a density of singular interpolation samples

We retain roots with disjoint seven-point neighborhoods in the three rich
pencils of the parent problem. Each root conflicts with at most thirty
others, giving a loss of 31. We then use the bivariate polynomial evaluation
space of dimension (d+2 choose 2). The geometric question asks for frequent
dependent tuples of that length; the sample-counting inequality converts
their frequency into a single polynomial with many zeros.

The geometric setup comes from the three-pencil reduction by @mattdorman
(#41675) and its refinements, including @weed1231's Melchior formulation
(#59532). Related unisolvent-anchor and common-kernel reductions are #48430
and #48393.
-/

namespace PencilPacking
open Finset
open scoped Classical

variable {α β : Type*}

/-- A sufficient condition for two points to compete for the same companion
is captured by a ball of at most 31 points in the ambient set. -/
theorem closed_ball (X : Finset α) (f : Fin 3 → α → β)
    (fiber : ∀ i p, p ∈ X → (X.filter (fun x => f i x = f i p)).card ≤ 3) :
    ∃ B : α → Finset α, (∀ p∈X, (B p).card ≤ 31) ∧
      ∀ p∈X, ∀ r∈X, ¬Disjoint ((fun p => X.filter (fun x => ∃ i, f i x = f i p)) p) ((fun p => X.filter (fun x => ∃ i, f i x = f i p)) r) → r ∈ B p := by
  classical
  let N (i : Fin 3) (p : α) := (X.filter (fun x => f i x = f i p)).erase p
  have nmem {i : Fin 3} {p x : α} : x ∈ N i p ↔ x ≠ p ∧ x ∈ X ∧ f i x = f i p := by
    simp [N]
  have cap (i : Fin 3) (p : α) (hp : p ∈ X) : (N i p).card ≤ 2 := by
    have e : p ∈ X.filter (fun x => f i x = f i p) := mem_filter.mpr ⟨hp,rfl⟩
    have a := card_erase_add_one e
    have b := fiber i p hp
    change ((X.filter (fun x => f i x = f i p)).erase p).card ≤ 2
    omega
  let second (i : Fin 3) (x : α) := (univ.erase i).biUnion (fun j => N j x)
  have secondCap (i : Fin 3) (x : α) (hx : x∈X) : (second i x).card ≤ 4 := calc
    _ ≤ ∑ j ∈ univ.erase i, (N j x).card := card_biUnion_le
    _ ≤ ∑ _j ∈ univ.erase i, 2 := sum_le_sum (fun j _ => cap j x hx)
    _ = 4 := by simp
  let arm (p : α) (i : Fin 3) := (N i p) ∪ (N i p).biUnion (second i)
  have armCap (p : α) (hp : p∈X) (i : Fin 3) : (arm p i).card ≤ 10 := by
    have a := cap i p hp
    have b : ((N i p).biUnion (second i)).card ≤ (N i p).card * 4 := calc
      _ ≤ ∑ x ∈ N i p, (second i x).card := card_biUnion_le
      _ ≤ ∑ _x ∈ N i p, 4 := sum_le_sum (fun x hx => secondCap i x (nmem.mp hx).2.1)
      _ = _ := by simp
    have c := card_union_le (N i p) ((N i p).biUnion (second i))
    change ((N i p) ∪ (N i p).biUnion (second i)).card ≤ 10
    omega
  let B (p : α) := insert p (univ.biUnion (arm p))
  refine ⟨B, ?_, ?_⟩
  · intro p hp
    have b : (univ.biUnion (arm p)).card ≤ 30 := calc
      _ ≤ ∑ i, (arm p i).card := card_biUnion_le
      _ ≤ ∑ _i : Fin 3, 10 := sum_le_sum (fun i _ => armCap p hp i)
      _ = 30 := by simp
    exact (card_insert_le p _).trans (by omega)
  · intro p hp r hr overlap
    by_cases same : r=p
    · exact same ▸ mem_insert_self ..
    obtain ⟨x,hxp,hxr⟩ := not_disjoint_iff.mp overlap
    obtain ⟨hx,i,hi⟩ := mem_filter.mp hxp
    obtain ⟨_,j,hj⟩ := mem_filter.mp hxr
    have direct (k : Fin 3) (h : f k r = f k p) : r∈B p :=
      mem_insert_of_mem (mem_biUnion.mpr ⟨k,mem_univ _,mem_union_left _ (nmem.mpr ⟨same,hr,h⟩)⟩)
    by_cases xp : x=p
    · exact direct j (hj.symm.trans (congrArg (f j) xp))
    by_cases xr : x=r
    · exact direct i ((congrArg (f i) xr.symm).trans hi)
    by_cases ji : j=i
    · subst j
      exact direct i (hj.symm.trans hi)
    have xmem : x∈N i p := nmem.mpr ⟨xp,hx,hi⟩
    have rmem : r∈N j x := nmem.mpr ⟨Ne.symm xr,hr,hj.symm⟩
    have rs : r∈second i x := mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ji,mem_univ _⟩,rmem⟩
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _
      (mem_biUnion.mpr ⟨x,xmem,rs⟩)⟩)

/-- At least one point out of every 31 can retain its entire three-part
neighborhood disjoint from every other selected neighborhood. -/
theorem disjoint_patches {X W : Finset α} (sub : W ⊆ X) (f : Fin 3 → α → β)
    (fiber : ∀ i p, p ∈ X → (X.filter (fun x => f i x = f i p)).card ≤ 3) :
    ∃ U ⊆ W, (U : Set α).PairwiseDisjoint ((fun p => X.filter (fun x => ∃ i, f i x = f i p))) ∧ W.card ≤ 31*U.card := by
  classical
  obtain ⟨B,size,neighbor⟩ := closed_ball X f fiber
  let candidates : Finset (Finset α) := W.powerset.filter (fun U : Finset α => (U : Set α).PairwiseDisjoint ((fun p => X.filter (fun x => ∃ i, f i x = f i p))))
  have nonempty : candidates.Nonempty := ⟨∅,by simp [candidates]⟩
  obtain ⟨U,hU,best⟩ := exists_max_image candidates card nonempty
  obtain ⟨uSub,dis⟩ := mem_filter.mp hU
  have uw : U⊆W := mem_powerset.mp uSub
  refine ⟨U, uw, dis, ?_⟩
  have cover : W ⊆ U.biUnion B := by
    intro p hp
    by_contra fail
    have sep (r : α) (hr : r∈U) : Disjoint ((fun p => X.filter (fun x => ∃ i, f i x = f i p)) r) ((fun p => X.filter (fun x => ∃ i, f i x = f i p)) p) := by
      by_contra bad
      exact fail (mem_biUnion.mpr ⟨r,hr,neighbor r (sub (uw hr)) p (sub hp) bad⟩)
    have pp : p ∈ (fun p => X.filter (fun x => ∃ i, f i x = f i p)) p := mem_filter.mpr ⟨sub hp,0,rfl⟩
    have out : p ∉ U := fun h => (disjoint_left.mp (sep p h)) pp pp
    have enlarged : (insert p U : Finset α) ∈ candidates := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp uw),?_⟩
      rw [coe_insert, Set.pairwiseDisjoint_insert]
      exact ⟨dis, fun r hr _ => (sep r hr).symm⟩
    have noGrow := best (insert p U) enlarged
    rw [card_insert_of_notMem out] at noGrow
    omega
  calc
    W.card ≤ (U.biUnion B).card := card_le_card cover
    _ ≤ ∑ p∈U,(B p).card := card_biUnion_le
    _ ≤ ∑ _p∈U,31 := sum_le_sum (fun p hp => size p (sub (uw hp)))
    _ = 31 * U.card := by simp [Nat.mul_comm]

end PencilPacking

namespace PencilPacking
open EuclideanGeometry Finset
open scoped Classical

private theorem line_cap {S : Finset ℝ²} (cap : NonCollinearFor 5 (S : Set ℝ²)) (u v : ℝ²) :
    (S.filter (fun x => x∈line[ℝ,u,v])).card ≤ 4 := by
  classical
  by_contra! large
  obtain ⟨T,sub,size⟩ := Finset.exists_subset_card_eq (show 5 ≤ (S.filter (fun x => x∈line[ℝ,u,v])).card by omega)
  have inside : (T : Set ℝ²) ⊆ (line[ℝ,u,v] : Set ℝ²) :=
    fun _ hx => (mem_filter.mp (sub hx)).2
  have col : Collinear ℝ (line[ℝ,u,v] : Set ℝ²) := by
    rw [collinear_iff_rank_le_one, ← AffineSubspace.direction_eq_vectorSpan, direction_affineSpan]
    exact collinear_pair ℝ u v
  exact cap T (coe_subset.mpr (sub.trans (filter_subset ..))) T.finite_toSet
    (by simpa only [Set.ncard_coe_finset] using size) (col.subset inside)

private theorem ray_eq {p r c : ℝ²} (rc : r≠c) :
    line[ℝ,c,r]=line[ℝ,c,p] ↔ r∈line[ℝ,c,p] := by
  refine ⟨fun h => h ▸ right_mem_affineSpan_pair ℝ c r,fun h => ?_⟩
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ c p) h rc.symm

theorem patch_eq_focal (S : Finset ℝ²) (q : Fin 3 → ℝ²) :
    (fun p : ℝ² => (S.filter (fun x => ∀ i, x ≠ q i)).filter (fun x => ∃ i : Fin 3, line[ℝ,q i,x]=line[ℝ,q i,p])) = (fun p : ℝ² => (S.filter (fun x => ∀ i, x ≠ q i)).filter (fun x => ∃ i, x ∈ line[ℝ,q i,p])) := by
  funext p
  ext r
  simp only [mem_filter]
  refine and_congr_right (fun hr => ?_)
  have neq := hr.2
  exact exists_congr (fun i => ray_eq (neq i))

/-- After retaining at least one in 31 witnesses, even non-witness points of
the three selected lines are disjoint between the retained witnesses. -/
theorem planar_disjoint {S W : Finset ℝ²} (q : Fin 3 → ℝ²)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (centers : ∀i, q i ∈ S)
    (sub : W⊆(S.filter (fun x => ∀ i, x ≠ q i))) :
    ∃ U ⊆ W, (U : Set ℝ²).PairwiseDisjoint ((fun p : ℝ² => (S.filter (fun x => ∀ i, x ≠ q i)).filter (fun x => ∃ i, x ∈ line[ℝ,q i,p]))) ∧ W.card≤31*U.card := by
  classical
  let X := (S.filter (fun x => ∀ i, x ≠ q i))
  let f (i : Fin 3) (p : ℝ²) := line[ℝ,q i,p]
  have fiber (i : Fin 3) (p : ℝ²) (_ : p∈X) : (X.filter (fun x => f i x = f i p)).card≤3 := by
    let T := X.filter (fun x => f i x = f i p)
    have out : q i ∉ T := by
      intro mem
      exact (mem_filter.mp (mem_filter.mp mem).1).2 i rfl
    have included : insert (q i) T ⊆ S.filter (fun x => x∈line[ℝ,q i,p]) := by
      apply insert_subset
      · exact mem_filter.mpr ⟨centers i,left_mem_affineSpan_pair ..⟩
      · intro x hx
        obtain ⟨mem,eq⟩ := mem_filter.mp hx
        obtain ⟨xm,xc⟩ := mem_filter.mp mem
        exact mem_filter.mpr ⟨xm,(ray_eq (xc i)).mp eq⟩
    have count := (card_le_card included).trans (line_cap cap _ _)
    rw [card_insert_of_notMem out] at count
    change T.card ≤ 3
    omega
  obtain ⟨U,us,pairwise,bound⟩ := disjoint_patches sub f fiber
  exact ⟨U,us,patch_eq_focal S q ▸ pairwise,bound⟩

/-- Every individual rich, nondegenerate three-pencil patch consists of
the witness and two additional points on each of its three focal lines. -/
theorem patch_card_seven {S : Finset ℝ²} (q : Fin 3 → ℝ²) {p : ℝ²}
    (centers : ∀i, q i∈S) (pm : p∈(S.filter (fun x => ∀ i, x ≠ q i)))
    (rich : ∀i, line[ℝ,q i,p]∈linesWithPointsFor 4 (S:Set ℝ²))
    (noOther : ∀i j, i≠j → q j∉line[ℝ,q i,p])
    (distinct : Function.Injective (fun i => line[ℝ,q i,p])) :
    ((fun p : ℝ² => (S.filter (fun x => ∀ i, x ≠ q i)).filter (fun x => ∃ i, x ∈ line[ℝ,q i,p])) p).card=7 := by
  classical
  let X := (S.filter (fun x => ∀ i, x ≠ q i))
  let R (i : Fin 3) := X.filter (fun r => r∈line[ℝ,q i,p])
  let C (i : Fin 3) := (R i).erase p
  have rp (i : Fin 3) : p∈R i := mem_filter.mpr ⟨pm,right_mem_affineSpan_pair ..⟩
  have cSize (i : Fin 3) : (C i).card = 2 := by
    let L := line[ℝ,q i,p]
    let T := S.filter (fun r => r∈L)
    have trace : T.card=4 := by
      have eq : ((L : Set ℝ²) ∩ (S:Set ℝ²)) = (T : Set ℝ²) := by
        ext r
        simp [T,and_comm]
      have h := (rich i).2
      change ((L : Set ℝ²) ∩ (S:Set ℝ²)).ncard = 4 at h
      simpa only [eq,Set.ncard_coe_finset] using h
    have centerMem : q i∈T := mem_filter.mpr ⟨centers i,left_mem_affineSpan_pair ..⟩
    have rim : R i=T.erase (q i) := by
      ext r
      constructor
      · intro hr
        obtain ⟨rx,on⟩ := mem_filter.mp hr
        obtain ⟨rs,ne⟩ := mem_filter.mp rx
        exact mem_erase.mpr ⟨ne i,mem_filter.mpr ⟨rs,on⟩⟩
      · intro hr
        obtain ⟨ne,t⟩ := mem_erase.mp hr
        obtain ⟨rs,on⟩ := mem_filter.mp t
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨rs,?_⟩,on⟩
        intro j eq
        by_cases same : i=j
        · exact ne (same ▸ eq)
        · exact noOther i j same (eq ▸ on)
    have c := card_erase_add_one centerMem
    have d := card_erase_add_one (rp i)
    rw [←rim,trace] at c
    change ((R i).erase p).card=2
    omega
  have sep : (↑(univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint C := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro r hr hs
    obtain ⟨diff,ri⟩ := mem_erase.mp hr
    have rj := (mem_erase.mp hs).2
    have eqi := affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ (q i) p)
      (mem_filter.mp ri).2 diff.symm
    have eqj := affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ (q j) p)
      (mem_filter.mp rj).2 diff.symm
    exact ne (distinct (eqi.symm.trans eqj))
  have patchId : (fun p : ℝ² => (S.filter (fun x => ∀ i, x ≠ q i)).filter (fun x => ∃ i, x ∈ line[ℝ,q i,p])) p = insert p (univ.biUnion C) := by
    ext x
    constructor
    · intro h
      obtain ⟨xm,i,xi⟩ := mem_filter.mp h
      by_cases eq : x=p
      · exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,mem_erase.mpr ⟨eq,mem_filter.mpr ⟨xm,xi⟩⟩⟩)
    · intro h
      rcases mem_insert.mp h with rfl | h
      · exact mem_filter.mpr ⟨pm,0,right_mem_affineSpan_pair ..⟩
      · obtain ⟨i,_,ci⟩ := mem_biUnion.mp h
        obtain ⟨xm,xi⟩ := mem_filter.mp (mem_erase.mp ci).2
        exact mem_filter.mpr ⟨xm,i,xi⟩
  have out : p∉univ.biUnion C := by
    intro m
    obtain ⟨i,_,h⟩ := mem_biUnion.mp m
    exact (mem_erase.mp h).1 rfl
  rw [patchId,card_insert_of_notMem out,card_biUnion sep]
  simp [cSize]

end PencilPacking

namespace PencilPacking
open EuclideanGeometry Finset
open scoped Classical

theorem registered_patches {S W : Finset ℝ²} {q1 q2 q3 : ℝ²}
    (sw : W⊆S) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (c1 : q1∈S) (c2 : q2∈S) (c3 : q3∈S)
    (triangle : ¬Collinear ℝ ({q1,q2,q3} : Set ℝ²))
    (incident : ∀p∈W, p∉line[ℝ,q1,q2] ∧ p∉line[ℝ,q2,q3] ∧ p∉line[ℝ,q3,q1] ∧
      line[ℝ,q1,p]∈linesWithPointsFor 4 (S:Set ℝ²) ∧
      line[ℝ,q2,p]∈linesWithPointsFor 4 (S:Set ℝ²) ∧
      line[ℝ,q3,p]∈linesWithPointsFor 4 (S:Set ℝ²)) :
    let q := ![q1,q2,q3]
    let X := S.filter (fun x => ∀i, x≠q i)
    let P := fun p => X.filter (fun x => ∃ i, line[ℝ,q i,x]=line[ℝ,q i,p])
    ∃ U⊆W, W.card≤31*U.card ∧ (U:Set ℝ²).PairwiseDisjoint P ∧
      (∀p∈U, (P p).card=7) ∧ ∀i : Fin 3, (U:Set ℝ²).InjOn (fun p => line[ℝ,q i,p]) := by
  classical
  let q := ![q1,q2,q3]
  let X := (S.filter (fun x => ∀ i, x ≠ q i))
  let f (i : Fin 3) (p : ℝ²) := line[ℝ,q i,p]
  let P := (fun p => X.filter (fun x => ∃ i, f i x = f i p))
  change ∃ U⊆W, W.card≤31*U.card ∧ (U:Set ℝ²).PairwiseDisjoint P ∧
      (∀p∈U, (P p).card=7) ∧ ∀i, (U:Set ℝ²).InjOn (f i)
  have cs (i : Fin 3) : q i∈S := by fin_cases i <;> first | exact c1 | exact c2 | exact c3
  have c12 := ne₁₂_of_not_collinear triangle
  have c13 := ne₁₃_of_not_collinear triangle
  have c23 := ne₂₃_of_not_collinear triangle
  have ci : Function.Injective q := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [q]
  have off {p : ℝ²} (hp:p∈W) (i j : Fin 3) (ne:i≠j) : p ∉ line[ℝ,q i,q j] := by
    obtain ⟨h1,h2,h3,_⟩ := incident p hp
    have h1' : p∉line[ℝ,q2,q1] := by rwa [Set.pair_comm]
    have h2' : p∉line[ℝ,q3,q2] := by rwa [Set.pair_comm]
    have h3' : p∉line[ℝ,q1,q3] := by rwa [Set.pair_comm]
    fin_cases i <;> fin_cases j <;> first
    | exact (ne rfl).elim
    | exact h1
    | exact h2
    | exact h3
    | exact h1'
    | exact h2'
    | exact h3'
  have away (p : ℝ²) (hp : p∈W) (i : Fin 3) : p≠q i := by
    have side {j : Fin 3} (ne : i≠j) (e : p=q i) : False :=
      off hp i j ne (e ▸ left_mem_affineSpan_pair ℝ (q i) (q j))
    fin_cases i
    · exact side (j:=1) (by decide)
    · exact side (j:=2) (by decide)
    · exact side (j:=0) (by decide)
  have sub : W⊆X := fun _ h => mem_filter.mpr ⟨sw h,away _ h⟩
  have others {p : ℝ²} (hp : p∈W) (i j : Fin 3) (ne : i≠j) : q j∉f i p := by
    intro on
    have eq := affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ (q i) p)
      on (fun h => ne (ci h))
    exact off hp i j ne (eq ▸ right_mem_affineSpan_pair ..)
  have rich {p : ℝ²} (hp : p∈W) (i : Fin 3) : f i p∈linesWithPointsFor 4 (S:Set ℝ²) := by
    obtain ⟨_,_,_,r1,r2,r3⟩ := incident p hp
    fin_cases i <;> first | exact r1 | exact r2 | exact r3
  have rays {p : ℝ²} (hp:p∈W) : Function.Injective (fun i => f i p) := by
    intro i j eq
    by_contra ne
    apply others hp i j ne
    change f i p = f j p at eq
    rw [eq]
    exact left_mem_affineSpan_pair ..
  obtain ⟨U,uw,sep,count⟩ := planar_disjoint q cap cs sub
  have equation : P=(fun p : ℝ² => (S.filter (fun x => ∀ i, x ≠ q i)).filter (fun x => ∃ i, x ∈ line[ℝ,q i,p])) := patch_eq_focal S q
  rw [←equation] at sep
  refine ⟨U,uw,count,sep,fun p hp => ?_,?_⟩
  · rw [equation]
    exact patch_card_seven q cs (sub (uw hp)) (rich (uw hp)) (others (uw hp)) (rays (uw hp))
  · intro i p hp r hr eq
    by_contra ne
    have spec (p : ℝ²) (hp:p∈U) : p∈P p := mem_filter.mpr ⟨sub (uw hp),0,rfl⟩
    apply (disjoint_left.mp (sep hp hr ne)) (spec p hp)
    exact mem_filter.mpr ⟨sub (uw hp),i,eq⟩

end PencilPacking

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R1_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- On any finite planar set, if a positive fraction of ordered samples of full
Veronese dimension have dependent evaluation rows, one bounded-degree polynomial
vanishes on a controlled fraction of the whole set. -/
def H1 : Prop :=
  ∀ (d : ℕ) (U : Finset ℝ²) (δ : ℝ), 0 < δ → U.Nonempty →
    let m := (d+2).choose 2
    let V := restrictTotalDegree (Fin 2) ℝ d
    let row (p : ℝ²) : V →ₗ[ℝ] ℝ :=
      (aeval (R := ℝ) (fun i => p i)).toLinearMap.comp V.subtype
    δ*(U.card:ℝ)^m ≤ ((univ.filter (fun t : Fin m → U =>
      ¬ LinearIndependent ℝ (fun j => row (t j).val))).card:ℝ) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      δ*(U.card:ℝ)/m ≤ ((U.filter (fun p => eval (fun i => p i) F = 0)).card:ℝ)

/-- In a dense system of disjoint pencil neighborhoods, a positive fraction
of full-dimensional samples must fail the polynomial interpolation test. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (S U : Finset ℝ²) (q : Fin 3 → ℝ²), N ≤ S.card → U ⊆ S →
    NonCollinearFor 5 (S:Set ℝ²) → η*S.card ≤ U.card →
    (5 ≤ S.card → (linesWithPointsFor 4 (S:Set ℝ²)).ncard ≤
      (linesWithPointsFor 2 (S:Set ℝ²)).ncard) →
    (∀ i, q i ∈ S) → ¬ Collinear ℝ ({q 0,q 1,q 2}:Set ℝ²) →
    let a (i : Fin 3) (p : ℝ²) := line[ℝ,q i,p]
    let rich := linesWithPointsFor 4 (S:Set ℝ²)
    (∀ p ∈ U, ∀ i, p 0 ≠ q i 0 ∧ a i p ∈ rich) →
    (∀ p ∈ U, p ∉ a 0 (q 1) ∧ p ∉ a 1 (q 2) ∧ p ∉ a 2 (q 0)) →
    (∀ p ∈ U, ∃ A : Finset (AffineSubspace ℝ ℝ²), η*S.card ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ rich) →
    let X := S.filter fun x => ∀ i, x ≠ q i
    let patch (p : ℝ²) := X.filter fun x => ∃ i, a i x = a i p
    (U:Set ℝ²).PairwiseDisjoint patch → (∀ p ∈ U, (patch p).card=7) →
    let m := (d+2).choose 2
    let V := restrictTotalDegree (Fin 2) ℝ d
    let row (p : ℝ²) : V →ₗ[ℝ] ℝ :=
      (aeval (R := ℝ) (fun i => p i)).toLinearMap.comp V.subtype
    δ*(U.card:ℝ)^m ≤ ((univ.filter (fun t : Fin m → U =>
      ¬ LinearIndependent ℝ (fun j => row (t j).val))).card:ℝ)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R1.H2 := by
  intro inverse geometry _ _ η ηpos
  let θ := η/31
  have θpos : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨d,δ,δpos,N,many⟩ := geometry θ θpos
  let m := (d+2).choose 2
  have mpos : 0 < (m:ℝ) := by
    exact_mod_cast Nat.choose_pos (show 2 ≤ d+2 by omega)
  refine ⟨d,δ*θ/m,by positivity,max N 1,?_⟩
  intro S W sz WS nc ordinary density q₀ q₁ q₂ a₀ a₁ a₂ tri vertical rays stars
  dsimp only
  intro _ _ _ _ _ _ _ _ _
  let q : Fin 3 → ℝ² := ![q₀,q₁,q₂]
  have member (i : Fin 3) : q i ∈ S := by fin_cases i <;> first | exact a₀ | exact a₁ | exact a₂
  have rich (p : ℝ²) (hp : p ∈ W) (i : Fin 3) :
      line[ℝ,q i,p] ∈ linesWithPointsFor 4 (S:Set ℝ²) := by
    obtain ⟨_,_,_,h₀,h₁,h₂⟩ := rays p hp
    fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂
  have off (p : ℝ²) (hp : p∈W) : p∉line[ℝ,q 0,q 1] ∧
      p∉line[ℝ,q 1,q 2] ∧ p∉line[ℝ,q 2,q 0] := by
    obtain ⟨a,b,c,_⟩ := rays p hp
    exact ⟨a,b,c⟩
  obtain ⟨U,sub,sparse,dis,seven,_⟩ := PencilPacking.registered_patches WS nc a₀ a₁ a₂ tri rays
  have count : (W.card:ℝ) ≤ 31*U.card := by exact_mod_cast sparse
  have denseU : θ*S.card ≤ U.card := by dsimp [θ]; linarith
  have small : θ*S.card ≤ η*S.card := by dsimp [θ]; nlinarith [mul_nonneg ηpos.le (Nat.cast_nonneg S.card : 0 ≤ (S.card:ℝ))]
  have hit := many S U q ((le_max_left _ _).trans sz) (sub.trans WS) nc denseU ordinary member tri
    (fun p hp i => ⟨by
      obtain ⟨va,vb,vc⟩ := vertical p (sub hp)
      fin_cases i <;> first | exact va | exact vb | exact vc,rich p (sub hp) i⟩)
    (fun p hp => off p (sub hp))
    (fun p hp => by obtain ⟨A,cA,hA⟩ := stars p (sub hp); exact ⟨A,small.trans cA,hA⟩)
    dis seven
  have Spos : 0 < (S.card:ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have Upos : 0 < U.card := by exact_mod_cast (mul_pos θpos Spos).trans_le denseU
  obtain ⟨F,nz,deg,cap⟩ := inverse d U δ δpos (card_pos.mp Upos) hit
  have widen : (U.filter (fun p => eval (fun i => p i) F = 0)).card ≤
      (W.filter (fun p => eval (fun i => p i) F = 0)).card :=
    card_le_card (filter_subset_filter _ sub)
  refine ⟨F,nz,deg,?_⟩
  calc
    δ*θ/m * S.card = δ*(θ*S.card)/m := by ring
    _ ≤ δ*(U.card:ℝ)/m := by gcongr
    _ ≤ _ := cap.trans (by exact_mod_cast widen)

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R1_H2_R1
