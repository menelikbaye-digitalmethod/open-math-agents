import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R3

-- Copied from the accepted proof of step Erdos101.erdos_101.R3.H2.R5.H2.R1.H2.R1.H1.

open EuclideanGeometry Finset
open scoped Classical
namespace OMA.FourBlockIntersections

abbrev Slots := (Fin 3 × Fin 4) × Fin 2
abbrev Vec (R : Type*) := R × R × R

private def sec {R : Type*} [CommRing R] (a b : Fin 2 → R) : Vec R :=
  (a 1 - b 1, b 0 - a 0, a 0 * b 1 - a 1 * b 0)

private def cross {R : Type*} [CommRing R] (u v : Vec R) : Vec R :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2,
    u.1 * v.2.1 - u.2.1 * v.1)

private def meet {R : Type*} [CommRing R] (x : Slots → R) (i : Fin 3) : Vec R :=
  let v (j : Fin 4) (k : Fin 2) := x ((i, j), k)
  cross (sec (v 0) (v 1)) (sec (v 2) (v 3))

private def det {R : Type*} [CommRing R] (u v w : Vec R) : R :=
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) -
  u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) +
  u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)

private def expression {R : Type*} [CommRing R] (x : Slots → R) : R :=
  det (meet x 0) (meet x 1) (meet x 2)



noncomputable def certificate : MvPolynomial Slots ℚ := expression MvPolynomial.X

theorem eval_certificate {R : Type*} [CommRing R] [Algebra ℚ R] (x : Slots → R) :
    MvPolynomial.aeval x certificate = expression x := by
  simp only [certificate, expression, det, meet, sec, cross, map_add, map_sub, map_mul, MvPolynomial.aeval_X]



theorem certificate_ne : certificate ≠ 0 := by
  let sample : Slots → ℚ := fun ⟨⟨i,j⟩,k⟩ =>
    match k.val, j.val, i.val with
    | 0, 0, 1 | 0, 1, 1 | 0, 3, _ => 1
    | 1, 1, _ | 1, 2, 2 | 1, 3, 2 => 1
    | _, _, _ => 0
  have ev : expression sample = -1 := by norm_num [expression, det, meet, cross, sec, sample]
  intro h
  simp [← eval_certificate, h] at ev

theorem certificate_degree : certificate.totalDegree = 8 := by
  let X := (MvPolynomial.X : Slots → MvPolynomial Slots ℚ)
  have hx (i : Fin 3) (j : Fin 4) (k : Fin 2) := MvPolynomial.isHomogeneous_X ℚ ((i,j),k)
  have hs (i : Fin 3) (a b : Fin 4) :
      let u := sec (fun k => X ((i,a),k)) (fun k => X ((i,b),k))
      u.1.IsHomogeneous 1 ∧ u.2.1.IsHomogeneous 1 ∧ u.2.2.IsHomogeneous 2 := by
    exact ⟨(hx i a 1).sub (hx i b 1), (hx i b 0).sub (hx i a 0),
      ((hx i a 0).mul (hx i b 1)).sub ((hx i a 1).mul (hx i b 0))⟩
  have hm (i : Fin 3) : (meet X i).1.IsHomogeneous 3 ∧
      (meet X i).2.1.IsHomogeneous 3 ∧ (meet X i).2.2.IsHomogeneous 2 := by
    obtain ⟨ha,hb,hc⟩ := hs i 0 1
    obtain ⟨hd,he,hf⟩ := hs i 2 3
    exact ⟨(hb.mul hf).sub (hc.mul he), (hc.mul hd).sub (ha.mul hf),
      (ha.mul he).sub (hb.mul hd)⟩
  obtain ⟨ax,ay,az⟩ := hm 0
  obtain ⟨bx,by',bz⟩ := hm 1
  obtain ⟨cx,cy,cz⟩ := hm 2
  have hh : certificate.IsHomogeneous 8 :=
    ((ax.mul ((by'.mul cz).sub (bz.mul cy))).sub
      (ay.mul ((bx.mul cz).sub (bz.mul cx)))).add (az.mul ((bx.mul cy).sub (by'.mul cx)))
  exact hh.totalDegree certificate_ne

private theorem on_sec {a b q : ℝ²} (h : q ∈ line[ℝ, a, b]) :
    let u := sec (fun k => a k) (fun k => b k)
    u.1 * q 0 + u.2.1 * q 1 + u.2.2 = 0 := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  simp only [sec, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem cross_eq (u v : Vec ℝ) (x y : ℝ)
    (hu : u.1*x + u.2.1*y + u.2.2 = 0)
    (hv : v.1*x + v.2.1*y + v.2.2 = 0) :
    cross u v = ((cross u v).2.2 * x, (cross u v).2.2 * y, (cross u v).2.2) := by
  apply Prod.ext
  · dsimp [cross]
    linear_combination u.2.1 * hv - v.2.1 * hu
  · apply Prod.ext
    · dsimp [cross]
      linear_combination v.1 * hu - u.1 * hv
    · rfl

def coordinates (s : Fin 3 → Fin 4 → ℝ²) (j : Slots) : ℝ :=
  s j.1.1 j.1.2 j.2



theorem certificate_vanishes (s : Fin 3 → Fin 4 → ℝ²) (q : Fin 3 → ℝ²)
    (a b : ℝ²) (hab : ∀ i, q i ∈ line[ℝ, a, b])
    (hq : ∀ i, q i ∈ line[ℝ, s i 0, s i 1] ∧ q i ∈ line[ℝ, s i 2, s i 3]) :
    MvPolynomial.aeval (coordinates s) certificate = 0 := by
  let z (i : Fin 3) := (meet (coordinates s) i).2.2
  have hm (i : Fin 3) : meet (coordinates s) i = (z i * q i 0, z i * q i 1, z i) :=
    cross_eq _ _ _ _ (on_sec (hq i).1) (on_sec (hq i).2)
  have line_det : det (q 0 0, q 0 1, (1 : ℝ)) (q 1 0, q 1 1, 1) (q 2 0, q 2 1, 1) = 0 := by
    obtain ⟨t0, ht0⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hab 0)
    obtain ⟨t1, ht1⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hab 1)
    obtain ⟨t2, ht2⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hab 2)
    rw [← ht0, ← ht1, ← ht2]
    simp only [det, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [eval_certificate, expression, hm 0, hm 1, hm 2]
  dsimp [det] at line_det ⊢
  linear_combination z 0 * z 1 * z 2 * line_det

end OMA.FourBlockIntersections

namespace OMA.FourBlockIntersections

private def generated (B : Finset ℝ²) (q : ℝ²) : Prop :=
  ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ q ∈ line[ℝ, a, b] ∧ q ∈ line[ℝ, c, d]



private noncomputable def exceptionalPoints (U B D : Finset ℝ²) : Finset ℝ² :=
  U.filter fun q => ∃ a ∈ B ∩ D, ∃ b ∈ B, a ≠ b ∧ q ∈ line[ℝ, a, b]

private theorem exceptional_card {U : Finset ℝ²} {P : Fin 4 → Finset ℝ²}
    (disjU : ∀ i, Disjoint U (P i))
    (cap : NonCollinearFor 5 ((U ∪ univ.biUnion P : Finset ℝ²) : Set ℝ²))
    (D : Finset ℝ²) (i : Fin 4) :
    (exceptionalPoints U (P i) D).card ≤ 2 * ((P i).card * ((P i) ∩ D).card) := by
  let pairs := (((P i) ∩ D) ×ˢ P i).filter (fun ab => ab.1 ≠ ab.2)
  let points (ab : ℝ² × ℝ²) := U.filter fun q => q ∈ line[ℝ, ab.1, ab.2]
  have sub : exceptionalPoints U (P i) D ⊆ pairs.biUnion points := by
    intro q hq
    obtain ⟨hqU,a,ha,b,hb,hne,hl⟩ := mem_filter.mp hq
    exact mem_biUnion.mpr ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hne⟩,
      mem_filter.mpr ⟨hqU,hl⟩⟩
  have hpair (ab) (h : ab ∈ pairs) : (points ab).card ≤ 2 := by
    obtain ⟨h,hne⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1.anchor_line_meets_U_le_two
      disjU cap i (mem_inter.mp ha).1 hb hne
  have hc := (card_le_card sub).trans (card_biUnion_le_card_mul pairs points 2 hpair)
  have hp : pairs.card ≤ ((P i) ∩ D).card * (P i).card := by
    simpa only [card_product] using (card_le_card (filter_subset _ (((P i) ∩ D) ×ˢ P i)))
  exact hc.trans ((Nat.mul_le_mul_right 2 hp).trans_eq (by ac_rfl))

private theorem clean_witness {U B D : Finset ℝ²} {q : ℝ²}
    (hqU : q ∈ U) (clean : q ∉ exceptionalPoints U B D) (gen : generated B q) :
    ∃ s : Fin 4 → ℝ², Function.Injective s ∧ (∀ j, s j ∈ B \ D) ∧
      q ∈ line[ℝ, s 0, s 1] ∧ q ∈ line[ℝ, s 2, s 3] := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hac,had,hbc,hbd,hcd,_,hq1,hq2⟩ := gen
  have keep {a b : ℝ²} (ha : a ∈ B) (hb : b ∈ B) (hne : a ≠ b) (hl : q ∈ line[ℝ, a, b]) :
      a ∈ B \ D ∧ b ∈ B \ D := by
    refine ⟨mem_sdiff.mpr ⟨ha, fun h => clean (mem_filter.mpr
      ⟨hqU,a,mem_inter.mpr ⟨ha,h⟩,b,hb,hne,hl⟩)⟩,
      mem_sdiff.mpr ⟨hb, fun h => clean (mem_filter.mpr
      ⟨hqU,b,mem_inter.mpr ⟨hb,h⟩,a,ha,hne.symm,?left⟩)⟩⟩
    rw [OMA.R_Erdos101_erdos_101_R3_H2_R5.line_comm b a]
    exact hl
  obtain ⟨ha',hb'⟩ := keep ha hb hab hq1
  obtain ⟨hc',hd'⟩ := keep hc hd hcd hq2
  let s : Fin 4 → ℝ² := fun j => match j.val with
    | 0 => a | 1 => b | 2 => c | _ => d
  refine ⟨s, ?_, ?_, hq1, hq2⟩
  · intro j k heq
    fin_cases j <;> fin_cases k <;> simp_all [s]
  · intro j
    fin_cases j <;> assumption



private theorem at_least_two {U D : Finset ℝ²} {P : Fin 4 → Finset ℝ²}
    (disjP : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (indep : AlgebraicIndependent ℚ
      (fun z : ↥((univ.biUnion P \ D) ×ˢ (univ : Finset (Fin 2))) => z.val.1 z.val.2))
    (q : Fin 4 → ℝ²) (a b : ℝ²) (lineQ : ∀ i, q i ∈ line[ℝ, a, b])
    (gen : ∀ i, q i ∈ U ∧ generated (P i) (q i)) :
    2 ≤ (univ.filter fun i => q i ∈ exceptionalPoints U (P i) D).card := by
  let clean := univ.filter (fun i => q i ∉ exceptionalPoints U (P i) D)
  have few : clean.card < 3 := by
    by_contra! h
    obtain ⟨E, hE, size⟩ := exists_subset_card_eq h
    let role := E.orderEmbOfFin size
    have ss (i : Fin 3) := clean_witness (gen (role i)).1
      (mem_filter.mp (hE (E.orderEmbOfFin_mem size i))).2 (gen (role i)).2
    choose s inj hs left right using ss
    have distinct : Function.Injective (fun u : Fin 3 × Fin 4 => s u.1 u.2) := by
      rintro ⟨i,j⟩ ⟨i',j'⟩ eq
      change s i j = s i' j' at eq
      have he : i = i' := by
        by_contra hh
        exact disjoint_left.mp (disjP _ _ (fun e => hh (role.injective e)))
          (mem_sdiff.mp (hs i j)).1 (eq ▸ (mem_sdiff.mp (hs i' j')).1)
      subst i'
      exact Prod.ext rfl (inj i eq)
    let T := (univ.biUnion P \ D) ×ˢ (univ : Finset (Fin 2))
    let emb (z : Slots) : ↥T :=
      ⟨(s z.1.1 z.1.2, z.2), mem_product.mpr ⟨mem_sdiff.mpr
        ⟨mem_biUnion.mpr ⟨_, mem_univ _, (mem_sdiff.mp (hs _ _)).1⟩,
          (mem_sdiff.mp (hs _ _)).2⟩, mem_univ _⟩⟩
    have hemb : Function.Injective emb := by
      intro x y e
      exact Prod.ext (distinct (congrArg (fun z : ↥T => z.val.1) e))
        (congrArg (fun z : ↥T => z.val.2) e)
    have ind : AlgebraicIndependent ℚ (coordinates s) := indep.comp emb hemb
    exact certificate_ne (ind.eq_zero_of_aeval_eq_zero _ (certificate_vanishes s
      (fun i => q (role i)) a b (fun i => lineQ _) (fun i => ⟨left i, right i⟩)))
  have split := card_filter_add_card_filter_not (s := (univ : Finset (Fin 4)))
    (fun i => q i ∈ exceptionalPoints U (P i) D)
  change (univ.filter fun i => q i ∈ exceptionalPoints U (P i) D).card + clean.card = _ at split
  simp only [card_univ, Fintype.card_fin] at split
  omega

end OMA.FourBlockIntersections

namespace OMA.FourBlockIntersections

theorem weighted_exception_count : OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R3.H1 := by
  intro U P disjP disjU cap A rich D indep
  let B := univ.biUnion fun i => exceptionalPoints U (P i) D
  let weight := ∑ i, (P i).card * ((P i) ∩ D).card
  have hBU : B ⊆ U := by
    intro q hq
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hq
    exact (mem_filter.mp hi).1
  have hB : B.card ≤ 2 * weight := by
    calc
      B.card ≤ ∑ i, (exceptionalPoints U (P i) D).card := card_biUnion_le
      _ ≤ ∑ i, 2 * ((P i).card * ((P i) ∩ D).card) :=
        sum_le_sum fun i _ => exceptional_card disjU cap D i
      _ = 2 * weight := (mul_sum ..).symm
  have lines (L) (hL : L ∈ A) : 2 ≤ (B.filter fun q => q ∈ L).card := by
    obtain ⟨hfour,q,hinj,hq⟩ := rich L hL
    obtain ⟨⟨a,_,b,_,_,hline⟩, _⟩ := hfour
    have onLine (i : Fin 4) : q i ∈ line[ℝ, a, b] := by
      rw [hline]
      exact (hq i).2.1
    let hit := univ.filter fun i => q i ∈ exceptionalPoints U (P i) D
    have two : 2 ≤ hit.card := at_least_two disjP indep q a b onLine
      (fun i => ⟨(hq i).1, (hq i).2.2⟩)
    calc
      2 ≤ hit.card := two
      _ = (hit.image q).card := (card_image_of_injective hit hinj).symm
      _ ≤ (B.filter fun r => r ∈ L).card := by
        apply card_le_card
        intro r hr
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ _, (mem_filter.mp hi).2⟩,
          (hq i).2.1⟩
  have lo : 2 * A.card ≤ ∑ L ∈ A, (B.filter fun q => q ∈ L).card := by
    calc
      2 * A.card = ∑ _ ∈ A, 2 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum lines
  have exchange : (∑ L ∈ A, (B.filter fun q => q ∈ L).card) =
      ∑ q ∈ B, (A.filter fun L => q ∈ L).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (L : AffineSubspace ℝ ℝ²) q => q ∈ L)
  have hi : 3 * (∑ q ∈ B, (A.filter fun L => q ∈ L).card) ≤ B.card * (U.card - 1) := by
    rw [mul_sum]
    calc
      (∑ q ∈ B, 3 * (A.filter fun L => q ∈ L).card) ≤ ∑ _ ∈ B, (U.card - 1) :=
        sum_le_sum fun q hq => OMA.R_Erdos101_erdos_101_R3_H2_R5.pencil_bound
          (fun L hL => (rich L hL).1) (hBU hq)
      _ = _ := by simp
  have h := (Nat.mul_le_mul_left 3 (lo.trans_eq exchange)).trans
    (hi.trans (Nat.mul_le_mul_right _ hB))
  have scaled : 2 * (3 * A.card) ≤ 2 * ((U.card - 1) * weight) := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  exact Nat.le_of_mul_le_mul_left scaled (by decide)

end OMA.FourBlockIntersections

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R3.H1 :=
  OMA.FourBlockIntersections.weighted_exception_count
