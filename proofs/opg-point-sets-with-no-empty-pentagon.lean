import OMAStatements.S_opg_point_sets_with_no_empty_pentagon

/- The no-hole/clique construction is due to Cibulka, Kynčl, and Valtr (SoCG 2013).
   Their construction is realized here with an explicit parabolic cap and a lattice box. -/

namespace PentagonObstruction

open Set Finset
open scoped BigOperators

abbrev Point := ℝ × ℝ

def intPoint (v : ℤ × ℤ) : Point := (v.1, v.2)

def lattice : Set Point := Set.range intPoint

private def parity (x : ℤ) : Fin 2 := ⟨(x % 2).toNat, by omega⟩

private lemma parity_sum (x y : ℤ) (h : parity x = parity y) :
    (2:ℤ) * ((x + y) / 2) = x + y := by
  have hh := congrArg Fin.val h
  change (x % 2).toNat = (y % 2).toNat at hh
  omega

private lemma integralMidpoint (v w : ℤ × ℤ)
    (h : (parity v.1, parity v.2) = (parity w.1, parity w.2)) :
    midpoint ℝ (intPoint v) (intPoint w) ∈ lattice := by
  refine ⟨((v.1+w.1)/2,(v.2+w.2)/2), ?_⟩
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have h1' := congrArg (fun x : ℤ => (x : ℝ)) (parity_sum _ _ h1)
  have h2' := congrArg (fun x : ℤ => (x : ℝ)) (parity_sum _ _ h2)
  push_cast at h1' h2'
  apply Prod.ext
  · simp only [intPoint, midpoint_eq_smul_add, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    norm_num [invOf_eq_inv]
    linarith
  · simp only [intPoint, midpoint_eq_smul_add, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    norm_num [invOf_eq_inv]
    linarith

private lemma midpoint_distinct (a b : Point) (h : a ≠ b) : midpoint ℝ a b ≠ a := by
  intro he
  apply h
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  simp [midpoint_eq_smul_add] at h1 h2
  exact Prod.ext (by linarith) (by linarith)

theorem lattice_extra_point (Q : Finset Point) (hQ : Q.card = 5)
    (hli : ↑Q ⊆ lattice) (he : ∀ q ∈ Q, q ∉ convexHull ℝ (↑(Q.erase q) : Set Point)) :
    ∃ p ∈ lattice, p ∈ convexHull ℝ (↑Q : Set Point) ∧ p ∉ Q := by
  classical
  have hz (q : Q) := hli (show (q : Point) ∈ (↑Q : Set Point) from q.property)
  choose v hv using hz
  let f (q : Q) : Fin 2 × Fin 2 := (parity (v q).1, parity (v q).2)
  have hn : ¬ Function.Injective f := by
    intro hf
    have cc := Fintype.card_le_of_injective _ hf
    simpa [hQ] using cc
  obtain ⟨a,b,hab,hnab⟩ := Function.not_injective_iff.mp hn
  have hneq : (a : Point) ≠ (b : Point) := fun e => hnab (Subtype.ext e)
  let p := midpoint ℝ (a : Point) (b : Point)
  have hpz : p ∈ lattice := by
    have hh := integralMidpoint (v a) (v b) hab
    simpa only [hv] using hh
  have hpa : p ≠ a := midpoint_distinct _ _ hneq
  have hpb : p ≠ b := by
    rw [show p = midpoint ℝ (b : Point) (a : Point) from midpoint_comm _ _]
    exact midpoint_distinct _ _ (Ne.symm hneq)
  refine ⟨p,hpz,(convex_convexHull _ _).midpoint_mem
    (subset_convexHull ℝ _ a.property) (subset_convexHull ℝ _ b.property),?_⟩
  intro hp
  apply he p hp
  exact (convex_convexHull _ _).midpoint_mem
    (subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨Ne.symm hpa,a.property⟩))
    (subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨Ne.symm hpb,b.property⟩))


abbrev Pt := ℝ × ℝ

private def tangent (K x : ℝ) (v : Pt) : ℝ := v.2 - 2*K*x*v.1 + K*x^2

def cap (K : ℝ) : Set Pt := {v | K*v.1^2 ≤ v.2}

def core (Q : Finset Pt) : Set Pt := {p | ∀ q ∈ Q, p ∈ convexHull ℝ (↑(Q.erase q) : Set Pt)}

private lemma cap_tangent (K x : ℝ) (hK : 0 ≤ K) {v : Pt} (hv : v ∈ cap K) :
    0 ≤ tangent K x v := by
  change K * v.1^2 ≤ v.2 at hv
  unfold tangent
  nlinarith [mul_nonneg hK (sq_nonneg (v.1-x))]

private lemma half_convex (K x : ℝ) : Convex ℝ {v : Pt | 0 ≤ tangent K x v} := by
  intro v hv w hw a b ha hb hab
  change 0 ≤ tangent K x v at hv
  change 0 ≤ tangent K x w at hw
  change 0 ≤ tangent K x (a • v + b • w)
  have he : tangent K x (a • v + b • w) = a * tangent K x v + b * tangent K x w := by
    simp [tangent, smul_eq_mul]
    linear_combination -(K*x^2) * hab
  rw [he]
  positivity

private lemma openhalf_convex (K x : ℝ) : Convex ℝ {v : Pt | tangent K x v < 0} := by
  intro v hv w hw a b ha hb hab
  change tangent K x v < 0 at hv
  change tangent K x w < 0 at hw
  change tangent K x (a • v + b • w) < 0
  have he : tangent K x (a • v + b • w) = a * tangent K x v + b * tangent K x w := by
    simp [tangent, smul_eq_mul]
    linear_combination -(K*x^2) * hab
  rw [he]
  rcases ha.eq_or_lt with h | h
  · have hb' : 0 < b := by linarith
    have := mul_neg_of_pos_of_neg hb' hw
    simpa [← h] using this
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h hv) (mul_nonpos_of_nonneg_of_nonpos hb hw.le)

theorem core_subset_cap (K : ℝ) (hK : 0 ≤ K) (Q : Finset Pt) (hne : Q.Nonempty)
    (hcross : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → p ∉ cap K → q ∉ cap K →
      ∃ z ∈ segment ℝ p q, z ∈ cap K) : core Q ⊆ cap K := by
  classical
  intro p hp
  by_contra ho
  let x := p.1
  have hpneg : tangent K x p < 0 := by
    change ¬ K*p.1^2 ≤ p.2 at ho
    unfold tangent x
    nlinarith
  have hpair (q r : Pt) (hq : q ∈ Q) (hr : r ∈ Q)
      (hqneg : tangent K x q < 0) (hrneg : tangent K x r < 0) : q = r := by
    by_contra hqr
    have hq' : q ∉ cap K := fun hm => (not_le_of_gt hqneg) (cap_tangent K x hK hm)
    have hr' : r ∉ cap K := fun hm => (not_le_of_gt hrneg) (cap_tangent K x hK hm)
    obtain ⟨z,hz,hzc⟩ := hcross q hq r hr hqr hq' hr'
    exact (not_le_of_gt (openhalf_convex K x |>.segment_subset hqneg hrneg hz)) (cap_tangent K x hK hzc)
  have hall (q : Pt) (hq : q ∈ Q) (hr : ∀ r ∈ Q.erase q, 0 ≤ tangent K x r) : False := by
    have he : (↑(Q.erase q) : Set Pt) ⊆ {v : Pt | 0 ≤ tangent K x v} := hr
    exact (not_le_of_gt hpneg) ((convexHull_min he (half_convex K x)) (hp q hq))
  by_cases hx : ∃ q ∈ Q, tangent K x q < 0
  · obtain ⟨q,hq,hqneg⟩ := hx
    refine hall q hq (fun r hr => le_of_not_gt fun hrneg => ?_)
    exact (Finset.mem_erase.mp hr).1 (hpair r q (Finset.mem_erase.mp hr).2 hq hrneg hqneg)
  · obtain ⟨q,hq⟩ := hne
    exact hall q hq (fun r hr => le_of_not_gt fun hrneg => hx ⟨r,(Finset.mem_erase.mp hr).2,hrneg⟩)

abbrev Plane := ℝ × ℝ

set_option maxHeartbeats 430000 in
private theorem protected_erase {T : Finset Plane} (g : Plane → ℝ)
    (hcombo : ∑ z ∈ T, g z • z = 0) (hsum : ∑ z ∈ T, g z = 0)
    (hneq : ∃ z ∈ T, g z ≠ 0) (d : Plane) (hd : g d ≤ 0)
    {p : Plane} (hp : p ∈ convexHull ℝ (↑T : Set Plane)) :
    ∃ e ∈ T, e ≠ d ∧ p ∈ convexHull ℝ (↑(T.erase e) : Set Plane) := by
  classical
  simp only [Finset.convexHull_eq, Set.mem_ofPred_eq] at hp ⊢
  obtain ⟨f,hf,hf1,rfl⟩ := hp
  let s := T.filter (fun z => 0 < g z)
  obtain ⟨q,hq,hq'⟩ := exists_pos_of_sum_zero_of_exists_nonzero g hsum hneq
  have hsn : s.Nonempty := ⟨q,Finset.mem_filter.mpr ⟨hq,hq'⟩⟩
  obtain ⟨e,he,hmin⟩ := s.exists_min_image (fun z => f z / g z) hsn
  obtain ⟨heT,heg⟩ := Finset.mem_filter.mp he
  have hed : e ≠ d := fun h => (not_lt_of_ge hd) (h ▸ heg)
  let w (z : Plane) := f z - f e / g e * g z
  have hwe : w e = 0 := by simp [w, heg.ne']
  have hw1 : ∑ z ∈ T.erase e, w z = 1 := by
    calc
      ∑ z ∈ T.erase e, w z = ∑ z ∈ T, w z := sum_erase _ hwe
      _ = 1 := by simp only [w, sum_sub_distrib, ← mul_sum, hf1, hsum, mul_zero, sub_zero]
  refine ⟨e,heT,hed,w,?_,hw1,?_⟩
  · intro z hz
    have hzT := (Finset.mem_erase.mp hz).2
    change 0 ≤ f z - f e / g e * g z
    rw [sub_nonneg]
    by_cases hgz : 0 < g z
    · rw [← le_div_iff₀ hgz]
      exact hmin z (Finset.mem_filter.mpr ⟨hzT,hgz⟩)
    · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hf _ heT) heg.le) (le_of_not_gt hgz)).trans (hf _ hzT)
  · rw [centerMass_eq_of_sum_1 _ id hw1]
    calc
      ∑ z ∈ T.erase e, w z • z = ∑ z ∈ T, w z • z := sum_erase _ (by rw [hwe,zero_smul])
      _ = T.centerMass f id := by
        simp only [w, sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hcombo,
          smul_zero, sub_zero, centerMass, hf1, inv_one, one_smul, id]

private theorem card_ai_le_three {T : Finset Plane}
    (h : AffineIndependent ℝ ((↑) : T → Plane)) : T.card ≤ 3 := by
  rcases T.eq_empty_or_nonempty with he|hn
  · simp [he]
  have : Nonempty T := ⟨⟨hn.choose,hn.choose_spec⟩⟩
  have h1 := h.finrank_vectorSpan_add_one
  have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : T → Plane)))
  have h3 : Module.finrank ℝ Plane = 2 := by simp [Module.finrank_prod]
  rw [h3] at h2
  rw [Fintype.card_coe] at h1
  omega

private theorem exists_protected_erase {T : Finset Plane} (hn : 3 < T.card)
    (d : Plane) {p : Plane} (hp : p ∈ convexHull ℝ (↑T : Set Plane)) :
    ∃ e ∈ T, e ≠ d ∧ p ∈ convexHull ℝ (↑(T.erase e) : Set Plane) := by
  have hdep : ¬ AffineIndependent ℝ ((↑) : T → Plane) := fun h => (not_le_of_gt hn) (card_ai_le_three h)
  obtain ⟨g,hg,hsum,hneq⟩ := exists_nontrivial_relation_sum_zero_of_not_affine_ind hdep
  by_cases hd : g d ≤ 0
  · exact protected_erase g hg hsum hneq d hd hp
  · exact protected_erase (fun q => - g q) (by simpa [neg_smul, sum_neg_distrib] using congrArg Neg.neg hg)
      (by simpa [sum_neg_distrib] using congrArg Neg.neg hsum)
      (by simpa using hneq) d (by simpa using le_of_lt (lt_of_not_ge hd)) hp

open Classical in
set_option maxHeartbeats 430000 in
private theorem max_two_critical {Q : Finset Plane} (hQ : 3 < Q.card) {p : Plane}
    (hp : p ∈ convexHull ℝ (↑Q : Set Plane)) :
    (Q.filter fun q => p ∉ convexHull ℝ (↑(Q.erase q) : Set Plane)).card ≤ 2 := by
  classical
  let S := Q.filter fun q => p ∉ convexHull ℝ (↑(Q.erase q) : Set Plane)
  change S.card ≤ 2
  rw [convexHull_eq_union] at hp
  simp only [Set.mem_iUnion, exists_prop] at hp
  obtain ⟨T,hT,hi,hpT⟩ := hp
  have hle : T.card ≤ 3 := card_ai_le_three hi
  have hsub : S ⊆ T := by
    intro q hq
    obtain ⟨hqQ,hqbad⟩ := Finset.mem_filter.mp hq
    by_contra hqt
    apply hqbad
    refine (convexHull_mono ?_) hpT
    exact fun z hz => Finset.mem_erase.mpr ⟨fun h => hqt (h ▸ hz),hT hz⟩
  by_contra hgt
  have hsle := Finset.card_le_card hsub
  have hST : S = T := eq_of_subset_of_card_le hsub (by omega)
  have hTQ : T ⊆ Q := hT
  obtain ⟨d,hd⟩ := (Finset.sdiff_nonempty_of_card_lt_card (show T.card < Q.card by omega)).exists_mem
  obtain ⟨hdQ,hdT⟩ := Finset.mem_sdiff.mp hd
  have hT' : 3 < (insert d T).card := by rw [card_insert_of_notMem hdT]; omega
  have hpp : p ∈ convexHull ℝ (↑(insert d T) : Set Plane) := (convexHull_mono (by simp)) hpT
  obtain ⟨e,he,hne,hpe⟩ := exists_protected_erase hT' d hpp
  have heT : e ∈ T := (Finset.mem_insert.mp he).resolve_left hne
  have hbad := (Finset.mem_filter.mp (hST ▸ heT : e ∈ S)).2
  apply hbad
  refine (convexHull_mono ?_) hpe
  intro u hu
  obtain ⟨hue,hu'⟩ := Finset.mem_erase.mp hu
  exact Finset.mem_erase.mpr ⟨hue,(Finset.mem_insert.mp hu').elim (fun h => h ▸ hdQ) (fun h => hTQ h)⟩

abbrev XY := ℝ × ℝ

private def hull (Q : Finset XY) := convexHull ℝ (↑Q : Set XY)
private def isStrict (Q : Finset XY) := ∀ q ∈ Q, q ∉ hull (Q.erase q)
private def inner (Q : Finset XY) : Set XY := {p | ∀ q ∈ Q, p ∈ hull (Q.erase q)}

private lemma hull_erase_subset (Q : Finset XY) (q : XY) : hull (Q.erase q) ⊆ hull Q :=
  convexHull_mono (by intro p hp; exact Finset.mem_of_mem_erase hp)

set_option maxHeartbeats 430000 in
private lemma isConvex_omit (Q : Finset XY) (q : XY) (hq : q ∉ hull (Q.erase q)) :
    Convex ℝ (hull Q \ {q}) := by
  classical
  by_cases hqQ : q ∈ Q
  · have he : (↑Q : Set XY) = insert q (↑(Q.erase q) : Set XY) := by
      rw [← Finset.coe_insert, insert_erase hqQ]
    have hn : (↑(Q.erase q) : Set XY).Nonempty ∨ Q = {q} := by
      by_cases h : (Q.erase q).Nonempty
      · exact Or.inl h
      · exact Or.inr (by rw [← insert_erase hqQ, Finset.not_nonempty_iff_eq_empty.mp h, insert_empty])
    rcases hn with hn|h
    · rw [hull, he, convexHull_insert hn]
      obtain ⟨f,u,hf,hqu⟩ := geometric_hahn_banach_closed_point
        (convex_convexHull ℝ _) ((Q.erase q).finite_toSet.isCompact_convexHull ℝ).isClosed hq
      have heq : convexJoin ℝ {q} (convexHull ℝ (↑(Q.erase q) : Set XY)) \ {q} =
          convexJoin ℝ {q} (convexHull ℝ (↑(Q.erase q) : Set XY)) ∩ {p | f p < f q} := by
        ext p
        constructor
        · rintro ⟨hp,hpq⟩
          obtain ⟨v,hv,w,hw,hs⟩ := mem_convexJoin.mp hp
          have hvq : v = q := hv
          subst v
          obtain ⟨a,b,ha,hb,hab,he⟩ := hs
          have hb' : 0 < b := by
            refine lt_of_le_of_ne hb ?_
            intro hh
            have ha' : a = 1 := by linarith
            exact hpq (by simpa [ha', ← hh] using he.symm)
          refine ⟨hp,?_⟩
          change f p < f q
          have hfw := (hf w hw).trans hqu
          rw [← he, map_add, map_smul, map_smul]
          change a * f q + b * f w < f q
          nlinarith [mul_pos hb' (sub_pos.mpr hfw), congrArg (fun x : ℝ => x * f q) hab]
        · rintro ⟨hp,hlt⟩
          exact ⟨hp, fun h => (lt_irrefl (f q)) (h ▸ hlt)⟩
      rw [heq]
      refine ((convex_singleton q).convexJoin (convex_convexHull _ _)).inter ?_
      intro v hv w hw a b ha hb hab
      change f v < f q at hv
      change f w < f q at hw
      change f (a • v + b • w) < f q
      rw [map_add, map_smul, map_smul]
      change a * f v + b * f w < f q
      rcases ha.eq_or_lt with hae|hap
      · have hb1 : b = 1 := by linarith
        simpa [← hae, hb1] using hw
      · nlinarith [mul_pos hap (sub_pos.mpr hv), mul_nonneg hb (sub_nonneg.mpr hw.le),
          congrArg (fun x : ℝ => x * f q) hab]
    · subst Q
      simp [hull, convex_empty]
  · have hh : Q.erase q = Q := Finset.erase_eq_of_notMem hqQ
    have ht : hull Q \ {q} = hull Q := by
      have hnq : q ∉ hull Q := by simpa [hh] using hq
      ext p
      exact ⟨fun h => h.1, fun hp => ⟨hp, fun he => hnq ((show p = q from he) ▸ hp)⟩⟩
    rw [ht]
    exact convex_convexHull _ _

private lemma dist_segment_closer {K : Set XY} (hc : Convex ℝ K) (hk : IsCompact K) (hne : K.Nonempty)
    {z w p : XY} (hz : z ∉ K) (hw : w ∈ K) (hp : p ∈ segment ℝ z w) (hpz : p ≠ z) :
    Metric.infDist p K < Metric.infDist z K := by
  obtain ⟨a,b,ha,hb,hab,he⟩ := hp
  have hb' : 0 < b := by
    refine lt_of_le_of_ne hb ?_
    intro hh
    have hab' : a = 1 := by linarith
    apply hpz
    simpa [hab', ← hh] using he.symm
  have ha' : a < 1 := by linarith
  obtain ⟨u,hu,hu'⟩ := hk.exists_infDist_eq_dist hne z
  have hmem := hc hu hw ha hb hab
  have hh : dist p (a • u + b • w) = a * dist z u := by
    rw [← he, dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ha]
  have hpos : 0 < Metric.infDist z K := (hk.isClosed.notMem_iff_infDist_pos hne).mp hz
  exact (Metric.infDist_le_dist_of_mem hmem).trans_lt (by rw [hh,←hu']; nlinarith)


private lemma hull_insert_segment {Q : Finset XY} {z p : XY} (hQ : Q.Nonempty)
    (hp : p ∈ hull (insert z Q)) : ∃ w ∈ hull Q, p ∈ segment ℝ z w := by
  classical
  rw [hull, Finset.coe_insert, convexHull_insert (show (↑Q : Set XY).Nonempty from hQ), mem_convexJoin] at hp
  obtain ⟨v,hv,w,hw,hs⟩ := hp
  have he : v = z := hv
  subst v
  exact ⟨w,hw,hs⟩

set_option maxHeartbeats 430000 in
private lemma empty_of_inner_empty (S : Finset XY) (Q : Finset XY) (hQ : Q.card = 5)
    (hQS : Q ⊆ S) (hst : isStrict Q) (hin : ∀ p ∈ S, p ∉ inner Q) :
    ∃ R : Finset XY, R.card = 5 ∧ R ⊆ S ∧ isStrict R ∧ ∀ p ∈ S, p ∈ hull R → p ∈ R := by
  classical
  let vol (T : Finset XY) := (S.filter fun p => p ∈ hull T).card
  induction Q using (measure vol).wf.induction with
  | h Q ih =>
    by_cases he : ∀ p ∈ S, p ∈ hull Q → p ∈ Q
    · exact ⟨Q,hQ,hQS,hst,he⟩
    push Not at he
    obtain ⟨p,hpS,hpQ,hpnot⟩ := he
    have hpbad : ∃ b ∈ Q, p ∉ hull (Q.erase b) := by
      have hm := hin p hpS
      change ¬ ∀ b ∈ Q, p ∈ hull (Q.erase b) at hm
      push Not at hm
      exact hm
    obtain ⟨b,hbQ,hpb⟩ := hpbad
    let K := hull (Q.erase b)
    let D := (S.filter fun v => v ∈ hull Q ∧ v ∉ K ∧ v ∉ Q)
    have hpD : p ∈ D := Finset.mem_filter.mpr ⟨hpS,hpQ,hpb,hpnot⟩
    obtain ⟨z,hzD,hmin⟩ := D.exists_min_image (fun v => Metric.infDist v K) ⟨p,hpD⟩
    obtain ⟨hzS,hzQ,hzb,hznot⟩ := Finset.mem_filter.mp hzD
    let E := Q.filter fun q => z ∉ hull (Q.erase q)
    have hE : E.card ≤ 2 := max_two_critical (show 3 < Q.card by omega) hzQ
    have hbE : b ∈ E := Finset.mem_filter.mpr ⟨hbQ,hzb⟩
    have hx : ∃ a ∈ E, ∀ q ∈ E, q = a ∨ q = b := by
      by_cases h : ∃ a ∈ E, a ≠ b
      · obtain ⟨a,ha,hab⟩ := h
        have hsub : ({a,b} : Finset XY) ⊆ E := fun q hq => (show q = a ∨ q = b by simpa using hq).elim (fun h => h ▸ ha) (fun h => h ▸ hbE)
        have hcard : ({a,b} : Finset XY).card = 2 := by simp [hab]
        have heq : ({a,b} : Finset XY) = E := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hE)
        refine ⟨a,ha,fun q hq => ?_⟩
        rw [← heq] at hq
        simpa using hq
      · exact ⟨b,hbE,fun q hq => Or.inl (not_ne_iff.mp (fun hq' => h ⟨q,hq,hq'⟩))⟩
    obtain ⟨a,haE,hall⟩ := hx
    obtain ⟨haQ,hza⟩ := Finset.mem_filter.mp haE
    let R := insert z (Q.erase a)
    have hzA : z ∉ Q.erase a := fun h => hznot (Finset.mem_of_mem_erase h)
    have hR : R.card = 5 := by simp [R, hzA, Finset.card_erase_of_mem haQ, hQ]
    have hRS : R ⊆ S := Finset.insert_subset_iff.mpr ⟨hzS,fun q hq => hQS (Finset.mem_of_mem_erase hq)⟩
    have hRh : hull R ⊆ hull Q := by
      refine convexHull_min ?_ (convex_convexHull _ _)
      intro q hq
      exact (Finset.mem_insert.mp (show q ∈ R from hq)).elim (fun h => h ▸ hzQ)
        (fun h => subset_convexHull ℝ _ (Finset.mem_of_mem_erase h))
    have hRst : isStrict R := by
      intro q hq
      rcases Finset.mem_insert.mp (show q ∈ R from hq) with h | h
      · subst q
        simpa [R, hzA] using hza
      · have hqQ := Finset.mem_of_mem_erase h
        refine fun hf => ?_
        have hsub : (↑(R.erase q) : Set XY) ⊆ hull Q \ {q} := by
          intro v hv
          obtain ⟨hvq,hvR⟩ := Finset.mem_erase.mp hv
          exact ⟨hRh (subset_convexHull ℝ _ hvR),hvq⟩
        exact (convexHull_min hsub (isConvex_omit Q q (hst q hqQ)) hf).2 rfl
    have haout : a ∉ hull R := by
      have haZ : a ≠ z := fun h => hznot (h ▸ haQ)
      have hsub : (↑R : Set XY) ⊆ hull Q \ {a} := by
        intro q hq
        exact ⟨hRh (subset_convexHull ℝ _ hq), (Finset.mem_insert.mp (show q ∈ R from hq)).elim
          (fun h => h.trans_ne haZ.symm) (fun h => (Finset.mem_erase.mp h).1)⟩
      exact fun hf => (convexHull_min hsub (isConvex_omit Q a (hst a haQ)) hf).2 rfl
    have hRin : ∀ v ∈ S, v ∉ inner R := by
      intro v hvS hvR
      have hvA : v ∈ hull (Q.erase a) := by
        have h := hvR z (Finset.mem_insert_self _ _)
        simpa [R,hzA] using h
      have hvQ := hull_erase_subset Q a hvA
      have hvne : v ≠ z := fun h => hza (h ▸ hvA)
      have hvnotR : v ∉ R := fun h => hRst v h (hvR v h)
      have hvnotQ : v ∉ Q := by
        intro h
        by_cases h' : v = a
        · exact (hst a haQ) (h' ▸ hvA)
        · exact hvnotR (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h',h⟩))
      apply hin v hvS
      intro q hqQ
      by_cases hqa : q = a
      · simpa [hqa] using hvA
      have hqR : q ∈ R := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hqa,hqQ⟩)
      have hcomp : R.erase q = insert z ((Q.erase q).erase a) := by
        ext t
        simp only [R,Finset.mem_insert,Finset.mem_erase]
        have hzq : z ≠ q := fun h => hznot (h ▸ hqQ)
        aesop
      have hvH := hvR q hqR
      rw [hcomp] at hvH
      by_cases hqb : q = b
      · subst q
        by_contra hvk
        have hkne : (Q.erase b).Nonempty := by rw [← Finset.card_pos,Finset.card_erase_of_mem hbQ,hQ]; decide
        have hne : ((Q.erase b).erase a).Nonempty := by
          have ha' : a ∈ Q.erase b := Finset.mem_erase.mpr ⟨Ne.symm hqa,haQ⟩
          rw [← Finset.card_pos,Finset.card_erase_of_mem ha', Finset.card_erase_of_mem hbQ,hQ]; decide
        obtain ⟨w,hw,hs⟩ := hull_insert_segment hne hvH
        have hw' : w ∈ K := hull_erase_subset _ _ hw
        have hvD : v ∈ D := Finset.mem_filter.mpr ⟨hvS,hvQ,hvk,hvnotQ⟩
        have hc : Convex ℝ K := convex_convexHull ℝ _
        have hk : IsCompact K := (Q.erase b).finite_toSet.isCompact_convexHull ℝ
        have hk0 : K.Nonempty := (show (↑(Q.erase b) : Set XY).Nonempty from hkne).convexHull
        exact (not_lt_of_ge (hmin v hvD)) (dist_segment_closer hc hk hk0 hzb hw' hs hvne)
      · have hzq : z ∈ hull (Q.erase q) := by
          by_contra hh
          exact (hall q (Finset.mem_filter.mpr ⟨hqQ,hh⟩)).elim hqa hqb
        apply convexHull_min _ (convex_convexHull ℝ _) hvH
        intro w hw
        exact (Finset.mem_insert.mp hw).elim (fun h => h ▸ hzq)
          (fun h => subset_convexHull ℝ _ (Finset.mem_of_mem_erase h))
    apply ih R ?_ hR hRS hRst hRin
    change vol R < vol Q
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · exact fun v hv => let hh := Finset.mem_filter.mp hv; Finset.mem_filter.mpr ⟨hh.1,hRh hh.2⟩
    · intro hh
      have haa : a ∈ S.filter fun v => v ∈ hull Q := Finset.mem_filter.mpr ⟨hQS haQ,subset_convexHull ℝ _ haQ⟩
      exact haout (Finset.mem_filter.mp (hh.symm ▸ haa : a ∈ S.filter fun v => v ∈ hull R)).2

open Set Finset
private def K (n : ℕ) : ℝ := 4 * (n + 1)
private def B (n : ℕ) : ℕ := 64 * (n + 1)
private def xN (n i : ℕ) : ℕ := B n ^ (i+1)
private def xx (n i : ℕ) : ℝ := xN n i
private def pt (n i : ℕ) : XY := (xx n i, xx n i ^ 2 + i)
private def chord (a b : XY) (t : ℝ) : XY := (1-t) • a + t • b
private lemma K_pos (n : ℕ) : 0 < K n := by unfold K; positivity
private lemma B_ge (n : ℕ) : n + 1 ≤ B n := by unfold B; omega
private lemma B_pos (n : ℕ) : 0 < B n := by have := B_ge n; omega
private lemma B_r (n : ℕ) : (B n : ℝ) = 16 * K n := by unfold B K; push_cast; ring
private lemma B_le_xx (n i : ℕ) : (B n : ℝ) ≤ xx n i := by
  have h : B n ≤ xN n i := by
    unfold xN
    simpa using Nat.pow_le_pow_right (B_pos n) (show 1 ≤ i+1 by omega)
  unfold xx
  exact_mod_cast h
private lemma xx_pos (n i : ℕ) : 0 < xx n i :=
  (show (0:ℝ) < B n by exact_mod_cast B_pos n).trans_le (B_le_xx n i)
private lemma xx_lb (n i : ℕ) : (n : ℝ) + 1 ≤ xx n i := by
  have h : (n : ℝ) + 1 ≤ B n := by exact_mod_cast B_ge n
  exact h.trans (B_le_xx n i)
private lemma xx_gap {n i j : ℕ} (hij : i < j) : (B n : ℝ) * xx n i ≤ xx n j := by
  have h : B n * xN n i ≤ xN n j := by
    unfold xN
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (B_pos n) (by omega)
  unfold xx
  exact_mod_cast h
private lemma xx_lt {n i j : ℕ} (hij : i < j) : xx n i < xx n j := by
  have hB : (1:ℝ) < B n := by exact_mod_cast (show 1 < B n by unfold B; omega)
  exact (by nlinarith [mul_pos (sub_pos.mpr hB) (xx_pos n i)] : xx n i < (B n : ℝ)*xx n i).trans_le
    (xx_gap hij)
private lemma pt_injective (n : ℕ) : Function.Injective (pt n) := by
  intro i j h
  have he : xx n i = xx n j := congrArg Prod.fst h
  rcases lt_trichotomy i j with hlt|rfl|hgt
  · exact ((ne_of_lt (xx_lt hlt)) he).elim
  · rfl
  · exact ((ne_of_gt (xx_lt hgt)) he).elim
private lemma chord_mem_segment (a b : XY) (ht : 0 ≤ t) (ht1 : t ≤ 1) : chord a b t ∈ segment ℝ a b :=
  ⟨1-t,t,sub_nonneg.mpr ht1,ht,by ring,rfl⟩
private lemma chord_fst (a b : XY) (t : ℝ) : (chord a b t).1 = (1-t)*a.1+t*b.1 := rfl
private lemma chord_snd (a b : XY) (t : ℝ) : (chord a b t).2 = (1-t)*a.2+t*b.2 := rfl
private lemma segment_param {a b z : XY} (h : z ∈ segment ℝ a b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ chord a b t = z := by
  obtain ⟨u,t,hu,ht,he,hz⟩ := h
  have hu' : u = 1-t := by linarith
  exact ⟨t,ht,by linarith,by simpa [chord,hu'] using hz⟩

private lemma point_below {n i : ℕ} (hi : i < n) : (pt n i).2 < K n * (pt n i).1^2 := by
  have hx := xx_lb n i
  have hi' : (i : ℝ) < n := by exact_mod_cast hi
  have hK : 2 < K n := by unfold K; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn : (n : ℝ) ≤ xx n i ^ 2 := by nlinarith [sq_nonneg (xx n i - 1)]
  change xx n i ^ 2 + i < K n * xx n i ^ 2
  nlinarith [mul_pos (sub_pos.mpr hK) (sq_pos_of_pos (xx_pos n i))]

set_option maxHeartbeats 430000 in
private lemma crossing_ordered {n i j : ℕ} (hij : i < j) :
    ∃ z ∈ segment ℝ (pt n i) (pt n j), K n * z.1^2 ≤ z.2 := by
  let x := xx n i
  let X := xx n j
  have hx : 0 < x := xx_pos n i
  have hX : 0 < X := xx_pos n j
  let t := x / X
  have ht : 0 ≤ t := (div_pos hx hX).le
  have ht1 : t ≤ 1 := (div_le_one hX).mpr (xx_lt hij).le
  have htX : t * X = x := div_mul_cancel₀ _ hX.ne'
  have hgap : (B n : ℝ)*x ≤ X := xx_gap hij
  have h1t : 0 ≤ 1 - t := by linarith
  let z := chord (pt n i) (pt n j) t
  have hz1 : z.1 = (1-t)*x+t*X := chord_fst _ _ _
  have hz2 : z.2 = (1-t)*(x^2+i)+t*(X^2+j) := chord_snd _ _ _
  have hzpos : 0 ≤ z.1 := by rw [hz1]; positivity
  have hzx : z.1 ≤ 2*x := by rw [hz1,htX]; nlinarith [mul_nonneg ht hx.le]
  have hzsq : z.1^2 ≤ (2*x)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hzx) (show 0 ≤ 2*x+z.1 by positivity)]
  have hy : x*X ≤ z.2 := by
    rw [hz2]
    calc
      x*X = t*X^2 := by rw [pow_two,←mul_assoc,htX]
      _ ≤ _ := by nlinarith [mul_nonneg h1t (show 0 ≤ x^2+(i:ℝ) by positivity), mul_nonneg ht (show (0:ℝ) ≤ j by positivity)]
  have hk := K_pos n
  have hgb : 16*K n*x ≤ X := by rwa [← B_r]
  have hmul := mul_le_mul_of_nonneg_left hgb hx.le
  refine ⟨z,chord_mem_segment _ _ ht ht1,?_⟩
  exact (mul_le_mul_of_nonneg_left hzsq hk.le).trans (by nlinarith [hy,hmul,mul_nonneg hk.le (sq_nonneg x)])


set_option maxHeartbeats 430000 in
private lemma strict_chord_misses_cap {n i j : ℕ} (hij : i < j) (hj : j < n) {z : XY}
    (hz : z ∈ segment ℝ (pt n i) (pt n j)) (hzi : z ≠ pt n i) (hzj : z ≠ pt n j)
    (hZ : ∃ u v : ℤ, ((u : ℝ),(v : ℝ)) = z) : z.2 < K n * z.1^2 := by
  obtain ⟨t,ht,ht1,rfl⟩ := segment_param hz
  have ht' : 0 < t := by
    refine lt_of_le_of_ne ht ?_
    intro h
    exact hzi (by simp [chord,← h])
  have hi : i < n := hij.trans hj
  let x := xx n i
  let X := xx n j
  let a : ℤ := xN n i
  let b : ℤ := xN n j
  have ha : (a : ℝ) = x := by simp [a,x,xx]
  have hb : (b : ℝ) = X := by simp [b,X,xx]
  obtain ⟨u,v,huv⟩ := hZ
  have hu : (u : ℝ) = (1-t)*x+t*X := congrArg Prod.fst huv
  have hv : (v : ℝ) = (1-t)*(x^2+i)+t*(X^2+j) := congrArg Prod.snd huv
  let d : ℤ := v - a^2 - i - (b+a)*(u-a)
  have hd : (d : ℝ) = t*((j : ℝ)-i) := by
    dsimp [d]
    push_cast
    rw [ha,hb,hu,hv]
    ring
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  have hj' : (j : ℝ) < n := by exact_mod_cast hj
  have hdp : (0 : ℝ) < d := hd ▸ mul_pos ht' (sub_pos.mpr hij')
  have hdp' : (0 : ℤ) < d := by exact_mod_cast hdp
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show (1 : ℤ) ≤ d by omega)
  have htn : 1 ≤ t*n := by
    rw [hd] at hd1
    exact hd1.trans (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) i] : (j:ℝ)-i ≤ n) ht)
  have hx : 0 < x := xx_pos n i
  have hx1 : (n : ℝ)+1 ≤ x := xx_lb n i
  have hX : 0 < X := xx_pos n j
  have hgap : (B n : ℝ)*x ≤ X := xx_gap hij
  have hB1 : (n : ℝ)+1 ≤ B n := by exact_mod_cast B_ge n
  have hB2 : (2 : ℝ) ≤ B n := by exact_mod_cast (show 2 ≤ B n by unfold B; omega)
  have hnx : (n : ℝ)*x ≤ X := (mul_le_mul_of_nonneg_right (by linarith [hB1]) hx.le).trans hgap
  have h2x : 2*x ≤ X := (mul_le_mul_of_nonneg_right hB2 hx.le).trans hgap
  have hxt : x ≤ t*X := calc
    x = 1*x := by ring
    _ ≤ (t*n)*x := mul_le_mul_of_nonneg_right htn hx.le
    _ ≤ t*X := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnx ht
  have hmul : 2*x^2 ≤ t*X^2 := calc
    2*x^2 = (2*x)*x := by ring
    _ ≤ X*x := mul_le_mul_of_nonneg_right h2x hx.le
    _ ≤ X*(t*X) := mul_le_mul_of_nonneg_left hxt hX.le
    _ = _ := by ring
  have hn : (n : ℝ) ≤ x^2 := by nlinarith [sq_nonneg (x-1)]
  have h1t : 0 ≤ 1-t := by linarith
  let w := chord (pt n i) (pt n j) t
  have hw1 : w.1 = (1-t)*x+t*X := chord_fst _ _ _
  have hw2 : w.2 = (1-t)*(x^2+i)+t*(X^2+j) := chord_snd _ _ _
  have htx : t*X ≤ w.1 := by rw [hw1]; linarith [mul_nonneg h1t hx.le]
  have hsq : (t*X)^2 ≤ w.1^2 := by
    exact pow_le_pow_left₀ (mul_nonneg ht hX.le) htx 2
  have hii : (i : ℝ) < n := by exact_mod_cast hi
  have hy : w.2 ≤ 2*t*X^2 := by
    rw [hw2]
    have hxy := mul_le_mul_of_nonneg_left (show x^2+(i:ℝ) ≤ x^2+n by linarith) h1t
    have hxyt := mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ n by linarith) ht
    nlinarith [mul_nonneg ht (sq_nonneg x)]
  have hkt : 2 < K n * t := by
    unfold K
    nlinarith
  have hxtp : 0 < t*X^2 := mul_pos ht' (sq_pos_of_pos hX)
  have hlt := mul_lt_mul_of_pos_right hkt hxtp
  have hlt' : 2*t*X^2 < K n * (t*X)^2 := by linear_combination hlt
  exact hy.trans_lt (hlt'.trans_le (mul_le_mul_of_nonneg_left hsq (K_pos n).le))


private def bound (n : ℕ) : ℕ := xN n n ^ 2 + n + 1
private def board (n : ℕ) : Set XY :=
  Set.Icc (-(bound n : ℝ)) (bound n : ℝ) ×ˢ Set.Icc (-(bound n : ℝ)) (bound n : ℝ)
private def tiles (n : ℕ) : Set XY := lattice ∩ board n
private def ribs (n : ℕ) : Set XY := Set.range (fun i : Fin n => pt n i)
private def points (n : ℕ) : Set XY := (tiles n ∩ cap (K n)) ∪ ribs n

private lemma board_convex (n : ℕ) : Convex ℝ (board n) := (convex_Icc _ _).prod (convex_Icc _ _)

private lemma point_lattice (n i : ℕ) : pt n i ∈ lattice := by
  refine ⟨((xN n i : ℤ),(xN n i : ℤ)^2+i),?_⟩
  simp [intPoint,pt,xx]

private lemma point_board {n i : ℕ} (hi : i < n) : pt n i ∈ board n := by
  have hB : (bound n : ℝ) = xx n n^2 + n + 1 := by simp [bound,xx]
  have hx := xx_pos n i
  have hxN := xx_lb n n
  have hxx := xx_lt (n := n) hi
  have hi' : (i : ℝ) < n := by exact_mod_cast hi
  have hcast : (0 : ℝ) ≤ i := by positivity
  have hp : (0 : ℝ) ≤ n := by positivity
  have hsq := pow_le_pow_left₀ hx.le hxx.le 2
  change ⟨_,_⟩ ∈ board n
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> change _ ≤ _
  · change -(bound n : ℝ) ≤ xx n i
    rw [hB]
    linarith [sq_nonneg (xx n n)]
  · change xx n i ≤ (bound n : ℝ)
    rw [hB]; nlinarith [sq_nonneg (xx n n - 1)]
  · change -(bound n : ℝ) ≤ xx n i^2 + i
    rw [hB]
    linarith [sq_nonneg (xx n i),sq_nonneg (xx n n)]
  · change xx n i^2 + i ≤ (bound n : ℝ)
    rw [hB]; linarith

private lemma tiles_finite (n : ℕ) : (tiles n).Finite := by
  let J : Set ℤ := Set.Icc (-(bound n : ℤ)) (bound n : ℤ)
  have hJ : J.Finite := Set.finite_Icc _ _
  apply ((hJ.prod hJ).image intPoint).subset
  rintro _ ⟨⟨v,rfl⟩,h⟩
  refine ⟨v,?_,rfl⟩
  rcases h with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
  have h1' : -(bound n : ℝ) ≤ (v.1 : ℝ) := h1
  have h2' : (v.1 : ℝ) ≤ (bound n : ℝ) := h2
  have h3' : -(bound n : ℝ) ≤ (v.2 : ℝ) := h3
  have h4' : (v.2 : ℝ) ≤ (bound n : ℝ) := h4
  exact ⟨⟨by exact_mod_cast h1',by exact_mod_cast h2'⟩,⟨by exact_mod_cast h3',by exact_mod_cast h4'⟩⟩

private lemma ribs_tiles (n : ℕ) : ribs n ⊆ tiles n := by
  rintro _ ⟨i,rfl⟩
  exact ⟨point_lattice n i,point_board i.isLt⟩

private lemma points_tiles (n : ℕ) : points n ⊆ tiles n := by
  rintro z (h | h)
  · exact h.1
  · exact ribs_tiles n h

private lemma ribs_cross {n : ℕ} {a b : XY} (ha : a ∈ ribs n) (hb : b ∈ ribs n) (hne : a ≠ b) :
    ∃ z ∈ segment ℝ a b, z ∈ cap (K n) := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact crossing_ordered h
  · exact (hne (congrArg (pt n) h)).elim
  · rw [segment_symm]
    exact crossing_ordered h

private lemma ribs_no_third {n : ℕ} {a b z : XY} (ha : a ∈ ribs n) (hb : b ∈ ribs n)
    (hr : z ∈ ribs n) (hs : z ∈ segment ℝ a b) (hza : z ≠ a) (hzb : z ≠ b) : False := by
  let x := z.1
  have ht : tangent (K n) x z < 0 := by
    obtain ⟨i,hi⟩ := hr
    have h := point_below (n := n) i.isLt
    change pt n i = z at hi
    rw [hi] at h
    unfold tangent x
    nlinarith
  have hnon (v : XY) (hv : v ∈ ribs n) (hvn : v ≠ z) : 0 ≤ tangent (K n) x v := by
    by_contra! h
    obtain ⟨u,hu,huc⟩ := ribs_cross hv hr hvn
    exact (not_le_of_gt ((openhalf_convex (K n) x).segment_subset h ht hu))
      (cap_tangent (K n) x (K_pos n).le huc)
  exact (not_le_of_gt ht) ((half_convex (K n) x).segment_subset
    (hnon a ha hza.symm) (hnon b hb hzb.symm) hs)

private lemma ribs_visible {n : ℕ} {a b : XY} (ha : a ∈ ribs n) (hb : b ∈ ribs n)
    (hne : a ≠ b) : ∀ z ∈ points n, z ∈ segment ℝ a b → z = a ∨ z = b := by
  intro z hz hs
  by_contra! hh
  rcases hz with hz|hz
  · obtain ⟨v,hv⟩ := hz.1.1
    have hv' : ∃ a b : ℤ, ((a : ℝ),(b : ℝ)) = z := ⟨v.1,v.2,hv⟩
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨j,rfl⟩ := hb
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (not_le_of_gt (strict_chord_misses_cap h j.isLt hs hh.1 hh.2 hv')) hz.2
    · exact hne (congrArg (pt n) h)
    · rw [segment_symm] at hs
      exact (not_le_of_gt (strict_chord_misses_cap h i.isLt hs hh.2 hh.1 hv')) hz.2
  · exact ribs_no_third ha hb hz hs hh.1 hh.2

set_option maxHeartbeats 430000 in
private lemma no_empty_in_points (n : ℕ) (Q : Finset XY) (hQ : Q.card = 5)
    (hQP : (↑Q : Set XY) ⊆ points n) (hSt : isStrict Q) :
    ∃ z ∈ points n, z ∈ hull Q ∧ z ∉ Q := by
  classical
  by_contra! he
  let S := (tiles_finite n).toFinset
  have hS : (↑S : Set XY) = tiles n := Set.Finite.coe_toFinset _
  have hQS : Q ⊆ S := by
    intro v hv
    change v ∈ (↑S : Set XY)
    rw [hS]
    exact points_tiles n (hQP hv)
  have hne : Q.Nonempty := Finset.card_pos.mp (by rw [hQ]; decide)
  have hcross : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∉ cap (K n) → b ∉ cap (K n) →
      ∃ z ∈ segment ℝ a b, z ∈ cap (K n) := by
    intro a ha b hb hab hca hcb
    have hr (v : XY) (hv : v ∈ Q) (hc : v ∉ cap (K n)) : v ∈ ribs n :=
      (hQP hv).resolve_left (fun hh => hc hh.2)
    exact ribs_cross (hr a ha hca) (hr b hb hcb) hab
  have hin : ∀ v ∈ S, v ∉ inner Q := by
    intro v hv hvI
    have hvc := core_subset_cap (K n) (K_pos n).le Q hne hcross (show v ∈ core Q from hvI)
    have hvt : v ∈ tiles n := hS ▸ (show v ∈ (↑S : Set XY) from hv)
    have hvP : v ∈ points n := Or.inl ⟨hvt,hvc⟩
    obtain ⟨q,hq⟩ := hne
    have hvh := hull_erase_subset Q q (hvI q hq)
    have hvQ : v ∈ Q := he v hvP hvh
    exact hSt v hvQ (hvI v hvQ)
  obtain ⟨R,hR,hRS,hRst,hRempty⟩ := empty_of_inner_empty S Q hQ hQS hSt hin
  have hrl (v : XY) (hv : v ∈ R) : v ∈ tiles n := hS ▸ (show v ∈ (↑S : Set XY) from hRS hv)
  obtain ⟨z,hzL,hzh,hzn⟩ := lattice_extra_point R hR (fun v hv => (hrl v hv).1) hRst
  have hzB := convexHull_min (fun v hv => (hrl v hv).2) (board_convex n) hzh
  have hzT : z ∈ tiles n := ⟨hzL,hzB⟩
  exact hzn (hRempty z (hS.symm ▸ hzT : z ∈ (↑S : Set XY)) hzh)

open OMA.S_opg_point_sets_with_no_empty_pentagon

private noncomputable def planeIso : XY ≃ₗ[ℝ] P2 :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans (LinearEquiv.finTwoArrow ℝ ℝ)).symm

private def configuration (n : ℕ) : Set P2 := planeIso '' points n

private lemma configuration_finite (n : ℕ) : (configuration n).Finite :=
  ((tiles_finite n).subset (points_tiles n)).image _

private lemma configuration_no_hole (n : ℕ) : ¬ HasEmptyPentagon (configuration n) := by
  classical
  rintro ⟨Q,hQ,hQf,hQs,hQe⟩
  let R := Q.map planeIso.symm.toEmbedding
  have hr (v : XY) : v ∈ R ↔ planeIso v ∈ Q := by
    simp [R]
  have him (v : XY) : planeIso v ∈ configuration n ↔ v ∈ points n := planeIso.injective.mem_set_image
  have hR : R.card = 5 := by simpa [R] using hQ
  have hRP : (↑R : Set XY) ⊆ points n := fun v hv => (him v).mp (hQf ((hr v).mp hv))
  have liftH (T : Finset XY) {U : Finset P2} (hsub : ∀ v ∈ T, planeIso v ∈ U) {v : XY}
      (hv : v ∈ hull T) : planeIso v ∈ convexHull ℝ (↑U : Set P2) := by
    apply convexHull_mono (show planeIso '' (↑T : Set XY) ⊆ (↑U : Set P2) from by
      rintro _ ⟨w,hw,rfl⟩
      exact hsub w hw)
    change planeIso v ∈ convexHull ℝ (planeIso.toLinearMap '' (↑T : Set XY))
    rw [← planeIso.toLinearMap.image_convexHull]
    exact ⟨v,hv,rfl⟩
  have hRs : isStrict R := by
    intro v hv hvc
    apply hQs (planeIso v) ((hr v).mp hv)
    refine liftH (R.erase v) (fun w hw => ?_) hvc
    obtain ⟨hne,hw'⟩ := Finset.mem_erase.mp hw
    exact Finset.mem_erase.mpr ⟨fun hh => hne (planeIso.injective hh),(hr w).mp hw'⟩
  obtain ⟨z,hzP,hzH,hzR⟩ := no_empty_in_points n R hR hRP hRs
  exact hzR ((hr z).mpr (hQe _ ((him z).mpr hzP) (liftH R (fun w hw => (hr w).mp hw) hzH)))

private noncomputable def vertex (n : ℕ) (i : Fin n) : configuration n :=
  ⟨planeIso (pt n i), ⟨pt n i, Or.inr ⟨i,rfl⟩,rfl⟩⟩

private lemma vertex_inj (n : ℕ) : Function.Injective (vertex n) := by
  intro i j he
  apply Fin.ext
  exact pt_injective n (planeIso.injective (congrArg Subtype.val he))

private lemma configuration_large (n : ℕ) : (n : ℕ∞) ≤ (visibility (configuration n)).chromaticNumber := by
  classical
  let f : Fin n ↪ configuration n := ⟨vertex n, vertex_inj n⟩
  let T := Finset.univ.map f
  have hT : T.card = n := by simp [T]
  have hC : (visibility (configuration n)).IsClique (↑T : Set (configuration n)) := by
    intro a ha b hb hab
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hb
    refine ⟨hab,Or.inl ?_⟩
    intro z hz hs
    obtain ⟨w,hw,rfl⟩ := hz
    change planeIso w ∈ segment ℝ (planeIso (pt n i)) (planeIso (pt n j)) at hs
    have hseg : planeIso '' segment ℝ (pt n i) (pt n j) =
        segment ℝ (planeIso (pt n i)) (planeIso (pt n j)) :=
      image_segment ℝ planeIso.toLinearMap.toAffineMap _ _
    have hs' : w ∈ segment ℝ (pt n i) (pt n j) := by
      exact (planeIso.injective.mem_set_image).mp (show planeIso w ∈ planeIso '' segment ℝ (pt n i) (pt n j) from hseg.symm ▸ hs)
    have hneq : pt n i ≠ pt n j := fun he => hab (Subtype.ext (congrArg planeIso he))
    exact (ribs_visible (show pt n i ∈ ribs n from ⟨i,rfl⟩) (show pt n j ∈ ribs n from ⟨j,rfl⟩)
      hneq _ hw hs').imp (congrArg planeIso) (congrArg planeIso)
  simpa only [hT] using hC.card_le_chromaticNumber

theorem refutation : ¬ (type_of% @OMA.S_opg_point_sets_with_no_empty_pentagon.main) := by
  rintro ⟨c,hc⟩
  have h := hc (configuration (c+1)) (configuration_finite _) (configuration_no_hole _)
  have hh := (configuration_large (c+1)).trans h
  exact (Nat.not_succ_le_self c) (by exact_mod_cast hh)
end PentagonObstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_point_sets_with_no_empty_pentagon.main) :=
  PentagonObstruction.refutation