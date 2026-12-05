import OMAStatements.S_arxiv_1812_04117

open Set
open scoped Pointwise
open OMA.S_arxiv_1812_04117
namespace OMA.R_arxiv_1812_04117_R1

theorem triangulation_count (A : Set (ℝ × ℝ)) (ha : A.Finite) :
    tr A = A.ncard + ((A ∩ interior (convexHull ℝ A)).ncard : ℝ) - 2 := by
  have e : A ∩ frontier (convexHull ℝ A) = A \ interior (convexHull ℝ A) := by
    rw [frontier, (ha.isClosed_convexHull ℝ).closure_eq]
    ext x
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, subset_convexHull ℝ A h.1, h.2⟩⟩
  have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard A (interior (convexHull ℝ A)) ha
  unfold tr
  rw [e]
  have hh : ((A ∩ interior (convexHull ℝ A)).ncard : ℝ) +
      ((A \ interior (convexHull ℝ A)).ncard : ℝ) = A.ncard := by exact_mod_cast h
  linarith

theorem triangulation_mono {A B : Set (ℝ × ℝ)} (hab : A ⊆ B) (hb : B.Finite) :
    tr A ≤ tr B := by
  rw [triangulation_count A (hb.subset hab), triangulation_count B hb]
  have hi : A ∩ interior (convexHull ℝ A) ⊆ B ∩ interior (convexHull ℝ B) :=
    inter_subset_inter hab (interior_mono (convexHull_mono hab))
  have h₁ : (A.ncard : ℝ) ≤ B.ncard := by exact_mod_cast Set.ncard_le_ncard hab hb
  have h₂ : ((A ∩ interior (convexHull ℝ A)).ncard : ℝ) ≤
      (B ∩ interior (convexHull ℝ B)).ncard := by
    exact_mod_cast Set.ncard_le_ncard hi (hb.inter_of_left _)
  linarith

theorem axis_count (X : Set ℝ) (hx : X.Finite) (hcard : 2 ≤ X.ncard) :
    (X ∩ interior (convexHull ℝ X)).ncard + 2 = X.ncard := by
  classical
  let s := hx.toFinset
  have hc : 2 ≤ s.card := by simpa only [s, ← Set.ncard_eq_toFinset_card X hx] using hcard
  have hn : s.Nonempty := Finset.card_pos.mp (by omega)
  let l := s.min' hn
  let u := s.max' hn
  have hl : l ∈ X := hx.mem_toFinset.mp (s.min'_mem hn)
  have hu : u ∈ X := hx.mem_toFinset.mp (s.max'_mem hn)
  have cover : X ⊆ Icc l u := fun x h => ⟨s.min'_le _ (hx.mem_toFinset.mpr h), s.le_max' _ (hx.mem_toFinset.mpr h)⟩
  have hlu : l < u := by
    by_contra! h
    have hs : X ⊆ {l} := fun x h' => by simpa using le_antisymm ((cover h').2.trans h) (cover h').1
    have := Set.ncard_le_ncard hs (Set.finite_singleton l)
    simp at this
    omega
  have hull : convexHull ℝ X = Icc l u := by
    refine (convexHull_min cover (convex_Icc _ _)).antisymm ?_
    exact (convex_convexHull ℝ X).ordConnected.out (subset_convexHull ℝ X hl) (subset_convexHull ℝ X hu)
  rw [hull, interior_Icc]
  have hd : X \ Ioo l u = {l,u} := by
    ext x
    constructor
    · intro ⟨hx',h⟩
      have := cover hx'
      simp only [mem_Ioo, not_and_or, not_lt] at h
      rcases h with h | h
      · exact Or.inl (le_antisymm h this.1)
      · exact Or.inr (le_antisymm this.2 h)
    · rintro (rfl|rfl)
      · exact ⟨hl, fun hp => lt_irrefl _ hp.1⟩
      · exact ⟨hu, fun hp => lt_irrefl _ hp.2⟩
  have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard X (Ioo l u) hx
  simpa [hd,hlu.ne] using h

theorem grid_count (X Y : Set ℝ) (hx : X.Finite) (hy : Y.Finite)
    (hX : 2 ≤ X.ncard) (hY : 2 ≤ Y.ncard) :
    tr (X ×ˢ Y) = 2 * ((X.ncard : ℝ) - 1) * ((Y.ncard : ℝ) - 1) := by
  have Xc := axis_count X hx hX
  have Yc := axis_count Y hy hY
  rw [triangulation_count _ (hx.prod hy), convexHull_prod, interior_prod_eq,
    Set.prod_inter_prod, Set.ncard_prod, Set.ncard_prod]
  push_cast
  have Xr : ((X ∩ interior (convexHull ℝ X)).ncard : ℝ) + 2 = X.ncard := by exact_mod_cast Xc
  have Yr : ((Y ∩ interior (convexHull ℝ Y)).ncard : ℝ) + 2 = Y.ncard := by exact_mod_cast Yc
  rw [← Xr, ← Yr]
  ring

open scoped Pointwise

theorem line_sum (X U : Set ℝ) (hx : X.Finite) (hu : U.Finite)
    (hc : 2 ≤ X.ncard) (hd : 2 ≤ U.ncard) :
    (X.ncard : ℝ) + U.ncard - 1 ≤ (X + U).ncard := by
  classical
  let s := hx.toFinset
  let t := hu.toFinset
  have sc : s.card = X.ncard := (Set.ncard_eq_toFinset_card X hx).symm
  have tc : t.card = U.ncard := (Set.ncard_eq_toFinset_card U hu).symm
  have hn : s.Nonempty := Finset.card_pos.mp (by omega)
  have hm : t.Nonempty := Finset.card_pos.mp (by omega)
  have e : ((s + t : Finset ℝ) : Set ℝ) = X + U := by simp [s,t]
  have h := cauchy_davenport_add_of_linearOrder_isCancelAdd hn hm
  have hst : (s + t).card = (X + U).ncard := by rw [← e, Set.ncard_coe_finset]
  have hh : X.ncard + U.ncard ≤ (X + U).ncard + 1 := by omega
  exact sub_le_iff_le_add.mpr (by exact_mod_cast hh)

theorem grid_arithmetic {a b p q t c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (hsize : t ≤ 2*a*b)
    (hgrowth : t + 2*p*b + 2*q*a + 2*p*q ≤ c) :
    Real.sqrt t + Real.sqrt (2*p*q) ≤ Real.sqrt c := by
  have hn : 0 ≤ 2*p*q := by positivity
  have hm : t * (2*p*q) ≤ (p*b + q*a)^2 := by
    have h := mul_le_mul_of_nonneg_right hsize hn
    nlinarith [sq_nonneg (p*b - q*a)]
  have hcross : Real.sqrt t * Real.sqrt (2*p*q) ≤ p*b+q*a := by
    rw [← Real.sqrt_mul ht, ← Real.sqrt_sq (show 0 ≤ p*b+q*a by positivity)]
    exact Real.sqrt_le_sqrt hm
  apply Real.le_sqrt_of_sq_le
  nlinarith [Real.sq_sqrt ht, Real.sq_sqrt hn]

theorem coordinate_counts {A : Set (ℝ × ℝ)} (hf : A.Finite) (hn : ¬ Collinear ℝ A) :
    2 ≤ (Prod.fst '' A).ncard ∧ 2 ≤ (Prod.snd '' A).ncard := by
  constructor
  · by_contra! h
    obtain ⟨x,hx⟩ := (Set.ncard_le_one_iff_subset_singleton (hf.image Prod.fst)).mp (by omega)
    apply hn
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨(x,0), (0,1), ?_⟩
    intro a ha
    have he : a.1 = x := hx (mem_image_of_mem _ ha)
    exact ⟨a.2, by ext <;> simp [he]⟩
  · by_contra! h
    obtain ⟨y,hy⟩ := (Set.ncard_le_one_iff_subset_singleton (hf.image Prod.snd)).mp (by omega)
    apply hn
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨(0,y), (1,0), ?_⟩
    intro a ha
    have he : a.2 = y := hy (mem_image_of_mem _ ha)
    exact ⟨a.1, by ext <;> simp [he]⟩

theorem projection_bound {A : Set (ℝ × ℝ)} (hf : A.Finite) (hn : ¬ Collinear ℝ A) :
    tr A ≤ 2 * (((Prod.fst '' A).ncard:ℝ)-1) * (((Prod.snd '' A).ncard:ℝ)-1) := by
  obtain ⟨hx,hy⟩ := coordinate_counts hf hn
  rw [← grid_count _ _ (hf.image Prod.fst) (hf.image Prod.snd) hx hy]
  exact triangulation_mono (fun a ha => ⟨⟨a,ha,rfl⟩,⟨a,ha,rfl⟩⟩)
    ((hf.image Prod.fst).prod (hf.image Prod.snd))

theorem sum_noncollinear {A B : Set (ℝ × ℝ)} (hn : ¬ Collinear ℝ A) (hb : B.Nonempty) :
    ¬ Collinear ℝ (A+B) := by
  obtain ⟨b,hb⟩ := hb
  intro hs
  obtain ⟨o,v,hs⟩ := (collinear_iff_exists_forall_eq_smul_vadd (A+B)).mp hs
  apply hn
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨o-b,v,?_⟩
  intro a ha
  obtain ⟨r,hr⟩ := hs (a+b) (Set.add_mem_add ha hb)
  refine ⟨r,?_⟩
  change a+b = r • v + o at hr
  change a = r • v + (o-b)
  rw [← add_sub_assoc, ← hr, add_sub_cancel_right]

private theorem hull_interior_nonempty {A : Set (ℝ × ℝ)} (hn : ¬ Collinear ℝ A) :
    (interior (convexHull ℝ A)).Nonempty := by
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  apply (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ (ℝ × ℝ) (ℝ × ℝ)).mpr
  apply Submodule.eq_top_of_finrank_eq
  have hle := Submodule.finrank_le (vectorSpan ℝ A)
  rw [collinear_iff_finrank_le_one] at hn
  simpa only [Module.finrank_prod, Module.finrank_self] using
    (show Module.finrank ℝ (vectorSpan ℝ A) = Module.finrank ℝ (ℝ × ℝ) from by
      rw [Module.finrank_prod, Module.finrank_self] at hle ⊢
      omega)

theorem interior_point_at_height {A : Set (ℝ × ℝ)} (hn : ¬ Collinear ℝ A) {lo hi : (ℝ × ℝ)}
    (hl : lo ∈ A) (hh : hi ∈ A) {y : ℝ} (hly : lo.2 < y) (hyh : y < hi.2) :
    ∃ x : ℝ, (x,y) ∈ interior (convexHull ℝ A) := by
  obtain ⟨z,hz⟩ := hull_interior_nonempty hn
  have choosePoint (p : (ℝ × ℝ)) (hp : p ∈ A) (hy : y ∈ openSegment ℝ z.2 p.2) :
      ∃ x : ℝ, (x,y) ∈ interior (convexHull ℝ A) := by
    let f := (LinearMap.snd ℝ ℝ ℝ).toAffineMap
    change y ∈ openSegment ℝ (f z) (f p) at hy
    rw [← image_openSegment] at hy
    obtain ⟨⟨x,t⟩,ht,e⟩ := hy
    change t = y at e
    subst t
    exact ⟨x,(convex_convexHull ℝ A).openSegment_interior_self_subset_interior hz
      (subset_convexHull ℝ A hp) ht⟩
  rcases lt_trichotomy z.2 y with h | h | h
  · exact choosePoint hi hh (Ioo_subset_openSegment ⟨h,hyh⟩)
  · exact ⟨z.1, by simpa only [← h, Prod.mk.eta] using hz⟩
  · apply choosePoint lo hl
    rw [openSegment_symm]
    exact Ioo_subset_openSegment ⟨hly,h⟩


private theorem row_finite {A : Set (ℝ × ℝ)} (hA : A.Finite) (y : ℝ) : (({x : ℝ | (x,y) ∈ A})).Finite :=
  hA.preimage (Function.Injective.injOn (fun _ _ h => congrArg Prod.fst h :
    Function.Injective (fun x : ℝ => (x,y))))

private theorem shifted_interior {A : Set (ℝ × ℝ)} {U : Set ℝ} {x y u : ℝ}
    (hx : (x,y) ∈ interior (convexHull ℝ A)) (hu : u ∈ U) :
    (x+u,y) ∈ interior (convexHull ℝ ((A + (U ×ˢ ({0}:Set ℝ))))) := by
  rw [convexHull_add]
  apply subset_interior_add_left
  exact ⟨(x,y),hx,(u,0),subset_convexHull ℝ _ ⟨hu,rfl⟩,by simp⟩

private theorem horizontal_between {a x b y : ℝ} (h : x ∈ openSegment ℝ a b) :
    (x,y) ∈ openSegment ℝ (a,y) (b,y) := by
  rcases h with ⟨s,t,hs,ht,hst,he⟩
  refine ⟨s,t,hs,ht,hst,Prod.ext he ?_⟩
  change s*y+t*y=y
  rw [← add_mul,hst,one_mul]

private theorem add_mem_expand {A : Set (ℝ × ℝ)} {U : Set ℝ} {x y u : ℝ}
    (hx : (x,y) ∈ A) (hu : u ∈ U) : (x+u,y) ∈ (A + (U ×ˢ ({0}:Set ℝ))) :=
  ⟨(x,y),hx,(u,0),⟨hu,rfl⟩,by simp⟩

private theorem add_all_but_endpoint {A : Set (ℝ × ℝ)} {U : Set ℝ}
    {x z y l h : ℝ} (hx : (x,y) ∈ A) (hz : (z,y) ∈ interior (convexHull ℝ A))
    (hl : l ∈ U) (hh : h ∈ U) (bounds : U ⊆ Icc l h) :
    ∃ e ∈ U, (fun u => x+u) '' (U \ {e}) ⊆ ({x : ℝ | (x,y) ∈ ((((A + (U ×ˢ ({0}:Set ℝ)))) ∩ interior (convexHull ℝ ((A + (U ×ˢ ({0}:Set ℝ)))))))}) := by
  rcases lt_trichotomy x z with hxz | hxz | hxz
  · refine ⟨l,hl,?_⟩
    rintro _ ⟨u,⟨hu,hne⟩,rfl⟩
    change u ≠ l at hne
    refine ⟨add_mem_expand hx hu,?_⟩
    have hint := shifted_interior hz hh
    apply (convex_convexHull ℝ ((A + (U ×ˢ ({0}:Set ℝ))))).openSegment_self_interior_subset_interior
      (subset_convexHull ℝ _ (add_mem_expand hx hl)) hint
    apply horizontal_between
    apply Ioo_subset_openSegment
    exact ⟨add_lt_add_right (lt_of_le_of_ne (bounds hu).1 hne.symm) x,
      add_lt_add_of_lt_of_le hxz (bounds hu).2⟩
  · subst z
    refine ⟨l,hl,?_⟩
    rintro _ ⟨u,⟨hu,_⟩,rfl⟩
    exact ⟨add_mem_expand hx hu,shifted_interior hz hu⟩
  · refine ⟨h,hh,?_⟩
    rintro _ ⟨u,⟨hu,hne⟩,rfl⟩
    change u ≠ h at hne
    refine ⟨add_mem_expand hx hu,?_⟩
    have hint := shifted_interior hz hl
    apply (convex_convexHull ℝ ((A + (U ×ˢ ({0}:Set ℝ))))).openSegment_interior_self_subset_interior
      hint (subset_convexHull ℝ _ (add_mem_expand hx hh))
    apply horizontal_between
    apply Ioo_subset_openSegment
    exact ⟨add_lt_add_of_lt_of_le hxz (bounds hu).1,add_lt_add_right
      (lt_of_le_of_ne (bounds hu).2 hne) x⟩


private theorem card_sum_row {E U : Set ℝ} (hf : E.Finite) (hg : U.Finite)
    (he : E.Nonempty) (hu : U.Nonempty) :
    E.ncard + (U.ncard - 1) ≤ (E+U).ncard := by
  classical
  let s := hf.toFinset
  let t := hg.toFinset
  have hs : s.Nonempty := by simpa [s] using he
  have ht : t.Nonempty := by simpa [t] using hu
  have H := cauchy_davenport_add_of_linearOrder_isCancelAdd hs ht
  have hst : (s+t).card = (E+U).ncard := by
    have e : ((s+t : Finset ℝ) : Set ℝ) = E+U := by simp [s,t]
    rw [← e, Set.ncard_coe_finset]
  have h1 : s.card = E.ncard := (Set.ncard_eq_toFinset_card E hf).symm
  have h2 : t.card = U.ncard := (Set.ncard_eq_toFinset_card U hg).symm
  have hp := Finset.card_pos.mpr ht
  omega

private theorem points_straddle {A : Set (ℝ × ℝ)} {y : ℝ}
    (hy : y ∈ interior (convexHull ℝ (Prod.snd '' A))) :
    (∃ p ∈ A, p.2 < y) ∧ (∃ p ∈ A, y < p.2) := by
  constructor
  · by_contra! h
    have sub : Prod.snd '' A ⊆ Ici y := by
      rintro _ ⟨a,ha,rfl⟩
      exact h a ha
    have hi := interior_mono (convexHull_min sub (convex_Ici y)) hy
    simp at hi
  · by_contra! h
    have sub : Prod.snd '' A ⊆ Iic y := by
      rintro _ ⟨a,ha,rfl⟩
      exact h a ha
    have hi := interior_mono (convexHull_min sub (convex_Iic y)) hy
    simp at hi

theorem horizontal_interior_row_growth
    {A : Set (ℝ × ℝ)} {U : Set ℝ} (hA : A.Finite) (hU : U.Finite)
    (hn : ¬ Collinear ℝ A) (hcard : 2 ≤ U.ncard) {y : ℝ}
    (hy : y ∈ Prod.snd '' A ∩ interior (convexHull ℝ (Prod.snd '' A))) :
    ({x : ℝ | (x,y) ∈ A ∩ interior (convexHull ℝ A)}).ncard + (U.ncard - 1) ≤
      ({x : ℝ | (x,y) ∈ (A + U ×ˢ ({0} : Set ℝ)) ∩
        interior (convexHull ℝ (A + U ×ˢ ({0} : Set ℝ)))}).ncard := by
  classical
  have hu : U.Nonempty := (Set.ncard_pos hU).mp (by omega)
  have ht := row_finite ((hA.add (hU.prod (Set.finite_singleton 0))).inter_of_left
      (interior (convexHull ℝ ((A + (U ×ˢ ({0}:Set ℝ))))))) y
  change (({x : ℝ | (x,y) ∈ ((((A + (U ×ˢ ({0}:Set ℝ)))) ∩ interior (convexHull ℝ ((A + (U ×ˢ ({0}:Set ℝ)))))))})).Finite at ht
  rcases (({x : ℝ | (x,y) ∈ ((A ∩ interior (convexHull ℝ A)))})).eq_empty_or_nonempty with hem | he
  · rw [hem]
    simp only [Set.ncard_empty,zero_add]
    obtain ⟨⟨x,t⟩,hx,ety⟩ := hy.1
    change t = y at ety
    subst t
    obtain ⟨⟨lo,hlo,hloy⟩,⟨hi,hhi,hyhi⟩⟩ := points_straddle hy.2
    obtain ⟨z,hz⟩ := interior_point_at_height hn hlo hhi hloy hyhi
    let s := hU.toFinset
    have hs : s.Nonempty := by simpa [s] using hu
    let l := s.min' hs
    let h := s.max' hs
    have hl : l ∈ U := hU.mem_toFinset.mp (s.min'_mem hs)
    have hh : h ∈ U := hU.mem_toFinset.mp (s.max'_mem hs)
    have bounds : U ⊆ Icc l h := fun _ hv =>
      ⟨s.min'_le _ (hU.mem_toFinset.mpr hv),s.le_max' _ (hU.mem_toFinset.mpr hv)⟩
    obtain ⟨e,he,hte⟩ := add_all_but_endpoint hx hz hl hh bounds
    have hle := Set.ncard_le_ncard hte ht
    rw [Set.ncard_image_of_injective _ (fun _ _ hz => add_left_cancel hz),
      Set.ncard_sdiff_singleton_of_mem he] at hle
    exact hle
  · have hs : ({x : ℝ | (x,y) ∈ ((A ∩ interior (convexHull ℝ A)))}) + U ⊆ ({x : ℝ | (x,y) ∈ ((((A + (U ×ˢ ({0}:Set ℝ)))) ∩ interior (convexHull ℝ ((A + (U ×ˢ ({0}:Set ℝ)))))))}) := by
      rintro _ ⟨x,⟨hx,hi⟩,u,hu',rfl⟩
      exact ⟨add_mem_expand hx hu',shifted_interior hi hu'⟩
    exact (card_sum_row (row_finite (hA.inter_of_left _) y) hU he hu).trans
      (Set.ncard_le_ncard hs ht)

theorem num_rows (S : Set (ℝ × ℝ)) (Y : Set ℝ) (hs : S.Finite) (hy : Y.Finite)
    (hcover : Prod.snd '' S ⊆ Y) :
    S.ncard = ∑ y ∈ hy.toFinset, {x : ℝ | (x,y) ∈ S}.ncard := by
  classical
  have hm : ∀ a ∈ hs.toFinset, a.2 ∈ hy.toFinset := fun a h => hy.mem_toFinset.mpr
    (hcover ⟨a,hs.mem_toFinset.mp h,rfl⟩)
  rw [Set.ncard_eq_toFinset_card S hs, Finset.card_eq_sum_card_fiberwise (f := Prod.snd) hm]
  apply Finset.sum_congr rfl
  intro y _
  let f := hs.toFinset.filter (fun a => a.2 = y)
  change f.card = _
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun a _ => a.1)
  · intro ⟨x,v⟩ h
    have h' : (x,v) ∈ S ∧ v = y := by simpa [f] using h
    simpa [← h'.2] using h'.1
  · intro ⟨x,v⟩ ⟨z,w⟩ hb hc he
    have h₁ : v = y := (Finset.mem_filter.mp hb).2
    have h₂ : w = y := (Finset.mem_filter.mp hc).2
    exact Prod.ext he (h₁.trans h₂.symm)
  · intro x hx
    exact ⟨(x,y), by simpa [f] using hx, rfl⟩

theorem row_sum_gain (A : Set (ℝ × ℝ)) (U : Set ℝ) (y : ℝ)
    (ha : A.Finite) (hu : U.Finite) (hne : y ∈ Prod.snd '' A) (hU : 2 ≤ U.ncard) :
    {x : ℝ | (x,y) ∈ A}.ncard + (U.ncard-1) ≤
      {x : ℝ | (x,y) ∈ A + (U ×ˢ ({0}:Set ℝ))}.ncard := by
  classical
  let X : Set ℝ := {x | (x,y) ∈ A}
  have hX : X.Finite := (ha.image Prod.fst).subset (fun x hx => ⟨(x,y),hx,rfl⟩)
  obtain ⟨a,ha',rfl⟩ := hne
  have hxn : X.Nonempty := ⟨a.1,by simpa [X] using ha'⟩
  have hu' : U.Nonempty := (Set.ncard_pos hu).mp (by omega)
  have e : {x : ℝ | (x,a.2) ∈ A + (U ×ˢ ({0}:Set ℝ))} = X+U := by
    ext x
    constructor
    · rintro ⟨⟨s,t⟩,hs,⟨u,v⟩,⟨hu,hv⟩,he⟩
      have h : v=0 := hv
      have xeq := congrArg Prod.fst he
      have yeq := congrArg Prod.snd he
      simp [h] at xeq yeq
      exact ⟨s,by simpa [X,← yeq] using hs,u,hu,xeq⟩
    · rintro ⟨s,hs,u,hu,rfl⟩
      exact ⟨(s,a.2),hs,(u,0),⟨hu,rfl⟩,by simp⟩
  rw [e]
  have hn := cauchy_davenport_add_of_linearOrder_isCancelAdd
    (hX.toFinset_nonempty.mpr hxn) (hu.toFinset_nonempty.mpr hu')
  have ec : ((hX.toFinset + hu.toFinset : Finset ℝ) : Set ℝ) = X+U := by simp
  have hc : (hX.toFinset+hu.toFinset).card = (X+U).ncard := by rw [← ec, Set.ncard_coe_finset]
  rw [← Set.ncard_eq_toFinset_card X hX, ← Set.ncard_eq_toFinset_card U hu, hc] at hn
  change X.ncard + (U.ncard-1) ≤ _
  omega

theorem total_gain (S T : Set (ℝ×ℝ)) (Y : Set ℝ) (hs : S.Finite) (ht : T.Finite)
    (hy : Y.Finite) (hS : Prod.snd '' S ⊆ Y) (hT : Prod.snd '' T ⊆ Y) (n : ℕ)
    (hrow : ∀ y ∈ Y, {x : ℝ | (x,y) ∈ S}.ncard + n ≤ {x : ℝ | (x,y) ∈ T}.ncard) :
    S.ncard + Y.ncard*n ≤ T.ncard := by
  classical
  rw [num_rows S Y hs hy hS, num_rows T Y ht hy hT]
  have h := Finset.sum_le_sum (s := hy.toFinset) (fun y h => hrow y (hy.mem_toFinset.mp h))
  simpa [Finset.sum_add_distrib, ← Set.ncard_eq_toFinset_card Y hy] using h

theorem height_interior (S : Set (ℝ × ℝ)) : Prod.snd '' (S ∩ interior (convexHull ℝ S)) ⊆
    (Prod.snd '' S) ∩ interior (convexHull ℝ (Prod.snd '' S)) := by
  rintro _ ⟨a,⟨ha,hi⟩,rfl⟩
  refine ⟨⟨a,ha,rfl⟩,?_⟩
  have h := isOpenMap_snd.image_interior_subset (convexHull ℝ S) ⟨a,hi,rfl⟩
  have e : Prod.snd '' convexHull ℝ S = convexHull ℝ (Prod.snd '' S) :=
    (LinearMap.snd ℝ ℝ ℝ).image_convexHull S
  rwa [e] at h

theorem horizontal_from_rows {A : Set (ℝ×ℝ)} {U : Set ℝ} (hf : A.Finite) (hu : U.Finite)
    (hw : 2 ≤ (Prod.snd '' A).ncard) (hc : 2 ≤ U.ncard)
    (hr : ∀ y ∈ (Prod.snd '' A) ∩ interior (convexHull ℝ (Prod.snd '' A)),
      {x : ℝ | (x,y) ∈ A ∩ interior (convexHull ℝ A)}.ncard + (U.ncard-1) ≤
      {x : ℝ | (x,y) ∈ (A + U ×ˢ ({0} : Set ℝ)) ∩
        interior (convexHull ℝ (A + U ×ˢ ({0}:Set ℝ)))}.ncard) :
    tr A + 2 * ((U.ncard:ℝ)-1) * (((Prod.snd '' A).ncard:ℝ)-1) ≤
       tr (A + (U ×ˢ ({0} : Set ℝ))) := by
  let K := A + (U ×ˢ ({0}:Set ℝ))
  let Y := Prod.snd '' A
  let Z := Y ∩ interior (convexHull ℝ Y)
  have hk : K.Finite := hf.add (hu.prod (Set.finite_singleton 0))
  have hy : Y.Finite := hf.image _
  have hz : Z.Finite := hy.inter_of_left _
  have e : Prod.snd '' K = Y := by
    obtain ⟨u,h⟩ := (Set.ncard_pos hu).mp (show 0 < U.ncard by omega)
    ext y
    constructor
    · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
      have hb' : b.2 = 0 := hb.2
      exact ⟨a,ha,by simp [hb']⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a+(u,0),⟨a,ha,(u,0),⟨h,rfl⟩,rfl⟩,by simp⟩
  have htotal := total_gain A K Y hf hk hy Subset.rfl e.subset (U.ncard-1)
    (fun y h => row_sum_gain A U y hf hu h hc)
  have kc := height_interior K
  rw [e] at kc
  have hinner := total_gain _ _ Z (hf.inter_of_left _) (hk.inter_of_left _) hz
    (height_interior A) kc (U.ncard-1) hr
  have hsize : Z.ncard + 2 = Y.ncard := axis_count Y hy hw
  change tr A + 2 * ((U.ncard:ℝ)-1) * ((Y.ncard:ℝ)-1) ≤ tr K
  rw [triangulation_count A hf, triangulation_count K hk]
  have h₁ : (A.ncard:ℝ) + Y.ncard * ((U.ncard:ℝ)-1) ≤ K.ncard := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ U.ncard by omega),
      Nat.cast_one] using (show ((A.ncard + Y.ncard*(U.ncard-1):ℕ):ℝ) ≤ (K.ncard:ℝ) by exact_mod_cast htotal)
  have h₂ : ((A ∩ interior (convexHull ℝ A)).ncard:ℝ) + Z.ncard * ((U.ncard:ℝ)-1)
      ≤ (K ∩ interior (convexHull ℝ K)).ncard := by
    have h' : (((A ∩ interior (convexHull ℝ A)).ncard + Z.ncard*(U.ncard-1):ℕ):ℝ) ≤
      ((K ∩ interior (convexHull ℝ K)).ncard:ℝ) := by exact_mod_cast hinner
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ U.ncard by omega),Nat.cast_one] using h'
  have hs : (Z.ncard:ℝ) + 2 = Y.ncard := by exact_mod_cast hsize
  rw [← hs] at h₁ ⊢
  nlinarith

theorem tr_swap (A : Set (ℝ × ℝ)) (hf : A.Finite) : tr (Prod.swap '' A) = tr A := by
  have h : Prod.swap '' convexHull ℝ A = convexHull ℝ (Prod.swap '' A) :=
    (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap.image_convexHull A
  have hi : Prod.swap '' interior (convexHull ℝ A) = interior (Prod.swap '' convexHull ℝ A) :=
    (Homeomorph.prodComm ℝ ℝ).image_interior _
  have he : (Prod.swap '' A) ∩ interior (convexHull ℝ (Prod.swap '' A)) =
      Prod.swap '' (A ∩ interior (convexHull ℝ A)) := by
    rw [← h, ← hi, Set.image_inter Prod.swap_injective]
  rw [triangulation_count _ (hf.image _), triangulation_count A hf, he,
    Set.ncard_image_of_injective _ Prod.swap_injective, Set.ncard_image_of_injective _ Prod.swap_injective]

theorem noncol_swap {A : Set (ℝ×ℝ)} (hn : ¬ Collinear ℝ A) : ¬ Collinear ℝ (Prod.swap '' A) := by
  intro hc
  obtain ⟨o,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hc
  apply hn
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨o.swap,v.swap,?_⟩
  intro a ha
  obtain ⟨r,hr⟩ := hv a.swap ⟨a,ha,rfl⟩
  exact ⟨r,by simpa using congrArg Prod.swap hr⟩

theorem swap_added (A : Set (ℝ×ℝ)) (U : Set ℝ) :
    Prod.swap '' (A + (({0}:Set ℝ) ×ˢ U)) = (Prod.swap '' A) + U ×ˢ ({0}:Set ℝ) := by
  have h : Prod.swap '' (A + (({0}:Set ℝ) ×ˢ U)) = (Prod.swap '' A) + Prod.swap '' (({0}:Set ℝ) ×ˢ U) := by
    ext z
    constructor
    · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
      exact ⟨a.swap,⟨a,ha,rfl⟩,b.swap,⟨b,hb,rfl⟩,rfl⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
      exact ⟨a+b,⟨a,ha,b,hb,rfl⟩,rfl⟩
  rwa [Set.image_swap_prod] at h

theorem axis_growth (A : Set (ℝ×ℝ)) (U : Set ℝ) (hf : A.Finite) (hu : U.Finite)
    (hn : ¬ Collinear ℝ A) (hc : 2 ≤ U.ncard) :
    (tr A + 2 * ((U.ncard:ℝ)-1) * (((Prod.snd '' A).ncard:ℝ)-1)
       ≤ tr (A + (U ×ˢ ({0} : Set ℝ)))) ∧
    (tr A + 2 * ((U.ncard:ℝ)-1) * (((Prod.fst '' A).ncard:ℝ)-1)
       ≤ tr (A + (({0} : Set ℝ) ×ˢ U))) := by
  have gain {S : Set (ℝ×ℝ)} (hs : S.Finite) (hh : ¬ Collinear ℝ S) :=
    horizontal_from_rows hs hu (coordinate_counts hs hh).2 hc
      (fun y hy => horizontal_interior_row_growth hs hu hh hc hy)
  refine ⟨gain hf hn,?_⟩
  have h := gain (hf.image Prod.swap) (noncol_swap hn)
  have e : Prod.snd '' (Prod.swap '' A) = Prod.fst '' A := by rw [Set.image_image]; rfl
  rw [e, ← swap_added, tr_swap A hf, tr_swap _ (hf.add ((Set.finite_singleton 0).prod hu))] at h
  exact h

/-- Each new axis level contributes according to the number of occupied transverse lines. -/
theorem grid_growth {A : Set (ℝ × ℝ)} (hf : A.Finite) (hn : ¬ Collinear ℝ A)
    {U V : Set ℝ} (hu : U.Finite) (hv : V.Finite) (hU : 2 ≤ U.ncard) (hV : 2 ≤ V.ncard) :
    tr A + 2 * ((U.ncard:ℝ)-1) * (((Prod.snd '' A).ncard:ℝ)-1)
      + 2 * ((V.ncard:ℝ)-1) * (((Prod.fst '' A).ncard:ℝ)-1)
      + 2 * ((U.ncard:ℝ)-1) * ((V.ncard:ℝ)-1) ≤ tr (A + (U ×ˢ V)) := by
  have hw := (coordinate_counts hf hn).1
  have q : (2:ℝ) ≤ V.ncard := by exact_mod_cast hV
  let K := A + (U ×ˢ ({0} : Set ℝ))
  have kf : K.Finite := hf.add (hu.prod (Set.finite_singleton _))
  have ku : U.Nonempty := (Set.ncard_pos hu).mp (by omega)
  have kn : ¬ Collinear ℝ K := sum_noncollinear hn (ku.prod (Set.singleton_nonempty 0))
  have e : Prod.fst '' K = (Prod.fst '' A) + U := by
    ext x
    constructor
    · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
      exact ⟨a.1,⟨a,ha,rfl⟩,b.1,hb.1,rfl⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,u,hu,rfl⟩
      exact ⟨a+(u,0),⟨a,ha,(u,0),⟨hu,rfl⟩,rfl⟩,rfl⟩
  have grow := line_sum (Prod.fst '' A) U (hf.image _) hu hw hU
  rw [← e] at grow
  have kg := (axis_growth A U hf hu hn hU).1
  have vg := (axis_growth K V kf hv kn hV).2
  change _ ≤ tr K at kg
  have eqSum : K + (({0}:Set ℝ) ×ˢ V) = A + (U ×ˢ V) := by
    simp only [K, add_assoc, Set.prod_add_prod_comm, Set.singleton_zero, add_zero, zero_add]
  rw [eqSum] at vg
  nlinarith [mul_nonneg (sub_nonneg.mpr grow) (show 0 ≤ (V.ncard:ℝ)-1 by linarith)]

theorem one_grid {A : Set (ℝ × ℝ)} (hf : A.Finite) (hn : ¬ Collinear ℝ A)
    {U V : Set ℝ} (hu : U.Finite) (hv : V.Finite) (hU : 2 ≤ U.ncard) (hV : 2 ≤ V.ncard) :
    Real.sqrt (tr A) + Real.sqrt (tr (U ×ˢ V)) ≤ Real.sqrt (tr (A + (U ×ˢ V))) := by
  obtain ⟨hw,hh⟩ := coordinate_counts hf hn
  have w : (2:ℝ) ≤ (Prod.fst '' A).ncard := by exact_mod_cast hw
  have h : (2:ℝ) ≤ (Prod.snd '' A).ncard := by exact_mod_cast hh
  have p : (2:ℝ) ≤ U.ncard := by exact_mod_cast hU
  have q : (2:ℝ) ≤ V.ncard := by exact_mod_cast hV
  have ac : (2:ℝ) ≤ A.ncard := by
    exact_mod_cast hw.trans (Set.ncard_image_le hf)
  have ht : 0 ≤ tr A := by
    rw [triangulation_count A hf]
    linarith [show (0:ℝ) ≤ (A ∩ interior (convexHull ℝ A)).ncard by positivity]
  rw [grid_count U V hu hv hU hV]
  apply grid_arithmetic (a := ((Prod.fst '' A).ncard:ℝ)-1) (b := ((Prod.snd '' A).ncard:ℝ)-1)
    (by linarith) (by linarith) (by linarith) (by linarith) ht (projection_bound hf hn)
  exact grid_growth hf hn hu hv hU hV

theorem tr_affine_image (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (A : Set (ℝ × ℝ)) :
    tr (e '' A) = tr A := by
  let h := (AffineEquiv.toContinuousAffineEquiv e).toHomeomorph
  have hull : e '' convexHull ℝ A = convexHull ℝ (e '' A) := e.toAffineMap.image_convexHull A
  have hi : e '' interior (convexHull ℝ A) = interior (e '' convexHull ℝ A) :=
    h.image_interior _
  have hb : e '' frontier (convexHull ℝ A) = frontier (e '' convexHull ℝ A) :=
    h.image_frontier _
  unfold tr
  rw [← hull, ← hi, ← hb, ← Set.image_inter e.injective, ← Set.image_inter e.injective,
    Set.ncard_image_of_injective _ e.injective, Set.ncard_image_of_injective _ e.injective]

theorem tr_linear_image (e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (A : Set (ℝ × ℝ)) :
    tr (e '' A) = tr A := tr_affine_image e.toAffineEquiv A

theorem collinear_affine_image_iff (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (A : Set (ℝ × ℝ)) :
    Collinear ℝ (e '' A) ↔ Collinear ℝ A := by
  rw [collinear_iff_finrank_le_one, collinear_iff_finrank_le_one]
  have h : Submodule.map e.linear.toLinearMap (vectorSpan ℝ A) = vectorSpan ℝ (e '' A) :=
    e.toAffineMap.map_vectorSpan
  rw [← h, e.linear.finrank_map_eq]

theorem affine_image_sum (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (A B : Set (ℝ × ℝ)) :
    e '' (A + B) = e.linear '' A + e '' B := by
  ext z
  constructor
  · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
    exact ⟨e.linear a,⟨a,ha,rfl⟩,e b,⟨b,hb,rfl⟩,(e.map_vadd b a).symm⟩
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨a+b,⟨a,ha,b,hb,rfl⟩,e.map_vadd b a⟩

theorem linear_image_sum (e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (A B : Set (ℝ × ℝ)) :
    e '' (A+B) = e '' A + e '' B := affine_image_sum e.toAffineEquiv A B

theorem affine_grid_of_coordinate_grid
    (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (A : Set (ℝ × ℝ)) (U V : Set ℝ)
    (hA : A.Finite) (hn : ¬ Collinear ℝ A)
    (hgrid : ∀ X : Set (ℝ × ℝ), X.Finite → ¬ Collinear ℝ X →
      Real.sqrt (tr X) + Real.sqrt (tr (U ×ˢ V)) ≤ Real.sqrt (tr (X + U ×ˢ V))) :
    Real.sqrt (tr A) + Real.sqrt (tr (e '' (U ×ˢ V))) ≤
      Real.sqrt (tr (A + e '' (U ×ˢ V))) := by
  let L := e.linear
  let X := L.symm '' A
  have hX : X.Finite := hA.image _
  have hNX : ¬ Collinear ℝ X :=
    fun hc => hn ((collinear_affine_image_iff L.symm.toAffineEquiv A).mp hc)
  have re : e.linear '' X = A := by
    ext a
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
      simpa [L] using ha
    · intro ha
      exact ⟨L.symm a,⟨a,ha,rfl⟩,L.apply_symm_apply _⟩
  have ts : tr (A + e '' (U ×ˢ V)) = tr (X + U ×ˢ V) := by
    rw [← re,← affine_image_sum,tr_affine_image]
  rw [ts,tr_affine_image,← tr_linear_image L.symm A]
  exact hgrid X hX hNX

/-- An arbitrary planar summand and an invertible affine image of a finite Cartesian grid. -/
theorem affine_grid (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (A : Set (ℝ × ℝ)) (U V : Set ℝ)
    (hf : A.Finite) (hn : ¬ Collinear ℝ A) (hu : U.Finite) (hv : V.Finite)
    (hc : 2 ≤ U.ncard) (hd : 2 ≤ V.ncard) :
    Real.sqrt (tr A) + Real.sqrt (tr (e '' (U ×ˢ V))) ≤ Real.sqrt (tr (A + e '' (U ×ˢ V))) :=
  affine_grid_of_coordinate_grid e A U V hf hn (fun _ h n => one_grid h n hu hv hc hd)

/-- Neither summand is an affine grid, and the first summand lies on its hull boundary. -/
def H1 : Prop := ∀ A B : Set (ℝ × ℝ), A.Finite → B.Finite →
    ¬ Collinear ℝ A → ¬ Collinear ℝ B →
    (¬ ∃ (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (U V : Set ℝ),
      U.Finite ∧ V.Finite ∧ 2 ≤ U.ncard ∧ 2 ≤ V.ncard ∧ A = e '' (U ×ˢ V)) →
    (¬ ∃ (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (U V : Set ℝ),
      U.Finite ∧ V.Finite ∧ 2 ≤ U.ncard ∧ 2 ≤ V.ncard ∧ B = e '' (U ×ˢ V)) →
    A ∩ interior (convexHull ℝ A) = ∅ →
    Real.sqrt (tr A) + Real.sqrt (tr B) ≤ Real.sqrt (tr (A+B))

/-- Neither summand is an affine grid, and both contain a point in the interior of their hull. -/
def H2 : Prop := ∀ A B : Set (ℝ × ℝ), A.Finite → B.Finite →
    ¬ Collinear ℝ A → ¬ Collinear ℝ B →
    (¬ ∃ (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (U V : Set ℝ),
      U.Finite ∧ V.Finite ∧ 2 ≤ U.ncard ∧ 2 ≤ V.ncard ∧ A = e '' (U ×ˢ V)) →
    (¬ ∃ (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (U V : Set ℝ),
      U.Finite ∧ V.Finite ∧ 2 ≤ U.ncard ∧ 2 ≤ V.ncard ∧ B = e '' (U ×ˢ V)) →
    (A ∩ interior (convexHull ℝ A)).Nonempty → (B ∩ interior (convexHull ℝ B)).Nonempty →
    Real.sqrt (tr A) + Real.sqrt (tr B) ≤ Real.sqrt (tr (A+B))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1812_04117.main := by
  intro hb hi A B hf hg hn hm
  change Real.sqrt (tr A) + Real.sqrt (tr B) ≤ Real.sqrt (tr (A+B))
  by_cases hA : ∃ (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (U V : Set ℝ),
      U.Finite ∧ V.Finite ∧ 2 ≤ U.ncard ∧ 2 ≤ V.ncard ∧ A = e '' (U ×ˢ V)
  · obtain ⟨e,U,V,hu,hv,hc,hd,he⟩ := hA
    have hs := affine_grid e B U V hg hm hu hv hc hd
    rwa [← he, add_comm (tr B).sqrt _, add_comm B A] at hs
  by_cases hB : ∃ (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (U V : Set ℝ),
      U.Finite ∧ V.Finite ∧ 2 ≤ U.ncard ∧ 2 ≤ V.ncard ∧ B = e '' (U ×ˢ V)
  · obtain ⟨e,U,V,hu,hv,hc,hd,he⟩ := hB
    have hs := affine_grid e A U V hf hn hu hv hc hd
    rwa [← he] at hs
  rcases (A ∩ interior (convexHull ℝ A)).eq_empty_or_nonempty with h | h
  · exact hb A B hf hg hn hm hA hB h
  rcases (B ∩ interior (convexHull ℝ B)).eq_empty_or_nonempty with k | k
  · have hs := hb B A hg hf hm hn hB hA k
    rwa [add_comm (tr B).sqrt _, add_comm B A] at hs
  exact hi A B hf hg hn hm hA hB h k

end OMA.R_arxiv_1812_04117_R1
