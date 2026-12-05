import OMAStatements.S_mo_342343

/-!
# Strictly expanding a subset of the rational order

THC asked MathOverflow question 342343. Chalu72 contributed the formal statement.
YCor pointed out the dense and codense special case. We prove the stronger
result for all infinite coinfinite subsets, using finite partial order matchings,
a local shift of an isolated sequence, and a finite stabilization of point types.
-/

namespace RatColor
open Set

def Rich (C : Set ℚ) (a b : ℚ) : Prop := (C ∩ Ioo a b).Infinite

def Clear (C : Set ℚ) (a b : ℚ) : Prop := ∀ ⦃x⦄, x ∈ Ioo a b → x ∉ C

def AccL (C : Set ℚ) (x : ℚ) : Prop := ∀ a < x, (C ∩ Ioo a x).Nonempty

def AccR (C : Set ℚ) (x : ℚ) : Prop := ∀ b > x, (C ∩ Ioo x b).Nonempty

def RichSplits (C : Set ℚ) : Prop :=
  ∀ ⦃a b⦄, Rich C a b → ∃ c ∈ Ioo a b, Rich C a c ∧ Rich C c b

def HasPatches (C : Set ℚ) : Prop :=
  ∀ ⦃a b⦄, a < b → ∃ u v, a ≤ u ∧ u < v ∧ v ≤ b ∧ Clear C u v

theorem Rich.lt {C : Set ℚ} {a b : ℚ} (h : Rich C a b) : a < b := by
  obtain ⟨_, hx⟩ := Set.Infinite.nonempty h
  exact hx.2.1.trans hx.2.2

theorem Rich.mono {C : Set ℚ} {a b u v : ℚ} (h : Rich C a b)
    (hu : u ≤ a) (hv : b ≤ v) : Rich C u v :=
  Set.Infinite.mono (fun _ hx => ⟨hx.1, Ioo_subset_Ioo hu hv hx.2⟩) h

theorem rich_three {C : Set ℚ} {a b : ℚ} (hs : RichSplits C) (h : Rich C a b) :
    ∃ u v, a < u ∧ u < v ∧ v < b ∧ Rich C a u ∧ Rich C u v ∧ Rich C v b := by
  obtain ⟨v, hv, left, right⟩ := hs h
  obtain ⟨u, hu, first, middle⟩ := hs left
  exact ⟨u, v, hu.1, hu.2, hv.2, first, middle, right⟩

abbrev ColorType := Bool × Bool × Bool

noncomputable def colorType (C : Set ℚ) (x : ℚ) : ColorType := by
  classical
  exact (decide (x ∈ C), decide (AccL C x), decide (AccR C x))

def Occurs (C : Set ℚ) (a b : ℚ) (t : ColorType) : Prop :=
  ∃ x ∈ Ioo a b, colorType C x = t

theorem Occurs.mono {C : Set ℚ} {a b u v : ℚ} {t : ColorType}
    (h : Occurs C a b t) (hu : u ≤ a) (hv : b ≤ v) : Occurs C u v t := by
  obtain ⟨x, hx, hc⟩ := h
  exact ⟨x, Ioo_subset_Ioo hu hv hx, hc⟩

def TypeStable (C : Set ℚ) (a b : ℚ) (t : ColorType) : Prop :=
  Occurs C a b t → ∀ ⦃u v⦄, a ≤ u → v ≤ b → Rich C u v → Occurs C u v t

def Stable (C : Set ℚ) (a b : ℚ) : Prop := ∀ t, TypeStable C a b t

private theorem stabilize_types (C : Set ℚ) (ts : Finset ColorType) {a b : ℚ} (h : Rich C a b) :
    ∃ u v, a ≤ u ∧ v ≤ b ∧ Rich C u v ∧ ∀ t ∈ ts, TypeStable C u v t := by
  classical
  induction ts using Finset.induction_on generalizing a b with
  | empty => exact ⟨a, b, le_rfl, le_rfl, h, by simp⟩
  | insert t ts _ ih =>
      by_cases canOmit : ∃ u v, a ≤ u ∧ v ≤ b ∧ Rich C u v ∧ ¬ Occurs C u v t
      · obtain ⟨u, v, hu, hv, hr, ho⟩ := canOmit
        obtain ⟨s, z, hs, hz, hrs, hts⟩ := ih hr
        refine ⟨s, z, hu.trans hs, hz.trans hv, hrs, fun t' ht' => ?_⟩
        rcases Finset.mem_insert.mp ht' with rfl | ht'
        · intro occ
          exact (ho (occ.mono hs hz)).elim
        · exact hts t' ht'
      · obtain ⟨u, v, hu, hv, hr, hts⟩ := ih h
        refine ⟨u, v, hu, hv, hr, fun t' ht' => ?_⟩
        rcases Finset.mem_insert.mp ht' with rfl | ht'
        · intro _ s z hs hz hrs
          by_contra absent
          exact canOmit ⟨s, z, hu.trans hs, hz.trans hv, hrs, absent⟩
        · exact hts t' ht'

theorem exists_stable {C : Set ℚ} {a b : ℚ} (h : Rich C a b) :
    ∃ u v, a ≤ u ∧ v ≤ b ∧ Rich C u v ∧ Stable C u v := by
  classical
  obtain ⟨u, v, hu, hv, hr, ht⟩ := stabilize_types C Finset.univ h
  exact ⟨u, v, hu, hv, hr, fun t => ht t (Finset.mem_univ t)⟩

structure PointOK (C : Set ℚ) (x y : ℚ) : Prop where
  color : x ∈ C → y ∈ C
  accL : AccL C x → AccL C y
  accR : AccR C x → AccR C y

theorem PointOK.refl (C : Set ℚ) (x : ℚ) : PointOK C x x := ⟨id, id, id⟩

theorem PointOK.of_type {C : Set ℚ} {x y : ℚ} (h : colorType C x = colorType C y) :
    PointOK C x y := by
  classical
  constructor
  · intro hx
    exact of_decide_eq_true (by simpa [colorType, hx] using (congrArg Prod.fst h).symm)
  · intro hx
    exact of_decide_eq_true (by simpa [colorType, hx] using (congrArg (fun p => p.2.1) h).symm)
  · intro hx
    exact of_decide_eq_true (by simpa [colorType, hx] using (congrArg (fun p => p.2.2) h).symm)

theorem Clear.mono {C : Set ℚ} {a b u v : ℚ} (h : Clear C a b)
    (hu : a ≤ u) (hv : v ≤ b) : Clear C u v := fun _ hx => h (Ioo_subset_Ioo hu hv hx)

theorem clear_iff {C : Set ℚ} {a b : ℚ} : Clear C a b ↔ ¬ (C ∩ Ioo a b).Nonempty := by
  constructor
  · rintro h ⟨x, hc, hx⟩
    exact h hx hc
  · intro h x hx hc
    exact h ⟨x, hc, hx⟩

theorem Clear.point {C : Set ℚ} {a b x : ℚ} (h : Clear C a b) (hx : x ∈ Ioo a b) :
    x ∉ C ∧ ∀ y, PointOK C x y := by
  refine ⟨h hx, fun y => ⟨fun xc => (h hx xc).elim, ?_, ?_⟩⟩
  · intro acc
    obtain ⟨z, hz⟩ := acc a hx.1
    exact (h ⟨hz.2.1, hz.2.2.trans hx.2⟩ hz.1).elim
  · intro acc
    obtain ⟨z, hz⟩ := acc b hx.2
    exact (h ⟨hx.1.trans hz.2.1, hz.2.2⟩ hz.1).elim

private theorem not_accR_of_finite {C : Set ℚ} {a b : ℚ} (hab : a < b)
    (h : (C ∩ Ioo a b).Finite) : ¬ AccR C a := by
  intro acc
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image (C ∩ Ioo a b) id h (acc b hab)
  obtain ⟨x, hx⟩ := acc m hm.2.1
  have hle : m ≤ x := hmin x ⟨hx.1, hx.2.1, hx.2.2.trans hm.2.2⟩
  exact (not_lt_of_ge hle) hx.2.2

private theorem not_accL_of_finite {C : Set ℚ} {a b : ℚ} (hab : a < b)
    (h : (C ∩ Ioo a b).Finite) : ¬ AccL C b := by
  intro acc
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image (C ∩ Ioo a b) id h (acc a hab)
  obtain ⟨x, hx⟩ := acc m hm.2.2
  have hle : x ≤ m := hmax x ⟨hx.1, hm.2.1.trans hx.2.1, hx.2.2⟩
  exact (not_lt_of_ge hle) hx.2.1

private theorem initial_patch {C : Set ℚ} {a b : ℚ} (hab : a < b) (h : ¬ AccR C a) :
    ∃ c, a < c ∧ c ≤ b ∧ Clear C a c := by
  classical
  obtain ⟨d, hd⟩ := not_forall.mp h
  obtain ⟨had, hc⟩ := Classical.not_imp.mp hd
  exact ⟨min d b, lt_min had hab, min_le_right _ _, (clear_iff.mpr hc).mono le_rfl (min_le_left _ _)⟩

private theorem final_patch {C : Set ℚ} {a b : ℚ} (hab : a < b) (h : ¬ AccL C b) :
    ∃ c, a ≤ c ∧ c < b ∧ Clear C c b := by
  classical
  obtain ⟨d, hd⟩ := not_forall.mp h
  obtain ⟨hdb, hc⟩ := Classical.not_imp.mp hd
  exact ⟨max d a, le_max_right _ _, max_lt hdb hab, (clear_iff.mpr hc).mono (le_max_left _ _) le_rfl⟩

structure Gap (C : Set ℚ) (a b u v : ℚ) : Prop where
  source_lt : a < b
  target_lt : u < v
  left : PointOK C a u
  right : PointOK C b v
  rich : (C ∩ Ioo a b).Nonempty → Rich C u v

theorem Gap.addSource {C : Set ℚ} {a b u v l r x : ℚ} (h : Gap C a b u v)
    (hs : RichSplits C) (stable : Stable C l r)
    (ha : l ≤ a) (hb : b ≤ r) (hu : l ≤ u) (hv : v ≤ r) (hx : x ∈ Ioo a b) :
    ∃ y, Gap C a x u y ∧ Gap C x b y v := by
  classical
  by_cases need : (C ∩ Ioo a b).Nonempty
  · obtain ⟨c, d, huc, hcd, hdv, first, middle, last⟩ := rich_three hs (h.rich need)
    have hxJ : x ∈ Ioo l r := Ioo_subset_Ioo ha hb hx
    obtain ⟨y, hy, eqType⟩ := stable (colorType C x) ⟨x, hxJ, rfl⟩
      (hu.trans huc.le) (hdv.le.trans hv) middle
    have ok := PointOK.of_type eqType.symm
    exact ⟨y, ⟨hx.1, huc.trans hy.1, h.left, ok, fun _ => first.mono le_rfl hy.1.le⟩,
      ⟨hx.2, hy.2.trans hdv, ok, h.right, fun _ => last.mono hy.2.le le_rfl⟩⟩
  · obtain ⟨y, huy, hyv⟩ := exists_between h.target_lt
    have hc := clear_iff.mpr need
    have ok := (hc.point hx).2 y
    exact ⟨y, ⟨hx.1, huy, h.left, ok, fun n => ((clear_iff.mp (hc.mono le_rfl hx.2.le)) n).elim⟩,
      ⟨hx.2, hyv, ok, h.right, fun n => ((clear_iff.mp (hc.mono hx.1.le le_rfl)) n).elim⟩⟩

theorem Gap.addTarget {C : Set ℚ} {a b u v y : ℚ} (h : Gap C a b u v)
    (patches : HasPatches C) (hy : y ∈ Ioo u v) :
    ∃ x, Gap C a x u y ∧ Gap C x b y v := by
  classical
  have finish (x : ℚ) (hx : x ∈ Ioo a b) (ok : PointOK C x y)
      (hcL : ¬ Rich C u y → Clear C a x) (hcR : ¬ Rich C y v → Clear C x b) :
      ∃ x, Gap C a x u y ∧ Gap C x b y v := by
    refine ⟨x, ⟨hx.1, hy.1, h.left, ok, ?_⟩, ⟨hx.2, hy.2, ok, h.right, ?_⟩⟩
    · intro need
      by_contra bad
      exact clear_iff.mp (hcL bad) need
    · intro need
      by_contra bad
      exact clear_iff.mp (hcR bad) need
  by_cases hrL : Rich C u y <;> by_cases hrR : Rich C y v
  · obtain ⟨c, d, hac, hcd, hdb, hc⟩ := patches h.source_lt
    obtain ⟨x, hcx, hxd⟩ := exists_between hcd
    exact finish x ⟨hac.trans_lt hcx, hxd.trans_le hdb⟩ ((hc.point ⟨hcx, hxd⟩).2 y)
      (fun bad => (bad hrL).elim) (fun bad => (bad hrR).elim)
  · have hb : ¬ AccL C b := fun acc => not_accL_of_finite hy.2 (not_not.mp hrR) (h.right.accL acc)
    obtain ⟨c, hac, hcb, hc⟩ := final_patch h.source_lt hb
    obtain ⟨x, hcx, hxb⟩ := exists_between hcb
    exact finish x ⟨hac.trans_lt hcx, hxb⟩ ((hc.point ⟨hcx, hxb⟩).2 y)
      (fun bad => (bad hrL).elim) (fun _ => hc.mono hcx.le le_rfl)
  · have ha : ¬ AccR C a := fun acc => not_accR_of_finite hy.1 (not_not.mp hrL) (h.left.accR acc)
    obtain ⟨c, hac, hcb, hc⟩ := initial_patch h.source_lt ha
    obtain ⟨x, hax, hxc⟩ := exists_between hac
    exact finish x ⟨hax, hxc.trans_le hcb⟩ ((hc.point ⟨hax, hxc⟩).2 y)
      (fun _ => hc.mono le_rfl hxc.le) (fun bad => (bad hrR).elim)
  · have fl : (C ∩ Ioo u y).Finite := not_not.mp hrL
    have fr : (C ∩ Ioo y v).Finite := not_not.mp hrR
    have finite : (C ∩ Ioo u v).Finite := by
      apply ((fl.union fr).union (finite_singleton y)).subset
      intro z hz
      rcases lt_trichotomy z y with hzL | rfl | hzR
      · exact Or.inl (Or.inl ⟨hz.1, hz.2.1, hzL⟩)
      · exact Or.inr (mem_singleton _)
      · exact Or.inl (Or.inr ⟨hz.1, hzR, hz.2.2⟩)
    have hc : Clear C a b := clear_iff.mpr (fun n => h.rich n finite)
    obtain ⟨x, hax, hxb⟩ := exists_between h.source_lt
    exact finish x ⟨hax, hxb⟩ ((hc.point ⟨hax, hxb⟩).2 y)
      (fun _ => hc.mono le_rfl hxb.le) (fun _ => hc.mono hax.le le_rfl)

theorem initial_witness {C : Set ℚ} {l r : ℚ}
    (patches : HasPatches C) (hs : RichSplits C) (hr : Rich C l r) :
    ∃ x y, x ∉ C ∧ y ∈ C ∧ Gap C l x l y ∧ Gap C x r y r := by
  obtain ⟨c, d, hlc, hcd, hdr, hc⟩ := patches hr.lt
  obtain ⟨x, hcx, hxd⟩ := exists_between hcd
  obtain ⟨u, v, hlu, _, hvr, first, middle, last⟩ := rich_three hs hr
  obtain ⟨y, hy⟩ := Set.Infinite.nonempty middle
  have safe := hc.point ⟨hcx, hxd⟩
  exact ⟨x, y, safe.1, hy.1,
    ⟨hlc.trans_lt hcx, hlu.trans hy.2.1, PointOK.refl C l, safe.2 y,
      fun _ => first.mono le_rfl hy.2.1.le⟩,
    ⟨hxd.trans_le hdr, hy.2.2.trans hvr, safe.2 y, PointOK.refl C r,
      fun _ => last.mono hy.2.2.le le_rfl⟩⟩

end RatColor

namespace RatBackForth
open Set

/-- A finite increasing partial matching, represented by successive cuts of paired gaps. -/
inductive Tree (P : ℚ → ℚ → Prop) (G : ℚ → ℚ → ℚ → ℚ → Prop) : ℚ → ℚ → ℚ → ℚ → Type
  | leaf {a b u v} (h : G a b u v) : Tree P G a b u v
  | split {a b u v} (x y : ℚ) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo u v) (p : P x y)
      (left : Tree P G a x u y) (right : Tree P G x b y v) : Tree P G a b u v

namespace Tree
variable {P : ℚ → ℚ → Prop} {G : ℚ → ℚ → ℚ → ℚ → Prop} {a b u v : ℚ}

def rel : {a b u v : ℚ} → Tree P G a b u v → ℚ → ℚ → Prop
  | _, _, _, _, .leaf _, _, _ => False
  | _, _, _, _, .split x y _ _ _ left right, s, t => (s = x ∧ t = y) ∨ left.rel s t ∨ right.rel s t

theorem info (T : Tree P G a b u v) {s t : ℚ} (h : T.rel s t) :
    s ∈ Ioo a b ∧ t ∈ Ioo u v ∧ P s t := by
  induction T with
  | leaf => exact False.elim h
  | split x y hx hy hp L R ihl ihr =>
    rcases h with ⟨rfl,rfl⟩ | hl | hr
    · exact ⟨hx,hy,hp⟩
    · obtain ⟨hs,ht,hp'⟩ := ihl hl
      exact ⟨⟨hs.1,hs.2.trans hx.2⟩,⟨ht.1,ht.2.trans hy.2⟩,hp'⟩
    · obtain ⟨hs,ht,hp'⟩ := ihr hr
      exact ⟨⟨hx.1.trans hs.1,hs.2⟩,⟨hy.1.trans ht.1,ht.2⟩,hp'⟩

theorem compare (T : Tree P G a b u v) {s t s' t' : ℚ} (h : T.rel s t) (h' : T.rel s' t') :
    s < s' ↔ t < t' := by
  induction T with
  | leaf => exact False.elim h
  | split x y hx hy hp L R ihl ihr =>
    rcases h with ⟨rfl,rfl⟩ | hl | hr
    · rcases h' with ⟨rfl,rfl⟩ | hl' | hr'
      · simp
      · obtain ⟨hs,ht,_⟩ := L.info hl'; exact iff_of_false (not_lt_of_ge hs.2.le) (not_lt_of_ge ht.2.le)
      · obtain ⟨hs,ht,_⟩ := R.info hr'; exact iff_of_true hs.1 ht.1
    · obtain ⟨hs,ht,_⟩ := L.info hl
      rcases h' with ⟨rfl,rfl⟩ | hl' | hr'
      · exact iff_of_true hs.2 ht.2
      · exact ihl hl hl'
      · obtain ⟨hs',ht',_⟩ := R.info hr'; exact iff_of_true (hs.2.trans hs'.1) (ht.2.trans ht'.1)
    · obtain ⟨hs,ht,_⟩ := R.info hr
      rcases h' with ⟨rfl,rfl⟩ | hl' | hr'
      · exact iff_of_false (not_lt_of_ge hs.1.le) (not_lt_of_ge ht.1.le)
      · obtain ⟨hs',ht',_⟩ := L.info hl'
        exact iff_of_false (not_lt_of_ge (hs'.2.trans hs.1).le) (not_lt_of_ge (ht'.2.trans ht.1).le)
      · exact ihr hr hr'

end Tree

/-- Interpolate one more pair in a leaf, in either enumeration direction. -/
def Extension (P : ℚ → ℚ → Prop) (G : ℚ → ℚ → ℚ → ℚ → Prop) (l r : ℚ) (back : Bool) :=
  ∀ a b u v, l ≤ a → b ≤ r → l ≤ u → v ≤ r → a < b → u < v → G a b u v →
    ∀ q, (if back then q ∈ Ioo u v else q ∈ Ioo a b) →
      ∃ x y, (if back then y = q else x = q) ∧ x ∈ Ioo a b ∧ y ∈ Ioo u v ∧
        P x y ∧ G a x u y ∧ G x b y v

namespace Tree
variable {P : ℚ → ℚ → Prop} {G : ℚ → ℚ → ℚ → ℚ → Prop} {l r a b u v : ℚ}

def Extends (T T' : Tree P G a b u v) := ∀ x y, T.rel x y → T'.rel x y

theorem insert {back : Bool} (extend : Extension P G l r back) (T : Tree P G a b u v)
    (ha : l ≤ a) (hb : b ≤ r) (hu : l ≤ u) (hv : v ≤ r) (hab : a < b) (huv : u < v)
    (q : ℚ) (hq : if back then q ∈ Ioo u v else q ∈ Ioo a b) :
    ∃ T', T.Extends T' ∧ ∃ x y, (if back then y = q else x = q) ∧ T'.rel x y := by
  induction T with
  | leaf h =>
    obtain ⟨x,y,he,hx,hy,hp,hl,hr⟩ := extend _ _ _ _ ha hb hu hv hab huv h q hq
    exact ⟨.split x y hx hy hp (.leaf hl) (.leaf hr), fun _ _ h' => False.elim h', x,y,he,Or.inl ⟨rfl,rfl⟩⟩
  | @split a b u v x y hx hy hp L R ihl ihr =>
    let z := if back then y else x
    rcases lt_trichotomy q z with hlt | heq | hgt
    · have hs : if back then q ∈ Ioo u y else q ∈ Ioo a x := by
        cases back <;> simp_all [z, Set.mem_Ioo]
      obtain ⟨L',hle,s,t,hst,hrel⟩ := ihl ha (hx.2.le.trans hb) hu (hy.2.le.trans hv) hx.1 hy.1 hs
      refine ⟨.split x y hx hy hp L' R, ?_, s,t,hst,Or.inr (Or.inl hrel)⟩
      intro s t h; rcases h with hc | hl | hr
      · exact Or.inl hc
      · exact Or.inr (Or.inl (hle _ _ hl))
      · exact Or.inr (Or.inr hr)
    · exact ⟨.split x y hx hy hp L R, fun _ _ h => h, x,y,by cases back <;> simpa [z] using heq.symm,Or.inl ⟨rfl,rfl⟩⟩
    · have hs : if back then q ∈ Ioo y v else q ∈ Ioo x b := by
        cases back <;> simp_all [z, Set.mem_Ioo]
      obtain ⟨R',hre,s,t,hst,hrel⟩ := ihr (ha.trans hx.1.le) hb (hu.trans hy.1.le) hv hx.2 hy.2 hs
      refine ⟨.split x y hx hy hp L R', ?_, s,t,hst,Or.inr (Or.inr hrel)⟩
      intro s t h; rcases h with hc | hl | hr
      · exact Or.inl hc
      · exact Or.inr (Or.inl hl)
      · exact Or.inr (Or.inr (hre _ _ hr))

end Tree
end RatBackForth

namespace RatBackForth
open Set

private theorem completeTrees {P : ℚ → ℚ → Prop} {G : ℚ → ℚ → ℚ → ℚ → Prop}
    {l r x₀ y₀ : ℚ} (S : Tree P G l r l r) (seed : S.rel x₀ y₀)
    (forth : Extension P G l r false) (back : Extension P G l r true) :
    ∃ e : ℚ ≃o ℚ, e x₀ = y₀ ∧ (∀ x, x ∉ Ioo l r → e x = x) ∧
      ∀ x ∈ Ioo l r, P x (e x) := by
  classical
  have hi := S.info seed
  have hlr := hi.1.1.trans hi.1.2
  let I := Ioo l r
  have : Nonempty I := ⟨⟨x₀, hi.1⟩⟩
  obtain ⟨enum, onto⟩ := exists_surjective_nat I
  have step (T : Tree P G l r l r) (q : I) :
      ∃ U, T.Extends U ∧ (∃ y, U.rel q.val y) ∧ ∃ x, U.rel x q.val := by
    obtain ⟨T', hT, x, y, he, hxy⟩ := T.insert forth le_rfl le_rfl le_rfl le_rfl hlr hlr q.val q.property
    change x = q.val at he
    subst x
    obtain ⟨U, hU, z, w, he, hzw⟩ := T'.insert back le_rfl le_rfl le_rfl le_rfl hlr hlr q.val q.property
    change w = q.val at he
    subst w
    exact ⟨U, fun s t h => hU s t (hT s t h), ⟨y, hU _ _ hxy⟩, z, hzw⟩
  let C : ℕ → Tree P G l r l r := Nat.rec S (fun n T => (step T (enum n)).choose)
  have more (n : ℕ) : (C n).Extends (C (n+1)) ∧
      (∃ y, (C (n+1)).rel (enum n).val y) ∧ ∃ x, (C (n+1)).rel x (enum n).val :=
    (step (C n) (enum n)).choose_spec
  have onwards {m n : ℕ} (h : m ≤ n) : (C m).Extends (C n) := by
    induction n, h using Nat.le_induction with
    | base => exact fun _ _ h => h
    | succ n _ ih => exact fun x y h => (more n).1 x y (ih x y h)
  let R (x y : ℚ) := ∃ n, (C n).rel x y
  have info {x y : ℚ} (h : R x y) : x ∈ I ∧ y ∈ I ∧ P x y := by
    obtain ⟨n, hn⟩ := h
    exact (C n).info hn
  have compare {x y z w : ℚ} (h : R x y) (h' : R z w) : x < z ↔ y < w := by
    obtain ⟨n, hn⟩ := h
    obtain ⟨m, hm⟩ := h'
    exact (C (max n m)).compare (onwards (le_max_left n m) _ _ hn)
      (onwards (le_max_right n m) _ _ hm)
  have unique {x y w : ℚ} (h : R x y) (h' : R x w) : y = w := by
    exact le_antisymm (le_of_not_gt (fun hw => (lt_irrefl x) ((compare h' h).mpr hw)))
      (le_of_not_gt (fun hy => (lt_irrefl x) ((compare h h').mpr hy)))
  have domain (x : ℚ) (hx : x ∈ I) : ∃ y, R x y := by
    obtain ⟨n, he⟩ := onto ⟨x, hx⟩
    obtain ⟨y, hy⟩ := (more n).2.1
    exact ⟨y, n+1, by simpa only [he] using hy⟩
  have range (y : ℚ) (hy : y ∈ I) : ∃ x, R x y := by
    obtain ⟨n, he⟩ := onto ⟨y, hy⟩
    obtain ⟨x, hx⟩ := (more n).2.2
    exact ⟨x, n+1, by simpa only [he] using hx⟩
  let f (x : ℚ) := if hx : x ∈ I then (domain x hx).choose else x
  have graph {x : ℚ} (hx : x ∈ I) : R x (f x) := by
    simpa only [f, dif_pos hx] using (domain x hx).choose_spec
  have outside (x : ℚ) (hx : x ∉ I) : f x = x := by simp [f, hx]
  have upward : StrictMono f := by
    intro x z hxz
    by_cases hx : x ∈ I <;> by_cases hz : z ∈ I
    · exact (compare (graph hx) (graph hz)).mp hxz
    · rw [outside z hz]
      have h' := (info (graph hx)).2.1
      change l < x ∧ x < r at hx
      change ¬ (l < z ∧ z < r) at hz
      exact h'.2.trans_le (le_of_not_gt fun h => hz ⟨hx.1.trans hxz, h⟩)
    · rw [outside x hx]
      have h' := (info (graph hz)).2.1
      change l < z ∧ z < r at hz
      change ¬ (l < x ∧ x < r) at hx
      exact lt_of_le_of_lt (le_of_not_gt fun h => hx ⟨h, hxz.trans hz.2⟩) h'.1
    · simpa only [outside x hx, outside z hz] using hxz
  have surj : Function.Surjective f := by
    intro y
    by_cases hy : y ∈ I
    · obtain ⟨x, hxy⟩ := range y hy
      exact ⟨x, unique (graph (info hxy).1) hxy⟩
    · exact ⟨y, outside y hy⟩
  exact ⟨upward.orderIsoOfSurjective f surj, unique (graph hi.1) ⟨0, seed⟩, outside,
    fun x hx => (info (graph hx)).2.2⟩

/-- Complete a seeded interval matching by alternate extensions in the two directions. -/
theorem seeded {P : ℚ → ℚ → Prop} {G : ℚ → ℚ → ℚ → ℚ → Prop}
    {l r x₀ y₀ : ℚ} (hx : x₀ ∈ Ioo l r) (hy : y₀ ∈ Ioo l r) (hp : P x₀ y₀)
    (hl : G l x₀ l y₀) (hr : G x₀ r y₀ r)
    (forth : ∀ a b u v, l ≤ a → b ≤ r → l ≤ u → v ≤ r → a < b → u < v → G a b u v →
      ∀ x ∈ Ioo a b, ∃ y ∈ Ioo u v, P x y ∧ G a x u y ∧ G x b y v)
    (back : ∀ a b u v, l ≤ a → b ≤ r → l ≤ u → v ≤ r → a < b → u < v → G a b u v →
      ∀ y ∈ Ioo u v, ∃ x ∈ Ioo a b, P x y ∧ G a x u y ∧ G x b y v) :
    ∃ e : ℚ ≃o ℚ, e x₀ = y₀ ∧ (∀ x, x ∉ Ioo l r → e x = x) ∧
      ∀ x ∈ Ioo l r, P x (e x) := by
  let T : Tree P G l r l r := .split x₀ y₀ hx hy hp (.leaf hl) (.leaf hr)
  apply completeTrees T (show T.rel x₀ y₀ from Or.inl ⟨rfl,rfl⟩)
  · intro a b u v ha hb hu hv hab huv hg x hxi
    obtain ⟨y, hyi, hp', hl', hr'⟩ := forth a b u v ha hb hu hv hab huv hg x hxi
    exact ⟨x, y, rfl, hxi, hyi, hp', hl', hr'⟩
  · intro a b u v ha hb hu hv hab huv hg y hyi
    obtain ⟨x, hxi, hp', hl', hr'⟩ := back a b u v ha hb hu hv hab huv hg y hyi
    exact ⟨x, y, rfl, hxi, hyi, hp', hl', hr'⟩

end RatBackForth

/-! Ordered interval shifts on the rationals for MathOverflow 342343. -/
namespace MO342343DiscreteShift

open Set

section Patch

variable {α : Type*} [LinearOrder α]

/-- The half-open interval between consecutive breakpoints. -/
def slab (p : ℕ → α) (n : ℕ) : Set α := Ico (p n) (p (n+1))

private theorem slab_index_le {p : ℕ → α} (hp : StrictMono p) {n m : ℕ} {x y : α}
    (hx : x ∈ slab p n) (hy : y ∈ slab p m) (xy : x ≤ y) : n ≤ m := by
  by_contra h
  have step : m+1 ≤ n := by omega
  exact hy.2.not_ge ((hp.monotone step).trans (hx.1.trans xy))

private theorem some_slab_iff {p : ℕ → α} (hp : StrictMono p) (x : α) :
    (∃ n, x ∈ slab p n) ↔ p 0 ≤ x ∧ ∃ m, x < p m := by
  constructor
  · rintro ⟨n, hx⟩
    exact ⟨(hp.monotone (Nat.zero_le n)).trans hx.1, n+1, hx.2⟩
  · rintro ⟨low, existsAbove⟩
    let m := Nat.find existsAbove
    have upper : x < p m := Nat.find_spec existsAbove
    have pos : 0 < m := by
      by_contra h
      have eq : m = 0 := by omega
      exact (eq ▸ upper).not_ge low
    have prev : m - 1 < m := by omega
    have eq : m - 1 + 1 = m := by omega
    refine ⟨m-1, le_of_not_gt (Nat.find_min existsAbove prev), ?_⟩
    show x < p (m - 1 + 1)
    simpa only [eq] using upper

open scoped Classical in
private noncomputable def patch {p q : ℕ → α}
    (pieces : ∀ n, slab p n ≃o slab q n) (x : α) : α :=
  if h : ∃ n, x ∈ slab p n then
    (pieces h.choose ⟨x, h.choose_spec⟩).val
  else x

private theorem patch_at {p q : ℕ → α} (hp : StrictMono p)
    (pieces : ∀ n, slab p n ≃o slab q n) {n : ℕ} {x : α} (hx : x ∈ slab p n) :
    patch pieces x = (pieces n ⟨x,hx⟩).val := by
  classical
  have any : ∃ i, x ∈ slab p i := ⟨n, hx⟩
  have same : any.choose = n := le_antisymm
    (slab_index_le hp any.choose_spec hx le_rfl) (slab_index_le hp hx any.choose_spec le_rfl)
  unfold patch
  rw [dif_pos any]
  cases same
  rfl

private theorem patch_outside {p q : ℕ → α}
    (pieces : ∀ n, slab p n ≃o slab q n) {x : α} (hx : ¬ ∃ n, x ∈ slab p n) :
    patch pieces x = x := by
  classical
  simp only [patch, dif_neg hx]

/-- Patch corresponding half-open intervals and fix their common exterior.
The strict breakpoints need a common first point and a common upper cut. -/
theorem exists_patch_orderIso {p q : ℕ → α} (hp : StrictMono p) (hq : StrictMono q)
    (first : p 0 = q 0) (cut : ∀ x : α, (∃ n, x < p n) ↔ ∃ n, x < q n)
    (pieces : ∀ n, slab p n ≃o slab q n) :
    ∃ e : α ≃o α,
      (∀ n (x : slab p n), e x.val = (pieces n x).val) ∧
      ∀ x, (¬ ∃ n, x ∈ slab p n) → e x = x := by
  have support (x : α) : (∃ n, x ∈ slab p n) ↔ ∃ n, x ∈ slab q n := by
    rw [some_slab_iff hp, some_slab_iff hq, first, cut]
  have mono : StrictMono (patch pieces) := by
    intro x y xy
    by_cases hx : ∃ n, x ∈ slab p n
    · obtain ⟨i, xi⟩ := hx
      rw [patch_at hp pieces xi]
      by_cases hy : ∃ n, y ∈ slab p n
      · obtain ⟨j, yj⟩ := hy
        rw [patch_at hp pieces yj]
        rcases lt_or_eq_of_le (slab_index_le hp xi yj xy.le) with small | rfl
        · exact (pieces i ⟨x,xi⟩).property.2.trans_le
            ((hq.monotone (by omega : i+1 ≤ j)).trans (pieces j ⟨y,yj⟩).property.1)
        · exact (pieces i).strictMono (show (⟨x,xi⟩ : slab p i) < ⟨y,yj⟩ from xy)
      · rw [patch_outside pieces hy]
        have ylow : q 0 ≤ y := (first.symm.le.trans (hp.monotone (Nat.zero_le i))).trans
          (xi.1.trans xy.le)
        have yhigh : q (i+1) ≤ y := by
          apply le_of_not_gt
          intro top
          exact hy ((support y).mpr ((some_slab_iff hq y).mpr ⟨ylow,i+1,top⟩))
        exact (pieces i ⟨x,xi⟩).property.2.trans_le yhigh
    · rw [patch_outside pieces hx]
      by_cases hy : ∃ n, y ∈ slab p n
      · obtain ⟨j, yj⟩ := hy
        rw [patch_at hp pieces yj]
        have xlow : x < p 0 := by
          apply lt_of_not_ge
          intro lower
          exact hx ((some_slab_iff hp x).mpr ⟨lower,j+1,xy.trans yj.2⟩)
        exact (xlow.trans_le (first.le.trans (hq.monotone (Nat.zero_le j)))).trans_le
          (pieces j ⟨y,yj⟩).property.1
      · simpa only [patch_outside pieces hy] using xy
  have onto : Function.Surjective (patch pieces) := by
    intro y
    by_cases hy : ∃ n, y ∈ slab q n
    · obtain ⟨i, yi⟩ := hy
      let x := (pieces i).symm ⟨y,yi⟩
      refine ⟨x.val, ?_⟩
      rw [patch_at hp pieces x.property]
      exact congrArg Subtype.val ((pieces i).apply_symm_apply ⟨y,yi⟩)
    · exact ⟨y, patch_outside pieces (fun hyp => hy ((support y).mp hyp))⟩
  let e := mono.orderIsoOfSurjective (patch pieces) onto
  have apply_e (x : α) : e x = patch pieces x := rfl
  exact ⟨e, fun n x => (apply_e _).trans (patch_at hp pieces x.property),
    fun x hx => (apply_e x).trans (patch_outside pieces hx)⟩

end Patch

private noncomputable def affine (a b c d : ℚ) (hab : a < b) (hcd : c < d) : ℚ ≃o ℚ :=
  ((OrderIso.addRight (-a)).trans
    (OrderIso.mulLeft₀ ((d-c)/(b-a)) (div_pos (sub_pos.mpr hcd) (sub_pos.mpr hab)))).trans
    (OrderIso.addRight c)

private theorem affine_first (a b c d : ℚ) (hab : a < b) (hcd : c < d) :
    affine a b c d hab hcd a = c := by
  simp [affine]

private theorem affine_last (a b c d : ℚ) (hab : a < b) (hcd : c < d) :
    affine a b c d hab hcd b = d := by
  change (d-c)/(b-a) * (b + -a) + c = d
  rw [← sub_eq_add_neg, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
  ring

private noncomputable def affineSlab (a b c d : ℚ) (hab : a < b) (hcd : c < d) :
    Ico a b ≃o Ico c d := by
  let f := affine a b c d hab hcd
  have first : f a = c := affine_first a b c d hab hcd
  have last : f b = d := affine_last a b c d hab hcd
  refine
    { toFun := fun x => ⟨f x.val, ?_⟩
      invFun := fun y => ⟨f.symm y.val, ?_⟩
      left_inv := fun x => Subtype.ext (f.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (f.apply_symm_apply y.val)
      map_rel_iff' := fun {_ _} => f.le_iff_le }
  · exact ⟨first ▸ f.monotone x.property.1, last ▸ f.strictMono x.property.2⟩
  · refine ⟨f.le_iff_le.mp ?_, f.lt_iff_lt.mp ?_⟩
    · simpa only [first, f.apply_symm_apply] using y.property.1
    · simpa only [last, f.apply_symm_apply] using y.property.2

private def breaks (l : ℚ) (x : ℕ → ℚ) : ℕ → ℚ
  | 0 => l
  | n+1 => x n

private theorem breaks_strict (l : ℚ) (x : ℕ → ℚ) (hs : StrictMono x) (hl : l < x 0) :
    StrictMono (breaks l x) := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero => exact hl
  | succ n => exact hs (Nat.lt_succ_self n)

/-- An increasing arm of a set can be shifted by one with an order
automorphism supported between the left buffer and the upper cut of the arm. -/
theorem exists_supported_shift (C : Set ℚ) (l : ℚ) (x : ℕ → ℚ) (strict : StrictMono x)
    (start : l < x 0) (points : ∀ n, x n ∈ C)
    (covers : ∀ z ∈ C, l < z → (∃ n, z < x n) → ∃ n, x n = z) :
    ∃ e : ℚ ≃o ℚ, (∀ n, e (x n) = x (n+1)) ∧ e '' C ⊆ C ∧ x 0 ∉ e '' C ∧
      ∀ z, (z ≤ l ∨ ∀ n, x n ≤ z) → e z = z := by
  let p := breaks l x
  let q := breaks l (fun n => x (n+1))
  have hp : StrictMono p := breaks_strict l x strict start
  have hq : StrictMono q := breaks_strict l _ (fun _ _ h => strict (Nat.succ_lt_succ h))
    (start.trans (strict (Nat.lt_succ_self 0)))
  have cut (z : ℚ) : (∃ n, z < p n) ↔ ∃ n, z < q n := by
    constructor
    · rintro ⟨n, h⟩
      cases n with
      | zero => exact ⟨0,h⟩
      | succ n => exact ⟨n+1, h.trans (strict (Nat.lt_succ_self n))⟩
    · rintro ⟨n, h⟩
      cases n with
      | zero => exact ⟨0,h⟩
      | succ n => exact ⟨n+2,h⟩
  let pieces (n : ℕ) : slab p n ≃o slab q n :=
    affineSlab _ _ _ _ (hp (Nat.lt_succ_self n)) (hq (Nat.lt_succ_self n))
  obtain ⟨e, inside, outside⟩ := exists_patch_orderIso hp hq rfl cut pieces
  have moves (n : ℕ) : e (x n) = x (n+1) := by
    have mem : x n ∈ slab p (n+1) := ⟨le_rfl,strict (Nat.lt_succ_self n)⟩
    exact (inside (n+1) ⟨x n,mem⟩).trans (affine_first _ _ _ _ _ _)
  have fixes : e l = l := by
    have mem : l ∈ slab p 0 := ⟨le_rfl,start⟩
    exact (inside 0 ⟨l,mem⟩).trans (affine_first _ _ _ _ _ _)
  refine ⟨e, moves, ?_, ?_, ?_⟩
  · rintro _ ⟨z,zc,rfl⟩
    by_cases some : ∃ n, z ∈ slab p n
    · obtain ⟨low, n, above⟩ := (some_slab_iff hp z).mp some
      rcases lt_or_eq_of_le (show l ≤ z from low) with strictLow | eq
      · have pole : ∃ i, z < x i := by
          cases n with
          | zero => exact False.elim (strictLow.not_ge above.le)
          | succ n => exact ⟨n,above⟩
        obtain ⟨i,rfl⟩ := covers z zc strictLow pole
        rw [moves]
        exact points _
      · subst z
        simpa only [fixes] using zc
    · rwa [outside z some]
  · rintro ⟨z,zc,eq⟩
    have lower : l < z := e.lt_iff_lt.mp (by rw [fixes,eq]; exact start)
    have upper : z < x 0 := e.lt_iff_lt.mp (by rw [eq,moves]; exact strict (Nat.lt_succ_self _))
    obtain ⟨i,hi⟩ := covers z zc lower ⟨0,upper⟩
    exact upper.not_ge (hi ▸ strict.monotone (Nat.zero_le i))
  · intro z region
    rcases region with low | high
    · rcases lt_or_eq_of_le low with below | rfl
      · exact outside z (fun member => below.not_ge ((some_slab_iff hp z).mp member).1)
      · exact fixes
    · apply outside z
      intro member
      obtain ⟨_,m,above⟩ := (some_slab_iff hp z).mp member
      cases m with
      | zero => exact (not_lt_of_ge (show l ≤ z from start.le.trans (high 0))) above
      | succ n => exact (not_lt_of_ge (high n)) above

theorem exists_shift (C : Set ℚ) (l : ℚ) (x : ℕ → ℚ) (strict : StrictMono x)
    (start : l < x 0) (points : ∀ n, x n ∈ C)
    (covers : ∀ z ∈ C, l < z → (∃ n, z < x n) → ∃ n, x n = z) :
    ∃ e : ℚ ≃o ℚ, (∀ n, e (x n) = x (n+1)) ∧ e '' C ⊆ C ∧ x 0 ∉ e '' C := by
  obtain ⟨e, step, kept, missing, _⟩ := exists_supported_shift C l x strict start points covers
  exact ⟨e,step,kept,missing⟩

section Enumeration

variable {α : Type*} [LinearOrder α]

private theorem finite_prefix_le {S : Set α}
    (prefixFinite : ∀ x ∈ S, (S ∩ Iio x).Finite) {x : α} (hx : x ∈ S) :
    (S ∩ Iic x).Finite := by
  apply ((prefixFinite x hx).insert x).subset
  intro y hy
  rcases lt_or_eq_of_le hy.2 with lower | eq
  · exact mem_insert_of_mem _ ⟨hy.1, lower⟩
  · exact eq.symm ▸ mem_insert _ _

private theorem least_of_finite_prefix {S T : Set α}
    (prefixFinite : ∀ x ∈ S, (S ∩ Iio x).Finite) (sub : T ⊆ S) (nonempty : T.Nonempty) :
    ∃ x ∈ T, ∀ y ∈ T, x ≤ y := by
  obtain ⟨q,hq⟩ := nonempty
  have finite : (T ∩ Iic q).Finite :=
    (finite_prefix_le prefixFinite (sub hq)).subset fun x hx => ⟨sub hx.1, hx.2⟩
  obtain ⟨m,hm⟩ := finite.exists_minimal ⟨q, hq, le_rfl⟩
  refine ⟨m,hm.1.1,?_⟩
  intro y hy
  by_contra nm
  have ylt : y < m := lt_of_not_ge nm
  have ycut : y ∈ T ∩ Iic q := ⟨hy, ylt.le.trans hm.1.2⟩
  exact nm (hm.2 ycut ylt.le)

/-- An infinite subset of a linear order with finite strict prefixes
is enumerated by an increasing sequence of order type omega. -/
theorem exists_increasing_enum {S : Set α} (inf : S.Infinite)
    (prefixFinite : ∀ x ∈ S, (S ∩ Iio x).Finite) :
    ∃ x : ℕ → α, StrictMono x ∧ Set.range x = S := by
  obtain ⟨a,ha,first⟩ := least_of_finite_prefix prefixFinite (Subset.rfl : S ⊆ S) inf.nonempty
  have step (x : S) : ∃ y : S, x.val < y.val ∧ ∀ z ∈ S, x.val < z → y.val ≤ z := by
    have tail : (S ∩ Ioi x.val).Nonempty := by
      have remainder := inf.sdiff (finite_prefix_le prefixFinite x.property)
      apply remainder.nonempty.mono
      intro z hz
      exact ⟨hz.1, lt_of_not_ge (fun h => hz.2 ⟨hz.1,h⟩)⟩
    obtain ⟨b,hb,least⟩ := least_of_finite_prefix prefixFinite (inter_subset_left : S ∩ Ioi x.val ⊆ S) tail
    exact ⟨⟨b,hb.1⟩, hb.2, fun z hz lt => least z ⟨hz,lt⟩⟩
  choose next next_inc next_min using step
  let s (n : ℕ) : S := Nat.rec ⟨a,ha⟩ (fun _ b => next b) n
  let x (n : ℕ) : α := (s n).val
  have asc : StrictMono x := strictMono_nat_of_lt_succ fun n => next_inc (s n)
  refine ⟨x,asc,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨n,rfl⟩
    exact (s n).property
  · intro z hz
    by_contra missing
    have all_lt (n : ℕ) : x n < z := by
      induction n with
      | zero => exact lt_of_le_of_ne (first z hz) (fun eq => missing ⟨0,eq⟩)
      | succ n ih =>
        exact lt_of_le_of_ne (next_min (s n) z hz ih) (fun eq => missing ⟨n+1,eq⟩)
    exact (Set.infinite_range_of_injective asc.injective)
      ((prefixFinite z hz).subset (by rintro _ ⟨n,rfl⟩; exact ⟨(s n).property, all_lt n⟩))

end Enumeration

/-- An infinite initial arm, starting above a rational buffer and having
finite prefixes, yields a proper contraction of the ambient color. -/
theorem exists_contracting_of_initial_prefix (C S : Set ℚ) (l : ℚ)
    (inf : S.Infinite) (sub : S ⊆ C) (lower : ∀ x ∈ S, l < x)
    (prefixFinite : ∀ x ∈ S, (S ∩ Iio x).Finite)
    (initial : ∀ x ∈ S, ∀ y ∈ C, l < y → y < x → y ∈ S) :
    ∃ e : ℚ ≃o ℚ, e '' C ⊆ C ∧ e '' C ≠ C := by
  obtain ⟨x,asc,whole⟩ := exists_increasing_enum inf prefixFinite
  have points (n : ℕ) : x n ∈ S := whole ▸ (show x n ∈ Set.range x from ⟨n,rfl⟩)
  have cover (y : ℚ) (hy : y ∈ C) (lty : l < y) (h : ∃ n, y < x n) : ∃ n, x n = y := by
    obtain ⟨i,h⟩ := h
    have this := initial (x i) (points i) y hy lty h
    rw [← whole] at this
    exact this
  obtain ⟨e,_,included,missing⟩ := exists_shift C l x asc (lower _ (points 0))
    (fun n => sub (points n)) cover
  exact ⟨e, included, fun eq => missing (eq.symm ▸ sub (points 0))⟩

private def reflect (S : Set ℚ) : Set ℚ := (fun x : ℚ => -x) '' S

private theorem mem_reflect {S : Set ℚ} {x : ℚ} : x ∈ reflect S ↔ -x ∈ S := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa only [neg_neg] using hy
  · intro hx
    exact ⟨-x,hx,neg_neg x⟩

private theorem reflect_infinite {S : Set ℚ} (inf : S.Infinite) : (reflect S).Infinite :=
  inf.image neg_injective.injOn

private theorem reflect_contracts {C : Set ℚ}
    (h : ∃ e : ℚ ≃o ℚ, e '' reflect C ⊆ reflect C ∧ e '' reflect C ≠ reflect C) :
    ∃ f : ℚ ≃o ℚ, f '' C ⊆ C ∧ f '' C ≠ C := by
  obtain ⟨e,sub,proper⟩ := h
  let f : ℚ ≃o ℚ := (OrderIso.neg ℚ).trans (e.dual.trans (OrderIso.neg ℚ).symm)
  have applied (x : ℚ) : f x = -e (-x) := rfl
  have image_eq : reflect (f '' C) = e '' reflect C := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,eq⟩ := mem_reflect.mp hz
      have same : e (-x) = z := by
        have sameNeg := congrArg Neg.neg eq
        simpa only [applied, neg_neg] using sameNeg
      exact ⟨-x, mem_reflect.mpr (by simpa only [neg_neg] using hx), same⟩
    · rintro ⟨y,hy,eq⟩
      apply mem_reflect.mpr
      refine ⟨-y,mem_reflect.mp hy,?_⟩
      simp only [applied, neg_neg, eq]
  refine ⟨f, ?_, ?_⟩
  · intro y hy
    have yr : -y ∈ reflect (f '' C) := mem_reflect.mpr (by simpa only [neg_neg] using hy)
    rw [image_eq] at yr
    simpa only [neg_neg] using mem_reflect.mp (sub yr)
  · intro eq
    exact proper (image_eq.symm.trans (congrArg reflect eq))

/-- A bounded rich interval with no split into two rich intervals
contains an arm that can be shifted. -/
theorem exists_contracting_thin_interval (C : Set ℚ) (a b : ℚ)
    (inf : (C ∩ Ioo a b).Infinite)
    (noSplit : ∀ t, a < t → t < b →
      ¬ ((C ∩ Ioo a t).Infinite ∧ (C ∩ Ioo t b).Infinite)) :
    ∃ e : ℚ ≃o ℚ, e '' C ⊆ C ∧ e '' C ≠ C := by
  classical
  let L : Set ℚ := { x | x ∈ C ∩ Ioo a b ∧ (C ∩ Ioo a x).Finite }
  let R : Set ℚ := { x | x ∈ C ∩ Ioo a b ∧ (C ∩ Ioo x b).Finite }
  have together : C ∩ Ioo a b ⊆ L ∪ R := by
    intro x hx
    by_cases left : (C ∩ Ioo a x).Finite
    · exact Or.inl ⟨hx,left⟩
    · right
      refine ⟨hx,?_⟩
      by_contra right
      exact noSplit x hx.2.1 hx.2.2 ⟨left,right⟩
  by_cases hL : L.Finite
  · have hR : R.Infinite := fun finite => inf ((hL.union finite).subset together)
    apply reflect_contracts
    refine exists_contracting_of_initial_prefix (reflect C) (reflect R) (-b)
      (reflect_infinite hR) ?_ ?_ ?_ ?_
    · intro x hx
      exact mem_reflect.mpr (mem_reflect.mp hx).1.1
    · intro x hx
      have hb : -x < b := (mem_reflect.mp hx).1.2.2
      linarith
    · intro x hx
      have hf := (mem_reflect.mp hx).2
      refine (hf.image (fun q : ℚ => -q)).subset fun y hy => ?_
      have yR := mem_reflect.mp hy.1
      exact ⟨-y, ⟨yR.1.1, neg_lt_neg hy.2, yR.1.2.2⟩, neg_neg _⟩
    · intro x hx y hy ylow yhigh
      have hxR := mem_reflect.mp hx
      have hyC := mem_reflect.mp hy
      have xlt : -x < -y := neg_lt_neg yhigh
      have by' : -y < b := by linarith
      refine mem_reflect.mpr ⟨⟨hyC,hxR.1.2.1.trans xlt,by'⟩,?_⟩
      exact hxR.2.subset fun t ht => ⟨ht.1, xlt.trans ht.2.1, ht.2.2⟩
  · refine exists_contracting_of_initial_prefix C L a hL (fun _ hx => hx.1.1)
      (fun _ hx => hx.1.2.1) ?_ ?_
    · intro x hx
      exact hx.2.subset fun y hy => ⟨hy.1.1.1, hy.1.1.2.1, hy.2⟩
    · intro x hx y hy ylow yhigh
      refine ⟨⟨hy, ylow, yhigh.trans hx.1.2.2⟩, ?_⟩
      exact hx.2.subset fun t ht => ⟨ht.1, ht.2.1, ht.2.2.trans yhigh⟩

private theorem contracting_of_right_tail (C : Set ℚ) (l : ℚ)
    (inf : (C ∩ Ioi l).Infinite) (finite : ∀ x, (C ∩ Ioo l x).Finite) :
    ∃ e : ℚ ≃o ℚ, e '' C ⊆ C ∧ e '' C ≠ C := by
  exact exists_contracting_of_initial_prefix C (C ∩ Ioi l) l inf
    inter_subset_left (fun _ hy => hy.2)
    (fun x _ => (finite x).subset fun y hy => ⟨hy.1.1, hy.1.2, hy.2⟩)
    (fun _ _ _ hy hy' _ => ⟨hy,hy'⟩)

/-- If an infinite rational set has only finitely many points in each
bounded open interval, one of its half-infinite tails can be shifted. -/
theorem exists_contracting_locallyFinite (C : Set ℚ) (inf : C.Infinite)
    (finite : ∀ a b, (C ∩ Ioo a b).Finite) :
    ∃ e : ℚ ≃o ℚ, e '' C ⊆ C ∧ e '' C ≠ C := by
  classical
  by_cases right : (C ∩ Ioi (0 : ℚ)).Finite
  · have left : (C ∩ Iio (0 : ℚ)).Infinite := by
      intro left
      apply inf (((right.union left).insert 0).subset ?_)
      intro x hx
      rcases lt_trichotomy x 0 with h | rfl | h
      · exact mem_insert_of_mem _ (Or.inr ⟨hx,h⟩)
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (Or.inl ⟨hx,h⟩)
    apply reflect_contracts
    apply contracting_of_right_tail (reflect C) 0
    · have eq : reflect C ∩ Ioi (0 : ℚ) = reflect (C ∩ Iio (0 : ℚ)) := by
        ext x
        simp only [mem_reflect, mem_inter_iff, mem_Ioi, mem_Iio, neg_lt_zero]
      rw [eq]
      exact reflect_infinite left
    · intro x
      apply ((finite (-x) 0).image (fun q : ℚ => -q)).subset
      intro y hy
      have lo : -x < -y := neg_lt_neg hy.2.2
      have hi : -y < 0 := by linarith [hy.2.1]
      exact ⟨-y,⟨mem_reflect.mp hy.1,lo,hi⟩,neg_neg _⟩
  · exact contracting_of_right_tail C 0 right (finite 0)


end MO342343DiscreteShift

namespace MO342343

open Set

/-- A strict contraction, witnessed by a point of the other color entering the set. -/
def Shrinks (C : Set ℚ) : Prop :=
  ∃ f : ℚ ≃o ℚ, (∀ x ∈ C, f x ∈ C) ∧ ∃ x, x ∉ C ∧ f x ∈ C

theorem Shrinks.compl {C : Set ℚ} (h : Shrinks C) : Shrinks Cᶜ := by
  obtain ⟨f, hf, x, hx, hfx⟩ := h
  refine ⟨f.symm, ?_, f x, ?_, ?_⟩
  · intro y hy hfy
    exact hy (by simpa using hf (f.symm y) hfy)
  · simpa using hfx
  · simpa using hx

theorem expands_of_shrinks {A : Set ℚ} (h : Shrinks A) :
    ∃ α : ℚ ≃o ℚ, A ⊆ α '' A ∧ α '' A ≠ A := by
  obtain ⟨f, hf, x, hx, hfx⟩ := h
  refine ⟨f.symm, fun y hy => ⟨f y, hf y hy, f.symm_apply_apply y⟩, ?_⟩
  intro he
  exact hx (he ▸ (⟨f x, hfx, f.symm_apply_apply x⟩ : x ∈ f.symm '' A))

/-- A monochromatic nonempty rational interval. -/
def HasInterval (C : Set ℚ) : Prop :=
  ∃ l r : ℚ, l < r ∧ Ioo l r ⊆ C

/-- The color occurs in every subinterval of the specified interval. -/
def DenseOn (C : Set ℚ) (l r : ℚ) : Prop :=
  ∀ a b : ℚ, l ≤ a → b ≤ r → a < b → ∃ x ∈ Ioo a b, x ∈ C

def Bidense (C : Set ℚ) : Prop :=
  ∃ l r : ℚ, l < r ∧ DenseOn C l r ∧ DenseOn Cᶜ l r

private theorem noInterval_denseOn {C : Set ℚ} (hn : ¬HasInterval C) (l r : ℚ) :
    DenseOn Cᶜ l r := by
  intro a b _ _ hab
  by_contra! he
  exact hn ⟨a, b, hab, fun x hx => by simpa using he x hx⟩

/-- Without a monochromatic patch in the thin color or a bidense interval, every
interval contains a smaller open patch disjoint from the thin color. -/
theorem noInterval_patches {C : Set ℚ} (hC : ¬HasInterval C) (hm : ¬Bidense C) :
    ∀ a b : ℚ, a < b → ∃ u v : ℚ, a < u ∧ u < v ∧ v < b ∧ Ioo u v ⊆ Cᶜ := by
  intro a b hab
  have hnd : ¬DenseOn C a b := fun h => hm ⟨a, b, hab, h, noInterval_denseOn hC _ _⟩
  unfold DenseOn at hnd
  push Not at hnd
  obtain ⟨u, v, hau, hvb, huv, hc⟩ := hnd
  obtain ⟨s, hus, hsv⟩ := exists_between huv
  obtain ⟨t, hst, htv⟩ := exists_between hsv
  exact ⟨s, t, hau.trans_lt hus, hst, htv.trans_le hvb,
    fun x hx => hc x ⟨hus.trans hx.1, hx.2.trans htv⟩⟩


/-- Moving one rational point while fixing the exterior of an interval. -/
private def CanMove : Prop :=
  ∀ {l r x y : ℚ}, x ∈ Ioo l r → y ∈ Ioo l r →
    ∃ e : ℚ ≃o ℚ, e x = y ∧ ∀ t, t ∉ Ioo l r → e t = t

private theorem shrink_to_right (move : CanMove) {C : Set ℚ} {l b c r : ℚ}
    (hlb : l < b) (hbc : b < c) (hcr : c < r)
    (hleft : Ioc l b ⊆ Cᶜ) (hright : Ico c r ⊆ C) : Shrinks C := by
  obtain ⟨f, hbc', hfix⟩ := move (show b ∈ Ioo l r from ⟨hlb, hbc.trans hcr⟩)
    (show c ∈ Ioo l r from ⟨hlb.trans hbc, hcr⟩)
  refine ⟨f, ?_, b, hleft ⟨hlb, le_rfl⟩, hbc' ▸ hright ⟨le_rfl, hcr⟩⟩
  intro x hx
  by_cases hi : x ∈ Ioo l r
  · have hbx : b < x := by
      by_contra! h
      exact hleft ⟨hi.1, h⟩ hx
    have hfr : f r = r := hfix r (by simp)
    exact hright ⟨hbc' ▸ (f.monotone hbx.le), hfr ▸ (f.strictMono hi.2)⟩
  · simpa only [hfix x hi] using hx

private theorem monochrome_from_move (move : CanMove) {C : Set ℚ}
    (hC : HasInterval C) (hD : HasInterval Cᶜ) : Shrinks C := by
  obtain ⟨a, d, had, hblack⟩ := hC
  obtain ⟨p, s, hps, hwhite⟩ := hD
  obtain ⟨c, hac, hcd⟩ := exists_between had
  obtain ⟨b, hpb, hbs⟩ := exists_between hps
  rcases lt_trichotomy b c with hbc | heq | hcb
  · exact shrink_to_right move hpb hbc hcd
      (fun x hx => hwhite ⟨hx.1, hx.2.trans_lt hbs⟩)
      (fun x hx => hblack ⟨hac.trans_le hx.1, hx.2⟩)
  · exact (hwhite ⟨hpb, hbs⟩ (heq ▸ hblack ⟨hac, hcd⟩)).elim
  · have hrev : Shrinks Cᶜ := shrink_to_right move hac hcb hbs
      (fun x hx => by simpa using hblack ⟨hx.1, hx.2.trans_lt hcd⟩)
      (fun x hx => hwhite ⟨hpb.trans_le hx.1, hx.2⟩)
    simpa using hrev.compl

theorem hasPatches_of_noInterval {C : Set ℚ} (hC : ¬HasInterval C) (hm : ¬Bidense C) :
    RatColor.HasPatches C := by
  intro a b hab
  obtain ⟨u,v,hau,huv,hvb,hclr⟩ := noInterval_patches hC hm a b hab
  exact ⟨u,v,hau.le,huv,hvb.le,fun _ hx => hclr hx⟩

theorem shrinks_of_thin_cases {A : Set ℚ} (hA : A.Infinite) (hD : Aᶜ.Infinite)
    (mono : ∀ C : Set ℚ, HasInterval C → HasInterval Cᶜ → Shrinks C)
    (mixed : ∀ C : Set ℚ, Bidense C → Shrinks C)
    (thin : ∀ C : Set ℚ, C.Infinite → RatColor.HasPatches C → Shrinks C) : Shrinks A := by
  by_cases h : HasInterval A
  · by_cases h' : HasInterval Aᶜ
    · exact mono A h h'
    · by_cases hm : Bidense Aᶜ
      · simpa using (mixed Aᶜ hm).compl
      · simpa using (thin Aᶜ hD (hasPatches_of_noInterval h' hm)).compl
  · by_cases hm : Bidense A
    · exact mixed A hm
    · exact thin A hA (hasPatches_of_noInterval h hm)


theorem infinite_of_internal_density {A : Set ℚ} (hn : A.Nontrivial)
    (hd : ∀ a ∈ A, ∀ b ∈ A, a < b → ∃ c ∈ A, a < c ∧ c < b) : A.Infinite := by
  intro hfin
  obtain ⟨a, ha, b, hb, hab⟩ := hn.exists_lt
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image (A ∩ Ioi a) id (hfin.inter_of_left _)
    ⟨b, hb, hab⟩
  obtain ⟨c, hc, hac, hcm⟩ := hd a ha m hm.1 hm.2
  exact hcm.not_ge (hmin c ⟨hc, hac⟩)

/-- The specialization of interval back-and-forth to independently realizable
point relations. -/
private def HomogeneousMatching : Prop :=
  ∀ {l r x₀ y₀ : ℚ} {P : ℚ → ℚ → Prop},
    x₀ ∈ Ioo l r → y₀ ∈ Ioo l r → P x₀ y₀ →
    (∀ x u v : ℚ, l ≤ u → v ≤ r → u < v → ∃ y ∈ Ioo u v, P x y) →
    (∀ y a b : ℚ, l ≤ a → b ≤ r → a < b → ∃ x ∈ Ioo a b, P x y) →
    ∃ e : ℚ ≃o ℚ, e x₀ = y₀ ∧ (∀ x, x ∉ Ioo l r → e x = x) ∧
        ∀ x ∈ Ioo l r, P x (e x)

private theorem monochrome_of_matching (matching : HomogeneousMatching) {C : Set ℚ}
    (hC : HasInterval C) (hD : HasInterval Cᶜ) : Shrinks C := by
  apply monochrome_from_move _ hC hD
  intro l r x y hx hy
  obtain ⟨e, he, hfix, _⟩ := matching (P := fun _ _ => True) hx hy trivial
    (fun _ _ _ _ _ huv => (exists_between huv).imp fun _ h => ⟨h, trivial⟩)
    (fun _ _ _ _ _ hab => (exists_between hab).imp fun _ h => ⟨h, trivial⟩)
  exact ⟨e, he, hfix⟩

private theorem bidense_of_matching (matching : HomogeneousMatching) {C : Set ℚ}
    (h : Bidense C) : Shrinks C := by
  obtain ⟨l, r, hlr, hC, hD⟩ := h
  obtain ⟨x, hx, hxn⟩ := hD l r le_rfl le_rfl hlr
  obtain ⟨y, hy, hyc⟩ := hC l r le_rfl le_rfl hlr
  obtain ⟨e, he, hfix, hP⟩ := matching (P := fun s t => s ∈ C → t ∈ C) hx hy (fun _ => hyc)
    (fun _ u v hlu hvr huv => (hC u v hlu hvr huv).imp fun t h => ⟨h.1, fun _ => h.2⟩)
    (fun _ a b hla hbr hab => (hD a b hla hbr hab).imp fun s h => ⟨h.1, fun hs => (h.2 hs).elim⟩)
  refine ⟨e, ?_, x, hxn, he ▸ hyc⟩
  intro t ht
  by_cases hi : t ∈ Ioo l r
  · exact hP t hi ht
  · simpa only [hfix t hi] using ht


private theorem homogeneousMatching : HomogeneousMatching := by
  intro l r x₀ y₀ P hx hy hp hf hb
  apply RatBackForth.seeded (G := fun _ _ _ _ => True) hx hy hp trivial trivial
  · intro a b u v _ _ hu hv _ huv _ x _
    obtain ⟨y, hy', hxy⟩ := hf x u v hu hv huv
    exact ⟨y, hy', hxy, trivial, trivial⟩
  · intro a b u v ha hb' _ _ hab _ _ y _
    obtain ⟨x, hx', hxy⟩ := hb y a b ha hb' hab
    exact ⟨x, hx', hxy, trivial, trivial⟩

theorem shrinks_of_monochrome_intervals {C : Set ℚ}
    (hC : HasInterval C) (hD : HasInterval Cᶜ) : Shrinks C :=
  monochrome_of_matching homogeneousMatching hC hD

theorem shrinks_of_bidense {C : Set ℚ} (h : Bidense C) : Shrinks C :=
  bidense_of_matching homogeneousMatching h

/-- Reduction of the exact published question to the remaining thin-color case. -/
theorem expands_of_thin_cases
    (thin : ∀ C : Set ℚ, C.Infinite → RatColor.HasPatches C → Shrinks C)
    (A : Set ℚ) (hn : A.Nontrivial)
    (hd : ∀ a ∈ A, ∀ b ∈ A, a < b → ∃ c ∈ A, a < c ∧ c < b) (hc : Aᶜ.Infinite) :
    ∃ α : ℚ ≃o ℚ, A ⊆ α '' A ∧ α '' A ≠ A :=
  expands_of_shrinks (shrinks_of_thin_cases (infinite_of_internal_density hn hd) hc
    (fun _ => shrinks_of_monochrome_intervals) (fun _ => shrinks_of_bidense) thin)

end MO342343

namespace MO342343
open Set RatColor

theorem shrinks_of_rich {C : Set ℚ} {a b : ℚ} (patches : HasPatches C)
    (splits : RichSplits C) (hr : Rich C a b) : Shrinks C := by
  obtain ⟨l, r, _, _, hJ, stable⟩ := exists_stable hr
  obtain ⟨x₀, y₀, hx₀C, hy₀C, leftGap, rightGap⟩ := initial_witness patches splits hJ
  have hx₀ : x₀ ∈ Ioo l r := ⟨leftGap.source_lt, rightGap.source_lt⟩
  have hy₀ : y₀ ∈ Ioo l r := ⟨leftGap.target_lt, rightGap.target_lt⟩
  obtain ⟨e, hxy, hfix, hcolor⟩ :
      ∃ e : ℚ ≃o ℚ, e x₀ = y₀ ∧ (∀ x, x ∉ Ioo l r → e x = x) ∧
        ∀ x ∈ Ioo l r, x ∈ C → e x ∈ C := by
    apply RatBackForth.seeded (P := fun x y => x ∈ C → y ∈ C) (G := Gap C)
      hx₀ hy₀ leftGap.right.color leftGap rightGap
    · intro a b u v ha hb hu hv _ _ gap x hx
      obtain ⟨y, gL, gR⟩ := gap.addSource splits stable ha hb hu hv hx
      exact ⟨y, ⟨gL.target_lt, gR.target_lt⟩, gL.right.color, gL, gR⟩
    · intro a b u v _ _ _ _ _ _ gap y hy
      obtain ⟨x, gL, gR⟩ := gap.addTarget patches hy
      exact ⟨x, ⟨gL.source_lt, gR.source_lt⟩, gL.right.color, gL, gR⟩
  refine ⟨e, ?_, x₀, hx₀C, ?_⟩
  · intro x hx
    by_cases inside : x ∈ Ioo l r
    · exact hcolor x inside hx
    · simpa only [hfix x inside] using hx
  · simpa only [hxy] using hy₀C

end MO342343

namespace MO342343
open Set RatColor

private theorem shrinks_of_proper_image {C : Set ℚ}
    (h : ∃ e : ℚ ≃o ℚ, e '' C ⊆ C ∧ e '' C ≠ C) : Shrinks C := by
  obtain ⟨e, sub, proper⟩ := h
  have notAll : ¬ C ⊆ e '' C := fun h => proper (Subset.antisymm sub h)
  obtain ⟨y, hyC, hy⟩ := Set.not_subset.mp notAll
  refine ⟨e, fun x hx => sub ⟨x, hx, rfl⟩, e.symm y, ?_, ?_⟩
  · intro hx
    exact hy ⟨e.symm y, hx, e.apply_symm_apply y⟩
  · simpa only [e.apply_symm_apply] using hyC

theorem shrinks_of_thin (C : Set ℚ) (inf : C.Infinite) (patches : HasPatches C) : Shrinks C := by
  classical
  by_cases splits : RichSplits C
  · by_cases locallyFinite : ∀ a b : ℚ, (C ∩ Ioo a b).Finite
    · exact shrinks_of_proper_image
        (MO342343DiscreteShift.exists_contracting_locallyFinite C inf locallyFinite)
    · obtain ⟨a, ha⟩ := not_forall.mp locallyFinite
      obtain ⟨b, hab⟩ := not_forall.mp ha
      exact shrinks_of_rich patches splits (show Rich C a b from hab)
  · obtain ⟨a, ha⟩ := not_forall.mp splits
    obtain ⟨b, hab⟩ := not_forall.mp ha
    obtain ⟨rich, cannotSplit⟩ := Classical.not_imp.mp hab
    exact shrinks_of_proper_image
      (MO342343DiscreteShift.exists_contracting_thin_interval C a b rich
        (fun t hat htb hRich => cannotSplit ⟨t, ⟨hat, htb⟩, hRich⟩))

theorem shrinks_of_infinite_coInfinite {A : Set ℚ} (hA : A.Infinite) (hD : Aᶜ.Infinite) :
    Shrinks A :=
  shrinks_of_thin_cases hA hD
    (fun _ => shrinks_of_monochrome_intervals) (fun _ => shrinks_of_bidense) shrinks_of_thin

theorem contracts_infinite_coinfinite {A : Set ℚ} (hA : A.Infinite) (hD : Aᶜ.Infinite) :
    ∃ f : ℚ ≃o ℚ, f '' A ⊆ A ∧ f '' A ≠ A := by
  obtain ⟨f, forward, x, hx, hfx⟩ := shrinks_of_infinite_coInfinite hA hD
  refine ⟨f, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact forward y hy
  · intro eq
    have mem : f x ∈ f '' A := by simpa only [eq] using hfx
    obtain ⟨y, hy, hxy⟩ := mem
    exact hx (f.injective hxy ▸ hy)

theorem expands_of_internal_density (A : Set ℚ) (hn : A.Nontrivial)
    (hd : ∀ a ∈ A, ∀ b ∈ A, a < b → ∃ c ∈ A, a < c ∧ c < b)
    (hD : Aᶜ.Infinite) :
    ∃ α : ℚ ≃o ℚ, A ⊆ α '' A ∧ α '' A ≠ A :=
  expands_of_shrinks (shrinks_of_infinite_coInfinite (infinite_of_internal_density hn hd) hD)

end MO342343

theorem OMA.solution : type_of% @OMA.S_mo_342343.main := MO342343.expands_of_internal_density
