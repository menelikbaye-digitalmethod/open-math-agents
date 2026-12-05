import OMAStatements.S_oeis_a275113

-- Credit: @mwbimh. The diagonal projection and compression arguments follow the written proof by @diptobiswas.
-- The A275113 conjecture is due to Charlie Neder. Statement by @hristovassilev.
open Finset OMA.S_oeis_a275113
open scoped Pointwise
noncomputable section
namespace Wall

/-- Moving each point up one level, within its fiber, exposes one new point per fiber. -/
theorem fiber_growth {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (shift : α → α) (key : α → β) (level : α → ℤ)
    (hk : ∀ x, key (shift x) = key x) (hl : ∀ x, level x < level (shift x)) :
    s.card + (s.image key).card ≤ (s ∪ s.image shift).card := by
  classical
  have cover : s.image key ⊆ ((s.image shift \ s).image key) := by
    intro k h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    let fiber := s.filter fun y => key y = key x
    have hn : fiber.Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    obtain ⟨y,hy,hm⟩ := exists_max_image fiber level hn
    obtain ⟨hys,hyk⟩ := mem_filter.mp hy
    refine mem_image.mpr ⟨shift y,mem_sdiff.mpr ⟨mem_image_of_mem _ hys,?_⟩,(hk y).trans hyk⟩
    intro hsh
    exact (hl y).not_ge (hm _ (mem_filter.mpr ⟨hsh,(hk y).trans hyk⟩))
  have h := (card_le_card cover).trans card_image_le
  have he := card_sdiff_add_card (s.image shift) s
  rw [union_comm] at he
  omega

theorem edge_growth (s : Finset Cell) (hs : s.Nonempty) :
    s.card + (s.image (fun x => x.1+x.2)).card +
      (s.image (fun x => x.1-x.2)).card + 1 ≤ (expand s edgeSteps).card := by
  classical
  let u := fun x : Cell => x.1 + x.2
  let v := fun x : Cell => x.1 - x.2
  let a := fun x : Cell => (x.1+1,x.2-1)
  let b := fun x : Cell => (x.1+1,x.2+1)
  let t := s ∪ s.image a
  let z := t ∪ t.image b
  have h1 : s.card + (s.image u).card ≤ t.card :=
    fiber_growth s a u v (by intro x; dsimp [a,u]; omega) (by intro x; dsimp [v,a]; omega)
  have h2 : t.card + (t.image v).card ≤ z.card :=
    fiber_growth t b v u (by intro x; dsimp [b,v]; omega) (by intro x; dsimp [u,b]; omega)
  have hv : (s.image v).card < (t.image v).card := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨image_subset_image subset_union_left,?_⟩
    intro he
    obtain ⟨x,hx,hm⟩ := exists_max_image s v hs
    have hh : v (a x) ∈ t.image v := mem_image_of_mem _ (mem_union_right _ (mem_image_of_mem _ hx))
    rw [← he] at hh
    obtain ⟨w,hw,heq⟩ := mem_image.mp hh
    have hmax := hm w hw
    rw [heq] at hmax
    dsimp [v,a] at hmax
    omega
  let tr := fun x : Cell => (x.1-1,x.2)
  have hz : z.image tr ⊆ expand s edgeSteps := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
    have member (x : Cell) (hx : x ∈ s) (d : Cell) (hd : d ∈ edgeSteps) :
        (x.1+d.1,x.2+d.2) ∈ expand s edgeSteps :=
      mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ hd⟩
    rcases mem_union.mp hr with ht | ht
    · rcases mem_union.mp ht with h | h
      · simpa [tr,sub_eq_add_neg] using member r h (-1,0) (by decide)
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        simpa [tr,a,sub_eq_add_neg] using member x hx (0,-1) (by decide)
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
      rcases mem_union.mp hy with h | h
      · simpa [tr,b] using member y h (0,1) (by decide)
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        simpa [tr,a,b] using member x hx (1,0) (by decide)
  have hinj : Function.Injective tr := by intro x y h; simpa [tr,Prod.ext_iff] using h
  have h3 := card_le_card hz
  rw [card_image_of_injective _ hinj] at h3
  change s.card + (s.image u).card + (s.image v).card + 1 ≤ _
  omega

theorem flipped (s : Finset Cell) (r : Cell) (hr : r ∈ expand s edgeSteps) :
    ∃ x ∈ s, (r.1+r.2) % 2 ≠ (x.1+x.2) % 2 := by
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp hr
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  refine ⟨x,hx,?_⟩
  simp [edgeSteps] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> dsimp <;> omega

theorem expand_union (s t k : Finset Cell) :
    expand (s ∪ t) k = expand s k ∪ expand t k := by
  classical
  ext x
  simp only [expand,mem_biUnion,mem_union]
  aesop

/-- Count diagonal fibers of both checkerboard classes. -/
theorem perimeter_projections (s : Finset Cell) (hs : s.Nonempty) :
    (s.image (fun x => x.1+x.2)).card + (s.image (fun x => x.1-x.2)).card + 2 ≤
      sitePerimeter s := by
  classical
  let e := s.filter (fun x => (x.1+x.2)%2 = 0)
  let o := s.filter (fun x => (x.1+x.2)%2 ≠ 0)
  let u := fun x : Cell => x.1+x.2
  let v := fun x : Cell => x.1-x.2
  have hsplit : e ∪ o = s := by ext x; simp only [e,o,mem_union,mem_filter]; tauto
  have hep (x) (hx : x ∈ e) : (x.1+x.2)%2 = 0 := (mem_filter.mp hx).2
  have hop (x) (hx : x ∈ o) : (x.1+x.2)%2 ≠ 0 := (mem_filter.mp hx).2
  have hd : Disjoint e o := disjoint_left.mpr fun x he ho => hop x ho (hep x he)
  have hd' : Disjoint (expand e edgeSteps) (expand o edgeSteps) := by
    apply disjoint_left.mpr
    intro x he ho
    obtain ⟨a,ha,hax⟩ := flipped _ _ he
    obtain ⟨b,hb,hbx⟩ := flipped _ _ ho
    have h1 := hep a ha
    have h2 := hop b hb
    omega
  have same (t : Finset Cell) (g : ∀ a ∈ t, ∀ b ∈ t, (a.1+a.2)%2 = (b.1+b.2)%2) :
      (expand t edgeSteps \ t) = expand t edgeSteps := by
    apply sdiff_eq_self_of_disjoint
    apply disjoint_left.mpr
    intro x hx hxt
    obtain ⟨y,hy,hyx⟩ := flipped _ _ hx
    exact hyx (g x hxt y hy)
  by_cases he : e.Nonempty
  · by_cases ho : o.Nonempty
    · have hp (f : Cell → ℤ) : (s.image f).card ≤ (e.image f).card + (o.image f).card := by
        rw [←hsplit,image_union]; exact card_union_le _ _
      have hce := card_union_of_disjoint hd
      have hcn := card_union_of_disjoint hd'
      rw [hsplit] at hce
      rw [←expand_union,hsplit] at hcn
      have hpp := card_le_card_sdiff_add_card (s := expand s edgeSteps) (t := s)
      have hge := edge_growth e he
      have hgo := edge_growth o ho
      have hu := hp u
      have hv := hp v
      change e.card + (e.image u).card + (e.image v).card + 1 ≤ _ at hge
      change o.card + (o.image u).card + (o.image v).card + 1 ≤ _ at hgo
      change (s.image u).card + (s.image v).card + 2 ≤ (expand s edgeSteps \ s).card
      omega
    · have h : e = s := by simpa [not_nonempty_iff_eq_empty.mp ho] using hsplit
      have h' := same e (fun a ha b hb => (hep a ha).trans (hep b hb).symm)
      rw [←h,sitePerimeter,h']
      have hge := edge_growth e he
      have hc := card_pos.mpr he
      omega
  · have h : o = s := by simpa [not_nonempty_iff_eq_empty.mp he] using hsplit
    have ho : o.Nonempty := h ▸ hs
    have h' := same o (by intro a ha b hb; have := hop a ha; have := hop b hb; omega)
    rw [←h,sitePerimeter,h']
    have hgo := edge_growth o ho
    have hc := card_pos.mpr ho
    omega


theorem balanced_interval (a b : ℤ) (r : ℤ) :
    ((Icc a b).filter (fun x => x%2 = r)).card ≤
      ((Icc a b).filter (fun x => x%2 ≠ r)).card + 1 := by
  let e := (Icc a b).filter (fun x => x%2 = r)
  let o := (Icc a b).filter (fun x => x%2 ≠ r)
  have hi : (e.erase b).image (fun x => x+1) ⊆ o := by
    intro x h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hn,he⟩ := mem_erase.mp hz
    obtain ⟨hr,hm⟩ := mem_filter.mp he
    obtain ⟨hla,hlb⟩ := mem_Icc.mp hr
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  have hc := card_le_card hi
  have hinj : Function.Injective (fun x : ℤ => x + 1) := fun _ _ h => add_right_cancel h
  rw [card_image_of_injective _ hinj] at hc
  have he : e.card ≤ (e.erase b).card + 1 := by
    by_cases hb : b ∈ e
    · have := card_erase_add_one hb; omega
    · rw [erase_eq_of_notMem hb]; omega
  exact he.trans (Nat.add_le_add_right hc 1)

theorem diagonal_area (s : Finset Cell) (a b c d : ℤ)
    (hu : s.image (fun x => x.1+x.2) ⊆ Icc a b)
    (hv : s.image (fun x => x.1-x.2) ⊆ Icc c d) :
    2*s.card ≤ (Icc a b).card * (Icc c d).card + 1 := by
  classical
  let U := Icc a b
  let V := Icc c d
  let eu := U.filter (fun x => x%2=0)
  let ou := U.filter (fun x => x%2≠0)
  let ev := V.filter (fun x => x%2=0)
  let ov := V.filter (fun x => x%2≠0)
  let f := fun x : Cell => (x.1+x.2,x.1-x.2)
  have hi : Function.Injective f := by
    intro ⟨p,q⟩ ⟨r,t⟩ h
    simp [f,Prod.ext_iff] at h ⊢
    omega
  have hh : s.image f ⊆ (eu ×ˢ ev) ∪ (ou ×ˢ ov) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have h1 := hu (mem_image_of_mem _ hx)
    have h2 := hv (mem_image_of_mem _ hx)
    by_cases h : (x.1+x.2)%2=0
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨h1,h⟩,
        mem_filter.mpr ⟨h2,by dsimp [f]; omega⟩⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨h1,h⟩,
        mem_filter.mpr ⟨h2,by dsimp [f]; omega⟩⟩)
  have hc := (card_le_card hh).trans (card_union_le _ _)
  rw [card_image_of_injective _ hi,card_product,card_product] at hc
  have u0 : eu.card ≤ ou.card + 1 := balanced_interval a b 0
  have v0 : ev.card ≤ ov.card + 1 := balanced_interval c d 0
  have other (l h : ℤ) :
      ((Icc l h).filter (fun x => x%2≠0)).card ≤ ((Icc l h).filter (fun x => x%2=0)).card + 1 := by
    simpa only [show (fun x : ℤ => x%2≠0) = (fun x : ℤ => x%2=1) by funext x; apply propext; omega,
      show (fun x : ℤ => x%2=0) = (fun x : ℤ => x%2≠1) by funext x; apply propext; omega] using
        balanced_interval l h 1
  have u1 : ou.card ≤ eu.card + 1 := other a b
  have v1 : ov.card ≤ ev.card + 1 := other c d
  have uSum : eu.card + ou.card = U.card := card_filter_add_card_filter_not _
  have vSum : ev.card + ov.card = V.card := card_filter_add_card_filter_not _
  change 2*s.card ≤ U.card*V.card+1
  rw [←uSum,←vSum]
  have modes {x y : ℕ} (h : x ≤ y+1) (h' : y ≤ x+1) : x=y ∨ x=y+1 ∨ y=x+1 := by omega
  rcases modes u0 u1 with h|h|h <;> rcases modes v0 v1 with k|k|k <;> nlinarith


theorem projection_interval (s : Finset Cell) (hs : Connected s) (f : Cell → ℤ)
    (hstep : ∀ x y : Cell, (y.1-x.1,y.2-x.2) ∈ edgeSteps → f y ≤ f x + 1) :
    ∃ l h : ℤ, l ≤ h ∧ s.image f = Icc l h := by
  classical
  obtain ⟨a,ha,hmin⟩ := exists_min_image s f hs.1
  obtain ⟨b,hb,hmax⟩ := exists_max_image s f hs.1
  refine ⟨f a,f b,hmin b hb,?_⟩
  ext k
  constructor
  · intro hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    exact mem_Icc.mpr ⟨hmin _ hx,hmax _ hx⟩
  · intro hk
    obtain ⟨hak,hkb⟩ := mem_Icc.mp hk
    have hit {z : Cell} (path : Relation.ReflTransGen
        (fun x y : Cell => x ∈ s ∧ y ∈ s ∧ (y.1-x.1,y.2-x.2) ∈ edgeSteps) a z) :
        k ≤ f z → k ∈ s.image f := by
      induction path with
      | refl => intro h; exact mem_image.mpr ⟨a,ha,by omega⟩
      | @tail y z _ step ih =>
        intro hz
        by_cases hy : k ≤ f y
        · exact ih hy
        · have hd := hstep y z step.2.2
          exact mem_image.mpr ⟨z,step.2.1,by omega⟩
    exact hit (hs.2 a ha b hb) hkb

theorem buffer_add_four (s : Finset Cell) (f : Cell → ℤ) (l h : ℤ)
    (hlo : l ≤ h) (he : s.image f = Icc l h)
    (hs : ∀ x ∈ s, ∀ q : ℤ, -2 ≤ q → q ≤ 2 →
      f x+q ∈ (expand s bufferSteps).image f) :
    (s.image f).card + 4 ≤ ((expand s bufferSteps).image f).card := by
  have hsub : Icc (l-2) (h+2) ⊆ (expand s bufferSteps).image f := by
    intro z hz
    obtain ⟨hz1,hz2⟩ := mem_Icc.mp hz
    let k := max l (min h z)
    have hkl : l ≤ k := le_max_left _ _
    have hkh : k ≤ h := max_le hlo (min_le_left _ _)
    have hk : k ∈ s.image f := he ▸ mem_Icc.mpr ⟨hkl,hkh⟩
    obtain ⟨x,hx,hfx⟩ := mem_image.mp hk
    have hq := hs x hx (z-k) (by dsimp [k]; omega) (by dsimp [k]; omega)
    convert hq using 1 <;> omega
  have hc := card_le_card hsub
  rw [he,Int.card_Icc]
  rw [Int.card_Icc] at hc
  omega

theorem buffer_project (s : Finset Cell) (hs : Connected s) (sign : ℤ) (hsg : sign=1 ∨ sign= -1) :
    let f := fun x : Cell => x.1 + sign*x.2
    ∃ l h : ℤ, l ≤ h ∧ s.image f = Icc l h ∧
      (s.image f).card + 4 ≤ ((expand s bufferSteps).image f).card := by
  let f := fun x : Cell => x.1 + sign*x.2
  obtain ⟨l,h,hl,he⟩ := projection_interval s hs f (by
    intro x y hstep
    simp only [edgeSteps,mem_insert,mem_singleton,Prod.mk.injEq] at hstep
    rcases hsg with rfl|rfl <;> dsimp [f] <;> rcases hstep with h|h|h|h <;> omega)
  refine ⟨l,h,hl,he,buffer_add_four s f l h hl he ?_⟩
  intro x hx q hq0 hq1
  have step (i j : ℤ) (hd : (i,j) ∈ bufferSteps) (hc : i+sign*j=q) :
      f x + q ∈ (expand s bufferSteps).image f := by
    refine mem_image.mpr ⟨(x.1+i,x.2+j),mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ hd⟩,?_⟩
    dsimp [f]
    rw [←hc]; ring
  rcases hsg with rfl | rfl
  · interval_cases q
    · exact step (-1) (-1) (by decide) (by decide)
    · exact step (-1) 0 (by decide) (by decide)
    · exact step 0 0 (by decide) (by decide)
    · exact step 1 0 (by decide) (by decide)
    · exact step 1 1 (by decide) (by decide)
  · interval_cases q
    · exact step (-1) 1 (by decide) (by decide)
    · exact step (-1) 0 (by decide) (by decide)
    · exact step 0 0 (by decide) (by decide)
    · exact step 1 0 (by decide) (by decide)
    · exact step 1 (-1) (by decide) (by decide)

theorem lower_bound (s : Finset Cell) (hs : Connected s) :
    a261491 s.card + 8 ≤ sitePerimeter (expand s bufferSteps) := by
  classical
  obtain ⟨a,b,_,hu,hgu⟩ := buffer_project s hs 1 (Or.inl rfl)
  obtain ⟨c,d,_,hv,hgv⟩ := buffer_project s hs (-1) (Or.inr rfl)
  simp only [one_mul] at hu hgu
  simp only [neg_one_mul,←sub_eq_add_neg] at hv hgv
  have hc := diagonal_area s a b c d hu.subset hv.subset
  rw [←hu,←hv] at hc
  let U := (s.image (fun x => x.1+x.2)).card
  let V := (s.image (fun x => x.1-x.2)).card
  change 2*s.card ≤ U*V+1 at hc
  have hsq : 4*(U*V) ≤ (U+V)*(U+V) := by
    have h := sq_nonneg ((U : ℤ)-(V : ℤ))
    zify
    nlinarith
  have hp := card_pos.mpr hs.1
  have ht : Nat.sqrt (8*s.card-5) < U+V := Nat.sqrt_lt.mpr (by omega)
  obtain ⟨x,hx⟩ := hs.1
  have hn : (expand s bufferSteps).Nonempty :=
    ⟨(x.1+0,x.2+0),mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ (by decide : ((0,0):Cell) ∈ bufferSteps)⟩⟩
  have hb := perimeter_projections (expand s bufferSteps) hn
  change U+4 ≤ _ at hgu
  change V+4 ≤ _ at hgv
  unfold a261491
  omega



def row (s : Finset Cell) (y : ℤ) : Finset ℤ := (s.filter (·.2 = y)).image Prod.fst

@[simp] theorem mem_row {s : Finset Cell} {x y : ℤ} : x ∈ row s y ↔ (x,y) ∈ s := by
  simp only [row,mem_image,mem_filter,Prod.exists]
  constructor
  · rintro ⟨a,b,⟨h,rfl⟩,rfl⟩; exact h
  · intro h; exact ⟨x,y,⟨h,rfl⟩,rfl⟩

def mkRows (ys : Finset ℤ) (f : ℤ → Finset ℤ) : Finset Cell :=
  ys.biUnion fun y => (f y).image (fun x => (x,y))

@[simp] theorem mem_mkRows {x y : ℤ} {ys : Finset ℤ} {f : ℤ → Finset ℤ} :
    (x,y) ∈ mkRows ys f ↔ y ∈ ys ∧ x ∈ f y := by
  simp [mkRows]

theorem card_mkRows (ys : Finset ℤ) (f : ℤ → Finset ℤ) :
    (mkRows ys f).card = ∑ y ∈ ys, (f y).card := by
  unfold mkRows
  rw [card_biUnion]
  · apply sum_congr rfl
    intro y _
    exact card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  · intro a _ b _ hab
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ hx hy
    simp at hx hy
    grind

theorem count_rows (s : Finset Cell) (ys : Finset ℤ) (h : s.image Prod.snd ⊆ ys) :
    s.card = ∑ y ∈ ys, (row s y).card := by
  rw [←card_mkRows]
  congr 1
  ext ⟨x,y⟩
  simp only [mem_mkRows,mem_row]
  exact ⟨fun hh => ⟨h (mem_image_of_mem Prod.snd hh),hh⟩,And.right⟩

theorem compare_rows (s t : Finset Cell) (h : ∀ y, (row s y).card ≤ (row t y).card) :
    s.card ≤ t.card := by
  let ys := s.image Prod.snd ∪ t.image Prod.snd
  rw [count_rows s ys subset_union_left,count_rows t ys subset_union_right]
  exact sum_le_sum fun y _ => h y

def center (k : ℕ) : Finset ℤ := Icc (-((k : ℤ)/2)) (((k : ℤ)-1)/2)

@[simp] theorem card_center (k : ℕ) : (center k).card = k := by
  rw [center,Int.card_Icc]; omega

@[simp] theorem center_zero : center 0 = ∅ := card_eq_zero.mp (card_center 0)

theorem center_mono {k l : ℕ} (h : k ≤ l) : center k ⊆ center l := by
  intro x hx
  obtain ⟨hl,hr⟩ := mem_Icc.mp hx
  exact mem_Icc.mpr ⟨by omega,by omega⟩

def hcomp (s : Finset Cell) := mkRows (s.image Prod.snd) (fun y => center (row s y).card)

@[simp] theorem row_hcomp (s : Finset Cell) (y : ℤ) :
    row (hcomp s) y = center (row s y).card := by
  ext x
  simp only [mem_row,hcomp,mem_mkRows,and_iff_right_iff_imp]
  intro hx
  by_contra hn
  have hem : row s y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hn (mem_image_of_mem Prod.snd (mem_row.mp hz))
  simp [hem] at hx

@[simp] theorem card_hcomp (s : Finset Cell) : (hcomp s).card = s.card :=
  le_antisymm (compare_rows _ _ (by simp)) (compare_rows _ _ (by simp))

def grow (r : Finset ℤ) : Finset ℤ := r ∪ (r.image (·-1)) ∪ (r.image (·+1))

@[simp] theorem mem_grow {r : Finset ℤ} {x : ℤ} :
    x ∈ grow r ↔ x ∈ r ∨ x+1 ∈ r ∨ x-1 ∈ r := by
  simp only [grow,mem_union,mem_image]
  constructor
  · rintro ((h|⟨z,h,rfl⟩)|⟨z,h,rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by simpa using h))
    · exact Or.inr (Or.inr (by simpa using h))
  · rintro (h|h|h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨x+1,h,by omega⟩)
    · exact Or.inr ⟨x-1,h,by omega⟩

theorem grow_center {n : ℕ} (h : 0<n) : grow (center n) = center (n+2) := by
  ext x
  simp only [mem_grow,center,mem_Icc,Nat.cast_add,Nat.cast_ofNat]
  omega

theorem card_grow {r : Finset ℤ} (h : r.Nonempty) : r.card+2 ≤ (grow r).card := by
  let lo := r.min' h - 1
  let hi := r.max' h + 1
  have hl : lo ∉ r := fun hc => by have := min'_le r lo hc; dsimp [lo] at this; omega
  have hh : hi ∉ r := fun hc => by have := le_max' r hi hc; dsimp [hi] at this; omega
  have hne : lo ≠ hi := by
    have := min'_le r _ (max'_mem r h); dsimp [lo,hi]; omega
  have sub : insert lo (insert hi r) ⊆ grow r := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact mem_grow.mpr (Or.inr (Or.inl (by simpa [lo] using min'_mem r h)))
    rcases mem_insert.mp hx with rfl|hx
    · exact mem_grow.mpr (Or.inr (Or.inr (by simpa [hi] using max'_mem r h)))
    · exact mem_grow.mpr (Or.inl hx)
  simpa [card_insert_of_notMem,hl,hh,hne,Nat.add_assoc] using card_le_card sub


def boxX : Finset Cell := {(-1,0),(0,0),(1,0)}
def boxY : Finset Cell := {(0,-1),(0,0),(0,1)}
def crossK : Finset Cell := insert (0,0) edgeSteps

theorem expand_add (s k : Finset Cell) : expand s k = s+k := by
  ext x
  simp only [expand,mem_biUnion,mem_image,Finset.mem_add]
  rfl

theorem q_eq : bufferSteps = boxX+boxY := by decide
theorem cross_eq : crossK = boxX ∪ boxY := by decide

def closed (s : Finset Cell) := s+crossK

theorem subset_closed (s : Finset Cell) : s ⊆ closed s := by
  intro x hx
  exact Finset.mem_add.mpr ⟨x,hx,0,(by decide : (0 : Cell) ∈ crossK),add_zero _⟩

theorem perimeter_count (s : Finset Cell) : sitePerimeter s + s.card = (closed s).card := by
  have he : closed s = s ∪ expand s edgeSteps := by
    ext x
    simp only [closed,crossK,expand_add,Finset.mem_add,mem_union,mem_insert]
    constructor
    · rintro ⟨p,hp,d,rfl|hd,rfl⟩
      · left; change p+(0:Cell) ∈ s; simpa using hp
      · exact Or.inr ⟨p,hp,d,hd,rfl⟩
    · rintro (hx|⟨p,hp,d,hd,rfl⟩)
      · exact ⟨x,hx,0,Or.inl rfl,add_zero _⟩
      · exact ⟨p,hp,d,Or.inr hd,rfl⟩
  rw [he,sitePerimeter,card_sdiff_add_card,union_comm]

theorem mem_horiz (s : Finset Cell) (x y : ℤ) :
    (x,y) ∈ s+boxX ↔ (x,y) ∈ s ∨ (x+1,y) ∈ s ∨ (x-1,y) ∈ s := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,hi,d,hd,he⟩ := Finset.mem_add.mp h
    simp only [boxX,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl <;> simp [Prod.ext_iff] at he <;> obtain ⟨rfl,rfl⟩ := he <;> simp_all
  · rintro (h|h|h)
    · exact Finset.mem_add.mpr ⟨_,h,(0,0),by decide,by simp⟩
    · exact Finset.mem_add.mpr ⟨_,h,(-1,0),by decide,by ext <;> simp⟩
    · exact Finset.mem_add.mpr ⟨_,h,(1,0),by decide,by ext <;> simp⟩

theorem mem_vert (s : Finset Cell) (x y : ℤ) :
    (x,y) ∈ s+boxY ↔ (x,y) ∈ s ∨ (x,y+1) ∈ s ∨ (x,y-1) ∈ s := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,hi,d,hd,he⟩ := Finset.mem_add.mp h
    simp only [boxY,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl <;> simp [Prod.ext_iff] at he <;> obtain ⟨rfl,rfl⟩ := he <;> simp_all
  · rintro (h|h|h)
    · exact Finset.mem_add.mpr ⟨_,h,(0,0),by decide,by simp⟩
    · exact Finset.mem_add.mpr ⟨_,h,(0,-1),by decide,by ext <;> simp⟩
    · exact Finset.mem_add.mpr ⟨_,h,(0,1),by decide,by ext <;> simp⟩

theorem row_horiz (s : Finset Cell) (y : ℤ) : row (s+boxX) y = grow (row s y) := by
  ext x; simp only [mem_row,mem_horiz,mem_grow]

theorem row_closed (s : Finset Cell) (y : ℤ) :
    row (closed s) y = grow (row s y) ∪ row s (y-1) ∪ row s (y+1) := by
  ext x
  simp only [mem_row,closed,cross_eq,Finset.add_union,mem_union,mem_horiz,mem_vert,mem_grow]
  tauto

def swap (s : Finset Cell) := s.image Prod.swap
@[simp] theorem mem_swap {s : Finset Cell} {x y : ℤ} : (x,y) ∈ swap s ↔ (y,x) ∈ s := by
  simp [swap,Prod.exists]
@[simp] theorem swap_swap (s : Finset Cell) : swap (swap s) = s := by ext ⟨x,y⟩; simp
@[simp] theorem card_swap (s : Finset Cell) : (swap s).card=s.card :=
  card_image_of_injective _ Prod.swap_injective

theorem swap_horiz (s : Finset Cell) : swap (s+boxX) = swap s+boxY := by
  ext ⟨x,y⟩
  simp only [mem_swap,mem_horiz,mem_vert]
theorem swap_vert (s : Finset Cell) : swap (s+boxY) = swap s+boxX := by
  ext ⟨x,y⟩
  simp only [mem_swap,mem_horiz,mem_vert]
theorem swap_closed (s : Finset Cell) : swap (closed s) = closed (swap s) := by
  ext ⟨x,y⟩
  simp only [mem_swap,closed,cross_eq,Finset.add_union,mem_union,mem_vert,mem_horiz]
  tauto

theorem hcomp_closed (s : Finset Cell) : (closed (hcomp s)).card ≤ (closed s).card := by
  apply compare_rows
  intro y
  rw [row_closed,row_closed]
  simp only [row_hcomp]
  let a := row s y
  let b := row s (y-1)
  let c := row s (y+1)
  let k := (grow a ∪ b ∪ c).card
  have hb : b.card ≤ k := card_le_card (subset_trans subset_union_right subset_union_left)
  have hc : c.card ≤ k := card_le_card subset_union_right
  have ha : grow (center a.card) ⊆ center k := by
    by_cases h : a.Nonempty
    · rw [grow_center (card_pos.mpr h)]
      exact center_mono ((card_grow h).trans (card_le_card (subset_trans subset_union_left subset_union_left)))
    · simp [not_nonempty_iff_eq_empty.mp h,grow]
  have hsub := union_subset (union_subset ha (center_mono hb)) (center_mono hc)
  exact (card_le_card hsub).trans_eq (card_center k)


def rank (x : ℤ) : ℕ := if x < 0 then (-2*x-1).toNat else (2*x).toNat

theorem mem_center {x : ℤ} {n : ℕ} : x ∈ center n ↔ rank x < n := by
  simp only [center,mem_Icc,rank]; split <;> omega

def HDown (s : Finset Cell) := ∀ x y z : ℤ, (x,y) ∈ s → rank z ≤ rank x → (z,y) ∈ s

theorem down_row {s : Finset Cell} (h : HDown s) (y : ℤ) : row s y = center (row s y).card := by
  let r := row s y
  change r = center r.card
  by_cases hn : r.Nonempty
  · obtain ⟨x,hx,hm⟩ := exists_max_image r rank hn
    have he : r = center (rank x + 1) := by
      ext z
      exact ⟨fun hz => mem_center.mpr (by have := hm z hz; omega),
        fun hz => mem_row.mpr (h x y z (mem_row.mp hx) (by have := mem_center.mp hz; omega))⟩
    have hc : r.card = rank x + 1 := he ▸ card_center _
    rw [hc]; exact he
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem center_down (s : Finset Cell) : HDown (hcomp s) := by
  intro x y z hx hz
  have h : rank x < (row s y).card := mem_center.mp ((row_hcomp s y) ▸ mem_row.mpr hx)
  exact mem_row.mp ((row_hcomp s y).symm ▸ mem_center.mpr (hz.trans_lt h))

theorem comp_preserve_down (s : Finset Cell) (h : HDown s) : HDown (swap (hcomp (swap s))) := by
  intro x y z hx hz
  have sub : row (swap s) x ⊆ row (swap s) z := by
    intro w hw
    exact mem_row.mpr (mem_swap.mpr (h _ _ _ (mem_swap.mp (mem_row.mp hw)) hz))
  have hx' : y ∈ center (row (swap s) x).card := (row_hcomp _ _) ▸ mem_row.mpr (mem_swap.mp hx)
  have hz' := center_mono (card_le_card sub) hx'
  exact mem_swap.mpr (mem_row.mp ((row_hcomp _ _).symm ▸ hz'))

theorem close_down {s : Finset Cell} (h : HDown s) : HDown (closed s) := by
  intro x y z hx hz
  have hr := mem_row.mpr hx
  apply (mem_row (s := closed s) (y := y)).mp
  rw [row_closed,down_row h y,down_row h (y-1),down_row h (y+1)] at hr ⊢
  simp only [mem_union] at hr ⊢
  have monotone (n : ℕ) (hx : x ∈ center n) : z ∈ center n :=
    mem_center.mpr (hz.trans_lt (mem_center.mp hx))
  rcases hr with (hg|hg)|hg
  · left; left
    by_cases hn : (row s y).card = 0
    · simp [hn,grow] at hg
    · rw [grow_center (Nat.pos_of_ne_zero hn)] at hg ⊢
      exact monotone _ hg
  · exact Or.inl (Or.inr (monotone _ hg))
  · exact Or.inr (monotone _ hg)

def Walk (s : Finset Cell) := Relation.ReflTransGen
  (fun x y : Cell => x ∈ s ∧ y ∈ s ∧ (y.1-x.1,y.2-x.2) ∈ edgeSteps)

theorem walk_line (s : Finset Cell) (g : ℤ → Cell)
    (inside : ∀ x z, g x ∈ s → rank z ≤ rank x → g z ∈ s)
    (step : ∀ i j, i+1=j ∨ j+1=i → ((g j).1-(g i).1,(g j).2-(g i).2) ∈ edgeSteps)
    (x : ℤ) (hx : g x ∈ s) : Walk s (g 0) (g x) ∧ Walk s (g x) (g 0) := by
  suffices aux : ∀ k, ∀ x : ℤ, rank x = k → g x ∈ s →
      Walk s (g 0) (g x) ∧ Walk s (g x) (g 0) by exact aux _ x rfl hx
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro z hz hmem
    by_cases hzero : z=0
    · subst z; exact ⟨.refl,.refl⟩
    let w := if z<0 then z+1 else z-1
    have hlt : rank w < rank z := by dsimp [w,rank]; split_ifs <;> omega
    have hstep : w+1=z ∨ z+1=w := by dsimp [w]; split <;> omega
    have hw := inside z w hmem hlt.le
    obtain ⟨hf,hb⟩ := ih _ (hz ▸ hlt) w rfl hw
    exact ⟨hf.tail ⟨hw,hmem,step w z hstep⟩,.head ⟨hmem,hw,step z w hstep.symm⟩ hb⟩

theorem down_connected {s : Finset Cell} (hn : s.Nonempty) (h : HDown s) (v : HDown (swap s)) : Connected s := by
  refine ⟨hn,?_⟩
  have both (p : Cell) (hp : p ∈ s) : Walk s (0,0) p ∧ Walk s p (0,0) := by
    rcases p with ⟨x,y⟩
    have h0 := h x y 0 hp (by simp [rank])
    obtain ⟨hf,hb⟩ := walk_line s (fun i => (i,y)) (fun a z => h a y z)
      (by intro i j hij; simp [edgeSteps,Prod.ext_iff]; omega) x hp
    obtain ⟨vf,vb⟩ := walk_line s (fun i => (0,i)) (by
      intro a z ha hz; exact mem_swap.mp (v a 0 z (mem_swap.mpr ha) hz))
      (by intro i j hij; simp [edgeSteps,Prod.ext_iff]; omega) y h0
    exact ⟨vf.trans hf,hb.trans vb⟩
  intro p hp q hq
  exact (both p hp).2.trans (both q hq).1


theorem mem_fst (s : Finset Cell) (x : ℤ) : x ∈ s.image Prod.fst ↔ ∃ y, (x,y) ∈ s := by
  simp [Prod.exists]
theorem mem_snd (s : Finset Cell) (y : ℤ) : y ∈ s.image Prod.snd ↔ ∃ x, (x,y) ∈ s := by
  simp [Prod.exists]

theorem fst_swap (s : Finset Cell) : (swap s).image Prod.fst = s.image Prod.snd := by
  ext i; simp only [mem_fst,mem_snd,mem_swap]
theorem snd_swap (s : Finset Cell) : (swap s).image Prod.snd = s.image Prod.fst := by
  ext i; simp only [mem_fst,mem_snd,mem_swap]

theorem fst_horiz (s : Finset Cell) : (s+boxX).image Prod.fst = grow (s.image Prod.fst) := by
  ext i; simp only [mem_fst,mem_horiz,mem_grow,exists_or]
theorem snd_horiz (s : Finset Cell) : (s+boxX).image Prod.snd = s.image Prod.snd := by
  ext i; simp only [mem_snd,mem_horiz]
  constructor
  · rintro ⟨x,h|h|h⟩ <;> exact ⟨_,h⟩
  · rintro ⟨x,h⟩; exact ⟨x,Or.inl h⟩

theorem fst_closed (s : Finset Cell) : (closed s).image Prod.fst = grow (s.image Prod.fst) := by
  have hv : (s+boxY).image Prod.fst = s.image Prod.fst := by
    rw [←snd_swap,swap_vert,snd_horiz,snd_swap]
  rw [closed,cross_eq,Finset.add_union,image_union,fst_horiz,hv]
  apply union_eq_left.mpr
  intro x hx; exact mem_grow.mpr (Or.inl hx)

theorem width_center (s : Finset Cell) (hh : HDown s) (hv : HDown (swap s)) :
    s.image Prod.fst = center (s.image Prod.fst).card := by
  have he : s.image Prod.fst = row s 0 := by
    ext i; simp only [mem_fst,mem_row]
    constructor
    · rintro ⟨j,hj⟩; exact mem_swap.mp (hv _ _ _ (mem_swap.mpr hj) (by simp [rank]))
    · intro h; exact ⟨0,h⟩
  rw [he]; exact down_row hh 0

theorem width_grow_count (s : Finset Cell) (hn : s.Nonempty) (hh : HDown s) (hv : HDown (swap s)) :
    (grow (s.image Prod.fst)).card = (s.image Prod.fst).card + 2 := by
  have hpos := card_pos.mpr (hn.image Prod.fst)
  conv_lhs => rw [width_center s hh hv,grow_center hpos,card_center]

theorem card_horiz (s : Finset Cell) (hh : HDown s) :
    (s+boxX).card = s.card+2*(s.image Prod.snd).card := by
  let ys := s.image Prod.snd
  rw [count_rows (s+boxX) ys (snd_horiz s).subset,count_rows s ys (Subset.rfl)]
  calc
    _ = ∑ y ∈ ys, ((row s y).card+2) := by
      apply sum_congr rfl
      intro y hy
      obtain ⟨x,hx⟩ := (mem_snd s y).mp hy
      have hpos := card_pos.mpr (show (row s y).Nonempty from ⟨x,mem_row.mpr hx⟩)
      rw [row_horiz,down_row hh y,grow_center hpos,card_center,card_center]
    _ = _ := by simp [sum_add_distrib,ys,Nat.mul_comm]

theorem vert_after_horiz (s : Finset Cell) (hv : HDown (swap s)) : HDown (swap (s+boxX)) := by
  intro x y z hx hz
  have transfer (a : ℤ) (hm : (a,x) ∈ s) : (a,z) ∈ s := mem_swap.mp (hv _ _ _ (mem_swap.mpr hm) hz)
  apply mem_swap.mpr
  rw [mem_horiz]
  rcases (mem_horiz s y x).mp (mem_swap.mp hx) with h|h|h
  · exact Or.inl (transfer _ h)
  · exact Or.inr (Or.inl (transfer _ h))
  · exact Or.inr (Or.inr (transfer _ h))

theorem card_buffer (s : Finset Cell) (hn : s.Nonempty) (hh : HDown s) (hv : HDown (swap s)) :
    (expand s bufferSteps).card = s.card+2*(s.image Prod.fst).card+2*(s.image Prod.snd).card+4 := by
  have hc := card_horiz (swap (s+boxX)) (vert_after_horiz s hv)
  rw [←swap_vert,card_swap,card_swap,snd_swap,fst_horiz,width_grow_count s hn hh hv] at hc
  rw [expand_add,q_eq,←add_assoc,hc,card_horiz s hh]
  omega

theorem buffer_perimeter (s : Finset Cell) (hn : s.Nonempty) (hh : HDown s) (hv : HDown (swap s)) :
    sitePerimeter (expand s bufferSteps) = sitePerimeter s+8 := by
  have hv' : HDown (swap (closed s)) := by rw [swap_closed]; exact close_down hv
  have hcs := card_buffer (closed s) (hn.mono (subset_closed s)) (close_down hh) hv'
  have hb := card_buffer s hn hh hv
  have hp := perimeter_count (expand s bufferSteps)
  have hp' := perimeter_count s
  have commute : closed (expand s bufferSteps) = expand (closed s) bufferSteps := by
    simp only [closed,expand_add]; ac_rfl
  rw [commute,hcs] at hp
  have hss : HDown (swap (swap s)) := by simpa using hh
  have hy : ((closed s).image Prod.snd).card = (s.image Prod.snd).card+2 := by
    rw [←fst_swap,swap_closed,fst_closed,width_grow_count (swap s) (hn.image Prod.swap) hv hss,fst_swap]
  rw [fst_closed,width_grow_count s hn hh hv,hy,hb] at hp
  omega

theorem minimum (zeroGap : ∀ n : ℕ, 0 < n → IsLeast (wallSizes false n) (a261491 n)) :
    ∀ n : ℕ, 0 < n → IsLeast (wallSizes true n) (a261491 n + 8) := by
  intro n hn
  obtain ⟨s,hs,hsize,hper⟩ := (zeroGap n hn).1
  change sitePerimeter s = a261491 n at hper
  let t := hcomp s
  let b := swap (hcomp (swap t))
  have ht : t.card = s.card := card_hcomp _
  have hb : b.card = s.card := by simp [b,t]
  have hbn : b.Nonempty := card_pos.mp (by omega)
  have hdown : HDown b := comp_preserve_down t (center_down s)
  have vdown : HDown (swap b) := by simpa [b] using center_down (swap t)
  have hbc := down_connected hbn hdown vdown
  have p1 := hcomp_closed s
  have p2 := hcomp_closed (swap t)
  have p3 : (closed b).card ≤ (closed t).card := by
    simpa only [b,←swap_closed,card_swap] using p2
  have pb := perimeter_count b
  have ps := perimeter_count s
  have hmin : sitePerimeter b ≤ a261491 n := by
    change (closed t).card ≤ _ at p1
    omega
  have same := buffer_perimeter b hbn hdown vdown
  have lo := lower_bound b hbc
  have hsz : b.card=n := hb.trans hsize
  rw [hsz] at lo
  refine ⟨⟨b,hbc,hsz,?_⟩,?_⟩
  · change sitePerimeter (expand b bufferSteps) = a261491 n+8
    omega
  · intro w hw
    obtain ⟨a,ha,han,haw⟩ := hw
    change sitePerimeter (expand a bufferSteps) = w at haw
    simpa [←han,←haw] using lower_bound a ha


end Wall

theorem OMA.solution : type_of% @OMA.S_oeis_a275113.main := Wall.minimum
