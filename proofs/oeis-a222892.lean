import OMAStatements.S_oeis_a222892

/-! Hardin's three-column arrays at distance two, OEIS A222892.
Two rows decompose into two triangles. In every subsequent row, the center
avoids three distinct colors, and the two outside positions avoid two colors
apiece and must differ. Sorting colors by their first use recovers each
normalized array and counts its injective relabelings. -/

namespace OMA.A222892
open OMA.S_oeis_a222892 Finset
open scoped Classical

def Proper {n q : ℕ} (w : Cell n → Fin q) : Prop :=
  ∀ u v, Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 2 → w u ≠ w v

abbrev Board (n q : ℕ) := {w : Cell n → Fin q // Proper w}

private def prev (n : ℕ) : Fin (n+2) := ⟨n+1,by omega⟩
private def older (n : ℕ) : Fin (n+2) := ⟨n,by omega⟩

private def extension {n q : ℕ} (w : Cell n → Fin q) (row : Fin 3 → Fin q) :
    Cell (n+1) → Fin q := fun (i,j) => Fin.lastCases (row j) (fun k => w (k,j)) i

private def fits {n q : ℕ} (w : Cell (n+2) → Fin q) (f : Fin 3 → Fin q) : Prop :=
  f 0 ≠ f 2 ∧
  f 0 ≠ w (prev n,1) ∧ f 0 ≠ w (older n,0) ∧
  f 2 ≠ w (prev n,1) ∧ f 2 ≠ w (older n,2) ∧
  f 1 ≠ w (prev n,0) ∧ f 1 ≠ w (prev n,2) ∧ f 1 ≠ w (older n,1)

private theorem last_to_old {n q : ℕ} {w : Cell (n+2) → Fin q} {f : Fin 3 → Fin q}
    (hf : fits w f) (i : Fin (n+2)) (j k : Fin 3)
    (hd : Nat.dist (n+2) i.val + Nat.dist j.val k.val = 2) : f j ≠ w (i,k) := by
  have ib := i.isLt
  obtain ⟨a,b,c,d,e,g,h,l⟩ := hf
  have idx : i=older n ∨ i=prev n := by
    by_cases eq : i.val=n+1
    · exact Or.inr (Fin.ext eq)
    · left; apply Fin.ext; change (i:ℕ)=n; unfold Nat.dist at hd; omega
  rcases idx with rfl | rfl <;> fin_cases j <;> fin_cases k <;>
    norm_num [Nat.dist,prev,older] at hd <;> first | assumption | omega

private theorem same_row {q : ℕ} {f : Fin 3 → Fin q} (hf : f 0 ≠ f 2) (j k : Fin 3)
    (hd : Nat.dist j.val k.val = 2) : f j ≠ f k := by
  fin_cases j <;> fin_cases k <;> norm_num [Nat.dist] at hd
  all_goals first | exact hf | exact hf.symm

private theorem extended {n q : ℕ} {w : Cell (n+2) → Fin q} {f : Fin 3 → Fin q} :
    Proper (extension w f) ↔ Proper w ∧ fits w f := by
  constructor
  · intro hw
    constructor
    · rintro ⟨i,j⟩ ⟨k,l⟩ h
      simpa [extension] using hw (i.castSucc,j) (k.castSucc,l) h
    · have old (i : Fin (n+2)) (j k : Fin 3)
            (hd : Nat.dist (n+2) i.val + Nat.dist j.val k.val = 2) : f j ≠ w (i,k) := by
        simpa [extension] using hw (Fin.last (n+2),j) (i.castSucc,k) hd
      refine ⟨?_,old _ _ _ ?_,old _ _ _ ?_,old _ _ _ ?_,old _ _ _ ?_,
        old _ _ _ ?_,old _ _ _ ?_,old _ _ _ ?_⟩
      · simpa [extension] using hw (Fin.last (n+2),0) (Fin.last (n+2),2) (by simp [Nat.dist])
      all_goals simp [Nat.dist,prev,older]
  · rintro ⟨hw,hf⟩ ⟨i,j⟩ ⟨v,k⟩ hd
    cases i using Fin.lastCases with
    | last =>
      cases v using Fin.lastCases with
      | last => simpa [extension] using same_row hf.1 j k (by simpa [Nat.dist] using hd)
      | cast v => simpa [extension] using last_to_old hf v j k hd
    | cast i =>
      cases v using Fin.lastCases with
      | last =>
        have dh : Nat.dist (n+2) i.val + Nat.dist k.val j.val = 2 := by
          change Nat.dist i.val (n+2) + Nat.dist j.val k.val = 2 at hd
          rwa [Nat.dist_comm (n+2) i.val,Nat.dist_comm k.val j.val]
        simpa [extension] using (last_to_old hf i k j dh).symm
      | cast v => simpa [extension] using hw (i,j) (v,k) hd

private noncomputable def splitBoard {n q : ℕ} : Board (n+3) q ≃
    ((b : Board (n+2) q) × {f : Fin 3 → Fin q // fits b.val f}) where
  toFun b := by
    let w : Cell (n+2) → Fin q := fun (i,j) => b.val (i.castSucc,j)
    let f : Fin 3 → Fin q := fun j => b.val (Fin.last (n+2),j)
    have eq : extension w f = b.val := by
      funext ⟨i,j⟩
      cases i using Fin.lastCases <;> simp [extension,w,f]
    have good := extended.mp (eq ▸ b.property)
    exact ⟨⟨w,good.1⟩,⟨f,good.2⟩⟩
  invFun := fun ⟨b,f⟩ => ⟨extension b.val f.val,extended.mpr ⟨b.property,f.property⟩⟩
  left_inv b := by
    apply Subtype.ext
    funext ⟨i,j⟩
    cases i using Fin.lastCases <;> simp [extension]
  right_inv xx := by
    rcases xx with ⟨b,f⟩
    apply Sigma.ext
    · apply Subtype.ext
      funext ⟨i,j⟩
      simp [extension]
    · apply (Subtype.heq_iff_coe_eq (fun g => by simp [fits,extension])).mpr
      funext j
      simp [extension]

private def omit2 {q : ℕ} (a b : Fin q) := (univ : Finset (Fin q)) \ {a,b}
private def omit3 {q : ℕ} (a b c : Fin q) := (univ : Finset (Fin q)) \ {a,b,c}

private theorem size2 {q : ℕ} {a b : Fin q} (ab : a≠b) : (omit2 a b).card = q-2 := by
  simp [omit2,Finset.card_sdiff_of_subset,ab]

private theorem size3 {q : ℕ} {a b c : Fin q} (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    (omit3 a b c).card = q-3 := by simp [omit3,Finset.card_sdiff_of_subset,ab,ac,bc]

private def pairs {q : ℕ} (p a b : Fin q) :=
  ((omit2 p a) ×ˢ (omit2 p b)).filter (fun x => x.1 ≠ x.2)

private theorem size_pairs {q : ℕ} {p a b : Fin q} (pa : p≠a) (pb : p≠b) (ab : a≠b) :
    (pairs p a b).card = (q-2)^2 - (q-3) := by
  let s := (omit2 p a) ×ˢ (omit2 p b)
  have diagonal : s.filter (fun x => ¬x.1≠x.2) = (omit3 p a b).image (fun x => (x,x)) := by
    ext ⟨x,y⟩
    simp [s,omit2,omit3]
    aesop
  have h := s.card_filter_add_card_filter_not (fun x => x.1≠x.2)
  rw [diagonal,Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e),size3 pa pb ab] at h
  change (pairs p a b).card + (q-3) = (omit2 p a ×ˢ omit2 p b).card at h
  rw [Finset.card_product,size2 pa,size2 pb,←pow_two] at h
  omega

private def rowBag {n q : ℕ} (w : Cell (n+2) → Fin q) :=
  omit3 (w (prev n,0)) (w (prev n,2)) (w (older n,1)) ×ˢ
    pairs (w (prev n,1)) (w (older n,0)) (w (older n,2))

private theorem row_mem {n q : ℕ} (w : Cell (n+2) → Fin q) (f : Fin 3 → Fin q) :
    (f 1,f 0,f 2) ∈ rowBag w ↔ fits w f := by
  simp [rowBag,pairs,omit2,omit3,fits]
  tauto

private def rowEquiv {n q : ℕ} (w : Cell (n+2) → Fin q) :
    {f : Fin 3 → Fin q // fits w f} ≃ ↥(rowBag w) where
  toFun f := ⟨(f.val 1,f.val 0,f.val 2),(row_mem w _).mpr f.property⟩
  invFun t := ⟨![t.val.2.1,t.val.1,t.val.2.2],(row_mem w _).mp t.property⟩
  left_inv f := by apply Subtype.ext; funext j; fin_cases j <;> rfl
  right_inv t := by apply Subtype.ext; rfl

private theorem fitted_count {n q : ℕ} (w : Board (n+2) q) :
    Nat.card {f : Fin 3 → Fin q // fits w.val f} = (q-3)*((q-2)^2-(q-3)) := by
  rw [Nat.card_congr (rowEquiv w.val),Nat.card_eq_fintype_card,Fintype.card_coe,rowBag,Finset.card_product,
      size3 (w.property _ _ ?_) (w.property _ _ ?_) (w.property _ _ ?_),
      size_pairs (w.property _ _ ?_) (w.property _ _ ?_) (w.property _ _ ?_)]
  all_goals simp [Nat.dist,prev,older]

theorem labeled_succ (n q : ℕ) (_hq : 3 ≤ q) : Nat.card (Board (n+3) q) =
    Nat.card (Board (n+2) q) * ((q-3)*((q-2)^2-(q-3))) := by
  classical
  rw [Nat.card_congr splitBoard,Nat.card_sigma]
  simp_rw [fitted_count]
  simp [Nat.card_eq_fintype_card]

end OMA.A222892

namespace OMA.A222892
open OMA.S_oeis_a222892

private def endpoints {q : ℕ} (w : Board 1 q) : Fin 2 ↪ Fin q where
  toFun := ![w.val (0,0),w.val (0,2)]
  inj' := by
    intro i j e
    have neq := w.prop (0,0) (0,2) (by decide)
    fin_cases i <;> fin_cases j <;> first | rfl | exact (neq e).elim | exact (neq e.symm).elim

private def oneEquiv (q : ℕ) : Board 1 q ≃ Fin q × (Fin 2 ↪ Fin q) where
  toFun w := (w.val (0,1),endpoints w)
  invFun t := ⟨fun x => ![t.2 0,t.1,t.2 1] x.2,by
    rintro ⟨i,j⟩ ⟨k,l⟩ d e
    have ne : t.2 0 ≠ t.2 1 := fun eq => (by decide : (0:Fin 2)≠1) (t.2.injective eq)
    fin_cases i; fin_cases k; fin_cases j <;> fin_cases l <;>
      first | exact ne e | exact ne e.symm | contradiction⟩
  left_inv w := by
    apply Subtype.ext
    funext ⟨i,j⟩
    fin_cases i; fin_cases j <;> rfl
  right_inv t := by
    apply Prod.ext
    · rfl
    · apply DFunLike.ext
      intro i
      fin_cases i <;> rfl

private def triangle {n q : ℕ} (w : Board (n+2) q) (i : Fin 2) : Fin 3 ↪ Fin q where
  toFun := ![w.val (i.castLE (by omega),0),w.val (i.castLE (by omega),2),
    w.val ((Fin.rev i).castLE (by omega),1)]
  inj' := by
    intro x y eq
    fin_cases i <;> fin_cases x <;> fin_cases y <;> first | rfl | (
      exfalso
      exact w.prop _ _ (by rfl) eq)

private def twoEquiv (q : ℕ) : Board 2 q ≃ (Fin 3 ↪ Fin q) × (Fin 3 ↪ Fin q) where
  toFun w := (triangle (n:=0) w 0,triangle (n:=0) w 1)
  invFun t := ⟨fun x => ![![t.1 0,t.2 2,t.1 1], ![t.2 0,t.1 2,t.2 1]] x.1 x.2,by
    rintro ⟨i,j⟩ ⟨k,l⟩ d e
    have each (f : Fin 3 ↪ Fin q) {x y : Fin 3} (ne : x≠y) : f x≠f y := fun eq => ne (f.injective eq)
    fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
      first | exact each t.1 (by decide) e | exact each t.2 (by decide) e | contradiction⟩
  left_inv w := by
    apply Subtype.ext
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> rfl
  right_inv t := by
    apply Prod.ext <;> apply DFunLike.ext <;> intro i <;> fin_cases i <;> rfl

theorem labeled_one (q : ℕ) : Nat.card (Board 1 q)=q^2*(q-1) := by
  classical
  rw [Nat.card_congr (oneEquiv q),Nat.card_eq_fintype_card,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  simp [Nat.descFactorial_succ,pow_two]
  ring

theorem labeled_two (q : ℕ) : Nat.card (Board 2 q)=(q*(q-1)*(q-2))^2 := by
  classical
  rw [Nat.card_congr (twoEquiv q),Nat.card_eq_fintype_card,Fintype.card_prod,
    Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  simp [Nat.descFactorial_succ,pow_two]
  ring

theorem labeled_impossible (n q : ℕ) (hq : q<3) : Nat.card (Board (n+2) q)=0 := by
  classical
  have : IsEmpty (Board (n+2) q) := ⟨fun w => by
    have b := Fintype.card_le_of_injective _ (triangle w 0).injective
    simp only [Fintype.card_fin] at b
    omega⟩
  simp

end OMA.A222892

namespace OMA.A222892
open OMA.S_oeis_a222892 Finset

private def position {n : ℕ} (x : Cell n) : ℕ := 3*x.1.val+x.2.val

private theorem position_injective {n : ℕ} : Function.Injective (@position n) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ eq
  change 3*i.val+j.val=3*k.val+l.val at eq
  have a := j.isLt
  have b := l.isLt
  have hi : i.val=k.val := by omega
  have hj : j.val=l.val := by omega
  exact Prod.ext (Fin.ext hi) (Fin.ext hj)

private abbrev Normal {n : ℕ} (w : Cell n → Fin 8) :=
  ∀ u c, c < w u → ∃ v, position v < position u ∧ w v = c

private theorem normal_unique {n : ℕ} {w g : Cell n → Fin 8} (nw : Normal w) (ng : Normal g)
    (same : ∀ x y, w x=w y ↔ g x=g y) : w=g := by
  have all (i : ℕ) : ∀ x, position x=i → w x=g x := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro x hx
      rcases lt_trichotomy (w x) (g x) with less|eq|less
      · obtain ⟨y,hy,eq⟩ := ng x (w x) less
        have prev := ih (position y) (hy.trans_eq hx) y rfl
        have bad := (same y x).mp (prev.trans eq)
        exact (less.ne (eq.symm.trans bad)).elim
      · exact eq
      · obtain ⟨y,hy,eq⟩ := nw x (g x) less
        have prev := ih (position y) (hy.trans_eq hx) y rfl
        have bad := (same y x).mpr (prev.symm.trans eq)
        exact (less.ne (eq.symm.trans bad)).elim
  exact funext (fun x => all _ x rfl)

private abbrev Used {n q : ℕ} (w : Cell n → Fin q) := Set.range w

private theorem first_exists {n q : ℕ} (w : Cell n → Fin q) (c : Used w) :
    ∃ i : ℕ, ∃ x, position x=i ∧ w x=c.val := by
  obtain ⟨x,hx⟩ := c.property
  exact ⟨position x,x,rfl,hx⟩

private noncomputable def first {n q : ℕ} (w : Cell n → Fin q) (c : Used w) : ℕ := by
  classical
  exact Nat.find (first_exists w c)

private theorem first_attained {n q : ℕ} (w : Cell n → Fin q) (c : Used w) :
    ∃ x, position x=first w c ∧ w x=c.val := by
  classical
  exact Nat.find_spec (first_exists w c)

private theorem first_le {n q : ℕ} (w : Cell n → Fin q) (x : Cell n) :
    first w ⟨w x,x,rfl⟩ ≤ position x := by
  classical
  exact Nat.find_min' (first_exists w ⟨w x,x,rfl⟩) ⟨x,rfl,rfl⟩

private theorem first_inj {n q : ℕ} (w : Cell n → Fin q) : Function.Injective (first w) := by
  intro c d h
  obtain ⟨x,hx,wx⟩ := first_attained w c
  obtain ⟨y,hy,wy⟩ := first_attained w d
  have eq := position_injective (hx.trans (h.trans hy.symm))
  exact Subtype.ext (wx.symm.trans ((congrArg w eq).trans wy))

private theorem exists_normal {n q : ℕ} (hq : q≤8) (w : Cell n → Fin q) :
    ∃ g : Cell n → Fin 8, Normal g ∧ ∀ x y, g x=g y ↔ w x=w y := by
  classical
  let P : Finset ℕ := univ.image (first w)
  let root (c : Used w) : P := ⟨first w c,mem_image.mpr ⟨c,mem_univ _,rfl⟩⟩
  let ord : Fin P.card ≃o P := P.orderIsoOfFin rfl
  let color (x : Cell n) : Used w := ⟨w x,x,rfl⟩
  have pc : P.card≤8 := calc
    P.card ≤ (univ : Finset (Used w)).card := card_image_le
    _ ≤ q := by simpa using Fintype.card_le_of_injective (fun c : Used w => c.val) Subtype.val_injective
    _ ≤ 8 := hq
  let g (x : Cell n) := (ord.symm (root (color x))).castLE pc
  refine ⟨g,?_,?_⟩
  · intro x c hc
    have less : c.val < (ord.symm (root (color x))).val := hc
    let i : Fin P.card := ⟨c.val,less.trans (ord.symm (root (color x))).isLt⟩
    have lt := ord.strictMono (show i < ord.symm (root (color x)) from less)
    rw [ord.apply_symm_apply] at lt
    obtain ⟨d,_,hd⟩ := mem_image.mp (ord i).property
    obtain ⟨y,hy,wy⟩ := first_attained w d
    have r : root d = ord i := Subtype.ext hd
    have cy : color y = d := Subtype.ext wy
    refine ⟨y,?_,?_⟩
    · exact hy ▸ (hd ▸ lt : first w d < first w (color x)) |>.trans_le (first_le w x)
    · apply Fin.ext
      change (ord.symm (root (color y))).val=c.val
      rw [cy,r,ord.symm_apply_apply]
  · intro x y
    constructor
    · intro h
      have hv := congrArg (fun v : Fin 8 => v.val) h
      have eq : ord.symm (root (color x))=ord.symm (root (color y)) := Fin.ext hv
      have er := congrArg Subtype.val (ord.symm.injective eq)
      exact congrArg Subtype.val (first_inj w er)
    · intro h
      have ce : color x=color y := Subtype.ext h
      simp only [g,ce]

private abbrev Pattern (n : ℕ) := {g : Cell n → Fin 8 // valid g}

private def paint {n q : ℕ} (u : (p : Pattern n) × (Used p.val ↪ Fin q)) : Board n q :=
  ⟨fun x => u.2 ⟨u.1.val x,x,rfl⟩,fun x y hxy eq =>
    u.1.prop.1 x y hxy (congrArg Subtype.val (u.2.injective eq))⟩

private theorem paint_inj (n q : ℕ) : Function.Injective (@paint n q) := by
  rintro ⟨p,e⟩ ⟨r,f⟩ he
  have atx (x : Cell n) : e ⟨p.val x,x,rfl⟩=f ⟨r.val x,x,rfl⟩ :=
    congrFun (congrArg Subtype.val he) x
  have same (x y : Cell n) : p.val x=p.val y ↔ r.val x=r.val y := by
    constructor
    · intro h
      exact congrArg Subtype.val (f.injective ((atx x).symm.trans
        ((congrArg e (Subtype.ext h)).trans (atx y))))
    · intro h
      exact congrArg Subtype.val (e.injective ((atx x).trans
        ((congrArg f (Subtype.ext h)).trans (atx y).symm)))
  have pr : p=r := Subtype.ext (normal_unique p.prop.2 r.prop.2 same)
  subst r
  have ef : e=f := by
    apply DFunLike.ext
    intro c
    obtain ⟨x,hx⟩ := c.prop
    have eq : (⟨p.val x,x,rfl⟩ : Used p.val)=c := Subtype.ext hx
    exact eq ▸ atx x
  simp [ef]

private theorem paint_surj (n q : ℕ) (hq : q≤8) : Function.Surjective (@paint n q) := by
  classical
  rintro ⟨w,proper⟩
  obtain ⟨g,ng,same⟩ := exists_normal hq w
  let p : Pattern n := ⟨g,fun x y dist eq => proper x y dist ((same x y).mp eq),ng⟩
  let chooseX (c : Used g) : Cell n := Classical.choose c.prop
  have chosen (c : Used g) : g (chooseX c)=c.val := Classical.choose_spec c.prop
  let e : Used g ↪ Fin q := ⟨fun c => w (chooseX c),by
    intro c d eq
    exact Subtype.ext ((chosen c).symm.trans (((same _ _).mpr eq).trans (chosen d)))⟩
  refine ⟨⟨p,e⟩,Subtype.ext (funext (fun x => ?_))⟩
  exact (same _ _).mp (chosen ⟨g x,x,rfl⟩)

theorem labeled_to_normalized (n : ℕ) (hn : 0<n) : ∃ c : ℕ → ℕ,
    a n = ∑ k ∈ range 9, c k ∧
    ∀ q : ℕ, q≤8 → Nat.card (Board n q) = ∑ k ∈ range 9, c k * q.descFactorial k := by
  classical
  let k (p : Pattern n) := Fintype.card (Used p.val)
  let c (j : ℕ) := (univ.filter (fun p : Pattern n => k p=j)).card
  have inrange (p : Pattern n) (_ : p∈univ) : k p∈range 9 := by
    have h := Fintype.card_le_of_injective (fun c : Used p.val => c.val) Subtype.val_injective
    rw [Fintype.card_fin] at h
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  refine ⟨c,?_,?_⟩
  · have id := sum_fiberwise_of_maps_to inrange (fun _ : Pattern n => (1:ℕ))
    simpa [a,hn.ne',c,Nat.card_eq_fintype_card] using id.symm
  · intro q hq
    let equiv := Equiv.ofBijective (@paint n q) ⟨paint_inj n q,paint_surj n q hq⟩
    rw [← Nat.card_congr equiv,Nat.card_sigma]
    simp_rw [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin]
    rw [← sum_fiberwise_of_maps_to inrange (fun p => q.descFactorial (k p))]
    apply sum_congr rfl
    intro j hj
    exact sum_const_nat (fun p hp => congrArg q.descFactorial (mem_filter.mp hp).2)

end OMA.A222892

namespace OMA.A222892.Arithmetic
open Finset
open OMA.S_oeis_a222892
def total (f : ℕ → ℕ) : ℕ :=
  14833 * f 0 + 14832 * f 1 + 7420 * f 2 + 2464 * f 3 + 630 * f 4 + 112 * f 5 + 28 * f 6 + 1 * f 8
theorem orbit_sum {N : ℕ} {f : ℕ → ℕ} (c : ℕ → ℕ)
    (hc : N = ∑ k ∈ range 9, c k)
    (hf : ∀ q : ℕ, q ≤ 8 → f q = ∑ k ∈ range 9, c k * q.descFactorial k) :
    40320*N = total f := by
  rw [hc, total, hf 0 (by decide), hf 1 (by decide), hf 2 (by decide), hf 3 (by decide), hf 4 (by decide), hf 5 (by decide), hf 6 (by decide), hf 8 (by decide)] 
  simp only [sum_range_succ, sum_range_zero]
  norm_num [Nat.descFactorial]
  ring

theorem evaluate {b : ℕ → ℕ → ℕ} {a : ℕ → ℕ}
    (orb : ∀ n, 0 < n → 40320*a n = total (b n))
    (one : ∀ q, b 1 q = q^2*(q-1))
    (two : ∀ q, b 2 q = (q*(q-1)*(q-2))^2)
    (small : ∀ n q, q < 3 → b (n+2) q = 0)
    (step : ∀ n q, 3 ≤ q → b (n+3) q = b (n+2) q * ((q-3)*((q-2)^2-(q-3)))) :
    a 1 = 3 ∧ a 2 = 34 ∧ ∀ t, a (t+3) =
      27*3^t + 140*14^t + 390*39^t + 434*155^t := by
  have initial1 := orb 1 (by decide)
  have initial2 := orb 2 (by decide)
  norm_num [total, one] at initial1
  norm_num [total, two] at initial2
  refine ⟨by omega, by omega, ?_⟩
  have power (q) (hq : 3 ≤ q) (t : ℕ) : b (t+2) q =
      (q*(q-1)*(q-2))^2 * ((q-3)*((q-2)^2-(q-3)))^t := by
    induction t with
    | zero => simpa using two q
    | succ t ih => rw [show t+1+2=t+3 by omega, step t q hq, ih, pow_succ]; ring
  intro t
  have h := orb (t+3) (by omega)
  simp only [total] at h
  rw [small (t+1) 0 (by decide)] at h
  rw [small (t+1) 1 (by decide)] at h
  rw [small (t+1) 2 (by decide)] at h
  rw [power 3 (by decide) (t+1)] at h
  rw [power 4 (by decide) (t+1)] at h
  rw [power 5 (by decide) (t+1)] at h
  rw [power 6 (by decide) (t+1)] at h
  rw [power 8 (by decide) (t+1)] at h
  norm_num [pow_succ] at h
  omega

end OMA.A222892.Arithmetic

namespace OMA.A222892.Arithmetic
open PowerSeries

theorem finish {a : ℕ → ℕ} (zero : a 0 = 0) (one : a 1 = 3) (two : a 2 = 34)
    (tail : ∀ t, a (t+3) = 27*3^t + 140*14^t + 390*39^t + 434*155^t) :
    (∀ n : ℕ, 6 < n → (a n : ℤ) =
        211*a (n-1)-9385*a (n-2)+110913*a (n-3)-253890*a (n-4)) ∧
    ((1-3*X)*(1-14*X)*(1-39*X)*(1-155*X) * PowerSeries.mk (fun n => (a n : ℤ)) =
      X*(3-599*X+21972*X^2-138229*X^3-495045*X^4+558558*X^5)) ∧
    (∀ n : ℕ, 2 < n →
      a n = 3^n+5*2^(n-1)*7^(n-2)+14*5^(n-3)*31^(n-2)+10*39^(n-2)) := by
  have recu (n : ℕ) (hn : 6 < n) : (a n : ℤ) =
      211*a (n-1)-9385*a (n-2)+110913*a (n-3)-253890*a (n-4) := by
    obtain ⟨t, rfl⟩ : ∃ t, n=t+7 := ⟨n-7, by omega⟩
    rw [show t+7=t+4+3 by omega, tail, show t+4+3-1=t+3+3 by omega, tail,
      show t+4+3-2=t+2+3 by omega, tail, show t+4+3-3=t+1+3 by omega, tail,
      show t+4+3-4=t+3 by omega, tail]
    push_cast
    simp only [pow_succ]
    ring
  refine ⟨recu, ?_, ?_⟩
  · let F := PowerSeries.mk (fun n => (a n : ℤ))
    change _ * F = _
    have expand : (1-3*X)*(1-14*X)*(1-39*X)*(1-155*X)*F =
        F - C (211:ℤ)*(X^1*F) + C (9385:ℤ)*(X^2*F) -
          C (110913:ℤ)*(X^3*F) + C (253890:ℤ)*(X^4*F) := by
      norm_num
      ring
    have numer : X*(3-599*X+21972*X^2-138229*X^3-495045*X^4+558558*X^5) =
        C (3:ℤ)*X^1 - C (599:ℤ)*X^2 + C (21972:ℤ)*X^3 -
          C (138229:ℤ)*X^4 - C (495045:ℤ)*X^5 + C (558558:ℤ)*X^6 := by
      norm_num
      ring
    rw [expand, numer]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, F, coeff_mk]
    by_cases h : 6 < n
    · simp only [if_pos (by omega : 1 ≤ n), if_pos (by omega : 2 ≤ n),
        if_pos (by omega : 3 ≤ n), if_pos (by omega : 4 ≤ n),
        if_neg (by omega : n ≠ 1), if_neg (by omega : n ≠ 2),
        if_neg (by omega : n ≠ 3), if_neg (by omega : n ≠ 4),
        if_neg (by omega : n ≠ 5), if_neg (by omega : n ≠ 6)]
      linarith [recu n h]
    · have h3 := tail 0
      have h4 := tail 1
      have h5 := tail 2
      have h6 := tail 3
      norm_num at h3 h4 h5 h6
      interval_cases n <;> norm_num [zero, one, two, h3, h4, h5, h6]
  · intro n h
    obtain ⟨t, rfl⟩ : ∃ t, n=t+3 := ⟨n-3,by omega⟩
    rw [tail, show t+3-1=t+2 by omega, show t+3-2=t+1 by omega, show t+3-3=t by omega,
      show (14:ℕ)=2*7 by decide, show (155:ℕ)=5*31 by decide, mul_pow, mul_pow]
    simp only [pow_succ]
    ring

end OMA.A222892.Arithmetic

theorem OMA.solution : type_of% @OMA.S_oeis_a222892.main := by
  let b : ℕ → ℕ → ℕ := fun n q => Nat.card (OMA.A222892.Board n q)
  have orb (n : ℕ) (hn : 0 < n) :
      40320 * OMA.S_oeis_a222892.a n = OMA.A222892.Arithmetic.total (b n) := by
    obtain ⟨c, hc, hf⟩ := OMA.A222892.labeled_to_normalized n hn
    exact OMA.A222892.Arithmetic.orbit_sum c hc hf
  obtain ⟨h1,h2,ht⟩ := OMA.A222892.Arithmetic.evaluate (b := b) orb
    OMA.A222892.labeled_one OMA.A222892.labeled_two
    OMA.A222892.labeled_impossible OMA.A222892.labeled_succ
  exact OMA.A222892.Arithmetic.finish (by simp [OMA.S_oeis_a222892.a]) h1 h2 ht
