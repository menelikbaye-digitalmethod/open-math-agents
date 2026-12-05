import OMAStatements.S_oeis_a366415


namespace OMA.S_oeis_a366415

def total {α : Type} (f : α → ℕ) (s : List α) := (s.map f).sum
def ar (t : Arch) := (kids t).length
def shallow (f : Forest) := total ar f

mutual
def massT (t : Arch) : ℕ :=
  match t with | .wrap f => 1+massF f
termination_by sizeOf t
def massF (f : Forest) : ℕ :=
  match f with | [] => 0 | t::s => massT t+massF s
termination_by sizeOf f
end

def deep (f : Forest) := total (fun t => total (fun u => massF (kids u)) (kids t)) f

def maxRow (n : ℕ) := (generation n).filter (fun f => f.length=n/2+1)
def nearRow (n : ℕ) := (generation n).filter (fun f => f.length=n/2)
def M (n : ℕ) := (maxRow n).length
def N (n : ℕ) := (nearRow n).length
def Z (n : ℕ) := total deep (nearRow n)
def ends (g : ℕ → ℕ) (f : Forest) := g (ar f.head!)+g (ar f.getLast!)
def tri (p : ℕ) := (p+2).choose 2
def A (n : ℕ) := total (ends id) (maxRow n)
def B (n : ℕ) := total (ends tri) (maxRow n)

def Stars (f : Forest) := ∀ t ∈ f, ∀ u ∈ kids t, kids u=[]

end OMA.S_oeis_a366415


namespace OMA.S_oeis_a366415

theorem cut_eq {α : Type} {f l r : List α} {t : α} (h : (l,t,r)∈cuts f) :
    f=l++t::r := by
  induction f generalizing l with
  | nil => simp [cuts] at h
  | cons a f ih =>
    rw [cuts,List.mem_cons,List.mem_map] at h
    obtain h|⟨⟨ll,tt,rr⟩,hm,eq⟩ := h
    · cases h; rfl
    · cases eq; simp [ih hm]

inductive Occ : ℕ → Forest → Arch → Prop
  | root {f t} : t∈f → Occ 1 f t
  | under {f d t u} : u∈f → Occ d (kids u) t → Occ (d+1) f t

theorem occ_mono {d f g t} (h : Occ d f t) (hfg : ∀ v∈f,v∈g) : Occ d g t := by
  cases h with
  | root ht => exact .root (hfg _ ht)
  | under hu hh => exact .under (hfg _ hu) hh

theorem gen_inv {n : ℕ} {f : Forest} (h : f∈generation n) :
    2*f.length≤n+2 ∧ ∀ d t, Occ d f t → 2*ar t+d≤n := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    rcases n with _|(_|n)
    · simp [generation] at h
    · simp [generation] at h; subst f
      refine ⟨by decide,?_⟩
      intro d t ht
      cases ht with
      | root ht => simp at ht; subst t; decide
      | under ht h => simp at ht; subst_vars; cases h <;> simp [kids] at *
    · rw [generation,List.mem_flatMap] at h
      obtain ⟨g,hg,hf⟩ := h
      obtain ⟨⟨l,t,r⟩,hc,rfl⟩ := List.mem_map.mp hf
      have rebuild := cut_eq hc
      obtain ⟨len,inv⟩ := ih (n+1) (by omega) hg
      have tg : t∈g := by simp [rebuild]
      have lg : ∀ a∈l,a∈g := fun a ha => by simp [rebuild,ha]
      have rg : ∀ a∈r,a∈g := fun a ha => by simp [rebuild,ha]
      rw [rebuild,List.length_append,List.length_cons] at len
      constructor
      · have := inv 1 t (.root tg)
        simp [split,ar] at *; omega
      · intro d u hh
        cases hh with
        | root hu =>
          simp [split] at hu
          rcases hu with rfl|hu|rfl
          · simp [ar,kids]; omega
          · have := inv 2 _ (.under tg (.root hu)); omega
          · simp [ar,kids]; omega
        | under hu hh =>
          simp [split] at hu
          rcases hu with rfl|hu|rfl
          · have := inv _ _ (occ_mono hh lg); omega
          · have := inv _ _ (.under tg (.under hu hh)); omega
          · have := inv _ _ (occ_mono hh rg); omega

theorem gen_roots {n f} (h : f∈generation n) : 2*f.length≤n+2 := (gen_inv h).1

theorem gen_level_two {n f t u} (h : f∈generation n) (ht : t∈f) (hu : u∈kids t) :
    2*ar u+2≤n := (gen_inv h).2 2 u (.under ht (.root hu))

theorem total_append {α} (g : α → ℕ) (l r : List α) :
    total g (l++r)=total g l+total g r := by simp [total]
theorem total_map {α β} (g : β → ℕ) (q : α → β) (l : List α) :
    total g (l.map q)=total (fun t => g (q t)) l := by simp [total,List.map_map,Function.comp_def]
theorem total_flat {α β} (g : β → ℕ) (q : α → List β) (l : List α) :
    total g (l.flatMap q)=total (fun t => total g (q t)) l := by
  induction l with
  | nil => simp [total]
  | cons a l ih => simp [total] at *
                   exact ih

theorem total_congr {α} {g q : α → ℕ} {l : List α}
    (H : ∀ t∈l, g t=q t) : total g l=total q l := by rw [total,total,List.map_congr_left H]

theorem total_sum {α} (g q : α → ℕ) (l : List α) :
    total (fun x => g x+q x) l=total g l+total q l := by
  induction l with
  | nil => simp [total]
  | cons a l ih => simp only [total,List.map_cons,List.sum_cons] at *; omega

theorem total_filter {α} (g : α → ℕ) (p : α → Bool) (l : List α) :
    total g (l.filter p)=total (fun t => if p t then g t else 0) l := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h,total] at * <;> omega

end OMA.S_oeis_a366415


namespace OMA.S_oeis_a366415

abbrev CF := Forest → Arch → Forest → ℕ
def cs (q : CF) (f : Forest) := total (fun p => q p.1 p.2.1 p.2.2) (cuts f)

@[simp] theorem sum_nil {α} (g : α → ℕ) : total g []=0 := rfl
@[simp] theorem sum_cons {α} (g : α → ℕ) (a : α) (s : List α) :
    total g (a::s)=g a+total g s := rfl
@[simp] theorem cs_nil (q : CF) : cs q []=0 := rfl
theorem cs_cons (q : CF) (a : Arch) (s : Forest) :
    cs q (a::s)=q [] a s+cs (fun l t r => q (a::l) t r) s := by
  simp [cs,cuts,total_map]
theorem cs_snoc (q : CF) (s : Forest) (a : Arch) :
    cs q (s++[a])=cs (fun l t r => q l t (r++[a])) s+q s a [] := by
  induction s generalizing q with
  | nil => simp [cs_cons]
  | cons t s ih =>
    rw [List.cons_append,cs_cons,cs_cons,ih]; omega

theorem cs_congr {f : Forest} {a b : CF} (h : ∀ l t r, f=l++t::r → a l t r=b l t r) :
    cs a f=cs b f := by
  apply total_congr
  rintro ⟨l,t,r⟩ hp; exact h _ _ _ (cut_eq hp)

theorem cs_add (f : Forest) (a b : CF) :
    cs (fun l t r => a l t r+b l t r) f=cs a f+cs b f := total_sum _ _ _

theorem cs_focus (f : Forest) (g : Arch → ℕ) :
    cs (fun _ t _ => g t) f=total g f := by
  induction f with
  | nil => rfl
  | cons a f ih => rw [cs_cons,sum_cons,ih]

theorem cs_left (f : Forest) (i v : ℕ) :
    cs (fun l _ _ => if l.length=i then v else 0) f=if i<f.length then v else 0 := by
  induction f generalizing i with
  | nil => simp
  | cons a f ih =>
    cases i with
    | zero =>
      rw [cs_cons]; simp only [List.length_nil,if_true,List.length_cons,Nat.add_one_ne_zero,if_false]
      rw [cs_focus]; simp [total]
    | succ i =>
      rw [cs_cons]
      simp only [List.length_nil,Nat.zero_ne_add_one,if_false,zero_add,List.length_cons,Nat.add_right_cancel_iff]
      rw [ih]; simp

theorem cs_right (f : Forest) (i v : ℕ) :
    cs (fun _ _ r => if r.length=i then v else 0) f=if i<f.length then v else 0 := by
  induction f with
  | nil => simp
  | cons a f ih =>
    rw [cs_cons,ih,List.length_cons]; split_ifs <;> omega

theorem cs_both (q : CF) (a b : Arch) (mid : Forest) :
    cs q (a::(mid++[b]))=q [] a (mid++[b])+
      cs (fun l t r => q (a::l) t (r++[b])) mid+q (a::mid) b [] := by
  rw [cs_cons,cs_snoc]; omega

@[simp] theorem ar_wrap (f : Forest) : ar (.wrap f)=f.length := rfl
@[simp] theorem kids_wrap (f : Forest) : kids (.wrap f)=f := rfl
@[simp] theorem sh_nil : shallow []=0 := rfl
@[simp] theorem sh_cons (t : Arch) (f : Forest) : shallow (t::f)=ar t+shallow f := rfl
@[simp] theorem sh_append (f g : Forest) : shallow (f++g)=shallow f+shallow g := total_append _ _ _

theorem mass_append (f g : Forest) : massF (f++g)=massF f+massF g := by
  induction f with
  | nil => simp [massF]
  | cons a f ih => rw [List.cons_append,massF,massF,ih]; omega

theorem mass_split (l r : Forest) (t : Arch) : massF (split (l,t,r))=massF (l++t::r)+1 := by
  cases t with
  | wrap f =>
    simp only [split,kids_wrap,mass_append,massF,massT]; omega

theorem gen_mass {n f} (hg : f∈generation n) : massF f=n := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    rcases n with _|(_|n)
    · simp [generation] at hg
    · simp [generation] at hg; subst f; simp [massF,massT]
    · rw [generation,List.mem_flatMap] at hg
      obtain ⟨g,hgen,ch⟩ := hg
      obtain ⟨⟨l,t,r⟩,hp,rfl⟩ := List.mem_map.mp ch
      rw [mass_split,←cut_eq hp,ih (n+1) (by omega) hgen]

def under (f : Forest) := total (fun a => massF (kids a)) f

theorem mass_1 (f : Forest) : massF f=f.length+under f := by
  induction f with
  | nil => simp [massF,under]
  | cons a f ih =>
    cases a with | wrap s =>
      simp only [massF,massT,List.length_cons,under,sum_cons,kids_wrap] at *; omega

theorem mass_2 (f : Forest) : massF f=f.length+shallow f+deep f := by
  rw [mass_1]
  have eq : under f=shallow f+deep f := by
    induction f with
    | nil => rfl
    | cons a f ih =>
      have m := mass_1 (kids a)
      simp only [under,shallow,deep,sum_cons,ar] at *; omega
  omega

theorem deep_stars {f : Forest} (h : Stars f) : deep f=0 := by
  have : ∀ a∈f, total (fun u => massF (kids u)) (kids a)=0 := by
    intro a ha
    calc _=total (fun _ : Arch => 0) (kids a) := total_congr fun u hu => by rw [h a ha u hu,massF]
         _ = 0 := by simp [total]
  unfold deep
  calc _=total (fun _ : Arch => 0) f := total_congr this
       _ = 0 := by simp [total]

theorem size_split (l r : Forest) (t : Arch) :
    (split (l,t,r)).length=ar t+2 ∧ shallow (split (l,t,r))=l.length+r.length+shallow (kids t) := by
  simp [split,ar]; omega

end OMA.S_oeis_a366415


namespace OMA.S_oeis_a366415

def obs (n h : ℕ) (w : ℕ → ℕ) (f : Forest) :=
  if f.length=h+2 then w (n-(h+2)-shallow f) else 0

def wingL (n h : ℕ) (w : ℕ → ℕ) : CF := fun l t _ =>
  if l.length=h then w (n-(h+2)-(shallow l+ar t+1)) else 0

def wingR (n h : ℕ) (w : ℕ → ℕ) : CF := fun _ t r =>
  if r.length=h then w (n-(h+2)-(shallow r+ar t+1)) else 0

def marked (n h : ℕ) (w : ℕ → ℕ) (p : ℕ) (t : Arch) :=
  if ar t=h then w (n-(h+2)-(p+1+shallow (kids t))) else 0

def interior (n h : ℕ) (w : ℕ → ℕ) (f : Forest) :=
  total (fun t => total (marked n h w (ar t)) (kids t)) f

theorem total_children (q : Forest → ℕ) (f : Forest) :
    total q (children f)=cs (fun l t r => q (split (l,t,r))) f := by
  simp [children,cs,total_map]

private theorem two_one (n h : ℕ) (w : ℕ → ℕ) (l r : Forest) (t : Arch) :
    total (obs n h w) (children (split (l,t,r))) =
      wingL n h w l t r+wingR n h w l t r+total (marked n h w (ar t)) (kids t) := by
  rw [total_children]
  change cs _ (Arch.wrap l::(kids t++[Arch.wrap r]))=_
  rw [cs_both]
  have middle : cs (fun a u b => obs n h w (split (Arch.wrap l::a,u,b++[Arch.wrap r]))) (kids t)
      =total (marked n h w (ar t)) (kids t) := by
    rw [←cs_focus]
    apply cs_congr
    intro a u b eq
    have len := congrArg List.length eq
    simp only [List.length_append,List.length_cons] at len
    dsimp only [obs,marked]
    rw [(size_split _ _ _).1,(size_split _ _ _).2]
    simp only [List.length_cons,List.length_append,List.length_nil, Nat.zero_add,Nat.add_right_cancel_iff]
    have eq' : a.length+1+(b.length+1)=ar t+1 := by unfold ar; omega
    rw [eq']
  rw [middle]
  have lw : obs n h w (split ([], Arch.wrap l, kids t++[Arch.wrap r]))=wingL n h w l t r := by
    simp [obs,wingL,split,ar,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have rw' : obs n h w (split (Arch.wrap l::kids t,Arch.wrap r,[]))=wingR n h w l t r := by
    simp [obs,wingR,split,ar,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  rw [lw,rw']; omega

theorem two_split (n h : ℕ) (w : ℕ → ℕ) (f : Forest) :
    total (obs n h w) ((children f).flatMap children)=
      cs (wingL n h w) f+cs (wingR n h w) f+interior n h w f := by
  rw [total_flat,total_children]
  simp only [two_one]
  rw [cs_add,cs_add,cs_focus]
  rfl

theorem wing_value (p : ℕ) (w : ℕ → ℕ) (f : Forest) (hg : f∈generation (p+2))
    (stars : f.length=p/2+2 → Stars f) :
    cs (wingL (p+4) (p/2) w) f+cs (wingR (p+4) (p/2) w) f =
      (if f.length=p/2+1 then 2*w (deep f) else 0)+
      (if f.length=p/2+2 then ends (fun v => w (v+1)) f else 0) := by
  let k := p/2
  have len : f.length ≤ k+2 := by have := gen_roots hg; dsimp [k]; omega
  have mas : f.length+shallow f+deep f=p+2 := (mass_2 f).symm.trans (gen_mass hg)
  have L : cs (wingL (p+4) k w) f=if k<f.length then
      (if f.length=k+1 then w (deep f) else w (ar f.getLast!+1)) else 0 := by
    rw [←cs_left]; apply cs_congr
    intro l t r eq
    by_cases hit : l.length=k
    · simp only [wingL,hit,if_true]
      have leq : f.length=l.length+r.length+1 := by simp [eq,Nat.add_assoc]
      have seq : shallow f=shallow l+ar t+shallow r := by simp [eq,Nat.add_assoc]
      by_cases low : f.length=k+1
      · simp only [low,if_true]; congr 1
        have rl : r=[] := List.length_eq_zero_iff.mp (by omega)
        rw [rl,sh_nil] at seq; omega
      · simp only [low,if_false]
        have full : f.length=k+2 := by omega
        have zero := deep_stars (stars full)
        obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (show r.length=1 by omega)
        have ev : f.getLast! = v := by simp [eq,List.getLast!_eq_getLast?_getD]
        simp only [sh_cons,sh_nil] at seq
        rw [ev]; congr 1; omega
    · simp only [wingL,hit,if_false]
  have R : cs (wingR (p+4) k w) f=if k<f.length then
      (if f.length=k+1 then w (deep f) else w (ar f.head!+1)) else 0 := by
    rw [←cs_right]; apply cs_congr
    intro l t r eq
    by_cases hit : r.length=k
    · simp only [wingR,hit,if_true]
      have leq : f.length=l.length+r.length+1 := by simp [eq,Nat.add_assoc]
      have seq : shallow f=shallow l+ar t+shallow r := by simp [eq,Nat.add_assoc]
      by_cases low : f.length=k+1
      · simp only [low,if_true]; congr 1
        have ll : l=[] := List.length_eq_zero_iff.mp (by omega)
        rw [ll,sh_nil] at seq; omega
      · simp only [low,if_false]
        have full : f.length=k+2 := by omega
        have zero := deep_stars (stars full)
        obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (show l.length=1 by omega)
        have ev : f.head! = v := by simp [eq]
        simp only [sh_cons,sh_nil] at seq
        rw [ev]; congr 1; omega
    · simp only [wingR,hit,if_false]
  rw [L,R]
  change _ = (if f.length=k+1 then _ else _)+(if f.length=k+2 then _ else _)
  unfold ends
  change _ = (if f.length=k+1 then 2*w (deep f) else 0)+(if f.length=k+2 then w (ar f.head!+1)+w (ar f.getLast!+1) else 0)
  split_ifs <;> omega

end OMA.S_oeis_a366415


namespace OMA.S_oeis_a366415

theorem sum_vanish {F : Arch → ℕ} {s : Forest} (h : ∀ t∈s,F t=0) : total F s=0 := by
  calc _=total (fun _ : Arch => 0) s := total_congr h
       _=0 := by simp [total]

theorem cs_indexL (g : ℕ → ℕ) (f : Forest) :
    cs (fun l _ _ => g l.length) f=total g (List.range f.length) := by
  induction f using List.reverseRecOn with
  | nil => rfl
  | append_singleton f a ih => rw [cs_snoc,ih]; simp [List.range_succ,total_append]

theorem cs_indexR (g : ℕ → ℕ) (f : Forest) :
    cs (fun _ _ r => g r.length) f=total g (List.range f.length) := by
  induction f with
  | nil => rfl
  | cons a f ih => rw [cs_cons,ih]; simp [List.range_succ,total_append,Nat.add_comm]

def blockCost (n h : ℕ) (w : ℕ → ℕ) (s : Forest) := total (marked n h w s.length) s

theorem inherited_one (p : ℕ) (w : ℕ → ℕ) (g : Forest) (hg : g∈generation (p+1)) :
    total (interior (p+4) (p/2) w) (children g)=
    cs (fun l _ r => blockCost (p+4) (p/2) w l+blockCost (p+4) (p/2) w r) g := by
  rw [total_children]; apply cs_congr
  intro l t r eq
  have ht : t∈g := by simp [eq]
  have m : total (fun v => total (marked (p+4) (p/2) w (ar v)) (kids v)) (kids t)=0 := by
    apply sum_vanish
    intro v hv; apply sum_vanish
    intro u hu
    have lim := (gen_inv hg).2 3 u (.under ht (.under hv (.root hu)))
    have ne : ar u≠p/2 := by omega
    simp [marked,ne]
  simp only [interior,split,sum_cons,total_append,ar_wrap,kids_wrap,sum_nil,m,blockCost]
  omega

def endCost (n h : ℕ) (w : ℕ → ℕ) (p : ℕ) (a : Arch) :=
  total (fun i => marked n h w (i+1) a) (List.range (p+1))

theorem isolated_ends (n h : ℕ) (w : ℕ → ℕ) (a b : Arch) (s : Forest)
    (small : ∀ t∈s,ar t≠h) :
    cs (fun l _ r => blockCost n h w l+blockCost n h w r) (a::(s++[b]))=
      endCost n h w s.length a+endCost n h w s.length b := by
  have van (l : Forest) (p : ℕ) (hl : ∀ t∈l,t∈s) : total (marked n h w p) l=0 :=
    sum_vanish fun t ht => by simp [marked,small t (hl t ht)]
  have midd : cs (fun l _ r => blockCost n h w (a::l)+blockCost n h w (r++[b])) s=
      cs (fun l _ _ => marked n h w (l.length+1) a) s+
      cs (fun _ _ r => marked n h w (r.length+1) b) s := by
    rw [←cs_add]; apply cs_congr
    intro l t r eq
    have vl := van l (l.length+1) (fun u hu => by simp [eq,hu])
    have vr := van r (r.length+1) (fun u hu => by simp [eq,hu])
    simp [blockCost,total_append,vl,vr]
  rw [cs_both,midd,cs_indexL (fun i => marked n h w (i+1) a),
    cs_indexR (fun i => marked n h w (i+1) b)]
  have vs := van s (s.length+1) (fun _ h => h)
  simp [endCost,List.range_succ,blockCost,total_append,vs,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

def bonus (w : ℕ → ℕ) (p : ℕ) := total (fun i => w (p+1-i)) (List.range (p+1))

theorem delayed (p : ℕ) (w : ℕ → ℕ) (f : Forest) (hg : f∈generation p)
    (stars : f.length=p/2+1 → Stars f) :
    total (interior (p+4) (p/2) w) ((children f).flatMap children)=
      if f.length=p/2+1 then ends (bonus w) f else 0 := by
  let h := p/2
  have len : f.length≤h+1 := by have := gen_roots hg; dsimp [h]; omega
  have mas : f.length+shallow f+deep f=p := (mass_2 f).symm.trans (gen_mass hg)
  rw [total_flat,total_children]
  have eq : cs (fun l t r => total (interior (p+4) h w) (children (split (l,t,r)))) f=
      cs (fun l t r => endCost (p+4) h w (ar t) (.wrap l) + endCost (p+4) h w (ar t) (.wrap r)) f := by
    apply total_congr
    rintro ⟨l,t,r⟩ hp
    have rebuild := cut_eq hp
    have ht : t∈f := by simp [rebuild]
    have hs : split (l,t,r)∈generation (p+1) := by
      cases p with
      | zero => simp [generation] at hg
      | succ p => rw [generation]; exact List.mem_flatMap.mpr ⟨f,hg,List.mem_map.mpr ⟨(l,t,r),hp,rfl⟩⟩
    change total (interior (p+4) (p/2) w) (children (split (l,t,r)))=_
    rw [inherited_one p w _ hs]
    apply isolated_ends
    intro u hu; have lim := gen_level_two hg ht hu; dsimp [h]; omega
  rw [eq,cs_add]
  have L : cs (fun l t _ => endCost (p+4) h w (ar t) (.wrap l)) f=
      if h<f.length then bonus w (ar f.getLast!) else 0 := by
    rw [←cs_left]; apply cs_congr
    intro l t r leq
    have ll : f.length=l.length+r.length+1 := by simp [leq,Nat.add_assoc]
    by_cases hit : l.length=h
    · have full : f.length=h+1 := by omega
      have hz := deep_stars (stars full)
      have zero : r=[] := List.length_eq_zero_iff.mp (by omega)
      have es : f.getLast! = t := by simp [leq,zero,List.getLast!_eq_getLast?_getD]
      have sh : shallow f=shallow l+ar t := by simp [leq,zero]
      simp only [hit,if_true,es,endCost,bonus]
      apply total_congr
      intro i hi
      simp only [List.mem_range] at hi
      simp only [marked,ar_wrap,hit,if_true,kids_wrap]
      congr 1; omega
    · simp [endCost,marked,hit,total]
  have R : cs (fun _ t r => endCost (p+4) h w (ar t) (.wrap r)) f=
      if h<f.length then bonus w (ar f.head!) else 0 := by
    rw [←cs_right]; apply cs_congr
    intro l t r leq
    have ll : f.length=l.length+r.length+1 := by simp [leq,Nat.add_assoc]
    by_cases hit : r.length=h
    · have full : f.length=h+1 := by omega
      have hz := deep_stars (stars full)
      have zero : l=[] := List.length_eq_zero_iff.mp (by omega)
      have es : f.head! = t := by simp [leq,zero]
      have sh : shallow f=shallow r+ar t := by simp [leq,zero,Nat.add_comm]
      simp only [hit,if_true,es,endCost,bonus]
      apply total_congr
      intro i hi
      simp only [List.mem_range] at hi
      simp only [marked,ar_wrap,hit,if_true,kids_wrap]
      congr 1; omega
    · simp [endCost,marked,hit,total]
  rw [L,R]; change _ = if f.length=h+1 then _ else _
  unfold ends
  split_ifs <;> omega

end OMA.S_oeis_a366415


namespace OMA.S_oeis_a366415
namespace MaxRowProof

abbrev Choice := Forest × Arch × Forest

def ext (l r : Forest) (p : Choice) : Choice :=
  (l++p.1, p.2.1, p.2.2++r)

theorem cuts_app (f g : Forest) :
    cuts (f++g) = (cuts f).map (ext [] g) ++ (cuts g).map (ext f []) := by
  induction f with
  | nil =>
    have he : ext [] [] = id := by funext p; simp [ext]
    simp [cuts, he]
  | cons a f ih =>
    simp [cuts, ih, List.map_map, ext, Function.comp_def]

theorem cuts_parts {f : Forest} {p : Choice} (hp : p ∈ cuts f) :
    p.1 ++ p.2.1 :: p.2.2 = f := by
  induction f generalizing p with
  | nil => simp [cuts] at hp
  | cons a f ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    simpa using congrArg (List.cons a) (ih hq)

theorem cuts_sandwich (a b : Arch) (mid : Forest) :
    cuts (a::(mid++[b])) =
      ([],a,mid++[b]) :: ((cuts mid).map (ext [a] [b]) ++ [(a::mid,b,[])]) := by
  simp [cuts, cuts_app mid [b], List.map_map, ext, Function.comp_def]

def headResult (l : Forest) (a : Arch) (r : Forest) : Forest :=
  Arch.wrap [] :: (l ++ [Arch.wrap (kids a ++ [Arch.wrap r])])

def tailResult (l : Forest) (a : Arch) (r : Forest) : Forest :=
  Arch.wrap (Arch.wrap l :: kids a) :: (r ++ [Arch.wrap []])

theorem filter_one (l : Forest) (a : Arch) (r : Forest) (k : ℕ)
    (hg : ∀ u ∈ kids a, ar u + 2 ≠ k) :
    (children (split (l,a,r))).filter (fun f => f.length=k) =
      (if l.length+2=k then [headResult l a r] else []) ++
      (if r.length+2=k then [tailResult l a r] else []) := by
  have hi : (((cuts (kids a)).map (ext [Arch.wrap l] [Arch.wrap r])).map split).filter
      (fun f => f.length=k) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro f hf
    obtain ⟨_,hx,rfl⟩ := List.mem_map.mp hf
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    have hu : p.2.1 ∈ kids a := by rw [← cuts_parts hp]; simp
    have h := hg _ hu
    simp [split, ext] at *
    unfold ar at h
    omega
  change ((cuts (_ :: (kids a ++ [_]))).map split).filter _ = _
  rw [cuts_sandwich, List.map_cons, List.map_append, List.filter_cons, List.filter_append, hi]
  simp [split, headResult, tailResult, kids, Nat.add_comm, Nat.add_left_comm,
    List.filter_cons]
  split <;> simp_all

def twiceFiltered (f : Forest) (k : ℕ) :=
  ((children f).flatMap children).filter (fun w => w.length=k+1)

def alternatives (f : Forest) : List Forest := match f with
  | [] => []
  | a::xs => [tailResult [] a xs, headResult (a::xs).dropLast (a::xs).getLast! []]

theorem twice_low {f : Forest} {k : ℕ} (hl : f.length < k)
    (hg : ∀ a ∈ f, ∀ u ∈ kids a, ar u + 2 ≠ k+1) :
    twiceFiltered f k = [] := by
  unfold twiceFiltered children
  rw [List.filter_flatMap, List.flatMap_map]
  apply List.flatMap_eq_nil_iff.mpr
  rintro ⟨l,a,r⟩ hp
  have he := cuts_parts hp
  change l++a::r=f at he
  have ha : a∈f := by rw [←he]; simp
  have hs := congrArg List.length he
  simp only [List.length_append, List.length_cons] at hs
  change (children (split (l,a,r))).filter _ = _
  rw [filter_one l a r _ (hg _ ha)]
  simp [show l.length+2≠k+1 by omega, show r.length+2≠k+1 by omega]

theorem sandwich_alt (a b : Arch) (m : Forest) :
    alternatives (a::(m++[b])) =
    [tailResult [] a (m++[b]), headResult (a::m) b []] := by
  simp only [alternatives]
  change [_, headResult (((a::m)++[b]).dropLast) (((a::m)++[b]).getLast!) []] = _
  rw [List.dropLast_append_cons, List.getLast!_of_getLast? List.getLast?_concat]
  simp

theorem twice_eq {f : Forest} {k : ℕ} (hk : 2 ≤ k) (hf : f.length=k)
    (hg : ∀ a ∈ f, ∀ u ∈ kids a, ar u + 2 ≠ k+1) :
    twiceFiltered f k = alternatives f := by
  obtain ⟨a,s,rfl⟩ := List.exists_cons_of_ne_nil (show f≠[] by rintro rfl; simp at hf; omega)
  have hs : s≠[] := by rintro rfl; simp at hf; omega
  obtain ⟨m,b,eq⟩ : ∃ (m:Forest) (b:Arch), s=m++[b] :=
    ⟨_,_,(List.dropLast_concat_getLast hs).symm⟩
  subst s
  simp only [List.length_cons, List.length_append, List.length_nil] at hf
  have ha := hg a (by simp)
  have hb := hg b (by simp)
  unfold twiceFiltered children
  rw [List.filter_flatMap, List.flatMap_map, cuts_sandwich]
  simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_map, List.flatMap_nil,
    List.append_nil]
  have mid : ((cuts m).flatMap (fun p => (children (split (ext [a] [b] p))).filter
      (fun f => f.length=k+1))) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    rintro ⟨l,x,r⟩ hp
    have he := cuts_parts hp
    change l++x::r=m at he
    have hx : x ∈ a::(m++[b]) := by rw [←he]; simp
    have hlen := congrArg List.length he
    simp only [List.length_append,List.length_cons] at hlen
    change (children (split (a::l,x,r++[b]))).filter _ = _
    rw [filter_one _ _ _ _ (hg _ hx)]
    rw [if_neg (show (a::l).length+2≠k+1 by simp; omega),
      if_neg (show (r++[b]).length+2≠k+1 by simp; omega)]
    rfl
  change (children (split ([],a,m++[b]))).filter _ ++
    (((cuts m).flatMap (fun p => (children (split (ext [a] [b] p))).filter (fun f => f.length=k+1))) ++ (children (split (a::m,b,[]))).filter _) = _
  rw [mid, filter_one _ _ _ _ ha, filter_one _ _ _ _ hb, sandwich_alt]
  simp [show 0+2≠k+1 by omega, show m.length+1+2=k+1 by omega]

theorem filtered_left {α β : Type} (l : List α) (p : α → Bool) (g : α → List β) :
    (l.filter p).flatMap g = l.flatMap (fun x => if p x then g x else []) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases he : p a <;> simp [he,ih]

theorem gen_step (n : ℕ) (hn : 0 < n) : generation (n+1) = (generation n).flatMap children := by
  cases n with
  | zero => omega
  | succ n => rfl

theorem max_row_step (t : ℕ) (ht : 2 ≤ t) :
    maxRow (t+2) = (maxRow t).flatMap alternatives := by
  unfold maxRow
  rw [show t+2=t+1+1 by omega, gen_step (t+1) (by omega), gen_step t (by omega),
    List.flatMap_assoc, List.filter_flatMap, filtered_left]
  apply List.flatMap_congr
  intro f hf
  have hr := gen_roots hf
  have hg : ∀ a∈f, ∀ u∈kids a, ar u + 2 ≠ t/2+1+1 := by
    intro a ha u hu; have hh := gen_level_two hf ha hu; omega
  rw [show (t+1+1)/2=t/2+1 by omega]
  by_cases eq : f.length=t/2+1
  · simp only [eq, decide_true, if_true]
    exact twice_eq (by omega) eq hg
  · simp only [eq, decide_false, Bool.false_eq_true, if_false]
    exact twice_low (by omega) hg

theorem as_sandwich {f : Forest} (hl : 2 ≤ f.length) :
    ∃ a m b, f=a::(m++[b]) := by
  cases f with
  | nil => simp at hl
  | cons a xs =>
    have hx : xs≠[] := by rintro rfl; simp at hl
    exact ⟨a,xs.dropLast,xs.getLast hx,congrArg (List.cons a) (List.dropLast_concat_getLast hx).symm⟩

theorem ends_sandwich (g : ℕ → ℕ) (a b : Arch) (m : Forest) :
    ends g (a::(m++[b])) = g (ar a) + g (ar b) := by
  unfold ends
  change g (ar (a::(m++[b])).head!) + g (ar (((a::m)++[b]).getLast!)) = _
  rw [List.getLast!_of_getLast? List.getLast?_concat]; rfl

theorem tri_next (p : ℕ) : tri (p+1)=tri p + p + 2 := by
  unfold tri
  rw [show p+1+2 = (p+2)+1 by omega, Nat.choose_succ_succ' (p+2) 1]
  simp only [Nat.choose_one_right, show 1+1=2 by decide]
  omega

theorem alt_stats {f : Forest} (hl : 2 ≤ f.length) :
    (alternatives f).length = 2 ∧
    total (ends id) (alternatives f) = ends id f + 2 ∧
    total (ends tri) (alternatives f) = ends tri f + ends id f + 6 := by
  obtain ⟨a,m,b,rfl⟩ := as_sandwich hl
  rw [sandwich_alt]
  simp only [total, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  simp only [tailResult,headResult,ends_sandwich,ar,kids,List.length_cons,List.length_append,
    List.length_nil, id_eq, Nat.zero_add,Nat.add_zero]
  simp only [tri_next, show tri 0=1 by decide]
  exact ⟨True.intro, by omega, by omega⟩

theorem alt_stars {f q : Forest} (hl : 2 ≤ f.length) (h : Stars f) (hq : q∈alternatives f) :
    Stars q := by
  obtain ⟨a,m,b,rfl⟩ := as_sandwich hl
  rw [sandwich_alt] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  have hb : ∀ u ∈ kids b, kids u=[] := h b (by simp)
  rcases hq with rfl | rfl
  · simp_all [Stars, tailResult, kids]
    intro x hx
    rcases hx with hm | rfl | rfl
    · exact h.2 x (Or.inl hm)
    · exact hb
    · simp
  · simp_all [Stars, headResult, kids]
    intro x hx
    rcases hx with hm | rfl
    · exact h.2 x (Or.inl hm)
    · intro u hu
      change u∈kids b++[Arch.wrap []] at hu
      rcases List.mem_append.mp hu with hk | hk
      · exact hb u hk
      · obtain rfl := List.mem_singleton.mp hk
        rfl

end MaxRowProof
open MaxRowProof

theorem maximum_recurrences (t : ℕ) (ht : 2 ≤ t) :
    M (t+2)=2*M t ∧ A (t+2)=A t+2*M t ∧ B (t+2)=B t+A t+6*M t := by
  unfold M A B
  rw [max_row_step t ht, List.length_flatMap, total_flat, total_flat]
  have hl : ∀ f∈maxRow t, 2 ≤ f.length := by
    intro f hf; have hx := (List.mem_filter.mp hf).2; simp at hx; omega
  change total (fun f => (alternatives f).length) (maxRow t) = _ ∧ _
  rw [total_congr (g:=fun f => (alternatives f).length) (q:=fun _ => 2)
        (fun f hf => (alt_stats (hl f hf)).1),
      total_congr (g:=fun f => total (ends id) (alternatives f)) (q:=fun f => ends id f + 2)
        (fun f hf => (alt_stats (hl f hf)).2.1),
      total_congr (g:=fun f => total (ends tri) (alternatives f)) (q:=fun f => ends tri f + ends id f + 6)
        (fun f hf => (alt_stats (hl f hf)).2.2)]
  simp only [total_sum]
  simp [total, Nat.mul_comm]

theorem max_stars {t : ℕ} {f : Forest} (ht : 2 ≤ t) (hf : f∈generation t) (hl : f.length=t/2+1) :
    Stars f := by
  induction t using Nat.strong_induction_on generalizing f with
  | h t ih =>
    obtain rfl | rfl | hx : t=2 ∨ t=3 ∨ 4≤t := by omega
    · simp [generation,children,cuts,split,kids] at hf
      subst f; simp [Stars,kids]
    · simp [generation,children,cuts,split,kids] at hf
      rcases hf with rfl|rfl <;> simp [Stars,kids]
    obtain ⟨s,rfl⟩ : ∃ s, t=s+2 := ⟨t-2,by omega⟩
    have hs : 2 ≤ s := by omega
    have hm : f∈maxRow (s+2) := List.mem_filter.mpr ⟨hf,by simpa using hl⟩
    rw [max_row_step s hs] at hm
    obtain ⟨g,hg,hfg⟩ := List.mem_flatMap.mp hm
    obtain ⟨hp,hd⟩ := List.mem_filter.mp hg
    simp at hd
    exact alt_stars (by omega) (ih s (by omega) hs hp hd) hfg

end OMA.S_oeis_a366415

namespace OMA.S_oeis_a366415

private theorem gen_next (p : ℕ) (hp : 1≤p) : generation (p+1)=(generation p).flatMap children := by
  cases p with | zero => omega | succ p => rfl

theorem two_gen (g : Forest → ℕ) (p : ℕ) (hp : 1≤p) :
    total g (generation (p+2))=total (fun f => total g ((children f).flatMap children)) (generation p) := by
  rw [gen_next (p+1) (by omega),gen_next p hp,List.flatMap_assoc,total_flat]

private theorem total_twice {α} (g : α → ℕ) (l : List α) :
    total (fun t => 2*g t) l=2*total g l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [sum_cons,sum_cons,ih]; omega

theorem near_step (p : ℕ) (hp : 2≤p) (w : ℕ → ℕ) :
    total (fun f => w (deep f)) (nearRow (p+4)) =
    2*total (fun f => w (deep f)) (nearRow (p+2))+
      total (ends (fun v => w (v+1))) (maxRow (p+2))+
      total (ends (bonus w)) (maxRow p) := by
  have hh : (p+4)/2=p/2+2 := by omega
  have hh' : (p+2)/2=p/2+1 := by omega
  have first : total (fun f => w (deep f)) (nearRow (p+4)) =
      total (obs (p+4) (p/2) w) (generation (p+4)) := by
    rw [nearRow,total_filter]; apply total_congr
    intro f hf
    have ma := (mass_2 f).symm.trans (gen_mass hf)
    simp only [hh,obs,decide_eq_true_eq]
    split <;> rename_i eq
    · congr 1; omega
    · rfl
  rw [first,two_gen _ (p+2) (by omega)]
  have T : total (fun f => total (obs (p+4) (p/2) w) ((children f).flatMap children)) (generation (p+2)) =
      total (fun f => ((if f.length=p/2+1 then 2*w (deep f) else 0)+
         (if f.length=p/2+2 then ends (fun v => w (v+1)) f else 0))+
          interior (p+4) (p/2) w f) (generation (p+2)) := by
    apply total_congr; intro f hf
    rw [two_split,wing_value p w f hf (fun h => max_stars (by omega) hf (by omega))]
  rw [T,total_sum,total_sum]
  have de : total (interior (p+4) (p/2) w) (generation (p+2)) =
      total (ends (bonus w)) (maxRow p) := by
    rw [two_gen _ p (by omega),maxRow,total_filter]
    apply total_congr; intro f hf
    simpa only [decide_eq_true_eq] using delayed p w f hf (max_stars hp hf)
  rw [de,←total_twice]
  simp only [nearRow,maxRow,total_filter,hh',decide_eq_true_eq,show p/2+1+1=p/2+2 by omega]

theorem total_const {α} (v : ℕ) (f : List α) : total (fun _ => v) f=v*f.length := by
  induction f with
  | nil => simp
  | cons a f ih => rw [sum_cons,List.length_cons,ih]; ring

private theorem bonus_one (p : ℕ) : bonus (fun _ => 1) p=p+1 := by simp [bonus,total_const]
private theorem bonus_id (p : ℕ) : bonus id p=tri p := by
  induction p with
  | zero => decide
  | succ p ih =>
    unfold bonus at ih ⊢
    rw [List.range_succ_eq_map,sum_cons,total_map]
    have sub (i : ℕ) : p+1+1-(i+1)=p+1-i := by omega
    simp only [id_eq,Nat.sub_zero,sub] at *
    rw [ih]; simp [tri,Nat.choose_succ_succ]; ring

theorem near_recurrences (p : ℕ) (hp : 2≤p) :
    N (p+4)=2*N (p+2)+2*M (p+2)+A p+2*M p ∧
    Z (p+4)=2*Z (p+2)+2*M (p+2)+A (p+2)+B p := by
  have one := near_step p hp (fun _ => 1)
  have ide := near_step p hp id
  have ep : ends (fun v => v+1) = fun f => ends id f+2 := by funext f; simp [ends]; omega
  have ef : ends (bonus (fun _ => 1))=ends (fun v => v+1) := by funext f; simp [ends,bonus_one]
  have ei : ends (bonus id)=ends tri := by funext f; simp [ends,bonus_id]
  have e1 : (ends (fun _ => 1))=(fun _ => 2) := rfl
  simp only [ef,e1,ei, id_eq, ep,total_sum,total_const,one_mul] at one ide
  change total deep (nearRow (p+4))=2*total deep (nearRow (p+2))+
    (total (ends id) (maxRow (p+2))+2*(maxRow (p+2)).length)+total (ends tri) (maxRow p) at ide
  unfold N M A Z B
  constructor <;> omega

theorem generation_total (n : ℕ) : a n+Z n=(n+n/2)*N n := by
  unfold a Z N
  change total List.length ((nearRow n).flatMap children)+total deep (nearRow n)=(n+n/2)*(nearRow n).length
  rw [total_flat,←total_sum,←total_const]
  apply total_congr
  intro f hf
  obtain ⟨hg,hlen⟩ := List.mem_filter.mp hf
  have len : f.length=n/2 := of_decide_eq_true hlen
  have mas := (mass_2 f).symm.trans (gen_mass hg)
  rw [total_children]
  have y : cs (fun l t r => (split (l,t,r)).length) f = shallow f+2*f.length := by
    have eq := cs_focus f (fun t => ar t+2)
    simpa only [(size_split _ _ _).1,total_sum,total_const,shallow] using eq
  rw [y]; omega

end OMA.S_oeis_a366415


namespace OMA.S_oeis_a366415

open Filter Topology

/-- Statistics of the maximum row, the next row, and the two endpoint moments. -/
structure ArchRecurrences (M N Z A B : ℕ → ℕ) : Prop where
  m2 : M 2 = 1
  m3 : M 3 = 2
  a2 : A 2 = 0
  a3 : A 3 = 2
  b2 : B 2 = 2
  b3 : B 3 = 8
  n4 : N 4 = 2
  n5 : N 5 = 6
  z4 : Z 4 = 2
  z5 : Z 5 = 8
  mstep : ∀ t, 2 ≤ t → M (t+2) = 2*M t
  astep : ∀ t, 2 ≤ t → A (t+2) = A t + 2*M t
  bstep : ∀ t, 2 ≤ t → B (t+2) = B t + A t + 6*M t
  nstep : ∀ t, 2 ≤ t → N (t+4) = 2*N (t+2) + 2*M (t+2) + A t + 2*M t
  zstep : ∀ t, 2 ≤ t → Z (t+4) = 2*Z (t+2) + 2*M (t+2) + A (t+2) + B t

variable {M N Z A B : ℕ → ℕ} (h : ArchRecurrences M N Z A B)
include h

theorem arch_max_stats (n : ℕ) (hn : 2 ≤ n) :
    M n = 2^((n-1)/2) ∧ A n + 2 = 2*M n ∧ B n ≤ 8*M n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain rfl | rfl | hl : n = 2 ∨ n = 3 ∨ 4 ≤ n := by omega
    · simp [h.m2, h.a2, h.b2]
    · simp [h.m3, h.a3, h.b3]
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n-2, by omega⟩
    have ht : 2 ≤ t := by omega
    obtain ⟨hm, ha, hb⟩ := ih t (by omega) ht
    rw [h.mstep t ht, h.astep t ht, h.bstep t ht]
    refine ⟨?_, by omega, by omega⟩
    rw [show (t+2-1)/2 = (t-1)/2+1 by omega, pow_succ, ←hm, Nat.mul_comm]

theorem arch_near_stats (n : ℕ) (hn : 4 ≤ n) :
    N n = (n-4)*M n + 2 ∧ Z n ≤ 4*N n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain rfl | rfl | hl : n = 4 ∨ n = 5 ∨ 6 ≤ n := by omega
    · simp [h.n4, h.z4]
    · have hm := h.mstep 3 (by decide)
      norm_num [h.n5, h.z5, h.m3] at hm ⊢
      omega
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 4 := ⟨n-4, by omega⟩
    have ht : 2 ≤ t := by omega
    have ht' : 2 ≤ t+2 := by omega
    obtain ⟨hn', hz'⟩ := ih (t+2) (by omega) (by omega)
    obtain ⟨_, ha, hb⟩ := arch_max_stats h t ht
    obtain ⟨_, ha', _⟩ := arch_max_stats h (t+2) ht'
    rw [h.zstep t ht, h.nstep t ht, show t+4=t+2+2 by omega, h.mstep (t+2) ht']
    constructor
    · rw [hn', show t+2+2-4=t by omega]
      have he : (t+2-4+2)*M (t+2)=t*M (t+2) := by rw [show t+2-4+2=t by omega]
      have hm := h.mstep t ht
      nlinarith [he]
    · omega

theorem arch_ratio_bound {a : ℕ → ℕ}
    (child : ∀ n, 4 ≤ n → a n + Z n = (n+n/2)*N n) (n : ℕ) (hn : 4 ≤ n) :
    |(a n : ℝ) / ((n/2 : ℕ) * (N n : ℝ)) - 3| ≤ 4 / (n/2 : ℕ) := by
  obtain ⟨hN, hZ⟩ := arch_near_stats h n hn
  have hK : (0:ℝ) < (n/2 : ℕ) := by exact_mod_cast (show 0 < n/2 by omega)
  have hP : (0:ℝ) < N n := by exact_mod_cast (show 0 < N n by omega)
  have hz : (Z n : ℝ) ≤ 4 * (N n : ℝ) := by exact_mod_cast hZ
  have hl : 3*(n/2)*N n ≤ a n + Z n := by
    rw [child n hn]; exact Nat.mul_le_mul_right _ (by omega)
  have hu : a n + Z n ≤ (3*(n/2)+1)*N n := by
    rw [child n hn]; exact Nat.mul_le_mul_right _ (by omega)
  have hl' : 3*(n/2 : ℕ)*(N n : ℝ) ≤ (a n : ℝ) + Z n := by exact_mod_cast hl
  have hu' : (a n : ℝ) + Z n ≤ (3*(n/2 : ℕ)+1)*(N n : ℝ) := by exact_mod_cast hu
  have hnz : (0:ℝ) ≤ Z n := by positivity
  rw [abs_le]
  constructor
  · apply (le_sub_iff_add_le).2
    apply (le_div_iff₀ (mul_pos hK hP)).2
    field_simp
    nlinarith
  · apply (sub_le_iff_le_add).2
    apply (div_le_iff₀ (mul_pos hK hP)).2
    field_simp
    nlinarith

theorem arch_ratio_limit {a : ℕ → ℕ}
    (child : ∀ n, 4 ≤ n → a n + Z n = (n+n/2)*N n) :
    Tendsto (fun n => (a n : ℝ) / ((n/2 : ℕ)*(N n : ℝ))) atTop (𝓝 3) := by
  have hlim : Tendsto (fun n : ℕ => (4 : ℝ) / (n/2 : ℕ)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_natCast_atTop_atTop.comp (Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0))) _
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨b, hb⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨max 4 b, fun n hn => ?_⟩
  have hh := hb n (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hh
  exact (arch_ratio_bound h child n (by omega)).trans_lt hh

end OMA.S_oeis_a366415

namespace OMA.S_oeis_a366415
variable {M N Z A B : ℕ → ℕ} (h : ArchRecurrences M N Z A B)
include h

theorem arch_second_moment (n : ℕ) (hn : 2 ≤ n) :
    B n+n+4+n%2=8*M n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain rfl | rfl | hb : n=2 ∨ n=3 ∨ 4≤n := by omega
    · norm_num [h.b2,h.m2]
    · norm_num [h.b3,h.m3]
    obtain ⟨t,rfl⟩ : ∃ t, n=t+2 := ⟨n-2,by omega⟩
    have ht : 2 ≤ t := by omega
    have hm := ih t (by omega) ht
    have ha := (arch_max_stats h t ht).2.1
    rw [h.bstep t ht, h.mstep t ht]
    omega

theorem arch_exact_defect (n : ℕ) (hn : 4 ≤ n) :
    Z n+(4-n%2)*M n=2*N n+n+2+n%2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain rfl | rfl | hb : n=4 ∨ n=5 ∨ 6≤n := by omega
    · norm_num [h.z4,h.n4,show M 4=2 by simpa [h.m2] using h.mstep 2 (by decide)]
    · norm_num [h.z5,h.n5,show M 5=4 by simpa [h.m3] using h.mstep 3 (by decide)]
    obtain ⟨t,rfl⟩ : ∃ t, n=t+4 := ⟨n-4,by omega⟩
    have ht : 2 ≤ t := by omega
    have ht' : 2 ≤ t+2 := by omega
    have hh := ih (t+2) (by omega) (by omega)
    have ha := (arch_max_stats h t ht).2.1
    have ha' := (arch_max_stats h (t+2) ht').2.1
    have hB := arch_second_moment h t ht
    rw [h.zstep t ht,h.nstep t ht,show t+4=t+2+2 by omega,h.mstep (t+2) ht']
    have hM := h.mstep t ht
    rcases (show t%2=0 ∨ t%2=1 by omega) with he|he <;>
      simp only [Nat.add_mod_right, he] at hh ⊢ <;> omega

end OMA.S_oeis_a366415

namespace OMA.S_oeis_a366415

private def undo (f : Forest) : Forest × Arch × Forest :=
  (kids f.head!, .wrap f.tail.dropLast, kids f.getLast!)

private theorem undo_split (c : Forest × Arch × Forest) : undo (split c)=c := by
  obtain ⟨l,⟨t⟩,r⟩ := c
  have last : ((Arch.wrap l :: t) ++ [Arch.wrap r]).getLast! = Arch.wrap r :=
    List.getLast!_of_getLast? List.getLast?_concat
  simp [undo,split,kids] at *
  exact congrArg kids last

theorem no_repetitions (n : ℕ) : (generation n).Nodup := by
  have inject : Function.Injective split := Function.LeftInverse.injective undo_split
  have nc {α : Type} (s : List α) : (cuts s).Nodup := by
    induction s with
    | nil => simp [cuts]
    | cons t s ih =>
      rw [cuts,List.nodup_cons]
      constructor
      · simp
      · apply ih.map
        rintro ⟨l,u,r⟩ ⟨l',u',r'⟩ hh
        simpa using hh
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|(_|n)
    · simp [generation]
    · simp [generation]
    · rw [generation,List.nodup_flatMap]
      refine ⟨fun f _ => (nc f).map inject, (ih (n+1) (by omega)).imp ?_⟩
      intro f g ne t hf hg
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp hg
      have same := inject eq
      subst y
      obtain ⟨l,u,r⟩ := x
      exact ne ((cut_eq hx).trans (cut_eq hy).symm)

end OMA.S_oeis_a366415


namespace OMA.S_oeis_a366415

theorem actual_recurrences : ArchRecurrences M N Z A B where
  m2 := by decide +kernel
  m3 := by decide +kernel
  a2 := by decide +kernel
  a3 := by decide +kernel
  b2 := by decide +kernel
  b3 := by decide +kernel
  n4 := by decide +kernel
  n5 := by decide +kernel
  z4 := by
    have h := generation_total 4
    rw [show a 4=10 by decide +kernel, show N 4=2 by decide +kernel] at h
    omega
  z5 := by
    have h := generation_total 5
    rw [show a 5=34 by decide +kernel, show N 5=6 by decide +kernel] at h
    omega
  mstep := fun t ht => (maximum_recurrences t ht).1
  astep := fun t ht => (maximum_recurrences t ht).2.1
  bstep := fun t ht => (maximum_recurrences t ht).2.2
  nstep := fun t ht => (near_recurrences t ht).1
  zstep := fun t ht => (near_recurrences t ht).2

private theorem denom_eq (n : ℕ) (hn : 4 ≤ n) : (b n:ℝ)=(n/2:ℕ)*(N n:ℝ) := by
  have u : b n=(n/2)*N n := by
    rw [b,(arch_near_stats actual_recurrences n hn).1,
      (arch_max_stats actual_recurrences n (by omega)).1,Nat.mul_comm]
  exact_mod_cast u

theorem ford_limit : Filter.Tendsto (fun n : ℕ => (a n:ℝ)/(b n:ℝ)) Filter.atTop (nhds 3) := by
  apply (arch_ratio_limit actual_recurrences (fun n _ => generation_total n)).congr'
  filter_upwards [Filter.eventually_ge_atTop (4:ℕ)] with n hn
  rw [denom_eq n hn]

theorem ford_error (n : ℕ) (hn : 4 ≤ n) : |(a n:ℝ)/(b n:ℝ)-3| ≤ 4/(n/2:ℕ) := by
  rw [denom_eq n hn]
  exact arch_ratio_bound actual_recurrences (fun t _ => generation_total t) n hn

theorem ford_exact (n : ℕ) (hn : 4 ≤ n) :
    a n+n+2+n%2=(n+n/2-2)*((n-4)*2^((n-1)/2)+2)+(4-n%2)*2^((n-1)/2) := by
  have ex := arch_exact_defect actual_recurrences n hn
  have ch := generation_total n
  have hm := (arch_max_stats actual_recurrences n (by omega)).1
  have hN := (arch_near_stats actual_recurrences n hn).1
  have u : (n+n/2)*N n=(n+n/2-2)*N n+2*N n := by rw [←Nat.add_mul]; congr 1; omega
  rw [u] at ch
  rw [←hm,←hN]
  omega

end OMA.S_oeis_a366415


theorem OMA.solution : type_of% @OMA.S_oeis_a366415.main := by
  exact ⟨S_oeis_a366415.ford_limit, S_oeis_a366415.ford_error,
    S_oeis_a366415.ford_exact, S_oeis_a366415.no_repetitions⟩
