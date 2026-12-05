import OMAStatements.S_mo_503894
namespace SymplPlane503894
open OMA.S_mo_503894
abbrev F := ZMod 3
abbrev V := F × F × F
abbrev P := V × V

def mul (a x : V) : V :=
  let (a,b,c) := a
  let (x,y,z) := x
  ((2*a+2*b+c)*x+(b+c)*y+(2*a+b+2*c)*z,
   (2*b+c)*x+(2*a+2*b+2*c)*y+2*c*z,
   2*c*x+(2*b+c)*y+(2*a+2*b)*z)

lemma mul_sub_left (a b x : V) : mul (a-b) x = mul a x - mul b x := by
  rcases a with ⟨a₁,a₂,a₃⟩; rcases b with ⟨d,e,f⟩; rcases x with ⟨x,y,z⟩
  simp only [mul, Prod.sub_def, Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

lemma mul_sub_right (a x y : V) : mul a (x-y) = mul a x - mul a y := by
  rcases a with ⟨a₁,a₂,a₃⟩; rcases x with ⟨d,e,f⟩; rcases y with ⟨x,y,z⟩
  simp only [mul, Prod.sub_def, Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

set_option maxHeartbeats 1200000 in
lemma nonzero_mul : ∀ a x : V, a ≠ 0 → x ≠ 0 → mul a x ≠ 0 := by decide +kernel

lemma inj_left (x : V) (hx : x ≠ 0) : Function.Injective (mul · x) := by
  intro a b h
  change mul a x = mul b x at h
  by_contra hn
  exact nonzero_mul (a-b) x (sub_ne_zero.mpr hn) hx (by rw [mul_sub_left,h,sub_self])

lemma inj_right (a : V) (ha : a ≠ 0) : Function.Injective (mul a) := by
  intro x y h
  by_contra hn
  exact nonzero_mul a (x-y) ha (sub_ne_zero.mpr hn) (by rw [mul_sub_right,h,sub_self])

lemma surj_left (x : V) (hx : x ≠ 0) : Function.Surjective (mul · x) :=
  Finite.surjective_of_injective (inj_left x hx)

lemma surj_right (a : V) (ha : a ≠ 0) : Function.Surjective (mul a) :=
  Finite.surjective_of_injective (inj_right a ha)

lemma mul_zero (a : V) : mul a 0 = 0 := by
  rcases a with ⟨a,b,c⟩
  simp [mul]

lemma zero_mul (a : V) : mul 0 a = 0 := by
  rcases a with ⟨a,b,c⟩
  simp [mul]

def tp (x y : V) : F := 2*(x.1*y.2.2+x.2.1*y.2.1+x.2.2*y.1+x.2.2*y.2.2)
def symp (p q : P) : F := tp p.1 q.2 - tp q.1 p.2

lemma iso (a x y : V) : symp (x,mul a x) (y,mul a y) = 0 := by
  rcases a with ⟨a,b,c⟩; rcases x with ⟨x₁,x₂,x₃⟩; rcases y with ⟨t,u,v⟩
  simp only [symp, tp, mul]; ring_nf
  have h6 : (6 : F) = 0 := by decide
  simp [h6]
abbrev Dir := Option V

def offset : Dir → P → V
  | none, p => p.1
  | some a, p => p.2 - mul a p.1

def line (d : Dir) (c : V) : Set P := {p | offset d p = c}
def lines : Set (Set P) := Set.range (fun dc : Dir × V => line dc.1 dc.2)

lemma line_mem (d : Dir) (c : V) : line d c ∈ lines := ⟨(d,c),rfl⟩

lemma same_dir {d : Dir} {p q : P} : offset d p = offset d q ↔ offset d (q-p) = 0 := by
  cases d with
  | none => exact eq_comm.trans sub_eq_zero.symm
  | some a =>
    change p.2 - mul a p.1 = q.2 - mul a q.1 ↔
      (q.2-p.2)-mul a (q.1-p.1)=0
    rw [mul_sub_right]
    constructor
    · intro h
      rw [show q.2 - p.2 - (mul a q.1 - mul a p.1) =
        (q.2 - mul a q.1) - (p.2 - mul a p.1) by abel,←h,sub_self]
    · intro h
      apply Eq.symm
      apply sub_eq_zero.mp
      rwa [show (q.2 - mul a q.1) - (p.2 - mul a p.1) =
        (q.2-p.2)-(mul a q.1-mul a p.1) by abel]

lemma sep (d : Dir) {c e : V} (hne : c ≠ e) : line d c ∩ line d e = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  exact hne (hp.1.symm.trans hp.2)

lemma meet (d e : Dir) (hne : d ≠ e) (c f : V) : (line d c ∩ line e f).Nonempty := by
  cases d with
  | none =>
    cases e with
    | none => exact (hne rfl).elim
    | some b => exact ⟨(c,f+mul b c),rfl,add_sub_cancel_right ..⟩
  | some a =>
    cases e with
    | none => exact ⟨(f,c+mul a f),add_sub_cancel_right ..,rfl⟩
    | some b =>
      have hab : a ≠ b := fun h => hne (congrArg some h)
      obtain ⟨x,hx⟩ := surj_right (a-b) (sub_ne_zero.mpr hab) (f-c)
      rw [mul_sub_left] at hx
      refine ⟨(x,c+mul a x),add_sub_cancel_right ..,?_⟩
      change c+mul a x-mul b x=f
      rw [show c+mul a x-mul b x = c+(mul a x-mul b x) by abel,hx]
      abel

lemma common_dir {p q : P} (hn : p ≠ q) : ∃! d : Dir, offset d p = offset d q := by
  by_cases hx : p.1 = q.1
  · refine ⟨none,hx,?_⟩
    intro d hd
    cases d with
    | none => rfl
    | some a =>
      have hd' : p.2-mul a p.1=q.2-mul a q.1 := hd
      rw [hx] at hd'
      exact (hn (Prod.ext hx (sub_left_inj.mp hd'))).elim
  · obtain ⟨a,ha⟩ := surj_left (q.1-p.1) (sub_ne_zero.mpr (Ne.symm hx)) (q.2-p.2)
    refine ⟨some a, (same_dir).mpr (sub_eq_zero.mpr ha.symm),?_⟩
    intro d hd
    cases d with
    | none => exact (hx hd).elim
    | some b =>
      have hb : (q.2-p.2)-mul b (q.1-p.1)=0 := same_dir.mp hd
      exact congrArg some (inj_left _ (sub_ne_zero.mpr (Ne.symm hx)) ((sub_eq_zero.mp hb).symm.trans ha.symm))

lemma through {p q : P} (hn : p ≠ q) : ∃! L : Set P, L ∈ lines ∧ p ∈ L ∧ q ∈ L := by
  obtain ⟨d,hd,hu⟩ := common_dir hn
  refine ⟨line d (offset d p), ⟨line_mem ..,rfl,hd.symm⟩, ?_⟩
  rintro L ⟨⟨⟨e,f⟩,rfl⟩,hp,hq⟩
  change offset e p = f at hp
  change offset e q = f at hq
  have he := hu e (hp.trans hq.symm)
  subst f
  subst e
  rfl

lemma parallel {L : Set P} (hL : L ∈ lines) {p : P} (hp : p ∉ L) :
    ∃! M : Set P, M ∈ lines ∧ p ∈ M ∧ M ∩ L = ∅ := by
  rcases hL with ⟨⟨d,c⟩,rfl⟩
  refine ⟨line d (offset d p),⟨line_mem ..,rfl,sep d hp⟩,?_⟩
  rintro M ⟨⟨⟨e,f⟩,rfl⟩,hm,hd⟩
  have he : e=d := by
    by_contra hb
    obtain ⟨x,hx⟩ := meet e d hb f c
    rw [hd] at hx
    exact hx
  subst e
  change offset d p = f at hm
  rw [←hm]

lemma join_line {p q : P} (h : p ≠ q) (d : Dir) {c : V} (hp : p ∈ line d c)
    (hq : q ∈ line d c) : join lines p q = line d c := by
  obtain ⟨L,hL,hU⟩ := through h
  have hD : line d c = L := hU _ ⟨line_mem ..,hp,hq⟩
  unfold join
  rw [if_neg h]
  ext x
  rw [Set.mem_sInter]
  constructor
  · intro hx
    exact hx _ ⟨line_mem ..,hp,hq⟩
  · intro hx M hm
    rw [hU M hm,←hD]
    exact hx
lemma diff_iso {d : Dir} {p q : P} (hp : offset d p = 0) (hq : offset d q = 0) : symp p q = 0 := by
  rcases p with ⟨px,py⟩
  rcases q with ⟨qx,qy⟩
  cases d with
  | none =>
    change px = 0 at hp
    change qx = 0 at hq
    simp [symp,tp,hp,hq]
  | some a =>
    change py - mul a px = 0 at hp
    change qy - mul a qx = 0 at hq
    rw [sub_eq_zero.mp hp,sub_eq_zero.mp hq]
    exact iso ..

lemma lines_iso {p q r s : P} (hpq : p ≠ q)
    (hd : join lines r s ∩ join lines p q = ∅) : symp (q-p) (s-r) = 0 := by
  by_cases hrs : r=s
  · rw [←hrs,sub_self]; simp [symp,tp]
  obtain ⟨d,hde,_⟩ := common_dir hpq
  obtain ⟨e,hee,_⟩ := common_dir hrs
  rw [join_line hpq d rfl hde.symm,join_line hrs e rfl hee.symm] at hd
  have h : e=d := by
    by_contra hb
    obtain ⟨x,hx⟩ := meet e d hb (offset e r) (offset d p)
    rw [hd] at hx
    exact hx
  subst e
  exact diff_iso (same_dir.mp hde) (same_dir.mp hee)

def area (t : Fin 3 → P) : F := symp (t 0) (t 1) + symp (t 1) (t 2) + symp (t 2) (t 0)

lemma delta (p q r s : P) :
    symp p q + symp q s + symp s p - (symp p q + symp q r + symp r p) =
      symp (q-p) (s-r) := by
  simp [symp,tp,Prod.sub_def]
  ring

lemma join_comm (p q : P) : join lines p q = join lines q p := by
  unfold join
  by_cases h : p=q
  · subst q; simp
  · rw [if_neg h,if_neg (Ne.symm h)]
    congr 1
    ext L
    simp [and_left_comm, and_comm]

set_option maxRecDepth 8192 in
lemma t_ne {t : Fin 3 → P} (ht : IsTriangle lines t) {i j : Fin 3} (h : i ≠ j) : t i ≠ t j := by
  intro htij
  have hex : ∀ p q : P, ∃ d : Dir, offset d p = offset d q := by
    intro p q
    by_cases h : p=q
    · exact ⟨none,congrArg (offset none) h⟩
    · obtain ⟨d,hd,_⟩ := common_dir h
      exact ⟨d,hd⟩
  fin_cases i <;> fin_cases j <;> try exact h rfl
  · change t 0 = t 1 at htij
    obtain ⟨d,hd⟩ := hex (t 0) (t 2)
    apply ht _ (line_mem d (offset d (t 0)))
    intro u
    fin_cases u
    · change offset d (t 0) = offset d (t 0)
      exact rfl
    · change offset d (t 1) = offset d (t 0)
      exact congrArg (offset d) htij.symm
    · change offset d (t 2) = offset d (t 0)
      exact hd.symm
  · change t 0 = t 2 at htij
    obtain ⟨d,hd⟩ := hex (t 0) (t 1)
    apply ht _ (line_mem d (offset d (t 0)))
    intro u
    fin_cases u
    · change offset d (t 0) = offset d (t 0)
      exact rfl
    · change offset d (t 1) = offset d (t 0)
      exact hd.symm
    · change offset d (t 2) = offset d (t 0)
      exact congrArg (offset d) htij.symm
  · change t 1 = t 0 at htij
    obtain ⟨d,hd⟩ := hex (t 0) (t 2)
    apply ht _ (line_mem d (offset d (t 0)))
    intro u
    fin_cases u
    · change offset d (t 0) = offset d (t 0)
      exact rfl
    · change offset d (t 1) = offset d (t 0)
      exact congrArg (offset d) htij
    · change offset d (t 2) = offset d (t 0)
      exact hd.symm
  · change t 1 = t 2 at htij
    obtain ⟨d,hd⟩ := hex (t 1) (t 0)
    apply ht _ (line_mem d (offset d (t 1)))
    intro u
    fin_cases u
    · change offset d (t 0) = offset d (t 1)
      exact hd.symm
    · change offset d (t 1) = offset d (t 1)
      exact rfl
    · change offset d (t 2) = offset d (t 1)
      exact congrArg (offset d) htij.symm
  · change t 2 = t 0 at htij
    obtain ⟨d,hd⟩ := hex (t 0) (t 1)
    apply ht _ (line_mem d (offset d (t 0)))
    intro u
    fin_cases u
    · change offset d (t 0) = offset d (t 0)
      exact rfl
    · change offset d (t 1) = offset d (t 0)
      exact hd.symm
    · change offset d (t 2) = offset d (t 0)
      exact congrArg (offset d) htij
  · change t 2 = t 1 at htij
    obtain ⟨d,hd⟩ := hex (t 1) (t 0)
    apply ht _ (line_mem d (offset d (t 1)))
    intro u
    fin_cases u
    · change offset d (t 0) = offset d (t 1)
      exact hd.symm
    · change offset d (t 1) = offset d (t 1)
      exact rfl
    · change offset d (t 2) = offset d (t 1)
      exact congrArg (offset d) htij

lemma delta_zero {a b : Fin 3 → P} (ht : IsTriangle lines a) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : a i=b i) (hj : a j=b j)
    (hd : join lines (a k) (b k) ∩ join lines (a i) (a j) = ∅) : area a = area b := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try contradiction
  · change a 0 = b 0 at hi
    change a 1 = b 1 at hj
    change join lines (a 2) (b 2) ∩ join lines (a 0) (a 1) = ∅ at hd
    have hn : a 0 ≠ a 1 := t_ne ht (by decide : (0 : Fin 3) ≠ 1)
    have hz := lines_iso hn hd
    symm
    apply sub_eq_zero.mp
    calc
      area b - area a =
          symp (a 0) (a 1) + symp (a 1) (b 2) + symp (b 2) (a 0) -
          (symp (a 0) (a 1) + symp (a 1) (a 2) + symp (a 2) (a 0)) := by
        simp only [area, ← hi, ← hj]
      _ = 0 := (delta ..).trans hz
  · change a 0 = b 0 at hi
    change a 2 = b 2 at hj
    change join lines (a 1) (b 1) ∩ join lines (a 0) (a 2) = ∅ at hd
    rw [join_comm (a 0) (a 2)] at hd
    have hn : a 2 ≠ a 0 := t_ne ht (by decide : (2 : Fin 3) ≠ 0)
    have hz := lines_iso hn hd
    symm
    apply sub_eq_zero.mp
    calc
      area b - area a =
          symp (a 2) (a 0) + symp (a 0) (b 1) + symp (b 1) (a 2) -
          (symp (a 2) (a 0) + symp (a 0) (a 1) + symp (a 1) (a 2)) := by
        simp only [area, ← hi, ← hj]
        abel
      _ = 0 := (delta ..).trans hz
  · change a 1 = b 1 at hi
    change a 0 = b 0 at hj
    change join lines (a 2) (b 2) ∩ join lines (a 1) (a 0) = ∅ at hd
    rw [join_comm (a 1) (a 0)] at hd
    have hn : a 0 ≠ a 1 := t_ne ht (by decide : (0 : Fin 3) ≠ 1)
    have hz := lines_iso hn hd
    symm
    apply sub_eq_zero.mp
    calc
      area b - area a =
          symp (a 0) (a 1) + symp (a 1) (b 2) + symp (b 2) (a 0) -
          (symp (a 0) (a 1) + symp (a 1) (a 2) + symp (a 2) (a 0)) := by
        simp only [area, ← hi, ← hj]
      _ = 0 := (delta ..).trans hz
  · change a 1 = b 1 at hi
    change a 2 = b 2 at hj
    change join lines (a 0) (b 0) ∩ join lines (a 1) (a 2) = ∅ at hd
    have hn : a 1 ≠ a 2 := t_ne ht (by decide : (1 : Fin 3) ≠ 2)
    have hz := lines_iso hn hd
    symm
    apply sub_eq_zero.mp
    calc
      area b - area a =
          symp (a 1) (a 2) + symp (a 2) (b 0) + symp (b 0) (a 1) -
          (symp (a 1) (a 2) + symp (a 2) (a 0) + symp (a 0) (a 1)) := by
        simp only [area, ← hi, ← hj]
        abel
      _ = 0 := (delta ..).trans hz
  · change a 2 = b 2 at hi
    change a 0 = b 0 at hj
    change join lines (a 1) (b 1) ∩ join lines (a 2) (a 0) = ∅ at hd
    have hn : a 2 ≠ a 0 := t_ne ht (by decide : (2 : Fin 3) ≠ 0)
    have hz := lines_iso hn hd
    symm
    apply sub_eq_zero.mp
    calc
      area b - area a =
          symp (a 2) (a 0) + symp (a 0) (b 1) + symp (b 1) (a 2) -
          (symp (a 2) (a 0) + symp (a 0) (a 1) + symp (a 1) (a 2)) := by
        simp only [area, ← hi, ← hj]
        abel
      _ = 0 := (delta ..).trans hz
  · change a 2 = b 2 at hi
    change a 1 = b 1 at hj
    change join lines (a 0) (b 0) ∩ join lines (a 2) (a 1) = ∅ at hd
    rw [join_comm (a 2) (a 1)] at hd
    have hn : a 1 ≠ a 2 := t_ne ht (by decide : (1 : Fin 3) ≠ 2)
    have hz := lines_iso hn hd
    symm
    apply sub_eq_zero.mp
    calc
      area b - area a =
          symp (a 1) (a 2) + symp (a 2) (b 0) + symp (b 0) (a 1) -
          (symp (a 1) (a 2) + symp (a 2) (a 0) + symp (a 0) (a 1)) := by
        simp only [area, ← hi, ← hj]
        abel
      _ = 0 := (delta ..).trans hz

lemma area_inv {a b : Fin 3 → P} (h : SameArea lines a b) : area a = area b := by
  induction h with
  | refl => rfl
  | tail _ h' ih =>
    obtain ⟨ht,_,i,j,k,hij,hik,hjk,hi,hj,hd⟩ := h'
    exact ih.trans (delta_zero ht hij hik hjk hi hj hd)
lemma memL {d : Dir} {c : V} {p : P} : p ∈ line d c ↔ offset d p = c := Iff.rfl

def o : V := 0
def e₀ : V := (1,0,0)
def e₁ : V := (0,1,0)
def e₂ : V := (0,0,1)
def anyTri (c : V) : Fin 3 → P := ![(o,o),(e₀,o),(o,c)]

lemma tri (c : V) (hn : c ≠ o) : IsTriangle lines (anyTri c) := by
  rintro L ⟨⟨d,v⟩,rfl⟩ hc
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  change offset d (o,o) = v at h0
  change offset d (e₀,o) = v at h1
  change offset d (o,c) = v at h2
  cases d with
  | none =>
    exact (show o ≠ e₀ by decide) (h0.trans h1.symm)
  | some a =>
    change o - mul a o = v at h0
    change c - mul a o = v at h2
    rw [show o = (0:V) from rfl, mul_zero, sub_zero] at h0
    rw [show o = (0:V) from rfl, mul_zero, sub_zero] at h2
    exact hn (h2.trans h0.symm)

lemma aff : IsAffinePlane lines := by
  refine ⟨fun _ _ h => through h,fun _ hL _ hp => parallel hL hp, (o,o),(e₀,o),(o,e₂),?_⟩
  intro L hL h
  apply tri e₂ (by decide) L hL
  intro i
  apply h
  fin_cases i <;> simp [anyTri]

def a : P := (e₀,o)
def b : P := (e₁,o)
def c : P := (e₂,o)
def A : P := (o,(2,1,2))
def B : P := (o,(2,2,1))
def C : P := (o,(2,0,0))
def axis0 : Set P := line (some o) o
def axis1 : Set P := line none o

lemma not_papp : ¬ IsPappian lines := by
  intro hyp
  have cab : join lines a B = line (some e₂) B.2 :=
    join_line (by decide) _ (memL.mpr (by decide)) (memL.mpr (by decide))
  have cba : join lines A b = line (some e₂) A.2 :=
    join_line (by decide) _ (memL.mpr (by decide)) (memL.mpr (by decide))
  have cbc : join lines b C = line (some ((2,2,2):V)) C.2 :=
    join_line (by decide) _ (memL.mpr (by decide)) (memL.mpr (by decide))
  have ccb : join lines B c = line (some ((2,2,2):V)) B.2 :=
    join_line (by decide) _ (memL.mpr (by decide)) (memL.mpr (by decide))
  have cac : join lines a C = line (some ((2,0,0):V)) C.2 :=
    join_line (by decide) _ (memL.mpr (by decide)) (memL.mpr (by decide))
  have cca : join lines A c = line (some ((0,2,1):V)) A.2 :=
    join_line (by decide) _ (memL.mpr (by decide)) (memL.mpr (by decide))
  have h := hyp axis0 (line_mem ..) axis1 (line_mem ..) a b c A B C
    (by simp only [axis0,axis1,Set.mem_diff,memL]; decide)
    (by simp only [axis0,axis1,Set.mem_diff,memL]; decide)
    (by simp only [axis0,axis1,Set.mem_diff,memL]; decide)
    (by simp only [axis0,axis1,Set.mem_diff,memL]; decide)
    (by simp only [axis0,axis1,Set.mem_diff,memL]; decide)
    (by simp only [axis0,axis1,Set.mem_diff,memL]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [cab,cba]; exact sep _ (by decide))
    (by rw [cbc,ccb]; exact sep _ (by decide))
  rw [cac,cca] at h
  obtain ⟨p,hp⟩ := meet (some ((2,0,0):V)) (some ((0,2,1):V)) (by decide) C.2 A.2
  rw [h] at hp
  exact hp

lemma refute (h : type_of% @OMA.S_mo_503894.main) : False := by
  have hne : area (anyTri e₂) ≠ area (anyTri (0,0,2)) := by decide
  have hb := h P lines aff not_papp (anyTri e₂) (anyTri (0,0,2)) (tri _ (by decide)) (tri _ (by decide))
  exact hne (area_inv hb)

end SymplPlane503894

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503894.main) := SymplPlane503894.refute
