import OMAStatements.S_oeis_a194894
namespace OMA.S_oeis_a194894
private def anyFirst {R : Type*} [CommRing R] (A : Mat R) := ∃ B C, cycle A B C

private lemma zero_any {R : Type*} [CommRing R] : anyFirst (0 : Mat R) :=
  ⟨0,0,by simp [cycle,bracket]⟩

private lemma first_iff {R : Type*} [CommRing R] {A : Mat R} :
    first A ↔ anyFirst A ∧ A≠0 := by
  constructor
  · rintro ⟨B,C,H,H1,_,_⟩
    refine ⟨⟨B,C,H⟩,?_⟩
    rintro rfl
    exact H1 (by simpa [bracket] using H.2.2)
  · rintro ⟨⟨B,C,H⟩,ha⟩
    obtain ⟨ab,bc,ca⟩ := H
    refine ⟨B,C,⟨ab,bc,ca⟩,?_,?_,?_⟩
    · rintro rfl; simp [bracket] at ab
      rw [←ab] at bc; exact ha (by simpa [bracket] using bc.symm)
    · rintro rfl; exact ha (by simpa [bracket] using bc.symm)
    · rintro rfl; simp [bracket] at ca
      rw [←ca] at bc; exact ha (by simpa [bracket] using bc.symm)

private lemma regularity {R : Type*} [CommRing R] {A : Mat R} (any : anyFirst A) :
    A.trace=0 ∧ (1-4*A.det) • A=0 ∧ (1-4*A.det)*A.det=0 := by
  obtain ⟨B,C,ab,bc,ca⟩ := any
  have tr : A.trace=0 := by
    rw [←bc,bracket,Matrix.trace_sub,Matrix.trace_mul_comm]; simp
  let d:=(A 0 0-A 1 1)^2+4*A 0 1*A 1 0
  have idn : bracket (bracket A (bracket C A)) A = (-d) • bracket C A := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [bracket,d,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  rw [ca,ab,ca] at idn
  have ho : A=(-d) • A := by
    calc A = bracket B C := bc.symm
         _ = bracket ((-d) • B) C := congrArg (fun M => bracket M C) idn
         _ = (-d) • A := by rw [←bc]; unfold bracket; simp [smul_sub]
  have diag : A 0 0+A 1 1=0 := by simpa [Matrix.trace,Fin.sum_univ_two] using tr
  have hd : -d=4*A.det := by
    dsimp [d]; rw [Matrix.det_fin_two]; linear_combination -(A 0 0+A 1 1)*diag
  rw [hd] at ho
  have z : (1-4*A.det) • A=0 := by rw [sub_smul,one_smul,←ho,sub_self]
  refine ⟨tr,z,?_⟩
  have h0 := congrFun (congrFun z 0) 0
  have h1 := congrFun (congrFun z 0) 1
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at h0 h1
  rw [Matrix.det_fin_two]
  rw [Matrix.det_fin_two] at h0 h1
  linear_combination (A 1 1)*h0-(A 1 0)*h1

private abbrev red (p e : ℕ) := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero e)) (ZMod p)

private lemma unit_red {p e : ℕ} (hp : p.Prime) (a : ZMod (p^(e+1))) :
    IsUnit a ↔ red p e a ≠ 0 := by
  have : NeZero (p^(e+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val a]
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega),map_natCast]
  exact not_congr (ZMod.natCast_eq_zero_iff _ _).symm

private lemma regular_local {p e : ℕ} (hp : p.Prime) {A : Mat (ZMod (p^(e+1)))} (any : anyFirst A) :
    A=0 ∨ A.trace=0 ∧ 4*A.det=1 := by
  obtain ⟨tr,z,d⟩ := regularity any
  by_cases h : red p e (1-4*A.det)≠0
  · left
    obtain ⟨u,hu⟩ := (unit_red hp _).2 h
    rw [←hu] at z
    have := congrArg (fun M => (↑u⁻¹:ZMod (p^(e+1))) • M) z
    simpa [smul_smul] using this
  · right
    have : Fact p.Prime := ⟨hp⟩
    have t : red p e A.det ≠ 0 := by
      intro bad
      have zbad : red p e (1-4*A.det)=0 := by simpa only [not_not] using h
      rw [map_sub,map_one,map_mul,bad,mul_zero,sub_zero] at zbad
      exact one_ne_zero zbad
    have u := (unit_red hp _).2 t
    have w : 1-4*A.det=0 := u.mul_left_cancel (by simpa [mul_comm] using d)
    exact ⟨tr,by linear_combination -w⟩

private lemma mapAny {R S : Type*} [CommRing R] [CommRing S] (f : Mat R →+* Mat S) {A : Mat R} :
    anyFirst A → anyFirst (f A) := by
  rintro ⟨B,C,ab,bc,ca⟩
  refine ⟨f B,f C,?_,?_,?_⟩
  all_goals first | simpa [bracket] using congrArg f ab | simpa [bracket] using congrArg f bc |
    simpa [bracket] using congrArg f ca

private def splitMat {R S : Type*} [CommRing R] [CommRing S] : Mat (R×S) ≃ Mat R × Mat S where
  toFun A := ((RingHom.fst R S).mapMatrix A,(RingHom.snd R S).mapMatrix A)
  invFun v i j := (v.1 i j,v.2 i j)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma anySplit {R S : Type*} [CommRing R] [CommRing S] (A : Mat (R×S)) :
    anyFirst A ↔ anyFirst (splitMat A).1 ∧ anyFirst (splitMat A).2 := by
  constructor
  · intro h; exact ⟨mapAny _ h,mapAny _ h⟩
  · rintro ⟨⟨B,C,ab,bc,ca⟩,⟨B',C',ab',bc',ca'⟩⟩
    refine ⟨splitMat.symm (B,B'),splitMat.symm (C,C'),?_,?_,?_⟩
    all_goals apply splitMat.injective; apply Prod.ext
    all_goals first
      | change (RingHom.fst R S).mapMatrix (bracket _ _)=_; rw [bracket,map_sub,map_mul,map_mul]; first | exact ab | exact bc | exact ca
      | change (RingHom.snd R S).mapMatrix (bracket _ _)=_; rw [bracket,map_sub,map_mul,map_mul]; first | exact ab' | exact bc' | exact ca'

private lemma cardAny (n : ℕ) (hn : 0 < n) :
    Nat.card {A : Mat (ZMod n) // anyFirst A}=b n+1 := by
  classical
  have : NeZero n := ⟨by omega⟩
  let T := {A : Mat (ZMod n) // anyFirst A}
  let P (A : T) := A.val≠0
  let f : {a : T // P a} ≃ {A : Mat (ZMod n) // first A} :=
    { toFun := fun a => ⟨a.1.1,first_iff.mpr ⟨a.1.2,a.2⟩⟩
      invFun := fun a => ⟨⟨a.1,(first_iff.mp a.2).1⟩,(first_iff.mp a.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have one : Nat.card {a : T // ¬P a}=1 := by
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨?_⟩,⟨⟨⟨0,zero_any⟩,by simp [P]⟩⟩⟩
    intro x y
    apply Subtype.ext; apply Subtype.ext
    have hx := x.2; have hy := y.2; simp only [P,not_not] at hx hy; exact hx.trans hy.symm
  change Nat.card T=_
  rw [← Nat.card_congr (Equiv.sumCompl P),Nat.card_sum,one,Nat.card_congr f]
  rfl

private lemma crt (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    b (m*n)=b m+b n+b m*b n := by
  let f := (ZMod.chineseRemainder hc).mapMatrix (m:=Fin 2)
  let g := f.toEquiv.trans splitMat
  have lift : ∀ A, anyFirst A ↔ anyFirst (g A).1 ∧ anyFirst (g A).2 := by
    intro A
    change anyFirst A ↔ anyFirst (splitMat (f A)).1 ∧ anyFirst (splitMat (f A)).2
    rw [←anySplit]
    exact ⟨mapAny f.toRingHom,fun h => by simpa using mapAny f.symm.toRingHom h⟩
  have cc := Nat.card_congr ((g.subtypeEquiv lift).trans Equiv.subtypeProdEquivProd)
  rw [Nat.card_prod,cardAny m hm,cardAny n hn,cardAny (m*n) (by positivity)] at cc
  nlinarith

private lemma two (e : ℕ) : b (2^e)=0 := by
  unfold b
  suffices IsEmpty {A : Mat (ZMod (2^e)) // first A} by exact Nat.card_of_isEmpty
  constructor; rintro ⟨A,H⟩
  obtain ⟨h,ne⟩ := first_iff.mp H
  cases e with
  | zero =>
    apply ne; ext i j; change (_ : ZMod 1)=_; exact Subsingleton.elim _ _
  | succ e =>
    rcases regular_local Nat.prime_two h with z|⟨_,d⟩
    · exact ne z
    · have dd := congrArg (red 2 e) d
      rw [map_mul,map_ofNat,map_one] at dd
      rw [show (4:ZMod 2)=0 by decide,zero_mul] at dd
      exact zero_ne_one dd

private lemma evenPart (m e : ℕ) : b (m*2^e)=b m := by
  by_cases h : m=0
  · simp [h]
  obtain ⟨k,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd h
  have U : ∀ j, b (2^j*u)=b u := by
    intro j
    have hc : (2^j).Coprime u := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hu)
    rw [crt _ _ (by positivity) (by obtain ⟨c,hc⟩ := hu; omega) hc,two]; omega
  rw [show 2^k*u*2^e=2^(k+e)*u by rw [pow_add]; ring,U,U]

private abbrev Local (p e : ℕ) := ZMod (p^(e+1))
private abbrev Fiber {p : ℕ} (e : ℕ) (t : ZMod p) := {x : Local p e // red p e x=t}

private lemma fiber_size {p : ℕ} (hp : p.Prime) (e : ℕ) (t : ZMod p) :
    Nat.card (Fiber e t)=p^e := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let f:=red p e
  let l (v : ZMod p) : Local p e := v.val
  have fl (v : ZMod p) : f (l v)=v := by dsimp only [l]; rw [map_natCast,ZMod.natCast_zmod_val]
  let eqv : Local p e ≃ ZMod p × Fiber e t :=
    { toFun := fun x => (f x,⟨x-l (f x)+l t,by change f _=t; rw [map_add,map_sub,fl,fl]; ring⟩)
      invFun := fun x => x.2.1-l t+l x.1
      left_inv := by intro x; dsimp; ring
      right_inv := by
        rintro ⟨u,⟨x,hx⟩⟩
        have hx' : f x=t := hx
        have h : f (x-l t+l u)=u := by rw [map_add,map_sub,fl,fl,hx']; ring
        apply Prod.ext
        · exact h
        · apply Subtype.ext; dsimp only; rw [h]; ring }
  have E := Nat.card_congr eqv
  rw [Nat.card_prod,Nat.card_zmod,Nat.card_zmod,pow_succ,mul_comm] at E
  exact (Nat.eq_of_mul_eq_mul_left hp.pos E).symm

private lemma sqLift {p e : ℕ} (hp : p.Prime) (odd : p≠2) {u : ZMod p} (hu : u≠0)
    {t : Local p e} (ht : red p e t=u^2) : ∃! x : Local p e, red p e x=u ∧ x^2=t := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p^(e+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have o : (2:ZMod p)≠0 := by
    change ((2:ℕ):ZMod p)≠0; rw [Ne,ZMod.natCast_eq_zero_iff]; exact fun h => odd ((Nat.dvd_prime Nat.prime_two).1 h |>.resolve_left hp.ne_one)
  let f (x : Fiber e u) : Fiber e (u^2) := ⟨x.1^2,by rw [map_pow,x.2]⟩
  have inj : Function.Injective f := by
    intro x y h
    have hsq : x.1^2=y.1^2 := congrArg Subtype.val h
    have H : IsUnit (x.1+y.1) := (unit_red hp _).2 (by
      rw [map_add,x.2,y.2,←two_mul]; exact mul_ne_zero o hu)
    have v : (x.1-y.1)*(x.1+y.1)=0*(x.1+y.1) := by linear_combination hsq
    exact Subtype.ext (sub_eq_zero.mp (H.mul_right_cancel v))
  have : Fintype (Fiber e u) := Fintype.ofFinite _
  have : Fintype (Fiber e (u^2)) := Fintype.ofFinite _
  have sur := ((Fintype.bijective_iff_injective_and_card f).2 ⟨inj,by rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,fiber_size hp,fiber_size hp]⟩).2
  obtain ⟨x,hx⟩ := sur ⟨t,ht⟩
  refine ⟨x,⟨x.2,congrArg Subtype.val hx⟩,?_⟩
  rintro y ⟨hy,hys⟩
  have h : f ⟨y,hy⟩=f x := by rw [hx]; exact Subtype.ext hys
  exact congrArg Subtype.val (inj h)

private lemma unitTwo {p e : ℕ} (hp : p.Prime) (odd : p≠2) : IsUnit (2 : Local p e) := by
  apply ZMod.isUnit_prime_of_not_dvd Nat.prime_two
  exact fun h => odd ((Nat.dvd_prime hp).1 (Nat.prime_two.dvd_of_dvd_pow h) |>.resolve_left (by decide)).symm

private lemma quatSeed {p e : ℕ} (hp : p.Prime) (odd : p≠2) :
    ∃ u v : Local p e, u^2+v^2= -1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,h⟩ := ZMod.sq_add_sq p (-1)
  have lift (a b : ZMod p) (hne : a≠0) (hab : a^2+b^2= -1) :
      ∃ u v : Local p e, u^2+v^2= -1 := by
    obtain ⟨v,hv⟩ := ZMod.castHom_surjective (dvd_pow_self p (Nat.succ_ne_zero e)) b
    have hv' : red p e v=b := hv
    have H : red p e (-1-v^2)=a^2 := by rw [map_sub,map_neg,map_one,map_pow,hv']; linear_combination -hab
    obtain ⟨u,⟨_,hu⟩,_⟩ := sqLift hp odd hne H
    exact ⟨u,v,by rw [hu]; ring⟩
  by_cases ha : a=0
  · have hb : b≠0 := by rintro rfl; simp [ha] at h
    exact lift b a hb (by simpa [add_comm] using h)
  · exact lift a b ha h

private def pack {R : Type*} [CommRing R] (x y z : R) : Mat R := !![x,y;z,-x]
private def J (R : Type*) [CommRing R] : Mat R := pack 0 (-1) 1

private lemma seedAny {R : Type*} [CommRing R] {s u v : R} (hs : 2*s=1) (h : u^2+v^2= -1) :
    anyFirst (s • J R) := by
  let B := pack u v v
  let C := pack (-v) u u
  have h1 : bracket (J R) B=(2:R) • C := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J,pack,B,C,bracket] <;> ring
  have h2 : bracket B C=(2:R) • J R := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J,pack,B,C,bracket] <;>
      first | linear_combination 2*h | linear_combination -2*h | ring
  have h3 : bracket C (J R)=(2:R) • B := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J,pack,B,C,bracket] <;> ring
  have scale (X Y Z : Mat R) (H : bracket X Y=(2:R) • Z) : bracket (s • X) (s • Y)=s • Z := by
    have eqs : s*s*2=s := by linear_combination s*hs
    calc bracket (s • X) (s • Y) = (s*s) • bracket X Y := by simp [bracket,smul_smul,smul_sub]
         _ = _ := by rw [H,smul_smul,eqs]
  exact ⟨s • B,s • C,scale _ _ _ h1,scale _ _ _ h2,scale _ _ _ h3⟩

private lemma similarAny {R : Type*} [CommRing R] {T A U : Mat R}
    (hU : IsUnit U.det) (h : A*U=U*T) (good : anyFirst T) : anyFirst A := by
  let f : Mat R →+* Mat R :=
    { toFun := fun M => U*M*U⁻¹
      map_one' := by simp [Matrix.mul_nonsing_inv U hU]
      map_zero' := by simp
      map_add' := by intro x y; simp [add_mul,mul_add]
      map_mul' := by intro x y; simp [mul_assoc, Matrix.nonsing_inv_mul_cancel_left U _ hU] }
  have eqv : f T=A := by
    change U*T*U⁻¹=A
    rw [←h,Matrix.mul_nonsing_inv_cancel_right U _ hU]
  rw [←eqv]; exact mapAny f good

private lemma packAny {p e : ℕ} (hp : p.Prime) (odd : p≠2)
    {s x y z : Local p e} (hs : 2*s=1) (h : x^2+y*z= -1) :
    anyFirst (s • pack x y z) := by
  obtain ⟨u,v,q⟩ := quatSeed (e:=e) hp odd
  let U (a b : Local p e) : Mat (Local p e) := !![a,x*a+y*b;b,z*a-x*b]
  have cert (a b : Local p e) (hu : IsUnit ((U a b).det)) : anyFirst (s • pack x y z) := by
    apply similarAny hu _ (seedAny hs q)
    have W : pack x y z * U a b=U a b * J _ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pack,J,U,Matrix.mul_apply,Fin.sum_univ_two] <;>
        first | linear_combination a*h | linear_combination b*h | ring
    simp [W]
  have : Fact p.Prime := ⟨hp⟩
  let f:=red p e
  by_cases hz : f z≠0
  · apply cert 1 0
    simpa [U,Matrix.det_fin_two] using (unit_red hp _).2 hz
  by_cases hy : f y≠0
  · apply cert 0 1
    simpa [U,Matrix.det_fin_two] using ((unit_red hp _).2 hy).neg
  have fx : f x≠0 := by
    intro h0
    have bad := congrArg f h
    rw [map_add,map_pow,map_mul,h0,not_ne_iff.mp hy,map_neg,map_one] at bad
    simp at bad
  have h2 : f 2≠0 := (unit_red hp _).1 (unitTwo hp odd)
  apply cert 1 1
  apply (unit_red hp _).2
  have H : (U 1 1).det = z-y-2*x := by simp [U,Matrix.det_fin_two]; ring
  rw [H,map_sub,map_sub,map_mul,not_ne_iff.mp hy,not_ne_iff.mp hz]
  rw [sub_zero,zero_sub]; exact neg_ne_zero.mpr (mul_ne_zero h2 fx)

private lemma classif {p e : ℕ} (hp : p.Prime) (odd : p≠2) (A : Mat (Local p e)) :
    first A ↔ A.trace=0 ∧ 4*A.det=1 := by
  have : NeZero (p^(e+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  constructor
  · intro H; exact (regular_local hp (first_iff.mp H).1).resolve_left (first_iff.mp H).2
  · rintro ⟨tr,d⟩
    apply first_iff.mpr
    refine ⟨?_,?_⟩
    · let s : Local p e := 2⁻¹
      have hs : 2*s=1 := ZMod.mul_inv_of_unit (2:Local p e) (unitTwo hp odd)
      have tr' : A 0 0+A 1 1=0 := by simpa [Matrix.trace,Fin.sum_univ_two] using tr
      have S : A=s • pack (2*A 0 0) (2*A 0 1) (2*A 1 0) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pack] <;>
          first | linear_combination -(A 0 0)*hs | linear_combination -(A 0 1)*hs |
            linear_combination -(A 1 0)*hs | linear_combination tr'+(A 0 0)*hs
      rw [S]
      apply packAny hp odd hs
      rw [Matrix.det_fin_two] at d
      linear_combination -d+4*(A 0 0)*tr'
    · rintro rfl
      have dd := congrArg (red p e) d
      have : Fact p.Prime := ⟨hp⟩
      apply (zero_ne_one : (0:ZMod p)≠1)
      simpa only [Matrix.det_zero (n:=Fin 2),mul_zero,map_zero,map_one] using dd

private abbrev Quad (R : Type*) [CommRing R] :=
  {v : R × R × R // v.1^2+v.2.1*v.2.2= -1}

private lemma projCard {p e : ℕ} (hp : p.Prime) (odd : p≠2) :
    b (p^(e+1))=Nat.card (Quad (Local p e)) := by
  let s : Local p e := 2⁻¹
  have hs : 2*s=1 := ZMod.mul_inv_of_unit (2:Local p e) (unitTwo hp odd)
  let F (A : {A : Mat (Local p e) // first A}) : Quad (Local p e) :=
    ⟨(2*A.1 0 0,2*A.1 0 1,2*A.1 1 0),by
      obtain ⟨tr,d⟩ := (classif (e:=e) hp odd A.1).mp A.2
      have t : A.1 0 0+A.1 1 1=0 := by simpa [Matrix.trace,Fin.sum_univ_two] using tr
      rw [Matrix.det_fin_two] at d
      dsimp only
      linear_combination -d+4*(A.1 0 0)*t⟩
  let G (w : Quad (Local p e)) : {A : Mat (Local p e) // first A} :=
    ⟨s • pack w.1.1 w.1.2.1 w.1.2.2,by
      apply (classif hp odd _).mpr
      obtain ⟨⟨x,y,z⟩,h⟩ := w
      dsimp only at *
      constructor
      · simp [pack,Matrix.trace,Fin.sum_univ_two]
      · rw [Matrix.det_fin_two]; simp [pack]
        linear_combination -(2*s)^2*h+(2*s+1)*hs⟩
  apply Nat.card_congr
  refine ⟨F,G,?_,?_⟩
  · intro A
    apply Subtype.ext
    have t : A.1 0 0+A.1 1 1=0 := by
      simpa [Matrix.trace,Fin.sum_univ_two] using ((classif (e:=e) hp odd A.1).mp A.2).1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F,G,pack] <;>
      first | linear_combination (A.1 0 0)*hs | linear_combination (A.1 0 1)*hs |
        linear_combination (A.1 1 0)*hs | linear_combination -t-(A.1 0 0)*hs
  · rintro ⟨⟨x,y,z⟩,h⟩
    apply Subtype.ext
    simp [F,G,pack,←mul_assoc,hs]

private abbrev Roots (p : ℕ) := {v : ZMod p // v^2= -1}

private lemma rootCount {p : ℕ} (hp : p.Prime) (odd : p≠2) :
    Nat.card (Roots p)=if p%4=1 then 2 else 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have po := hp.eq_two_or_odd.resolve_left odd
  by_cases h : p%4=1
  · rw [if_pos h]
    obtain ⟨u,hu⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p%4≠3)
    have eq : u^2= -1 := by rw [pow_two,←hu]
    have une : u≠0 := by rintro rfl; simp at eq
    have two' : (2:ZMod p)≠0 := by
      change ((2:ℕ):ZMod p)≠0; rw [Ne,ZMod.natCast_eq_zero_iff]; exact fun d => odd ((Nat.dvd_prime Nat.prime_two).1 d |>.resolve_left hp.ne_one)
    have nn : u≠ -u := by
      intro z; apply (mul_ne_zero two' une); linear_combination z
    let f : Bool → Roots p
      | false => ⟨u,eq⟩
      | true => ⟨-u,by simpa using eq⟩
    have hF : Function.Bijective f := by
      constructor
      · intro a b H; have z:= congrArg Subtype.val H
        cases a <;> cases b <;> simp_all [f]
      · intro a
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (a.2.trans eq.symm) with z|z
        · exact ⟨false,Subtype.ext z.symm⟩
        · exact ⟨true,Subtype.ext z.symm⟩
    rw [←Nat.card_congr (Equiv.ofBijective f hF)]
    exact Nat.card_eq_fintype_card.trans (by decide)
  · rw [if_neg h]
    suffices IsEmpty (Roots p) by exact Nat.card_of_isEmpty
    constructor
    rintro ⟨u,h⟩
    have t := ZMod.exists_sq_eq_neg_one_iff.mp ⟨u,by rw [←pow_two,h]⟩
    omega

private lemma quadCount {p e : ℕ} (hp : p.Prime) (odd : p≠2) :
    Nat.card (Quad (Local p e)) =
      (p^(e+1)-p^e)*p^(e+1)+Nat.card (Roots p)*p^e*p^(e+1) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p^(e+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f:=red p e
  let P (w : Quad (Local p e)) := f w.1.2.1≠0
  let T := {y : Local p e // f y≠0}
  have countT : Nat.card T=p^(e+1)-p^e := by
    have h := Nat.card_congr (Equiv.sumCompl (fun x : Local p e => f x=0))
    rw [Nat.card_sum,Nat.card_zmod] at h
    change Nat.card (Fiber e 0)+Nat.card T=_ at h
    rw [fiber_size hp] at h; omega
  let g (w : {w : Quad (Local p e) // P w}) : T × Local p e :=
    (⟨w.1.1.2.1,w.2⟩,w.1.1.1)
  have gu : Function.Bijective g := by
    constructor
    · rintro ⟨⟨⟨x,y,z⟩,h⟩,u⟩ ⟨⟨⟨x',y',z'⟩,h'⟩,u'⟩ H
      have ey : y=y' := congrArg (fun t => t.1.1) H
      have ex : x=x' := congrArg Prod.snd H
      subst x'; subst y'
      have ez : z=z' := ((unit_red hp y).2 u).mul_left_cancel (by dsimp only at h h'; linear_combination h-h')
      subst z'; rfl
    · rintro ⟨⟨y,hy⟩,x⟩
      have Y:=ZMod.mul_inv_of_unit y ((unit_red hp _).2 hy)
      refine ⟨⟨⟨(x,y,y⁻¹*(-1-x^2)),?_⟩,hy⟩,rfl⟩
      dsimp only; linear_combination (-1-x^2)*Y
  let g' (w : {w : Quad (Local p e) // ¬P w}) : Roots p × Fiber e 0 × Local p e :=
    have Y : f w.1.1.2.1=0 := by simpa only [P,not_not] using w.2
    (⟨f w.1.1.1,by
      have h:=congrArg f w.1.2
      rw [map_add,map_pow,map_mul,Y,zero_mul,add_zero,map_neg,map_one] at h; exact h⟩,
      ⟨w.1.1.2.1,Y⟩,w.1.1.2.2)
  have hsq (u : Roots p) (y : Fiber e 0) (z : Local p e) :
      ∃! x : Local p e, f x=u.1 ∧ x^2= -1-y.1*z := by
    apply sqLift hp odd
    · intro h; have := u.2; rw [h] at this; simp at this
    · rw [map_sub,map_neg,map_one,map_mul,y.2,zero_mul,sub_zero,u.2]
  have gu' : Function.Bijective g' := by
    constructor
    · rintro ⟨⟨⟨x,y,z⟩,h⟩,u⟩ ⟨⟨⟨x',y',z'⟩,h'⟩,u'⟩ H
      have ey : y=y' := congrArg (fun a => a.2.1.1) H
      have ez : z=z' := congrArg (fun a => a.2.2) H
      have ex : f x=f x' := congrArg (fun a => a.1.1) H
      subst y'; subst z'
      have uz : f y=0 := by simpa only [P,not_not] using u
      have ux : (f x)^2= -1 := (g' ⟨⟨(x,y,z),h⟩,u⟩).1.2
      have E:=hsq ⟨f x,ux⟩ ⟨y,uz⟩ z
      have xx := E.unique (y₁:=x) (y₂:=x') ⟨rfl,by dsimp only at h ⊢; linear_combination h⟩ ⟨ex.symm,by dsimp only at h' ⊢; linear_combination h'⟩
      subst x'; rfl
    · rintro ⟨u,y,z⟩
      obtain ⟨x,hx,_⟩ := hsq u y z
      have W : x^2+y.1*z= -1 := by linear_combination hx.2
      refine ⟨⟨⟨(x,y.1,z),W⟩,by simpa only [P,not_not] using y.2⟩,?_⟩
      exact Prod.ext (Subtype.ext hx.1) rfl
  rw [←Nat.card_congr (Equiv.sumCompl P),Nat.card_sum,
    Nat.card_congr (Equiv.ofBijective g gu),Nat.card_congr (Equiv.ofBijective g' gu'),
    Nat.card_prod,Nat.card_prod,Nat.card_prod,countT,fiber_size hp,Nat.card_zmod]
  ring

private lemma powerFormula {p : ℕ} (hp : p.Prime) (odd : p≠2) (e : ℕ) :
    b (p^(e+1))=(if p%4=1 then p*(p+1) else p*(p-1))*p^(2*e) := by
  rw [projCard hp odd,quadCount hp odd,rootCount hp odd,pow_succ,pow_mul']
  have h : p^e≤p^e*p := Nat.le_mul_of_pos_right _ hp.pos
  have g : 1≤p := hp.one_le
  split_ifs <;> zify [h,g] <;> ring

private lemma primeFormula {p : ℕ} (hp : p.Prime) (odd : p≠2) :
    b p=if p%4=1 then p*(p+1) else p*(p-1) := by
  simpa using powerFormula hp odd 0

theorem result : Statement := by
  refine ⟨two,evenPart,crt,fun p hp h => primeFormula hp h,?_,?_,?_⟩
  · rintro p (_|e) hp odd he
    · omega
    · simpa [primeFormula hp odd] using powerFormula hp odd e
  · rintro p (_|e) hp odd he A
    · omega
    · exact classif hp odd A
  · constructor
    · rw [primeFormula (p:=43) (by norm_num) (by decide)]; decide
    · rw [primeFormula (p:=53) (by norm_num) (by decide)]; decide

end OMA.S_oeis_a194894
theorem OMA.solution : type_of% @OMA.S_oeis_a194894.main := OMA.S_oeis_a194894.result
