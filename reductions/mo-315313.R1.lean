import OMAStatements.S_mo_315313

/-!
# Equal rational values from quadratic norm representations

Original question by Sudharsan Rajendiran, MathOverflow 315313. Solve six
prime classes modulo 24. For each remaining class a counterexample must evade
two distinct constructions, in a real and an imaginary quadratic field.
For class 19, construct an integer representation p = x² − 6z² with
x > 17z > 0, x + z divisible by 6, and x² − 20xz + 39z² ≥ 0.
For class 5, use both the reduced Pell solution and a sum of two squares.
Class 5 must also miss an oriented half-plane on its Gaussian norm circle. Class 19 must miss a congruence sector on the norm form m² + 3n². Two rational Pell parameters give further sectors in the classes 5 and 19. Every class-5 prime has a representation by 2m² + 3n² and a counterexample must satisfy 28|mn| ≤ 13m² + 9n². In class 19, every representation by m² + 3n² must satisfy |n| ≤ 3|m|, and the real norm must avoid two additional slopes modulo 328. Gauss reduction gives two alternatives involving determinants 5 and 10 in each class. When -7 is a square modulo p, the coordinates of p=m²+7n² must simultaneously evade two additional open sectors. No upper bound on the prime is assumed.
-/

namespace TripleCollisions

theorem exists_sq_three {p : ℕ} (hp : p.Prime) (h : 11 < p)
    (hr : p % 12 = 1 ∨ p % 12 = 11) : ∃ r : ZMod p, r^2 = 3 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hs : IsSquare ((3 : ℕ) : ZMod p) := by
    rcases hr with h₁ | h₁₁
    · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
        (p:=p) (q:=3) (by rw [← Nat.mod_mod_of_dvd p (show 4 ∣ 12 by decide), h₁]) (by decide)).2
      rw [← ZMod.natCast_mod p 3, ← Nat.mod_mod_of_dvd p (show 3 ∣ 12 by decide), h₁]
      exact ⟨1, by decide⟩
    · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
        (p:=p) (q:=3) (by rw [← Nat.mod_mod_of_dvd p (show 4 ∣ 12 by decide), h₁₁]) (by decide) (by omega)).2
      rw [← ZMod.natCast_mod p 3, ← Nat.mod_mod_of_dvd p (show 3 ∣ 12 by decide), h₁₁]
      rintro ⟨r, hr⟩
      fin_cases r <;> revert hr <;> decide
  obtain ⟨r,hr⟩ := hs
  exact ⟨r, by simpa [pow_two] using hr.symm⟩

end TripleCollisions

/-! A rectangle of residues gives a short nonzero multiple of p in the real quadratic norm. -/
namespace Norm3

private theorem anisotropic {x y : ℤ} (eq : x^2-3*y^2=0) : x=0 ∧ y=0 := by
  by_cases zero : y=0
  · subst y
    simp at eq
    exact ⟨eq,rfl⟩
  · have val : x^2=3*y^2 := by omega
    have rat : (x:ℚ)^2=3*(y:ℚ)^2 := by exact_mod_cast val
    have yn : (y:ℚ)≠0 := by exact_mod_cast zero
    have root : ((x:ℚ)/(y:ℚ))^2=3 := by
      rw [div_pow]
      exact (div_eq_iff (pow_ne_zero _ yn)).mpr rat
    have no : ¬IsSquare (3:ℚ) := by norm_num
    exact (no ⟨(x:ℚ)/(y:ℚ),by simpa [pow_two] using root.symm⟩).elim

private theorem square_bound {x A : ℤ} (lo : -A≤x) (hi : x≤A) : x^2≤A^2 := by
  nlinarith only [mul_nonneg (show 0≤A-x by omega) (show 0≤A+x by omega)]

private theorem only_sign {P D : ℤ} (pos : 0<P) (dv : P∣D)
    (lo : -(2*P)<D) (hi : D<2*P) (nz : D≠0) : D=P ∨ D= -P := by
  obtain ⟨k,rfl⟩ := dv
  have kl : -1≤k := by
    by_contra! bad
    have le := mul_le_mul_of_nonneg_left (show k≤ -2 by omega) pos.le
    linarith
  have kh : k≤1 := by
    by_contra! bad
    have le := mul_le_mul_of_nonneg_left (show 2≤k by omega) pos.le
    linarith
  interval_cases k <;> simp_all

theorem represent {p : ℕ} (hp : p.Prime) (hlarge : 11 < p)
    (h : ∃ r : ZMod p, r^2=3) :
    ∃ x y : ℤ, x^2-3*y^2=(p:ℤ) ∨ x^2-3*y^2= -(p:ℤ) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨r,hr⟩ := h
  let A := Nat.sqrt (2*p-1)
  let B := Nat.sqrt ((2*p-1)/3)
  have ab : A^2<2*p := by
    have e := Nat.sqrt_le' (2*p-1)
    change A^2≤2*p-1 at e
    omega
  have bb : 3*B^2<2*p := by
    have e := Nat.sqrt_le' ((2*p-1)/3)
    change B^2≤(2*p-1)/3 at e
    omega
  have ah : 2*p≤(A+1)^2 := by
    have e := Nat.lt_succ_sqrt' (2*p-1)
    change 2*p-1<(A+1)^2 at e
    omega
  have bh : 2*p≤3*(B+1)^2 := by
    have e := Nat.lt_succ_sqrt' ((2*p-1)/3)
    change (2*p-1)/3<(B+1)^2 at e
    omega
  have card : p<(A+1)*(B+1) := by
    by_contra! bad
    have v := Nat.mul_le_mul ah bh
    have w := Nat.pow_le_pow_left bad 2
    nlinarith only [v,w,pow_pos hp.pos 2]
  let f : Fin (A+1) × Fin (B+1) → ZMod p := fun z => (z.1.val:ZMod p)-r*z.2.val
  obtain ⟨a,b,neq,hit⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa [ZMod.card] using card)
  let x : ℤ := (a.1.val:ℤ)-b.1.val
  let y : ℤ := (a.2.val:ℤ)-b.2.val
  have congr : (x:ZMod p)=r*(y:ZMod p) := by
    dsimp [f] at hit
    dsimp [x,y]
    push_cast
    linear_combination hit
  have zero : ((x^2-3*y^2:ℤ):ZMod p)=0 := by
    push_cast
    rw [congr,mul_pow,hr,sub_self]
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero
  have nz : x^2-3*y^2≠0 := by
    intro eq
    obtain ⟨xz,yz⟩ := anisotropic eq
    apply neq
    dsimp [x,y] at xz yz
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have a1 := a.1.isLt
  have b1 := b.1.isLt
  have a2 := a.2.isLt
  have b2 := b.2.isLt
  have xs := square_bound (x:=x) (A:=(A:ℤ)) (by dsimp [x]; omega) (by dsimp [x]; omega)
  have ys := square_bound (x:=y) (A:=(B:ℤ)) (by dsimp [y]; omega) (by dsimp [y]; omega)
  have l1 : (A:ℤ)^2<2*(p:ℤ) := by exact_mod_cast ab
  have l2 : 3*(B:ℤ)^2<2*(p:ℤ) := by exact_mod_cast bb
  exact ⟨x,y,only_sign (by exact_mod_cast hp.pos) dv
    (by linarith only [sq_nonneg x,ys,l2]) (by linarith only [sq_nonneg y,xs,l1]) nz⟩

end Norm3

namespace CollisionPell

theorem descend (p : ℕ) (hp : 0 < p) (B Y : ℤ) (hB : 0 < B)
    (norm : 3*B^2-Y^2=2*(p:ℤ)^2) (prim : ¬ ((p:ℤ) ∣ B ∧ (p:ℤ) ∣ Y)) :
    ∃ b y : ℤ, 0 < b ∧ 0 ≤ y ∧ y < b ∧ b < p ∧
      3*b^2-y^2=2*(p:ℤ)^2 := by
  by_cases hlt : B < p
  · refine ⟨B,|Y|,hB,abs_nonneg _,?_,hlt,?_⟩
    · by_contra! hn
      have hq := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ |Y|+B by positivity)
      have hs : (|Y|)^2=Y^2 := sq_abs _
      nlinarith [mul_pos (sub_pos.mpr hlt) (show 0<(p:ℤ)+B by positivity)]
    · simpa only [sq_abs] using norm
  by_cases he : B = p
  · subst B
    have hh : (Y-(p:ℤ))*(Y+p)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with h | h
    · have : Y=p := by linarith
      exact (prim ⟨dvd_rfl,this ▸ dvd_rfl⟩).elim
    · have : Y=-(p:ℤ) := by linarith
      exact (prim ⟨dvd_rfl,this ▸ dvd_neg.mpr dvd_rfl⟩).elim
  have hbig : (p:ℤ)<B := by omega
  let a := |Y|
  have ha : 0 ≤ a := abs_nonneg _
  have ha2 : a^2=Y^2 := sq_abs _
  have hlo : B<a := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0≤B+a by linarith),
      mul_pos (sub_pos.mpr hbig) (show 0<B+(p:ℤ) by positivity)]
  have hhi : a<2*B := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0≤a+2*B by linarith),sq_pos_of_pos hB,
      sq_nonneg (p:ℤ)]
  have hnew : 0<2*B-a := by linarith
  have hpnew : ¬ ((p:ℤ) ∣ 2*B-a ∧ (p:ℤ) ∣ 2*a-3*B) := by
    rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have hb' : (p:ℤ) ∣ B := ⟨2*u+v,by linarith⟩
    have ha' : (p:ℤ) ∣ a := ⟨3*u+2*v,by linarith⟩
    exact prim ⟨hb', (dvd_abs _ _).mp ha'⟩
  exact descend p hp (2*B-a) (2*a-3*B) hnew (by nlinarith) hpnew
termination_by B.toNat
decreasing_by omega

theorem small_pell {p : ℕ} (hp : p.Prime) (large : 11<p)
    (repr : ∃ x y : ℤ, x^2-3*y^2=(p:ℤ) ∨ x^2-3*y^2=-(p:ℤ)) :
    ∃ b y : ℤ, 0 < b ∧ 0 ≤ y ∧ y < b ∧ b < p ∧ 3*b^2-y^2=2*(p:ℤ)^2 := by
  obtain ⟨x,y,h⟩ := repr
  let B := x^2+3*y^2+2*x*y
  let Y := x^2+3*y^2+6*x*y
  have hprime : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (0:ℤ)<p := by exact_mod_cast hp.pos
  have nsq : (x^2-3*y^2)^2=(p:ℤ)^2 := by rcases h with h|h <;> rw [h] <;> ring
  have norm : 3*B^2-Y^2=2*(p:ℤ)^2 := by dsimp [B,Y]; linear_combination 2*nsq
  have hB : 0<B := by
    have hb : 0≤B := by dsimp [B]; nlinarith [sq_nonneg (x+y),sq_nonneg y]
    by_contra! hn
    have : B=0 := by omega
    rw [this] at norm
    nlinarith [sq_pos_of_pos hp0,sq_nonneg Y]
  have notboth : ¬ ((p:ℤ) ∣ x ∧ (p:ℤ) ∣ y) := by
    rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    rw [ha,hb] at h
    have bad : (p:ℤ) ∣ 1 := by
      rcases h with h|h
      · refine ⟨a^2-3*b^2,?_⟩
        apply mul_left_cancel₀ hp0.ne'
        nlinarith only [h]
      · refine ⟨-(a^2-3*b^2),?_⟩
        apply mul_left_cancel₀ hp0.ne'
        nlinarith only [h]
    exact hprime.not_dvd_one bad
  have p3 : ¬ (p:ℤ) ∣ 3 := by exact_mod_cast (Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p))
  have p4 : ¬ (p:ℤ) ∣ 4 := by exact_mod_cast (Nat.not_dvd_of_pos_of_lt (by decide : 0<4) (by omega : 4<p))
  have hd : (p:ℤ) ∣ x^2-3*y^2 := by rcases h with h|h <;> simp [h]
  have prim : ¬ ((p:ℤ) ∣ B ∧ (p:ℤ) ∣ Y) := by
    rintro ⟨hb,hy⟩
    have eqdiff : Y-B=4*(x*y) := by dsimp [B,Y]; ring
    have prod : (p:ℤ) ∣ 4*(x*y) := eqdiff ▸ dvd_sub hy hb
    rcases hprime.dvd_or_dvd ((hprime.dvd_or_dvd prod).resolve_left p4) with hx|hy'
    · have hxx : (p:ℤ) ∣ x^2 := dvd_pow hx (by decide)
      have hyy : (p:ℤ) ∣ 3*y^2 := by simpa only [sub_sub_cancel] using dvd_sub hxx hd
      exact notboth ⟨hx,hprime.dvd_of_dvd_pow ((hprime.dvd_or_dvd hyy).resolve_left p3)⟩
    · have hyy : (p:ℤ) ∣ 3*y^2 := dvd_mul_of_dvd_right (dvd_pow hy' (by decide)) _
      have hxx : (p:ℤ) ∣ x^2 := by simpa only [sub_add_cancel] using dvd_add hd hyy
      exact notboth ⟨hprime.dvd_of_dvd_pow hxx,hy'⟩
  exact descend p hp.pos B Y hB norm prim

end CollisionPell

namespace CollisionWitness
open OMA.S_mo_315313

theorem coprime_inside {p n : ℕ} (hp : p.Prime) (hn : 0<n) (hlt : n<2*p)
    (hne : n≠p) : n.Coprime p := by
  apply (hp.coprime_iff_not_dvd.mpr ?_).symm
  rintro ⟨k,rfl⟩
  by_cases hk : k<2
  · interval_cases k <;> simp_all
  · have := Nat.mul_le_mul_left p (show 2≤k by omega)
    omega

theorem valid {p : ℕ} (hp : p.Prime) {u v : ℤ} (hu : 0<u) (huv : u<v)
    (h : u+v<p) : Admissible p (((p:ℤ)-u-v).toNat,((p:ℤ)+u).toNat,((p:ℤ)+v).toNat) := by
  unfold Admissible
  dsimp only
  refine ⟨by omega,by omega,by omega,by omega,?_,?_,?_,by omega⟩ <;>
    apply coprime_inside hp <;> omega

theorem value {p : ℕ} {x y a : ℤ} (hx : 0<x) (hy : 0<y) (hh : x+y<p)
    (ha : a<p)
    (eqn : 3*x*y*(x+y)=a*((p:ℤ)^2-x^2-x*y-y^2)) :
    f p (((p:ℤ)-x-y).toNat,((p:ℤ)+x).toNat,((p:ℤ)+y).toNat)=3/(3*(p:ℚ)-(a:ℚ)) := by
  have pn : 0<(p:ℤ) := by omega
  have A : 0<(p:ℤ)-x-y := by omega
  have B : 0<(p:ℤ)+x := by omega
  have C : 0<(p:ℤ)+y := by omega
  have Aq : ((((p:ℤ)-x-y).toNat : ℕ):ℚ)=(p:ℚ)-x-y := by
    exact_mod_cast Int.toNat_of_nonneg A.le
  have Bq : ((((p:ℤ)+x).toNat : ℕ):ℚ)=(p:ℚ)+x := by
    exact_mod_cast Int.toNat_of_nonneg B.le
  have Cq : ((((p:ℤ)+y).toNat : ℕ):ℚ)=(p:ℚ)+y := by
    exact_mod_cast Int.toNat_of_nonneg C.le
  have Apos : 0<(p:ℚ)-x-y := by exact_mod_cast A
  have Bpos : 0<(p:ℚ)+x := by exact_mod_cast B
  have Cpos : 0<(p:ℚ)+y := by exact_mod_cast C
  have Jpos : 0<3*(p:ℚ)-a := by exact_mod_cast (show 0<3*(p:ℤ)-a by omega)
  have e : 3*(x:ℚ)*y*(x+y)=(a:ℚ)*((p:ℚ)^2-x^2-x*y-y^2) := by exact_mod_cast eqn
  unfold f; simp only [Aq,Bq,Cq]
  apply (div_eq_div_iff (mul_pos (mul_pos Apos Bpos) Cpos).ne' Jpos.ne').2
  linear_combination e

theorem pell_odd {p : ℕ} (hp : p.Prime) (large : 11<p) {b y : ℤ}
    (norm : 3*b^2-y^2=2*(p:ℤ)^2) : b%2=1 ∧ y%2=1 := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have h4 : 3*(b:ZMod 4)^2-(y:ZMod 4)^2=2*(p:ZMod 4)^2 := by
    have e := congrArg (fun z : ℤ => (z : ZMod 4)) norm
    simpa using e
  rw [hk] at h4
  push_cast at h4
  have table : ∀ (u v k : ZMod 4), 3*u^2-v^2=2*(2*k+1)^2 →
      (u=1 ∨ u=3) ∧ (v=1 ∨ v=3) := by decide
  obtain ⟨hb,hy⟩ := table _ _ _ h4
  have odd_of (a : ℤ) (h : (a : ZMod 4)=1 ∨ (a:ZMod 4)=3) : a%2=1 := by
    rcases h with h|h
    · have := (ZMod.intCast_eq_intCast_iff' a 1 4).mp h; omega
    · have := (ZMod.intCast_eq_intCast_iff' a 3 4).mp h; omega
  exact ⟨odd_of _ hb,odd_of _ hy⟩

theorem of_pell {p : ℕ} (hp : p.Prime) (large : 11<p)
    (cert : ∃ b y : ℤ, 0<b ∧ 0≤y ∧ y<b ∧ b<p ∧ 3*b^2-y^2=2*(p:ℤ)^2) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  obtain ⟨b,y,hb,hy,hyb,hbp,norm⟩ := cert
  obtain ⟨bo,yo⟩ := pell_odd hp large norm
  have po : p%2=1 := (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)))
  let x := (b-y)/2
  let v := (b+y)/2
  let d := ((p:ℤ)-b)/2
  have ex : 2*x=b-y := by dsimp [x]; omega
  have ev : 2*v=b+y := by dsimp [v]; omega
  have ed : 2*d=(p:ℤ)-b := by dsimp [d]; omega
  have dx : 0<d := by omega
  have db : d<b := by
    by_contra! hn
    have hpb : 3*b≤(p:ℤ) := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr hpb) (show 0≤(p:ℤ)+3*b by linarith),
      sq_pos_of_pos hb,sq_nonneg y]
  have v0 : 0<x := by omega
  have xv : x<v := by omega
  refine ⟨_,_,valid hp v0 xv (by omega),valid hp dx db (by omega),?_,?_⟩
  · intro eqs
    have := congrArg Prod.fst eqs
    change ((p:ℤ)-x-v).toNat=((p:ℤ)-d-b).toNat at this
    omega
  · rw [value v0 (by omega : 0<v) (by omega) hbp,
      value dx hb (by omega) hbp]
    · have : (p:ℤ)=2*d+b := by omega
      rw [this]; ring
    · have s : v=b-x := by omega
      have t : y=b-2*x := by omega
      rw [s]; rw [t] at norm
      have h : b^2+2*x*(b-x)-(p:ℤ)^2=0 := by nlinarith only [norm]
      linear_combination b*h

end CollisionWitness

/-! A rectangle of residues gives a short nonzero multiple of p in the real quadratic norm. -/
namespace Norm2

private theorem anisotropic {x y : ℤ} (eq : x^2-2*y^2=0) : x=0 ∧ y=0 := by
  by_cases zero : y=0
  · subst y
    simp at eq
    exact ⟨eq,rfl⟩
  · have val : x^2=2*y^2 := by omega
    have rat : (x:ℚ)^2=2*(y:ℚ)^2 := by exact_mod_cast val
    have yn : (y:ℚ)≠0 := by exact_mod_cast zero
    have root : ((x:ℚ)/(y:ℚ))^2=2 := by
      rw [div_pow]
      exact (div_eq_iff (pow_ne_zero _ yn)).mpr rat
    have no : ¬IsSquare (2:ℚ) := by norm_num
    exact (no ⟨(x:ℚ)/(y:ℚ),by simpa [pow_two] using root.symm⟩).elim

private theorem square_bound {x A : ℤ} (lo : -A≤x) (hi : x≤A) : x^2≤A^2 := by
  nlinarith only [mul_nonneg (show 0≤A-x by omega) (show 0≤A+x by omega)]

private theorem only_sign {P D : ℤ} (pos : 0<P) (dv : P∣D)
    (lo : -(2*P)<D) (hi : D<2*P) (nz : D≠0) : D=P ∨ D= -P := by
  obtain ⟨k,rfl⟩ := dv
  have kl : -1≤k := by
    by_contra! bad
    have le := mul_le_mul_of_nonneg_left (show k≤ -2 by omega) pos.le
    linarith
  have kh : k≤1 := by
    by_contra! bad
    have le := mul_le_mul_of_nonneg_left (show 2≤k by omega) pos.le
    linarith
  interval_cases k <;> simp_all

theorem represent {p : ℕ} (hp : p.Prime) (hlarge : 11 < p)
    (h : ∃ r : ZMod p, r^2=2) :
    ∃ x y : ℤ, x^2-2*y^2=(p:ℤ) ∨ x^2-2*y^2= -(p:ℤ) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨r,hr⟩ := h
  let A := Nat.sqrt (2*p-1)
  let B := Nat.sqrt ((2*p-1)/2)
  have ab : A^2<2*p := by
    have e := Nat.sqrt_le' (2*p-1)
    change A^2≤2*p-1 at e
    omega
  have bb : 2*B^2<2*p := by
    have e := Nat.sqrt_le' ((2*p-1)/2)
    change B^2≤(2*p-1)/2 at e
    omega
  have ah : 2*p≤(A+1)^2 := by
    have e := Nat.lt_succ_sqrt' (2*p-1)
    change 2*p-1<(A+1)^2 at e
    omega
  have bh : 2*p≤2*(B+1)^2 := by
    have e := Nat.lt_succ_sqrt' ((2*p-1)/2)
    change (2*p-1)/2<(B+1)^2 at e
    omega
  have card : p<(A+1)*(B+1) := by
    by_contra! bad
    have v := Nat.mul_le_mul ah bh
    have w := Nat.pow_le_pow_left bad 2
    nlinarith only [v,w,pow_pos hp.pos 2]
  let f : Fin (A+1) × Fin (B+1) → ZMod p := fun z => (z.1.val:ZMod p)-r*z.2.val
  obtain ⟨a,b,neq,hit⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa [ZMod.card] using card)
  let x : ℤ := (a.1.val:ℤ)-b.1.val
  let y : ℤ := (a.2.val:ℤ)-b.2.val
  have congr : (x:ZMod p)=r*(y:ZMod p) := by
    dsimp [f] at hit
    dsimp [x,y]
    push_cast
    linear_combination hit
  have zero : ((x^2-2*y^2:ℤ):ZMod p)=0 := by
    push_cast
    rw [congr,mul_pow,hr,sub_self]
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero
  have nz : x^2-2*y^2≠0 := by
    intro eq
    obtain ⟨xz,yz⟩ := anisotropic eq
    apply neq
    dsimp [x,y] at xz yz
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have a1 := a.1.isLt
  have b1 := b.1.isLt
  have a2 := a.2.isLt
  have b2 := b.2.isLt
  have xs := square_bound (x:=x) (A:=(A:ℤ)) (by dsimp [x]; omega) (by dsimp [x]; omega)
  have ys := square_bound (x:=y) (A:=(B:ℤ)) (by dsimp [y]; omega) (by dsimp [y]; omega)
  have l1 : (A:ℤ)^2<2*(p:ℤ) := by exact_mod_cast ab
  have l2 : 2*(B:ℤ)^2<2*(p:ℤ) := by exact_mod_cast bb
  exact ⟨x,y,only_sign (by exact_mod_cast hp.pos) dv
    (by linarith only [sq_nonneg x,ys,l2]) (by linarith only [sq_nonneg y,xs,l1]) nz⟩

end Norm2

namespace CollisionPellTwo

theorem descend (p : ℕ) (hp : 0 < p) (B Y : ℤ) (hB : 0 < B)
    (norm : 2*B^2-Y^2=(p:ℤ)^2) (prim : ¬ ((p:ℤ) ∣ B ∧ (p:ℤ) ∣ Y)) :
    ∃ b y : ℤ, 0 < b ∧ 0 ≤ y ∧ y < b ∧ b < p ∧
      2*b^2-y^2=(p:ℤ)^2 := by
  by_cases hlt : B < p
  · refine ⟨B,|Y|,hB,abs_nonneg _,?_,hlt,?_⟩
    · by_contra! hn
      have hq := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ |Y|+B by positivity)
      have hs : (|Y|)^2=Y^2 := sq_abs _
      nlinarith [mul_pos (sub_pos.mpr hlt) (show 0<(p:ℤ)+B by positivity)]
    · simpa only [sq_abs] using norm
  by_cases he : B = p
  · subst B
    have hh : (Y-(p:ℤ))*(Y+p)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with h | h
    · have : Y=p := by linarith
      exact (prim ⟨dvd_rfl,this ▸ dvd_rfl⟩).elim
    · have : Y=-(p:ℤ) := by linarith
      exact (prim ⟨dvd_rfl,this ▸ dvd_neg.mpr dvd_rfl⟩).elim
  have hbig : (p:ℤ)<B := by omega
  let a := |Y|
  have ha : 0 ≤ a := abs_nonneg _
  have ha2 : a^2=Y^2 := sq_abs _
  have hlo : B<a := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0≤B+a by linarith),
      mul_pos (sub_pos.mpr hbig) (show 0<B+(p:ℤ) by positivity)]
  have hhi : 2*a<3*B := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0≤2*a+3*B by linarith),sq_pos_of_pos hB,
      sq_nonneg (p:ℤ)]
  have hnew : 0<3*B-2*a := by linarith
  have hpnew : ¬ ((p:ℤ) ∣ 3*B-2*a ∧ (p:ℤ) ∣ 3*a-4*B) := by
    rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have hb' : (p:ℤ) ∣ B := ⟨3*u+2*v,by linarith⟩
    have ha' : (p:ℤ) ∣ a := ⟨4*u+3*v,by linarith⟩
    exact prim ⟨hb', (dvd_abs _ _).mp ha'⟩
  exact descend p hp (3*B-2*a) (3*a-4*B) hnew (by nlinarith) hpnew
termination_by B.toNat
decreasing_by omega

theorem small_pell {p : ℕ} (hp : p.Prime) (large : 11<p)
    (repr : ∃ x y : ℤ, x^2-2*y^2=(p:ℤ) ∨ x^2-2*y^2=-(p:ℤ)) :
    ∃ b y : ℤ, 0 < b ∧ 0 ≤ y ∧ y < b ∧ b < p ∧ 2*b^2-y^2=(p:ℤ)^2 := by
  obtain ⟨x,y,h⟩ := repr
  let B := x^2+2*y^2+2*x*y
  let Y := x^2+2*y^2+4*x*y
  have hprime : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (0:ℤ)<p := by exact_mod_cast hp.pos
  have nsq : (x^2-2*y^2)^2=(p:ℤ)^2 := by rcases h with h|h <;> rw [h] <;> ring
  have norm : 2*B^2-Y^2=(p:ℤ)^2 := by dsimp [B,Y]; linear_combination nsq
  have hB : 0<B := by
    have hb : 0≤B := by dsimp [B]; nlinarith [sq_nonneg (x+y),sq_nonneg y]
    by_contra! hn
    have : B=0 := by omega
    rw [this] at norm
    nlinarith [sq_pos_of_pos hp0,sq_nonneg Y]
  have notboth : ¬ ((p:ℤ) ∣ x ∧ (p:ℤ) ∣ y) := by
    rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    rw [ha,hb] at h
    have bad : (p:ℤ) ∣ 1 := by
      rcases h with h|h
      · refine ⟨a^2-2*b^2,?_⟩
        apply mul_left_cancel₀ hp0.ne'
        nlinarith only [h]
      · refine ⟨-(a^2-2*b^2),?_⟩
        apply mul_left_cancel₀ hp0.ne'
        nlinarith only [h]
    exact hprime.not_dvd_one bad
  have p2 : ¬ (p:ℤ) ∣ 2 := by exact_mod_cast (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p))
  have hd : (p:ℤ) ∣ x^2-2*y^2 := by rcases h with h|h <;> simp [h]
  have prim : ¬ ((p:ℤ) ∣ B ∧ (p:ℤ) ∣ Y) := by
    rintro ⟨hb,hy⟩
    have eqdiff : Y-B=2*(x*y) := by dsimp [B,Y]; ring
    have prod : (p:ℤ) ∣ 2*(x*y) := eqdiff ▸ dvd_sub hy hb
    rcases hprime.dvd_or_dvd ((hprime.dvd_or_dvd prod).resolve_left p2) with hx|hy'
    · have hxx : (p:ℤ) ∣ x^2 := dvd_pow hx (by decide)
      have hyy : (p:ℤ) ∣ 2*y^2 := by simpa only [sub_sub_cancel] using dvd_sub hxx hd
      exact notboth ⟨hx,hprime.dvd_of_dvd_pow ((hprime.dvd_or_dvd hyy).resolve_left p2)⟩
    · have hyy : (p:ℤ) ∣ 2*y^2 := dvd_mul_of_dvd_right (dvd_pow hy' (by decide)) _
      have hxx : (p:ℤ) ∣ x^2 := by simpa only [sub_add_cancel] using dvd_add hd hyy
      exact notboth ⟨hprime.dvd_of_dvd_pow hxx,hy'⟩
  exact descend p hp.pos B Y hB norm prim

end CollisionPellTwo

/-! The three integral rows of the square-root-of-two collision construction. -/

namespace TripleCollisions

theorem exists_sq_two {p : ℕ} (hp : p.Prime) (h : 11 < p)
    (hr : p % 8 = 1 ∨ p % 8 = 7) : ∃ r : ZMod p, r^2 = 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).2 hr
  exact ⟨r,by simpa [pow_two] using hr.symm⟩

private theorem norm_residues : ∀ P B Y : ZMod 12,
    (P.val%6=1 ∨ P.val%6=5) → 2*B^2-Y^2=P^2 →
    (B.val%6=1 ∨ B.val%6=5) ∧ (Y.val%6=1 ∨ Y.val%6=5) := by decide +kernel

theorem split_two_residue_rows {p : ℕ} (hp : p.Prime) (h : 11<p) (B Y : ℤ)
    (norm : 2*B^2-Y^2=(p:ℤ)^2) :
    (B%3=(p:ℤ)%3 ∧ Y%3=(p:ℤ)%3 ∧
      (6:ℤ)∣(-3*(p:ℤ)+6*B+3*Y) ∧ 6∣(3*(p:ℤ)-3*B-6*Y) ∧
      6∣(-2*(p:ℤ)+3*B-Y) ∧ 6∣(5*(p:ℤ)-2*B+3*Y)) ∨
    (B%3=(p:ℤ)%3 ∧ Y%3=(-(p:ℤ))%3 ∧
      (6:ℤ)∣(-3*(p:ℤ)+6*B-3*Y) ∧ 6∣(3*(p:ℤ)-3*B+6*Y) ∧
      6∣(-2*(p:ℤ)+3*B+Y) ∧ 6∣(5*(p:ℤ)-2*B-3*Y)) ∨
    (B%3=(-(p:ℤ))%3 ∧ (Y%3=(p:ℤ)%3 ∨ Y%3=(-(p:ℤ))%3) ∧
      (6:ℤ)∣(-3*(p:ℤ)+6*B-3*Y) ∧ 6∣(-3*(p:ℤ)+6*B+3*Y) ∧
      6∣(-2*(p:ℤ)+4*B) ∧ 6∣(6*(p:ℤ)-6*B)) := by
  have two : ¬2∣p := fun d => (by omega : p≠2) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d).symm
  have three : ¬3∣p := fun d => (by omega : p≠3) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp d).symm
  have p6 : p%6=1 ∨ p%6=5 := by omega
  have norm12 : 2*(B:ZMod 12)^2-(Y:ZMod 12)^2=(p:ZMod 12)^2 := by
    simpa using congrArg (Int.castRingHom (ZMod 12)) norm
  have ⟨b12,y12⟩ := norm_residues (p:ZMod 12) (B:ZMod 12) (Y:ZMod 12) (by rw [ZMod.val_natCast]; omega) norm12
  have bv := ZMod.val_intCast (n:=12) B
  have yv := ZMod.val_intCast (n:=12) Y
  have b6 : B%6=1 ∨ B%6=5 := by omega
  have y6 : Y%6=1 ∨ Y%6=5 := by omega
  have p6int : (p:ℤ)%6=1 ∨ (p:ℤ)%6=5 := by exact_mod_cast p6
  clear bv yv b12 y12 p6 norm12 two three norm hp h
  by_cases sameB : B%3=(p:ℤ)%3
  · by_cases sameY : Y%3=(p:ℤ)%3
    · left; exact ⟨sameB,sameY,by omega,by omega,by omega,by omega⟩
    · right; left; exact ⟨sameB,by omega,by omega,by omega,by omega,by omega⟩
  · right; right; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

end TripleCollisions

namespace CollisionTwoSections

theorem parameters {P B Y : ℚ} (hY : 0 ≤ Y) (hB : Y < B) (hP : B < P)
    (hn : 2*B^2-Y^2=P^2) : ∃ k t : ℚ, 0<k ∧ 0<t ∧ t<293/1000 ∧
    P=k*(1-2*t^2) ∧ B=k*(1-2*t+2*t^2) ∧ Y=k*(1-4*t+2*t^2) := by
  let L := P+2*B-Y
  let t := (B-Y)/L
  have hL : 0<L := by dsimp [L]; linarith
  have ht : 0<t := div_pos (sub_pos.mpr hB) hL
  have he : t*L=B-Y := (div_mul_cancel₀ _ hL.ne')
  have half : t<1/2 := by
    apply (div_lt_iff₀ hL).2
    dsimp [L]; linarith
  have eqP : P=L/2*(1-2*t^2) := by
    apply mul_right_cancel₀ hL.ne'
    have h : (t*L)^2=(B-Y)^2 := congrArg (fun z : ℚ => z^2) he
    dsimp [L] at h ⊢
    nlinarith only [h,hn]
  have eqB : B=L/2*(1-2*t+2*t^2) := by
    dsimp [L] at he eqP ⊢
    nlinarith only [he,eqP]
  have eqY : Y=L/2*(1-4*t+2*t^2) := by
    dsimp [L] at he eqB ⊢
    nlinarith only [he,eqB]
  refine ⟨L/2,t,by linarith,ht,?_,eqP,eqB,eqY⟩
  have hy' : 0≤1-4*t+2*t^2 := nonneg_of_mul_nonneg_right (eqY ▸ hY) (by linarith : 0<L/2)
  by_contra! bad
  have le := mul_nonneg (sub_nonneg.mpr bad) (show 0≤4-2*(t+293/1000) by linarith)
  nlinarith only [hy',le]

end CollisionTwoSections

namespace CollisionTwoSections

theorem exceptional {p : ℕ} (hp : p.Prime) (large : 11<p) (not23 : p≠23)
    {B Y : ℤ} {k t : ℚ} (pEq : (p:ℚ)=k*(1-2*t^2))
    (bEq : (B:ℚ)=k*(1-2*t+2*t^2)) (yEq : (Y:ℚ)=k*(1-4*t+2*t^2)) :
    t≠1/4 ∧ t≠1/5 := by
  constructor
  · intro et
    rw [et] at pEq yEq
    norm_num at pEq yEq
    have e : (p:ℚ)=7*Y := by linarith only [pEq,yEq]
    have ei : (p:ℤ)=7*Y := by exact_mod_cast e
    have h : (7:ℤ)∣(p:ℤ) := ⟨Y,ei⟩
    have hn : 7∣p := by exact_mod_cast h
    rcases (Nat.dvd_prime hp).mp hn with h|h <;> omega
  · intro et
    rw [et] at pEq bEq yEq
    norm_num at pEq bEq yEq
    have e : (p:ℚ)=23*(5*Y-2*B) := by linarith only [pEq,bEq,yEq]
    have ei : (p:ℤ)=23*(5*Y-2*B) := by exact_mod_cast e
    have h : (23:ℤ)∣(p:ℤ) := ⟨5*Y-2*B,ei⟩
    have hn : 23∣p := by exact_mod_cast h
    rcases (Nat.dvd_prime hp).mp hn with h|h <;> omega

end CollisionTwoSections

namespace Sorted2
open OMA.S_mo_315313

private theorem coord {p : ℕ} (hp : p.Prime) {a : ℚ}
    (ia : ∃ u : ℤ, (u : ℚ)=a) (nz : a≠0) (bd : |a|<(p : ℚ)) :
    ∃ n : ℕ, (n : ℚ)=(p : ℚ)+a ∧ 0<n ∧ n<2*p ∧ n.Coprime p := by
  obtain ⟨z, rfl⟩ := ia
  have lo : -(p : ℤ)<z := by exact_mod_cast (abs_lt.mp bd).1
  have hi : z<(p : ℤ) := by exact_mod_cast (abs_lt.mp bd).2
  have nonzero : z≠0 := by exact_mod_cast nz
  let n := ((p : ℤ)+z).toNat
  have pos : 0<n := by dsimp [n]; omega
  have upper : n<2*p := by dsimp [n]; omega
  have notp : n≠p := by dsimp [n]; omega
  refine ⟨n, ?_, pos, upper, (hp.coprime_iff_not_dvd.mpr ?_).symm⟩
  · exact_mod_cast Int.toNat_of_nonneg (show 0≤(p : ℤ)+z by omega)
  · rintro ⟨k, hk⟩
    by_cases small : k<2
    · interval_cases k <;> simp_all
    · have lb := Nat.mul_le_mul_left p (show 2≤k by omega)
      omega

private theorem ordered {p : ℕ} {a b c : ℚ} {x y z : ℕ}
    (ex : (x : ℚ)=(p : ℚ)+a) (ey : (y : ℚ)=(p : ℚ)+b) (ez : (z : ℚ)=(p : ℚ)+c)
    (hx : 0<x) (hz : z<2*p) (cx : x.Coprime p) (cy : y.Coprime p) (cz : z.Coprime p)
    (hab : a<b) (hbc : b<c) (hs : a+b+c=0) :
    Admissible p (x,y,z) ∧ ({(x : ℚ)-p, (y : ℚ)-p, (z : ℚ)-p} : Finset ℚ)=({a,b,c} : Finset ℚ) ∧
      f p (x,y,z)=(((p : ℚ)^2+a*b+a*c+b*c) / ((p+a)*(p+b)*(p+c))) := by
  have xy : (x : ℚ)<y := by linarith
  have yz : (y : ℚ)<z := by linarith
  have add : (x : ℚ)+y+z=3*(p : ℚ) := by linarith
  refine ⟨⟨hx, by exact_mod_cast xy, by exact_mod_cast yz, hz, cx, cy, cz,
    by exact_mod_cast add⟩, ?_, ?_⟩
  · simp [ex, ey, ez]
  · simp only [f, ex, ey, ez]
    congr 1
    linear_combination 2*(p : ℚ)*hs

theorem realize_explicit {p : ℕ} (hp : p.Prime) {a b c : ℚ}
    (ia : ∃ u : ℤ, (u : ℚ)=a) (ib : ∃ u : ℤ, (u : ℚ)=b) (ic : ∃ u : ℤ, (u : ℚ)=c)
    (hs : a+b+c=0) (hd : a≠b ∧ a≠c ∧ b≠c) (hn : a≠0 ∧ b≠0 ∧ c≠0)
    (hb : |a|<(p : ℚ) ∧ |b|<(p : ℚ) ∧ |c|<(p : ℚ)) :
    ∃ t : ℕ × ℕ × ℕ, Admissible p t ∧ ({(t.1 : ℚ)-p, (t.2.1 : ℚ)-p, (t.2.2 : ℚ)-p} : Finset ℚ)=({a,b,c} : Finset ℚ) ∧
      f p t=(((p : ℚ)^2+a*b+a*c+b*c) / ((p+a)*(p+b)*(p+c))) := by
  obtain ⟨x,ex,px,ux,cx⟩ := coord hp ia hn.1 hb.1
  obtain ⟨y,ey,py,uy,cy⟩ := coord hp ib hn.2.1 hb.2.1
  obtain ⟨z,ez,pz,uz,cz⟩ := coord hp ic hn.2.2 hb.2.2
  have close {t : ℕ × ℕ × ℕ} {u v w : ℚ}
      (h : Admissible p t ∧ ({(t.1 : ℚ)-p, (t.2.1 : ℚ)-p, (t.2.2 : ℚ)-p} : Finset ℚ)=({u,v,w}:Finset ℚ) ∧ f p t=(((p : ℚ)^2+u*v+u*w+v*w) / ((p+u)*(p+v)*(p+w))))
      (he : ({u,v,w}:Finset ℚ)={a,b,c}) (hv : (((p : ℚ)^2+u*v+u*w+v*w) / ((p+u)*(p+v)*(p+w)))=(((p : ℚ)^2+a*b+a*c+b*c) / ((p+a)*(p+b)*(p+c)))) :
      ∃ t : ℕ × ℕ × ℕ, Admissible p t ∧ ({(t.1 : ℚ)-p, (t.2.1 : ℚ)-p, (t.2.2 : ℚ)-p} : Finset ℚ)=({a,b,c} : Finset ℚ) ∧
        f p t=(((p : ℚ)^2+a*b+a*c+b*c) / ((p+a)*(p+b)*(p+c))) := ⟨t,h.1,h.2.1.trans he,h.2.2.trans hv⟩
  rcases lt_or_gt_of_ne hd.1 with ab|ba
  · rcases lt_or_gt_of_ne hd.2.2 with bc|cb
    · exact ⟨_,ordered ex ey ez px uz cx cy cz ab bc hs⟩
    · rcases lt_or_gt_of_ne hd.2.1 with ac|ca
      · apply close (ordered ex ez ey px uy cx cz cy ac cb (by linarith))
        all_goals first | (ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
                        | (congr 1 <;> ring)
      · apply close (ordered ez ex ey pz uy cz cx cy ca ab (by linarith))
        all_goals first | (ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
                        | (congr 1 <;> ring)
  · rcases lt_or_gt_of_ne hd.2.1 with ac|ca
    · apply close (ordered ey ex ez py uz cy cx cz ba ac (by linarith))
      all_goals first | (ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
                      | (congr 1 <;> ring)
    · rcases lt_or_gt_of_ne hd.2.2 with bc|cb
      · apply close (ordered ey ez ex py ux cy cz cx bc ca (by linarith))
        all_goals first | (ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
                        | (congr 1 <;> ring)
      · apply close (ordered ez ey ex pz ux cz cy cx cb ba (by linarith))
        all_goals first | (ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
                        | (congr 1 <;> ring)

end Sorted2

namespace CollisionTwoSections

theorem symmetric_value {P a b c u v w : ℚ}
    (hs : a+b+c=0) (ht : u+v+w=0)
    (bounds : |a|<P ∧ |b|<P ∧ |c|<P ∧ |u|<P ∧ |v|<P ∧ |w|<P)
    (id : a*b*c*(P^2+u*v+v*w+u*w)=u*v*w*(P^2+a*b+b*c+a*c)) :
    (P^2+a*b+a*c+b*c)/((P+a)*(P+b)*(P+c)) =
    (P^2+u*v+u*w+v*w)/((P+u)*(P+v)*(P+w)) := by
  obtain ⟨ha,hb,hc,hu,hv,hw⟩ := bounds
  have pos (x : ℚ) (h : |x|<P) : 0<P+x := by linarith [(abs_lt.mp h).1]
  apply (div_eq_div_iff (mul_pos (mul_pos (pos _ ha) (pos _ hb)) (pos _ hc)).ne'
    (mul_pos (mul_pos (pos _ hu) (pos _ hv)) (pos _ hw)).ne').2
  have ec : c= -a-b := by linarith only [hs]
  have ew : w= -u-v := by linarith only [ht]
  rw [ec,ew] at id ⊢
  linear_combination -id

end CollisionTwoSections

namespace CollisionTwoSections
open OMA.S_mo_315313

theorem make_row {p : ℕ} (hp : p.Prime) {a b c u v w : ℚ}
    (ib : ∃ z : ℤ, (z:ℚ)=b) (ic : ∃ z : ℤ, (z:ℚ)=c)
    (iv : ∃ z : ℤ, (z:ℚ)=v) (iw : ∃ z : ℤ, (z:ℚ)=w)
    (hs : a+b+c=0) (ht : u+v+w=0)
    (data : (|a|<(p:ℚ) ∧ |b|<(p:ℚ) ∧ |c|<(p:ℚ) ∧ |u|<(p:ℚ) ∧ |v|<(p:ℚ) ∧ |w|<(p:ℚ)) ∧
      (a≠0 ∧ b≠0 ∧ c≠0 ∧ u≠0 ∧ v≠0 ∧ w≠0) ∧
      (a≠b ∧ a≠c ∧ b≠c ∧ u≠v ∧ u≠w ∧ v≠w) ∧ (a≠u ∧ a≠v ∧ a≠w) ∧
      a*b*c*((p:ℚ)^2+u*v+v*w+u*w) = u*v*w*((p:ℚ)^2+a*b+b*c+a*c)) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  have complete {a b c : ℚ} (ib : ∃ z : ℤ, (z:ℚ)=b) (ic : ∃ z : ℤ, (z:ℚ)=c)
      (h : a+b+c=0) : ∃ z : ℤ, (z:ℚ)=a := by
    obtain ⟨z,rfl⟩ := ib
    obtain ⟨w,rfl⟩ := ic
    exact ⟨-z-w,by push_cast; linarith only [h]⟩
  obtain ⟨bounds,⟨an,bn,cn,un,vn,wn⟩,⟨ab,ac,bc,uv,uw,vw⟩,⟨au,av,aw⟩,id⟩ := data
  have val := symmetric_value hs ht bounds id
  obtain ⟨ba,bb,cb,bu,bv,bw⟩ := bounds
  obtain ⟨s,sv,sc,sf⟩ := Sorted2.realize_explicit hp (complete ib ic hs) ib ic hs ⟨ab,ac,bc⟩ ⟨an,bn,cn⟩ ⟨ba,bb,cb⟩
  obtain ⟨t,tv,tc,tf⟩ := Sorted2.realize_explicit hp (complete iv iw ht) iv iw ht ⟨uv,uw,vw⟩ ⟨un,vn,wn⟩ ⟨bu,bv,bw⟩
  refine ⟨s,t,sv,tv,?_,sf.trans (val.trans tf.symm)⟩
  intro same
  subst t
  have mem : a ∈ ({u,v,w} : Finset ℚ) := (sc.symm.trans tc) ▸ (by simp : a ∈ ({a,b,c} : Finset ℚ))
  simpa [au,av,aw] using mem

end CollisionTwoSections

namespace CollisionTwoSections

private theorem positive_bernstein {a b c t r : ℚ} (hr : 0<r) (ht : 0<t) (hlt : t<r)
    (h0 : 0≤a) (h1 : 0≤2*a+b*r) (h2 : 0≤a+b*r+c*r^2)
    (npos : 0<a ∨ 0<2*a+b*r ∨ 0<a+b*r+c*r^2) : 0<a+b*t+c*t^2 := by
  have l : 0<r-t := by linarith
  have A := mul_nonneg h0 (sq_nonneg (r-t))
  have B := mul_nonneg h1 (mul_pos ht l).le
  have C := mul_nonneg h2 (sq_nonneg t)
  have id : r^2*(a+b*t+c*t^2) = a*(r-t)^2 + (2*a+b*r)*(t*(r-t)) + (a+b*r+c*r^2)*t^2 := by ring
  have pos : 0<r^2*(a+b*t+c*t^2) := by
    rw [id]
    rcases npos with h|h|h
    · linarith [mul_pos h (sq_pos_of_pos l)]
    · linarith [mul_pos h (mul_pos ht l)]
    · linarith [mul_pos h (sq_pos_of_pos ht)]
  exact pos_of_mul_pos_right pos (sq_nonneg r)

theorem bound_1 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(0 + (8)*t + (-4)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_2 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(0 + (10)*t + (-12)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_3 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(0 + (18)*t + (-24)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_4 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(0 + (18)*t + (-12)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_5 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(0 + (24)*t + (-48)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_6 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(0 + (24)*t + (-36)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_7 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(0 + (30)*t + (-36)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_8 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(4 + (-6)*t + (-4)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_9 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(4 + (-4)*t + (0)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_10 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(4 + (8)*t + (-24)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_11 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(4 + (10)*t + (-24)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_12 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(6 + (-16)*t + (8)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_13 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(6 + (-12)*t + (12)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_14 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(6 + (-6)*t + (-12)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_15 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(6 + (-2)*t + (-4)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_16 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(6 + (0)*t + (-24)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_17 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(6 + (0)*t + (0)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_18 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(6 + (2)*t + (-20)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_19 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(6 + (6)*t + (-12)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_20 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(6 + (12)*t + (-36)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_21 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(6 + (16)*t + (-32)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_22 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(8 + (-10)*t + (0)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_23 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(8 + (-8)*t + (0)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_24 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(8 + (4)*t + (-24)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_25 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(8 + (6)*t + (-20)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_26 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(12 + (-30)*t + (12)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_27 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(12 + (-24)*t + (12)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_28 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(12 + (-24)*t + (24)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_29 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(12 + (-18)*t + (-12)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_30 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(12 + (-18)*t + (0)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_31 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(12 + (-10)*t + (-12)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_32 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(12 + (-8)*t + (-20)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

end CollisionTwoSections

namespace CollisionTwoSections

private theorem no_quadratic {a b c t : ℚ} (h : ¬IsSquare (b^2-4*a*c)) : a+b*t+c*t^2≠0 := by
  intro e
  apply h
  refine ⟨b+2*c*t,?_⟩
  linear_combination (-4*c)*e

theorem nonzero_1 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-12 + (18)*t + (8)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_2 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-12 + (36)*t + (-12)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_3 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-12 + (48)*t + (-60)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_4 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-8 + (28)*t + (-24)*t^2)≠0 := by
  intro h
  have e : ((-48)*t+(28)-(4))*((-48)*t+(28)+(4))=0 := by
    linear_combination (-96)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_5 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-8 + (32)*t + (-48)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_6 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-6 + (2)*t + (8)*t^2)≠0 := by
  intro h
  have e : ((16)*t+(2)-(14))*((16)*t+(2)+(14))=0 := by
    linear_combination (32)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_7 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-6 + (6)*t + (16)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_8 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-6 + (10)*t + (0)*t^2)≠0 := by
  intro h
  first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_9 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-6 + (12)*t + (-12)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_10 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-6 + (12)*t + (-8)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_11 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-6 + (18)*t + (-24)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_12 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-6 + (18)*t + (-12)*t^2)≠0 := by
  intro h
  have e : ((-24)*t+(18)-(6))*((-24)*t+(18)+(6))=0 := by
    linear_combination (-48)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_13 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-6 + (18)*t + (12)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_14 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-6 + (24)*t + (-48)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_15 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-6 + (24)*t + (-36)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_16 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-6 + (24)*t + (-12)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_17 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-6 + (30)*t + (-24)*t^2)≠0 := by
  intro h
  have e : ((-48)*t+(30)-(18))*((-48)*t+(30)+(18))=0 := by
    linear_combination (-96)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_18 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-4 + (4)*t + (-4)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_19 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-4 + (4)*t + (0)*t^2)≠0 := by
  intro h
  first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_20 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-4 + (24)*t + (-20)*t^2)≠0 := by
  intro h
  have e : ((-40)*t+(24)-(16))*((-40)*t+(24)+(16))=0 := by
    linear_combination (-80)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_21 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-4 + (28)*t + (-48)*t^2)≠0 := by
  intro h
  have e : ((-96)*t+(28)-(4))*((-96)*t+(28)+(4))=0 := by
    linear_combination (-192)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_22 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-2 + (-22)*t + (28)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_23 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-2 + (-16)*t + (36)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_24 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-2 + (-6)*t + (8)*t^2)≠0 := by
  intro h
  have e : ((16)*t+(-6)-(10))*((16)*t+(-6)+(10))=0 := by
    linear_combination (32)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_25 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-2 + (-4)*t + (12)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_26 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (0 + (-6)*t + (0)*t^2)≠0 := by
  intro h
  first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_27 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (0 + (-4)*t + (-8)*t^2)≠0 := by
  intro h
  have e : ((-16)*t+(-4)-(4))*((-16)*t+(-4)+(4))=0 := by
    linear_combination (-32)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_28 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (0 + (-2)*t + (8)*t^2)≠0 := by
  intro h
  have e : ((16)*t+(-2)-(2))*((16)*t+(-2)+(2))=0 := by
    linear_combination (32)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_29 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (0 + (0)*t + (12)*t^2)≠0 := by
  intro h
  have e : ((24)*t+(0)-(0))*((24)*t+(0)+(0))=0 := by
    linear_combination (48)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_30 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (0 + (12)*t + (-24)*t^2)≠0 := by
  intro h
  have e : ((-48)*t+(12)-(12))*((-48)*t+(12)+(12))=0 := by
    linear_combination (-96)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_31 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (0 + (16)*t + (-20)*t^2)≠0 := by
  intro h
  have e : ((-40)*t+(16)-(16))*((-40)*t+(16)+(16))=0 := by
    linear_combination (-80)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_32 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (2 + (-26)*t + (32)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_33 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (2 + (-20)*t + (36)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_34 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (2 + (-10)*t + (12)*t^2)≠0 := by
  intro h
  have e : ((24)*t+(-10)-(2))*((24)*t+(-10)+(2))=0 := by
    linear_combination (48)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_35 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (2 + (-8)*t + (12)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_36 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (6 + (-36)*t + (24)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_37 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (6 + (-24)*t + (24)*t^2)≠0 := by
  intro h
  have e : ((48)*t+(-24)-(0))*((48)*t+(-24)+(0))=0 := by
    linear_combination (96)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_38 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (6 + (-18)*t + (0)*t^2)≠0 := by
  intro h
  first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_39 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (6 + (-16)*t + (0)*t^2)≠0 := by
  intro h
  first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_40 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (6 + (-8)*t + (-8)*t^2)≠0 := by
  intro h
  have e : ((-16)*t+(-8)-(16))*((-16)*t+(-8)+(16))=0 := by
    linear_combination (-32)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_41 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (12 + (-54)*t + (48)*t^2)≠0 := by
  apply no_quadratic
  norm_num

end CollisionTwoSections

namespace CollisionTwoSections

private theorem bounded_scale {k P w : ℚ} (hk : 0<k) (lo : 0<6*P+w) (hi : 0<6*P-w) :
    |k*w/6|<k*P := by
  apply abs_lt.mpr
  constructor <;> nlinarith only [mul_pos hk lo,mul_pos hk hi]

private theorem distinct_scale {k x y d : ℚ} (hk : 0<k) (hd : d≠0) (e : d=x-y) :
    k*x/6≠k*y/6 := by
  intro h
  apply hd
  rw [e,sub_eq_zero]
  exact mul_left_cancel₀ hk.ne' (by linarith only [h])

theorem geometry_1 (k t : ℚ) (hk : 0<k) (ht : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) :
    let P := k*(1 + (0)*t + (-2)*t^2)
    let a := k*(0 + (-6)*t + (0)*t^2)/6
    let b := k*(6 + (-24)*t + (24)*t^2)/6
    let c := k*(-6 + (30)*t + (-24)*t^2)/6
    let u := k*(-6 + (10)*t + (0)*t^2)/6
    let v := k*(0 + (-2)*t + (8)*t^2)/6
    let w := k*(6 + (-8)*t + (-8)*t^2)/6
    (|a|<P ∧ |b|<P ∧ |c|<P ∧ |u|<P ∧ |v|<P ∧ |w|<P) ∧
    (a≠0 ∧ b≠0 ∧ c≠0 ∧ u≠0 ∧ v≠0 ∧ w≠0) ∧
    (a≠b ∧ a≠c ∧ b≠c ∧ u≠v ∧ u≠w ∧ v≠w) ∧
    (a≠u ∧ a≠v ∧ a≠w) ∧
    a*b*c*(P^2+u*v+v*w+u*w)=u*v*w*(P^2+a*b+b*c+a*c) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · apply bounded_scale hk
      · calc
          0 < (6 + (-6)*t + (-12)*t^2) := bound_14 t ht hi
          _ = _ := by ring
      · calc
          0 < (6 + (6)*t + (-12)*t^2) := bound_19 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (12 + (-24)*t + (12)*t^2) := bound_27 t ht hi
          _ = _ := by ring
      · calc
          0 < (0 + (24)*t + (-36)*t^2) := bound_6 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (0 + (30)*t + (-36)*t^2) := bound_7 t ht hi
          _ = _ := by ring
      · calc
          0 < (12 + (-30)*t + (12)*t^2) := bound_26 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (0 + (10)*t + (-12)*t^2) := bound_2 t ht hi
          _ = _ := by ring
      · calc
          0 < (12 + (-10)*t + (-12)*t^2) := bound_31 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (6 + (-2)*t + (-4)*t^2) := bound_15 t ht hi
          _ = _ := by ring
      · calc
          0 < (6 + (2)*t + (-20)*t^2) := bound_18 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (12 + (-8)*t + (-20)*t^2) := bound_32 t ht hi
          _ = _ := by ring
      · calc
          0 < (0 + (8)*t + (-4)*t^2) := bound_1 t ht hi
          _ = _ := by ring
  · exact ⟨div_ne_zero (mul_ne_zero hk.ne' (nonzero_26 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_37 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_17 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_8 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_28 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_40 t ht hi q4 q5)) (by norm_num)⟩
  · exact ⟨distinct_scale hk (nonzero_11 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_36 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_41 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_10 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_1 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_7 t ht hi q4 q5) (by ring)⟩
  · exact ⟨distinct_scale hk (nonzero_39 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_27 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_6 t ht hi q4 q5) (by ring)⟩
  · ring

theorem geometry_2 (k t : ℚ) (hk : 0<k) (ht : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) :
    let P := k*(1 + (0)*t + (-2)*t^2)
    let a := k*(-6 + (18)*t + (-12)*t^2)/6
    let b := k*(0 + (0)*t + (12)*t^2)/6
    let c := k*(6 + (-18)*t + (0)*t^2)/6
    let u := k*(-2 + (-6)*t + (8)*t^2)/6
    let v := k*(2 + (-10)*t + (12)*t^2)/6
    let w := k*(0 + (16)*t + (-20)*t^2)/6
    (|a|<P ∧ |b|<P ∧ |c|<P ∧ |u|<P ∧ |v|<P ∧ |w|<P) ∧
    (a≠0 ∧ b≠0 ∧ c≠0 ∧ u≠0 ∧ v≠0 ∧ w≠0) ∧
    (a≠b ∧ a≠c ∧ b≠c ∧ u≠v ∧ u≠w ∧ v≠w) ∧
    (a≠u ∧ a≠v ∧ a≠w) ∧
    a*b*c*(P^2+u*v+v*w+u*w)=u*v*w*(P^2+a*b+b*c+a*c) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · apply bounded_scale hk
      · calc
          0 < (0 + (18)*t + (-24)*t^2) := bound_3 t ht hi
          _ = _ := by ring
      · calc
          0 < (12 + (-18)*t + (0)*t^2) := bound_30 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (6 + (0)*t + (0)*t^2) := bound_17 t ht hi
          _ = _ := by ring
      · calc
          0 < (6 + (0)*t + (-24)*t^2) := bound_16 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (12 + (-18)*t + (-12)*t^2) := bound_29 t ht hi
          _ = _ := by ring
      · calc
          0 < (0 + (18)*t + (-12)*t^2) := bound_4 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (4 + (-6)*t + (-4)*t^2) := bound_8 t ht hi
          _ = _ := by ring
      · calc
          0 < (8 + (6)*t + (-20)*t^2) := bound_25 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (8 + (-10)*t + (0)*t^2) := bound_22 t ht hi
          _ = _ := by ring
      · calc
          0 < (4 + (10)*t + (-24)*t^2) := bound_11 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (6 + (16)*t + (-32)*t^2) := bound_21 t ht hi
          _ = _ := by ring
      · calc
          0 < (6 + (-16)*t + (8)*t^2) := bound_12 t ht hi
          _ = _ := by ring
  · exact ⟨div_ne_zero (mul_ne_zero hk.ne' (nonzero_12 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_29 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_38 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_24 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_34 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_31 t ht hi q4 q5)) (by norm_num)⟩
  · exact ⟨distinct_scale hk (nonzero_11 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_2 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_13 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_18 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_22 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_32 t ht hi q4 q5) (by ring)⟩
  · exact ⟨distinct_scale hk (nonzero_20 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_4 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_6 t ht hi q4 q5) (by ring)⟩
  · ring

theorem geometry_3 (k t : ℚ) (hk : 0<k) (ht : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) :
    let P := k*(1 + (0)*t + (-2)*t^2)
    let a := k*(-6 + (24)*t + (-36)*t^2)/6
    let b := k*(0 + (0)*t + (12)*t^2)/6
    let c := k*(6 + (-24)*t + (24)*t^2)/6
    let u := k*(-2 + (-4)*t + (12)*t^2)/6
    let v := k*(2 + (-8)*t + (12)*t^2)/6
    let w := k*(0 + (12)*t + (-24)*t^2)/6
    (|a|<P ∧ |b|<P ∧ |c|<P ∧ |u|<P ∧ |v|<P ∧ |w|<P) ∧
    (a≠0 ∧ b≠0 ∧ c≠0 ∧ u≠0 ∧ v≠0 ∧ w≠0) ∧
    (a≠b ∧ a≠c ∧ b≠c ∧ u≠v ∧ u≠w ∧ v≠w) ∧
    (a≠u ∧ a≠v ∧ a≠w) ∧
    a*b*c*(P^2+u*v+v*w+u*w)=u*v*w*(P^2+a*b+b*c+a*c) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · apply bounded_scale hk
      · calc
          0 < (0 + (24)*t + (-48)*t^2) := bound_5 t ht hi
          _ = _ := by ring
      · calc
          0 < (12 + (-24)*t + (24)*t^2) := bound_28 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (6 + (0)*t + (0)*t^2) := bound_17 t ht hi
          _ = _ := by ring
      · calc
          0 < (6 + (0)*t + (-24)*t^2) := bound_16 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (12 + (-24)*t + (12)*t^2) := bound_27 t ht hi
          _ = _ := by ring
      · calc
          0 < (0 + (24)*t + (-36)*t^2) := bound_6 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (4 + (-4)*t + (0)*t^2) := bound_9 t ht hi
          _ = _ := by ring
      · calc
          0 < (8 + (4)*t + (-24)*t^2) := bound_24 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (8 + (-8)*t + (0)*t^2) := bound_23 t ht hi
          _ = _ := by ring
      · calc
          0 < (4 + (8)*t + (-24)*t^2) := bound_10 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (6 + (12)*t + (-36)*t^2) := bound_20 t ht hi
          _ = _ := by ring
      · calc
          0 < (6 + (-12)*t + (12)*t^2) := bound_13 t ht hi
          _ = _ := by ring
  · exact ⟨div_ne_zero (mul_ne_zero hk.ne' (nonzero_15 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_29 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_37 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_25 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_35 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_30 t ht hi q4 q5)) (by norm_num)⟩
  · exact ⟨distinct_scale hk (nonzero_14 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_3 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_16 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_19 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_23 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_33 t ht hi q4 q5) (by ring)⟩
  · exact ⟨distinct_scale hk (nonzero_21 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_5 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_9 t ht hi q4 q5) (by ring)⟩
  · ring

end CollisionTwoSections

namespace CollisionTwoSections
open OMA.S_mo_315313

theorem lift_1 {p : ℕ} (hp : p.Prime) {B Y : ℤ} {k t : ℚ}
    (hk : 0<k) (ht : 0<t) (hi : t<293/1000) (q4 : t≠1/4) (q5 : t≠1/5)
    (pEq : (p:ℚ)=k*(1-2*t^2)) (bEq : (B:ℚ)=k*(1-2*t+2*t^2)) (yEq : (Y:ℚ)=k*(1-4*t+2*t^2))
    (db : (6:ℤ)∣(-3*(p:ℤ)+6*(B:ℤ)+3*(Y:ℤ)))
    (dc : (6:ℤ)∣(3*(p:ℤ)-3*(B:ℤ)-6*(Y:ℤ)))
    (dv : (6:ℤ)∣(-2*(p:ℤ)+3*(B:ℤ)-(Y:ℤ)))
    (dw : (6:ℤ)∣(5*(p:ℤ)-2*(B:ℤ)+3*(Y:ℤ)))
    : ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  let a : ℚ := k*(0 + (-6)*t + (0)*t^2)/6
  let b : ℚ := k*(6 + (-24)*t + (24)*t^2)/6
  let c : ℚ := k*(-6 + (30)*t + (-24)*t^2)/6
  let u : ℚ := k*(-6 + (10)*t + (0)*t^2)/6
  let v : ℚ := k*(0 + (-2)*t + (8)*t^2)/6
  let w : ℚ := k*(6 + (-8)*t + (-8)*t^2)/6
  have ib : ∃ z : ℤ, (z:ℚ)=b := by
    obtain ⟨z,hz⟩ := db
    have h : -3*(p:ℚ)+6*(B:ℚ)+3*(Y:ℚ)=6*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [b]; linarith only [h]⟩
  have ic : ∃ z : ℤ, (z:ℚ)=c := by
    obtain ⟨z,hz⟩ := dc
    have h : 3*(p:ℚ)-3*(B:ℚ)-6*(Y:ℚ)=6*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [c]; linarith only [h]⟩
  have iv : ∃ z : ℤ, (z:ℚ)=v := by
    obtain ⟨z,hz⟩ := dv
    have h : -2*(p:ℚ)+3*(B:ℚ)-(Y:ℚ)=6*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [v]; linarith only [h]⟩
  have iw : ∃ z : ℤ, (z:ℚ)=w := by
    obtain ⟨z,hz⟩ := dw
    have h : 5*(p:ℚ)-2*(B:ℚ)+3*(Y:ℚ)=6*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [w]; linarith only [h]⟩
  apply make_row hp (a:=a) (u:=u) ib ic iv iw (by dsimp [a,b,c]; ring) (by dsimp [u,v,w]; ring)
  rw [pEq,show 1-2*t^2=1+0*t+(-2)*t^2 by ring]
  exact geometry_1 k t hk ht hi q4 q5

theorem lift_2 {p : ℕ} (hp : p.Prime) {B Y : ℤ} {k t : ℚ}
    (hk : 0<k) (ht : 0<t) (hi : t<293/1000) (q4 : t≠1/4) (q5 : t≠1/5)
    (pEq : (p:ℚ)=k*(1-2*t^2)) (bEq : (B:ℚ)=k*(1-2*t+2*t^2)) (yEq : (Y:ℚ)=k*(1-4*t+2*t^2))
    (db : (6:ℤ)∣(-3*(p:ℤ)+6*(B:ℤ)-3*(Y:ℤ)))
    (dc : (6:ℤ)∣(3*(p:ℤ)-3*(B:ℤ)+6*(Y:ℤ)))
    (dv : (6:ℤ)∣(-2*(p:ℤ)+3*(B:ℤ)+(Y:ℤ)))
    (dw : (6:ℤ)∣(5*(p:ℤ)-2*(B:ℤ)-3*(Y:ℤ)))
    : ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  let a : ℚ := k*(-6 + (18)*t + (-12)*t^2)/6
  let b : ℚ := k*(0 + (0)*t + (12)*t^2)/6
  let c : ℚ := k*(6 + (-18)*t + (0)*t^2)/6
  let u : ℚ := k*(-2 + (-6)*t + (8)*t^2)/6
  let v : ℚ := k*(2 + (-10)*t + (12)*t^2)/6
  let w : ℚ := k*(0 + (16)*t + (-20)*t^2)/6
  have ib : ∃ z : ℤ, (z:ℚ)=b := by
    obtain ⟨z,hz⟩ := db
    have h : -3*(p:ℚ)+6*(B:ℚ)-3*(Y:ℚ)=6*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [b]; linarith only [h]⟩
  have ic : ∃ z : ℤ, (z:ℚ)=c := by
    obtain ⟨z,hz⟩ := dc
    have h : 3*(p:ℚ)-3*(B:ℚ)+6*(Y:ℚ)=6*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [c]; linarith only [h]⟩
  have iv : ∃ z : ℤ, (z:ℚ)=v := by
    obtain ⟨z,hz⟩ := dv
    have h : -2*(p:ℚ)+3*(B:ℚ)+(Y:ℚ)=6*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [v]; linarith only [h]⟩
  have iw : ∃ z : ℤ, (z:ℚ)=w := by
    obtain ⟨z,hz⟩ := dw
    have h : 5*(p:ℚ)-2*(B:ℚ)-3*(Y:ℚ)=6*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [w]; linarith only [h]⟩
  apply make_row hp (a:=a) (u:=u) ib ic iv iw (by dsimp [a,b,c]; ring) (by dsimp [u,v,w]; ring)
  rw [pEq,show 1-2*t^2=1+0*t+(-2)*t^2 by ring]
  exact geometry_2 k t hk ht hi q4 q5

theorem lift_3 {p : ℕ} (hp : p.Prime) {B Y : ℤ} {k t : ℚ}
    (hk : 0<k) (ht : 0<t) (hi : t<293/1000) (q4 : t≠1/4) (q5 : t≠1/5)
    (pEq : (p:ℚ)=k*(1-2*t^2)) (bEq : (B:ℚ)=k*(1-2*t+2*t^2)) (yEq : (Y:ℚ)=k*(1-4*t+2*t^2))
    (db : (6:ℤ)∣(-3*(p:ℤ)+6*(B:ℤ)-3*(Y:ℤ)))
    (dc : (6:ℤ)∣(-3*(p:ℤ)+6*(B:ℤ)+3*(Y:ℤ)))
    (dv : (6:ℤ)∣(-2*(p:ℤ)+4*(B:ℤ)))
    (dw : (6:ℤ)∣(6*(p:ℤ)-6*(B:ℤ)))
    : ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  let a : ℚ := k*(-6 + (24)*t + (-36)*t^2)/6
  let b : ℚ := k*(0 + (0)*t + (12)*t^2)/6
  let c : ℚ := k*(6 + (-24)*t + (24)*t^2)/6
  let u : ℚ := k*(-2 + (-4)*t + (12)*t^2)/6
  let v : ℚ := k*(2 + (-8)*t + (12)*t^2)/6
  let w : ℚ := k*(0 + (12)*t + (-24)*t^2)/6
  have ib : ∃ z : ℤ, (z:ℚ)=b := by
    obtain ⟨z,hz⟩ := db
    have h : -3*(p:ℚ)+6*(B:ℚ)-3*(Y:ℚ)=6*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [b]; linarith only [h]⟩
  have ic : ∃ z : ℤ, (z:ℚ)=c := by
    obtain ⟨z,hz⟩ := dc
    have h : -3*(p:ℚ)+6*(B:ℚ)+3*(Y:ℚ)=6*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [c]; linarith only [h]⟩
  have iv : ∃ z : ℤ, (z:ℚ)=v := by
    obtain ⟨z,hz⟩ := dv
    have h : -2*(p:ℚ)+4*(B:ℚ)=6*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [v]; linarith only [h]⟩
  have iw : ∃ z : ℤ, (z:ℚ)=w := by
    obtain ⟨z,hz⟩ := dw
    have h : 6*(p:ℚ)-6*(B:ℚ)=6*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [w]; linarith only [h]⟩
  apply make_row hp (a:=a) (u:=u) ib ic iv iw (by dsimp [a,b,c]; ring) (by dsimp [u,v,w]; ring)
  rw [pEq,show 1-2*t^2=1+0*t+(-2)*t^2 by ring]
  exact geometry_3 k t hk ht hi q4 q5

end CollisionTwoSections

namespace CollisionTwoSections
open OMA.S_mo_315313

theorem split_two {p : ℕ} (hp : p.Prime) (large : 11<p) (mod8 : p%8=1 ∨ p%8=7) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  by_cases special : p=23
  · subst p
    exact ⟨(8,25,36),(10,27,32),by unfold Admissible; decide,by unfold Admissible; decide,
      by decide,by norm_num [f]⟩
  obtain ⟨B,Y,hB,hY,hYB,hBP,norm⟩ := CollisionPellTwo.small_pell hp large
    (Norm2.represent hp large (TripleCollisions.exists_sq_two hp large mod8))
  obtain ⟨k,t,hk,ht,hi,pEq,bEq,yEq⟩ := parameters (P:=(p:ℚ)) (B:=(B:ℚ)) (Y:=(Y:ℚ))
    (by exact_mod_cast hY) (by exact_mod_cast hYB) (by exact_mod_cast hBP) (by exact_mod_cast norm)
  obtain ⟨q4,q5⟩ := exceptional hp large special pEq bEq yEq
  rcases TripleCollisions.split_two_residue_rows hp large B Y norm with
    ⟨_,_,hb,hc,hv,hw⟩ | ⟨_,_,hb,hc,hv,hw⟩ | ⟨_,_,hb,hc,hv,hw⟩
  · exact lift_1 hp hk ht hi q4 q5 pEq bEq yEq hb hc hv hw
  · exact lift_2 hp hk ht hi q4 q5 pEq bEq yEq hb hc hv hw
  · exact lift_3 hp hk ht hi q4 q5 pEq bEq yEq hb hc hv hw

end CollisionTwoSections

namespace CollisionSix
open OMA.S_mo_315313

theorem of_certificate {p : ℕ} (hp : p.Prime) (large : 11<p) {B Y : ℤ}
    (pos : 0<Y) (yb : Y<B) (bp : B<p) (norm : 3*B^2-2*Y^2=(p:ℤ)^2) (div : 3∣B) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  obtain ⟨a,ba⟩ := div
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have mod4 : 3*(B:ZMod 4)^2-2*(Y:ZMod 4)^2=(p:ZMod 4)^2 := by
    simpa using congrArg (fun z : ℤ => (z:ZMod 4)) norm
  rw [hk] at mod4
  push_cast at mod4
  have table : ∀ (b y k : ZMod 4), 3*b^2-2*y^2=(2*k+1)^2 →
      (b=1 ∨ b=3) ∧ (y=1 ∨ y=3) := by decide
  have parity (t : ℤ) (h : (t:ZMod 4)=1 ∨ (t:ZMod 4)=3) : t%2=1 := by
    rcases h with h|h
    · have := (ZMod.intCast_eq_intCast_iff' t 1 4).mp h; omega
    · have := (ZMod.intCast_eq_intCast_iff' t 3 4).mp h; omega
  obtain ⟨b4,y4⟩ := table _ _ _ mod4
  have bo := parity _ b4
  have yo := parity _ y4
  let x := (B-Y)/2
  let v := (B+Y)/2
  let d := ((p:ℤ)-a)/2
  have ex : 2*x=B-Y := by dsimp [x]; omega
  have ev : 2*v=B+Y := by dsimp [v]; omega
  have ed : 2*d=(p:ℤ)-a := by dsimp [d]; omega
  have xp : 0<x := by omega
  have xv : x<v := by omega
  have ap : 0<a := by omega
  have ad : a<d := by omega
  have vp : 0<v := by omega
  have dp : 0<d := by omega
  have xvP : x+v<p := by omega
  have adP : a+d<p := by omega
  have aP : a<p := by omega
  have first : 3*x*v*(x+v)=a*((p:ℤ)^2-x^2-x*v-v^2) := by
    have rb : B=x+v := by omega
    have ry : Y=v-x := by omega
    rw [rb,ry] at norm
    rw [show x+v=3*a by omega]
    linear_combination a*norm
  have second : 3*a*d*(a+d)=a*((p:ℤ)^2-a^2-a*d-d^2) := by
    rw [show (p:ℤ)=2*d+a by omega]; ring
  refine ⟨_,_,CollisionWitness.valid hp xp xv xvP,CollisionWitness.valid hp ap ad adP,?_,
    (CollisionWitness.value xp vp xvP aP first).trans (CollisionWitness.value ap dp adP aP second).symm⟩
  intro same
  have h := congrArg Prod.fst same
  change ((p:ℤ)-x-v).toNat=((p:ℤ)-a-d).toNat at h
  have bad : (5:ℤ)∣(p:ℤ) := ⟨a,by omega⟩
  have five : 5∣p := by exact_mod_cast bad
  rcases (Nat.dvd_prime hp).mp five with h|h <;> omega

end CollisionSix

/-! A rectangle of residues gives a short nonzero multiple of p in the real quadratic norm. -/
namespace Norm6

private theorem anisotropic {x y : ℤ} (eq : x^2-6*y^2=0) : x=0 ∧ y=0 := by
  by_cases zero : y=0
  · subst y
    simp at eq
    exact ⟨eq,rfl⟩
  · have val : x^2=6*y^2 := by omega
    have rat : (x:ℚ)^2=6*(y:ℚ)^2 := by exact_mod_cast val
    have yn : (y:ℚ)≠0 := by exact_mod_cast zero
    have root : ((x:ℚ)/(y:ℚ))^2=6 := by
      rw [div_pow]
      exact (div_eq_iff (pow_ne_zero _ yn)).mpr rat
    have no : ¬IsSquare (6:ℚ) := by norm_num
    exact (no ⟨(x:ℚ)/(y:ℚ),by simpa [pow_two] using root.symm⟩).elim

private theorem square_bound {x A : ℤ} (lo : -A≤x) (hi : x≤A) : x^2≤A^2 := by
  nlinarith only [mul_nonneg (show 0≤A-x by omega) (show 0≤A+x by omega)]

private theorem only_four {P D : ℤ} (pos : 0<P) (dv : P∣D)
    (lo : -(3*P)<D) (hi : D<3*P) (nz : D≠0) :
    D=P ∨ D= -P ∨ D=2*P ∨ D=2*(-P) := by
  obtain ⟨k,rfl⟩ := dv
  have kl : -2≤k := by
    by_contra! bad
    have le := mul_le_mul_of_nonneg_left (show k≤ -3 by omega) pos.le
    linarith
  have kh : k≤2 := by
    by_contra! bad
    have le := mul_le_mul_of_nonneg_left (show 3≤k by omega) pos.le
    linarith
  interval_cases k <;> simp_all <;> omega

private theorem halve {x y k : ℤ} (h : x^2-6*y^2=2*k) :
    ∃ a b : ℤ, a^2-6*b^2= -k := by
  have m := congrArg (fun z : ℤ => (z : ZMod 2)) h
  push_cast at m
  have parity : ∀ u v t : ZMod 2, u^2-6*v^2=2*t → u=0 := by decide
  have even := parity _ _ _ m
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp even
  change x=2*a at ha
  refine ⟨3*y-x,a-y,?_⟩
  rw [ha] at h ⊢
  nlinarith only [h]

theorem represent {p : ℕ} (hp : p.Prime) (hlarge : 11 < p)
    (h : ∃ r : ZMod p, r^2=6) :
    ∃ x y : ℤ, x^2-6*y^2=(p:ℤ) ∨ x^2-6*y^2= -(p:ℤ) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨r,hr⟩ := h
  let A := Nat.sqrt (3*p-1)
  let B := Nat.sqrt ((3*p-1)/6)
  have ab : A^2<3*p := by
    have e := Nat.sqrt_le' (3*p-1)
    change A^2≤3*p-1 at e
    omega
  have bb : 6*B^2<3*p := by
    have e := Nat.sqrt_le' ((3*p-1)/6)
    change B^2≤(3*p-1)/6 at e
    omega
  have ah : 3*p≤(A+1)^2 := by
    have e := Nat.lt_succ_sqrt' (3*p-1)
    change 3*p-1<(A+1)^2 at e
    omega
  have bh : 3*p≤6*(B+1)^2 := by
    have e := Nat.lt_succ_sqrt' ((3*p-1)/6)
    change (3*p-1)/6<(B+1)^2 at e
    omega
  have card : p<(A+1)*(B+1) := by
    by_contra! bad
    have v := Nat.mul_le_mul ah bh
    have w := Nat.pow_le_pow_left bad 2
    nlinarith only [v,w,pow_pos hp.pos 2]
  let f : Fin (A+1) × Fin (B+1) → ZMod p := fun z => (z.1.val:ZMod p)-r*z.2.val
  obtain ⟨a,b,neq,hit⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa [ZMod.card] using card)
  let x : ℤ := (a.1.val:ℤ)-b.1.val
  let y : ℤ := (a.2.val:ℤ)-b.2.val
  have congr : (x:ZMod p)=r*(y:ZMod p) := by
    dsimp [f] at hit
    dsimp [x,y]
    push_cast
    linear_combination hit
  have zero : ((x^2-6*y^2:ℤ):ZMod p)=0 := by
    push_cast
    rw [congr,mul_pow,hr,sub_self]
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero
  have nz : x^2-6*y^2≠0 := by
    intro eq
    obtain ⟨xz,yz⟩ := anisotropic eq
    apply neq
    dsimp [x,y] at xz yz
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have a1 := a.1.isLt
  have b1 := b.1.isLt
  have a2 := a.2.isLt
  have b2 := b.2.isLt
  have xs := square_bound (x:=x) (A:=(A:ℤ)) (by dsimp [x]; omega) (by dsimp [x]; omega)
  have ys := square_bound (x:=y) (A:=(B:ℤ)) (by dsimp [y]; omega) (by dsimp [y]; omega)
  have l1 : (A:ℤ)^2<3*(p:ℤ) := by exact_mod_cast ab
  have l2 : 6*(B:ℤ)^2<3*(p:ℤ) := by exact_mod_cast bb
  rcases only_four (by exact_mod_cast hp.pos : 0<(p:ℤ)) dv
      (by linarith only [sq_nonneg x,ys,l2]) (by linarith only [sq_nonneg y,xs,l1]) nz with h|h|h|h
  · exact ⟨x,y,Or.inl h⟩
  · exact ⟨x,y,Or.inr h⟩
  · obtain ⟨u,v,hv⟩ := halve h
    exact ⟨u,v,Or.inr hv⟩
  · obtain ⟨u,v,hv⟩ := halve h
    exact ⟨u,v,Or.inl (by simpa using hv)⟩

end Norm6

namespace Pell6

private theorem descend (keep : ℤ → ℤ → Prop)
    (sign : ∀ b y, keep b y → keep b |y|)
    (step : ∀ b y, keep b y → keep (5*b-4*y) (5*y-6*b))
    (p : ℕ) (hp : 0 < p) (B Y : ℤ) (hB : 0 < B)
    (norm : 3*B^2-2*Y^2=(p:ℤ)^2) (prim : ¬ ((p:ℤ) ∣ B ∧ (p:ℤ) ∣ Y)) (inv : keep B Y) :
    ∃ b y : ℤ, 0 < y ∧ y < b ∧ b < p ∧ 3*b^2-2*y^2=(p:ℤ)^2 ∧ keep b y := by
  let a := |Y|
  have ha : 0≤a := abs_nonneg _
  have ha2 : a^2=Y^2 := sq_abs _
  have hp' : 0<(p:ℤ) := by exact_mod_cast hp
  by_cases hlt : B < p
  · have nza : a≠0 := by
      intro az
      have val : (p:ℤ)^2=3*B^2 := by nlinarith only [norm,ha2,congrArg (fun t : ℤ => t^2) az]
      have rat : (p:ℚ)^2=3*(B:ℚ)^2 := by exact_mod_cast val
      have nz : (B:ℚ)≠0 := by exact_mod_cast hB.ne'
      have rt : ((p:ℚ)/B)^2=3 := by
        rw [div_pow]
        exact (div_eq_iff (pow_ne_zero 2 nz)).2 rat
      exact (show ¬IsSquare (3:ℚ) by norm_num) ⟨(p:ℚ)/B, by simpa [pow_two] using rt.symm⟩
    refine ⟨B,a,by omega,?_,hlt,by simpa only [a,sq_abs] using norm,sign B Y inv⟩
    by_contra! hn
    have diff := mul_nonneg (sub_nonneg.mpr hn) (show 0≤a+B by linarith)
    have gap := mul_pos (sub_pos.mpr hlt) (show 0<(p:ℤ)+B by positivity)
    nlinarith only [diff,gap,ha2,norm]
  by_cases he : B = p
  · subst B
    have hh : (Y-(p:ℤ))*(Y+p)=0 := by nlinarith only [norm]
    rcases mul_eq_zero.mp hh with h | h
    · have : Y=p := by linarith
      exact (prim ⟨dvd_rfl,this ▸ dvd_rfl⟩).elim
    · have : Y=-(p:ℤ) := by linarith
      exact (prim ⟨dvd_rfl,this ▸ dvd_neg.mpr dvd_rfl⟩).elim
  have hbig : (p:ℤ)<B := by omega
  have hlo : B<a := by
    by_contra! hn
    have diff := mul_nonneg (sub_nonneg.mpr hn) (show 0≤B+a by linarith)
    have gap := mul_pos (sub_pos.mpr hbig) (show 0<B+(p:ℤ) by positivity)
    nlinarith only [diff,gap,ha2,norm]
  have hhi : 4*a<5*B := by
    by_contra! hn
    have diff := mul_nonneg (sub_nonneg.mpr hn) (show 0≤4*a+5*B by linarith)
    nlinarith only [diff,norm,ha2,sq_pos_of_pos hB,sq_nonneg (p:ℤ)]
  have hnew : 0<5*B-4*a := by linarith
  have hpnew : ¬ ((p:ℤ) ∣ 5*B-4*a ∧ (p:ℤ) ∣ 5*a-6*B) := by
    rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have hb' : (p:ℤ) ∣ B := ⟨5*u+4*v,by linarith⟩
    have ha' : (p:ℤ) ∣ a := ⟨6*u+5*v,by linarith⟩
    exact prim ⟨hb', (dvd_abs _ _).mp ha'⟩
  exact descend keep sign step p hp (5*B-4*a) (5*a-6*B) hnew (by nlinarith only [norm,ha2])
    hpnew (step B a (sign B Y inv))
termination_by B.toNat
decreasing_by omega

theorem small_pell_with {p : ℕ} (hp : p.Prime) (large : 11<p) (keep : ℤ → ℤ → Prop)
    (sign : ∀ b y, keep b y → keep b |y|)
    (step : ∀ b y, keep b y → keep (5*b-4*y) (5*y-6*b))
    (start : ∀ x y : ℤ, (x^2-6*y^2=(p:ℤ) ∨ x^2-6*y^2= -(p:ℤ)) →
      keep (x^2+6*y^2+4*x*y) (x^2+6*y^2+6*x*y))
    (repr : ∃ x y : ℤ, x^2-6*y^2=(p:ℤ) ∨ x^2-6*y^2=-(p:ℤ)) :
    ∃ b y : ℤ, 0 < y ∧ y < b ∧ b < p ∧ 3*b^2-2*y^2=(p:ℤ)^2 ∧ keep b y := by
  obtain ⟨x,y,h⟩ := repr
  let B := x^2+6*y^2+4*x*y
  let Y := x^2+6*y^2+6*x*y
  have hprime : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (0:ℤ)<p := by exact_mod_cast hp.pos
  have nsq : (x^2-6*y^2)^2=(p:ℤ)^2 := by
    rcases h with h|h
    · rw [h]
    · simp only [h, neg_sq]
  have norm : 3*B^2-2*Y^2=(p:ℤ)^2 := by dsimp [B,Y]; linear_combination nsq
  have hB : 0<B := by
    have hb : 0≤B := by dsimp [B]; nlinarith [sq_nonneg (x+2*y),sq_nonneg y]
    by_contra! hn
    have : B=0 := by omega
    rw [this] at norm
    nlinarith [sq_pos_of_pos hp0,sq_nonneg Y]
  have notboth : ¬ ((p:ℤ) ∣ x ∧ (p:ℤ) ∣ y) := by
    rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    rw [ha,hb] at h
    have bad : (p:ℤ) ∣ 1 := by
      rcases h with h|h
      · refine ⟨a^2-6*b^2,?_⟩
        apply mul_left_cancel₀ hp0.ne'
        nlinarith only [h]
      · refine ⟨-(a^2-6*b^2),?_⟩
        apply mul_left_cancel₀ hp0.ne'
        nlinarith only [h]
    exact hprime.not_dvd_one bad
  have p2 : ¬ (p:ℤ) ∣ 2 := by exact_mod_cast (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p))
  have p6 : ¬ (p:ℤ) ∣ 6 := by exact_mod_cast (Nat.not_dvd_of_pos_of_lt (by decide : 0<6) (by omega : 6<p))
  have hd : (p:ℤ) ∣ x^2-6*y^2 := by rcases h with h|h <;> simp [h]
  have prim : ¬ ((p:ℤ) ∣ B ∧ (p:ℤ) ∣ Y) := by
    rintro ⟨hb,hy⟩
    have eqdiff : Y-B=2*(x*y) := by dsimp [B,Y]; ring
    have prod : (p:ℤ) ∣ 2*(x*y) := eqdiff ▸ dvd_sub hy hb
    rcases hprime.dvd_or_dvd ((hprime.dvd_or_dvd prod).resolve_left p2) with hx|hy'
    · have hxx : (p:ℤ) ∣ x^2 := dvd_pow hx (by decide)
      have hyy : (p:ℤ) ∣ 6*y^2 := by simpa only [sub_sub_cancel] using dvd_sub hxx hd
      exact notboth ⟨hx,hprime.dvd_of_dvd_pow ((hprime.dvd_or_dvd hyy).resolve_left p6)⟩
    · have hyy : (p:ℤ) ∣ 6*y^2 := dvd_mul_of_dvd_right (dvd_pow hy' (by decide)) _
      have hxx : (p:ℤ) ∣ x^2 := by simpa only [sub_add_cancel] using dvd_add hd hyy
      exact notboth ⟨hprime.dvd_of_dvd_pow hxx,hy'⟩
  exact descend keep sign step p hp.pos B Y hB norm prim (start x y h)

theorem small_pell {p : ℕ} (hp : p.Prime) (large : 11<p)
    (repr : ∃ x y : ℤ, x^2-6*y^2=(p:ℤ) ∨ x^2-6*y^2=-(p:ℤ)) :
    ∃ b y : ℤ, 0 < y ∧ y < b ∧ b < p ∧ 3*b^2-2*y^2=(p:ℤ)^2 := by
  obtain ⟨b,y,hy,hb,bp,norm,_⟩ := small_pell_with hp large (fun _ _ => True)
    (by intros; trivial) (by intros; trivial) (by intros; trivial) repr
  exact ⟨b,y,hy,hb,bp,norm⟩

end Pell6

namespace TripleCollisions

theorem exists_sq_six {p : ℕ} (hp : p.Prime) (h : 11 < p)
    (hr : p % 24 = 5 ∨ p % 24 = 19) : ∃ r : ZMod p, r ^ 2 = 6 := by
  have : Fact p.Prime := ⟨hp⟩
  have ns2 : ¬IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)]
    omega
  have ns3 : ¬IsSquare ((3 : ℕ) : ZMod p) := by
    rcases hr with h5 | h19
    · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=p) (q:=3) (by omega) (by decide)]
      rw [← ZMod.natCast_mod p 3, show p % 3 = 2 by omega]
      rintro ⟨r, hr⟩
      fin_cases r <;> revert hr <;> decide
    · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p:=p) (q:=3) (by omega) (by decide) (by omega)]
      rw [← ZMod.natCast_mod p 3, show p % 3 = 1 by omega]
      exact fun non => non ⟨1, by decide⟩
  have l2 : legendreSym p 2 = -1 := (legendreSym.eq_neg_one_iff' p (a:=2)).2 ns2
  have l3 : legendreSym p 3 = -1 := (legendreSym.eq_neg_one_iff' p (a:=3)).2 ns3
  have l6 : legendreSym p 6 = 1 := by
    rw [show (6 : ℤ) = 2*3 by decide, legendreSym.mul, l2, l3]
    decide
  have sq : IsSquare ((6 : ℕ) : ZMod p) := by
    by_contra non
    have lower : legendreSym p 6 = -1 := (legendreSym.eq_neg_one_iff' p (a:=6)).2 non
    rw [l6] at lower
    exact (by decide : (1 : ℤ) ≠ -1) lower
  obtain ⟨r,hr⟩ := sq
  exact ⟨r, by simpa [pow_two] using hr.symm⟩

end TripleCollisions

namespace TripleCollisions

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem six_residue_table : ∀ P B Y : ZMod 36, P.val%2=1 → P.val%3≠0 →
    B.val%3=P.val%3 → 3*B^2-2*Y^2=P^2 →
    B.val%2=1 ∧ (Y.val%18=P.val%18 ∨ (Y.val+P.val)%18=0) := by decide +kernel

theorem six_rows {p : ℕ} (hp : p.Prime) (h : 11 < p) (B Y : ℤ)
    (norm : 3*B^2-2*Y^2=(p:ℤ)^2) (res : B%3=(p:ℤ)%3) :
    let row := fun Z : ℤ =>
      18 ∣ -12*(p:ℤ)+15*B+15*Z ∧ 18 ∣ 5*(p:ℤ)-5*Z ∧ 18 ∣ 9*B+9*Z ∧ 18 ∣ 9*(p:ℤ)-18*B+9*Z
    row Y ∨ row (-Y) := by
  dsimp only
  have h2 : ¬2∣p := fun d => (by omega : p≠2) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d).symm
  have h3 : ¬3∣p := fun d => (by omega : p≠3) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp d).symm
  have n36 : 3*(B:ZMod 36)^2-2*(Y:ZMod 36)^2=(p:ZMod 36)^2 := by
    simpa using congrArg (Int.castRingHom (ZMod 36)) norm
  have bval := ZMod.val_intCast (n:=36) B
  have yval := ZMod.val_intCast (n:=36) Y
  have pv := ZMod.val_natCast (n:=36) p
  obtain ⟨odd,sides⟩ := six_residue_table (p:ZMod 36) (B:ZMod 36) (Y:ZMod 36)
    (by omega) (by omega) (by omega) n36
  have b2 : B%2=1 := by omega
  have sign : Y%18=(p:ℤ)%18 ∨ (-Y)%18=(p:ℤ)%18 := by rcases sides with plus|minus <;> omega
  have p2 : (p:ℤ)%2=1 := by omega
  clear h2 h3 hp h sides bval yval pv odd n36 norm
  rcases sign with plus|minus
  · left; exact ⟨by omega,by omega,by omega,by omega⟩
  · right; exact ⟨by omega,by omega,by omega,by omega⟩

end TripleCollisions

namespace CollisionSixSections

theorem parameters {P B Y : ℚ} (hY : 0 ≤ Y) (hB : Y<B) (hP : B<P)
    (hn : 3*B^2-2*Y^2=P^2) : ∃ k t : ℚ, 0<k ∧ 0<t ∧ t<53/250 ∧
    P=k*(1-6*t^2) ∧ B=k*(1-4*t+6*t^2) ∧ Y=k*(1-6*t+6*t^2) := by
  let L := P+3*B-2*Y
  let t := (B-Y)/L
  have hL : 0<L := by dsimp [L]; linarith
  have ht : 0<t := div_pos (sub_pos.mpr hB) hL
  have he : t*L=B-Y := div_mul_cancel₀ _ hL.ne'
  have half : t<1/2 := by apply (div_lt_iff₀ hL).2; dsimp [L]; linarith
  have eqP : P=L/2*(1-6*t^2) := by
    apply mul_right_cancel₀ hL.ne'
    have h : (t*L)^2=(B-Y)^2 := congrArg (fun z : ℚ => z^2) he
    dsimp [L] at h ⊢
    nlinarith only [h,hn]
  have eqB : B=L/2*(1-4*t+6*t^2) := by dsimp [L] at he eqP ⊢; nlinarith only [he,eqP]
  have eqY : Y=L/2*(1-6*t+6*t^2) := by dsimp [L] at he eqB ⊢; nlinarith only [he,eqB]
  refine ⟨L/2,t,by linarith,ht,?_,eqP,eqB,eqY⟩
  have hy' : 0≤1-6*t+6*t^2 := nonneg_of_mul_nonneg_right (eqY ▸ hY) (by linarith : 0<L/2)
  by_contra! bad
  have le := mul_nonneg (sub_nonneg.mpr bad) (show 0≤6-6*(t+53/250) by linarith)
  nlinarith only [hy',le]

theorem exceptional {p : ℕ} (hp : p.Prime) (large : 11<p) (classes : p%24=5 ∨ p%24=19)
    {B Y : ℤ} {k t : ℚ} (pe : (p:ℚ)=k*(1-6*t^2))
    (be : (B:ℚ)=k*(1-4*t+6*t^2)) (ye : (Y:ℚ)=k*(1-6*t+6*t^2)) :
    t≠1/6 ∧ t≠1/12 ∧ t≠5/24 := by
  have nod (d : ℕ) (h : d=5 ∨ d=23 ∨ d=71) : ¬(d:ℤ)∣(p:ℤ) := by
    intro dv
    have dn : d∣p := by exact_mod_cast dv
    rcases (Nat.dvd_prime hp).mp dn with e|e <;> rcases h with h|h|h <;> omega
  refine ⟨?_,?_,?_⟩
  · intro e
    rw [e] at pe ye; norm_num at pe ye
    have v : (p:ℚ)=5*Y := by linarith only [pe,ye]
    exact nod 5 (by decide) ⟨Y,by exact_mod_cast v⟩
  · intro e
    rw [e] at pe be ye; norm_num at pe be ye
    have v : (p:ℚ)=23*(4*Y-3*B) := by linarith only [pe,be,ye]
    exact nod 23 (by decide) ⟨4*Y-3*B,by exact_mod_cast v⟩
  · intro e
    rw [e] at pe ye; norm_num at pe ye
    have v : (p:ℚ)=71*Y := by linarith only [pe,ye]
    exact nod 71 (by decide) ⟨Y,by exact_mod_cast v⟩

end CollisionSixSections

namespace CollisionSixSections
open OMA.S_mo_315313

private theorem positive_bernstein {a b c t r : ℚ} (hr : 0<r) (ht : 0<t) (hlt : t<r)
    (h0 : 0≤a) (h1 : 0≤2*a+b*r) (h2 : 0≤a+b*r+c*r^2)
    (npos : 0<a ∨ 0<2*a+b*r ∨ 0<a+b*r+c*r^2) : 0<a+b*t+c*t^2 := by
  have l : 0<r-t := by linarith
  have A := mul_nonneg h0 (sq_nonneg (r-t))
  have B := mul_nonneg h1 (mul_pos ht l).le
  have C := mul_nonneg h2 (sq_nonneg t)
  have id : r^2*(a+b*t+c*t^2) = a*(r-t)^2 + (2*a+b*r)*(t*(r-t)) + (a+b*r+c*r^2)*t^2 := by ring
  have pos : 0<r^2*(a+b*t+c*t^2) := by
    rw [id]
    rcases npos with h|h|h
    · linarith [mul_pos h (sq_pos_of_pos l)]
    · linarith [mul_pos h (mul_pos ht l)]
    · linarith [mul_pos h (sq_pos_of_pos ht)]
  exact pos_of_mul_pos_right pos (sq_nonneg r)

private theorem no_quadratic {a b c t : ℚ} (h : ¬IsSquare (b^2-4*a*c)) : a+b*t+c*t^2≠0 := by
  intro e
  apply h
  refine ⟨b+2*c*t,?_⟩
  linear_combination (-4*c)*e

private theorem bounded_scale {k P w : ℚ} (hk : 0<k) (lo : 0<18*P+w) (hi : 0<18*P-w) :
    |k*w/18|<k*P := by
  apply abs_lt.mpr
  constructor <;> nlinarith only [mul_pos hk lo,mul_pos hk hi]

private theorem distinct_scale {k x y d : ℚ} (hk : 0<k) (hd : d≠0) (e : d=x-y) :
    k*x/18≠k*y/18 := by
  intro h
  apply hd
  rw [e,sub_eq_zero]
  exact mul_left_cancel₀ hk.ne' (by linarith only [h])

private theorem bound_1 (t : ℚ) (ht : 0<t) (hi : t<53/250) : 0<(0 + (72)*t + (-108)*t^2) := by
  apply positive_bernstein (r:=53/250) (by norm_num) ht hi <;> norm_num

private theorem bound_2 (t : ℚ) (ht : 0<t) (hi : t<53/250) : 0<(0 + (90)*t + (-216)*t^2) := by
  apply positive_bernstein (r:=53/250) (by norm_num) ht hi <;> norm_num

private theorem bound_3 (t : ℚ) (ht : 0<t) (hi : t<53/250) : 0<(0 + (120)*t + (-300)*t^2) := by
  apply positive_bernstein (r:=53/250) (by norm_num) ht hi <;> norm_num

private theorem bound_4 (t : ℚ) (ht : 0<t) (hi : t<53/250) : 0<(0 + (126)*t + (-324)*t^2) := by
  apply positive_bernstein (r:=53/250) (by norm_num) ht hi <;> norm_num

private theorem bound_5 (t : ℚ) (ht : 0<t) (hi : t<53/250) : 0<(0 + (144)*t + (-324)*t^2) := by
  apply positive_bernstein (r:=53/250) (by norm_num) ht hi <;> norm_num

private theorem bound_6 (t : ℚ) (ht : 0<t) (hi : t<53/250) : 0<(0 + (150)*t + (-360)*t^2) := by
  apply positive_bernstein (r:=53/250) (by norm_num) ht hi <;> norm_num

private theorem bound_7 (t : ℚ) (ht : 0<t) (hi : t<53/250) : 0<(6 + (30)*t + (-36)*t^2) := by
  apply positive_bernstein (r:=53/250) (by norm_num) ht hi <;> norm_num

private theorem bound_8 (t : ℚ) (ht : 0<t) (hi : t<53/250) : 0<(8 + (30)*t + (-108)*t^2) := by
  apply positive_bernstein (r:=53/250) (by norm_num) ht hi <;> norm_num

private theorem bound_9 (t : ℚ) (ht : 0<t) (hi : t<53/250) : 0<(16 + (0)*t + (-36)*t^2) := by
  apply positive_bernstein (r:=53/250) (by norm_num) ht hi <;> norm_num

private theorem bound_10 (t : ℚ) (ht : 0<t) (hi : t<53/250) : 0<(18 + (-30)*t + (-48)*t^2) := by
  apply positive_bernstein (r:=53/250) (by norm_num) ht hi <;> norm_num

private theorem bound_11 (t : ℚ) (ht : 0<t) (hi : t<53/250) : 0<(18 + (-18)*t + (-108)*t^2) := by
  apply positive_bernstein (r:=53/250) (by norm_num) ht hi <;> norm_num

private theorem bound_12 (t : ℚ) (ht : 0<t) (hi : t<53/250) : 0<(18 + (-18)*t + (0)*t^2) := by
  apply positive_bernstein (r:=53/250) (by norm_num) ht hi <;> norm_num

private theorem bound_13 (t : ℚ) (ht : 0<t) (hi : t<53/250) : 0<(18 + (18)*t + (-216)*t^2) := by
  apply positive_bernstein (r:=53/250) (by norm_num) ht hi <;> norm_num

private theorem bound_14 (t : ℚ) (ht : 0<t) (hi : t<53/250) : 0<(18 + (18)*t + (-108)*t^2) := by
  apply positive_bernstein (r:=53/250) (by norm_num) ht hi <;> norm_num

private theorem bound_15 (t : ℚ) (ht : 0<t) (hi : t<53/250) : 0<(18 + (30)*t + (-168)*t^2) := by
  apply positive_bernstein (r:=53/250) (by norm_num) ht hi <;> norm_num

private theorem bound_16 (t : ℚ) (ht : 0<t) (hi : t<53/250) : 0<(20 + (0)*t + (-180)*t^2) := by
  apply positive_bernstein (r:=53/250) (by norm_num) ht hi <;> norm_num

private theorem bound_17 (t : ℚ) (ht : 0<t) (hi : t<53/250) : 0<(28 + (-30)*t + (-108)*t^2) := by
  apply positive_bernstein (r:=53/250) (by norm_num) ht hi <;> norm_num

private theorem bound_18 (t : ℚ) (ht : 0<t) (hi : t<53/250) : 0<(30 + (-30)*t + (-180)*t^2) := by
  apply positive_bernstein (r:=53/250) (by norm_num) ht hi <;> norm_num

private theorem bound_19 (t : ℚ) (ht : 0<t) (hi : t<53/250) : 0<(36 + (-150)*t + (144)*t^2) := by
  apply positive_bernstein (r:=53/250) (by norm_num) ht hi <;> norm_num

private theorem bound_20 (t : ℚ) (ht : 0<t) (hi : t<53/250) : 0<(36 + (-144)*t + (108)*t^2) := by
  apply positive_bernstein (r:=53/250) (by norm_num) ht hi <;> norm_num

private theorem bound_21 (t : ℚ) (ht : 0<t) (hi : t<53/250) : 0<(36 + (-126)*t + (108)*t^2) := by
  apply positive_bernstein (r:=53/250) (by norm_num) ht hi <;> norm_num

private theorem bound_22 (t : ℚ) (ht : 0<t) (hi : t<53/250) : 0<(36 + (-120)*t + (84)*t^2) := by
  apply positive_bernstein (r:=53/250) (by norm_num) ht hi <;> norm_num

private theorem bound_23 (t : ℚ) (ht : 0<t) (hi : t<53/250) : 0<(36 + (-90)*t + (0)*t^2) := by
  apply positive_bernstein (r:=53/250) (by norm_num) ht hi <;> norm_num

private theorem bound_24 (t : ℚ) (ht : 0<t) (hi : t<53/250) : 0<(36 + (-72)*t + (-108)*t^2) := by
  apply positive_bernstein (r:=53/250) (by norm_num) ht hi <;> norm_num

private theorem nonzero_1 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (-36 + (162)*t + (-108)*t^2)≠0 := by
  apply no_quadratic
  norm_num

private theorem nonzero_2 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (-36 + (210)*t + (-300)*t^2)≠0 := by
  intro h
  have e : ((-600)*t+(210)-(30))*((-600)*t+(210)+(30))=0 := by
    linear_combination (-1200)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q6 (by linarith) | exact q12 (by linarith) | exact q24 (by linarith)

private theorem nonzero_3 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (-36 + (270)*t + (-444)*t^2)≠0 := by
  apply no_quadratic
  norm_num

private theorem nonzero_4 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (-22 + (60)*t + (72)*t^2)≠0 := by
  apply no_quadratic
  norm_num

private theorem nonzero_5 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (-18 + (54)*t + (108)*t^2)≠0 := by
  apply no_quadratic
  norm_num

private theorem nonzero_6 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (-18 + (72)*t + (0)*t^2)≠0 := by
  intro h
  first | linarith | exact q6 (by linarith) | exact q12 (by linarith) | exact q24 (by linarith)

private theorem nonzero_7 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (-18 + (90)*t + (-132)*t^2)≠0 := by
  apply no_quadratic
  norm_num

private theorem nonzero_8 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (-18 + (102)*t + (-84)*t^2)≠0 := by
  intro h
  have e : ((-168)*t+(102)-(66))*((-168)*t+(102)+(66))=0 := by
    linear_combination (-336)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q6 (by linarith) | exact q12 (by linarith) | exact q24 (by linarith)

private theorem nonzero_9 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (-18 + (120)*t + (-192)*t^2)≠0 := by
  intro h
  have e : ((-384)*t+(120)-(24))*((-384)*t+(120)+(24))=0 := by
    linear_combination (-768)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q6 (by linarith) | exact q12 (by linarith) | exact q24 (by linarith)

private theorem nonzero_10 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (-18 + (126)*t + (-216)*t^2)≠0 := by
  intro h
  have e : ((-432)*t+(126)-(18))*((-432)*t+(126)+(18))=0 := by
    linear_combination (-864)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q6 (by linarith) | exact q12 (by linarith) | exact q24 (by linarith)

private theorem nonzero_11 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (-16 + (144)*t + (-288)*t^2)≠0 := by
  intro h
  have e : ((-576)*t+(144)-(48))*((-576)*t+(144)+(48))=0 := by
    linear_combination (-1152)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q6 (by linarith) | exact q12 (by linarith) | exact q24 (by linarith)

private theorem nonzero_12 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (-12 + (30)*t + (72)*t^2)≠0 := by
  intro h
  have e : ((144)*t+(30)-(66))*((144)*t+(30)+(66))=0 := by
    linear_combination (288)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q6 (by linarith) | exact q12 (by linarith) | exact q24 (by linarith)

private theorem nonzero_13 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (-8 + (30)*t + (-72)*t^2)≠0 := by
  apply no_quadratic
  norm_num

private theorem nonzero_14 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (0 + (18)*t + (-108)*t^2)≠0 := by
  intro h
  have e : ((-216)*t+(18)-(18))*((-216)*t+(18)+(18))=0 := by
    linear_combination (-432)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q6 (by linarith) | exact q12 (by linarith) | exact q24 (by linarith)

private theorem nonzero_15 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (0 + (18)*t + (0)*t^2)≠0 := by
  intro h
  first | linarith | exact q6 (by linarith) | exact q12 (by linarith) | exact q24 (by linarith)

private theorem nonzero_16 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (0 + (30)*t + (-60)*t^2)≠0 := by
  intro h
  have e : ((-120)*t+(30)-(30))*((-120)*t+(30)+(30))=0 := by
    linear_combination (-240)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q6 (by linarith) | exact q12 (by linarith) | exact q24 (by linarith)

private theorem nonzero_17 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (0 + (48)*t + (-192)*t^2)≠0 := by
  intro h
  have e : ((-384)*t+(48)-(48))*((-384)*t+(48)+(48))=0 := by
    linear_combination (-768)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q6 (by linarith) | exact q12 (by linarith) | exact q24 (by linarith)

private theorem nonzero_18 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (2 + (-18)*t + (-72)*t^2)≠0 := by
  intro h
  have e : ((-144)*t+(-18)-(30))*((-144)*t+(-18)+(30))=0 := by
    linear_combination (-288)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q6 (by linarith) | exact q12 (by linarith) | exact q24 (by linarith)

private theorem nonzero_19 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (2 + (0)*t + (-72)*t^2)≠0 := by
  intro h
  have e : ((-144)*t+(0)-(24))*((-144)*t+(0)+(24))=0 := by
    linear_combination (-288)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q6 (by linarith) | exact q12 (by linarith) | exact q24 (by linarith)

private theorem nonzero_20 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (10 + (-30)*t + (0)*t^2)≠0 := by
  intro h
  first | linarith | exact q6 (by linarith) | exact q12 (by linarith) | exact q24 (by linarith)

private theorem nonzero_21 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (14 + (-30)*t + (-144)*t^2)≠0 := by
  apply no_quadratic
  norm_num

private theorem nonzero_22 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (18 + (-180)*t + (312)*t^2)≠0 := by
  apply no_quadratic
  norm_num

private theorem nonzero_23 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (18 + (-162)*t + (216)*t^2)≠0 := by
  apply no_quadratic
  norm_num

private theorem nonzero_24 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (18 + (-150)*t + (252)*t^2)≠0 := by
  intro h
  have e : ((504)*t+(-150)-(66))*((504)*t+(-150)+(66))=0 := by
    linear_combination (1008)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q6 (by linarith) | exact q12 (by linarith) | exact q24 (by linarith)

private theorem nonzero_25 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (18 + (-144)*t + (216)*t^2)≠0 := by
  intro h
  have e : ((432)*t+(-144)-(72))*((432)*t+(-144)+(72))=0 := by
    linear_combination (864)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q6 (by linarith) | exact q12 (by linarith) | exact q24 (by linarith)

private theorem nonzero_26 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (18 + (-108)*t + (216)*t^2)≠0 := by
  apply no_quadratic
  norm_num

private theorem nonzero_27 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (18 + (-90)*t + (108)*t^2)≠0 := by
  intro h
  have e : ((216)*t+(-90)-(18))*((216)*t+(-90)+(18))=0 := by
    linear_combination (432)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q6 (by linarith) | exact q12 (by linarith) | exact q24 (by linarith)

private theorem nonzero_28 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (20 + (-126)*t + (144)*t^2)≠0 := by
  intro h
  have e : ((288)*t+(-126)-(66))*((288)*t+(-126)+(66))=0 := by
    linear_combination (576)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q6 (by linarith) | exact q12 (by linarith) | exact q24 (by linarith)

private theorem nonzero_29 (t : ℚ) (lo : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    (36 + (-270)*t + (432)*t^2)≠0 := by
  apply no_quadratic
  norm_num

private theorem geometry_1 (k t : ℚ) (hk : 0<k) (ht : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    let P := k*(1 + (0)*t + (-6)*t^2)
    let a := k*(-18 + (120)*t + (-192)*t^2)/18
    let b := k*(18 + (-150)*t + (252)*t^2)/18
    let c := k*(0 + (30)*t + (-60)*t^2)/18
    let u := k*(-18 + (72)*t + (0)*t^2)/18
    let v := k*(18 + (-90)*t + (108)*t^2)/18
    let w := k*(0 + (18)*t + (-108)*t^2)/18
    (|a|<P ∧ |b|<P ∧ |c|<P ∧ |u|<P ∧ |v|<P ∧ |w|<P) ∧
    (a≠0 ∧ b≠0 ∧ c≠0 ∧ u≠0 ∧ v≠0 ∧ w≠0) ∧
    (a≠b ∧ a≠c ∧ b≠c ∧ u≠v ∧ u≠w ∧ v≠w) ∧
    (a≠u ∧ a≠v ∧ a≠w) ∧
    a*b*c*(P^2+u*v+v*w+u*w)=u*v*w*(P^2+a*b+b*c+a*c) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · apply bounded_scale hk
      · calc
          0 < (0 + (120)*t + (-300)*t^2) := bound_3 t ht hi
          _ = _ := by ring
      · calc
          0 < (36 + (-120)*t + (84)*t^2) := bound_22 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (36 + (-150)*t + (144)*t^2) := bound_19 t ht hi
          _ = _ := by ring
      · calc
          0 < (0 + (150)*t + (-360)*t^2) := bound_6 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (18 + (30)*t + (-168)*t^2) := bound_15 t ht hi
          _ = _ := by ring
      · calc
          0 < (18 + (-30)*t + (-48)*t^2) := bound_10 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (0 + (72)*t + (-108)*t^2) := bound_1 t ht hi
          _ = _ := by ring
      · calc
          0 < (36 + (-72)*t + (-108)*t^2) := bound_24 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (36 + (-90)*t + (0)*t^2) := bound_23 t ht hi
          _ = _ := by ring
      · calc
          0 < (0 + (90)*t + (-216)*t^2) := bound_2 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (18 + (18)*t + (-216)*t^2) := bound_13 t ht hi
          _ = _ := by ring
      · calc
          0 < (18 + (-18)*t + (0)*t^2) := bound_12 t ht hi
          _ = _ := by ring
  · exact ⟨div_ne_zero (mul_ne_zero hk.ne' (nonzero_9 t ht hi q6 q12 q24)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_24 t ht hi q6 q12 q24)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_16 t ht hi q6 q12 q24)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_6 t ht hi q6 q12 q24)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_27 t ht hi q6 q12 q24)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_14 t ht hi q6 q12 q24)) (by norm_num)⟩
  · exact ⟨distinct_scale hk (nonzero_3 t ht hi q6 q12 q24) (by ring),
      distinct_scale hk (nonzero_7 t ht hi q6 q12 q24) (by ring),
      distinct_scale hk (nonzero_22 t ht hi q6 q12 q24) (by ring),
      distinct_scale hk (nonzero_1 t ht hi q6 q12 q24) (by ring),
      distinct_scale hk (nonzero_5 t ht hi q6 q12 q24) (by ring),
      distinct_scale hk (nonzero_26 t ht hi q6 q12 q24) (by ring)⟩
  · exact ⟨distinct_scale hk (nonzero_17 t ht hi q6 q12 q24) (by ring),
      distinct_scale hk (nonzero_2 t ht hi q6 q12 q24) (by ring),
      distinct_scale hk (nonzero_8 t ht hi q6 q12 q24) (by ring)⟩
  · ring

theorem lift_1 {p : ℕ} (hp : p.Prime) {B Y : ℤ} {k t : ℚ}
    (hk : 0<k) (ht : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24)
    (pEq : (p:ℚ)=k*(1-6*t^2)) (bEq : (B:ℚ)=k*(1-4*t+6*t^2)) (yEq : (Y:ℚ)=k*(1-6*t+6*t^2))
    (db : (18:ℤ)∣(-12*(p:ℤ)+15*(B:ℤ)+15*(Y:ℤ)))
    (dc : (18:ℤ)∣(5*(p:ℤ)-5*(Y:ℤ)))
    (dv : (18:ℤ)∣(9*(B:ℤ)+9*(Y:ℤ)))
    (dw : (18:ℤ)∣(9*(p:ℤ)-18*(B:ℤ)+9*(Y:ℤ)))
    : ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  let a : ℚ := k*(-18 + (120)*t + (-192)*t^2)/18
  let b : ℚ := k*(18 + (-150)*t + (252)*t^2)/18
  let c : ℚ := k*(0 + (30)*t + (-60)*t^2)/18
  let u : ℚ := k*(-18 + (72)*t + (0)*t^2)/18
  let v : ℚ := k*(18 + (-90)*t + (108)*t^2)/18
  let w : ℚ := k*(0 + (18)*t + (-108)*t^2)/18
  have ib : ∃ z : ℤ, (z:ℚ)=b := by
    obtain ⟨z,hz⟩ := db
    have h : -12*(p:ℚ)+15*(B:ℚ)+15*(Y:ℚ)=18*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [b]; linarith only [h]⟩
  have ic : ∃ z : ℤ, (z:ℚ)=c := by
    obtain ⟨z,hz⟩ := dc
    have h : 5*(p:ℚ)-5*(Y:ℚ)=18*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,yEq] at h
    exact ⟨z,by dsimp [c]; linarith only [h]⟩
  have iv : ∃ z : ℤ, (z:ℚ)=v := by
    obtain ⟨z,hz⟩ := dv
    have h : 9*(B:ℚ)+9*(Y:ℚ)=18*(z:ℚ) := by exact_mod_cast hz
    simp only [bEq,yEq] at h
    exact ⟨z,by dsimp [v]; linarith only [h]⟩
  have iw : ∃ z : ℤ, (z:ℚ)=w := by
    obtain ⟨z,hz⟩ := dw
    have h : 9*(p:ℚ)-18*(B:ℚ)+9*(Y:ℚ)=18*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [w]; linarith only [h]⟩
  apply CollisionTwoSections.make_row hp (a:=a) (u:=u) ib ic iv iw (by dsimp [a,b,c]; ring) (by dsimp [u,v,w]; ring)
  rw [pEq,show 1-6*t^2=1+0*t+(-6)*t^2 by ring]
  exact geometry_1 k t hk ht hi q6 q12 q24

private theorem geometry_2 (k t : ℚ) (hk : 0<k) (ht : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24) :
    let P := k*(1 + (0)*t + (-6)*t^2)
    let a := k*(2 + (0)*t + (-72)*t^2)/18
    let b := k*(-12 + (30)*t + (72)*t^2)/18
    let c := k*(10 + (-30)*t + (0)*t^2)/18
    let u := k*(18 + (-144)*t + (216)*t^2)/18
    let v := k*(0 + (18)*t + (0)*t^2)/18
    let w := k*(-18 + (126)*t + (-216)*t^2)/18
    (|a|<P ∧ |b|<P ∧ |c|<P ∧ |u|<P ∧ |v|<P ∧ |w|<P) ∧
    (a≠0 ∧ b≠0 ∧ c≠0 ∧ u≠0 ∧ v≠0 ∧ w≠0) ∧
    (a≠b ∧ a≠c ∧ b≠c ∧ u≠v ∧ u≠w ∧ v≠w) ∧
    (a≠u ∧ a≠v ∧ a≠w) ∧
    a*b*c*(P^2+u*v+v*w+u*w)=u*v*w*(P^2+a*b+b*c+a*c) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · apply bounded_scale hk
      · calc
          0 < (20 + (0)*t + (-180)*t^2) := bound_16 t ht hi
          _ = _ := by ring
      · calc
          0 < (16 + (0)*t + (-36)*t^2) := bound_9 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (6 + (30)*t + (-36)*t^2) := bound_7 t ht hi
          _ = _ := by ring
      · calc
          0 < (30 + (-30)*t + (-180)*t^2) := bound_18 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (28 + (-30)*t + (-108)*t^2) := bound_17 t ht hi
          _ = _ := by ring
      · calc
          0 < (8 + (30)*t + (-108)*t^2) := bound_8 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (36 + (-144)*t + (108)*t^2) := bound_20 t ht hi
          _ = _ := by ring
      · calc
          0 < (0 + (144)*t + (-324)*t^2) := bound_5 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (18 + (18)*t + (-108)*t^2) := bound_14 t ht hi
          _ = _ := by ring
      · calc
          0 < (18 + (-18)*t + (-108)*t^2) := bound_11 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (0 + (126)*t + (-324)*t^2) := bound_4 t ht hi
          _ = _ := by ring
      · calc
          0 < (36 + (-126)*t + (108)*t^2) := bound_21 t ht hi
          _ = _ := by ring
  · exact ⟨div_ne_zero (mul_ne_zero hk.ne' (nonzero_19 t ht hi q6 q12 q24)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_12 t ht hi q6 q12 q24)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_20 t ht hi q6 q12 q24)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_25 t ht hi q6 q12 q24)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_15 t ht hi q6 q12 q24)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_10 t ht hi q6 q12 q24)) (by norm_num)⟩
  · exact ⟨distinct_scale hk (nonzero_21 t ht hi q6 q12 q24) (by ring),
      distinct_scale hk (nonzero_13 t ht hi q6 q12 q24) (by ring),
      distinct_scale hk (nonzero_4 t ht hi q6 q12 q24) (by ring),
      distinct_scale hk (nonzero_23 t ht hi q6 q12 q24) (by ring),
      distinct_scale hk (nonzero_29 t ht hi q6 q12 q24) (by ring),
      distinct_scale hk (nonzero_26 t ht hi q6 q12 q24) (by ring)⟩
  · exact ⟨distinct_scale hk (nonzero_11 t ht hi q6 q12 q24) (by ring),
      distinct_scale hk (nonzero_18 t ht hi q6 q12 q24) (by ring),
      distinct_scale hk (nonzero_28 t ht hi q6 q12 q24) (by ring)⟩
  · ring

theorem lift_2 {p : ℕ} (hp : p.Prime) {B Y : ℤ} {k t : ℚ}
    (hk : 0<k) (ht : 0<t) (hi : t<53/250) (q6 : t≠1/6) (q12 : t≠1/12) (q24 : t≠5/24)
    (pEq : (p:ℚ)=k*(1-6*t^2)) (bEq : (B:ℚ)=k*(1-4*t+6*t^2)) (yEq : (Y:ℚ)=k*(1-6*t+6*t^2))
    (db : (18:ℤ)∣(-12*(p:ℤ)+15*(B:ℤ)-15*(Y:ℤ)))
    (dc : (18:ℤ)∣(5*(p:ℤ)+5*(Y:ℤ)))
    (dv : (18:ℤ)∣(9*(B:ℤ)-9*(Y:ℤ)))
    (dw : (18:ℤ)∣(9*(p:ℤ)-18*(B:ℤ)-9*(Y:ℤ)))
    : ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  let a : ℚ := k*(2 + (0)*t + (-72)*t^2)/18
  let b : ℚ := k*(-12 + (30)*t + (72)*t^2)/18
  let c : ℚ := k*(10 + (-30)*t + (0)*t^2)/18
  let u : ℚ := k*(18 + (-144)*t + (216)*t^2)/18
  let v : ℚ := k*(0 + (18)*t + (0)*t^2)/18
  let w : ℚ := k*(-18 + (126)*t + (-216)*t^2)/18
  have ib : ∃ z : ℤ, (z:ℚ)=b := by
    obtain ⟨z,hz⟩ := db
    have h : -12*(p:ℚ)+15*(B:ℚ)-15*(Y:ℚ)=18*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [b]; linarith only [h]⟩
  have ic : ∃ z : ℤ, (z:ℚ)=c := by
    obtain ⟨z,hz⟩ := dc
    have h : 5*(p:ℚ)+5*(Y:ℚ)=18*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,yEq] at h
    exact ⟨z,by dsimp [c]; linarith only [h]⟩
  have iv : ∃ z : ℤ, (z:ℚ)=v := by
    obtain ⟨z,hz⟩ := dv
    have h : 9*(B:ℚ)-9*(Y:ℚ)=18*(z:ℚ) := by exact_mod_cast hz
    simp only [bEq,yEq] at h
    exact ⟨z,by dsimp [v]; linarith only [h]⟩
  have iw : ∃ z : ℤ, (z:ℚ)=w := by
    obtain ⟨z,hz⟩ := dw
    have h : 9*(p:ℚ)-18*(B:ℚ)-9*(Y:ℚ)=18*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [w]; linarith only [h]⟩
  apply CollisionTwoSections.make_row hp (a:=a) (u:=u) ib ic iv iw (by dsimp [a,b,c]; ring) (by dsimp [u,v,w]; ring)
  rw [pEq,show 1-6*t^2=1+0*t+(-6)*t^2 by ring]
  exact geometry_2 k t hk ht hi q6 q12 q24

end CollisionSixSections

namespace CollisionSixSections
open OMA.S_mo_315313

theorem of_same_residue {p : ℕ} (hp : p.Prime) (large : 11<p) (cls : p%24=5 ∨ p%24=19)
    {B Y : ℤ} (y0 : 0<Y) (yb : Y<B) (bp : B<p) (norm : 3*B^2-2*Y^2=(p:ℤ)^2)
    (res : B%3=(p:ℤ)%3) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  obtain ⟨k,t,hk,ht,hi,pe,be,ye⟩ := parameters (P:=(p:ℚ)) (B:=(B:ℚ)) (Y:=(Y:ℚ))
    (by exact_mod_cast y0.le) (by exact_mod_cast yb) (by exact_mod_cast bp) (by exact_mod_cast norm)
  obtain ⟨q6,q12,q24⟩ := exceptional hp large cls pe be ye
  rcases TripleCollisions.six_rows hp large B Y norm res with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
  · exact lift_1 hp hk ht hi q6 q12 q24 pe be ye a b c d
  · apply lift_2 hp hk ht hi q6 q12 q24 pe be ye
    · simpa only [mul_neg,← sub_eq_add_neg] using a
    · simpa only [mul_neg,sub_neg_eq_add] using b
    · simpa only [mul_neg,← sub_eq_add_neg] using c
    · simpa only [mul_neg,← sub_eq_add_neg] using d

theorem last_case {p : ℕ} (hp : p.Prime) (large : 11<p) (cls : p%24=5 ∨ p%24=19)
    (opposite : ∀ B Y : ℤ, 0<Y → Y<B → B<p → 3*B^2-2*Y^2=(p:ℤ)^2 → B%3=(-(p:ℤ))%3 →
      ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  obtain ⟨B,Y,y0,yb,bp,norm⟩ := Pell6.small_pell hp large
    (Norm6.represent hp large (TripleCollisions.exists_sq_six hp large cls))
  by_cases divisible : 3∣B
  · exact CollisionSix.of_certificate hp large y0 yb bp norm divisible
  by_cases same : B%3=(p:ℤ)%3
  · exact of_same_residue hp large cls y0 yb bp norm same
  apply opposite B Y y0 yb bp norm
  have nd : ¬(3:ℕ)∣p := fun d => by rcases (Nat.dvd_prime hp).mp d with h|h <;> omega
  omega

end CollisionSixSections

namespace DivisorCollision
open OMA.S_mo_315313

/-- Clearing the denominator of the centered rational function gives a product
of three integer factors with a linear relation between them. -/
theorem factor_iff (P a x y : ℤ) :
    (3*x+a)*(3*y+a)*(3*(x+y)-a)=a*(3*P-a)*(3*P+a) ↔
    3*x*y*(x+y)=a*(P^2-x^2-x*y-y^2) := by
  constructor <;> intro h <;> linarith only [show
    (3*x+a)*(3*y+a)*(3*(x+y)-a)-a*(3*P-a)*(3*P+a) =
    9*(3*x*y*(x+y)-a*(P^2-x^2-x*y-y^2)) by ring, h]

private theorem canonical {p : ℕ} (hp : p.Prime) {a d : ℤ} (a0 : 0<a)
    (d0 : 0<d) (pad : (p:ℤ)=a+2*d) (different : a≠d) :
    ∃ t : ℕ × ℕ × ℕ, Admissible p t ∧
      (t.2.1=((p:ℤ)+a).toNat ∨ t.2.1=((p:ℤ)+d).toNat) ∧ f p t=3/(3*(p:ℚ)-(a:ℚ)) := by
  have second : 3*a*d*(a+d)=a*((p:ℤ)^2-a^2-a*d-d^2) := by rw [pad]; ring
  rcases lt_or_gt_of_ne different with less|more
  · exact ⟨_,CollisionWitness.valid hp a0 less (by omega),Or.inl rfl,
      CollisionWitness.value a0 d0 (by omega) (by omega) second⟩
  · exact ⟨_,CollisionWitness.valid hp d0 more (by omega),Or.inr rfl,
      CollisionWitness.value d0 a0 (by omega) (by omega)
        (by simpa only [mul_comm,mul_left_comm,mul_assoc,add_comm,add_left_comm,add_assoc,
          sub_sub] using second)⟩

/-- A second factorization of a(3p-a)(3p+a) gives two original admissible
triples with the same value. The smaller positive offset distinguishes them. -/
theorem of_factors {p : ℕ} (hp : p.Prime) (large : 3<p) {a d x y : ℤ}
    (a0 : 0<a) (d0 : 0<d) (pad : (p:ℤ)=a+2*d) (x0 : 0<x)
    (xy : x<y) (small : x+y<p) (xa : x≠a) (xd : x≠d)
    (h : (3*x+a)*(3*y+a)*(3*(x+y)-a)=a*(3*(p:ℤ)-a)*(3*(p:ℤ)+a)) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  have hdiff : a≠d := by
    intro e
    have div : (3:ℤ)∣(p:ℤ) := ⟨d,by omega⟩
    have dv : 3∣p := by exact_mod_cast div
    rcases (Nat.dvd_prime hp).mp dv with eq|eq <;> omega
  obtain ⟨t,ht,which,val⟩ := canonical hp a0 d0 pad hdiff
  refine ⟨_,t,CollisionWitness.valid hp x0 xy small,ht,?_,
    (CollisionWitness.value x0 (by omega) small (by omega) ((factor_iff _ _ _ _).mp h)).trans val.symm⟩
  intro same
  have slot := congrArg (fun v : ℕ × ℕ × ℕ => v.2.1) same
  change ((p:ℤ)+x).toNat=t.2.1 at slot
  rcases which with w|w <;> omega

end DivisorCollision

namespace FactorEight
open OMA.S_mo_315313

/-- A linear coincidence on a primitive norm solution forces the prime to
divide a determinant depending only on the two coefficients. -/
private theorem determinant {p : ℕ} (hp : p.Prime) {B Z : ℤ} (blo : 0<B) (bhi : B<p)
    (norm : 3*B^2-2*Z^2=(p:ℤ)^2) (k l m : ℤ)
    (line : k*p+l*B+m*Z=0) : (p:ℤ) ∣ 2*l^2-3*m^2 := by
  have : Fact p.Prime := ⟨hp⟩
  have bn : (B : ZMod p)≠0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    exact (not_le_of_gt bhi) (Int.le_of_dvd blo h)
  have n : (3:ZMod p)*(B:ZMod p)^2-2*(Z:ZMod p)^2=0 := by
    have z := congrArg (fun t : ℤ => (t : ZMod p)) norm
    simpa using z
  have e : (l:ZMod p)*B+(m:ZMod p)*Z=0 := by
    have z := congrArg (fun t : ℤ => (t : ZMod p)) line
    simpa using z
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  apply (mul_eq_zero.mp (show ((2:ZMod p)*(l:ZMod p)^2-3*(m:ZMod p)^2)*(B:ZMod p)^2=0 from
    by linear_combination 2*((l:ZMod p)*B-(m:ZMod p)*Z)*e-(m:ZMod p)^2*n)).resolve_right
  exact pow_ne_zero _ bn

private theorem common {p : ℕ} (hp : p.Prime) (large : 11<p) : ¬(p:ℤ) ∣ 750 := by
  have small (n : ℕ) (lo : 0<n) (hi : n<p) : ¬p∣n := Nat.not_dvd_of_pos_of_lt lo hi
  have h2 := small 2 (by decide) (by omega)
  have h3 := small 3 (by decide) (by omega)
  have h5 := small 5 (by decide) (by omega)
  have no : ¬p∣(2*3*5*5*5) := by
    intro h
    have d150 := (hp.dvd_mul.mp h).resolve_right h5
    have d30 := (hp.dvd_mul.mp d150).resolve_right h5
    have d6 := (hp.dvd_mul.mp d30).resolve_right h5
    exact (hp.dvd_mul.mp d6).elim h2 h3
  exact_mod_cast no

/-- The factor ratio 8/5 supplies different triples of the original problem
for every prime with the indicated signed reduced norm solution. -/
theorem of_norm {p : ℕ} (hp : p.Prime) (large : 11<p) {B Z : ℤ}
    (blo : 0<B) (bhi : B<p) (zlo : -B<Z) (zhi : Z<B)
    (norm : 3*B^2-2*Z^2=(p:ℤ)^2)
    (rb : (B-(p:ℤ))%8=0) (rt : (B+(p:ℤ))%3=0) (rz : (Z-5*(p:ℤ))%12=0)
    (cut : 5*B-10*Z<11*(p:ℤ)) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  let a := (2*(p:ℤ)+10*B-20*Z)/24
  let d := (11*(p:ℤ)-5*B+10*Z)/24
  let x := (-9*(p:ℤ)+21*B-12*Z)/24
  let v := (18*(p:ℤ)-6*B+12*Z)/24
  have ha : 24*a=2*(p:ℤ)+10*B-20*Z := by dsimp [a]; omega
  have hd : 24*d=11*(p:ℤ)-5*B+10*Z := by dsimp [d]; omega
  have hx : 24*x= -9*(p:ℤ)+21*B-12*Z := by dsimp [x]; omega
  have hv : 24*v=18*(p:ℤ)-6*B+12*Z := by dsimp [v]; omega
  have regular (k l m : ℤ) (div : 2*l^2-3*m^2 ∣ 750) : k*p+l*B+m*Z≠0 :=
    fun h => common hp large (dvd_trans (determinant hp blo bhi norm k l m h) div)
  have e1 := regular 1 5 (-10) (by decide)
  have e2 := regular (-3) 5 (-10) (by decide)
  have e3 := regular 5 5 (-10) (by decide)
  have e4 := regular (-3) 7 (-4) (by decide)
  have e5 := regular (-9) 9 (-8) (by decide)
  have e6 := regular (-2) 5 5 (by decide)
  have e7 := regular 2 13 (-11) (by decide)
  have inequalities :
      (-(p:ℤ)< -(a+d) ∧ -(a+d)<p ∧ -(p:ℤ)<a ∧ a<p ∧ 0<d ∧ d<p ∧
       -(p:ℤ)< -(x+v) ∧ -(x+v)<0 ∧ -(p:ℤ)<x ∧ x<p ∧ 0<v ∧ v<p) := by
    omega
  have distinct : -(a+d)≠0 ∧ a≠0 ∧ -(a+d)≠a ∧ -(a+d)≠d ∧ a≠d ∧ x≠0 ∧
      -(x+v)≠x ∧ -(x+v)≠v ∧ x≠v ∧ -(a+d)≠ -(x+v) ∧ -(a+d)≠x ∧ -(a+d)≠v := by
    omega
  have hq : (a:ℚ)+2*d=p := by exact_mod_cast (show a+2*d=p by omega)
  have level : 3*(x:ℚ)*v*(x+v)=(a:ℚ)*((p:ℚ)^2-x^2-x*v-v^2) := by
    have A : (a:ℚ)=(2*(p:ℚ)+10*B-20*Z)/24 := by
      have z := congrArg (fun t : ℤ => (t:ℚ)) ha
      push_cast at z
      linarith only [z]
    have X : (x:ℚ)=(-9*(p:ℚ)+21*B-12*Z)/24 := by
      have z := congrArg (fun t : ℤ => (t:ℚ)) hx
      push_cast at z
      linarith only [z]
    have V : (v:ℚ)=(18*(p:ℚ)-6*B+12*Z)/24 := by
      have z := congrArg (fun t : ℤ => (t:ℚ)) hv
      push_cast at z
      linarith only [z]
    have n : 3*(B:ℚ)^2-2*(Z:ℚ)^2=(p:ℚ)^2 := by exact_mod_cast norm
    rw [A,X,V]
    linear_combination ((5040*(p:ℚ)-720*B+1440*Z)/13824)*n
  obtain ⟨lb1,ub1,lb2,ub2,lb3,ub3,lb4,ub4,lb5,ub5,lb6,ub6⟩ := inequalities
  obtain ⟨n1,n2,q12,q13,q23,n5,q45,q46,q56,q14,q15,q16⟩ := distinct
  apply CollisionTwoSections.make_row hp (a:= -((a:ℚ)+d)) (b:=(a:ℚ)) (c:=(d:ℚ))
    (u:= -((x:ℚ)+v)) (v:=(x:ℚ)) (w:=(v:ℚ)) ⟨a,rfl⟩ ⟨d,rfl⟩ ⟨x,rfl⟩ ⟨v,rfl⟩ (by ring) (by ring)
  refine ⟨?_,?_,?_,?_,?_⟩
  · repeat' apply And.intro
    all_goals apply abs_lt.mpr
    all_goals constructor <;> exact_mod_cast (by omega : _)
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact_mod_cast n1
    · exact_mod_cast n2
    · exact_mod_cast lb3.ne'
    · exact_mod_cast ub4.ne
    · exact_mod_cast n5
    · exact_mod_cast lb6.ne'
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact_mod_cast q12
    · exact_mod_cast q13
    · exact_mod_cast q23
    · exact_mod_cast q45
    · exact_mod_cast q46
    · exact_mod_cast q56
  · refine ⟨?_,?_,?_⟩
    · exact_mod_cast q14
    · exact_mod_cast q15
    · exact_mod_cast q16
  · have D : (d:ℚ)=((p:ℚ)-a)/2 := by linarith only [hq]
    rw [D]
    linear_combination (((p:ℚ)^2-(a:ℚ)^2)/4)*level

end FactorEight

namespace PellNineteen

private theorem finite_seed : ∀ x y : ZMod 24, (x^2-6*y^2=19 ∨ x^2-6*y^2= -19) →
    3*(x^2+6*y^2+4*x*y-19)=0 ∧ 2*(x^2+6*y^2+6*x*y-1)=0 := by
  decide +kernel

private theorem seed {p : ℕ} (cls : p%24=19) (x y : ℤ)
    (repr : x^2-6*y^2=(p:ℤ) ∨ x^2-6*y^2= -(p:ℤ)) :
    (x^2+6*y^2+4*x*y-(p:ℤ))%8=0 ∧
    ((x^2+6*y^2+6*x*y-1)%12=0 ∨ (x^2+6*y^2+6*x*y+1)%12=0) := by
  have pp : (p:ZMod 24)=19 := by rw [← ZMod.natCast_mod p 24,cls]; rfl
  have reduced : (x:ZMod 24)^2-6*(y:ZMod 24)^2=19 ∨ (x:ZMod 24)^2-6*(y:ZMod 24)^2= -19 := by
    rcases repr with e|e
    · left
      have f:=congrArg (fun z : ℤ => (z : ZMod 24)) e
      simpa only [Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,pp] using f
    · right
      have f:=congrArg (fun z : ℤ => (z : ZMod 24)) e
      simpa only [Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.cast_neg,Int.cast_natCast,pp] using f
  obtain ⟨a,b⟩ := finite_seed x y reduced
  have hB : (24:ℤ) ∣ 3*(x^2+6*y^2+4*x*y-19) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mp (by push_cast; exact a)
  have hY : (24:ℤ) ∣ 2*(x^2+6*y^2+6*x*y-1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mp (by push_cast; exact b)
  exact ⟨by omega, Or.inl (by omega)⟩

/-- Reduction through the real quadratic unit preserves the two congruences,
up to the sign of the second coordinate. -/
theorem reduced {p : ℕ} (hp : p.Prime) (large : 11<p) (cls : p%24=19) :
    ∃ B Y : ℤ, 0<Y ∧ Y<B ∧ B<p ∧ 3*B^2-2*Y^2=(p:ℤ)^2 ∧
      (B-(p:ℤ))%8=0 ∧ ((Y-5*(p:ℤ))%12=0 ∨ (-Y-5*(p:ℤ))%12=0) := by
  let keep (b y : ℤ) := (b-(p:ℤ))%8=0 ∧ ((y-1)%12=0 ∨ (y+1)%12=0)
  have sign (b y : ℤ) (inv : keep b y) : keep b |y| := by
    dsimp only [keep] at *
    rcases abs_choice y with h|h <;> rw [h] <;> omega
  have step (b y : ℤ) (inv : keep b y) : keep (5*b-4*y) (5*y-6*b) := by
    dsimp only [keep] at *
    omega
  obtain ⟨B,Y,hy,hb,bp,norm,inv⟩ := Pell6.small_pell_with hp large keep sign step (seed cls)
    (Norm6.represent hp large (TripleCollisions.exists_sq_six hp large (Or.inr cls)))
  dsimp only [keep] at inv
  exact ⟨B,Y,hy,hb,bp,norm,inv.1,by omega⟩

end PellNineteen

namespace FactorEight
open OMA.S_mo_315313

/-- In residue class 19, failure of the original conjecture forces a
particular sign, residue and size in the reduced real quadratic coordinates. -/
theorem nineteen_case {p : ℕ} (hp : p.Prime) (large : 11<p) (cls : p%24=19) :
    (∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t) ∨
    ∃ B Y : ℤ, 0<Y ∧ Y<B ∧ B<p ∧ 3*B^2-2*Y^2=(p:ℤ)^2 ∧
      (B+(p:ℤ))%3=0 ∧ (B-(p:ℤ))%8=0 ∧ (-Y-5*(p:ℤ))%12=0 ∧ 11*(p:ℤ)≤5*B+10*Y := by
  obtain ⟨B,Y,hy,hb,bp,norm,rb,sign⟩ := PellNineteen.reduced hp large cls
  by_cases zero : 3∣B
  · exact Or.inl (CollisionSix.of_certificate hp large hy hb bp norm zero)
  by_cases same : B%3=(p:ℤ)%3
  · exact Or.inl (CollisionSixSections.of_same_residue hp large (Or.inr cls) hy hb bp norm same)
  have pm : (p:ℤ)%3=1 := by omega
  have bm : B%3=2 := by omega
  have opposite : (B+(p:ℤ))%3=0 := by rw [Int.add_emod,bm,pm]; decide
  rcases sign with pos|neg
  · exact Or.inl (of_norm hp large (by omega) bp (by omega) hb norm rb opposite pos (by omega))
  by_cases cut : 5*B+10*Y<11*(p:ℤ)
  · apply Or.inl
    apply of_norm hp large (B:=B) (Z:= -Y) (by omega) bp (by omega) (by omega)
      (by simpa only [neg_sq] using norm) rb opposite neg (by omega)
  exact Or.inr ⟨B,Y,hy,hb,bp,norm,opposite,rb,neg,by omega⟩

end FactorEight

namespace FactorEight
open OMA.S_mo_315313

private theorem square_factors {s t q : ℕ} (cop : s.Coprime t) (prod : s*t=q^2) :
    ∃ z x : ℕ, s=z^2 ∧ t=x^2 := by
  have h₁ : IsUnit (gcd s t) := by
    change IsUnit (s.gcd t)
    rw [cop.gcd_eq_one]
    exact isUnit_one
  have h₂ : IsUnit (gcd t s) := by simpa only [gcd_comm] using h₁
  obtain ⟨z,hz⟩ := exists_eq_pow_of_mul_eq_pow h₁ prod
  obtain ⟨x,hx⟩ := exists_eq_pow_of_mul_eq_pow h₂ (show t*s=q^2 by rwa [mul_comm])
  exact ⟨z,x,hz,hx⟩

/-- A counterexample in class 19 has a primitive norm representation in a
small sector. The exact angular condition is x² - 20xz + 39z² ≥ 0. -/
theorem residual_norm {p : ℕ} (hp : p.Prime) (large : 11<p) (cls : p%24=19) :
    (∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t) ∨
    ∃ x z : ℤ, 0<z ∧ 17*z<x ∧ (x+z)%6=0 ∧
      (p:ℤ)=x^2-6*z^2 ∧ 20*x*z≤x^2+39*z^2 := by
  rcases nineteen_case hp large cls with solved|⟨B,Y,hy,yb,bp,norm,r3,r8,ry,cut⟩
  · exact Or.inl solved
  let s := (3*B-(p:ℤ)-2*Y)/12
  let q := (B-Y)/2
  have h12 : 12*s=3*B-(p:ℤ)-2*Y := by dsimp [s]; omega
  have h2 : 2*q=B-Y := by dsimp [q]; omega
  have wpos : 0<(p:ℤ)+6*s := by omega
  have qpos : 0<q := by omega
  have eqn : s*((p:ℤ)+6*s)=q^2 := by
    apply mul_left_cancel₀ (by decide : (24:ℤ)≠0)
    linear_combination (12*s+3*B+(p:ℤ)-2*Y)*h12 - 6*(2*q+B-Y)*h2 + norm
  have spos : 0<s := pos_of_mul_pos_left (eqn ▸ sq_pos_of_pos qpos) wpos.le
  have less : s<(p:ℤ) := by omega
  have ps : Nat.Coprime s.toNat p := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  have cop := (Nat.coprime_add_mul_right_right s.toNat p 6).mpr ps
  have identity : s.toNat*(p+6*s.toNat)=q.toNat^2 := by
    zify
    simpa only [Int.toNat_of_nonneg spos.le,Int.toNat_of_nonneg qpos.le] using eqn
  obtain ⟨zn,xn,zz,xx⟩ := square_factors cop identity
  let z : ℤ := zn
  let x : ℤ := xn
  have hz : s=z^2 := by
    have e := congrArg (fun k : ℕ => (k:ℤ)) zz
    simpa [z,Int.toNat_of_nonneg spos.le] using e
  have hx : (p:ℤ)+6*s=x^2 := by
    have e := congrArg (fun k : ℕ => (k:ℤ)) xx
    simpa [x,Int.toNat_of_nonneg spos.le] using e
  have z0 : 0<z := by
    have : 0≤z := Int.natCast_nonneg _
    nlinarith only [this,spos,hz]
  have x0 : 0<x := by
    have : 0≤x := Int.natCast_nonneg _
    nlinarith only [this,wpos,hx]
  have qxz : q=x*z := by
    have eq : (q-x*z)*(q+x*z)=0 := by rw [mul_comm s] at eqn; rw [hx,hz] at eqn; nlinarith only [eqn]
    rcases mul_eq_zero.mp eq with h|h
    · linarith only [h]
    · nlinarith only [h,qpos,mul_pos x0 z0]
  have P : (p:ℤ)=x^2-6*z^2 := by linarith only [hz,hx]
  have E : B=x^2-4*x*z+6*z^2 := by linarith only [h12,h2,qxz,hz,hx]
  have H : Y=x^2-6*x*z+6*z^2 := by linarith only [h12,h2,qxz,hz,hx]
  have sector : 20*x*z≤x^2+39*z^2 := by linarith only [cut,P,E,H]
  have far : 3*z<x := by
    have pr : 0<(p:ℤ) := by omega
    by_contra! bad
    have e := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad) x0.le
    have gt : 2*z<x := by
      by_contra! small
      have zz := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr small) (show 0≤x+2*z by omega)
      nlinarith only [zz,P,pr,sq_pos_of_pos z0]
    have f := mul_pos (sub_pos.mpr gt) z0
    nlinarith only [e,f,H,hy]
  have far17 : 17*z<x := by
    by_contra! bad
    have e := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad) (sub_nonneg.mpr far.le)
    nlinarith only [e,sector,sq_pos_of_pos z0]
  right
  refine ⟨x,z,z0,far17,?_,P,sector⟩
  have congr : (x:ZMod 24)^2-6*(z:ZMod 24)^2=19 ∧
      8*((x:ZMod 24)^2-4*x*z+6*(z:ZMod 24)^2+19)=0 := by
    have p24 : (p:ZMod 24)=19 := by rw [← ZMod.natCast_mod p 24,cls]; rfl
    constructor
    · have e := congrArg (fun k : ℤ => (k:ZMod 24)) P
      simpa [p24] using e.symm
    · have dv : (24:ℤ)∣8*(B+(p:ℤ)) := by omega
      have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mpr dv
      rw [E] at e
      simpa [p24] using e
  have fin : ∀ a b : ZMod 24, a^2-6*b^2=19 → 8*(a^2-4*a*b+6*b^2+19)=0 →
      4*(a+b)=0 := by decide +kernel
  have dv : (24:ℤ)∣4*(x+z) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mp
    (by push_cast; exact fin x z congr.1 congr.2)
  omega

end FactorEight

namespace CollisionFive
open OMA.S_mo_315313

private theorem original {p : ℕ} (hp : p.Prime) (large : 11<p) {u v : ℤ}
    (upos : 0<u) (vpos : 0<v) (cut : 3*u<p) (uo : u%2=1) (vo : v%2=1)
    (norm : u^2+v^2=2*(p:ℤ)^2) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  let d := ((p:ℤ)-3*u)/2
  let y := (v-u)/2
  have hd : 2*d=(p:ℤ)-3*u := by dsimp [d]; omega
  have ht : 2*y=v-u := by dsimp [y]; omega
  have big : 3*u<v := by
    by_contra! bad
    have e:=mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad) (show 0≤v+3*u by omega)
    have f:=mul_pos (sub_pos.mpr cut) (show 0<(p:ℤ)+3*u by omega)
    nlinarith only [e,f,norm,sq_pos_of_pos upos]
  have upper : v<2*(p:ℤ)-u := by
    by_contra! bad
    have e:=mul_nonneg (sub_nonneg.mpr bad) (show 0≤v+(2*(p:ℤ)-u) by omega)
    nlinarith only [e,norm,sq_pos_of_pos (show 0<(p:ℤ)-u by omega)]
  have ud : u≠d := by
    intro same
    have five : (5:ℤ)∣(p:ℤ) := ⟨u,by omega⟩
    have d5 : 5∣p := by exact_mod_cast five
    rcases (Nat.dvd_prime hp).mp d5 with h|h <;> omega
  apply DivisorCollision.of_factors hp (by omega) (a:=3*u) (d:=d) (x:=u) (y:=y)
    (by omega) (by omega) (by omega) upos (by omega) (by omega) (by omega) ud
  apply (DivisorCollision.factor_iff _ _ _ _).mpr
  rw [show v=2*y+u by omega] at norm
  apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
  linear_combination (3*u)*norm


theorem of_gaussian_sector {p m n : ℕ} (hp : p.Prime) (large : 11<p)
    (repr : (p:ℤ)=(m:ℤ)^2+(n:ℤ)^2) (cut : 3*(abs (|(m:ℤ)^2-(n:ℤ)^2| - 2*(m:ℤ)*n))<p) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  let B := |(m:ℤ)^2-(n:ℤ)^2|
  let W := 2*(m:ℤ)*n
  have b0 : 0≤B := abs_nonneg _
  have w0 : 0≤W := by dsimp [W]; positivity
  have hB : B^2=((m:ℤ)^2-(n:ℤ)^2)^2 := sq_abs _
  have norm : B^2+W^2=(p:ℤ)^2 := by rw [hB,repr]; dsimp [W]; ring
  have parity := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have bo : B%2=1 := by
    rcases abs_choice ((m:ℤ)^2-(n:ℤ)^2) with e|e <;> dsimp [B] <;> rw [e] <;> omega
  have wo : W%2=0 := by dsimp [W]; rw [mul_assoc]; omega
  have uo : (abs (|(m:ℤ)^2-(n:ℤ)^2| - 2*(m:ℤ)*n))%2=1 := by
    change |B-W|%2=1
    rcases abs_choice (B-W) with e|e <;> rw [e] <;> omega
  have un : 0≤(abs (|(m:ℤ)^2-(n:ℤ)^2| - 2*(m:ℤ)*n)) := abs_nonneg _
  apply original hp large (v:=B+W) (by omega) (by omega) cut uo (by omega)
  change |B-W|^2+(B+W)^2=2*(p:ℤ)^2
  rw [sq_abs]
  linear_combination 2*norm

/-- A counterexample in class 5 must evade the real quadratic and Gaussian
constructions simultaneously. The inequality holds in every sum of squares
representation, at least one of which exists. -/
theorem five_case {p : ℕ} (hp : p.Prime) (large : 11<p) (cls : p%24=5) :
    (∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t) ∨
    (∃ B Y : ℤ, 0<Y ∧ Y<B ∧ B<p ∧ 3*B^2-2*Y^2=(p:ℤ)^2 ∧ B%3=(-(p:ℤ))%3) ∧
    (∃ m n : ℕ, p=m^2+n^2) ∧
    (∀ m n : ℕ, p=m^2+n^2 → (p:ℤ)≤3*(abs (|(m:ℤ)^2-(n:ℤ)^2| - 2*(m:ℤ)*n))) := by
  by_cases answer : ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t
  · exact Or.inl answer
  right
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨?_,?_,?_⟩
  · by_contra! missing
    apply answer
    apply CollisionSixSections.last_case hp large (Or.inl cls)
    intro B Y a b c d e
    exact (missing B Y a b c d e).elim
  · obtain ⟨m,n,eqn⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
    exact ⟨m,n,eqn.symm⟩
  · intro m n repr
    by_contra! cut
    exact answer (of_gaussian_sector hp large (by exact_mod_cast repr) cut)

end CollisionFive

namespace ImaginaryTwo
open OMA.S_mo_315313

theorem represent {p : ℕ} (hp : p.Prime) (cls : p%8=3) :
    ∃ m n : ℤ, (p:ℤ)=m^2+2*n^2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,root⟩ := (ZMod.exists_sq_eq_neg_two_iff (p:=p) (by omega)).2 (Or.inr cls)
  have hr : r^2= -2 := by simpa [pow_two] using root.symm
  let A := Nat.sqrt (p-1)
  have lo : A^2<p := by have e:=Nat.sqrt_le' (p-1); change A^2≤p-1 at e; omega
  have count : p<(A+1)*(A+1) := by
    have ub:=Nat.lt_succ_sqrt' (p-1)
    change p-1<(A+1)^2 at ub
    rw [← pow_two]
    by_contra! bad
    have eqn : (A+1)*(A+1)=p := by rw [← pow_two]; omega
    have dv : A+1∣p := ⟨A+1,eqn.symm⟩
    rcases (Nat.dvd_prime hp).mp dv with h|h
    · have : A=0 := by omega
      rw [this] at eqn
      norm_num at eqn
      omega
    · rw [h] at eqn
      nlinarith only [eqn,hp.two_le,Nat.mul_le_mul_right p hp.two_le]
  let f (w : Fin (A+1) × Fin (A+1)) : ZMod p := (w.1.val:ZMod p)-r*w.2.val
  obtain ⟨a,b,neq,hit⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa [ZMod.card] using count)
  let x : ℤ := (a.1.val:ℤ)-b.1.val
  let y : ℤ := (a.2.val:ℤ)-b.2.val
  have congr : (x:ZMod p)=r*(y:ZMod p) := by dsimp [x,y]; dsimp [f] at hit; push_cast; linear_combination hit
  have zero : ((x^2+2*y^2:ℤ):ZMod p)=0 := by push_cast; rw [congr,mul_pow,hr]; ring
  have div := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero
  have positive : 0<x^2+2*y^2 := by
    by_contra! bad
    have xx : x=0 := by nlinarith only [bad,sq_nonneg y,sq_nonneg x]
    have yy : y=0 := by nlinarith only [bad,sq_nonneg y,sq_nonneg x]
    apply neq
    dsimp [x,y] at xx yy
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have bound (v : ℤ) (l : -(A:ℤ)≤v) (h : v≤A) : v^2<(p:ℤ) := by
    have lt : (A:ℤ)^2<p := by exact_mod_cast lo
    nlinarith only [lt,mul_nonneg (sub_nonneg.mpr h) (show 0≤(A:ℤ)+v by omega)]
  have al := a.1.isLt
  have ar := a.2.isLt
  have bl := b.1.isLt
  have br := b.2.isLt
  have xb := bound x (by dsimp [x]; omega) (by dsimp [x]; omega)
  have yb := bound y (by dsimp [y]; omega) (by dsimp [y]; omega)
  obtain ⟨k,hk⟩ := div
  have pp : 0<(p:ℤ) := by exact_mod_cast hp.pos
  have kl : 0<k := pos_of_mul_pos_right (hk ▸ positive) pp.le
  have kh : k<3 := by
    by_contra! bad
    nlinarith only [mul_le_mul_of_nonneg_left bad pp.le,xb,yb,hk]
  rcases (show k=1 ∨ k=2 by omega) with h|h
  · use x,y
    simpa [h] using hk.symm
  · rw [h] at hk
    have ev : Even (x^2) := ⟨(p:ℤ)-y^2,by linarith only [hk]⟩
    obtain ⟨v,hv⟩ := (Int.even_pow.mp ev).1
    exact ⟨y,v,by rw [hv] at hk; nlinarith only [hk]⟩

/-- A sector in the representation p=m²+2n² gives explicitly different
admissible triples. Both signs of n are permitted. -/
theorem of_sector {p : ℕ} (hp : p.Prime) (large : 11<p) {m n : ℤ}
    (repr : (p:ℤ)=m^2+2*n^2) (cut : 9*|m^2-2*n^2+2*(m*n)|<(p:ℤ)) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  let u := |m^2-2*n^2+2*(m*n)|
  let v := |m^2-2*n^2-4*(m*n)|
  have norm : v^2+2*u^2=3*(p:ℤ)^2 := by dsimp [u,v]; rw [sq_abs,sq_abs,repr]; ring
  have po := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have uo : u%2=1 := by dsimp [u]; rcases abs_choice (m^2-2*n^2+2*(m*n)) with e|e <;> rw [e] <;> omega
  have vo : v%2=1 := by dsimp [v]; rcases abs_choice (m^2-2*n^2-4*(m*n)) with e|e <;> rw [e] <;> omega
  have un : 0≤u := abs_nonneg _
  have vn : 0≤v := abs_nonneg _
  change 9*u<p at cut
  have big : 3*u<v := by
    by_contra! bad
    have e:=mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad) (show 0≤v+3*u by omega)
    have f:=mul_pos (sub_pos.mpr cut) (show 0<(p:ℤ)+9*u by omega)
    nlinarith only [e,f,norm,sq_nonneg u]
  have upper : v<2*(p:ℤ)-u := by
    by_contra! bad
    have e:=mul_nonneg (sub_nonneg.mpr bad) (show 0≤v+(2*(p:ℤ)-u) by omega)
    have f:=mul_pos (show 0<(p:ℤ)-u by omega) (show 0<(p:ℤ)-3*u by omega)
    nlinarith only [e,f,norm]
  let d := ((p:ℤ)-9*u)/2
  let y := (v-u)/2
  have hd : 2*d=(p:ℤ)-9*u := by dsimp [d]; omega
  have hy : 2*y=v-u := by dsimp [y]; omega
  have ud : u≠d := by
    intro same
    have n11 : (11:ℤ)∣(p:ℤ) := ⟨u,by omega⟩
    have d11 : 11∣p := by exact_mod_cast n11
    rcases (Nat.dvd_prime hp).mp d11 with h|h <;> omega
  apply DivisorCollision.of_factors hp (by omega) (a:=9*u) (d:=d) (x:=u) (y:=y)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ud
  apply (DivisorCollision.factor_iff _ _ _ _).mpr
  rw [show v=2*y+u by omega] at norm
  linear_combination (3*u)*norm

end ImaginaryTwo

namespace CollisionFrontier
open OMA.S_mo_315313

/-- For every prime above eleven, failure forces one of two simultaneous
constraints in real and imaginary quadratic representations. -/
theorem alternatives {p : ℕ} (hp : p.Prime) (large : 11<p) :
    (∃ s t : ℕ × ℕ × ℕ,
  Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t) ∨ (p%24=5 ∧
  (∃ B Y : ℤ, 0<Y ∧ Y<B ∧ B<p ∧ 3*B^2-2*Y^2=(p:ℤ)^2 ∧ B%3=(-(p:ℤ))%3) ∧
  (∃ m n : ℕ, p=m^2+n^2) ∧
  (∀ m n : ℕ, p=m^2+n^2 → (p:ℤ)≤3*(abs (|(m:ℤ)^2-(n:ℤ)^2| - 2*(m:ℤ)*n)))) ∨ (p%24=19 ∧
  (∃ x z : ℤ, 0<z ∧ 17*z<x ∧ (x+z)%6=0 ∧
    (p:ℤ)=x^2-6*z^2 ∧ 20*x*z≤x^2+39*z^2) ∧
  (∃ m n : ℤ, (p:ℤ)=m^2+2*n^2) ∧
  (∀ m n : ℤ, (p:ℤ)=m^2+2*n^2 → (p:ℤ)≤9*|m^2-2*n^2+2*(m*n)|)) := by
  by_cases three : p%12=1 ∨ p%12=11
  · exact Or.inl (CollisionWitness.of_pell hp large (CollisionPell.small_pell hp large
      (Norm3.represent hp large (TripleCollisions.exists_sq_three hp large three))))
  by_cases two : p%8=1 ∨ p%8=7
  · exact Or.inl (CollisionTwoSections.split_two hp large two)
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have nd : ¬3∣p := fun d => by rcases (Nat.dvd_prime hp).mp d with h|h <;> omega
  have cls : p%24=5 ∨ p%24=19 := by
    have table : ∀ r : Fin 24, r.val%2=1 → r.val%3≠0 →
      ¬(r.val%12=1 ∨ r.val%12=11) → ¬(r.val%8=1 ∨ r.val%8=7) → r.val=5 ∨ r.val=19 := by decide
    apply table ⟨p%24,Nat.mod_lt _ (by decide)⟩
    · simpa only [Nat.mod_mod_of_dvd p (by decide : 2∣24)] using odd
    · simpa only [Nat.mod_mod_of_dvd p (by decide : 3∣24)] using
        (fun h => nd (Nat.dvd_of_mod_eq_zero h) : p%3≠0)
    · simpa only [Nat.mod_mod_of_dvd p (by decide : 12∣24)] using three
    · simpa only [Nat.mod_mod_of_dvd p (by decide : 8∣24)] using two
  rcases cls with five|nineteen
  · rcases CollisionFive.five_case hp large five with done|residual
    · exact Or.inl done
    · exact Or.inr (Or.inl ⟨five,residual⟩)
  · rcases FactorEight.residual_norm hp large nineteen with done|residual
    · exact Or.inl done
    by_cases done : (∃ s t : ℕ × ℕ × ℕ,
  Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t)
    · exact Or.inl done
    refine Or.inr (Or.inr ⟨nineteen,residual,ImaginaryTwo.represent hp (by omega),?_⟩)
    intro m n repr
    by_contra! cut
    exact done (ImaginaryTwo.of_sector hp large repr cut)

end CollisionFrontier

namespace NineteenRotation
open OMA.S_mo_315313

/-- A second angular sector with a congruence on its integral representation.
The rotation of the norm form produces 16v²+3u²=19p² and anchor 19u/15. -/
theorem of_sector {p : ℕ} (hp : p.Prime) (large : 11 < p) {m n : ℤ}
    (repr : (p:ℤ)=m^2+3*n^2) (four : 4 ∣ m*n)
    (fifteen : 15 ∣ |m^2-3*n^2+8*(m*n)|) (cut : 4*|m^2-3*n^2+8*(m*n)| < (p:ℤ)) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  obtain ⟨w,hw⟩ := four
  let u := |m^2-3*n^2+8*(m*n)|
  let v := |m^2-3*n^2-6*w|
  change 15 ∣ u at fifteen
  obtain ⟨l,hl⟩ := fifteen
  have norm : 16*v^2+3*u^2=19*(p:ℤ)^2 := by
    dsimp only [v,u]
    rw [sq_abs,sq_abs,repr]
    linear_combination (48*(m^2-3*n^2)-36*(m*n+4*w))*hw
  have po := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have uo : u%2=1 := by
    dsimp only [u]
    rcases abs_choice (m^2-3*n^2+8*(m*n)) with e|e <;> rw [e] <;> omega
  have vo : v%2=1 := by
    dsimp only [v]
    rcases abs_choice (m^2-3*n^2-6*w) with e|e <;> rw [e] <;> omega
  change 4*u < (p:ℤ) at cut
  have un : 0≤u := abs_nonneg _
  have vn : 0≤v := abs_nonneg _
  have u0 : 0<u := by omega
  have d1 := mul_pos (sub_pos.mpr cut) (show 0 < (p:ℤ)+4*u by omega)
  have big : 3*u<v := by
    by_contra! bad
    have f := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad) (show 0≤v+3*u by omega)
    nlinarith only [d1,f,norm,sq_nonneg u]
  have upper : v+u<(p:ℤ)*2 := by
    by_contra! bad
    have f := mul_nonneg (show 0≤v-(2*(p:ℤ)-u) by omega) (show 0≤v+(2*(p:ℤ)-u) by omega)
    have g := mul_pos (sub_pos.mpr cut) (show 0 < (p:ℤ) by omega)
    nlinarith only [f,g,norm,sq_nonneg u,sq_pos_of_pos (show 0<(p:ℤ) by omega)]
  let d := ((p:ℤ)-19*l)/2
  let y := (v-u)/2
  have hd : 2*d=(p:ℤ)-19*l := by dsimp [d]; omega
  have hy : 2*y=v-u := by dsimp [y]; omega
  apply DivisorCollision.of_factors hp (by omega) (a:=19*l) (d:=d) (x:=u) (y:=y)
    (by omega) (by omega) (by omega) u0 (by omega) (by omega) (by omega) (by omega)
  apply (DivisorCollision.factor_iff _ _ _ _).mpr
  rw [show v=2*y+u by omega,hl] at norm
  rw [hl]
  linear_combination l*norm

end NineteenRotation

namespace NineteenRotation
open CollisionFrontier

private theorem four_dvd {p : ℕ} {m n : ℤ} (cl : p%24=19) (repr : (p:ℤ)=m^2+3*n^2) :
    4 ∣ m*n := by
  have residues : ∀ a b : ZMod 8, a^2+3*b^2=3 → a=0 ∨ a=4 := by decide
  have p8 : p%8=3 := by omega
  have inring : (p : ZMod 8)=3 := by rw [←ZMod.natCast_mod p 8,p8]; rfl
  have eq := congrArg (fun a : ℤ => (a : ZMod 8)) repr
  push_cast at eq
  rw [inring] at eq
  have four : (4:ℤ) ∣ m := by
    rcases residues _ _ eq.symm with h|h
    · have d := (ZMod.intCast_zmod_eq_zero_iff_dvd m 8).mp h
      omega
    · have hzero : ((m-4:ℤ):ZMod 8)=0 := by push_cast; rw [h]; simp
      have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (m-4) 8).mp hzero
      omega
  exact dvd_mul_of_dvd_left four _

/-- Class 19 supplies the divisibility by four in the rotated construction. -/
theorem class_nineteen {p : ℕ} (hp : p.Prime) (large : 11 < p) (cl : p%24=19)
    {m n : ℤ} (repr : (p:ℤ)=m^2+3*n^2) (congr : 15 ∣ |m^2-3*n^2+8*(m*n)|)
    (cut : 4*|m^2-3*n^2+8*(m*n)| < (p:ℤ)) :
    ∃ s t : ℕ × ℕ × ℕ, OMA.S_mo_315313.Admissible p s ∧ OMA.S_mo_315313.Admissible p t ∧
      s≠t ∧ OMA.S_mo_315313.f p s=OMA.S_mo_315313.f p t :=
  of_sector hp large repr (four_dvd cl repr) congr cut

end NineteenRotation

namespace SignedAnchor
open OMA.S_mo_315313

/-- A signed second pair and a canonical pair give a collision. -/
theorem make {p : ℕ} (hp : p.Prime) (a d x v : ℤ) (canonical : a+2*d=p)
    (bounds : |-(a+d)|<(p:ℤ) ∧ |a|<(p:ℤ) ∧ |d|<(p:ℤ) ∧
      |-(x+v)|<(p:ℤ) ∧ |x|<(p:ℤ) ∧ |v|<(p:ℤ))
    (nonzero : -(a+d)≠0 ∧ a≠0 ∧ d≠0 ∧ -(x+v)≠0 ∧ x≠0 ∧ v≠0)
    (distinct : -(a+d)≠a ∧ -(a+d)≠d ∧ a≠d ∧ -(x+v)≠x ∧ -(x+v)≠v ∧ x≠v)
    (separate : -(a+d)≠ -(x+v) ∧ -(a+d)≠x ∧ -(a+d)≠v)
    (level : 3*x*v*(x+v)=a*((p:ℤ)^2-x^2-x*v-v^2)) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  apply CollisionTwoSections.make_row hp (a:= -((a:ℚ)+d)) (b:=(a:ℚ)) (c:=(d:ℚ))
    (u:= -((x:ℚ)+v)) (v:=(x:ℚ)) (w:=(v:ℚ)) ⟨a,rfl⟩ ⟨d,rfl⟩ ⟨x,rfl⟩ ⟨v,rfl⟩ (by ring) (by ring)
  refine ⟨by exact_mod_cast bounds,by exact_mod_cast nonzero,by exact_mod_cast distinct,
    by exact_mod_cast separate,?_⟩
  have lev : 3*(x:ℚ)*v*(x+v)=(a:ℚ)*((p:ℚ)^2-x^2-x*v-v^2) := by exact_mod_cast level
  have h : (a:ℚ)+2*d=p := by exact_mod_cast canonical
  have hd : (d:ℚ)=((p:ℚ)-a)/2 := by linarith only [h]
  rw [hd]
  linear_combination (((p:ℚ)^2-(a:ℚ)^2)/4)*lev

end SignedAnchor

namespace GaussianProjection
open OMA.S_mo_315313

private theorem regular {p : ℕ} (hp : p.Prime) (large : 11<p) {B Y : ℤ}
    (bn : ¬(p:ℤ) ∣ B) (norm : B^2+Y^2=(p:ℤ)^2) (k l m : ℤ)
    (div : l^2+m^2 ∣ 250) : k*p+l*B+m*Y≠0 := by
  intro line
  have : Fact p.Prime := ⟨hp⟩
  have b : (B:ZMod p)≠0 := by rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h₁ : (B:ZMod p)^2+(Y:ZMod p)^2=0 := by
    have e := congrArg (fun z : ℤ => (z : ZMod p)) norm
    simpa using e
  have h₂ : (l:ZMod p)*B+(m:ZMod p)*Y=0 := by
    have e := congrArg (fun z : ℤ => (z : ZMod p)) line
    simpa using e
  have det : (p:ℤ) ∣ l^2+m^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    apply (mul_eq_zero.mp (show ((l:ZMod p)^2+(m:ZMod p)^2)*(B:ZMod p)^2=0 from
      by linear_combination ((l:ZMod p)*B-(m:ZMod p)*Y)*h₂+(m:ZMod p)^2*h₁)).resolve_right
    exact pow_ne_zero _ b
  have bad : p ∣ 250 := by exact_mod_cast dvd_trans det div
  have h2 : ¬p∣2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h5 : ¬p∣5 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  change p∣2*5*5*5 at bad
  exact (hp.dvd_mul.mp ((hp.dvd_mul.mp ((hp.dvd_mul.mp bad).resolve_right h5)).resolve_right h5)).elim h2 h5

/-- A primitive Gaussian norm point in a half-plane determined by (2,1)
gives a collision. Only a single linear bound and two congruences are used. -/
theorem of_point {p : ℕ} (hp : p.Prime) (large : 11<p) {B Y : ℤ}
    (bn : ¬(p:ℤ) ∣ B) (norm : B^2+Y^2=(p:ℤ)^2)
    (ev : Y%2=0) (par : (B+Y-(p:ℤ))%2=0) (congr : (2*B+Y-(p:ℤ))%3=0)
    (cut : 8*(p:ℤ)<5*(2*B+Y)) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  let L := 2*B+Y
  let K := -B+2*Y
  have lk : L^2+K^2=5*(p:ℤ)^2 := by dsimp only [L,K]; linear_combination 5*norm
  have pp : 0<(p:ℤ) := by omega
  change 8*(p:ℤ)<5*L at cut
  have ls := mul_pos (sub_pos.mpr cut) (show 0<5*L+8*(p:ℤ) by omega)
  have lub : 4*L<9*(p:ℤ) := by
    by_contra! bad
    have g := mul_nonneg (sub_nonneg.mpr bad) (show 0≤4*L+9*(p:ℤ) by omega)
    nlinarith only [g,lk,sq_nonneg K,sq_pos_of_pos pp]
  have kub : 12*K<19*(p:ℤ) := by
    by_contra! bad
    have g := mul_nonneg (sub_nonneg.mpr bad) (show 0≤12*K+19*(p:ℤ) by omega)
    nlinarith only [g,ls,lk,sq_nonneg (p:ℤ)]
  have klb : -(19*(p:ℤ))<12*K := by
    by_contra! bad
    have g := mul_nonneg (show 0≤ -12*K-19*(p:ℤ) by omega) (show 0≤ -12*K+19*(p:ℤ) by omega)
    nlinarith only [g,ls,lk,sq_nonneg (p:ℤ)]
  dsimp only [L,K] at cut lub kub klb
  let a := (-22*(p:ℤ)+20*B+10*Y)/6
  let d := (14*(p:ℤ)-10*B-5*Y)/6
  let x := (-(p:ℤ)-B+7*Y)/6
  let v := (2*(p:ℤ)-4*B-2*Y)/6
  have ha : 6*a= -22*(p:ℤ)+20*B+10*Y := by dsimp [a]; omega
  have hd : 6*d=14*(p:ℤ)-10*B-5*Y := by dsimp [d]; omega
  have hx : 6*x= -(p:ℤ)-B+7*Y := by dsimp [x]; omega
  have hv : 6*v=2*(p:ℤ)-4*B-2*Y := by dsimp [v]; omega
  have get := regular hp large bn norm
  apply SignedAnchor.make hp a d x v (by omega)
  · simp only [abs_lt]; omega
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · have ne := get 8 (-10) (-5) (by decide)
      omega
    · have ne := get (-11) 10 5 (by decide)
      omega
    · have ne := get 14 (-10) (-5) (by decide)
      omega
    · have ne := get (-1) 5 (-5) (by decide)
      omega
    · have ne := get (-1) (-1) 7 (by decide)
      omega
    · have ne := get 1 (-2) (-1) (by decide)
      omega
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · have ne := get 2 (-2) (-1) (by decide)
      omega
    · omega
    · have ne := get (-12) 10 5 (by decide)
      omega
    · have ne := get 0 1 (-2) (by decide)
      omega
    · have ne := get (-1) 3 (-1) (by decide)
      omega
    · have ne := get (-1) 1 3 (by decide)
      omega
  · refine ⟨?_,?_,?_⟩
    · have ne := get 3 (-5) 0 (by decide)
      omega
    · have ne := get 3 (-3) (-4) (by decide)
      omega
    · have ne := get 2 (-2) (-1) (by decide)
      omega
  · have scaled : 3*(6*x)*(6*v)*(6*x+6*v)=(6*a)*((6*(p:ℤ))^2-(6*x)^2-(6*x)*(6*v)-(6*v)^2) := by
      rw [ha,hx,hv]
      linear_combination (-720*(p:ℤ)+360*B+180*Y)*norm
    apply mul_left_cancel₀ (by decide : (216:ℤ)≠0)
    linear_combination scaled

end GaussianProjection

namespace GaussianProjection
open OMA.S_mo_315313

/-- On class 5 the congruences choose one leg sign automatically. A single
linear bound on this oriented point is sufficient for the original problem. -/
theorem class_five {p m n : ℕ} (hp : p.Prime) (large : 11<p) (cl : p%24=5)
    (repr : p=m^2+n^2)
    (cut : 8*(p:ℤ)<5*(2*abs ((m:ℤ)^2-(n:ℤ)^2)+(let y := 2*(m:ℤ)*n; if (y-(p:ℤ))%3=0 then y else -y))) : (∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t) := by
  let B := |(m:ℤ)^2-(n:ℤ)^2|
  let Y := 2*(m:ℤ)*n
  have P : (p:ℤ)=(m:ℤ)^2+(n:ℤ)^2 := by exact_mod_cast repr
  have cl3 : p%3=2 := by omega
  have p3 : (p:ZMod 3)=2 := by rw [←ZMod.natCast_mod p 3,cl3]; rfl
  have red : (m:ZMod 3)^2+(n:ZMod 3)^2=2 := by
    have e:=congrArg (fun a : ℕ => (a : ZMod 3)) repr
    simpa [p3] using e.symm
  have table : ∀ a b : ZMod 3, a^2+b^2=2 → a≠0 ∧ b≠0 ∧ a^2-b^2=0 ∧
      (2*a*b=2 ∨ 2*a*b= -2) := by decide
  obtain ⟨mn,nn,eq,sign⟩ := table m n red
  have mp : 0 < m := Nat.pos_of_ne_zero (fun h => mn (by simp [h]))
  have np : 0 < n := Nat.pos_of_ne_zero (fun h => nn (by simp [h]))
  have nm := sq_pos_of_pos (show (0:ℤ) < m by exact_mod_cast mp)
  have nq := sq_pos_of_pos (show (0:ℤ) < n by exact_mod_cast np)
  have bsmall : B<(p:ℤ) := by dsimp [B]; apply abs_lt.mpr; constructor <;> linarith only [nm,nq,P]
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have bo : B%2=1 := by
    dsimp only [B]
    rcases abs_choice ((m:ℤ)^2-(n:ℤ)^2) with h|h <;> rw [h] <;> omega
  have bp : 0<B := by have h : 0≤B := abs_nonneg _; omega
  have bn : ¬(p:ℤ) ∣ B := fun h => (not_le_of_gt bsmall) (Int.le_of_dvd bp h)
  have dv : (3:ℤ) ∣ (m:ℤ)^2-(n:ℤ)^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    simpa using eq
  have b3 : B%3=0 := by
    dsimp only [B]
    rcases abs_choice ((m:ℤ)^2-(n:ℤ)^2) with h|h <;> rw [h] <;> omega
  have alt : (Y-(p:ℤ))%3=0 ∨ (Y+(p:ℤ))%3=0 := by
    rcases sign with z|z
    · left; apply Int.emod_eq_zero_of_dvd
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      simp [Y,p3,z]
    · right; apply Int.emod_eq_zero_of_dvd
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      simp [Y,p3,z]
  have even : Y%2=0 := by dsimp [Y]; rw [mul_assoc]; omega
  have norm : B^2+Y^2=(p:ℤ)^2 := by dsimp only [B,Y]; rw [sq_abs,P]; ring
  change 8*(p:ℤ)<5*(2*B+(if (Y-(p:ℤ))%3=0 then Y else -Y)) at cut
  split at cut
  · apply of_point hp large bn norm even (by omega) (by omega) cut
  · apply of_point hp large bn (Y:= -Y) (by simpa only [neg_sq] using norm) (by omega) (by omega) (by omega) cut


/-- The entire sector 0 < n ≤ m/7 works, for either oriented leg. -/
theorem axis_sector {p m n : ℕ} (hp : p.Prime) (large : 11 < p)
    (cl : p%24=5) (repr : p=m^2+n^2) (positive : 0 < n) (sep : 7*n ≤ m) :
    (∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t) := by
  apply class_five hp large cl repr
  have P : (p:ℤ)=(m:ℤ)^2+(n:ℤ)^2 := by exact_mod_cast repr
  have ratio : 7*(n:ℤ) ≤ m := by exact_mod_cast sep
  have N : (0:ℤ) < n := by exact_mod_cast positive
  have product := mul_nonneg (sub_nonneg.mpr ratio) N.le
  have square := sq_nonneg ((m:ℤ)-7*n)
  have cut : 8*(p:ℤ)<5*(2*((m:ℤ)^2-(n:ℤ)^2)-2*(m:ℤ)*n) := by
    nlinarith only [square,product,sq_pos_of_pos N,P]
  have leg : -(2*(m:ℤ)*n) ≤ (let y := 2*(m:ℤ)*n; if (y-(p:ℤ))%3=0 then y else -y) := by
    have positiveProduct : (0:ℤ)≤2*(m:ℤ)*n := by positivity
    dsimp only
    split <;> omega
  linarith only [cut,leg,le_abs_self ((m:ℤ)^2-(n:ℤ)^2)]

end GaussianProjection

namespace PellProjection
open OMA.S_mo_315313

/-- Each positive Pell solution indexes a projection of the diagonal norm conic.
The two linear coordinate equations and the Pell identity imply the cubic
collision equation for every point of the circle. -/
theorem level {P B Y U V x v D : ℚ} (pos : 0<U) (pell : U^2-3*D*V^2=1)
    (circle : B^2+D*Y^2=P^2)
    (first : P-(U+1)*v=B+2*D*V*Y) (second : V*(2*x+v)= -2*V*B+Y) :
    let a := -(2*U+1)*v-2*(U-1)*P
    3*x*v*(x+v)=a*(P^2-x^2-x*v-v^2) := by
  have norm : (P-(U+1)*v)^2+D*(V*(2*x+v))^2=(1+4*D*V^2)*P^2 := by
    rw [first,second]
    linear_combination (1+4*D*V^2)*circle
  have pair : 2*(U-1)*(x^2+x*v-P^2)-3*P*v+(2*U+1)*v^2=0 := by
    apply mul_left_cancel₀ (show 2*(U+1)≠0 by linarith)
    linear_combination 3*norm+(4*(x^2+x*v-P^2)+v^2)*pell
  dsimp only
  linear_combination -(P+v)*pair

/-- The integer projections give two triples in the original problem for
every Pell solution and every prime satisfying the explicit interval tests. -/
theorem collision {p : ℕ} (hp : p.Prime) {B Y U V D : ℚ} {a d x v : ℤ}
    (pos : 0<U) (pell : U^2-3*D*V^2=1) (circle : B^2+D*Y^2=(p:ℚ)^2)
    (first : (p:ℚ)-(U+1)*v=B+2*D*V*Y) (second : V*(2*(x:ℚ)+v)= -2*V*B+Y)
    (anchor : (a:ℚ)= -(2*U+1)*v-2*(U-1)*p) (canonical : a+2*d=p)
    (bounds : |-(a+d)|<(p:ℤ) ∧ |a|<(p:ℤ) ∧ |d|<(p:ℤ) ∧
      |-(x+v)|<(p:ℤ) ∧ |x|<(p:ℤ) ∧ |v|<(p:ℤ))
    (nonzero : -(a+d)≠0 ∧ a≠0 ∧ d≠0 ∧ -(x+v)≠0 ∧ x≠0 ∧ v≠0)
    (distinct : -(a+d)≠a ∧ -(a+d)≠d ∧ a≠d ∧ -(x+v)≠x ∧ -(x+v)≠v ∧ x≠v)
    (separate : -(a+d)≠ -(x+v) ∧ -(a+d)≠x ∧ -(a+d)≠v) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  apply SignedAnchor.make hp a d x v canonical bounds nonzero distinct separate
  have eq := level pos pell circle first second
  dsimp only at eq
  rw [←anchor] at eq
  exact_mod_cast eq

end PellProjection

namespace SevenProjection
open OMA.S_mo_315313

private theorem avoids {p : ℕ} (hp : p.Prime) (large : 13 < p) {B Y : ℤ}
    (bn : ¬(p:ℤ) ∣ B) (norm : B^2+Y^2=(p:ℤ)^2) (k l m : ℤ)
    (div : l^2+m^2 ∣ 3^4*5^3*13^3) : k*p+l*B+m*Y≠0 := by
  intro line
  have : Fact p.Prime := ⟨hp⟩
  have b : (B:ZMod p)≠0 := by rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have eq₁ : (B:ZMod p)^2+(Y:ZMod p)^2=0 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) norm
  have eq₂ : (l:ZMod p)*B+(m:ZMod p)*Y=0 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) line
  have det : (p:ℤ) ∣ l^2+m^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    apply (mul_eq_zero.mp (show ((l:ZMod p)^2+(m:ZMod p)^2)*(B:ZMod p)^2=0 from
      by linear_combination ((l:ZMod p)*B-(m:ZMod p)*Y)*eq₂+(m:ZMod p)^2*eq₁)).resolve_right
    exact pow_ne_zero _ b
  have bad : p ∣ 3^4*5^3*13^3 := by exact_mod_cast dvd_trans det div
  rcases hp.dvd_mul.mp bad with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3 < p) (hp.dvd_of_dvd_pow h)
    · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 5 < p) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) large (hp.dvd_of_dvd_pow h)

private theorem window {P a d x v R H S : ℤ}
    (rr : 0 ≤ R) (rs : 0 ≤ H) (ss : 0 ≤ S) (nz : 0 < R+2*H+S)
    (pp : P=13*R+32*H+20*S) (aa : 16*a=144*R+96*H-240*S)
    (dd : 16*d=32*R+208*H+280*S) (xx : 16*x=32*R+8*H-40*S)
    (vv : 16*v= -176*R-416*H-240*S) :
    |-(a+d)|<P ∧ |a|<P ∧ |d|<P ∧ |-(x+v)|<P ∧ |x|<P ∧ |v|<P := by
  simp only [abs_lt]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [pp,aa,dd,xx,vv,nz,rs,rr,ss]

set_option maxHeartbeats 2400000 in
/-- The U=7, V=4 projection covers a whole Gaussian sector with a prescribed
odd coordinate. All integrality and regularity tests are automatic there. -/
theorem sector {p : ℕ} (hp : p.Prime) (large : 13 < p) {o w : ℤ}
    (repr : (p:ℤ)=o^2+4*w^2) (ow : Odd w) (oo : Odd o) (wp : 0 < w)
    (lo : 3*w ≤ o) (hi : o ≤ 4*w) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  let B := o^2-4*w^2
  let Y := 4*w*o
  let v := w^2-4*w*o
  let x := (-2*o^2+7*w^2+5*w*o)/2
  let a := -15*v-12*(p:ℤ)
  let d := ((p:ℤ)-a)/2
  have sqw := sq_pos_of_pos wp
  have Bp : 0 < B := by
    dsimp only [B]
    nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (show 0≤o+3*w by omega),sqw]
  have Bl : B < (p:ℤ) := by dsimp only [B]; linarith only [repr,sqw]
  have bn : ¬(p:ℤ) ∣ B := fun h => (not_le_of_gt Bl) (Int.le_of_dvd Bp h)
  have norm : B^2+Y^2=(p:ℤ)^2 := by dsimp only [B,Y]; rw [repr]; ring
  obtain ⟨c,hc⟩ := ow
  obtain ⟨b,hb⟩ := oo
  have xe : (-2*o^2+7*w^2+5*w*o)%2=0 := by rw [hc,hb]; ring_nf; omega
  have de : ((p:ℤ)-a)%2=0 := by dsimp only [a,v]; rw [repr,hc,hb]; ring_nf; omega
  have x2 : 2*x= -2*o^2+7*w^2+5*w*o := by dsimp only [x]; omega
  have ad : a+2*d=p := by dsimp only [d]; omega
  have aa : 16*a= -222*(p:ℤ)+30*B+240*Y := by dsimp only [a,v,B,Y]; rw [repr]; ring
  have dd : 16*d=119*(p:ℤ)-15*B-120*Y := by linarith only [aa,ad]
  have xx : 16*x= -(p:ℤ)-15*B+10*Y := by dsimp only [B,Y]; rw [repr]; linear_combination 8*x2
  have vv : 16*v=2*(p:ℤ)-2*B-16*Y := by dsimp only [v,B,Y]; rw [repr]; ring
  have avoid := avoids hp large bn norm
  have first : (p:ℤ)-8*v=B+8*Y := by linarith only [vv]
  have second : 4*(2*x+v)= -8*B+Y := by linarith only [xx,vv]
  refine PellProjection.collision hp (D:=1) (U:=7) (V:=4) (B:=(B:ℚ)) (Y:=(Y:ℚ))
    (a:=a) (d:=d) (x:=x) (v:=v) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ad ?_ ?_ ?_ ?_
  · norm_num
    exact_mod_cast norm
  · norm_num
    exact_mod_cast first
  · norm_num
    exact_mod_cast (show 4*(2*x+v)= -(8*B)+Y by linarith only [second])
  · norm_num
    exact_mod_cast (show a= -(15*v)-12*(p:ℤ) by dsimp only [a]; ring)
  · let r := 4*w-o
    let s := o-3*w
    have rn : 0 ≤ r := by dsimp only [r]; omega
    have sn : 0 ≤ s := by dsimp only [s]; omega
    have wform : w=r+s := by dsimp only [r,s]; ring
    have oform : o=3*r+4*s := by dsimp only [r,s]; ring
    have pp : (p:ℤ)=13*r^2+32*(r*s)+20*s^2 := by rw [repr,oform,wform]; ring
    have bb : B=5*r^2+16*(r*s)+12*s^2 := by dsimp only [B]; rw [oform,wform]; ring
    have yy : Y=12*r^2+28*(r*s)+16*s^2 := by dsimp only [Y]; rw [oform,wform]; ring
    have nz : 0 < r^2+2*(r*s)+s^2 := by rw [wform] at sqw; linarith only [show (r+s)^2=r^2+2*(r*s)+s^2 by ring,sqw]
    apply window (sq_nonneg r) (mul_nonneg rn sn) (sq_nonneg s) nz pp
    · rw [aa,pp,bb,yy]; ring
    · rw [dd,pp,bb,yy]; ring
    · rw [xx,pp,bb,yy]; ring
    · rw [vv,pp,bb,yy]; ring
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro h
      exact avoid 103 (-15) (-120) (by decide) (by linarith only [h,aa,dd])
    · intro h
      exact avoid (-37) 5 40 (by decide) (by linarith only [h,aa])
    · intro h
      exact avoid 119 (-15) (-120) (by decide) (by linarith only [h,dd])
    · intro h
      exact avoid (-1) 17 6 (by decide) (by linarith only [h,xx,vv])
    · intro h
      exact avoid (-1) (-15) 10 (by decide) (by linarith only [h,xx])
    · intro h
      exact avoid 1 (-1) (-8) (by decide) (by linarith only [h,vv])
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro h
      exact avoid 65 (-9) (-72) (by decide) (by linarith only [h,aa,dd])
    · omega
    · intro h
      exact avoid (-341) 45 360 (by decide) (by linarith only [h,aa,dd])
    · intro h
      exact avoid 0 8 (-1) (by decide) (by linarith only [h,xx,vv])
    · intro h
      exact avoid (-3) 19 22 (by decide) (by linarith only [h,xx,vv])
    · intro h
      exact avoid (-3) (-13) 26 (by decide) (by linarith only [h,xx,vv])
  · refine ⟨?_,?_,?_⟩
    · intro h
      exact avoid 52 (-16) (-63) (by decide) (by linarith only [h,aa,dd,xx,vv])
    · intro h
      exact avoid 4 0 (-5) (by decide) (by linarith only [h,aa,dd,xx])
    · intro h
      exact avoid 101 (-13) (-104) (by decide) (by linarith only [h,aa,dd,vv])

end SevenProjection

namespace NineteenPellSector
open OMA.S_mo_315313

private theorem ordered {P a d x v R H S : ℤ}
    (rr : 0 ≤ R) (rs : 0 ≤ H) (ss : 0 ≤ S) (nz : 0 < R+6*H+9*S)
    (pp : 30*P=540*R+3480*H+5610*S) (aa : 30*a= -14*R-124*H-270*S)
    (dd : 30*d=277*R+1802*H+2940*S) (xx : 30*x= -65*R-535*H-1050*S)
    (vv : 30*v= -110*R-700*H-1110*S) :
    -P < -(a+d) ∧ -(a+d) < v ∧ v < x ∧ x < a ∧ a < 0 ∧
      0 < -(x+v) ∧ -(x+v) < d ∧ d < P := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [rr,rs,ss,nz,pp,aa,dd,xx,vv]

private theorem conditions {P a d x v : ℤ}
    (chain : -P < -(a+d) ∧ -(a+d) < v ∧ v < x ∧ x < a ∧ a < 0 ∧
      0 < -(x+v) ∧ -(x+v) < d ∧ d < P) :
    (|-(a+d)|<P ∧ |a|<P ∧ |d|<P ∧ |-(x+v)|<P ∧ |x|<P ∧ |v|<P) ∧
    (-(a+d)≠0 ∧ a≠0 ∧ d≠0 ∧ -(x+v)≠0 ∧ x≠0 ∧ v≠0) ∧
    (-(a+d)≠a ∧ -(a+d)≠d ∧ a≠d ∧ -(x+v)≠x ∧ -(x+v)≠v ∧ x≠v) ∧
    (-(a+d)≠ -(x+v) ∧ -(a+d)≠x ∧ -(a+d)≠v) := by
  simp only [abs_lt]; omega

set_option maxHeartbeats 700000 in
/-- A class-19 sector for D=2 and rational Pell parameters U=7/5, V=2/5.
The two residue conditions give integer offsets. -/
theorem sector {p : ℕ} (hp : p.Prime) {m n : ℤ} (repr : (p:ℤ)=m^2+2*n^2)
    (mr : m%30=7) (nr : n%30=21) (np : 0 < n) (lo : 4*n ≤ m) (hi : 3*m ≤ 13*n) :
    ∃ t z : ℕ × ℕ × ℕ, Admissible p t ∧ Admissible p z ∧ t≠z ∧ f p t=f p z := by
  let B := m^2-2*n^2
  let Y := 2*m*n
  let a := (-24*m^2+152*m*n-238*n^2)/30
  let d := (27*m^2-76*m*n+149*n^2)/30
  let x := (-30*m^2+95*m*n+35*n^2)/30
  let v := (-40*m*n+50*n^2)/30
  have mm : m=30*(m/30)+7 := by omega
  have nn : n=30*(n/30)+21 := by omega
  have ints : (-24*m^2+152*m*n-238*n^2)%30=0 ∧ (27*m^2-76*m*n+149*n^2)%30=0 ∧
      (-30*m^2+95*m*n+35*n^2)%30=0 ∧ (-40*m*n+50*n^2)%30=0 := by
    rw [mm,nn]
    refine ⟨?_,?_,?_,?_⟩ <;> ring_nf <;> omega
  obtain ⟨ia,idg,ix,iv⟩ := ints
  have aa : 30*a= -24*m^2+152*m*n-238*n^2 := by dsimp only [a]; omega
  have dd : 30*d=27*m^2-76*m*n+149*n^2 := by dsimp only [d]; omega
  have xx : 30*x= -30*m^2+95*m*n+35*n^2 := by dsimp only [x]; omega
  have vv : 30*v= -40*m*n+50*n^2 := by dsimp only [v]; omega
  have ad : a+2*d=p := by linarith only [aa,dd,repr]
  have norm : B^2+2*Y^2=(p:ℤ)^2 := by dsimp only [B,Y]; rw [repr]; ring
  have first : 12*v=5*((p:ℤ)-B)-8*Y := by dsimp only [B,Y]; linarith only [vv,repr]
  have second : 2*(2*x+v)= -4*B+5*Y := by dsimp only [B,Y]; linarith only [xx,vv]
  have anchor : 5*a= -19*v-4*(p:ℤ) := by linarith only [aa,vv,repr]
  have firstQ : 12*(v:ℚ)=5*((p:ℚ)-B)-8*Y := by exact_mod_cast first
  have secondQ : 2*(2*(x:ℚ)+v)= -4*B+5*Y := by exact_mod_cast second
  have anchorQ : 5*(a:ℚ)= -19*v-4*(p:ℚ) := by exact_mod_cast anchor
  let r := 13*n-3*m
  let s := m-4*n
  have rn : 0 ≤ r := by dsimp only [r]; omega
  have sn : 0 ≤ s := by dsimp only [s]; omega
  have nform : n=r+3*s := by dsimp only [r,s]; ring
  have mform : m=4*r+13*s := by dsimp only [r,s]; ring
  have nz : 0 < r^2+6*(r*s)+9*s^2 := by
    have pos := sq_pos_of_pos np
    rw [nform] at pos
    linarith only [show (r+3*s)^2=r^2+6*(r*s)+9*s^2 by ring,pos]
  have chain := ordered (P:=(p:ℤ)) (a:=a) (d:=d) (x:=x) (v:=v)
    (sq_nonneg r) (mul_nonneg rn sn) (sq_nonneg s) nz
    (by rw [repr,mform,nform]; ring) (by rw [aa,mform,nform]; ring)
    (by rw [dd,mform,nform]; ring) (by rw [xx,mform,nform]; ring)
    (by rw [vv,mform,nform]; ring)
  obtain ⟨bounds,nonzero,distinct,separate⟩ := conditions chain
  refine PellProjection.collision hp (D:=2) (U:=7/5) (V:=2/5) (B:=(B:ℚ)) (Y:=(Y:ℚ))
    (a:=a) (d:=d) (x:=x) (v:=v) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ad bounds nonzero distinct separate
  · exact_mod_cast norm
  · linarith only [firstQ]
  · linarith only [secondQ]
  · linarith only [anchorQ]

end NineteenPellSector

namespace OrientedProjection
open OMA.S_mo_315313

/-- For an admissible offset P+v is positive. The cubic level is then
equivalent to a single conic in the offsets for each rational parameter U. -/
theorem level_iff {P U x v : ℚ} (regular : P+v≠0) (den : U+1≠0) :
    (3*x*v*(x+v)=(-(2*U+1)*v-2*(U-1)*P)*(P^2-x^2-x*v-v^2)) ↔
      3*(P-(U+1)*v)^2+(U^2-1)*(2*x+v)^2=(4*U^2-1)*P^2 := by
  let q := 2*(U-1)*(x^2+x*v-P^2)-3*P*v+(2*U+1)*v^2
  have leftId : 3*x*v*(x+v)-(-(2*U+1)*v-2*(U-1)*P)*(P^2-x^2-x*v-v^2)= -(P+v)*q := by
    dsimp only [q]; ring
  have rightId : 3*(P-(U+1)*v)^2+(U^2-1)*(2*x+v)^2-(4*U^2-1)*P^2=2*(U+1)*q := by
    dsimp only [q]; ring
  rw [←sub_eq_zero,leftId,←sub_eq_zero (b:=(4*U^2-1)*P^2),rightId]
  have l : -(P+v)≠0 := neg_ne_zero.mpr regular
  have r : 2*(U+1)≠0 := mul_ne_zero (by norm_num) den
  simp only [mul_eq_zero,l,r,false_or]

/-- Any representation of the multiplier norm may be used independently
of the representation of p². -/
theorem collision {p : ℕ} (hp : p.Prime) {B Y U V D K L : ℚ} {a d x v : ℤ}
    (pos : 0 < U) (pell : U^2-3*D*V^2=1) (circle : B^2+D*Y^2=(p:ℚ)^2)
    (multiplier : K^2+D*L^2=1+4*D*V^2)
    (first : (p:ℚ)-(U+1)*v=K*B-D*L*Y)
    (second : V*(2*(x:ℚ)+v)=L*B+K*Y)
    (anchor : (a:ℚ)= -(2*U+1)*v-2*(U-1)*p) (canonical : a+2*d=p)
    (bounds : |-(a+d)|<(p:ℤ) ∧ |a|<(p:ℤ) ∧ |d|<(p:ℤ) ∧
      |-(x+v)|<(p:ℤ) ∧ |x|<(p:ℤ) ∧ |v|<(p:ℤ))
    (nonzero : -(a+d)≠0 ∧ a≠0 ∧ d≠0 ∧ -(x+v)≠0 ∧ x≠0 ∧ v≠0)
    (distinct : -(a+d)≠a ∧ -(a+d)≠d ∧ a≠d ∧ -(x+v)≠x ∧ -(x+v)≠v ∧ x≠v)
    (separate : -(a+d)≠ -(x+v) ∧ -(a+d)≠x ∧ -(a+d)≠v) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  apply SignedAnchor.make hp a d x v canonical bounds nonzero distinct separate
  have hpos : 0<(p:ℤ)+v := by have t := (abs_lt.mp bounds.2.2.2.2.2).1; omega
  have reg : (p:ℚ)+(v:ℚ)≠0 := by exact_mod_cast hpos.ne'
  have norm : ((p:ℚ)-(U+1)*v)^2+D*(V*(2*(x:ℚ)+v))^2=(1+4*D*V^2)*(p:ℚ)^2 := by
    rw [first,second]
    linear_combination (K^2+D*L^2)*circle+(p:ℚ)^2*multiplier
  have e := (level_iff (P:=(p:ℚ)) (x:=(x:ℚ)) reg (show U+1≠0 by linarith)).mpr (by
    linear_combination 3*norm+((2*(x:ℚ)+v)^2-4*(p:ℚ)^2)*pell)
  rw [←anchor] at e
  exact_mod_cast e

end OrientedProjection

namespace EisensteinProjection
open OMA.S_mo_315313

private theorem regular {p : ℕ} (hp : p.Prime) (large : 7 < p) {m n : ℤ}
    (repr : (p:ℤ)=m^2+3*n^2) (np : 0 < n) (a b c : ℤ)
    (div : (c-3*a)^2+3*b^2 ∣ 2^4*3*7^3) : a*m^2+b*m*n+c*n^2≠0 := by
  intro bad
  have : Fact p.Prime := ⟨hp⟩
  have small : n < (p:ℤ) := by nlinarith only [repr,sq_nonneg m,sq_nonneg (n-1),np]
  have nz : (n:ZMod p)≠0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun h => (not_le_of_gt small) (Int.le_of_dvd np h)
  have e₁ : (m:ZMod p)^2+3*(n:ZMod p)^2=0 := by
    simpa using congrArg (fun i : ℤ => (i:ZMod p)) repr.symm
  have e₂ : (a:ZMod p)*m^2+b*m*n+c*n^2=0 := by
    simpa using congrArg (fun i : ℤ => (i:ZMod p)) bad
  have eq : (b:ZMod p)*m+(c-3*(a:ZMod p))*n=0 := by
    apply (mul_eq_zero.mp (show (n:ZMod p)*((b:ZMod p)*m+(c-3*(a:ZMod p))*n)=0 from
      by linear_combination e₂-(a:ZMod p)*e₁)).resolve_left nz
  have det : (p:ℤ) ∣ (c-3*a)^2+3*b^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    apply (mul_eq_zero.mp (show (((c:ZMod p)-3*a)^2+3*(b:ZMod p)^2)*(n:ZMod p)^2=0 from
      by linear_combination (((c:ZMod p)-3*a)*n-b*m)*eq+(b:ZMod p)^2*e₁)).resolve_right
    exact pow_ne_zero _ nz
  have tot : p ∣ 2^4*3*7^3 := by exact_mod_cast dvd_trans det div
  rcases hp.dvd_mul.mp tot with t|t
  · rcases hp.dvd_mul.mp t with t|t
    · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p) (hp.dvd_of_dvd_pow t)
    · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3 < p) t
  · exact Nat.not_dvd_of_pos_of_lt (by decide) large (hp.dvd_of_dvd_pow t)

private theorem bounds {P a d x v R H S : ℤ}
    (rr : 0 < R) (hh : 0 ≤ H) (ss : 0 < S)
    (pp : 216*P=168*R+312*H+168*S) (aa : 216*a= -84*R+12*H)
    (dd : 216*d=126*R+150*H+84*S) (xx : 216*x=168*R+192*H)
    (vv : 216*v= -48*H-24*S) :
    |-(a+d)|<P ∧ |a|<P ∧ |d|<P ∧ |-(x+v)|<P ∧ |x|<P ∧ |v|<P := by
  simp only [abs_lt]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [rr,hh,ss,pp,aa,dd,xx,vv]

set_option maxHeartbeats 800000 in
private theorem oriented {p : ℕ} (hp : p.Prime) (large : 7 < p) {m n : ℤ}
    (repr : (p:ℤ)=m^2+3*n^2) (even : 2 ∣ m) (third : 3 ∣ n*(m+n)) (narrow : 3*|m| < n) :
    ∃ t z : ℕ × ℕ × ℕ, Admissible p t ∧ Admissible p z ∧ t≠z ∧ f p t=f p z := by
  obtain ⟨w,hw⟩ := third
  obtain ⟨k,hk⟩ := even
  let B := 3*n^2-m^2
  let Y := 2*m*n
  let a := -4*m^2-2*m*n-w
  let d := k*(5*m-n)+5*w
  let x := -m^2+3*m*n+5*w
  let v := m^2+m*n-w
  have aa : 6*a= -24*m^2-14*m*n-2*n^2 := by dsimp only [a]; linear_combination 2*hw
  have dd : 6*d=15*m^2+7*m*n+10*n^2 := by dsimp only [d]; rw [hk] at hw ⊢; linear_combination -10*hw
  have xx : 6*x= -6*m^2+28*m*n+10*n^2 := by dsimp only [x]; linear_combination -10*hw
  have vv : 6*v=6*m^2+4*m*n-2*n^2 := by dsimp only [v]; linear_combination 2*hw
  have ad : a+2*d=p := by linarith only [aa,dd,repr]
  have n0 : 0 < n := by have h:=abs_nonneg m; omega
  have norm : B^2+3*Y^2=(p:ℤ)^2 := by dsimp only [B,Y]; rw [repr]; ring
  have one : 4*(p:ℤ)-9*v=5*B-3*Y := by dsimp only [B,Y]; linarith only [vv,repr]
  have two : 2*x+v=B+5*Y := by dsimp only [B,Y]; linarith only [xx,vv]
  have anc : 2*a= -7*v-(p:ℤ) := by linarith only [aa,vv,repr]
  have oneQ : 4*(p:ℚ)-9*v=5*B-3*Y := by exact_mod_cast one
  have twoQ : 2*(x:ℚ)+v=B+5*Y := by exact_mod_cast two
  have ancQ : 2*(a:ℚ)= -7*v-(p:ℚ) := by exact_mod_cast anc
  have avoid := regular hp large repr n0
  refine OrientedProjection.collision hp (D:=3) (U:=5/4) (V:=1/4) (K:=5/4) (L:=1/4)
    (B:=(B:ℚ)) (Y:=(Y:ℚ)) (a:=a) (d:=d) (x:=x) (v:=v) (by norm_num) (by norm_num) ?_
    (by norm_num) ?_ ?_ ?_ ad ?_ ?_ ?_ ?_
  · exact_mod_cast norm
  · linarith only [oneQ]
  · linarith only [twoQ]
  · linarith only [ancQ]
  · let r := n+3*m
    let s := n-3*m
    have rp : 0 < r := by dsimp only [r]; have h:=neg_abs_le m; omega
    have sp : 0 < s := by dsimp only [s]; have h:=le_abs_self m; omega
    apply bounds (sq_pos_of_pos rp) (mul_nonneg rp.le sp.le) (sq_pos_of_pos sp)
    · dsimp only [r,s]; rw [repr]; ring
    · dsimp only [r,s]; linear_combination 36*aa
    · dsimp only [r,s]; linear_combination 36*dd
    · dsimp only [r,s]; linear_combination 36*xx
    · dsimp only [r,s]; linear_combination 36*vv
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro h; exact avoid 9 7 (-8) (by decide) (by linarith only [h,aa,dd])
    · intro h; exact avoid (-12) (-7) (-1) (by decide) (by linarith only [h,aa])
    · intro h; exact avoid 15 7 10 (by decide) (by linarith only [h,dd])
    · intro h; exact avoid 0 (-4) (-1) (by decide) (by linarith only [h,xx,vv])
    · intro h; exact avoid (-3) 14 5 (by decide) (by linarith only [h,xx])
    · intro h; exact avoid 3 2 (-1) (by decide) (by linarith only [h,vv])
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro h; exact avoid 11 7 (-2) (by decide) (by linarith only [h,aa,dd])
    · intro h
      have p0 : (0:ℤ) < p := by omega
      linarith only [h,ad,p0]
    · intro h; exact avoid (-13) (-7) (-4) (by decide) (by linarith only [h,aa,dd])
    · intro h; exact avoid 1 (-10) (-3) (by decide) (by linarith only [h,xx,vv])
    · intro h; exact avoid (-1) (-6) (-1) (by decide) (by linarith only [h,xx,vv])
    · intro h; exact avoid (-1) 2 1 (by decide) (by linarith only [h,xx,vv])
  · refine ⟨?_,?_,?_⟩
    · intro h; exact avoid 3 13 0 (by decide) (by linarith only [h,aa,dd,xx,vv])
    · intro h; exact avoid 5 (-7) (-6) (by decide) (by linarith only [h,aa,dd,xx])
    · intro h; exact avoid 1 1 (-2) (by decide) (by linarith only [h,aa,dd,vv])

/-- The near-axis sector has no extra congruence on the coordinates. -/
theorem class_nineteen {p : ℕ} (hp : p.Prime) (large : 11 < p) (cl : p%24=19) {m n : ℤ}
    (repr : (p:ℤ)=m^2+3*n^2) (narrow : 3*|m| < n) :
    ∃ t z : ℕ × ℕ × ℕ, Admissible p t ∧ Admissible p z ∧ t≠z ∧ f p t=f p z := by
  have p4 : (p:ZMod 4)=3 := by rw [←ZMod.natCast_mod p 4,show p%4=3 by omega]; rfl
  have p3 : (p:ZMod 3)=1 := by rw [←ZMod.natCast_mod p 3,show p%3=1 by omega]; rfl
  have e₄ := congrArg (fun z : ℤ => (z:ZMod 4)) repr
  push_cast at e₄
  rw [p4] at e₄
  have t₄ : ∀ a b : ZMod 4, 3=a^2+3*b^2 → 2*a=0 := by decide
  have even : 2 ∣ m := by
    have h : (4:ℤ) ∣ 2*m := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (by push_cast; exact t₄ _ _ e₄)
    omega
  have e₃ := congrArg (fun z : ℤ => (z:ZMod 3)) repr
  push_cast at e₃
  rw [p3] at e₃
  have t₃ : ∀ a b : ZMod 3, 1=a^2+3*b^2 → b*(a+b)=0 ∨ b*(-a+b)=0 := by decide
  rcases t₃ _ _ e₃ with h|h
  · exact oriented hp (by omega) repr even ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast; exact h)) narrow
  · apply oriented hp (by omega) (m:= -m) (n:=n) (by simpa only [neg_sq] using repr) (dvd_neg.mpr even)
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      push_cast; exact h
    · simpa only [abs_neg] using narrow


theorem remaining {p : ℕ} (hp : p.Prime) (large : 11 < p) (cl : p%24=19)
    (miss : ¬ ∃ t z : ℕ × ℕ × ℕ, Admissible p t ∧ Admissible p z ∧ t≠z ∧ f p t=f p z)
    {m n : ℤ} (repr : (p:ℤ)=m^2+3*n^2) : |n| ≤ 3*|m| := by
  apply le_of_not_gt
  intro wide
  apply miss
  exact class_nineteen hp large cl (m:=m) (n:=|n|) (by simpa only [sq_abs] using repr) wide

end EisensteinProjection

namespace RealSixProjection
open OMA.S_mo_315313

private theorem ordered {P a d x v R H S : ℤ}
    (rr : 0 < R) (rs : 0 ≤ H) (ss : 0 ≤ S)
    (pp : 1312*P=371296*R+44608*H+1312*S) (aa : 1312*a= -29640*R-3288*H-66*S)
    (dd : 1312*d=200468*R+23948*H+689*S) (xx : 1312*x= -71668*R-6560*H-123*S)
    (vv : 1312*v=167608*R+20008*H+574*S) :
    -P < -(a+d) ∧ -(a+d) < -(x+v) ∧ -(x+v) < x ∧ x < a ∧ a < 0 ∧
      0 < v ∧ v < d ∧ d < P := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [rr,rs,ss,pp,aa,dd,xx,vv]

private theorem conditions {P a d x v : ℤ}
    (chain : -P < -(a+d) ∧ -(a+d) < -(x+v) ∧ -(x+v) < x ∧ x < a ∧ a < 0 ∧
      0 < v ∧ v < d ∧ d < P) :
    (|-(a+d)|<P ∧ |a|<P ∧ |d|<P ∧ |-(x+v)|<P ∧ |x|<P ∧ |v|<P) ∧
    (-(a+d)≠0 ∧ a≠0 ∧ d≠0 ∧ -(x+v)≠0 ∧ x≠0 ∧ v≠0) ∧
    (-(a+d)≠a ∧ -(a+d)≠d ∧ a≠d ∧ -(x+v)≠x ∧ -(x+v)≠v ∧ x≠v) ∧
    (-(a+d)≠ -(x+v) ∧ -(a+d)≠x ∧ -(a+d)≠v) := by
  simp only [abs_lt]; omega

set_option maxHeartbeats 800000 in
/-- In the real norm cone already forced in the class-19 residual, two slope
classes modulo 328 always give explicit integral triples. -/
theorem sector {p : ℕ} (hp : p.Prime) {m n : ℤ} (repr : (p:ℤ)=m^2-6*n^2)
    (np : 0 < n) (wide : 17*n ≤ m) (congr : 328 ∣ m-143*n ∨ 328 ∣ m-199*n) :
    ∃ t z : ℕ × ℕ × ℕ, Admissible p t ∧ Admissible p z ∧ t≠z ∧ f p t=f p z := by
  let B := 5*(m^2+6*n^2)-24*m*n
  let Y := 2*(m^2+6*n^2)-10*m*n
  let a := (-66*m^2-1044*m*n+7182*n^2)/1312
  let d := (689*m^2+522*m*n-7527*n^2)/1312
  let x := (-123*m^2-2378*m*n+4305*n^2)/1312
  let v := (574*m^2+492*m*n-6642*n^2)/1312
  have ints : (-66*m^2-1044*m*n+7182*n^2)%1312=0 ∧ (689*m^2+522*m*n-7527*n^2)%1312=0 ∧
      (-123*m^2-2378*m*n+4305*n^2)%1312=0 ∧ (574*m^2+492*m*n-6642*n^2)%1312=0 := by
    rcases congr with ⟨q,h⟩|⟨q,h⟩
    · have e : m=143*n+328*q := by omega
      rw [e]; refine ⟨?_,?_,?_,?_⟩ <;> ring_nf <;> omega
    · have e : m=199*n+328*q := by omega
      rw [e]; refine ⟨?_,?_,?_,?_⟩ <;> ring_nf <;> omega
  obtain ⟨ia,idg,ix,iv⟩ := ints
  have aa : 1312*a= -66*m^2-1044*m*n+7182*n^2 := by dsimp only [a]; omega
  have dd : 1312*d=689*m^2+522*m*n-7527*n^2 := by dsimp only [d]; omega
  have xx : 1312*x= -123*m^2-2378*m*n+4305*n^2 := by dsimp only [x]; omega
  have vv : 1312*v=574*m^2+492*m*n-6642*n^2 := by dsimp only [v]; omega
  have ad : a+2*d=p := by linarith only [aa,dd,repr]
  have norm : B^2-6*Y^2=(p:ℤ)^2 := by dsimp only [B,Y]; rw [repr]; ring
  have eq₁ : 64*v=41*((p:ℤ)-B)+96*Y := by dsimp only [B,Y]; linarith only [vv,repr]
  have eq₂ : 8*(2*x+v)= -16*B+41*Y := by dsimp only [B,Y]; linarith only [xx,vv]
  have eq₃ : 41*a= -87*v+36*(p:ℤ) := by linarith only [aa,vv,repr]
  have normQ : (B:ℚ)^2-6*(Y:ℚ)^2=(p:ℚ)^2 := by exact_mod_cast norm
  have firstQ : 64*(v:ℚ)=41*((p:ℚ)-B)+96*Y := by exact_mod_cast eq₁
  have secondQ : 8*(2*(x:ℚ)+v)= -16*B+41*Y := by exact_mod_cast eq₂
  have anchorQ : 41*(a:ℚ)= -87*v+36*(p:ℚ) := by exact_mod_cast eq₃
  let s := m-17*n
  have sn : 0 ≤ s := by dsimp only [s]; omega
  have mf : m=17*n+s := by dsimp only [s]; ring
  have chain := ordered (P:=(p:ℤ)) (a:=a) (d:=d) (x:=x) (v:=v)
    (sq_pos_of_pos np) (mul_nonneg np.le sn) (sq_nonneg s)
    (by rw [repr,mf]; ring) (by rw [aa,mf]; ring) (by rw [dd,mf]; ring)
    (by rw [xx,mf]; ring) (by rw [vv,mf]; ring)
  obtain ⟨bounds,nonzero,distinct,separate⟩ := conditions chain
  refine PellProjection.collision hp (D:= -6) (U:=23/41) (V:=8/41) (B:=(B:ℚ)) (Y:=(Y:ℚ))
    (a:=a) (d:=d) (x:=x) (v:=v) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ad bounds nonzero distinct separate
  · linarith only [normQ]
  · linarith only [firstQ]
  · linarith only [secondQ]
  · linarith only [anchorQ]


/-- Any surviving class-19 prime admits a representative in the old forced
cone, and this same representative must miss both slope classes. -/
theorem class_nineteen {p : ℕ} (hp : p.Prime) (large : 11 < p) (cl : p%24=19) :
    (∃ t z : ℕ × ℕ × ℕ, Admissible p t ∧ Admissible p z ∧ t≠z ∧ f p t=f p z) ∨
    ∃ m n : ℤ, 0 < n ∧ 17*n < m ∧ (m+n)%6=0 ∧ (p:ℤ)=m^2-6*n^2 ∧
      20*m*n ≤ m^2+39*n^2 ∧ ¬(328 ∣ m-143*n ∨ 328 ∣ m-199*n) := by
  rcases FactorEight.residual_norm hp large cl with done|⟨m,n,np,wide,c,rep,quad⟩
  · exact Or.inl done
  by_cases hit : 328 ∣ m-143*n ∨ 328 ∣ m-199*n
  · exact Or.inl (sector hp rep np wide.le hit)
  · exact Or.inr ⟨m,n,np,wide,c,rep,quad,hit⟩

end RealSixProjection

namespace QuadraticNormBox

theorem short_vector {p : ℕ} (hp : p.Prime) (large : 11 < p) (r : ZMod p) :
    ∃ x y : ℤ, (x:ZMod p)=r*y ∧ (x≠0 ∨ y≠0) ∧ x^2<(p:ℤ) ∧ y^2<(p:ℤ) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let A := Nat.sqrt p
  have lo : A^2<p := by
    have e := Nat.sqrt_le' p
    change A^2≤p at e
    apply lt_of_le_of_ne e
    intro same
    have div : A ∣ p := ⟨A,by simpa only [pow_two] using same.symm⟩
    rcases (Nat.dvd_prime hp).mp div with h|h
    · rw [h] at same
      norm_num at same
      omega
    · rw [h] at same
      nlinarith only [same,Nat.mul_le_mul_right p hp.two_le,large]
  let f (z : Fin (A+1) × Fin (A+1)) : ZMod p := (z.1.val:ZMod p)-r*z.2.val
  have count : p<(A+1)*(A+1) := by simpa only [A,pow_two] using Nat.lt_succ_sqrt' p
  obtain ⟨a,b,neq,hit⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa [ZMod.card] using count)
  let x : ℤ := (a.1.val:ℤ)-b.1.val
  let y : ℤ := (a.2.val:ℤ)-b.2.val
  have bound (u v : Fin (A+1)) : ((u.val:ℤ)-v.val)^2<(p:ℤ) := by
    have l := u.isLt
    have h := v.isLt
    have e : (A:ℤ)^2<p := by exact_mod_cast lo
    nlinarith only [e,mul_nonneg (show 0≤(A:ℤ)-((u.val:ℤ)-v.val) by omega)
      (show 0≤(A:ℤ)+((u.val:ℤ)-v.val) by omega)]
  refine ⟨x,y,?_,?_,bound _ _,bound _ _⟩
  · dsimp [x,y]; dsimp [f] at hit; push_cast; linear_combination hit
  · by_contra! zero
    obtain ⟨hx,hy⟩ := zero
    dsimp only [x,y] at hx hy
    exact neq (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

end QuadraticNormBox

namespace ImaginarySix

/-- Every prime in the remaining class 5 has a representation by the other
reduced form of discriminant -24. The pigeonhole proof only needs the
four possible positive multiples below 5p. -/
theorem represent {p : ℕ} (hp : p.Prime) (large : 11 < p) (cl : p%24=5) :
    ∃ m n : ℤ, (p:ℤ)=2*m^2+3*n^2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨s,hs⟩ := TripleCollisions.exists_sq_six hp large (Or.inl cl)
  obtain ⟨i,hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p:=p)).2 (by omega)
  have ii : i^2= -1 := by simpa only [pow_two] using hi.symm
  have tn : (2:ZMod p) ≠ 0 := by
    change ((2:ℕ):ZMod p)≠0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  let r := s*i/2
  have rr : 2*r^2+3=0 := by
    dsimp only [r]
    rw [div_pow,mul_pow,hs,ii]
    field_simp
    ring
  obtain ⟨x,y,xy,nz,xb,yb⟩ := QuadraticNormBox.short_vector hp large r
  have zero : ((2*x^2+3*y^2:ℤ):ZMod p)=0 := by
    push_cast
    rw [xy,mul_pow]
    linear_combination (y:ZMod p)^2*rr
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp zero
  have pos : 0<2*x^2+3*y^2 := by
    rcases nz with h|h
    · nlinarith only [sq_pos_of_ne_zero h,sq_nonneg y]
    · nlinarith only [sq_pos_of_ne_zero h,sq_nonneg x]
  have pp : 0<(p:ℤ) := by exact_mod_cast hp.pos
  have kl : 0<k := pos_of_mul_pos_right (hk ▸ pos) pp.le
  have kh : k<5 := by
    by_contra! bad
    nlinarith only [mul_le_mul_of_nonneg_left bad pp.le,xb,yb,hk]
  rcases (show k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with h|h|h|h <;> rw [h] at hk
  · exact ⟨x,y,by simpa using hk.symm⟩
  · have e := congrArg (fun z : ℤ => (z:ZMod 3)) hk
    push_cast at e
    rw [← ZMod.natCast_mod p 3,show p%3=2 by omega] at e
    exact False.elim ((by decide : ∀ a b : ZMod 3, 2*a^2+3*b^2≠2*2) _ _ e)
  · have mod9 : (p*3)%9=6 := by omega
    have e := congrArg (fun z : ℤ => (z:ZMod 9)) hk
    push_cast at e
    have t : (p:ZMod 9)*3=6 := by
      rw [←Nat.cast_ofNat (R:=ZMod 9) (n:=3),←Nat.cast_mul,←ZMod.natCast_mod (p*3) 9,mod9]
      rfl
    rw [t] at e
    exact False.elim ((by decide : ∀ a b : ZMod 9, 2*a^2+3*b^2≠6) _ _ e)
  · have e := congrArg (fun z : ℤ => (z:ZMod 4)) hk
    push_cast at e
    have ev : ∀ a b c : ZMod 4, 2*a^2+3*b^2=c*4 → 2*a=0 ∧ 2*b=0 := by decide
    obtain ⟨u,v⟩ := ev _ _ _ e
    have half (z : ℤ) (hz : 2*(z:ZMod 4)=0) : 2 ∣ z := by
      have : (4:ℤ) ∣ 2*z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (by push_cast; exact hz)
      omega
    obtain ⟨m,hm⟩ := half x u
    obtain ⟨n,hn⟩ := half y v
    exact ⟨m,n,by rw [hm,hn] at hk; linarith only [hk]⟩

end ImaginarySix

namespace EisensteinNorm

theorem represent {p : ℕ} (hp : p.Prime) (large : 11 < p) (cl : p%24=19) :
    ∃ m n : ℤ, (p:ℤ)=m^2+3*n^2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨s,hs⟩ := TripleCollisions.exists_sq_six hp large (Or.inr cl)
  obtain ⟨i,hi⟩ := (ZMod.exists_sq_eq_neg_two_iff (p:=p) (by omega)).2 (Or.inr (by omega))
  have ii : i^2= -2 := by simpa only [pow_two] using hi.symm
  have tn : (2:ZMod p) ≠ 0 := by
    change ((2:ℕ):ZMod p)≠0
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  let r := s*i/2
  have rr : r^2+3=0 := by
    dsimp only [r]; rw [div_pow,mul_pow,hs,ii]; field_simp; ring
  obtain ⟨x,y,xy,nz,xb,yb⟩ := QuadraticNormBox.short_vector hp large r
  have zero : ((x^2+3*y^2:ℤ):ZMod p)=0 := by
    push_cast; rw [xy,mul_pow]; linear_combination (y:ZMod p)^2*rr
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp zero
  have pos : 0<x^2+3*y^2 := by
    rcases nz with h|h
    · nlinarith only [sq_pos_of_ne_zero h,sq_nonneg y]
    · nlinarith only [sq_pos_of_ne_zero h,sq_nonneg x]
  have pp : 0<(p:ℤ) := by exact_mod_cast hp.pos
  have kl : 0<k := pos_of_mul_pos_right (hk ▸ pos) pp.le
  have kh : k<4 := by
    by_contra! bad
    nlinarith only [mul_le_mul_of_nonneg_left bad pp.le,xb,yb,hk]
  rcases (show k=1 ∨ k=2 ∨ k=3 by omega) with h|h|h <;> rw [h] at hk
  · exact ⟨x,y,by simpa using hk.symm⟩
  · have e := congrArg (fun z : ℤ => (z:ZMod 4)) hk
    push_cast at e
    rw [←ZMod.natCast_mod p 4,show p%4=3 by omega] at e
    exact False.elim ((by decide : ∀ a b : ZMod 4, a^2+3*b^2≠3*2) _ _ e)
  · have e := congrArg (fun z : ℤ => (z:ZMod 3)) hk
    push_cast at e
    have v : ∀ a b c : ZMod 3, a^2+3*b^2=c*3 → a=0 := by decide
    obtain ⟨w,hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (v _ _ _ e)
    change x=3*w at hw
    exact ⟨y,w,by rw [hw] at hk; linarith only [hk]⟩

end EisensteinNorm

namespace SixFormProjection
open OMA.S_mo_315313

private theorem regular {p : ℕ} (hp : p.Prime) (large : 11 < p) {m n : ℤ}
    (repr : (p:ℤ)=2*m^2+3*n^2) (np : 0 < n) (a b c : ℤ)
    (div : (2*c-3*a)^2+6*b^2 ∣ 2*3^3*5^3*7^3) : a*m^2+b*m*n+c*n^2≠0 := by
  intro bad
  have : Fact p.Prime := ⟨hp⟩
  have small : n<(p:ℤ) := by nlinarith only [repr,sq_nonneg m,sq_nonneg (n-1),np]
  have nz : (n:ZMod p)≠0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun h => (not_le_of_gt small) (Int.le_of_dvd np h)
  have e₁ : 2*(m:ZMod p)^2+3*(n:ZMod p)^2=0 := by
    simpa using congrArg (fun i : ℤ => (i:ZMod p)) repr.symm
  have e₂ : (a:ZMod p)*m^2+b*m*n+c*n^2=0 := by
    simpa using congrArg (fun i : ℤ => (i:ZMod p)) bad
  have eq : 2*(b:ZMod p)*m+(2*c-3*(a:ZMod p))*n=0 := by
    apply (mul_eq_zero.mp (show (n:ZMod p)*(2*(b:ZMod p)*m+(2*c-3*(a:ZMod p))*n)=0 from
      by linear_combination 2*e₂-(a:ZMod p)*e₁)).resolve_left nz
  have det : (p:ℤ) ∣ (2*c-3*a)^2+6*b^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    apply (mul_eq_zero.mp (show ((2*(c:ZMod p)-3*a)^2+6*(b:ZMod p)^2)*(n:ZMod p)^2=0 from
      by linear_combination ((2*(c:ZMod p)-3*a)*n-2*b*m)*eq+2*(b:ZMod p)^2*e₁)).resolve_right
    exact pow_ne_zero _ nz
  have tot : p ∣ 2*3^3*5^3*7^3 := by exact_mod_cast dvd_trans det div
  have no (v : ℕ) (h₁ : 0<v) (h₂ : v<p) (k : ℕ) : ¬p∣v^k :=
    fun dv => Nat.not_dvd_of_pos_of_lt h₁ h₂ (hp.dvd_of_dvd_pow dv)
  rcases hp.dvd_mul.mp tot with t|t
  · rcases hp.dvd_mul.mp t with t|t
    · rcases hp.dvd_mul.mp t with t|t
      · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<p) t
      · exact no 3 (by decide) (by omega) 3 t
    · exact no 5 (by decide) (by omega) 3 t
  · exact no 7 (by decide) (by omega) 3 t

set_option maxHeartbeats 800000 in
/-- A single strict angular inequality in the positive representation
p = 2m² + 3n² suffices throughout the class 5 modulo 24. -/
theorem sector {p : ℕ} (hp : p.Prime) (large : 11 < p) (cl : p%24=5) {m n : ℤ}
    (repr : (p:ℤ)=2*m^2+3*n^2) (mp : 0 < m) (np : 0 < n)
    (cone : 13*m^2+9*n^2<28*m*n) :
    ∃ t z : ℕ × ℕ × ℕ, Admissible p t ∧ Admissible p z ∧ t≠z ∧ f p t=f p z := by
  have p8 : (p:ZMod 8)=5 := by rw [←ZMod.natCast_mod p 8,show p%8=5 by omega]; rfl
  have e := congrArg (fun i : ℤ => (i:ZMod 8)) repr
  push_cast at e
  rw [p8] at e
  have parity : ∀ u v : ZMod 8, 5=2*u^2+3*v^2 → 4*(u-1)=0 ∧ 4*(v-1)=0 := by decide
  have odd (z : ℤ) (h : 4*((z:ZMod 8)-1)=0) : ∃ j : ℤ, z=2*j+1 := by
    have : (8:ℤ)∣4*(z-1) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp (by push_cast; exact h)
    exact ⟨z/2,by omega⟩
  obtain ⟨j,hj⟩ := odd m (parity _ _ e).1
  obtain ⟨k,hk⟩ := odd n (parity _ _ e).2
  let B := 3*n^2-2*m^2
  let Y := -2*m*n
  let v := m^2-4*m*n
  let x := (-5*m^2+m*n+6*n^2)/2
  let a := -15*m^2+28*m*n-12*n^2
  let d := (17*m^2-28*m*n+15*n^2)/2
  have aa : a= -15*m^2+28*m*n-12*n^2 := rfl
  have dd : 2*d=17*m^2-28*m*n+15*n^2 := by dsimp only [d]; rw [hj,hk]; ring_nf; omega
  have xx : 2*x= -5*m^2+m*n+6*n^2 := by dsimp only [x]; rw [hj,hk]; ring_nf; omega
  have vv : v=m^2-4*m*n := rfl
  have ad : a+2*d=p := by linarith only [aa,dd,repr]
  have pp : (0:ℤ)<p := by omega
  have norm : B^2+6*Y^2=(p:ℤ)^2 := by dsimp only [B,Y]; rw [repr]; ring
  have first : (p:ℤ)-4*v=B-8*Y := by dsimp only [B,Y]; linarith only [repr,vv]
  have second : 2*(2*x+v)=4*B+3*Y := by dsimp only [B,Y]; linarith only [xx,vv]
  have anchor : a= -7*v-4*(p:ℤ) := by linarith only [aa,vv,repr]
  have firstQ : (p:ℚ)-4*v=B-8*Y := by exact_mod_cast first
  have secondQ : 2*(2*(x:ℚ)+v)=4*B+3*Y := by exact_mod_cast second
  have anchorQ : (a:ℚ)= -7*v-4*p := by exact_mod_cast anchor
  have low : n<3*m := by
    by_contra! h
    nlinarith only [cone,sq_nonneg (n-3*m),mul_nonneg mp.le (sub_nonneg.mpr h),sq_pos_of_pos mp]
  have high : m<2*n := by
    by_contra! h
    nlinarith only [cone,sq_nonneg (m-2*n),mul_nonneg np.le (sub_nonneg.mpr h),sq_pos_of_pos np]
  have alo : -(p:ℤ)<a := by linarith only [repr,aa,cone]
  have ahi : a<(p:ℤ) := by nlinarith only [aa,repr,sq_nonneg (m-n),sq_pos_of_pos mp,sq_pos_of_pos np]
  have xlo : -(p:ℤ)<x := by nlinarith only [xx,repr,mul_pos (show 0<4*n-m by omega) (show 0 < m+3*n by omega)]
  have xhi : x<(p:ℤ) := by nlinarith only [xx,repr,mul_pos mp (show 0<9*m-n by omega)]
  have vlo : -(p:ℤ)<v := by nlinarith only [vv,repr,sq_nonneg (m-n),sq_pos_of_pos mp,sq_pos_of_pos np]
  have vhi : v<(p:ℤ) := by nlinarith only [vv,repr,mul_pos (show 0 < m+n by omega) (show 0 < m+3*n by omega)]
  have slo : -(p:ℤ)<x+v := by nlinarith only [xx,vv,repr,mul_pos (show 0<3*n-m by omega) (show 0<4*n-m by omega)]
  have shi : x+v<(p:ℤ) := by nlinarith only [xx,vv,repr,mul_pos mp (show 0 < m+n by omega)]
  have avoid := regular hp large repr np
  refine OrientedProjection.collision hp (D:=6) (U:=3) (V:=2/3) (K:=1) (L:=4/3)
    (B:=(B:ℚ)) (Y:=(Y:ℚ)) (a:=a) (d:=d) (x:=x) (v:=v) (by norm_num) (by norm_num) ?_
    (by norm_num) ?_ ?_ ?_ ad ?_ ?_ ?_ ?_
  · exact_mod_cast norm
  · linarith only [firstQ]
  · linarith only [secondQ]
  · linarith only [anchorQ]
  · simp only [abs_lt]
    refine ⟨⟨?_,?_⟩,⟨alo,ahi⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨xlo,xhi⟩,⟨vlo,vhi⟩⟩
      <;> linarith only [pp,ad,alo,ahi,slo,shi]
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro h; exact avoid 13 (-28) 9 (by decide) (by linarith only [h,aa,dd])
    · intro h; exact avoid (-15) 28 (-12) (by decide) (by linarith only [h,aa])
    · intro h; exact avoid 17 (-28) 15 (by decide) (by linarith only [h,dd])
    · intro h; exact avoid 3 7 (-6) (by decide) (by linarith only [h,xx,vv])
    · intro h; exact avoid (-5) 1 6 (by decide) (by linarith only [h,xx])
    · intro h; exact avoid 1 (-4) 0 (by decide) (by linarith only [h,vv])
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro h; exact avoid 43 (-84) 33 (by decide) (by linarith only [h,aa,dd])
    · intro h
      linarith only [h,ad,pp]
    · intro h; exact avoid (-47) 84 (-39) (by decide) (by linarith only [h,aa,dd])
    · intro h; exact avoid 4 3 (-6) (by decide) (by linarith only [h,xx,vv])
    · intro h; exact avoid 1 15 (-6) (by decide) (by linarith only [h,xx,vv])
    · intro h; exact avoid (-7) 9 6 (by decide) (by linarith only [h,xx,vv])
  · refine ⟨?_,?_,?_⟩
    · intro h; exact avoid 2 (-7) 3 (by decide) (by linarith only [h,aa,dd,xx,vv])
    · intro h; exact avoid 18 (-29) 3 (by decide) (by linarith only [h,aa,dd,xx])
    · intro h; exact avoid 11 (-20) 9 (by decide) (by linarith only [h,aa,dd,vv])

end SixFormProjection

namespace ReducedForms

/-- One of two complementary quadratic fields splits at every residual prime. -/
theorem complementary {p : ℕ} (hp : p.Prime) (large : 11<p)
    (cl : p%24=5 ∨ p%24=19) (d : ℤ) :
    IsSquare ((-d:ℤ):ZMod p) ∨ IsSquare ((-(2*d):ℤ):ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases sq : IsSquare ((-d:ℤ):ZMod p)
  · exact Or.inl sq
  right
  have two : ¬IsSquare ((2:ℤ):ZMod p) := by
    push_cast
    rw [ZMod.exists_sq_eq_two_iff (by omega : p≠2)]; omega
  have eq : legendreSym p (-(2*d))=1 := by
    rw [show -(2*d)=2*(-d) by ring,legendreSym.mul,
      (legendreSym.eq_neg_one_iff p (a:=2)).2 two,(legendreSym.eq_neg_one_iff p (a:=-d)).2 sq]
    decide
  by_contra missing
  have h := (legendreSym.eq_neg_one_iff p (a:=-(2*d))).2 missing
  omega

private theorem reduce_aux {D P : ℤ} (pos : 0<D) (k : ℕ) :
    ∀ a b c m n : ℤ, a.toNat=k → 0<a → a*c-b^2=D →
      P=a*m^2+2*b*m*n+c*n^2 →
    ∃ A B C M N : ℤ, 0<A ∧ 2*|B|≤A ∧ A≤C ∧ A*C-B^2=D ∧
      P=A*M^2+2*B*M*N+C*N^2 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a b c m n size ap det val
    let q := (b+a/2)/a
    let r := b-a*q
    let t := c-2*b*q+a*q^2
    have modq := Int.mul_ediv_add_emod (b+a/2) a
    change a*q+(b+a/2)%a=b+a/2 at modq
    have lo := Int.emod_nonneg (b+a/2) ap.ne'
    have hi := Int.emod_lt_of_pos (b+a/2) ap
    have width : 2*|r|≤a := by
      rcases abs_choice r with h|h <;> rw [h] <;> dsimp only [r] <;> omega
    have det' : a*t-r^2=D := by dsimp only [t,r]; linear_combination det
    have val' : P=a*(m+q*n)^2+2*r*(m+q*n)*n+t*n^2 := by
      dsimp only [r,t]; linear_combination val
    by_cases sorted : a≤t
    · exact ⟨a,r,t,m+q*n,n,ap,width,sorted,det',val'⟩
    have tp : 0<t := by
      by_contra! h
      nlinarith only [det',pos,sq_nonneg r,mul_nonpos_of_nonneg_of_nonpos ap.le h]
    have smaller : t.toNat<k := by omega
    apply ih t.toNat smaller t r a n (m+q*n) rfl tp
    · linear_combination det'
    · linear_combination val'

/-- Gauss reduction in the special case of a represented prime. -/
theorem of_square {p : ℕ} (hp : p.Prime) {D : ℤ} (pos : 0<D)
    (split : IsSquare ((-D:ℤ):ZMod p)) :
    ∃ a b c m n : ℤ, 0<a ∧ 2*|b|≤a ∧ a≤c ∧ 3*a^2≤4*D ∧
      a*c-b^2=D ∧ (p:ℤ)=a*m^2+2*b*m*n+c*n^2 := by
  obtain ⟨r,hr⟩ := split
  have : Fact p.Prime := ⟨hp⟩
  let x : ℤ := r.val
  have root : ((x^2+D:ℤ):ZMod p)=0 := by
    dsimp only [x]; push_cast
    rw [ZMod.natCast_zmod_val]
    push_cast at hr
    linear_combination -hr
  obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp root
  obtain ⟨a,b,c,m,n,ap,wide,order,det,rep⟩ :=
    reduce_aux (P:=(p:ℤ)) pos p (p:ℤ) x t 1 0 (by simp) (by exact_mod_cast hp.pos)
      (by linarith only [ht]) (by ring)
  have w2 : (2*|b|)^2≤a^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr wide)
      (show 0≤a+2*|b| by have e:=abs_nonneg b; omega)]
  rw [mul_pow,sq_abs] at w2
  exact ⟨a,b,c,m,n,ap,wide,order,by nlinarith only [w2,det,mul_le_mul_of_nonneg_left order ap.le],det,rep⟩


private theorem five_forms {p : ℕ} (hp : p.Prime) (h : IsSquare ((-5:ℤ):ZMod p)) :
    ∃ m n : ℤ, (p:ℤ)=m^2+5*n^2 ∨ (p:ℤ)=2*m^2+2*m*n+3*n^2 := by
  obtain ⟨a,b,c,m,n,ap,w,_,bound,det,eq⟩ := of_square hp (D:=5) (by decide) h
  have ah : a≤2 := by nlinarith only [bound,sq_nonneg (a-3)]
  have bl := neg_abs_le b
  have bh := le_abs_self b
  rcases (show a=1 ∨ a=2 by omega) with e|e <;> rw [e] at w det eq
  · have eb : b=0 := by omega
    rw [eb] at det eq
    have ec : c=5 := by linarith only [det]
    exact ⟨m,n,Or.inl (by rw [ec] at eq; linear_combination eq)⟩
  · rcases (show b= -1 ∨ b=0 ∨ b=1 by omega) with eb|eb|eb <;> rw [eb] at det eq
    · have ec : c=3 := by linarith only [det]
      exact ⟨-m,n,Or.inr (by rw [ec] at eq; linear_combination eq)⟩
    · norm_num at det; omega
    · have ec : c=3 := by linarith only [det]
      exact ⟨m,n,Or.inr (by rw [ec] at eq; linear_combination eq)⟩

private theorem ten_forms {p : ℕ} (hp : p.Prime) (h : IsSquare ((-10:ℤ):ZMod p)) :
    ∃ m n : ℤ, (p:ℤ)=m^2+10*n^2 ∨ (p:ℤ)=2*m^2+5*n^2 := by
  obtain ⟨a,b,c,m,n,ap,w,_,bound,det,eq⟩ := of_square hp (D:=10) (by decide) h
  have ah : a≤3 := by nlinarith only [bound,sq_nonneg (a-4)]
  have bl := neg_abs_le b
  have bh := le_abs_self b
  rcases (show a=1 ∨ a=2 ∨ a=3 by omega) with e|e|e <;> rw [e] at w det eq
  · have eb : b=0 := by omega
    rw [eb] at det eq
    have ec : c=10 := by linarith only [det]
    exact ⟨m,n,Or.inl (by rw [ec] at eq; linear_combination eq)⟩
  · rcases (show b= -1 ∨ b=0 ∨ b=1 by omega) with eb|eb|eb <;> rw [eb] at det eq
    · norm_num at det; omega
    · have ec : c=5 := by linarith only [det]
      exact ⟨m,n,Or.inr (by rw [ec] at eq; linear_combination eq)⟩
    · norm_num at det; omega
  · rcases (show b= -1 ∨ b=0 ∨ b=1 by omega) with eb|eb|eb <;> rw [eb] at det
      <;> norm_num at det <;> omega

theorem common_forms {p : ℕ} (hp : p.Prime) (large : 11<p) (cl : p%24=5 ∨ p%24=19) :
    (p%24=5 ∧ ∃ m n : ℤ, (p:ℤ)=m^2+5*n^2 ∨ (p:ℤ)=2*m^2+5*n^2) ∨
    (p%24=19 ∧ ∃ m n : ℤ, (p:ℤ)=2*m^2+2*m*n+3*n^2 ∨ (p:ℤ)=m^2+10*n^2) := by
  have lifted (q : ℕ) {m n : ℤ} (a b c : ℤ) (eq : (p:ℤ)=a*m^2+b*m*n+c*n^2) :
      ((p%q:ℕ):ZMod q)=(a:ZMod q)*m^2+b*m*n+c*n^2 := by
    rw [ZMod.natCast_mod]; simpa using congrArg (fun i : ℤ => (i:ZMod q)) eq
  rcases complementary hp large cl 5 with e|e
  · obtain ⟨m,n,rep|rep⟩ := five_forms hp e
    · left
      refine ⟨?_,m,n,Or.inl rep⟩
      rcases cl with h|h
      · exact h
      · have t := lifted 4 1 0 5 (m:=m) (n:=n) (by linarith only [rep])
        rw [show p%4=3 by omega] at t
        exact False.elim ((by decide : ∀ x y : ZMod 4, 3≠1*x^2+0*x*y+5*y^2) _ _ t)
    · right
      refine ⟨?_,m,n,Or.inl rep⟩
      rcases cl with h|h
      · have t := lifted 4 2 2 3 rep
        rw [show p%4=1 by omega] at t
        exact False.elim ((by decide : ∀ x y : ZMod 4, 1≠2*x^2+2*x*y+3*y^2) _ _ t)
      · exact h
  · have h10 : IsSquare ((-10:ℤ):ZMod p) := by norm_num at e ⊢; exact e
    obtain ⟨m,n,rep|rep⟩ := ten_forms hp h10
    · right
      refine ⟨?_,m,n,Or.inr rep⟩
      rcases cl with h|h
      · have t := lifted 8 1 0 10 (m:=m) (n:=n) (by linarith only [rep])
        rw [show p%8=5 by omega] at t
        exact False.elim ((by decide : ∀ x y : ZMod 8, 5≠1*x^2+0*x*y+10*y^2) _ _ t)
      · exact h
    · left
      refine ⟨?_,m,n,Or.inr rep⟩
      rcases cl with h|h
      · exact h
      · have t := lifted 8 2 0 5 (m:=m) (n:=n) (by linarith only [rep])
        rw [show p%8=3 by omega] at t
        exact False.elim ((by decide : ∀ x y : ZMod 8, 3≠2*x^2+0*x*y+5*y^2) _ _ t)

end ReducedForms

namespace FiveNormSector
open OMA.S_mo_315313

theorem regular {p : ℕ} (hp : p.Prime) (large : 11<p) {m n k D : ℤ}
    (rep : k*p=m^2+D*n^2) (np : 0 < n) (small : n<(p:ℤ)) (a b c : ℤ)
    (div : (c-D*a)^2+D*b^2 ∣ 2^9*3^7*5^2*7^3) : a*m^2+b*m*n+c*n^2≠0 := by
  intro bad
  have : Fact p.Prime := ⟨hp⟩
  have nz : (n:ZMod p)≠0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun h => (not_le_of_gt small) (Int.le_of_dvd np h)
  have e₁ : (m:ZMod p)^2+(D:ZMod p)*(n:ZMod p)^2=0 := by
    simpa using congrArg (fun i : ℤ => (i:ZMod p)) rep.symm
  have e₂ : (a:ZMod p)*m^2+b*m*n+c*n^2=0 := by
    simpa using congrArg (fun i : ℤ => (i:ZMod p)) bad
  have eq : (b:ZMod p)*m+(c-(D:ZMod p)*(a:ZMod p))*n=0 := by
    apply (mul_eq_zero.mp (show (n:ZMod p)*((b:ZMod p)*m+(c-(D:ZMod p)*(a:ZMod p))*n)=0 from
      by linear_combination e₂-(a:ZMod p)*e₁)).resolve_left nz
  have det : (p:ℤ) ∣ (c-D*a)^2+D*b^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    apply (mul_eq_zero.mp (show (((c:ZMod p)-D*a)^2+D*(b:ZMod p)^2)*(n:ZMod p)^2=0 from
      by linear_combination (((c:ZMod p)-D*a)*n-b*m)*eq+(b:ZMod p)^2*e₁)).resolve_right
    exact pow_ne_zero _ nz
  have tot : p ∣ 2^9*3^7*5^2*7^3 := by exact_mod_cast dvd_trans det div
  have no (v e : ℕ) (lo : 0<v) (hi : v<p) : ¬p∣v^e :=
    fun h => Nat.not_dvd_of_pos_of_lt lo hi (hp.dvd_of_dvd_pow h)
  rcases hp.dvd_mul.mp tot with t|t
  · rcases hp.dvd_mul.mp t with t|t
    · rcases hp.dvd_mul.mp t with t|t
      · exact no 2 9 (by decide) (by omega) t
      · exact no 3 7 (by decide) (by omega) t
    · exact no 5 2 (by decide) (by omega) t
  · exact no 7 3 (by decide) (by omega) t

theorem bounds {P a d x v : ℤ} (ad : a+2*d=P) (pp : 0 < P)
    (a₁ : -P<a) (a₂ : a<P) (x₁ : -P<x) (x₂ : x<P) (v₁ : -P<v) (v₂ : v<P)
    (s₁ : -P<x+v) (s₂ : x+v<P) :
    |-(a+d)|<P ∧ |a|<P ∧ |d|<P ∧ |-(x+v)|<P ∧ |x|<P ∧ |v|<P := by
  simp only [abs_lt]
  exact ⟨⟨by omega,by omega⟩,⟨a₁,a₂⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨x₁,x₂⟩,⟨v₁,v₂⟩⟩

set_option maxHeartbeats 900000 in
theorem principal {p : ℕ} (hp : p.Prime) (large : 11<p) {m n : ℤ}
    (rep : (p:ℤ)=m^2+5*n^2) (mp : 0 < m) (np : 0 < n)
    (cut : 7*m^2 < 9*m*n+n^2) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  let a := -15*m^2+18*m*n-3*n^2
  let d := 8*m^2-9*m*n+4*n^2
  let x := -m^2-3*m*n+4*n^2
  let v := m^2-2*m*n-3*n^2
  have aa : a= -15*m^2+18*m*n-3*n^2 := rfl
  have dd : d=8*m^2-9*m*n+4*n^2 := rfl
  have xx : x= -m^2-3*m*n+4*n^2 := rfl
  have vv : v=m^2-2*m*n-3*n^2 := rfl
  have ad : a+2*d=p := by linarith only [aa,dd,rep]
  have pp : (0:ℤ)<p := by omega
  have hi : m<2*n := by
    by_contra! h
    nlinarith only [cut,sq_nonneg (m-2*n),mul_nonneg np.le (sub_nonneg.mpr h),sq_pos_of_pos np]
  have avoid := regular hp large (D:=5) (k:=1) (by simpa using rep : 1*(p:ℤ)=m^2+5*n^2) np
    (by nlinarith only [rep,sq_nonneg m,sq_nonneg (n-1),np])
  apply SignedAnchor.make hp a d x v ad
  · apply bounds ad pp
    · linarith only [rep,aa,cut]
    · nlinarith only [rep,aa,sq_nonneg (4*m-2*n),sq_nonneg (m-n),sq_pos_of_pos np,sq_pos_of_pos mp]
    · nlinarith only [rep,xx,mul_pos np (show 0<3*n-m by omega)]
    · nlinarith only [rep,xx,mul_pos (show 0<2*m+n by omega) (show 0 < m+n by omega)]
    · nlinarith only [rep,vv,sq_nonneg (m-n),sq_pos_of_pos mp,sq_pos_of_pos np]
    · nlinarith only [rep,vv,mul_pos np (show 0 < m+4*n by omega)]
    · nlinarith only [rep,xx,vv,mul_pos (show 0<2*n-m by omega) (show 0<3*n-m by omega)]
    · nlinarith only [rep,xx,vv,mul_pos (show 0 < m+n by omega) (show 0 < m+4*n by omega)]
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro h; exact avoid 7 (-9) (-1) (by decide) (by linarith only [h,aa,dd])
    · intro h; exact avoid (-5) 6 (-1) (by decide) (by linarith only [h,aa])
    · intro h; exact avoid 8 (-9) 4 (by decide) (by linarith only [h,dd])
    · intro h; exact avoid 0 5 (-1) (by decide) (by linarith only [h,xx,vv])
    · intro h; exact avoid (-1) (-3) 4 (by decide) (by linarith only [h,xx])
    · intro h; exact avoid 1 (-2) (-3) (by decide) (by linarith only [h,vv])
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro h; exact avoid 22 (-27) 2 (by decide) (by linarith only [h,aa,dd])
    · intro h; linarith only [h,ad,pp]
    · intro h; exact avoid (-23) 27 (-7) (by decide) (by linarith only [h,aa,dd])
    · intro h; exact avoid 1 8 (-5) (by decide) (by linarith only [h,xx,vv])
    · intro h; exact avoid (-1) 7 2 (by decide) (by linarith only [h,xx,vv])
    · intro h; exact avoid (-2) (-1) 7 (by decide) (by linarith only [h,xx,vv])
  · refine ⟨?_,?_,?_⟩
    · intro h; exact avoid 1 (-2) 0 (by decide) (by linarith only [h,aa,dd,xx,vv])
    · intro h; exact avoid 8 (-6) (-5) (by decide) (by linarith only [h,aa,dd,xx])
    · intro h; exact avoid 6 (-7) 2 (by decide) (by linarith only [h,aa,dd,vv])
  · dsimp only [a,x,v]; rw [rep]; ring

set_option maxHeartbeats 900000 in
theorem nonprincipal {p : ℕ} (hp : p.Prime) (large : 11<p) {m n : ℤ}
    (rep : 2*(p:ℤ)=m^2+5*n^2) (mp : 0 < m) (np : 0 < n)
    (cut : 5*m^2+43*n^2<36*m*n) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  have e := congrArg (fun i : ℤ => (i:ZMod 2)) rep
  push_cast at e
  have same : ∀ u v w : ZMod 2, 2*w=u^2+5*v^2 → u-v=0 := by decide
  obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (m-n) 2).mp (by push_cast; exact same _ _ _ e)
  change m-n=2*j at hj
  have mj : m=2*j+n := by omega
  let a := -12*j^2+24*j*n-9*n^2
  let d := 7*j^2-11*j*n+6*n^2
  let x := 2*j^2+3*j*n-2*n^2
  let v := -4*j*n-n^2
  have aa : a= -3*m^2+18*m*n-24*n^2 := by dsimp only [a]; rw [mj]; ring
  have dd : 4*d=7*m^2-36*m*n+53*n^2 := by dsimp only [d]; rw [mj]; ring
  have xx : 2*x=m^2+m*n-6*n^2 := by dsimp only [x]; rw [mj]; ring
  have vv : v=n^2-2*m*n := by dsimp only [v]; rw [mj]; ring
  have pj : (p:ℤ)=2*j^2+2*j*n+3*n^2 := by rw [mj] at rep; linarith only [rep]
  have ad : a+2*d=p := by linarith only [aa,dd,rep]
  have pp : (0:ℤ)<p := by omega
  have hi : m<7*n := by
    by_contra! h
    nlinarith only [cut,sq_nonneg (m-7*n),mul_nonneg np.le (sub_nonneg.mpr h),sq_pos_of_pos np]
  have lo : n < m := by
    by_contra! h
    nlinarith only [cut,mul_nonneg np.le (sub_nonneg.mpr h),sq_nonneg m,sq_pos_of_pos np]
  have avoid := regular hp large (D:=5) rep np (by nlinarith only [rep,sq_nonneg m,sq_nonneg (n-1),np])
  apply SignedAnchor.make hp a d x v ad
  · apply bounds ad pp
    · linarith only [rep,aa,cut]
    · nlinarith only [rep,aa,sq_nonneg (7*m-18*n),sq_pos_of_pos np]
    · nlinarith only [rep,xx,mul_pos (show 0<2*m-n by omega) (show 0 < m+n by omega)]
    · nlinarith only [rep,xx,mul_pos np (show 0<11*n-m by omega)]
    · nlinarith only [rep,vv,sq_nonneg (m-2*n),sq_pos_of_pos np]
    · nlinarith only [rep,vv,mul_pos (show 0 < m+n by omega) (show 0 < m+3*n by omega)]
    · nlinarith only [rep,xx,vv,mul_pos (show 0<2*m-n by omega) (sub_pos.mpr lo)]
    · nlinarith only [rep,xx,vv,mul_pos np (show 0 < m+3*n by omega)]
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro h; exact avoid 5 (-36) 43 (by decide) (by linarith only [h,aa,dd])
    · intro h; exact avoid (-1) 6 (-8) (by decide) (by linarith only [h,aa])
    · intro h; exact avoid 7 (-36) 53 (by decide) (by linarith only [h,dd])
    · intro h; exact avoid (-1) 3 4 (by decide) (by linarith only [h,xx,vv])
    · intro h; exact avoid 1 1 (-6) (by decide) (by linarith only [h,xx])
    · intro h; exact avoid 0 (-2) 1 (by decide) (by linarith only [h,vv])
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro h; exact avoid 17 (-108) 139 (by decide) (by linarith only [h,aa,dd])
    · intro h; linarith only [h,ad,pp]
    · intro h; exact avoid (-19) 108 (-149) (by decide) (by linarith only [h,aa,dd])
    · intro h; exact avoid (-1) 1 5 (by decide) (by linarith only [h,xx,vv])
    · intro h; exact avoid (-1) 7 2 (by decide) (by linarith only [h,xx,vv])
    · intro h; exact avoid 1 5 (-8) (by decide) (by linarith only [h,xx,vv])
  · refine ⟨?_,?_,?_⟩
    · intro h; exact avoid 1 (-6) 5 (by decide) (by linarith only [h,aa,dd,xx,vv])
    · intro h; exact avoid 3 (-38) 55 (by decide) (by linarith only [h,aa,dd,xx])
    · intro h; exact avoid 5 (-28) 39 (by decide) (by linarith only [h,aa,dd,vv])
  · dsimp only [a,x,v]; rw [pj]; ring

end FiveNormSector

namespace SevenNormSector
open OMA.S_mo_315313

theorem represent {p : ℕ} (hp : p.Prime) (large : 11<p) (split : IsSquare ((-7:ℤ):ZMod p)) :
    ∃ m n : ℤ, (p:ℤ)=m^2+7*n^2 := by
  obtain ⟨a,b,c,m,n,ap,w,_,bound,det,eq⟩ := ReducedForms.of_square hp (D:=7) (by decide) split
  have ah : a≤3 := by nlinarith only [bound,sq_nonneg (a-4)]
  have bl := neg_abs_le b
  have bh := le_abs_self b
  have op := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  rcases (show a=1 ∨ a=2 ∨ a=3 by omega) with h|h|h <;> rw [h] at w det eq
  · have zero : b=0 := by omega
    rw [zero] at det eq
    have ec : c=7 := by linarith only [det]
    exact ⟨m,n,by rw [ec] at eq; linear_combination eq⟩
  · rcases (show b= -1 ∨ b=0 ∨ b=1 by omega) with eb|eb|eb <;> rw [eb] at det eq
    · have ec : c=4 := by linarith only [det]
      rw [ec] at eq
      ring_nf at eq
      omega
    · norm_num at det; omega
    · have ec : c=4 := by linarith only [det]
      rw [ec] at eq
      ring_nf at eq
      omega
  · rcases (show b= -1 ∨ b=0 ∨ b=1 by omega) with eb|eb|eb <;> rw [eb] at det <;> norm_num at det <;> omega

set_option maxHeartbeats 900000 in
theorem outer {p : ℕ} (hp : p.Prime) (large : 11<p) {m n : ℤ}
    (rep : (p:ℤ)=m^2+7*n^2) (mp : 0 < m) (np : 0 < n) (cut : 2*m^2<3*m*n+n^2) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  let a := -9*m^2+12*m*n-3*n^2
  let d := 5*m^2-6*m*n+5*n^2
  let x := -m^2-4*m*n+5*n^2
  let v := m^2-2*m*n-3*n^2
  have aa : a= -9*m^2+12*m*n-3*n^2 := rfl
  have dd : d= 5*m^2-6*m*n+5*n^2 := rfl
  have xx : x= -m^2-4*m*n+5*n^2 := rfl
  have vv : v= m^2-2*m*n-3*n^2 := rfl
  have pp : (0:ℤ)<p := by omega
  have ad : a+2*d=p := by linarith only [aa,dd,rep]
  have avoid := FiveNormSector.regular hp large (D:=7) (k:=1) (by simpa using rep : 1*(p:ℤ)=m^2+7*n^2) np
    (by nlinarith only [rep,sq_nonneg m,sq_nonneg (n-1),np])
  have hi : m<2*n := by
    by_contra! h
    nlinarith only [cut,sq_nonneg (m-2*n),mul_nonneg np.le (sub_nonneg.mpr h),sq_pos_of_pos np]
  apply SignedAnchor.make hp a d x v ad
  · apply FiveNormSector.bounds ad pp
    · linarith only [rep,aa,cut]
    · nlinarith only [rep,aa,sq_nonneg (m-n),sq_pos_of_pos mp,sq_pos_of_pos np]
    · nlinarith only [rep,xx,mul_pos np (show 0<3*n-m by omega)]
    · nlinarith only [rep,xx,sq_pos_of_pos (show 0 < m+n by omega)]
    · nlinarith only [rep,vv,sq_nonneg (m-n),sq_pos_of_pos mp,sq_pos_of_pos np]
    · nlinarith only [rep,vv,mul_pos np (show 0 < m+5*n by omega)]
    · nlinarith only [rep,xx,vv,sq_pos_of_pos (show 0<3*n-m by omega)]
    · nlinarith only [rep,xx,vv,mul_pos (show 0 < m+n by omega) (show 0 < m+5*n by omega)]
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro h; exact avoid 2 (-3) (-1) (by decide) (by linarith only [h,aa,dd])
    · intro h; exact avoid (-3) 4 (-1) (by decide) (by linarith only [h,aa])
    · intro h; exact avoid 5 (-6) 5 (by decide) (by linarith only [h,dd])
    · intro h; exact avoid 0 3 (-1) (by decide) (by linarith only [h,xx,vv])
    · intro h; exact avoid (-1) (-4) 5 (by decide) (by linarith only [h,xx])
    · intro h; exact avoid 1 (-2) (-3) (by decide) (by linarith only [h,vv])
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro h; exact avoid 13 (-18) 1 (by decide) (by linarith only [h,aa,dd])
    · intro h; linarith only [h,ad,pp]
    · intro h; exact avoid (-7) 9 (-4) (by decide) (by linarith only [h,aa,dd])
    · intro h; exact avoid 1 10 (-7) (by decide) (by linarith only [h,xx,vv])
    · intro h; exact avoid (-1) 8 1 (by decide) (by linarith only [h,xx,vv])
    · intro h; exact avoid (-1) (-1) 4 (by decide) (by linarith only [h,xx,vv])
  · refine ⟨?_,?_,?_⟩
    · intro h; exact avoid 1 (-3) 0 (by decide) (by linarith only [h,aa,dd,xx,vv])
    · intro h; exact avoid 5 (-2) (-7) (by decide) (by linarith only [h,aa,dd,xx])
    · intro h; exact avoid 3 (-4) 1 (by decide) (by linarith only [h,aa,dd,vv])
  · dsimp only [a,x,v]; rw [rep]; ring

set_option maxHeartbeats 900000 in
theorem inner {p : ℕ} (hp : p.Prime) (large : 11<p) {m n : ℤ}
    (rep : (p:ℤ)=m^2+7*n^2) (mp : 0 < m) (np : 0 < n) (cut : m^2+19*n^2<12*m*n) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  let a := -3*m^2+24*m*n-45*n^2
  let d := 2*m^2-12*m*n+26*n^2
  let x := m^2-9*n^2
  let v := 4*n^2-4*m*n
  have aa : a= -3*m^2+24*m*n-45*n^2 := rfl
  have dd : d= 2*m^2-12*m*n+26*n^2 := rfl
  have xx : x= m^2-9*n^2 := rfl
  have vv : v= 4*n^2-4*m*n := rfl
  have pp : (0:ℤ)<p := by omega
  have ad : a+2*d=p := by linarith only [aa,dd,rep]
  have avoid := FiveNormSector.regular hp large (D:=7) (k:=1) (by simpa using rep : 1*(p:ℤ)=m^2+7*n^2) np
    (by nlinarith only [rep,sq_nonneg m,sq_nonneg (n-1),np])
  have lo : n < m := by
    by_contra! h
    nlinarith only [cut,sq_nonneg m,sq_pos_of_pos np,mul_nonneg np.le (sub_nonneg.mpr h)]
  apply SignedAnchor.make hp a d x v ad
  · apply FiveNormSector.bounds ad pp
    · linarith only [rep,aa,cut]
    · nlinarith only [rep,aa,sq_nonneg (m-3*n),sq_pos_of_pos np]
    · nlinarith only [rep,xx,mul_pos (sub_pos.mpr lo) (show 0 < m+n by omega)]
    · nlinarith only [rep,xx,sq_pos_of_pos np]
    · nlinarith only [rep,vv,sq_nonneg (m-2*n),sq_pos_of_pos np]
    · nlinarith only [rep,vv,mul_pos (show 0 < m+n by omega) (show 0 < m+3*n by omega)]
    · nlinarith only [rep,xx,vv,sq_pos_of_pos (sub_pos.mpr lo)]
    · nlinarith only [rep,xx,vv,mul_pos np (show 0 < m+3*n by omega)]
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro h; exact avoid 1 (-12) 19 (by decide) (by linarith only [h,aa,dd])
    · intro h; exact avoid (-1) 8 (-15) (by decide) (by linarith only [h,aa])
    · intro h; exact avoid 1 (-6) 13 (by decide) (by linarith only [h,dd])
    · intro h; exact avoid (-1) 4 5 (by decide) (by linarith only [h,xx,vv])
    · intro h; exact avoid 1 0 (-9) (by decide) (by linarith only [h,xx])
    · intro h; exact avoid 0 (-1) 1 (by decide) (by linarith only [h,vv])
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro h; exact avoid 1 (-9) 16 (by decide) (by linarith only [h,aa,dd])
    · intro h; linarith only [h,ad,pp]
    · intro h; exact avoid (-5) 36 (-71) (by decide) (by linarith only [h,aa,dd])
    · intro h; exact avoid (-1) 2 7 (by decide) (by linarith only [h,xx,vv])
    · intro h; exact avoid (-1) 8 1 (by decide) (by linarith only [h,xx,vv])
    · intro h; exact avoid 1 4 (-13) (by decide) (by linarith only [h,xx,vv])
  · refine ⟨?_,?_,?_⟩
    · intro h; exact avoid 1 (-8) 7 (by decide) (by linarith only [h,aa,dd,xx,vv])
    · intro h; exact avoid 0 (-3) 7 (by decide) (by linarith only [h,aa,dd,xx])
    · intro h; exact avoid 1 (-8) 15 (by decide) (by linarith only [h,aa,dd,vv])
  · dsimp only [a,x,v]; rw [rep]; ring

end SevenNormSector

namespace ComplementaryFrontier
open OMA.S_mo_315313

private theorem positive_legs {p d : ℕ} (hp : p.Prime) (one : 1<d) (small : d<p)
    {m n : ℤ} (rep : (p:ℤ)=m^2+d*n^2) : 0 < |m| ∧ 0 < |n| := by
  constructor
  · apply abs_pos.mpr
    intro em
    have dv : (d:ℤ)∣p := ⟨n^2,by simpa [em] using rep⟩
    have h : d∣p := by exact_mod_cast dv
    rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  · apply abs_pos.mpr
    intro en
    have eq : (p:ℤ)=m*m := by simpa [en,pow_two] using rep
    have sq : p=m.natAbs*m.natAbs := by simpa [Int.natAbs_mul] using congrArg Int.natAbs eq
    exact (Nat.prime_iff.mp hp).not_isSquare ⟨_,sq⟩

theorem five {p : ℕ} (hp : p.Prime) (large : 11<p) (cls : p%24=5)
    (miss : ¬∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t) :
    (∃ m n : ℤ, (p:ℤ)=m^2+5*n^2 ∧ 9 * |m| * |n|+n^2 ≤ 7*m^2) ∨
      (∃ m n : ℤ, (p:ℤ)=2*m^2+5*n^2) := by
  rcases ReducedForms.common_forms hp large (Or.inl cls) with ⟨_,m,n,rep|rep⟩|⟨bad,_⟩
  · left
    refine ⟨m,n,rep,le_of_not_gt ?_⟩
    intro hit
    obtain ⟨m0,n0⟩ := positive_legs (d:=5) hp (by decide) (by omega) (by simpa using rep)
    apply miss (FiveNormSector.principal hp large (m:=|m|) (n:=|n|)
      (by simpa only [sq_abs] using rep) m0 n0 (by simpa only [sq_abs] using hit))
  · exact Or.inr ⟨m,n,rep⟩
  · omega

theorem nineteen {p : ℕ} (hp : p.Prime) (large : 11<p) (cls : p%24=19)
    (miss : ¬∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t) :
    (∃ m n : ℤ, 2*(p:ℤ)=m^2+5*n^2 ∧ 36 * |m| * |n| ≤ 5*m^2+43*n^2) ∨
      (∃ m n : ℤ, (p:ℤ)=m^2+10*n^2) := by
  rcases ReducedForms.common_forms hp large (Or.inr cls) with ⟨bad,_⟩|⟨_,j,n,rep|rep⟩
  · omega
  · let m := 2*j+n
    have eq : 2*(p:ℤ)=m^2+5*n^2 := by dsimp only [m]; linear_combination 2*rep
    left
    refine ⟨m,n,eq,le_of_not_gt ?_⟩
    intro hit
    have m0 : m≠0 := by intro h; rw [h] at hit; simp at hit; nlinarith only [hit,sq_nonneg n]
    have n0 : n≠0 := by intro h; rw [h] at hit; simp at hit; nlinarith only [hit,sq_nonneg m]
    exact miss (FiveNormSector.nonprincipal hp large (m:=|m|) (n:=|n|)
      (by simpa only [sq_abs] using eq) (abs_pos.mpr m0) (abs_pos.mpr n0)
      (by simpa only [sq_abs] using hit))
  · exact Or.inr ⟨j,n,rep⟩

theorem seven {p : ℕ} (hp : p.Prime) (large : 11<p)
    (miss : ¬∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t)
    (split : IsSquare ((-7:ℤ):ZMod p)) :
    ∃ m n : ℤ, 0 < m ∧ 0 < n ∧ (p:ℤ)=m^2+7*n^2 ∧
      3*m*n+n^2≤2*m^2 ∧ 12*m*n ≤ m^2+19*n^2 := by
  obtain ⟨m,n,rep⟩ := SevenNormSector.represent hp large split
  obtain ⟨m0,n0⟩ := positive_legs (d:=7) hp (by decide) (by omega) (by simpa using rep)
  have eq : (p:ℤ) = |m| ^ 2 + 7 * |n| ^ 2 := by simpa only [sq_abs] using rep
  exact ⟨|m|,|n|,m0,n0,eq,le_of_not_gt (fun h => miss (SevenNormSector.outer hp large eq m0 n0 h)),
    le_of_not_gt (fun h => miss (SevenNormSector.inner hp large eq m0 n0 h))⟩

end ComplementaryFrontier

namespace OMA.R_mo_315313_R1
open OMA.S_mo_315313

/-- Class 5 has a representation by the nonprincipal form of discriminant −24.
The same coordinates must lie outside the interval cut out by the new construction. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 11 < p → p%24=5 →
  ((∃ m n : ℤ, (p:ℤ)=m^2+5*n^2 ∧ 9 * |m| * |n|+n^2 ≤ 7*m^2) ∨
    (∃ m n : ℤ, (p:ℤ)=2*m^2+5*n^2)) →
  (IsSquare ((-7:ℤ):ZMod p) → ∃ m n : ℤ, 0 < m ∧ 0 < n ∧ (p:ℤ)=m^2+7*n^2 ∧
    3*m*n+n^2≤2*m^2 ∧ 12*m*n ≤ m^2+19*n^2) →
  (∃ B Y : ℤ, 0<Y ∧ Y<B ∧ B<p ∧ 3*B^2-2*Y^2=(p:ℤ)^2 ∧ B%3=(-(p:ℤ))%3) →
  (∃ m n : ℤ, (p:ℤ)=2*m^2+3*n^2 ∧ 28 * |m| * |n| ≤ 13*m^2+9*n^2) →
  (∃ m n : ℕ, p=m^2+n^2) →
  (∀ m n : ℕ, p=m^2+n^2 → (p:ℤ)≤3*abs (|(m:ℤ)^2-(n:ℤ)^2| - 2*(m:ℤ)*n)) →
  (∀ m n : ℕ, p=m^2+n^2 → let y := 2*(m:ℤ)*n
    5*(2*abs ((m:ℤ)^2-(n:ℤ)^2)+(if (y-(p:ℤ))%3=0 then y else -y)) ≤ 8*(p:ℤ)) →
  (∀ o w : ℤ, (p:ℤ)=o^2+4*w^2 → Odd w → Odd o → 0 < w → 3*w ≤ o → 4*w < o) →
  ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t

/-- Class 19 must miss the imaginary rotations for D=2 and D=3 in addition
to a constraint on a representative of the real quadratic norm. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 11 < p → p%24=19 →
  ((∃ m n : ℤ, 2*(p:ℤ)=m^2+5*n^2 ∧ 36 * |m| * |n| ≤ 5*m^2+43*n^2) ∨
    (∃ m n : ℤ, (p:ℤ)=m^2+10*n^2)) →
  (IsSquare ((-7:ℤ):ZMod p) → ∃ m n : ℤ, 0 < m ∧ 0 < n ∧ (p:ℤ)=m^2+7*n^2 ∧
    3*m*n+n^2≤2*m^2 ∧ 12*m*n ≤ m^2+19*n^2) →
  (∃ x z : ℤ, 0<z ∧ 17*z<x ∧ (x+z)%6=0 ∧
    (p:ℤ)=x^2-6*z^2 ∧ 20*x*z≤x^2+39*z^2 ∧ ¬(328∣x-143*z ∨ 328∣x-199*z)) →
  (∃ m n : ℤ, (p:ℤ)=m^2+2*n^2) →
  (∃ m n : ℤ, (p:ℤ)=m^2+3*n^2) →
  (∀ m n : ℤ, (p:ℤ)=m^2+2*n^2 → (p:ℤ)≤9*|m^2-2*n^2+2*(m*n)|) →
  (∀ m n : ℤ, (p:ℤ)=m^2+3*n^2 → 15 ∣ |m^2-3*n^2+8*(m*n)| →
    (p:ℤ)≤4*|m^2-3*n^2+8*(m*n)|) →
  (∀ m n : ℤ, (p:ℤ)=m^2+3*n^2 → |n|≤3*|m|) →
  (∀ m n : ℤ, (p:ℤ)=m^2+2*n^2 → m%30=7 → n%30=21 → 0 < n → 4*n ≤ m → 13*n < 3*m) →
  ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t

theorem main : H1 → H2 → type_of% @OMA.S_mo_315313.main := by
  intro five nineteen p hp large
  rcases CollisionFrontier.alternatives hp large with solved|⟨cls,real,repr,angular⟩|⟨cls,real,repr,angular⟩
  · exact solved
  · by_contra miss
    apply miss
    obtain ⟨m,n,form⟩ := ImaginarySix.represent hp large cls
    have cut : 28 * |m| * |n| ≤ 13*m^2+9*n^2 := by
      by_contra! hit
      have m0 : m≠0 := by
        intro zero
        rw [zero] at hit
        simp at hit
        nlinarith only [hit,sq_nonneg n]
      have n0 : n≠0 := by
        intro zero
        rw [zero] at hit
        simp at hit
        nlinarith only [hit,sq_nonneg m]
      exact miss (SixFormProjection.sector hp large cls (m:=|m|) (n:=|n|)
        (by simpa only [sq_abs] using form) (abs_pos.mpr m0) (abs_pos.mpr n0)
        (by simpa only [sq_abs] using hit))
    apply five p hp large cls (ComplementaryFrontier.five hp large cls miss)
      (ComplementaryFrontier.seven hp large miss) real ⟨m,n,form,cut⟩ repr angular
    · intro m n eq
      exact le_of_not_gt (fun h => miss (GaussianProjection.class_five hp large cls eq h))
    · intro o w eq ow oo wp lo
      exact lt_of_not_ge (fun hi => miss (SevenProjection.sector hp (by omega) eq ow oo wp lo hi))
  · by_contra miss
    apply miss
    have strong := (RealSixProjection.class_nineteen hp large cls).resolve_left miss
    apply nineteen p hp large cls (ComplementaryFrontier.nineteen hp large cls miss)
      (ComplementaryFrontier.seven hp large miss) strong repr (EisensteinNorm.represent hp large cls) angular
    · intro m n eq congr
      exact le_of_not_gt (fun h => miss (NineteenRotation.class_nineteen hp large cls eq congr h))
    · intro m n eq
      exact EisensteinProjection.remaining hp large cls miss eq
    · intro m n eq mr nr np lo
      exact lt_of_not_ge (fun hi => miss (NineteenPellSector.sector hp eq mr nr np lo hi))

end OMA.R_mo_315313_R1
