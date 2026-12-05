import OMAReductions.R_mo_207887_R1

/-!
# One-variable equations in groups of nilpotency class at most two

Collect a word in the integral Heisenberg group. For unknown (s,t,v)
its coordinates are a+d*s, b+d*t and c+l*s+m*t+d*v+k*s*t, where
2*k=d²-d. If d is nonzero, a solution modulo d² corrects to an
integral solution. If d=0 the last equation becomes linear and
Bézout's identity gives the lift. A homomorphism sends the two standard
generators to any pair commuting with its commutator. The same integer
triple therefore gives witnesses for every such pair in every group.
Credit @Oceanswave
-/


namespace WordHeisenberg
open OMA.S_mo_207887

/-- Coordinates of the integral or modular unitriangular group in dimension three. -/
structure Heis (R : Type) where
  x : R
  y : R
  z : R
  deriving Fintype

theorem Heis.ext {R : Type} {a b : Heis R} (x : a.x=b.x) (y : a.y=b.y)
    (z : a.z=b.z) : a=b := by
  cases a;cases b;cases x;cases y;cases z;rfl

instance {R : Type} [CommRing R] : Group (Heis R) where
  one := ⟨0,0,0⟩
  mul a b := ⟨a.x+b.x,a.y+b.y,a.z+b.z+a.x*b.y⟩
  inv a := ⟨-a.x,-a.y,-a.z+a.x*a.y⟩
  mul_assoc a b c := by
    apply Heis.ext
    · exact add_assoc ..
    · exact add_assoc ..
    · change a.z+b.z+a.x*b.y+c.z+(a.x+b.x)*c.y=a.z+(b.z+c.z+b.x*c.y)+a.x*(b.y+c.y)
      ring
  one_mul a := by
    apply Heis.ext
    · exact zero_add _
    · exact zero_add _
    · change 0+a.z+0*a.y=a.z;ring
  mul_one a := by
    apply Heis.ext
    · exact add_zero _
    · exact add_zero _
    · change a.z+0+a.x*0=a.z;ring
  inv_mul_cancel a := by
    apply Heis.ext
    · exact neg_add_cancel _
    · exact neg_add_cancel _
    · change -a.z+a.x*a.y+a.z+-a.x*a.y=0;ring

private theorem mul_coords {R : Type} [CommRing R] (p q : Heis R) :
    p*q=⟨p.x+q.x,p.y+q.y,p.z+q.z+p.x*q.y⟩ := rfl
private theorem inv_coords {R : Type} [CommRing R] (p : Heis R) :
    p⁻¹=⟨-p.x,-p.y,-p.z+p.x*p.y⟩ := rfl

def A (R : Type) [CommRing R] : Heis R := ⟨1,0,0⟩
def B (R : Type) [CommRing R] : Heis R := ⟨0,1,0⟩

theorem map_eval {G H : Type} [Group G] [Group H] (f : G →* H)
    (w : FreeGroup (Fin 3)) (x y z : G) :
    f (eval w x y z)=eval w (f x) (f y) (f z) := by
  change (f.comp (FreeGroup.lift ![x,y,z])) w = _
  congr 1
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp

structure Coeff where
  a : ℤ
  b : ℤ
  d : ℤ
  c : ℤ
  l : ℤ
  m : ℤ
  k : ℤ

def Coeff.value (P : Coeff) (s t v : ℤ) : Heis ℤ :=
  ⟨P.a+P.d*s,P.b+P.d*t,P.c+P.l*s+P.m*t+P.d*v+P.k*s*t⟩

private theorem collected (w : FreeGroup (Fin 3)) : ∃ P : Coeff,
    2*P.k=P.d^2-P.d ∧ ∀ s t v : ℤ, eval w (A ℤ) (B ℤ) ⟨s,t,v⟩ = P.value s t v := by
  induction w using FreeGroup.induction_on with
  | C1 =>
    refine ⟨⟨0,0,0,0,0,0,0⟩,by decide,?_⟩
    intro s t v
    simp [eval,Coeff.value];rfl
  | of i =>
    fin_cases i
    · refine ⟨⟨1,0,0,0,0,0,0⟩,by decide,?_⟩
      intro s t v;simp [eval,A,Coeff.value]
    · refine ⟨⟨0,1,0,0,0,0,0⟩,by decide,?_⟩
      intro s t v;simp [eval,B,Coeff.value]
    · refine ⟨⟨0,0,1,0,0,0,0⟩,by decide,?_⟩
      intro s t v;simp [eval,Coeff.value]
  | inv_of j ih =>
    let x := FreeGroup.of j
    obtain ⟨p,hp,h⟩ := ih
    refine ⟨⟨-p.a,-p.b,-p.d,-p.c+p.a*p.b,-p.l+p.d*p.b,-p.m+p.a*p.d,-p.k+p.d^2⟩,?_,?_⟩
    · dsimp;linear_combination -hp
    · intro s t v
      rw [show eval x⁻¹ (A ℤ) (B ℤ) ⟨s,t,v⟩=(eval x (A ℤ) (B ℤ) ⟨s,t,v⟩)⁻¹ from map_inv _ _,h]
      rw [inv_coords];apply Heis.ext <;> dsimp [Coeff.value] <;> ring
  | mul x y ih ij =>
    obtain ⟨p,hp,h⟩ := ih
    obtain ⟨q,hq,g⟩ := ij
    refine ⟨⟨p.a+q.a,p.b+q.b,p.d+q.d,p.c+q.c+p.a*q.b,p.l+q.l+p.d*q.b,
      p.m+q.m+p.a*q.d,p.k+q.k+p.d*q.d⟩,?_,?_⟩
    · dsimp;linear_combination hp+hq
    · intro s t v
      rw [show eval (x*y) (A ℤ) (B ℤ) ⟨s,t,v⟩ =
        eval x (A ℤ) (B ℤ) ⟨s,t,v⟩ * eval y (A ℤ) (B ℤ) ⟨s,t,v⟩ from map_mul _ _ _,h,g]
      rw [mul_coords];apply Heis.ext <;> dsimp [Coeff.value] <;> ring

private def reduction (n : ℕ) : Heis ℤ →* Heis (ZMod n) where
  toFun p := ⟨p.x,p.y,p.z⟩
  map_one' := by apply Heis.ext <;> exact Int.cast_zero
  map_mul' p q := by rw [mul_coords,mul_coords];apply Heis.ext <;> push_cast <;> rfl

private theorem all_dvd_zero (x : ℤ) (h : ∀ n : ℕ, 0<n → (n:ℤ) ∣ x) : x=0 := by
  by_contra bad
  have k : x.natAbs+1 ≤ x.natAbs := Int.natAbs_le_of_dvd_ne_zero (h (x.natAbs+1) (by omega)) bad
  omega

private theorem linear_root (a b c : ℤ)
    (loc : ∀ n : ℕ, 0<n → ∃ s t : ℤ, (n:ℤ) ∣ c+a*s+b*t) :
    ∃ s t : ℤ, c+a*s+b*t=0 := by
  by_cases hg : a.gcd b=0
  · have eq := Int.gcd_eq_zero_iff.mp hg
    obtain ⟨rfl,rfl⟩ := eq
    refine ⟨0,0,?_⟩
    simp
    apply all_dvd_zero c
    intro n hn
    obtain ⟨s,t,h⟩ := loc n hn
    simpa using h
  · obtain ⟨s,t,h⟩ := loc (a.gcd b) (Nat.pos_of_ne_zero hg)
    have d : (a.gcd b:ℤ) ∣ c := by
      have h' := dvd_sub h (dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left a b) s)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) t))
      rwa [show c+a*s+b*t-(a*s+b*t)=c by ring] at h'
    obtain ⟨v,eq⟩ := d
    refine ⟨-(a.gcdA b)*v,-(a.gcdB b)*v,?_⟩
    linear_combination eq + v*(Int.gcd_eq_gcd_ab a b)

private theorem solve_collected (p : Coeff) (hk : 2*p.k=p.d^2-p.d)
    (loc : ∀ n : ℕ, 0<n → ∃ s t v : ℤ, (n:ℤ) ∣ (p.value s t v).x ∧
      (n:ℤ) ∣ (p.value s t v).y ∧ (n:ℤ) ∣ (p.value s t v).z) :
    ∃ s t v : ℤ, p.value s t v=1 := by
  by_cases hd : p.d=0
  · have k : p.k=0 := by rw [hd] at hk;omega
    have zero (n : ℕ) (hn : 0<n) : (n:ℤ) ∣ p.a ∧ (n:ℤ) ∣ p.b ∧
        ∃ s t : ℤ, (n:ℤ) ∣ p.c+p.l*s+p.m*t := by
      obtain ⟨s,t,v,h₁,h₂,h₃⟩ := loc n hn
      simp [Coeff.value,hd,k] at h₁ h₂ h₃
      exact ⟨h₁,h₂,s,t,h₃⟩
    have a : p.a=0 := all_dvd_zero p.a (fun n hn => (zero n hn).1)
    have b : p.b=0 := all_dvd_zero p.b (fun n hn => (zero n hn).2.1)
    obtain ⟨s,t,eq⟩ := linear_root p.l p.m p.c (fun n hn => (zero n hn).2.2)
    exact ⟨s,t,0,by simp [Coeff.value,a,b,hd,k,eq];rfl⟩
  · obtain ⟨s,t,v,h₁,h₂,h₃⟩ := loc (p.d.natAbs^2) (pow_pos (Int.natAbs_pos.mpr hd) _)
    have cast : ((p.d.natAbs^2:ℕ):ℤ)=p.d^2 := by simp [sq_abs]
    rw [cast] at h₁ h₂ h₃
    obtain ⟨i,hi⟩ := h₁
    obtain ⟨j,hj⟩ := h₂
    obtain ⟨k,hk'⟩ := h₃
    dsimp [Coeff.value] at hi hj hk'
    refine ⟨s-p.d*i,t-p.d*j,v-p.d*k+p.l*i+p.m*j+p.k*(s*j+t*i-p.d*i*j),?_⟩
    apply Heis.ext
    · change p.a+p.d*(s-p.d*i)=0;linear_combination hi
    · change p.b+p.d*(t-p.d*j)=0;linear_combination hj
    · change p.c+p.l*_+p.m*_+p.d*_+p.k*_*_=0;linear_combination hk'

/-- A one-variable word equation with the two standard Heisenberg generators
as coefficients has an integral solution if it has solutions in all finite
congruence quotients. -/
theorem integral_root (w : FreeGroup (Fin 3))
    (localRoots : ∀ n : ℕ, 0<n → ∃ v : Heis (ZMod n), eval w (A _) (B _) v=1) :
    ∃ v : Heis ℤ, eval w (A _) (B _) v=1 := by
  obtain ⟨p,hk,hp⟩ := collected w
  have localInt (n : ℕ) (hn : 0<n) : ∃ s t v : ℤ, (n:ℤ) ∣ (p.value s t v).x ∧
      (n:ℤ) ∣ (p.value s t v).y ∧ (n:ℤ) ∣ (p.value s t v).z := by
    let : NeZero n := ⟨hn.ne'⟩
    obtain ⟨z,hz⟩ := localRoots n hn
    let s : ℤ := z.x.val
    let t : ℤ := z.y.val
    let v : ℤ := z.z.val
    have lift : reduction n ⟨s,t,v⟩=z := by
      apply Heis.ext <;> simp [reduction,s,t,v]
    have h := congrArg (reduction n) (hp s t v)
    rw [map_eval,lift] at h
    have first : reduction n (A ℤ)=A _ := by apply Heis.ext <;> simp [reduction,A]
    have second : reduction n (B ℤ)=B _ := by apply Heis.ext <;> simp [reduction,B]
    rw [first,second,hz] at h
    refine ⟨s,t,v,?_,?_,?_⟩
    all_goals apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    · exact congrArg Heis.x h.symm
    · exact congrArg Heis.y h.symm
    · exact congrArg Heis.z h.symm
  obtain ⟨s,t,v,h⟩ := solve_collected p hk localInt
  exact ⟨_,(hp s t v).trans h⟩

end WordHeisenberg

namespace WordHeisenberg
open OMA.S_mo_207887
variable {G : Type} [Group G]

private theorem exchange (x y k : G) (xc : Commute x k) (yc : Commute y k)
    (rel : x*y=y*x*k) (i j : ℤ) :
    x^i*y^j=y^j*x^i*k^(i*j) := by
  have hy : MulAut.conj y⁻¹ x=x*k := by
    simp only [MulAut.conj_apply,inv_inv]
    calc y⁻¹*x*y = y⁻¹*(x*y) := by group
         _ = _ := by rw [rel];group
  have h := map_zpow (MulAut.conj y⁻¹) x i
  rw [hy,xc.mul_zpow] at h
  simp only [MulAut.conj_apply,inv_inv] at h
  have hxy : x^i*y=y*x^i*k^i := by
    calc x^i*y = y*(y⁻¹*x^i*y) := by group
         _ = _ := by rw [h];group
  have xi : Commute (x^i) (k^i) := (xc.zpow_left i).zpow_right i
  have hx : MulAut.conj (x^i) y=y*k^i := by
    rw [MulAut.conj_apply,hxy,mul_assoc y (x^i) (k^i),xi.eq];group
  have h' := map_zpow (MulAut.conj (x^i)) y j
  rw [hx,(yc.zpow_right i).mul_zpow,←zpow_mul] at h'
  simp only [MulAut.conj_apply] at h'
  calc x^i*y^j = (x^i*y^j*(x^i)⁻¹)*x^i := by group
       _ = _ := by rw [h',mul_assoc,(xc.zpow_left i |>.zpow_right (i*j)).symm.eq,mul_assoc]

private def realize (x y k : G) (xc : Commute x k) (yc : Commute y k)
    (rel : x*y=y*x*k) : Heis ℤ →* G where
  toFun p := y^p.y*x^p.x*k^p.z
  map_one' := by change y^(0:ℤ)*x^(0:ℤ)*k^(0:ℤ)=1;simp
  map_mul' p q := by
    change y^(p.y+q.y)*x^(p.x+q.x)*k^(p.z+q.z+p.x*q.y) =
      (y^p.y*x^p.x*k^p.z)*(y^q.y*x^q.x*k^q.z)
    have move : Commute (k^p.z) (y^q.y*x^q.x) :=
      ((yc.zpow_left q.y |>.zpow_right p.z).symm).mul_right ((xc.zpow_left q.x |>.zpow_right p.z).symm)
    have swap : Commute (k^(p.x*q.y)) (x^q.x) := (xc.zpow_left q.x |>.zpow_right _).symm
    symm
    calc (y^p.y*x^p.x*k^p.z)*(y^q.y*x^q.x*k^q.z) =
            y^p.y*x^p.x*(k^p.z*(y^q.y*x^q.x))*k^q.z := by group
         _ = y^p.y*(x^p.x*y^q.y)*x^q.x*k^p.z*k^q.z := by rw [move.eq];group
         _ = (y^p.y*y^q.y)*(x^p.x*x^q.x)*(k^(p.x*q.y)*k^p.z*k^q.z) := by
           rw [exchange x y k xc yc rel]
           calc _ = y^p.y*y^q.y*x^p.x*(k^(p.x*q.y)*x^q.x)*k^p.z*k^q.z := by group
                _ = _ := by rw [swap.eq];group
         _ = _ := by rw [←zpow_add,←zpow_add,←zpow_add,←zpow_add];congr 2 <;> ring

/-- If the equation holds in all finite groups, one triple of integral
exponents supplies witnesses for every pair with central commutator,
simultaneously in every group. -/
theorem class_two_word (w : FreeGroup (Fin 3))
    (localRoots : ∀ (F : Type) [Group F] [Finite F], ∀ x y : F, ∃ z : F, eval w x y z=1) :
    ∃ s t v : ℤ, ∀ (G : Type) [Group G] (x y : G),
      let k := x*y*x⁻¹*y⁻¹
      Commute x k → Commute y k → eval w x y (y^t*x^s*k^v)=1 := by
  obtain ⟨z,h⟩ := integral_root w (fun n hn => by
    let : NeZero n := ⟨hn.ne'⟩
    exact localRoots _ (A _) (B _))
  refine ⟨z.x,z.y,z.z,?_⟩
  intro G inst x y k xc yc
  have rel : x*y=y*x*k := by
    have eq : x*y=k*(y*x) := by dsimp [k];group
    exact eq.trans (yc.mul_left xc).symm.eq
  let f := realize x y k xc yc rel
  have ha : f (A ℤ)=x := by change y^(0:ℤ)*x^(1:ℤ)*k^(0:ℤ)=x;simp
  have hb : f (B ℤ)=y := by change y^(1:ℤ)*x^(0:ℤ)*k^(0:ℤ)=y;simp
  have eq := congrArg f h
  rw [map_eval,ha,hb,map_one] at eq
  exact eq

end WordHeisenberg


namespace WordCentralTest
open Matrix
open scoped MatrixGroups
private abbrev F := FreeGroup (Fin 2)
private abbrev M (R : Type) := Matrix (Fin 2) (Fin 2) R
private def gens {R : Type} [CommRing R] (t : R) : Fin 2 → SL(2,R) :=
  ![SpecialLinearGroup.transvection (zero_ne_one : (0:Fin 2)≠1) t,
    SpecialLinearGroup.transvection (one_ne_zero : (1:Fin 2)≠0) t]
private def integral (t : ℤ) := FreeGroup.lift (gens t)
private def reduce (n : ℕ) := SpecialLinearGroup.map (n:=Fin 2) (Int.castRingHom (ZMod n))
private theorem reduce_gens (t : ℤ) (n : ℕ) :
    (reduce n).comp (integral t)=FreeGroup.lift (gens (t:ZMod n)) := by
  apply FreeGroup.ext_hom
  intro i
  simp only [MonoidHom.comp_apply,integral,FreeGroup.lift_apply_of]
  apply Subtype.ext
  ext a b
  change (((gens t i).val a b:ℤ):ZMod n)=(gens (t:ZMod n) i).val a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [gens,SpecialLinearGroup.transvection_coe]
private theorem detect_integral (w : F) (ne : w≠1) (p : ℕ) (hp : 0<p) :
    ∃ t : ℤ, (p:ℤ) ∣ t ∧ integral t w≠1 := by
  let b := 5^w.toWord.length+3
  let n := p*b+1
  let t : ℤ := -4*(p:ℤ)*b
  have eq : (t:ZMod n)=4 := by
    have z := ZMod.natCast_self n
    change ((p*b+1:ℕ):ZMod n)=0 at z
    push_cast at z
    dsimp [t]
    push_cast
    linear_combination -4*z
  refine ⟨t,⟨-4*(b:ℤ),by dsimp [t];ring⟩,?_⟩
  intro one
  apply ne
  apply WordGirth.girth n w (by
    have ge : 1*b≤p*b := Nat.mul_le_mul_right b hp
    rw [one_mul] at ge
    dsimp [n];dsimp [b] at *;omega)
  change ((reduce n).comp (integral 4)) w=1
  have e := congrArg (reduce n) one
  change ((reduce n).comp (integral t)) w=reduce n 1 at e
  rw [reduce_gens,eq,map_one] at e
  simpa only [reduce_gens,Int.cast_ofNat] using e

private theorem reduce_criterion (n : ℕ) (g : SL(2,ℤ)) :
    reduce n g=1 ↔ ∀ i j, (n:ℤ) ∣ g.val i j-(1:M ℤ) i j := by
  have entries (i j : Fin 2) : (((1:M ℤ) i j:ℤ):ZMod n)=(1:M (ZMod n)) i j := by
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
  constructor
  · intro h i j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1
    rw [Int.cast_sub,entries,sub_eq_zero]
    exact congrArg (fun g : SL(2,ZMod n) => g.val i j) h
  · intro h
    apply Subtype.ext
    ext i j
    have v := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 (h i j)
    rw [Int.cast_sub,entries,sub_eq_zero] at v
    exact v

private theorem initial (p : ℕ) (t : ℤ) (div : (p:ℤ) ∣ t) (w : F) :
    reduce p (integral t w)=1 := by
  change ((reduce p).comp (integral t)) w=1
  rw [reduce_gens,(ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 div]
  have trivial : FreeGroup.lift (gens (0:ZMod p))=1 := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [gens]
  rw [trivial];rfl

private theorem exits (p : ℕ) (hp : 1<p) (g : SL(2,ℤ)) (ne : g≠1) :
    ∃ k : ℕ,reduce (p^k) g≠1 := by
  by_contra! h
  apply ne
  apply Subtype.ext
  ext i j
  let a := g.val i j-(1:M ℤ) i j
  have d := (reduce_criterion _ g).1 (h (a.natAbs+1)) i j
  have growth := Nat.lt_pow_self (n:=a.natAbs+1) hp
  have div : p^(a.natAbs+1) ∣ a.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr d
  have zero : a.natAbs=0 := by
    by_contra h
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) div
    omega
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp zero)

private theorem form (N m : ℕ) (g : SL(2,ℤ)) (e : reduce m g=1) :
    ∃ B : M (ZMod N),(reduce N g).val=1+(m:ZMod N) • B := by
  choose b hb using (reduce_criterion _ _).1 e
  refine ⟨Matrix.of (fun i j => (b i j:ZMod N)),?_⟩
  ext i j
  change ((g.val i j:ℤ):ZMod N)=(1:M (ZMod N)) i j+(m:ZMod N)*(b i j:ZMod N)
  have eq : g.val i j=(1:M ℤ) i j+(m:ℤ)*b i j := by linarith only [hb i j]
  rw [eq,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  fin_cases i <;> fin_cases j <;> simp

private theorem commute_forms {R : Type} [CommRing R] (u v : R) (B C : M R)
    (h : u*v=0) : Commute (1+u • B) (1+v • C) := by
  have h' : v*u=0 := (mul_comm ..).trans h
  show (1+u • B)*(1+v • C)=(1+v • C)*(1+u • B)
  rw [add_mul,add_mul,one_mul,one_mul,mul_add,mul_add,mul_one,mul_one,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul,h,h',zero_smul,zero_smul]
  abel

private theorem sqzero_pow {R : Type} [Ring R] (x : R) (h : x*x=0) (n : ℕ) :
    (1+x)^n=1+n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have annihilate : (n • x)*x=0 := by rw [nsmul_eq_mul,mul_assoc,h,mul_zero]
    rw [pow_succ,ih,add_mul,one_mul,mul_add,mul_one,annihilate,add_zero,succ_nsmul]
    abel

/-- Any nonidentity binary free word takes a nonidentity central value of
prime order p in some finite group, for each prescribed prime p. -/
theorem finite_central (w : FreeGroup (Fin 2)) (ne : w≠1) (p : ℕ) (hp : p.Prime) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (a b : G),
      let c := FreeGroup.lift ![a,b] w
      c≠1 ∧ c^p=1 ∧ ∀ z : G, Commute c z := by
  classical
  obtain ⟨t,dt,nt⟩ := detect_integral w ne p hp.pos
  let g := integral t w
  have ex := exits p hp.one_lt g nt
  let l := Nat.find ex
  have bad : reduce (p^l) g≠1 := Nat.find_spec ex
  have small (j : ℕ) (hj : j<l) : reduce (p^j) g=1 := by
    by_contra no
    exact (Nat.not_le_of_gt hj) (Nat.find_min' ex no)
  have pos : 1<l := by
    by_contra! le
    interval_cases l
    · exact bad (by apply (reduce_criterion ..).2; simp)
    · apply bad
      change reduce (p^1) g=1
      rw [pow_one]
      exact initial p t dt w
  let k := l-1
  have eqL : l=k+1 := by dsimp [k];omega
  let N := p^l
  letI : NeZero N := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f := (reduce N).comp (integral t)
  let T := f.range
  let a := f.rangeRestrict (FreeGroup.of 0)
  let b := f.rangeRestrict (FreeGroup.of 1)
  have hom : FreeGroup.lift ![a,b]=f.rangeRestrict := by
    apply FreeGroup.ext_hom
    intro i;fin_cases i <;> simp [a,b]
  refine ⟨T,inferInstance,inferInstance,a,b,?_⟩
  dsimp only
  rw [hom]
  have lower : reduce (p^k) g=1 := small k (by omega)
  obtain ⟨B,hB⟩ := form N (p^k) g lower
  have zero : ((p^k:ℕ):ZMod N)*(p:ZMod N)=0 := by
    rw [←Nat.cast_mul,←pow_succ,←eqL]
    exact ZMod.natCast_self N
  refine ⟨fun h => bad (congrArg Subtype.val h),?_,?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    change (reduce N g).val^p=1
    rw [hB]
    have dk : p ∣ p^k := dvd_pow_self _ (by dsimp [k];omega)
    obtain ⟨d,hd⟩ := dk
    have sq : ((p^k:ℕ):ZMod N)*((p^k:ℕ):ZMod N)=0 := by
      nth_rw 2 [hd]
      rw [Nat.cast_mul,←mul_assoc,zero,zero_mul]
    have sqM : (((p^k:ℕ):ZMod N) • B)*(((p^k:ℕ):ZMod N) • B)=0 := by
      rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,sq,zero_smul]
    rw [sqzero_pow _ sqM]
    have addZero : p • (((p^k:ℕ):ZMod N) • B)=0 := by
      ext i j
      change p • (((p^k:ℕ):ZMod N)*B i j)=0
      rw [nsmul_eq_mul,←mul_assoc,mul_comm (p:ZMod N),zero,zero_mul]
    rw [addZero,add_zero]
  · intro z
    obtain ⟨v,hv⟩ := z.property
    obtain ⟨C,hC⟩ := form N p (integral t v) (initial p t dt v)
    show f.rangeRestrict w*z=z*f.rangeRestrict w
    apply Subtype.ext
    change reduce N g*z.val=z.val*reduce N g
    rw [←hv]
    apply Subtype.ext
    change (reduce N g).val*(reduce N (integral t v)).val=(reduce N (integral t v)).val*(reduce N g).val
    rw [hB,hC]
    exact commute_forms _ _ _ _ zero
end WordCentralTest

namespace WordCyclic
open OMA.S_mo_207887 WordHeisenberg

/-- Two signed exponent sums give the value of a binary word on commuting elements. -/
private theorem collect (u : FreeGroup (Fin 2)) : ∃ p q : ℤ, ∀ (G : Type) [Group G]
    (x y : G), Commute x y → FreeGroup.lift ![x,y] u=x^p*y^q := by
  induction u using FreeGroup.induction_on with
  | C1 => exact ⟨0,0,by intros;simp⟩
  | of i =>
    fin_cases i
    · exact ⟨1,0,by intros;simp⟩
    · exact ⟨0,1,by intros;simp⟩
  | inv_of u ih =>
    obtain ⟨p,q,h⟩ := ih
    refine ⟨-p,-q,?_⟩
    intro G inst x y co
    rw [map_inv,h G x y co,mul_inv_rev,←zpow_neg,←zpow_neg]
    exact ((co.zpow_left (-p)).zpow_right (-q)).symm.eq
  | mul u v h i =>
    obtain ⟨p,q,h⟩ := h
    obtain ⟨p',q',i⟩ := i
    refine ⟨p+p',q+q',?_⟩
    intro G inst x y co
    rw [map_mul,h G x y co,i G x y co,zpow_add,zpow_add]
    calc x^p*y^q*(x^p'*y^q')=x^p*(y^q*x^p')*y^q' := by group
         _ = _ := by rw [((co.zpow_left p').zpow_right q).symm.eq];group

private def central : Multiplicative ℤ →* Heis ℤ where
  toFun i := ⟨0,0,i.toAdd⟩
  map_one' := rfl
  map_mul' a b := by
    apply Heis.ext
    · rfl
    · rfl
    · change a.toAdd+b.toAdd=a.toAdd+b.toAdd+0*0
      ring

private def project (second : Bool) : Heis ℤ →* Multiplicative ℤ where
  toFun t := Multiplicative.ofAdd (if second then t.y else t.x)
  map_one' := by cases second <;> rfl
  map_mul' a b := by cases second <;> rfl

private theorem project_rule {z : Heis ℤ} {p q : ℤ}
    (h : (central (Multiplicative.ofAdd 1))^p*z^q=1) : ∃ j : ℤ,p+j*q=0 := by
  let unit : Multiplicative ℤ := Multiplicative.ofAdd 1
  have coordinate (second : Bool) : q*(if second then z.y else z.x)=0 := by
    have v := congrArg (project second) h
    rw [map_mul (project second),map_zpow (project second),map_zpow (project second),map_one (project second)] at v
    have zero : project second (central unit)=1 := by cases second <;> rfl
    change (project second (central unit))^p*(project second z)^q=1 at v
    rw [zero,one_zpow,one_mul] at v
    exact congrArg Multiplicative.toAdd v
  have centerLaw {a b : ℤ} (eq : (central unit)^a*(central (Multiplicative.ofAdd b))^q=1) : a+b*q=0 := by
    rw [←map_zpow central unit a,←map_zpow central (Multiplicative.ofAdd b) q,←map_mul central] at eq
    have t := congrArg Heis.z eq
    change a*1+q*b=0 at t
    linarith only [t,mul_comm q b]
  by_cases zero : q=0
  · refine ⟨0,centerLaw (b:=0) ?_⟩
    simpa [zero,unit] using h
  · have zx : z.x=0 := (mul_eq_zero.mp (coordinate false)).resolve_left zero
    have zy : z.y=0 := (mul_eq_zero.mp (coordinate true)).resolve_left zero
    have form : z=central (Multiplicative.ofAdd z.z) := Heis.ext zx zy rfl
    exact ⟨z.z,centerLaw (form ▸ h)⟩

private theorem transfer (c u : FreeGroup (Fin 2)) (w : FreeGroup (Fin 3))
    (shape : w=FreeGroup.lift ![FreeGroup.lift ![FreeGroup.of 0,FreeGroup.of 1] c,
      FreeGroup.of 2] u) {G : Type} [Group G] (x y z : G) :
    eval w x y z=FreeGroup.lift ![FreeGroup.lift ![x,y] c,z] u := by
  subst w
  let φ : FreeGroup (Fin 3) →* G := FreeGroup.lift ![x,y,z]
  let cc : FreeGroup (Fin 2) →* FreeGroup (Fin 3) := FreeGroup.lift ![FreeGroup.of 0,FreeGroup.of 1]
  have h : φ.comp cc=FreeGroup.lift ![x,y] := by
    apply FreeGroup.ext_hom;intro i;fin_cases i <;> simp [φ,cc]
  change (φ.comp (FreeGroup.lift ![cc c,FreeGroup.of 2])) u=_
  apply DFunLike.congr_fun
  apply FreeGroup.ext_hom
  intro i;fin_cases i
  · simpa [φ,cc] using DFunLike.congr_fun h c
  · simp [φ]

/-- If the sole coefficient evaluates to the unit central coordinate in
the integral Heisenberg group, finite solubility gives a power of that
coefficient solving the word equation in every group. -/
theorem central_word (c u : FreeGroup (Fin 2)) (w : FreeGroup (Fin 3))
    (shape : w=FreeGroup.lift ![FreeGroup.lift ![FreeGroup.of 0,FreeGroup.of 1] c,
      FreeGroup.of 2] u)
    (image : FreeGroup.lift ![A ℤ,B ℤ] c=⟨0,0,1⟩)
    (finite : ∀ (G : Type) [Group G] [Finite G] (x y : G), ∃ z,eval w x y z=1) :
    ∃ j : ℤ,∀ (G : Type) [Group G] (x y : G),eval w x y ((FreeGroup.lift ![x,y] c)^j)=1 := by
  obtain ⟨p,q,h⟩ := collect u
  obtain ⟨z,hz⟩ := integral_root w (fun n hn => by
    letI : NeZero n := ⟨hn.ne'⟩
    exact finite (Heis (ZMod n)) (A _) (B _))
  rw [transfer c u w shape,image] at hz
  have co : Commute (⟨0,0,1⟩ : Heis ℤ) z := by
    apply Heis.ext
    · change 0+z.x=z.x+0;ring
    · change 0+z.y=z.y+0;ring
    · change 1+z.z+0*z.y=z.z+1+z.x*0;ring
  rw [h _ _ _ co] at hz
  obtain ⟨j,eq⟩ := project_rule hz
  refine ⟨j,?_⟩
  intro G inst x y
  let v := FreeGroup.lift ![x,y] c
  rw [transfer c u w shape]
  change FreeGroup.lift ![v,v^j] u=1
  rw [h _ _ _ ((Commute.refl v).zpow_right j),←zpow_mul,←zpow_add,eq,zpow_zero]

theorem abelian_word (c u : FreeGroup (Fin 2)) (w : FreeGroup (Fin 3))
    (shape : w=FreeGroup.lift ![FreeGroup.lift ![FreeGroup.of 0,FreeGroup.of 1] c,
      FreeGroup.of 2] u)
    (unit : ∃ x y : Multiplicative ℤ, FreeGroup.lift ![x,y] c=Multiplicative.ofAdd 1)
    (test : ∀ x y : Multiplicative ℤ, ∃ z,eval w x y z=1) :
    ∃ j : ℤ,∀ (G : Type) [Group G] (x y : G),eval w x y ((FreeGroup.lift ![x,y] c)^j)=1 := by
  obtain ⟨p,q,h⟩ := collect u
  obtain ⟨x,y,coord⟩ := unit
  obtain ⟨z,hz⟩ := test x y
  rw [transfer c u w shape,coord,h _ _ _ (Commute.all ..)] at hz
  have s := congrArg Multiplicative.toAdd hz
  change p*1+q*z.toAdd=0 at s
  have solved : p+z.toAdd*q=0 := by linarith only [s,mul_comm q z.toAdd]
  refine ⟨z.toAdd,?_⟩
  intro G inst a b
  let v := FreeGroup.lift ![a,b] c
  rw [transfer c u w shape]
  change FreeGroup.lift ![v,v^z.toAdd] u=1
  rw [h _ _ _ ((Commute.refl v).zpow_right _),←zpow_mul,←zpow_add,solved,zpow_zero]

/-- For a binary equation in one coefficient with zero signed exponent of
the unknown, solubility in finite groups forces the identity witness. -/
theorem zero_word (c u : FreeGroup (Fin 2)) (w : FreeGroup (Fin 3))
    (shape : w=FreeGroup.lift ![FreeGroup.lift ![FreeGroup.of 0,FreeGroup.of 1] c,
      FreeGroup.of 2] u)
    (finite : ∀ (G : Type) [Group G] [Finite G] (x y : G), ∃ z,eval w x y z=1)
    (zero : (eval w (1:Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)).toAdd=0) :
    ∀ (G : Type) [Group G] (x y : G), eval w x y 1=1 := by
  obtain ⟨m,n,h⟩ := collect u
  have trivial : FreeGroup.lift ![(1:Multiplicative ℤ),1]=1 := by
    apply FreeGroup.ext_hom
    intro i;fin_cases i <;> simp
  rw [transfer c u w shape,trivial] at zero
  change (FreeGroup.lift ![(1:Multiplicative ℤ),Multiplicative.ofAdd 1] u).toAdd=0 at zero
  rw [h _ _ _ (Commute.all ..),one_zpow,one_mul] at zero
  change n*1=0 at zero
  have hn : n=0 := by omega
  intro G inst x y
  rw [transfer c u w shape,h _ _ _ (Commute.one_right _),one_zpow,mul_one]
  by_cases trivialC : c=1
  · simp [trivialC]
  suffices hm : m=0 by rw [hm,zpow_zero]
  by_contra nonzero
  obtain ⟨p,bound,prime⟩ := Nat.exists_infinite_primes (m.natAbs+1)
  obtain ⟨K,grp,fin,a,b,ne,power,central⟩ := WordCentralTest.finite_central c trivialC p prime
  letI : Group K := grp
  letI : Finite K := fin
  let v := FreeGroup.lift ![a,b] c
  obtain ⟨z,hz⟩ := finite K a b
  rw [transfer c u w shape,h _ _ _ (central z),hn,zpow_zero,mul_one] at hz
  have order : orderOf v=p := ((Nat.dvd_prime prime).1 (orderOf_dvd_of_pow_eq_one power)).resolve_left
    (fun eq => ne (orderOf_eq_one_iff.mp eq))
  have dv : (p:ℤ) ∣ m := order ▸ orderOf_dvd_iff_zpow_eq_one.2 hz
  have small : p ≤ m.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr nonzero)
    (by simpa using Int.natAbs_dvd_natAbs.mpr dv)
  omega

end WordCyclic

open WordHeisenberg in
theorem OMA.solution : OMA.R_mo_207887_R1.H3 := by
  intro w finite
  have cls := class_two_word w finite
  refine ⟨cls,?_,fun c u shape zero => WordCyclic.zero_word c u w shape finite zero⟩
  intro c u shape det
  rcases det with ab|central
  · apply WordCyclic.abelian_word c u w shape ab
    obtain ⟨s,t,v,h⟩ := cls
    exact fun x y => ⟨_,h (Multiplicative ℤ) x y (Commute.all ..) (Commute.all ..)⟩
  · apply WordCyclic.central_word c u w shape _ finite
    exact central (Heis ℤ) (A ℤ) (B ℤ) (by rfl) (by rfl)
