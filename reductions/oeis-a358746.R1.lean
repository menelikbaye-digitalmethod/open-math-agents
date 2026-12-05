import OMAStatements.S_oeis_a358746

/-! Scott R. Shannon's odd polygon diameter circles (OEIS A358746).
Two diameter circles sharing a vertex have an explicit second intersection:
the orthogonal projection of that vertex onto the opposite chord. For three
disjoint chords, subtracting their circle equations gives a linear system
whose Cramer numerators test concurrence. Both remaining conditions involve
only divisibility of rational polynomials by the cyclotomic polynomial at composite orders.
The prime case incorporates the leading-coefficient and order-seven arguments
from PrimePolygons and the accompanying prime-order manuscript. -/

namespace DiameterCircles
open Polynomial ComplexConjugate OMA.S_oeis_a358746
theorem prim {n : ℕ} (hn : 0<n) : IsPrimitiveRoot ((Complex.exp (2*Real.pi*Complex.I/n))) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'
theorem root_pow (n k : ℕ) : (Complex.exp (2*Real.pi*Complex.I/n)) ^ k = vert n k := by
  rw [← Complex.exp_nat_mul, vert]
  congr 1
  ring
theorem root_norm (n : ℕ) : ‖(Complex.exp (2*Real.pi*Complex.I/n))‖ = 1 := by
  rw [Complex.norm_exp]
  simp [div_eq_mul_inv, Complex.mul_re, Complex.mul_im]

theorem conjugate_pow {n k : ℕ} (hn : 0<n) (hk : k≤n) :
    (Complex.exp (2*Real.pi*Complex.I/n)) ^ (n-k) = conj (vert n k) := by
  rw [← root_pow, ← Complex.inv_eq_conj (by simp [norm_pow,root_norm])]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add, Nat.sub_add_cancel hk, (prim hn).pow_eq_one]

theorem dvd_iff_eval {n : ℕ} (hn : 0<n) (f : ℚ[X]) :
    cyclotomic n ℚ ∣ f ↔ aeval ((Complex.exp (2*Real.pi*Complex.I/n))) f = 0 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [(prim hn).minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hn)]
  exact minpoly.dvd_iff

theorem thales {p a b : ℂ} (h : ‖p-(a+b)/2‖ = ‖a-b‖/2) :
    2*p*conj p-(conj a+conj b)*p-(a+b)*conj p+(a*conj b+b*conj a)=0 := by
  rw [show p-(a+b)/2=(2*p-a-b)/2 by ring, norm_div] at h
  norm_num at h
  have hh : ‖2*p-a-b‖ = ‖a-b‖ := by linarith
  have H : Complex.normSq (2*p-a-b) = Complex.normSq (a-b) := by
    rw [← Complex.sq_norm, ← Complex.sq_norm, hh]
  have e := congrArg (fun t : ℝ => (t:ℂ)) H
  change (Complex.normSq (2*p-a-b):ℂ) = (Complex.normSq (a-b):ℂ) at e
  simp only [← Complex.mul_conj, map_sub, map_mul, map_ofNat] at e
  linear_combination e / 2


theorem vert_inj {n i j : ℕ} (hn : 0<n) (hi : i<n) (hj : j<n) (ne : i≠j) :
    vert n i ≠ vert n j := by
  rw [←root_pow, ←root_pow]
  exact fun h => ne ((prim hn).pow_inj hi hj h)

theorem unit_vert (n k : ℕ) : vert n k * conj (vert n k) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ←root_pow, norm_pow, root_norm]
  simp

theorem swap {n : ℕ} {p : ℂ} {i j : ℕ} (h : OnCircle n p (i,j)) :
    OnCircle n p (j,i) := by
  simpa only [OnCircle, add_comm (vert n j), norm_sub_rev (vert n j)] using h

theorem ray {p a b c : ℂ} (hbc : b≠c)
    (ub : b*conj b=1) (uc : c*conj c=1)
    (hb : 2*p*conj p-(conj a+conj b)*p-(a+b)*conj p+(a*conj b+b*conj a)=0)
    (hc : 2*p*conj p-(conj a+conj c)*p-(a+c)*conj p+(a*conj c+c*conj a)=0) :
    b*c*(conj p-conj a)=p-a := by
  have h : (b-c)*(b*c*(conj p-conj a)-(p-a))=0 := by
    linear_combination b*c*(hc-hb) + c*(a-p)*ub - b*(a-p)*uc
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hbc))

theorem projection {p a b c : ℂ} (hp : p≠a) (hbc : b≠c)
    (ub : b*conj b=1) (uc : c*conj c=1)
    (hb : 2*p*conj p-(conj a+conj b)*p-(a+b)*conj p+(a*conj b+b*conj a)=0)
    (hc : 2*p*conj p-(conj a+conj c)*p-(a+c)*conj p+(a*conj c+c*conj a)=0) :
    2*p = a+b+c-b*c*conj a := by
  have L := ray hbc ub uc hb hc
  have line : b*c*conj p+p=b+c := by
    have h : (p-a)*(b*c*conj p+p-(b+c))=0 := by
      linear_combination b*c*hb - (p-b)*L + c*(p-a)*ub
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hp))
  linear_combination line - L

theorem star_impossible {p a b c e : ℂ} (hp : p≠a) (bc : b≠c) (be : b≠e) (ce : c≠e)
    (ub : b*conj b=1) (uc : c*conj c=1) (ue : e*conj e=1)
    (B : ‖p-(a+b)/2‖=‖a-b‖/2) (C : ‖p-(a+c)/2‖=‖a-c‖/2)
    (E : ‖p-(a+e)/2‖=‖a-e‖/2) : False := by
  have L := ray bc ub uc (thales B) (thales C)
  have M := ray be ub ue (thales B) (thales E)
  have eq : b*(c-e)*(conj p-conj a)=0 := by linear_combination L-M
  have nz : b≠0 := by intro h; simp [h] at ub
  exact mul_ne_zero (mul_ne_zero nz (sub_ne_zero.mpr ce))
    (sub_ne_zero.mpr (fun h => hp ((starRingEnd ℂ).injective h))) eq

theorem path_impossible {p a b c e : ℂ} (pa : p≠a) (pb : p≠b) (bc : b≠c) (ae : a≠e)
    (ua : a*conj a=1) (ub : b*conj b=1) (uc : c*conj c=1) (ue : e*conj e=1)
    (odd : b*c+a*e≠0)
    (B : ‖p-(a+b)/2‖=‖a-b‖/2) (C : ‖p-(a+c)/2‖=‖a-c‖/2)
    (E : ‖p-(b+e)/2‖=‖b-e‖/2) : False := by
  have L := ray bc ub uc (thales B) (thales C)
  have B' : ‖p-(b+a)/2‖=‖b-a‖/2 := by simpa only [add_comm b,norm_sub_rev b] using B
  have M := ray ae ua ue (thales B') (thales E)
  have eq : (p-a)*(conj p-conj b)+(p-b)*(conj p-conj a)=0 := by
    linear_combination thales B
  rw [←L,←M] at eq
  have Z : (conj p-conj a)*(conj p-conj b)*(b*c+a*e)=0 := by linear_combination eq
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (fun h => pa ((starRingEnd ℂ).injective h)))
    (sub_ne_zero.mpr (fun h => pb ((starRingEnd ℂ).injective h)))) odd Z

theorem odd_products {n : ℕ} (ho : Odd n) (pos : 0<n) (a b c d : ℕ) :
    vert n a*vert n b+vert n c*vert n d≠0 := by
  have unit (j : ℕ) : (vert n j)^n=1 := by
    rw [←root_pow, pow_right_comm, (prim pos).pow_eq_one, one_pow]
  intro h
  have e : vert n a*vert n b = -(vert n c*vert n d) := by linear_combination h
  have v := congrArg (fun z : ℂ => z^n) e
  change (vert n a*vert n b)^n = (-(vert n c*vert n d))^n at v
  rw [ho.neg_pow,mul_pow,mul_pow,unit,unit,unit,unit] at v
  norm_num at v

theorem eliminate {p q u v s t l m a b c : ℂ}
    (ha : 2*p*q-u*p-v*q+a=0) (hb : 2*p*q-s*p-t*q+b=0)
    (hc : 2*p*q-l*p-m*q+c=0) :
    let D := (s-u)*(m-v)-(l-u)*(t-v)
    let U := (b-a)*(m-v)-(c-a)*(t-v)
    let V := (s-u)*(c-a)-(l-u)*(b-a)
    2*U*V-u*U*D-v*V*D+a*D^2=0 := by
  dsimp only
  have U : (b-a)*(m-v)-(c-a)*(t-v)=((s-u)*(m-v)-(l-u)*(t-v))*p := by
    linear_combination (m-v)*(hb-ha)-(t-v)*(hc-ha)
  have V : (s-u)*(c-a)-(l-u)*(b-a)=((s-u)*(m-v)-(l-u)*(t-v))*q := by
    linear_combination (s-u)*(hc-ha)-(l-u)*(hb-ha)
  rw [U,V]
  linear_combination ((s-u)*(m-v)-(l-u)*(t-v))^2*ha

end DiameterCircles

namespace DiameterPrime
open Polynomial

/-- In prime order, vanishing at a primitive root and at one implies vanishing
at every element with nth power one, including the cyclic group algebra generator. -/
theorem transfer {n : ℕ} (hn : n.Prime) {f : ℚ[X]} (h : cyclotomic n ℚ ∣ f)
    (one : f.eval 1=0) {R : Type*} [CommRing R] [Algebra ℚ R] (z : R) (hz : z^n=1) :
    aeval z f=0 := by
  let _ : Fact n.Prime := ⟨hn⟩
  obtain ⟨g,rfl⟩ := h
  rw [eval_mul,eval_one_cyclotomic_prime] at one
  have nz : (n:ℚ)≠0 := by exact_mod_cast hn.ne_zero
  have hg := (mul_eq_zero.mp one).resolve_left nz
  obtain ⟨k,hk⟩ := dvd_iff_isRoot.mpr (show g.IsRoot 1 from hg)
  have fac : cyclotomic n ℚ*(X-1)=X^n-1 := by
    simpa using cyclotomic_prime_pow_mul_X_pow_sub_one ℚ n 0
  rw [hk, C_1, ←mul_assoc,fac,map_mul,map_sub,map_pow,aeval_X,map_one,hz,sub_self, zero_mul]

/-- At the identity the four positive diagonal contributions dominate the only
two negative terms that can survive distinctness of the endpoints. -/
theorem coefficient_obstruction {G : Type*} [AddCommGroup G]
    (i j k s t : G) (ns : s≠i ∧ s≠j ∧ s≠k) (nt : t≠i ∧ t≠j ∧ t≠k) :
    let e := AddMonoidAlgebra.of' ℚ G
    let U := e i+e j+e k-e (j+k-i)
    let V := e (-i)+e (-j)+e (-k)-e (i-j-k)
    U*V-(e (-s)+e (-t))*U-(e s+e t)*V
      +(e (s-t)+e (t-s))+(e (s-t)+e (t-s))≠0 := by
  classical
  let e := AddMonoidAlgebra.of' ℚ G
  have em (x y : G) : e x*e y=e (x+y) := by simp [e]
  let U := e i+e j+e k-e (j+k-i)
  let V := e (-i)+e (-j)+e (-k)-e (i-j-k)
  change U*V-(e (-s)+e (-t))*U-(e s+e t)*V
      +(e (s-t)+e (t-s))+(e (s-t)+e (t-s))≠0
  intro Z
  have expansion : U*V-(e (-s)+e (-t))*U-(e s+e t)*V+(e (s-t)+e (t-s))+(e (s-t)+e (t-s))=
      e 0+e 0+e 0+e 0+e (j-k)+e (k-j)
      +e (j+k-i-s)+e (j+k-i-t)+e (i-j-k+s)+e (i-j-k+t)+e (s-t)+e (s-t)+e (t-s)+e (t-s)
      -e (i+i-j-k)-e (j+k-i-i)
      -e (i-s)-e (i-t)-e (j-s)-e (j-t)-e (k-s)-e (k-t)
      -e (s-i)-e (t-i)-e (s-j)-e (t-j)-e (s-k)-e (t-k) := by
    simp only [U,V,add_mul,sub_mul,mul_add,mul_sub,em]
    abel_nf
  rw [expansion] at Z
  let coeff := fun a : AddMonoidAlgebra ℚ G => a.coeff 0
  have add (x y) : coeff (x+y)=coeff x+coeff y := by simp [coeff]
  have sub (x y) : coeff (x-y)=coeff x-coeff y := by simp [coeff]
  have cz : coeff 0=0 := by simp [coeff]
  have delta (x:G) : coeff (e x) = if x=0 then 1 else 0 := by
    simp [coeff,e,Finsupp.single_apply]
  have bounds (x:G) : 0≤coeff (e x) ∧ coeff (e x)≤1 := by
    rw [delta]; split <;> norm_num
  have d0 : coeff (e 0)=1 := by simp [delta]
  have zero (x y : G) (ne : x≠y) : coeff (e (x-y))=0 := by simp [delta,sub_ne_zero.mpr ne]
  have C := congrArg coeff Z
  simp only [add,sub,cz,d0, zero s i ns.1, zero i s ns.1.symm, zero t i nt.1, zero i t nt.1.symm, zero s j ns.2.1, zero j s ns.2.1.symm,
    zero t j nt.2.1, zero j t nt.2.1.symm,
    zero s k ns.2.2, zero k s ns.2.2.symm, zero t k nt.2.2, zero k t nt.2.2.symm] at C
  linarith only [C,(bounds (j-k)).1,(bounds (k-j)).1,(bounds (j+k-i-s)).1,(bounds (j+k-i-t)).1,
    (bounds (i-j-k+s)).1,(bounds (i-j-k+t)).1,(bounds (s-t)).1,
    (bounds (t-s)).1,(bounds (i+i-j-k)).2,(bounds (j+k-i-i)).2]

theorem prime_projection {n : ℕ} (hp : n.Prime) (i j k s t : ℕ)
    (hi : i<n) (hj : j<n) (hk : k<n) (hs : s<n) (ht : t<n)
    (ns : s≠i ∧ s≠j ∧ s≠k) (nt : t≠i ∧ t≠j ∧ t≠k) :
    let z := fun h : ℕ => (X : ℚ[X])^h
    let w := fun h : ℕ => (X : ℚ[X])^(n-h)
    let U := z i+z j+z k-z j*z k*w i
    let V := w i+w j+w k-w j*w k*z i
    ¬ cyclotomic n ℚ ∣ U*V-(w s+w t)*U-(z s+z t)*V+2*(z s*w t+z t*w s) := by
  classical
  let e := AddMonoidAlgebra.of' ℚ (ZMod n)
  have ep (r : ℕ) : e 1^r=e (r : ZMod n) := by simp [e,AddMonoidAlgebra.single_pow]
  have unity : e 1^n=1 := by rw [ep,ZMod.natCast_self]; rfl
  dsimp only
  intro dvd
  have H := transfer hp dvd (by norm_num) (e 1) unity
  have neg (r : ℕ) (hr : r<n) : ((n-r : ℕ) : ZMod n) = -(r:ZMod n) := by
    simp [Nat.cast_sub hr.le]
  have em (x y : ZMod n) : e x*e y=e (x+y) := by simp [e]
  simp only [map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat,ep,
    neg i hi,neg j hj,neg k hk,neg s hs,neg t ht] at H
  change _ = (0 : AddMonoidAlgebra ℚ (ZMod n)) at H
  have inj {a b : ℕ} (ha : a<n) (hb : b<n) (hne : a≠b) :
      (a:ZMod n) ≠ (b:ZMod n) := fun h => hne (((ZMod.natCast_eq_natCast_iff ..).mp h).eq_of_lt_of_lt ha hb)
  apply coefficient_obstruction (i:ZMod n) j k s t
    ⟨inj hs hi ns.1, inj hs hj ns.2.1, inj hs hk ns.2.2⟩
    ⟨inj ht hi nt.1, inj ht hj nt.2.1, inj ht hk nt.2.2⟩
  have swapI : (i:ZMod n)-j-k = -(j:ZMod n) + -(k:ZMod n) + i := by abel
  rw [swapI]
  simpa only [em,two_mul,sub_eq_add_neg,add_assoc] using H

end DiameterPrime

namespace DiameterJet

variable {R : Type} [CommRing R]

theorem jet_sub {T a b c d : R} {k : ℕ} :
    let Has {S : Type} [CommRing S] (T : S) (k : ℕ) (a c : S) : Prop := ∃ r, a=T^k*(c+T*r)
    ∀ (_A : Has T k a c) (_B : Has T k b d),
    Has T k (a-b) (c-d) := by
  intro Has A B
  obtain ⟨u,rfl⟩ := A
  obtain ⟨v,rfl⟩ := B
  exact ⟨u-v,by ring⟩

theorem jet_add {T a b c d : R} {k : ℕ} :
    let Has {S : Type} [CommRing S] (T : S) (k : ℕ) (a c : S) : Prop := ∃ r, a=T^k*(c+T*r)
    ∀ (_A : Has T k a c) (_B : Has T k b d),
    Has T k (a+b) (c+d) := by
  intro Has A B
  obtain ⟨u,rfl⟩ := A
  obtain ⟨v,rfl⟩ := B
  exact ⟨u+v,by ring⟩

theorem jet_mul {T a b c d : R} {k l : ℕ} :
    let Has {S : Type} [CommRing S] (T : S) (k : ℕ) (a c : S) : Prop := ∃ r, a=T^k*(c+T*r)
    ∀ (_A : Has T k a c) (_B : Has T l b d),
    Has T (k+l) (a*b) (c*d) := by
  intro Has A B
  obtain ⟨u,rfl⟩ := A
  obtain ⟨v,rfl⟩ := B
  exact ⟨u*d+c*v+T*u*v,by rw [pow_add];ring⟩

theorem jet_lower {T a c : R} {k : ℕ} :
    let Has {S : Type} [CommRing S] (T : S) (k : ℕ) (a c : S) : Prop := ∃ r, a=T^k*(c+T*r)
    ∀ (_A : Has T (k+1) a c),
    Has T k a 0 := by
  intro Has A
  obtain ⟨u,rfl⟩ := A
  exact ⟨c+T*u,by rw [pow_succ];ring⟩

theorem jet_raise {T a : R} {k : ℕ} :
    let Has {S : Type} [CommRing S] (T : S) (k : ℕ) (a c : S) : Prop := ∃ r, a=T^k*(c+T*r)
    ∀ (_A : Has T k a 0),
    ∃ c, Has T (k+1) a c := by
  intro Has A
  obtain ⟨u,rfl⟩ := A
  exact ⟨u,0,by rw [pow_succ];ring⟩

theorem bracket_has {T : R} {a b c d : Fin 3 → R} {k l : ℕ} :
    let Has {S : Type} [CommRing S] (T : S) (k : ℕ) (a c : S) : Prop := ∃ r, a=T^k*(c+T*r)
    let bracket {S : Type} [CommRing S] (a b : Fin 3 → S) : S := (a 1-a 0)*(b 2-b 0)-(a 2-a 0)*(b 1-b 0)
    ∀ (_A : ∀ j, Has T k (a j) (c j)) (_B : ∀ j, Has T l (b j) (d j)),
    Has T (k+l) (bracket a b) (bracket c d) := by
  intro Has bracket A B
  exact
    jet_sub (jet_mul (jet_sub (A 1) (A 0)) (jet_sub (B 2) (B 0)))
      (jet_mul (jet_sub (A 2) (A 0)) (jet_sub (B 1) (B 0)))

theorem six {T : R} {u v g s r : Fin 3 → R} :
    let Has {S : Type} [CommRing S] (T : S) (k : ℕ) (a c : S) : Prop := ∃ r, a=T^k*(c+T*r)
    let bracket {S : Type} [CommRing S] (a b : Fin 3 → S) : S := (a 1-a 0)*(b 2-b 0)-(a 2-a 0)*(b 1-b 0)
    ∀ (_hu : ∀ i, Has T 1 (u i) (-s i)) (_hv : ∀ i, Has T 1 (v i) (s i)) (_hg : ∀ i, Has T 2 (g i) (-2*r i)),
    let D := bracket u v
    let U := bracket g v
    let V := bracket u g
    Has T 6 (2*U*V-u 0*U*D-v 0*V*D+g 0*D^2) (8*(bracket s r)^2) := by
  intro Has bracket hu hv hg
  dsimp only
  have det0 := bracket_has hu hv
  have s0 : bracket (fun i => -s i) s=0 := by unfold bracket;ring
  change Has T 2 (bracket u v) (bracket (fun i => -s i) s) at det0
  rw [s0] at det0
  obtain ⟨k,hd⟩ := jet_raise det0
  have hU := bracket_has hg hv
  have hV := bracket_has hu hg
  have a : bracket (fun i => -2*r i) s=2*bracket s r := by unfold bracket;ring
  have b : bracket (fun i => -s i) (fun i => -2*r i)=2*bracket s r := by unfold bracket;ring
  change Has T 3 (bracket g v) (bracket (fun i => -2*r i) s) at hU
  rw [a] at hU
  change Has T 3 (bracket u g) (bracket (fun i => -s i) (fun i => -2*r i)) at hV
  rw [b] at hV
  have uv := jet_mul hU hV
  have h := jet_sub (jet_sub (jet_add uv uv) (jet_lower (k:=6) (jet_mul (k:=4) (l:=3) (jet_mul (k:=1) (l:=3) (hu 0) hU) hd)))
    (jet_lower (k:=6) (jet_mul (k:=4) (l:=3) (jet_mul (k:=1) (l:=3) (hv 0) hV) hd))
  have J := jet_add h (jet_lower (k:=6) (jet_lower (k:=7) (jet_mul (k:=5) (l:=3) (jet_mul (k:=2) (l:=3) (hg 0) hd) hd)))
  convert J using 1 <;> ring

/-- After translating the exponents so that the three pair products agree,
the two Cramer numerators start at degree five. -/
theorem eight {T m : R} {u v g s : Fin 3 → R} :
    let Has {S : Type} [CommRing S] (T : S) (k : ℕ) (a c : S) : Prop := ∃ r, a=T^k*(c+T*r)
    let bracket {S : Type} [CommRing S] (a b : Fin 3 → S) : S := (a 1-a 0)*(b 2-b 0)-(a 2-a 0)*(b 1-b 0)
    ∀ (_hu : ∀ i, Has T 1 (u i) (-s i)) (_hv : ∀ i, Has T 1 (v i) (s i)) (_hg : Has T 2 (g 0) (-2*m))
      (_diff : ∀ i, ∃ c, Has T 4 (g i-g 0) c) (_hd : Has T 3 (bracket u v) (-bracket s (fun i => (s i)^2))),
    let D := bracket u v
    let U := bracket g v
    let V := bracket u g
    Has T 8 (2*U*V-u 0*U*D-v 0*V*D+g 0*D^2)
      (-2*m*((s 1-s 0)*(s 2-s 0)*(s 2-s 1))^2) := by
  intro Has bracket hu hv hg diff hd
  dsimp only
  obtain ⟨k1,h1⟩ := diff 1
  obtain ⟨k2,h2⟩ := diff 2
  have U := jet_sub (jet_mul h1 (jet_sub (hv 2) (hv 0))) (jet_mul h2 (jet_sub (hv 1) (hv 0)))
  have V := jet_sub (jet_mul (jet_sub (hu 1) (hu 0)) h2) (jet_mul (jet_sub (hu 2) (hu 0)) h1)
  have uv := jet_lower (k:=8) (jet_lower (k:=9) (jet_mul (k:=5) (l:=5) U V))
  have uu := jet_lower (k:=8) (jet_mul (k:=6) (l:=3) (jet_mul (k:=1) (l:=5) (hu 0) U) hd)
  have vv := jet_lower (k:=8) (jet_mul (k:=6) (l:=3) (jet_mul (k:=1) (l:=5) (hv 0) V) hd)
  have J := jet_add (jet_sub (jet_sub (jet_add uv uv) uu) vv) (jet_mul (jet_mul hg hd) hd)
  unfold bracket at *
  convert J using 1 <;> ring

end DiameterJet


namespace DiameterTaylor
variable {R : Type} [CommRing R]

theorem product {b c : R} (h2 : 2*b=1) (h3 : 3*c=b) (T x y : R) :
    let E {S : Type} [CommRing S] (T b c x : S) : S := 1+x*T+b*x^2*T^2+c*x^3*T^3
    T^4 ∣ E T b c x * E T b c y - E T b c (x+y) := by
  intro E
  refine ⟨c*x*y^3+b^2*x^2*y^2+c*x^3*y+
    T*(b*c*x^2*y^3+b*c*x^3*y^2)+T^2*c^2*x^3*y^3,?_⟩
  unfold E
  linear_combination -x*y*T^2*h2 - x*y*(x+y)*T^3*h3

theorem power {b c : R} (h2 : 2*b=1) (h3 : 3*c=b) (T : R) (n : ℕ) :
    let E {S : Type} [CommRing S] (T b c x : S) : S := 1+x*T+b*x^2*T^2+c*x^3*T^3
    T^4 ∣ (E T b c 1)^n - E T b c (n:R) := by
  intro E
  induction n with
  | zero => simp [E]
  | succ n ih =>
    have H := dvd_add (dvd_mul_of_dvd_left ih (E T b c 1)) (product h2 h3 T (n:R) 1)
    rw [pow_succ,Nat.cast_succ]
    convert H using 1 <;> ring

theorem diff_product {d a b x y : R} (A : d ∣ a-x) (B : d ∣ b-y) :
    d ∣ a*b-x*y := by
  convert dvd_add (dvd_mul_of_dvd_left A b) (dvd_mul_of_dvd_right B x) using 1; ring

theorem pair_power {b c : R} (h2 : 2*b=1) (h3 : 3*c=b) (T : R) (n m : ℕ) :
    let E {S : Type} [CommRing S] (T b c x : S) : S := 1+x*T+b*x^2*T^2+c*x^3*T^3
    T^4 ∣ (E T b c 1)^n*(E T b c 1)^m - E T b c ((n:R)+m) := by
  intro E
  have H := dvd_add (diff_product (power h2 h3 T n) (power h2 h3 T m))
    (product h2 h3 T (n:R) m)
  convert H using 1; ring

end DiameterTaylor


namespace DiameterPrimeMoments
open Polynomial

/-- Integer-polynomial version suitable for transfer to rings of finite
characteristic. In particular the target may have a nilpotent element. -/
theorem factor {n : ℕ} (hn : n.Prime) {f : ℤ[X]}
    (h : cyclotomic n ℚ ∣ f.map (Int.castRingHom ℚ)) (aug : f.eval 1=0)
    : X^n-1 ∣ f := by
  let _ : Fact n.Prime := ⟨hn⟩
  have hi : cyclotomic n ℤ ∣ f := by
    apply (Polynomial.map_dvd_map (Int.castRingHom ℚ) Int.cast_injective
      (cyclotomic.monic n ℤ)).mp
    simpa using h
  obtain ⟨g,rfl⟩ := hi
  rw [eval_mul,eval_one_cyclotomic_prime] at aug
  have nz : (n:ℤ)≠0 := by exact_mod_cast hn.ne_zero
  obtain ⟨k,hk⟩ := dvd_iff_isRoot.mpr (show g.IsRoot 1 from (mul_eq_zero.mp aug).resolve_left nz)
  have fac : cyclotomic n ℤ*(X-1)=X^n-1 := by
    simpa using cyclotomic_prime_pow_mul_X_pow_sub_one ℤ n 0
  exact ⟨k, by rw [hk, C_1, ←mul_assoc, fac]⟩

theorem vanishing_nine {n : ℕ} (hn : n.Prime) (large : 9≤n) {f : ℤ[X]}
    (h : cyclotomic n ℚ ∣ f.map (Int.castRingHom ℚ)) (aug : f.eval 1=0)
    (z : (ZMod n)[X]) (hz : X ∣ z-1) : X^9 ∣ f.eval₂ (Int.castRingHom _) z := by
  let _ : Fact n.Prime := ⟨hn⟩
  obtain ⟨k,hk⟩ := factor hn h aug
  obtain ⟨g,hg⟩ := hz
  have e : z=1+X*g := by linear_combination hg
  rw [hk,eval₂_mul,eval₂_sub,eval₂_pow,eval₂_X,eval₂_one,e,add_pow_char,one_pow,add_sub_cancel_left,mul_pow]
  exact (pow_dvd_pow (X : (ZMod n)[X]) large).trans
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

end DiameterPrimeMoments


namespace DiameterRows
open DiameterJet DiameterTaylor
variable {R : Type} [CommRing R]

/-- The sums and differences of three exponential expansions, allowing a fourth-degree error. -/
theorem row {T b c x y u v h : R} (hb : 2*b=1) :
    let Has {S : Type} [CommRing S] (T : S) (k : ℕ) (a c : S) : Prop := ∃ r, a=T^k*(c+T*r)
    let E {S : Type} [CommRing S] (T b c x : S) : S := 1+x*T+b*x^2*T^2+c*x^3*T^3
    ∀ (_hu : T^4 ∣ u-(E T b c (-x)+E T b c (-y)-2)) (_hv : T^4 ∣ v-(E T b c x+E T b c y-2))
      (_hg : T^4 ∣ h-(E T b c (x-y)+E T b c (y-x)-u-v-2)),
    Has T 1 u (-(x+y)) ∧ Has T 1 v (x+y) ∧ Has T 2 h (-2*(x*y)) ∧
    T^4 ∣ h+2*x*y*T^2 ∧ Has T 2 (u+v) ((x+y)^2-2*x*y) := by
  intro Has E hu hv hg
  obtain ⟨U,hU⟩ := hu
  obtain ⟨V,hV⟩ := hv
  obtain ⟨G,hG⟩ := hg
  unfold E at hU hV hG
  have a : u = (-(x+y))*T+b*(x^2+y^2)*T^2-c*(x^3+y^3)*T^3+T^4*U := by
    linear_combination hU
  have d : v = (x+y)*T+b*(x^2+y^2)*T^2+c*(x^3+y^3)*T^3+T^4*V := by
    linear_combination hV
  have f : h = -2*x*y*T^2+T^4*(G-U-V) := by
    linear_combination hG-hU-hV-2*x*y*T^2*hb
  refine ⟨⟨b*(x^2+y^2)-c*(x^3+y^3)*T+T^2*U,by rw [a];ring⟩,
    ⟨b*(x^2+y^2)+c*(x^3+y^3)*T+T^2*V,by rw [d];ring⟩,
    ⟨T*(G-U-V),by rw [f];ring⟩,⟨G-U-V,by rw [f];ring⟩,
    ⟨T*(U+V),?_⟩⟩
  linear_combination a+d+(x^2+y^2)*T^2*hb

theorem det_third {T m : R} {u v s : Fin 3 → R} :
    let Has {S : Type} [CommRing S] (T : S) (k : ℕ) (a c : S) : Prop := ∃ r, a=T^k*(c+T*r)
    let bracket {S : Type} [CommRing S] (a b : Fin 3 → S) : S := (a 1-a 0)*(b 2-b 0)-(a 2-a 0)*(b 1-b 0)
    ∀ (_A : ∀ i, Has T 2 (u i+v i) ((s i)^2-2*m)) (_B : ∀ i, Has T 1 (v i) (s i)),
    Has T 3 (bracket u v) (-bracket s (fun i => (s i)^2)) := by
  intro Has bracket A B
  have C := bracket_has A B
  unfold bracket at *
  convert C using 1 <;> ring

theorem common_diff {T m : R} {h : Fin 3 → R} (G : ∀ i, T^4 ∣ h i+2*m*T^2) (i : Fin 3) :
    let Has {S : Type} [CommRing S] (T : S) (k : ℕ) (a c : S) : Prop := ∃ r, a=T^k*(c+T*r)
    ∃ c, Has T 4 (h i-h 0) c := by
  intro Has
  obtain ⟨a,A⟩ := G i
  obtain ⟨b,B⟩ := G 0
  exact ⟨a-b,0,by linear_combination A-B⟩

theorem translated (u v g : Fin 3 → R) :
    let bracket {S : Type} [CommRing S] (a b : Fin 3 → S) : S := (a 1-a 0)*(b 2-b 0)-(a 2-a 0)*(b 1-b 0)
    let D := bracket u v
    let U := bracket g v
    let V := bracket u g
    let a := fun i => u i-2
    let b := fun i => v i-2
    let c := fun i => g i-u i-v i+2
    let d := bracket a b
    let x := bracket c b
    let y := bracket a c
    2*x*y-a 0*x*d-b 0*y*d+c 0*d^2 = 2*U*V-u 0*U*D-v 0*V*D+g 0*D^2 := by
  intro bracket
  dsimp only
  have d : bracket (fun i=>u i-2) (fun i=>v i-2)=bracket u v := by unfold bracket;ring
  have x : bracket (fun i=>g i-u i-v i+2) (fun i=>v i-2)=bracket g v-bracket u v := by unfold bracket;ring
  have y : bracket (fun i=>u i-2) (fun i=>g i-u i-v i+2)=bracket u g-bracket u v := by unfold bracket;ring
  rw [d,x,y]
  ring

/-- The residual retains its zero when the two linear columns are scaled by
elements whose product is one modulo the precision. -/
theorem scale {I a b : R} (P : I ∣ a*b-1) (u v g : Fin 3 → R) :
    let bracket {S : Type} [CommRing S] (a b : Fin 3 → S) : S := (a 1-a 0)*(b 2-b 0)-(a 2-a 0)*(b 1-b 0)
    ∀ (_H : I ∣ 2*bracket g v*bracket u g-u 0*bracket g v*bracket u v-
      v 0*bracket u g*bracket u v+g 0*(bracket u v)^2),
    let l := fun i => a*u i
    let m := fun i => b*v i
    I ∣ 2*bracket g m*bracket l g-l 0*bracket g m*bracket l m-
      m 0*bracket l g*bracket l m+g 0*(bracket l m)^2 := by
  intro bracket H
  dsimp only
  have D : bracket (fun i=>a*u i) (fun i=>b*v i)=a*b*bracket u v := by unfold bracket;ring
  have U : bracket g (fun i=>b*v i)=b*bracket g v := by unfold bracket;ring
  have V : bracket (fun i=>a*u i) g=a*bracket u g := by unfold bracket;ring
  rw [D,U,V]
  obtain ⟨r,hr⟩ := H
  obtain ⟨t,ht⟩ := P
  refine ⟨(a*b)^2*r-2*a*b*bracket g v*bracket u g*t,?_⟩
  linear_combination (a*b)^2*hr-2*a*b*bracket g v*bracket u g*ht

end DiameterRows


namespace DiameterResidual
open DiameterRows DiameterTaylor DiameterJet Polynomial

/-- Rotation adds the same residue to both endpoints while preserving their difference. -/
theorem shifted_row {R : Type} [CommRing R] (T b c : R) (hb : 2*b=1) (hc : 3*c=b) {n l A B : ℕ} (hn : (n:R)=0)
    (hl : l≤n) (hA : A≤n) (hB : B≤n) :
    let Has {S : Type} [CommRing S] (T : S) (k : ℕ) (a c : S) : Prop := ∃ r, a=T^k*(c+T*r)
    let E {S : Type} [CommRing S] (T b c x : S) : S := 1+x*T+b*x^2*T^2+c*x^3*T^3
    let z := E T b c 1
    let x := (A:R)+l
    let y := (B:R)+l
    let u := z^(n-l)*(z^(n-A)+z^(n-B))-2
    let v := z^l*(z^A+z^B)-2
    let h := z^A*z^(n-B)+z^B*z^(n-A)-u-v-2
    Has T 1 u (-(x+y)) ∧ Has T 1 v (x+y) ∧ Has T 2 h (-2*(x*y)) ∧
    T^4 ∣ h+2*x*y*T^2 ∧ Has T 2 (u+v) ((x+y)^2-2*x*y) := by
  intro Has E
  dsimp only
  apply row (b:=b) (c:=c) hb
  · have H := dvd_add (pair_power hb hc T (n-l) (n-A)) (pair_power hb hc T (n-l) (n-B))
    simp only [Nat.cast_sub hl,Nat.cast_sub hA,Nat.cast_sub hB,hn,zero_sub] at H
    convert H using 1; dsimp only [E]; ring_nf
  · have H := dvd_add (pair_power hb hc T l A) (pair_power hb hc T l B)
    convert H using 1; dsimp only [E]; ring_nf
  · have H := dvd_add (pair_power hb hc T A (n-B)) (pair_power hb hc T B (n-A))
    simp only [Nat.cast_sub hA,Nat.cast_sub hB,hn,zero_sub] at H
    convert H using 1; dsimp only [E]; ring_nf

theorem coeff_zero {K : Type} [Field K] {k : ℕ} {f c : K[X]} :
    let Has {S : Type} [CommRing S] (T : S) (k : ℕ) (a c : S) : Prop := ∃ r, a=T^k*(c+T*r)
    ∀ (_h : Has X k f c) (_d : X^(k+1) ∣ f),
    c.eval 0 = 0 := by
  intro Has h d
  obtain ⟨r,hr⟩ := h
  obtain ⟨q,hq⟩ := d
  rw [hr,pow_succ,mul_assoc] at hq
  have e := mul_left_cancel₀ (pow_ne_zero k (X_ne_zero (R:=K))) hq
  simpa using congrArg (fun a : K[X] => a.eval 0) e


set_option maxHeartbeats 800000 in
/-- Both obstructions for the same triple, with all six translated endpoints. -/
theorem moments {K : Type} [Field K] (b c : K[X]) (hb : 2*b=1) (hc : 3*c=b) {n l : ℕ} (hn : (n:K[X])=0)
    (hl : l≤n) (A B : Fin 3 → ℕ) (hA : ∀ i, A i≤n) (hB : ∀ i, B i≤n) :
    let bracket {S : Type} [CommRing S] (a b : Fin 3 → S) : S := (a 1-a 0)*(b 2-b 0)-(a 2-a 0)*(b 1-b 0)
    let E {S : Type} [CommRing S] (T b c x : S) : S := 1+x*T+b*x^2*T^2+c*x^3*T^3
    let z := E X b c 1
    let x := fun i => (A i:K[X])+l
    let y := fun i => (B i:K[X])+l
    let s := fun i => x i+y i
    let r := fun i => x i*y i
    let u := fun i => z^(n-A i)+z^(n-B i)
    let v := fun i => z^A i+z^B i
    let g := fun i => z^A i*z^(n-B i)+z^B i*z^(n-A i)
    X^9 ∣ z^n-1 →
    X^9 ∣ 2*bracket g v*bracket u g-u 0*bracket g v*bracket u v-
      v 0*bracket u g*bracket u v+g 0*(bracket u v)^2 →
    (8*(bracket s r)^2).eval 0 = 0 ∧
    (∀ m, (∀ i, r i=m) → (-2*m*((s 1-s 0)*(s 2-s 0)*(s 2-s 1))^2).eval 0 = 0) := by
  intro bracket E z x y s r u v g period raw
  let Has {S : Type} [CommRing S] (T : S) (k : ℕ) (a c : S) : Prop := ∃ r, a=T^k*(c+T*r)
  have hz : X^9 ∣ z^(n-l)*z^l-1 := by rwa [←pow_add,Nat.sub_add_cancel hl]
  have sc := scale hz u v g raw
  let U := fun i => z^(n-l)*u i
  let V := fun i => z^l*v i
  let a := fun i => U i-2
  let d := fun i => V i-2
  let h := fun i => g i-U i-V i+2
  have tr := translated U V g
  dsimp only at tr sc
  rw [←tr] at sc
  have rowH (i : Fin 3) : Has X 1 (a i) (-s i) ∧ Has X 1 (d i) (s i) ∧
      Has X 2 (h i) (-2*r i) ∧ X^4 ∣ h i+2*r i*X^2 ∧ Has X 2 (a i+d i) ((s i)^2-2*r i) := by
    have H := shifted_row X b c hb hc hn hl (hA i) (hB i)
    change Has X 1 (a i) (-s i) ∧ Has X 1 (d i) (s i) ∧
      Has X 2 (g i-a i-d i-2) (-2*(x i*y i)) ∧
      X^4 ∣ g i-a i-d i-2+2*x i*y i*X^2 ∧
      Has X 2 (a i+d i) ((s i)^2-2*x i*y i) at H
    have he : h i = g i-a i-d i-2 := by dsimp [h,a,d]; ring
    rw [he]
    simpa only [r,mul_assoc] using H
  have S := six (fun i => (rowH i).1) (fun i => (rowH i).2.1) (fun i => (rowH i).2.2.1)
  refine ⟨coeff_zero S ((pow_dvd_pow (X : K[X]) (by decide : 6+1≤9)).trans sc),?_⟩
  intro m hm
  have H := eight (fun i => (rowH i).1) (fun i => (rowH i).2.1)
    (hm 0 ▸ (rowH 0).2.2.1)
    (common_diff (fun i => hm i ▸ (rowH i).2.2.2.1))
    (det_third (fun i => hm i ▸ (rowH i).2.2.2.2) (fun i => (rowH i).2.1))
  exact coeff_zero H sc

end DiameterResidual


namespace DiameterRotation
open DiameterJet
variable {K : Type} [Field K]

/-- A common translation makes all three pair products equal when their
distinct sums and products are collinear. -/
theorem choose (x y : Fin 3 → K) :
    let bracket {S : Type} [CommRing S] (a b : Fin 3 → S) : S := (a 1-a 0)*(b 2-b 0)-(a 2-a 0)*(b 1-b 0)
    ∀ (_h : bracket (fun i => x i+y i) (fun i => x i*y i)=0) (_distinct : x 1+y 1≠x 0+y 0),
    ∃ l m : K, ∀ i, (x i+l)*(y i+l)=m := by
  intro bracket h distinct
  let s := fun i => x i+y i
  let r := fun i => x i*y i
  let l := -(r 1-r 0)/(s 1-s 0)
  have ne : s 1-s 0≠0 := sub_ne_zero.mpr distinct
  have rel : (s 1-s 0)*(r 2-r 0)-(s 2-s 0)*(r 1-r 0)=0 := h
  have one : (s 1-s 0)*l= -(r 1-r 0) := by dsimp only [l]; field_simp
  have two : (s 2-s 0)*l= -(r 2-r 0) := by
    dsimp only [l]
    field_simp
    linear_combination rel
  refine ⟨l,(x 0+l)*(y 0+l),?_⟩
  intro i
  fin_cases i
  · rfl
  · change (x 1+l)*(y 1+l)=(x 0+l)*(y 0+l)
    dsimp only [s,r] at one
    linear_combination one
  · change (x 2+l)*(y 2+l)=(x 0+l)*(y 0+l)
    dsimp only [s,r] at two
    linear_combination two

/-- Equal unordered-pair invariants force a repeated endpoint. -/
theorem repeated {a b c d : K} (s : a+b=c+d) (p : a*b=c*d) : a=c ∨ a=d := by
  have e : (a-c)*(a-d)=0 := by linear_combination a*s-p
  simpa [sub_eq_zero] using (mul_eq_zero.mp e)

/-- Pairwise-disjoint chords prevent the common translated product from vanishing. -/
theorem nonzero {x y : Fin 3 → K} {l m : K} (p : ∀ i, (x i+l)*(y i+l)=m)
    (xx : x 0≠x 1) (xy : x 0≠y 1) (yx : y 0≠x 1) (yy : y 0≠y 1) : m≠0 := by
  intro e
  have a := mul_eq_zero.mp ((p 0).trans e)
  have b := mul_eq_zero.mp ((p 1).trans e)
  rcases a with h|h <;> rcases b with k|k
  · exact xx (add_right_cancel (h.trans k.symm))
  · exact xy (add_right_cancel (h.trans k.symm))
  · exact yx (add_right_cancel (h.trans k.symm))
  · exact yy (add_right_cancel (h.trans k.symm))

end DiameterRotation


namespace DiameterSpecialize
open Polynomial DiameterTaylor DiameterJet DiameterResidual

theorem map_F {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (z : R) (n : ℕ) (A B : Fin 3 → ℕ) :
    let bracket {S : Type} [CommRing S] (a b : Fin 3 → S) : S := (a 1-a 0)*(b 2-b 0)-(a 2-a 0)*(b 1-b 0)
    let F {S : Type} [CommRing S] (z : S) (n : ℕ) (A B : Fin 3 → ℕ) : S :=
      let u := fun i => z^(n-A i)+z^(n-B i)
      let v := fun i => z^A i+z^B i
      let g := fun i => z^A i*z^(n-B i)+z^B i*z^(n-A i)
      2*bracket g v*bracket u g-u 0*bracket g v*bracket u v-
        v 0*bracket u g*bracket u v+g 0*(bracket u v)^2
    f (F z n A B)=F (f z) n A B := by
  intro bracket F
  simp [F,bracket,map_ofNat]

theorem moments_mod {p : ℕ} (hp : p.Prime) (large : 9≤p) (A B : Fin 3 → ℕ) (hA : ∀ i, A i≤p) (hB : ∀ i, B i≤p) :
    let bracket {S : Type} [CommRing S] (a b : Fin 3 → S) : S := (a 1-a 0)*(b 2-b 0)-(a 2-a 0)*(b 1-b 0)
    let F {S : Type} [CommRing S] (z : S) (n : ℕ) (A B : Fin 3 → ℕ) : S :=
      let u := fun i => z^(n-A i)+z^(n-B i)
      let v := fun i => z^A i+z^B i
      let g := fun i => z^A i*z^(n-B i)+z^B i*z^(n-A i)
      2*bracket g v*bracket u g-u 0*bracket g v*bracket u v-
        v 0*bracket u g*bracket u v+g 0*(bracket u v)^2
    ∀ (_res : cyclotomic p ℚ ∣ F (X : ℚ[X]) p A B) {l : ℕ} (_hl : l≤p),
    let x := fun i => (A i:ZMod p)+l
    let y := fun i => (B i:ZMod p)+l
    let s := fun i => x i+y i
    let r := fun i => x i*y i
    bracket s r=0 ∧ (∀ m, (∀ i, r i=m) →
      m*((s 1-s 0)*(s 2-s 0)*(s 2-s 1))^2=0) := by
  intro bracket F res l hl
  let E {S : Type} [CommRing S] (T b c x : S) : S := 1+x*T+b*x^2*T^2+c*x^3*T^3
  let : Fact p.Prime := ⟨hp⟩
  intro x y s r
  have two : (2:ZMod p)≠0 := by
    exact fun e => Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p) ((ZMod.natCast_eq_zero_iff 2 p).mp e)
  have three : (3:ZMod p)≠0 := by
    exact fun e => Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p) ((ZMod.natCast_eq_zero_iff 3 p).mp e)
  let b : (ZMod p)[X] := C (2:ZMod p)⁻¹
  let c : (ZMod p)[X] := C ((2:ZMod p)⁻¹*(3:ZMod p)⁻¹)
  have hb : 2*b=1 := by
    change C 2*C _=1
    rw [←C_mul,mul_inv_cancel₀ two,C_1]
  have hc : 3*c=b := by
    change C 3*C _=C _
    rw [←C_mul];congr 1;field_simp
  let z := E X b c 1
  have hz : X ∣ z-1 := ⟨1+b*X+c*X^2,by dsimp [z,E];ring⟩
  have aug : (F (X:ℤ[X]) p A B).eval 1=0 := by
    change (evalRingHom (1:ℤ)) (F X p A B)=0
    rw [map_F]; simp
  have invol : cyclotomic p ℚ ∣ (F (X:ℤ[X]) p A B).map (Int.castRingHom ℚ) := by
    change cyclotomic p ℚ ∣ mapRingHom _ (F X p A B)
    rw [map_F];simpa using res
  have H := DiameterPrimeMoments.vanishing_nine hp large invol aug z hz
  change X^9 ∣ eval₂RingHom (Int.castRingHom _) z (F X p A B) at H
  rw [map_F] at H
  simp only [coe_eval₂RingHom,eval₂_X] at H
  have period : X^9 ∣ z^p-1 := by
    obtain ⟨q,hq⟩ := hz
    have e : z=1+X*q := by linear_combination hq
    rw [e,add_pow_char,one_pow,add_sub_cancel_left,mul_pow]
    exact (pow_dvd_pow (X:(ZMod p)[X]) large).trans (dvd_mul_right _ _)
  have np : (p:(ZMod p)[X])=0 := by
    rw [←C_eq_natCast, ZMod.natCast_self,C_0]
  obtain ⟨six,eight⟩ := moments b c hb hc np hl A B hA hB period H
  have eight_nz : (8:ZMod p)≠0 := by
    exact fun e => Nat.not_dvd_of_pos_of_lt (by decide : 0<8) (by omega : 8<p) ((ZMod.natCast_eq_zero_iff 8 p).mp e)
  constructor
  · simpa [bracket,s,x,y,r,eight_nz] using six
  · intro m hm
    have hm' (i) : ((A i:(ZMod p)[X])+l)*((B i:(ZMod p)[X])+l)=C m := by
      simpa [r,x,y] using congrArg (C : ZMod p → (ZMod p)[X]) (hm i)
    have G := eight (C m) hm'
    simp only [eval_mul,eval_neg,eval_ofNat,eval_C,eval_pow,eval_sub,eval_add,eval_natCast] at G
    rw [mul_assoc] at G
    exact (mul_eq_zero.mp G).resolve_left (neg_ne_zero.mpr two)

end DiameterSpecialize


namespace DiameterPrimePairs
open Polynomial DiameterJet DiameterRotation DiameterSpecialize

/-- For three disjoint pairs, collinearity allows either three equal sums or
three different sums. The second case violates the eighth moment. -/
theorem parallel {p : ℕ} (hp : p.Prime) (large : 9≤p) (A B : Fin 3 → ℕ) (hA : ∀ i, A i<p) (hB : ∀ i, B i<p)
    (dis : ∀ i j, i≠j → A i≠A j ∧ A i≠B j ∧ B i≠A j ∧ B i≠B j) :
    let bracket {S : Type} [CommRing S] (a b : Fin 3 → S) : S := (a 1-a 0)*(b 2-b 0)-(a 2-a 0)*(b 1-b 0)
    let F {S : Type} [CommRing S] (z : S) (n : ℕ) (A B : Fin 3 → ℕ) : S :=
      let u := fun i => z^(n-A i)+z^(n-B i)
      let v := fun i => z^A i+z^B i
      let g := fun i => z^A i*z^(n-B i)+z^B i*z^(n-A i)
      2*bracket g v*bracket u g-u 0*bracket g v*bracket u v-
        v 0*bracket u g*bracket u v+g 0*(bracket u v)^2
    ∀ (_res : cyclotomic p ℚ ∣ F (X : ℚ[X]) p A B),
    ∀ i, (A i:ZMod p)+B i=(A 0:ZMod p)+B 0 := by
  intro bracket F res
  let : Fact p.Prime := ⟨hp⟩
  let x := fun i => (A i:ZMod p)
  let y := fun i => (B i:ZMod p)
  let s := fun i => x i+y i
  let r := fun i => x i*y i
  have cong {a b : ℕ} (ha : a<p) (hb : b<p) (hne : a≠b) : (a:ZMod p)≠b := by
    intro eq
    apply hne
    have h := congrArg ZMod.val eq
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using h
  have neither (i j : Fin 3) (h : i≠j) (e : s i=s j) : r i≠r j := by
    intro f
    rcases repeated e f with h1|h2
    · exact cong (hA i) (hA j) (dis i j h).1 h1
    · exact cong (hA i) (hB j) (dis i j h).2.1 h2
  have six : bracket s r=0 := by
    simpa [s,r,x,y] using
      (moments_mod hp large A B (fun i => (hA i).le) (fun i => (hB i).le) res (Nat.zero_le p)).1
  have det : (s 1-s 0)*(r 2-r 0)-(s 2-s 0)*(r 1-r 0)=0 := six
  by_cases h10 : s 1=s 0
  · have h20 : s 2=s 0 := by
      rw [h10,sub_self,zero_mul,zero_sub,neg_eq_zero] at det
      exact sub_eq_zero.mp ((mul_eq_zero.mp det).resolve_right (sub_ne_zero.mpr (neither 1 0 (by decide) h10)))
    intro i
    fin_cases i
    · rfl
    · exact h10
    · exact h20
  have h20 : s 2≠s 0 := by
    intro e
    rw [e,sub_self,zero_mul,sub_zero] at det
    exact neither 2 0 (by decide) e (sub_eq_zero.mp ((mul_eq_zero.mp det).resolve_left (sub_ne_zero.mpr h10)))
  have h21 : s 2≠s 1 := by
    intro e
    rw [e] at det
    have t : (s 1-s 0)*(r 2-r 1)=0 := by linear_combination det
    exact neither 2 1 (by decide) e (sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (sub_ne_zero.mpr h10)))
  obtain ⟨l,m,eq⟩ := choose x y six h10
  have nz := nonzero eq (cong (hA 0) (hA 1) (dis 0 1 (by decide)).1)
    (cong (hA 0) (hB 1) (dis 0 1 (by decide)).2.1)
    (cong (hB 0) (hA 1) (dis 0 1 (by decide)).2.2.1)
    (cong (hB 0) (hB 1) (dis 0 1 (by decide)).2.2.2)
  have e8 := (moments_mod hp large A B (fun i => (hA i).le) (fun i => (hB i).le)
    res (ZMod.val_lt l).le).2 m (by simpa only [ZMod.natCast_zmod_val] using eq)
  have shift (i j : Fin 3) : x i+l+(y i+l)-(x j+l+(y j+l))=s i-s j := by dsimp only [s];ring
  change m*((x 1+↑l.val+(y 1+↑l.val)-(x 0+↑l.val+(y 0+↑l.val)))*
    (x 2+↑l.val+(y 2+↑l.val)-(x 0+↑l.val+(y 0+↑l.val)))*
    (x 2+↑l.val+(y 2+↑l.val)-(x 1+↑l.val+(y 1+↑l.val))))^2=0 at e8
  simp only [ZMod.natCast_zmod_val,shift] at e8
  exact False.elim ((mul_ne_zero nz (pow_ne_zero _ (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr h10) (sub_ne_zero.mpr h20)) (sub_ne_zero.mpr h21)))) e8)

end DiameterPrimePairs


namespace DiameterEqualSums
open Polynomial DiameterJet DiameterSpecialize DiameterRotation

theorem residual {K : Type} [Field K] [CharZero K] (v : Fin 3 → K) (k : K) (hk : k≠0) (hv : Function.Injective v) :
    let bracket {S : Type} [CommRing S] (a b : Fin 3 → S) : S := (a 1-a 0)*(b 2-b 0)-(a 2-a 0)*(b 1-b 0)
    let u := fun i => k*v i
    let g := fun i => k*(v i)^2-2
    2*bracket g v*bracket u g-u 0*bracket g v*bracket u v-v 0*bracket u g*bracket u v+
      g 0*(bracket u v)^2≠0 := by
  intro bracket u g
  have e : 2*bracket g v*bracket u g-u 0*bracket g v*bracket u v-v 0*bracket u g*bracket u v+
      g 0*(bracket u v)^2 = -2*k^3*((v 1-v 0)*(v 2-v 0)*(v 2-v 1))^2 := by
    dsimp only [u,g,bracket];ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hk)) (pow_ne_zero _ (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr (hv.ne (by decide))) (sub_ne_zero.mpr (hv.ne (by decide))))
    (sub_ne_zero.mpr (hv.ne (by decide)))))

theorem nonzero {p : ℕ} (hp : 0<p) (A B : Fin 3 → ℕ) (hA : ∀ i, A i<p) (hB : ∀ i, B i<p)
    (dis : ∀ i j, i≠j → A i≠A j ∧ A i≠B j ∧ B i≠A j ∧ B i≠B j) (sums : ∀ i, (A i:ZMod p)+B i=(A 0:ZMod p)+B 0) :
    let bracket {S : Type} [CommRing S] (a b : Fin 3 → S) : S := (a 1-a 0)*(b 2-b 0)-(a 2-a 0)*(b 1-b 0)
    let F {S : Type} [CommRing S] (z : S) (n : ℕ) (A B : Fin 3 → ℕ) : S :=
      let u := fun i => z^(n-A i)+z^(n-B i)
      let v := fun i => z^A i+z^B i
      let g := fun i => z^A i*z^(n-B i)+z^B i*z^(n-A i)
      2*bracket g v*bracket u g-u 0*bracket g v*bracket u v-
        v 0*bracket u g*bracket u v+g 0*(bracket u v)^2
    ¬cyclotomic p ℚ ∣ F (X:ℚ[X]) p A B := by
  intro bracket F
  let : NeZero p := ⟨hp.ne'⟩
  let z := Complex.exp (2*Real.pi*Complex.I/p)
  have prim : IsPrimitiveRoot z p := Complex.isPrimitiveRoot_exp p hp.ne'
  have zn : z≠0 := Complex.exp_ne_zero _
  let a := fun i => z^(A i)
  let b := fun i => z^(B i)
  let v := fun i => a i+b i
  let m := a 0*b 0
  have mn : m≠0 := mul_ne_zero (pow_ne_zero _ zn) (pow_ne_zero _ zn)
  have prod (i) : a i*b i=m := by
    change z^A i*z^B i=z^A 0*z^B 0
    rw [←pow_add,←pow_add]
    have mod : (A i+B i)%p=(A 0+B 0)%p := by
      have h := congrArg ZMod.val (show ((A i+B i:ℕ):ZMod p)=(A 0+B 0:ℕ) by simpa using sums i)
      simpa only [ZMod.val_natCast] using h
    have pw (k : ℕ) : z^(k%p)=z^k := by
      conv_rhs => rw [←Nat.mod_add_div k p,pow_add,pow_mul,prim.pow_eq_one,one_pow,mul_one]
    rw [←pw (A i+B i),mod,pw]
  have inj : Function.Injective v := by
    intro i j h
    by_contra ne
    rcases repeated h ((prod i).trans (prod j).symm) with t|t
    · exact (dis i j ne).1 (prim.pow_inj (hA i) (hA j) t)
    · exact (dis i j ne).2.1 (prim.pow_inj (hA i) (hB j) t)
  have inv (j : ℕ) (hj : j≤p) : z^(p-j)=(z^j)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_add,Nat.sub_add_cancel hj,prim.pow_eq_one]
  have u (i) : z^(p-A i)+z^(p-B i)=m⁻¹*v i := by
    rw [inv _ (hA i).le,inv _ (hB i).le]
    change (a i)⁻¹+(b i)⁻¹=m⁻¹*(a i+b i)
    rw [←prod i];field_simp [show a i≠0 from pow_ne_zero _ zn,show b i≠0 from pow_ne_zero _ zn];ring
  have g (i) : z^A i*z^(p-B i)+z^B i*z^(p-A i)=m⁻¹*(v i)^2-2 := by
    rw [inv _ (hA i).le,inv _ (hB i).le]
    change a i*(b i)⁻¹+b i*(a i)⁻¹=m⁻¹*(a i+b i)^2-2
    rw [←prod i];field_simp [show a i≠0 from pow_ne_zero _ zn,show b i≠0 from pow_ne_zero _ zn];ring
  intro h
  rw [prim.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hp)] at h
  have zero := minpoly.dvd_iff.mp h
  change (aeval z).toRingHom (F X p A B) = 0 at zero
  rw [map_F] at zero
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] at zero
  change F z p A B=0 at zero
  dsimp only [F] at zero
  rw [show (fun i => z^(p-A i)+z^(p-B i))=(fun i => m⁻¹*v i) from funext u,
      show (fun i => z^A i*z^(p-B i)+z^B i*z^(p-A i))=(fun i => m⁻¹*(v i)^2-2) from funext g] at zero
  simp only [u,g] at zero
  exact residual v m⁻¹ (inv_ne_zero mn) inj zero

end DiameterEqualSums


namespace DiameterSeven
open Polynomial DiameterSpecialize
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem check :
    let bracket {S : Type} [CommRing S] (a b : Fin 3 → S) : S := (a 1-a 0)*(b 2-b 0)-(a 2-a 0)*(b 1-b 0)
    let F {S : Type} [CommRing S] (z : S) (n : ℕ) (A B : Fin 3 → ℕ) : S :=
      let u := fun i => z^(n-A i)+z^(n-B i)
      let v := fun i => z^A i+z^B i
      let g := fun i => z^A i*z^(n-B i)+z^B i*z^(n-A i)
      2*bracket g v*bracket u g-u 0*bracket g v*bracket u v-
        v 0*bracket u g*bracket u v+g 0*(bracket u v)^2
    ∀ a b c d e f : Fin 7, a<b → c<d → e<f →
    a≠c ∧ a≠d ∧ b≠c ∧ b≠d → a≠e ∧ a≠f ∧ b≠e ∧ b≠f →
    c≠e ∧ c≠f ∧ d≠e ∧ d≠f →
    F (7:ZMod 29) 7 ![a.val,c.val,e.val] ![b.val,d.val,f.val]≠0 := by
  intro bracket F
  dsimp only [F,bracket]
  decide +kernel

theorem reduce (A B : Fin 3 → ℕ) :
    let bracket {S : Type} [CommRing S] (a b : Fin 3 → S) : S := (a 1-a 0)*(b 2-b 0)-(a 2-a 0)*(b 1-b 0)
    let F {S : Type} [CommRing S] (z : S) (n : ℕ) (A B : Fin 3 → ℕ) : S :=
      let u := fun i => z^(n-A i)+z^(n-B i)
      let v := fun i => z^A i+z^B i
      let g := fun i => z^A i*z^(n-B i)+z^B i*z^(n-A i)
      2*bracket g v*bracket u g-u 0*bracket g v*bracket u v-
        v 0*bracket u g*bracket u v+g 0*(bracket u v)^2
    ∀ (_res : cyclotomic 7 ℚ ∣ F (X : ℚ[X]) 7 A B),
    F (7:ZMod 29) 7 A B=0 := by
  intro bracket F res
  have aug : (F (X:ℤ[X]) 7 A B).eval 1=0 := by
    change (evalRingHom (1:ℤ)) (F X 7 A B)=0
    rw [map_F]; simp
  have invol : cyclotomic 7 ℚ ∣ (F (X:ℤ[X]) 7 A B).map (Int.castRingHom ℚ) := by
    change cyclotomic 7 ℚ ∣ mapRingHom _ (F X 7 A B)
    rw [map_F];simpa using res
  obtain ⟨q,hq⟩ := DiameterPrimeMoments.factor (by decide : Nat.Prime 7) invol aug
  let ev := eval₂RingHom (Int.castRingHom (ZMod 29)) (7:ZMod 29)
  have t := congrArg ev hq
  rw [map_F,map_mul,map_sub,map_pow,map_one] at t
  rw [show ev X=(7:ZMod 29) from eval₂_X ..] at t
  change F (7:ZMod 29) 7 A B=((7:ZMod 29)^7-1)*ev q at t
  simpa only [show (7:ZMod 29)^7-1=0 by decide,zero_mul] using t
end DiameterSeven


namespace DiameterAllPrimes
open Polynomial DiameterSpecialize

theorem exclude {n : ℕ} (hp : n.Prime) (a b c : ℕ × ℕ) (ha : a.1<a.2) (ha' : a.2<n) (hb : b.1<b.2) (hb' : b.2<n)
    (hc : c.1<c.2) (hc' : c.2<n) (ab : a.1≠b.1 ∧ a.1≠b.2 ∧ a.2≠b.1 ∧ a.2≠b.2)
    (ac : a.1≠c.1 ∧ a.1≠c.2 ∧ a.2≠c.1 ∧ a.2≠c.2) (bc : b.1≠c.1 ∧ b.1≠c.2 ∧ b.2≠c.1 ∧ b.2≠c.2) :
    let bracket {S : Type} [CommRing S] (a b : Fin 3 → S) : S := (a 1-a 0)*(b 2-b 0)-(a 2-a 0)*(b 1-b 0)
    let F {S : Type} [CommRing S] (z : S) (n : ℕ) (A B : Fin 3 → ℕ) : S :=
      let u := fun i => z^(n-A i)+z^(n-B i)
      let v := fun i => z^A i+z^B i
      let g := fun i => z^A i*z^(n-B i)+z^B i*z^(n-A i)
      2*bracket g v*bracket u g-u 0*bracket g v*bracket u v-
        v 0*bracket u g*bracket u v+g 0*(bracket u v)^2
    ¬cyclotomic n ℚ ∣ F (X : ℚ[X]) n ![a.1,b.1,c.1] ![a.2,b.2,c.2] := by
  intro bracket F
  let A := ![a.1,b.1,c.1]
  let B := ![a.2,b.2,c.2]
  have hA (i) : A i<n := by fin_cases i <;> first | exact ha.trans ha' | exact hb.trans hb' | exact hc.trans hc'
  have hB (i) : B i<n := by fin_cases i <;> first | exact ha' | exact hb' | exact hc'
  have dis : ∀ i j, i≠j → A i≠A j ∧ A i≠B j ∧ B i≠A j ∧ B i≠B j := by
    intro i j ne
    fin_cases i <;> fin_cases j <;> simp_all [A,B,Ne.symm]
  intro h
  by_cases large : 9≤n
  · exact DiameterEqualSums.nonzero hp.pos A B hA hB dis (DiameterPrimePairs.parallel hp large A B hA hB dis h) h
  have hn : n=7 := by
    have atLeast : 6≤n := by omega
    have hn6 : n≠6 := by rintro rfl;exact (by decide : ¬Nat.Prime 6) hp
    have hn8 : n≠8 := by rintro rfl;exact (by decide : ¬Nat.Prime 8) hp
    omega
  subst n
  let f (t : ℕ) (h : t<7) : Fin 7 := ⟨t,h⟩
  have lift {j k : ℕ} (hj : j<7) (hk : k<7) (ne : j≠k) : f j hj≠f k hk := by
    exact fun e => ne (congrArg Fin.val e)
  have P := DiameterSeven.check (f a.1 (ha.trans ha')) (f a.2 ha') (f b.1 (hb.trans hb'))
    (f b.2 hb') (f c.1 (hc.trans hc')) (f c.2 hc') ha hb hc
    ⟨lift _ _ ab.1,lift _ _ ab.2.1,lift _ _ ab.2.2.1,lift _ _ ab.2.2.2⟩
    ⟨lift _ _ ac.1,lift _ _ ac.2.1,lift _ _ ac.2.2.1,lift _ _ ac.2.2.2⟩
    ⟨lift _ _ bc.1,lift _ _ bc.2.1,lift _ _ bc.2.2.1,lift _ _ bc.2.2.2⟩
  exact P (DiameterSeven.reduce A B h)
end DiameterAllPrimes

namespace OMA.R_oeis_a358746_R1
open Polynomial ComplexConjugate DiameterCircles OMA.S_oeis_a358746

/-- Project the common endpoint of two chords onto the line through their other ends.
For five distinct endpoints at composite order the projection must avoid the third circle. -/
def H1 : Prop := ∀ n : ℕ, Odd n → 3≤n → ¬ n.Prime → ∀ i j k s t : ℕ,
  i<n → j<n → k<n → s<t → t<n → i≠j → i≠k → j≠k →
  (s≠i ∧ s≠j ∧ s≠k) → (t≠i ∧ t≠j ∧ t≠k) →
  let z := fun h : ℕ => (X : ℚ[X])^h
  let w := fun h : ℕ => (X : ℚ[X])^(n-h)
  let U := z i+z j+z k-z j*z k*w i
  let V := w i+w j+w k-w j*w k*z i
  ¬ cyclotomic n ℚ ∣ U*V-(w s+w t)*U-(z s+z t)*V+2*(z s*w t+z t*w s)

/-- At composite order the concurrence residual for six distinct endpoints must be nonzero at a primitive
root. It is computed without solving for an intersection or dividing by a minor. -/
def H2 : Prop := ∀ n : ℕ, Odd n → 3≤n → ¬ n.Prime → ∀ a b c : ℕ × ℕ,
  a.1<a.2 → a.2<n → b.1<b.2 → b.2<n → c.1<c.2 → c.2<n →
  (a.1≠b.1 ∧ a.1≠b.2 ∧ a.2≠b.1 ∧ a.2≠b.2) →
  (a.1≠c.1 ∧ a.1≠c.2 ∧ a.2≠c.1 ∧ a.2≠c.2) →
  (b.1≠c.1 ∧ b.1≠c.2 ∧ b.2≠c.1 ∧ b.2≠c.2) →
  let z := fun h : ℕ => (X : ℚ[X])^h
  let w := fun h : ℕ => (X : ℚ[X])^(n-h)
  let u := fun e : ℕ × ℕ => w e.1+w e.2
  let v := fun e : ℕ × ℕ => z e.1+z e.2
  let g := fun e : ℕ × ℕ => z e.1*w e.2+z e.2*w e.1
  let D := (u b-u a)*(v c-v a)-(u c-u a)*(v b-v a)
  let U := (g b-g a)*(v c-v a)-(g c-g a)*(v b-v a)
  let V := (u b-u a)*(g c-g a)-(u c-u a)*(g b-g a)
  ¬ cyclotomic n ℚ ∣ 2*U*V-u a*U*D-v a*V*D+g a*D^2

theorem shared (arith : H1) {n i j k s t : ℕ} (ho : Odd n) (hn : 3≤n)
    (hi : i<n) (hj : j<n) (hk : k<n) (hst : s<t) (ht : t<n)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hij' : ¬ ((s=i ∧ t=j) ∨ (s=j ∧ t=i))) (hik' : ¬ ((s=i ∧ t=k) ∨ (s=k ∧ t=i)))
    {p : ℂ} (outside : ∀ l<n, p≠vert n l) (ab : OnCircle n p (i,j)) (ac : OnCircle n p (i,k))
    (other : OnCircle n p (s,t)) : False := by
  have pos : 0<n := by omega
  have hp := outside i hi
  have avoid (l r : ℕ) (hr : r<n) (L : OnCircle n p (l,r))
      (N : ¬ ((l=i ∧ r=j) ∨ (l=j ∧ r=i)))
      (M : ¬ ((l=i ∧ r=k) ∨ (l=k ∧ r=i))) : l≠i ∧ l≠j ∧ l≠k := by
    refine ⟨?_,?_,?_⟩
    · intro e
      subst l
      apply star_impossible hp (vert_inj pos hj hk hjk)
        (vert_inj pos hj hr (by grind)) (vert_inj pos hk hr (by grind))
        (unit_vert n j) (unit_vert n k) (unit_vert n r) ab ac L
    · intro e
      subst l
      apply path_impossible hp (outside j hj) (vert_inj pos hj hk hjk)
        (vert_inj pos hi hr (by grind)) (unit_vert n i) (unit_vert n j) (unit_vert n k)
        (unit_vert n r) (odd_products ho pos j k i r) ab ac L
    · intro e
      subst l
      apply path_impossible hp (outside k hk) (vert_inj pos hk hj hjk.symm)
        (vert_inj pos hi hr (by grind)) (unit_vert n i) (unit_vert n k) (unit_vert n j)
        (unit_vert n r) (odd_products ho pos k j i r) ac ab L
  have ns := avoid s t ht other hij' hik'
  have nt := avoid t s (hst.trans ht) (swap other) (by grind) (by grind)
  have P := projection hp (vert_inj pos hj hk hjk) (unit_vert n j) (unit_vert n k)
    (thales ab) (thales ac)
  have Q := congrArg (fun x : ℂ => conj x) P
  simp only [map_mul,map_ofNat,map_sub,map_add,starRingEnd_self_apply] at Q
  have reduced := fun h => arith n ho hn h i j k s t hi hj hk hst ht hij hik hjk ns nt
  apply (Classical.em n.Prime).elim
    (fun prime => DiameterPrime.prime_projection prime i j k s t hi hj hk (hst.trans ht) ht ns nt)
    reduced
  apply (dvd_iff_eval pos _).2
  simp only [map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat]
  simp only [conjugate_pow pos hi.le,conjugate_pow pos hj.le,conjugate_pow pos hk.le,
    conjugate_pow pos ht.le,conjugate_pow pos (hst.trans ht).le]
  simp only [root_pow]
  rw [←P,←Q]
  linear_combination 2 * thales other

theorem separate (arith : H1) {n : ℕ} (ho : Odd n) (hn : 3≤n) {p : ℂ}
    (outside : ∀ k<n, p≠vert n k) (a b c : ℕ × ℕ)
    (ha : a.1<a.2 ∧ a.2<n ∧ OnCircle n p a) (hb : b.1<b.2 ∧ b.2<n ∧ OnCircle n p b)
    (hc : c.1<c.2 ∧ c.2<n ∧ OnCircle n p c) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    a.1≠b.1 ∧ a.1≠b.2 ∧ a.2≠b.1 ∧ a.2≠b.2 := by
  obtain ⟨u,v⟩ := a
  obtain ⟨w,x⟩ := b
  obtain ⟨s,t⟩ := c
  change u<v ∧ v<n ∧ _ at ha
  change w<x ∧ x<n ∧ _ at hb
  change s<t ∧ t<n ∧ _ at hc
  have A := ha.2.2
  have B := hb.2.2
  have R := hc.2.2
  have As := swap A
  have Bs := swap B
  have uv := ha.1
  have wx := hb.1
  have st := hc.1
  have vn := ha.2.1
  have xn := hb.2.1
  have tn := hc.2.1
  have un := uv.trans vn
  have wn := wx.trans xn
  constructor
  · intro h
    change u=w at h
    subst w
    apply shared arith ho hn un vn xn st tn uv.ne wx.ne _ _ _ outside A B R <;> grind
  constructor
  · intro h
    change u=x at h
    subst x
    apply shared arith ho hn un vn wn st tn uv.ne wx.ne' _ _ _ outside A Bs R <;> grind
  constructor
  · intro h
    change v=w at h
    subst w
    apply shared arith ho hn vn un xn st tn uv.ne' wx.ne _ _ _ outside As B R <;> grind
  · intro h
    change v=x at h
    subst x
    apply shared arith ho hn vn un wn st tn uv.ne' wx.ne' _ _ _ outside As Bs R <;> grind

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358746.main := by
  intro incident disjoint n ho hn p outside lower
  let S := {s : ℕ × ℕ | s.1<s.2 ∧ s.2<n ∧ OnCircle n p s}
  change 2 ≤ S.ncard at lower
  change S.ncard = 2
  by_contra! many
  have ht : 2<S.ncard := by omega
  have fin : S.Finite := ((Set.finite_Iio n).prod (Set.finite_Iio n)).subset
    (fun s hs => ⟨hs.1.trans hs.2.1, hs.2.1⟩)
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := (Set.two_lt_ncard_iff fin).1 ht
  have pos : 0<n := by omega
  have ab := separate incident ho hn outside a b c ha hb hc hab hac hbc
  have ac := separate incident ho hn outside a c b ha hc hb hac hab hbc.symm
  have bc := separate incident ho hn outside b c a hb hc ha hbc hab.symm hac.symm
  apply (Classical.em n.Prime).symm.elim
    (fun h => disjoint n ho hn h a b c ha.1 ha.2.1 hb.1 hb.2.1 hc.1 hc.2.1 ab ac bc)
    (fun hp => DiameterAllPrimes.exclude hp a b c ha.1 ha.2.1 hb.1 hb.2.1 hc.1 hc.2.1 ab ac bc)
  apply (dvd_iff_eval pos _).2
  simp only [map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat]
  simp only [conjugate_pow pos (ha.1.trans ha.2.1).le,conjugate_pow pos ha.2.1.le,
    conjugate_pow pos (hb.1.trans hb.2.1).le,conjugate_pow pos hb.2.1.le,
    conjugate_pow pos (hc.1.trans hc.2.1).le,conjugate_pow pos hc.2.1.le]
  simp only [root_pow]
  exact eliminate (thales ha.2.2) (thales hb.2.2) (thales hc.2.2)

end OMA.R_oeis_a358746_R1
