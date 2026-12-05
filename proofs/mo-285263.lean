import OMAStatements.S_mo_285263

/-!
# A model for the signed Coxeter presentation

Credit: @mwbimh.

In a complex Clifford algebra we choose unit vectors whose pairwise products
have the prescribed signed powers. This construction allows either sign at
exponents greater than two and gives the negative sign at exponent two.

For the remaining signs, mark the conjugates of the commuting simple pairs
which require a positive sign. Crossing a wall acts on a chamber and two
coordinates over the field of two elements. A dihedral relator visits its
list of walls twice. The resulting change in the first coordinate counts
marked pairs in this list modulo two. The second coordinate returns to its
initial value. At exponent two the list consists of the two simple walls,
so the change is exactly their mark.

The Clifford signs at larger exponents can absorb any extra signs from the
wall action. Identifying the two central involutions in the direct product
then gives all prescribed relations and leaves a nonidentity involution.
-/

open Polynomial OMA.S_mo_285263
open scoped Polynomial
noncomputable section
namespace Spin

def sign (b : Bool) : ℂ := if b then -1 else 1

def rootOrder (m : ℕ) (b : Bool) := if b then 2*m else m
def root (m : ℕ) (b : Bool) := Complex.exp (2 * Real.pi * Complex.I / rootOrder m b)

theorem root_spec (m : ℕ) (b : Bool) (hm : 2 ≤ m) (hb : m=2 → b=true) :
    root m b ≠ 0 ∧ root m b ≠ (root m b)⁻¹ ∧ (root m b)^m = sign b := by
  have hlarge : 2 < rootOrder m b := by cases b <;> simp_all [rootOrder] <;> omega
  have h : IsPrimitiveRoot (root m b) (rootOrder m b) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hn : root m b ≠ 0 := Complex.exp_ne_zero _
  refine ⟨hn,fun he => h.pow_ne_one_of_pos_of_lt (by decide : 2≠0) hlarge (by
    rw [pow_two]; nth_rw 1 [he]; exact inv_mul_cancel₀ hn),?_⟩
  cases b with
  | false => exact h.pow_eq_one
  | true =>
    have hpow : ((root m true)^m)^2 = 1 := by
      rw [←pow_mul,Nat.mul_comm]; exact h.pow_eq_one
    have hno : (root m true)^m ≠ 1 := h.pow_ne_one_of_pos_of_lt (by omega) (by simp [rootOrder]; omega)
    simpa only [sign,if_true] using (sq_eq_one_iff.mp hpow).resolve_left hno

theorem pair_power {A : Type*} [Ring A] [Algebra ℂ A] (a b : A)
    (ha : a*a=1) (hb : b*b=1) (m : ℕ) (d : Bool) (hd : 2 ≤ m) (h2 : m=2 → d=true)
    (hp : a*b+b*a=algebraMap ℂ A (root m d+(root m d)⁻¹)) :
    (a*b)^m = algebraMap ℂ A (sign d) := by
  let z := a*b
  let u := root m d
  obtain ⟨hn,hu,hm⟩ := root_spec m d hd h2
  change u≠0 at hn
  change u≠u⁻¹ at hu
  change u^m=sign d at hm
  have hmi : u⁻¹^m=sign d := by rw [inv_pow,hm]; cases d <;> simp [sign]
  let f : ℂ[X] := X^m-C (sign d)
  have left : X-C u ∣ f := dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot.def,f,hm])
  have right : X-C u⁻¹ ∣ f := dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot.def,f,hmi])
  have cop := Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hu))
  obtain ⟨g,hg⟩ := cop.mul_dvd left right
  let U := algebraMap ℂ A u
  let V := algebraMap ℂ A u⁻¹
  have huv : U*V=1 := by dsimp [U,V]; rw [←map_mul,mul_inv_cancel₀ hn,map_one]
  have hc : z*V=V*z := (Algebra.commutes u⁻¹ z).symm
  have hsp : z+b*a=U+V := hp.trans (map_add _ _ _)
  have canc : b*a*z=1 := by
    change b*a*(a*b)=1
    calc _ = b*(a*a)*b := by noncomm_ring
         _ = _ := by rw [ha,mul_one,hb]
  have hq : z*z+1=(U+V)*z := by rw [←hsp,add_mul,canc]
  have hide : (z-U)*(z-V)=0 := by
    linear_combination (norm := noncomm_ring) hq - hc + huv
  have hev := congrArg (aeval z : ℂ[X] →ₐ[ℂ] A) hg
  simp only [f,map_mul,map_sub,map_pow,aeval_X,aeval_C] at hev
  change z^m-algebraMap ℂ A (sign d) = ((z-U)*(z-V)) * _ at hev
  rw [hide,zero_mul] at hev
  exact sub_eq_zero.mp hev

def gram {S : Type*} (c : S → S → ℂ) : LinearMap.BilinForm ℂ (S →₀ ℂ) :=
  Finsupp.linearCombination ℂ (fun s => Finsupp.linearCombination ℂ (c s))

def qform {S : Type*} (c : S → S → ℂ) := (gram c).toQuadraticMap
def vec {S : Type*} (c : S → S → ℂ) (s : S) : CliffordAlgebra (qform c) :=
  CliffordAlgebra.ι (qform c) (Finsupp.single s 1)

theorem vec_square {S : Type*} (c : S → S → ℂ) (s : S) (h : c s s = 1) :
    vec c s * vec c s = 1 := by
  have hv : qform c (Finsupp.single s 1) = 1 := by
    simp [qform,LinearMap.BilinMap.toQuadraticMap_apply,gram,h]
  exact (CliffordAlgebra.ι_sq_scalar (qform c) (Finsupp.single s 1)).trans
    ((congrArg (algebraMap ℂ (CliffordAlgebra (qform c))) hv).trans
      (algebraMap ℂ (CliffordAlgebra (qform c))).map_one)

theorem vec_pair {S : Type*} (c : S → S → ℂ) (s t : S) :
    vec c s * vec c t + vec c t * vec c s = algebraMap ℂ _ (c s t+c t s) := by
  calc
    _ = _ := CliffordAlgebra.ι_mul_ι_add_swap (Q := qform c) (Finsupp.single s 1) (Finsupp.single t 1)
    _ = _ := by rw [qform,LinearMap.BilinMap.polar_toQuadraticMap]; simp [gram]

end Spin

end

open OMA.S_mo_285263
noncomputable section
namespace Spin

universe u
variable {S : Type u}

def gramEntry (M : CoxeterMatrix S) (d : S → S → Bool) (s t : S) : ℂ := by
  classical
  exact if s=t then 1 else (root (M s t) (d s t)+(root (M s t) (d s t))⁻¹)/2

abbrev Cl (M : CoxeterMatrix S) (d : S → S → Bool) := CliffordAlgebra (qform (gramEntry M d))

def liftUnit (M : CoxeterMatrix S) (d : S → S → Bool) (s : S) : (Cl M d)ˣ :=
  let h := vec_square (gramEntry M d) s (by simp [gramEntry])
  ⟨vec (gramEntry M d) s,vec (gramEntry M d) s,h,h⟩

theorem lift_sq (M : CoxeterMatrix S) (d : S → S → Bool) (s : S) : liftUnit M d s ^ 2 = 1 := by
  rw [pow_two]
  apply Units.ext
  change vec (gramEntry M d) s * vec (gramEntry M d) s = 1
  exact vec_square (gramEntry M d) s (by simp [gramEntry])

theorem lift_pow (M : CoxeterMatrix S) (d : S → S → Bool)
    (hsymm : ∀ s t, FinitePair M s t → d s t=d t s)
    (htwo : ∀ s t, M s t=2 → d s t=true) (s t : S) (h : FinitePair M s t) :
    (liftUnit M d s * liftUnit M d t)^(M s t) = if d s t then -1 else 1 := by
  classical
  let c := gramEntry M d
  have hs := vec_square c s (by simp [c,gramEntry])
  have ht := vec_square c t (by simp [c,gramEntry])
  have he : c s t+c t s=root (M s t) (d s t)+(root (M s t) (d s t))⁻¹ := by
    simp only [c,gramEntry,if_neg h.1,if_neg h.1.symm,M.symmetric t s,←hsymm s t h]
    ring
  have hne := M.off_diagonal s t h.1
  have hz := h.2
  have pp := pair_power _ _ hs ht (M s t) (d s t) (by omega) (htwo s t)
    ((vec_pair c s t).trans (congrArg _ he))
  apply Units.ext
  cases hh : d s t <;> simpa [liftUnit,c,sign,hh] using pp

theorem minus_ne_one (M : CoxeterMatrix S) (d : S → S → Bool) : (-1 : (Cl M d)ˣ) ≠ 1 := by
  intro h
  have h' := congrArg (fun u : (Cl M d)ˣ => u.val) h
  have inj := (algebraMap ℂ (Cl M d)).injective
  have he : algebraMap ℂ (Cl M d) (-1) = algebraMap ℂ (Cl M d) 1 := by simpa using h'
  exact (by norm_num : (-1 : ℂ) ≠ 1) (inj he)

theorem presented_test {G : Type*} [Group G] (M : CoxeterMatrix S) (d : S → S → Bool)
    (q : G) (a : S → G) (hq : q ≠ 1) (hqq : q^2=1) (ha : ∀ s, a s^2=1)
    (hc : ∀ s, Commute q (a s)) (hp : ∀ s t, FinitePair M s t →
      (a s*a t)^(M s t)=if d s t then q else 1) : centralGenerator M d ≠ 1 := by
  let f : Option S → G := Option.elim' q a
  have law : ∀ r ∈ spinRelations M d, FreeGroup.lift f r = 1 := by
    intro r hr
    rcases hr with ⟨s,rfl⟩|rfl|⟨s,rfl⟩|⟨s,t,h,rfl⟩
    · simpa [f] using ha s
    · simpa [f] using hqq
    · simp only [map_mul,map_inv,FreeGroup.lift_apply_of]
      change q*a s*q⁻¹*(a s)⁻¹=1
      rw [(hc s).eq]; group
    · simp only [map_mul,map_pow,map_inv,FreeGroup.lift_apply_of]
      cases hh : d s t <;> simp [hp s t h,hh,f]
  let φ : PresentedGroup (spinRelations M d) →* G := PresentedGroup.toGroup law
  intro he
  have hf := congrArg φ he
  exact hq (by simpa [φ,f,centralGenerator] using hf)

end Spin

end

open OMA.S_mo_285263
noncomputable section
namespace Spin

abbrev Bit := ZMod 2
abbrev Board (T : Type*) := Bit × (T → Bit)

def total {T : Type*} (xs : List T) (v : T → Bit) := (xs.map v).sum

@[simp] theorem total_nil {T : Type*} (v : T → Bit) : total [] v = 0 := rfl
@[simp] theorem total_cons {T : Type*} (r : T) (rs : List T) (v : T → Bit) :
    total (r::rs) v = v r + total rs v := rfl
theorem total_add {T : Type*} (rs : List T) (v w : T → Bit) :
    total rs (fun r => v r + w r) = total rs v + total rs w := by
  induction rs with
  | nil => simp
  | cons a as ih => simp only [total_cons,ih]; ring

def roll {T : Type*} (b : T → T → Bit) (x : T) (s : Board T) : Board T :=
  (s.1+s.2 x,fun t => s.2 t+b x t)

def run {T : Type*} (b : T → T → Bit) (xs : List T) (s : Board T) :=
  xs.foldl (fun e x => roll b x e) s

def internal {T : Type*} (b : T → T → Bit) : List T → Bit
  | [] => 0
  | x::xs => total xs (b x) + internal b xs

theorem run_formula {T : Type*} (b : T → T → Bit) (xs : List T) (s : Board T) :
    run b xs s = (s.1 + total xs s.2 + internal b xs,
      fun t => s.2 t + total xs (fun x => b x t)) := by
  induction xs generalizing s with
  | nil => simp [run,internal]
  | cons x xs ih =>
    change run b xs (roll b x s) = _
    rw [ih]
    apply Prod.ext
    · dsimp [roll,internal]; rw [total_add]; ring
    · funext t; dsimp [roll]; ring

def phase {T : Type*} (f : T → T → Bit) : List T → Bit
  | [] => 0
  | x::xs => total xs (f x) + phase f xs

theorem total_map {T U : Type*} (g : T → U) (xs : List T) (v : U → Bit) :
    total (xs.map g) v = total xs (fun r => v (g r)) := by simp [total,List.map_map,Function.comp_def]

theorem phase_map {T : Type*} (f : T → T → Bit) (g : T → T) (h : ∀ x y, f (g x) (g y) = f x y)
    (xs : List T) : phase f (xs.map g) = phase f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [phase,total_map,h,ih]

theorem total_square {T : Type*} (b f : T → T → Bit) (diag : ∀ x, b x x=0)
    (symm : ∀ x y, b x y+b y x=f x y) (xs : List T) :
    total xs (fun t => total xs (fun x => b x t)) = phase f xs := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    simp only [total_cons,diag,zero_add,total_add,ih,phase]
    rw [←add_assoc,←total_add]
    simp only [symm]

theorem twice {T : Type*} (b f : T → T → Bit) (diag : ∀ x, b x x=0)
    (symm : ∀ x y, b x y+b y x=f x y) (xs : List T) (s : Board T) :
    run b xs (run b xs s) = (s.1+phase f xs,s.2) := by
  rw [run_formula,run_formula]
  dsimp only
  rw [total_add,total_square b f diag symm xs]
  have two (x : Bit) : x+x=0 := by change x+x=(0:ZMod 2); exact CharTwo.add_self_eq_zero _
  apply Prod.ext
  · dsimp only; linear_combination two (total xs s.2) + two (internal b xs)
  · funext t; dsimp only; rw [add_assoc,two,add_zero]

end Spin

end

open OMA.S_mo_285263
noncomputable section
namespace Spin

variable {G : Type*} [Group G]

def crossOne (b : G → G → Bit) (s : G) (e : G × Board G) : G × Board G :=
  (e.1*s, roll b (e.1*s*e.1⁻¹) e.2)

omit [Group G] in
theorem roll_twice (b : G → G → Bit) (hd : ∀ x, b x x=0) (r : G) (v : Board G) :
    roll b r (roll b r v) = v := by
  apply Prod.ext
  · simp [roll,hd,add_assoc,CharTwo.add_self_eq_zero]
  · funext t; simp [roll,add_assoc,CharTwo.add_self_eq_zero]

def wallPerm (b : G → G → Bit) (hd : ∀ x, b x x=0) (s : G) (hs : s*s=1) :
    Equiv.Perm (G × Board G) := by
  have hh : Function.Involutive (crossOne b s) := by
    rintro ⟨w,v⟩
    have hi : s⁻¹=s := inv_eq_of_mul_eq_one_right hs
    have h : (w*s)*s*(w*s)⁻¹=w*s*w⁻¹ := by simp [mul_inv_rev,mul_assoc,hs,hi]
    simp only [crossOne,h,Prod.mk.injEq,roll_twice b hd]
    simp [mul_assoc,hs]
  exact hh.toPerm _

def tags (s t w : G) (n : ℕ) : List G :=
  (List.range n).map (fun j => w*((s*t)^j*s)*w⁻¹)

theorem tag_pair (s t w : G) (hs : s*s=1) (ht : t*t=1) (j : ℕ) :
    let c := s*t
    (w*c^j)*s*(w*c^j)⁻¹ = w*(c^(2*j)*s)*w⁻¹ ∧
    (w*c^j*s)*t*(w*c^j*s)⁻¹ = w*(c^(2*j+1)*s)*w⁻¹ := by
  let c := s*t
  have hsi : s⁻¹=s := inv_eq_of_mul_eq_one_right hs
  have hti : t⁻¹=t := inv_eq_of_mul_eq_one_right ht
  have hq : s*c⁻¹=c*s := by simp [c,mul_inv_rev,hsi,hti,mul_assoc]
  have hm (k : ℕ) : s*(c^k)⁻¹=c^k*s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,mul_inv_rev,←mul_assoc,hq,mul_assoc,ih]
      group
  have h1 : c^j*s*(c^j)⁻¹=c^(2*j)*s := by
    rw [mul_assoc,hm,←mul_assoc,←pow_add]; congr 2 <;> omega
  constructor
  · simp only [mul_inv_rev]
    calc _ = w*(c^j*s*(c^j)⁻¹)*w⁻¹ := by dsimp [c]; group
         _ = _ := by rw [h1]
  · simp only [mul_inv_rev,hsi]
    calc _ = w*(c^j*c*(s*(c^j)⁻¹))*w⁻¹ := by dsimp [c]; group
         _ = w*(c^(2*j+1)*s)*w⁻¹ := by
           rw [hm]; congr 2
           group

theorem wall_pow (b : G → G → Bit) (hd : ∀ x, b x x=0) (s t : G) (hs : s*s=1) (ht : t*t=1)
    (w : G) (v : Board G) (k : ℕ) :
    ((wallPerm b hd t ht * wallPerm b hd s hs)^k) (w,v) =
      (w*(s*t)^k,run b (tags s t w (2*k)) v) := by
  induction k with
  | zero => simp [tags,run]
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,Equiv.Perm.mul_apply]
    change crossOne b t (crossOne b s _) = _
    obtain ⟨l,r⟩ := tag_pair s t w hs ht k
    simp only [crossOne,l,r]
    have hl : tags s t w (2*(k+1)) =
        tags s t w (2*k) ++ [w*((s*t)^(2*k)*s)*w⁻¹,w*((s*t)^(2*k+1)*s)*w⁻¹] := by
      rw [show 2*(k+1)=2*k+1+1 by omega]
      simp [tags,List.range_succ,List.append_assoc]
    rw [hl]
    apply Prod.ext
    · dsimp; rw [pow_succ]; group
    · simp [run,List.foldl_append]

theorem tag_split (s t w : G) (m : ℕ) (hm : (s*t)^m=1) :
    tags s t w (2*m) = tags s t w m ++ tags s t w m := by
  rw [show 2*m=m+m by omega]
  simp only [tags,List.range_add,List.map_append,List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [Function.comp_def,pow_add,hm]

def delta (f : G → G → Bit) (s t : G) (m : ℕ) := phase f (tags s t 1 m)

theorem wall_rel (b f : G → G → Bit) (hd : ∀ x, b x x=0)
    (hsym : ∀ x y, b x y+b y x=f x y)
    (hinv : ∀ w x y : G, f (w*x*w⁻¹) (w*y*w⁻¹)=f x y)
    (s t : G) (hs : s*s=1) (ht : t*t=1) (m : ℕ) (hm : (s*t)^m=1)
    (w : G) (v : Board G) :
    ((wallPerm b hd t ht * wallPerm b hd s hs)^m) (w,v) =
      (w,v.1+delta f s t m,v.2) := by
  rw [wall_pow,hm,mul_one,tag_split s t w m hm]
  have append (xs ys : List G) : run b (xs++ys) v = run b ys (run b xs v) := List.foldl_append
  rw [append]
  rw [twice b f hd hsym]
  have he : tags s t w m = (tags s t 1 m).map (fun x => w*x*w⁻¹) := by
    simp [tags,List.map_map,Function.comp_def]
  rw [he,phase_map f _ (hinv w)]
  rfl

end Spin

end

open OMA.S_mo_285263
noncomputable section
namespace Spin

universe u
variable {S : Type u}

theorem simple_distinct_two (M : CoxeterMatrix S) {s t : S} (hst : M s t=2) :
    M.simple s ≠ M.simple t := by
  let d := fun _ _ : S => true
  let a := liftUnit M d
  let F := fun j => MulAut.conj (a j)
  have hp (i j : S) (h : FinitePair M i j) : (a i*a j)^(M i j) = -1 :=
    lift_pow M d (by simp [d]) (by simp [d]) i j h
  have hf : M.IsLiftable F := by
    intro i j
    by_cases he : i=j
    · subst j; rw [M.diagonal,pow_one]
      change MulAut.conj (a i) * MulAut.conj (a i) = 1
      rw [←map_mul,←pow_two,lift_sq,map_one]
    by_cases hz : M i j=0
    · simp [hz]
    change (MulAut.conj (a i)*MulAut.conj (a j))^(M i j) = 1
    rw [←map_mul,←map_pow,hp i j ⟨he,hz⟩]
    ext x; simp [MulAut.conj_apply]
  intro heq
  let cs := M.toCoxeterSystem
  have he : F s = F t := by
    have hx : cs.simple s = cs.simple t := heq
    exact (cs.lift_apply_simple hf s).symm.trans ((congrArg (cs.lift ⟨F,hf⟩) hx).trans (cs.lift_apply_simple hf t))
  have hc := congrArg (fun e : MulAut (Cl M d)ˣ => e (a s)) he
  change a s*(a s)*(a s)⁻¹ = a t*(a s)*(a t)⁻¹ at hc
  have hcom : Commute (a s) (a t) := by
    change a s*a t=a t*a s
    simpa [mul_assoc] using congrArg (fun g => g*a t) hc
  have hst' : s≠t := fun h => by subst t; rw [M.diagonal] at hst; omega
  have hx := hp s t ⟨hst',by omega⟩
  rw [hst,hcom.mul_pow,lift_sq,lift_sq,one_mul] at hx
  exact minus_ne_one M d hx.symm

theorem dual_model {G H : Type*} [Group G] [Group H] (M : CoxeterMatrix S)
    (n d e : S → S → Bool) (hn : ∀ s t, FinitePair M s t → n s t = (d s t ^^ e s t))
    (q : G) (r : H) (a : S → G) (b : S → H) (hq : q ≠ 1) (hr : r ≠ 1)
    (hqs : q^2=1) (hrs : r^2=1) (qc : ∀ g, Commute q g) (rc : ∀ h, Commute r h)
    (ha : ∀ s, a s^2=1) (hb : ∀ s, b s^2=1)
    (pa : ∀ s t, FinitePair M s t → (a s*a t)^(M s t) = if d s t then q else 1)
    (pb : ∀ s t, FinitePair M s t → (b s*b t)^(M s t) = if e s t then r else 1) :
    centralGenerator M n ≠ 1 := by
  let z : G × H := (q,r)
  have hz : z*z=1 := Prod.ext (show q*q=1 by simpa [pow_two] using hqs)
    (show r*r=1 by simpa [pow_two] using hrs)
  let N : Subgroup (G × H) := {
    carrier := {g | g=1 ∨ g=z}
    one_mem' := Or.inl rfl
    mul_mem' := by rintro x y (rfl|rfl) (rfl|rfl) <;> simp [hz]
    inv_mem' := by rintro x (rfl|rfl) <;> simp [inv_eq_of_mul_eq_one_right hz] }
  let : N.Normal := ⟨by
    rintro x (hx : x=1 ∨ x=z) g
    change g*x*g⁻¹=1 ∨ g*x*g⁻¹=z
    rcases hx with rfl|rfl
    · simp
    · right
      have hcomm : Commute z g := Prod.ext (qc g.1).eq (rc g.2).eq
      rw [←hcomm.eq]; group⟩
  let π := QuotientGroup.mk' N
  let Q := π (q,1)
  have hQ : Q ≠ 1 := by
    intro he
    have hh : ((q,1) : G×H)=1 ∨ ((q,1) : G×H)=z := (QuotientGroup.eq_one_iff _).mp he
    rcases hh with h|h
    · exact hq (congrArg Prod.fst h)
    · exact hr (congrArg Prod.snd h).symm
  have hqq : Q^2=1 := by
    change π (q,1)^2 = 1; rw [←map_pow]
    change π (q^2,(1:H)^2)=1
    rw [hqs,one_pow]; exact π.map_one
  have hz' : π z=1 := (QuotientGroup.eq_one_iff _).mpr (show z∈N from Or.inr rfl)
  have hr' : π (1,r)=Q := by
    have he : π (q,1) * π (1,r) = 1 := by rw [←map_mul]; simpa [z] using hz'
    exact (inv_eq_of_mul_eq_one_right he).symm.trans (inv_eq_of_mul_eq_one_right (pow_two Q ▸ hqq))
  apply presented_test M n Q (fun j => π (a j,b j)) hQ hqq
  · intro s; rw [←map_pow]
    change π (a s^2,b s^2)=1
    rw [ha,hb]; exact π.map_one
  · intro s
    apply Commute.map
    exact Prod.ext (qc (a s)).eq (by simp)
  · intro s t h
    rw [←map_mul,←map_pow,hn s t h]
    change π ((a s*a t)^(M s t),(b s*b t)^(M s t))=_
    rw [pa s t h,pb s t h]
    cases d s t <;> cases e s t
    · exact π.map_one
    · exact hr'
    · rfl
    · exact hz'

end Spin

end

open OMA.S_mo_285263
noncomputable section
namespace Spin

variable {S : Type*}

def mark (M : CoxeterMatrix S) (n : S → S → Bool) (x y : M.Group) : Prop :=
  ∃ s t, M s t=2 ∧ n s t=false ∧ ∃ g : M.Group,
    x=g*M.simple s*g⁻¹ ∧ y=g*M.simple t*g⁻¹

theorem finite_two {M : CoxeterMatrix S} {s t : S} (hm : M s t=2) : FinitePair M s t :=
  ⟨fun he => by subst t; rw [M.diagonal] at hm; omega,by omega⟩

theorem mark_symm (M : CoxeterMatrix S) (n : S → S → Bool)
    (hs : ∀ s t, FinitePair M s t → n s t=n t s) (x y : M.Group) :
    mark M n x y ↔ mark M n y x := by
  have aux (u v : M.Group) : mark M n u v → mark M n v u := by
    rintro ⟨s,t,hm,hn,g,hu,hv⟩
    exact ⟨t,s,(M.symmetric t s).trans hm,(hs s t (finite_two hm)).symm.trans hn,g,hv,hu⟩
  exact ⟨aux _ _,aux _ _⟩

theorem mark_conj (M : CoxeterMatrix S) (n : S → S → Bool) (w x y : M.Group) :
    mark M n (w*x*w⁻¹) (w*y*w⁻¹) ↔ mark M n x y := by
  constructor
  · rintro ⟨s,t,hm,hn,g,hx,hy⟩
    refine ⟨s,t,hm,hn,w⁻¹*g,?_,?_⟩
    · calc x = w⁻¹*(w*x*w⁻¹)*w := by group
           _ = _ := by rw [hx]; group
    · calc y = w⁻¹*(w*y*w⁻¹)*w := by group
           _ = _ := by rw [hy]; group
  · rintro ⟨s,t,hm,hn,g,rfl,rfl⟩
    exact ⟨s,t,hm,hn,w*g,by group,by group⟩

theorem mark_value (M : CoxeterMatrix S) (n : S → S → Bool)
    (hi : ∀ s t s' t', FinitePair M s t → FinitePair M s' t' → ∀ g : M.Group,
      M.simple s' = g*M.simple s*g⁻¹ → M.simple t' = g*M.simple t*g⁻¹ → n s t=n s' t')
    (s t : S) (hm : M s t=2) : mark M n (M.simple s) (M.simple t) ↔ n s t=false := by
  constructor
  · rintro ⟨a,b,hab,hn,g,h1,h2⟩
    exact (hi a b s t (finite_two hab) (finite_two hm) g h1 h2).symm.trans hn
  · intro hn; exact ⟨s,t,hm,hn,1,by simp,by simp⟩

end Spin

end

open OMA.S_mo_285263
noncomputable section
namespace Spin

variable {S : Type*}

def bump (G : Type*) (k : Bit) : Equiv.Perm (G × Board G) := by
  let fn := fun e : G × Board G => (e.1,e.2.1+k,e.2.2)
  have hin : Function.Involutive fn := by rintro ⟨w,u,v⟩; simp [fn,add_assoc,CharTwo.add_self_eq_zero]
  exact hin.toPerm _

theorem bump_apply (G : Type*) (k : Bit) (w : G) (z : Bit) (v : G → Bit) :
    bump G k (w,z,v) = (w,z+k,v) := rfl

theorem bit_class : ∀ z : ZMod 2, z=0 ∨ z=1 := by decide

theorem bump_one_ne (G : Type*) [Nonempty G] : bump G 1 ≠ 1 := by
  intro he
  have hh := DFunLike.congr_fun he (Classical.choice ‹Nonempty G›,0,0)
  have h := congrArg (fun x : G × Board G => x.2.1) hh
  change (0:Bit)+1=0 at h
  exact (one_ne_zero : (1:Bit) ≠ 0) (by simpa using h)

theorem correction (M : CoxeterMatrix S) (n : S → S → Bool)
    (hs : ∀ s t, FinitePair M s t → n s t=n t s)
    (hi : ∀ s t s' t', FinitePair M s t → FinitePair M s' t' → ∀ g : M.Group,
      M.simple s' = g*M.simple s*g⁻¹ → M.simple t' = g*M.simple t*g⁻¹ → n s t=n s' t') :
    ∃ (r : Equiv.Perm (M.Group × Board M.Group)) (a : S → Equiv.Perm (M.Group × Board M.Group))
      (e : S → S → Bool), r ≠ 1 ∧ r^2=1 ∧ (∀ s, Commute r (a s)) ∧ (∀ s, a s^2=1) ∧
      (∀ s t, FinitePair M s t → (a s*a t)^(M s t)=if e s t then r else 1) ∧
      (∀ s t, FinitePair M s t → e s t=e t s) ∧ (∀ s t, M s t=2 → e s t= !(n s t)) := by
  classical
  let W := M.Group
  let f := fun x y : W => if mark M n x y then (1:Bit) else 0
  have fs x y : f x y=f y x := by unfold f; rw [mark_symm M n hs x y]
  have fd x : f x x=0 := by
    have hno : ¬mark M n x x := by
      rintro ⟨s,t,hm,_,g,h1,h2⟩
      exact simple_distinct_two M hm ((MulAut.conj g).injective (h1.symm.trans h2))
    simp [f,hno]
  have fi (w x y : W) : f (w*x*w⁻¹) (w*y*w⁻¹)=f x y := by
    unfold f
    rw [propext (mark_conj M n w x y)]
  let : LinearOrder W := linearOrderOfSTO WellOrderingRel
  let b := fun x y : W => if x<y then f x y else 0
  have bd x : b x x=0 := by simp [b]
  have bs x y : b x y+b y x=f x y := by
    rcases lt_trichotomy x y with h|rfl|h
    · simp [b,h,not_lt.mpr h.le]
    · simp [bd,fd]
    · simp [b,h,not_lt.mpr h.le,fs y x]
  let a := fun s => wallPerm b bd (M.simple s) (M.toCoxeterSystem.simple_mul_simple_self s)
  let r := bump W 1
  let bit := fun s t => delta f (M.simple t) (M.simple s) (M s t)
  let e := fun s t => decide (bit s t=1)
  have br : r ≠ 1 := bump_one_ne W
  have br2 : r^2=1 := by
    apply Equiv.ext
    rintro ⟨w,u,v⟩
    change (w,(u+1)+1,v) = (w,u,v)
    simp [add_assoc,CharTwo.add_self_eq_zero]
  have ac (s) : Commute r (a s) := by
    apply Equiv.ext
    rintro ⟨w,u,v⟩
    let k := w*M.simple s*w⁻¹
    change (w*M.simple s,u+v k+1,fun t => v t+b k t) = (w*M.simple s,u+1+v k,fun t => v t+b k t)
    rw [add_right_comm]
  have aa (s) : a s^2=1 := by
    rw [pow_two]
    apply Equiv.ext
    intro p
    exact (a s).left_inv p
  have ap (s t) (h : FinitePair M s t) : (a s*a t)^(M s t) = if e s t then r else 1 := by
    have ht (w : W) (v : Board W) := wall_rel b f bd bs fi (M.simple t) (M.simple s)
      (M.toCoxeterSystem.simple_mul_simple_self t) (M.toCoxeterSystem.simple_mul_simple_self s)
      (M s t) (M.toCoxeterSystem.simple_mul_simple_pow' s t) w v
    apply Equiv.ext
    rintro ⟨w,u,v⟩
    have H := ht w (u,v)
    change _ = (w,u+bit s t,v) at H
    rw [H]
    by_cases hb : bit s t=1
    · simp [e,hb,r,bump_apply]
    · have hz : bit s t=0 := (bit_class _).resolve_right hb
      simp [e,hb,hz]
  have es (s t) (h : FinitePair M s t) : e s t=e t s := by
    have hrev : FinitePair M t s := ⟨h.1.symm,by rw [M.symmetric t s]; exact h.2⟩
    have ii (j) : (a j)⁻¹=a j := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using aa j)
    have hh := congrArg Inv.inv (ap s t h)
    rw [←inv_pow,mul_inv_rev,ii,ii,←M.symmetric t s,ap t s hrev] at hh
    cases u : e s t <;> cases v : e t s <;> simp_all [inv_eq_one]
  refine ⟨r,a,e,br,br2,ac,aa,ap,es,?_⟩
  intro s t hm
  have hpow := M.toCoxeterSystem.simple_mul_simple_pow' s t
  change (M.simple t*M.simple s)^(M s t)=1 at hpow
  rw [hm,pow_two] at hpow
  have hcut : M.simple t*M.simple s*M.simple t=M.simple s := by
    have hq := congrArg (fun x => x*M.simple s) hpow
    have hss := M.toCoxeterSystem.simple_mul_simple_self s
    change M.simple s*M.simple s=1 at hss
    simpa [mul_assoc,hss] using hq
  have H : bit s t=f (M.simple t) (M.simple s) := by
    simp [bit,delta,hm,tags,List.range_succ,List.map_append,phase,total,hcut]
  have hv := mark_value M n hi t s ((M.symmetric t s).trans hm)
  rw [←hs s t (finite_two hm)] at hv
  cases h : n s t <;> simp [e,H,f,hv,h]

end Spin

end

open OMA.S_mo_285263
noncomputable section
namespace Spin

universe u
theorem existence : type_of% @OMA.S_mo_285263.main.{u} := by
  intro S M n hs hi
  obtain ⟨r,a,e,hr,hrr,hc,ha,hp,es,e2⟩ := correction M n hs hi
  let H := Subgroup.centralizer {r}
  let R : H := ⟨r,Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  let A := fun s => (⟨a s,Subgroup.mem_centralizer_singleton_iff.mpr (hc s).eq.symm⟩ : H)
  let d := fun s t => n s t ^^ e s t
  have ds (s t) (h : FinitePair M s t) : d s t=d t s := by simp only [d,hs s t h,es s t h]
  have d2 (s t) (h : M s t=2) : d s t=true := by rw [show d s t=(n s t ^^ e s t) from rfl,e2 s t h]; cases n s t <;> rfl
  apply dual_model M n d e (by intro s t _; simp [d]) (-1 : (Cl M d)ˣ) R (liftUnit M d) A
    (minus_ne_one M d) (fun he => hr (congrArg Subtype.val he))
  · simp
  · apply Subtype.ext; exact hrr
  · intro g; exact (show Commute (-1 : (Cl M d)ˣ) g by simp [Commute,SemiconjBy])
  · intro g; exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp g.property).symm
  · exact lift_sq M d
  · intro s; apply Subtype.ext; exact ha s
  · exact lift_pow M d ds d2
  · intro s t h
    have pp := hp s t h
    cases hb : e s t <;> apply Subtype.ext <;> simpa [hb] using pp

end Spin

end

theorem OMA.solution : type_of% @OMA.S_mo_285263.main := Spin.existence
