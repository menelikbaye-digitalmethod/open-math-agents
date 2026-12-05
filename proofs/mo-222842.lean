import OMAStatements.S_mo_222842

/-! The cubic and sextic covariants of the labelled roots. Contributor: @thomasharvey94. -/

namespace SexticQuartic
variable {R:Type*} [CommRing R]

def h0 (a b c:R) := a^2+b^2+c^2-a*b-b*c-c*a
def h1 (a b c:R) := 9*a*b*c-(a+b+c)*(a*b+b*c+c*a)
def h2 (a b c:R) := (a*b+b*c+c*a)^2-3*(a+b+c)*a*b*c
def cubicH (a b c x y:R) := h0 a b c*x^2+h1 a b c*x*y+h2 a b c*y^2

/-- Unnormalized mixed fourth derivatives of a sextic, written as quadratics. -/
def fourth (c:Fin 7→R) (x y:R) : Fin 5→R := ![
  360*c 0*x^2+120*c 1*x*y+24*c 2*y^2,
  60*c 1*x^2+48*c 2*x*y+18*c 3*y^2,
  24*c 2*x^2+36*c 3*x*y+24*c 4*y^2,
  18*c 3*x^2+48*c 4*x*y+60*c 5*y^2,
  24*c 4*x^2+120*c 5*x*y+360*c 6*y^2]

def transvectant4 (c:Fin 7→R) (x y:R) :=
  let d:=fourth c x y
  2*d 0*d 4-8*d 1*d 3+6*d 2^2


def rootCoeffs (a b c d e f:R) : Fin 7→R := ![
  1,
  -(a+b+c+d+e+f),
  (a*b+a*c+a*d+a*e+a*f+b*c+b*d+b*e+b*f+c*d+c*e+c*f+d*e+d*f+e*f),
  -(a*b*c+a*b*d+a*b*e+a*b*f+a*c*d+a*c*e+a*c*f+a*d*e+a*d*f+a*e*f+b*c*d+b*c*e+b*c*f+b*d*e+b*d*f+b*e*f+c*d*e+c*d*f+c*e*f+d*e*f),
  (a*b*c*d+a*b*c*e+a*b*c*f+a*b*d*e+a*b*d*f+a*b*e*f+a*c*d*e+a*c*d*f+a*c*e*f+a*d*e*f+b*c*d*e+b*c*d*f+b*c*e*f+b*d*e*f+c*d*e*f),
  -(a*b*c*d*e+a*b*c*d*f+a*b*c*e*f+a*b*d*e*f+a*c*d*e*f+b*c*d*e*f),
  (a*b*c*d*e*f)]

def partitionSum (a b c d e f:R) (x y:R) :=
  cubicH a b c x y*cubicH d e f x y+
  cubicH a b d x y*cubicH c e f x y+
  cubicH a b e x y*cubicH c d f x y+
  cubicH a b f x y*cubicH c d e x y+
  cubicH a c d x y*cubicH b e f x y+
  cubicH a c e x y*cubicH b d f x y+
  cubicH a c f x y*cubicH b d e x y+
  cubicH a d e x y*cubicH b c f x y+
  cubicH a d f x y*cubicH b c e x y+
  cubicH a e f x y*cubicH b c d x y

def sextic (c:Fin 7→R) (x y:R) :=
  c 0*x^6+c 1*x^5*y+c 2*x^4*y^2+c 3*x^3*y^3+c 4*x^2*y^4+c 5*x*y^5+c 6*y^6

theorem monic_factorization (a b c d e f:R) (x y:R) :
    sextic (rootCoeffs a b c d e f) x y=(x-a*y)*(x-b*y)*(x-c*y)*(x-d*y)*(x-e*y)*(x-f*y) := by
  simp [sextic,rootCoeffs];ring

def raw0 (c:Fin 7→R) := (17280:R)*c 0*c 4+(-8640:R)*c 1*c 3+(3456:R)*c 2*c 2

def part0 (a b c d e f:R) :=
  (h0 a b c)*(h0 d e f)+
  (h0 a b d)*(h0 c e f)+
  (h0 a b e)*(h0 c d f)+
  (h0 a b f)*(h0 c d e)+
  (h0 a c d)*(h0 b e f)+
  (h0 a c e)*(h0 b d f)+
  (h0 a c f)*(h0 b d e)+
  (h0 a d e)*(h0 b c f)+
  (h0 a d f)*(h0 b c e)+
  (h0 a e f)*(h0 b c d)

set_option maxHeartbeats 0 in
theorem coeff0 (a b c d e f:R) : raw0 (rootCoeffs a b c d e f)=576*part0 a b c d e f := by
  simp [raw0,rootCoeffs,part0,h0,h1,h2];ring

def raw1 (c:Fin 7→R) := (86400:R)*c 0*c 5+(-17280:R)*c 1*c 4+(3456:R)*c 2*c 3

def part1 (a b c d e f:R) :=
  (h0 a b c)*(h1 d e f)+(h1 a b c)*(h0 d e f)+
  (h0 a b d)*(h1 c e f)+(h1 a b d)*(h0 c e f)+
  (h0 a b e)*(h1 c d f)+(h1 a b e)*(h0 c d f)+
  (h0 a b f)*(h1 c d e)+(h1 a b f)*(h0 c d e)+
  (h0 a c d)*(h1 b e f)+(h1 a c d)*(h0 b e f)+
  (h0 a c e)*(h1 b d f)+(h1 a c e)*(h0 b d f)+
  (h0 a c f)*(h1 b d e)+(h1 a c f)*(h0 b d e)+
  (h0 a d e)*(h1 b c f)+(h1 a d e)*(h0 b c f)+
  (h0 a d f)*(h1 b c e)+(h1 a d f)*(h0 b c e)+
  (h0 a e f)*(h1 b c d)+(h1 a e f)*(h0 b c d)

set_option maxHeartbeats 0 in
theorem coeff1 (a b c d e f:R) : raw1 (rootCoeffs a b c d e f)=576*part1 a b c d e f := by
  simp [raw1,rootCoeffs,part1,h0,h1,h2];ring

def raw2 (c:Fin 7→R) := (259200:R)*c 0*c 6+(-10368:R)*c 2*c 4+(5184:R)*c 3*c 3

def part2 (a b c d e f:R) :=
  (h0 a b c)*(h2 d e f)+(h1 a b c)*(h1 d e f)+(h2 a b c)*(h0 d e f)+
  (h0 a b d)*(h2 c e f)+(h1 a b d)*(h1 c e f)+(h2 a b d)*(h0 c e f)+
  (h0 a b e)*(h2 c d f)+(h1 a b e)*(h1 c d f)+(h2 a b e)*(h0 c d f)+
  (h0 a b f)*(h2 c d e)+(h1 a b f)*(h1 c d e)+(h2 a b f)*(h0 c d e)+
  (h0 a c d)*(h2 b e f)+(h1 a c d)*(h1 b e f)+(h2 a c d)*(h0 b e f)+
  (h0 a c e)*(h2 b d f)+(h1 a c e)*(h1 b d f)+(h2 a c e)*(h0 b d f)+
  (h0 a c f)*(h2 b d e)+(h1 a c f)*(h1 b d e)+(h2 a c f)*(h0 b d e)+
  (h0 a d e)*(h2 b c f)+(h1 a d e)*(h1 b c f)+(h2 a d e)*(h0 b c f)+
  (h0 a d f)*(h2 b c e)+(h1 a d f)*(h1 b c e)+(h2 a d f)*(h0 b c e)+
  (h0 a e f)*(h2 b c d)+(h1 a e f)*(h1 b c d)+(h2 a e f)*(h0 b c d)

set_option maxHeartbeats 0 in
theorem coeff2 (a b c d e f:R) : raw2 (rootCoeffs a b c d e f)=576*part2 a b c d e f := by
  simp [raw2,rootCoeffs,part2,h0,h1,h2];ring

def raw3 (c:Fin 7→R) := (86400:R)*c 1*c 6+(-17280:R)*c 2*c 5+(3456:R)*c 3*c 4

def part3 (a b c d e f:R) :=
  (h1 a b c)*(h2 d e f)+(h2 a b c)*(h1 d e f)+
  (h1 a b d)*(h2 c e f)+(h2 a b d)*(h1 c e f)+
  (h1 a b e)*(h2 c d f)+(h2 a b e)*(h1 c d f)+
  (h1 a b f)*(h2 c d e)+(h2 a b f)*(h1 c d e)+
  (h1 a c d)*(h2 b e f)+(h2 a c d)*(h1 b e f)+
  (h1 a c e)*(h2 b d f)+(h2 a c e)*(h1 b d f)+
  (h1 a c f)*(h2 b d e)+(h2 a c f)*(h1 b d e)+
  (h1 a d e)*(h2 b c f)+(h2 a d e)*(h1 b c f)+
  (h1 a d f)*(h2 b c e)+(h2 a d f)*(h1 b c e)+
  (h1 a e f)*(h2 b c d)+(h2 a e f)*(h1 b c d)

set_option maxHeartbeats 0 in
theorem coeff3 (a b c d e f:R) : raw3 (rootCoeffs a b c d e f)=576*part3 a b c d e f := by
  simp [raw3,rootCoeffs,part3,h0,h1,h2];ring

def raw4 (c:Fin 7→R) := (17280:R)*c 2*c 6+(-8640:R)*c 3*c 5+(3456:R)*c 4*c 4

def part4 (a b c d e f:R) :=
  (h2 a b c)*(h2 d e f)+
  (h2 a b d)*(h2 c e f)+
  (h2 a b e)*(h2 c d f)+
  (h2 a b f)*(h2 c d e)+
  (h2 a c d)*(h2 b e f)+
  (h2 a c e)*(h2 b d f)+
  (h2 a c f)*(h2 b d e)+
  (h2 a d e)*(h2 b c f)+
  (h2 a d f)*(h2 b c e)+
  (h2 a e f)*(h2 b c d)

set_option maxHeartbeats 0 in
theorem coeff4 (a b c d e f:R) : raw4 (rootCoeffs a b c d e f)=576*part4 a b c d e f := by
  simp [raw4,rootCoeffs,part4,h0,h1,h2];ring

theorem raw_expansion (c:Fin 7→R) (x y:R) : transvectant4 c x y=raw0 c*x^4*y^0+raw1 c*x^3*y^1+raw2 c*x^2*y^2+raw3 c*x^1*y^3+raw4 c*x^0*y^4 := by
  simp [transvectant4,fourth,raw0,raw1,raw2,raw3,raw4];ring

theorem partition_expansion (a b c d e f:R) (x y:R) : partitionSum a b c d e f x y=part0 a b c d e f*x^4*y^0+part1 a b c d e f*x^3*y^1+part2 a b c d e f*x^2*y^2+part3 a b c d e f*x^1*y^3+part4 a b c d e f*x^0*y^4 := by
  simp [partitionSum,cubicH,part0,part1,part2,part3,part4];ring

theorem fourth_transvectant (a b c d e f:R) (x y:R) :
    transvectant4 (rootCoeffs a b c d e f) x y=576*partitionSum a b c d e f x y := by
  rw [raw_expansion,partition_expansion,coeff0,coeff1,coeff2,coeff3,coeff4];ring

end SexticQuartic

namespace SexticQuartic
variable {R : Type*} [CommRing R]
abbrev Binary (S : Type*) [CommRing S] := MvPolynomial (Fin 2) S
noncomputable def form (c : Fin 7 → R) : Binary R :=
  sextic (fun i => MvPolynomial.C (c i)) (MvPolynomial.X 0) (MvPolynomial.X 1)
noncomputable def derivativeCoeffs (g : Binary R) : Fin 5 → Binary R :=
  let dx:=MvPolynomial.pderiv (R:=R) (0:Fin 2)
  let dy:=MvPolynomial.pderiv (R:=R) (1:Fin 2)
  ![dx (dx (dx (dx g))),dx (dx (dx (dy g))),dx (dx (dy (dy g))),
    dx (dy (dy (dy g))),dy (dy (dy (dy g)))]
@[simp] private theorem dn (i : Fin 2) (n : ℕ) [n.AtLeastTwo] :
    MvPolynomial.pderiv (R:=R) i (OfNat.ofNat n : Binary R) = 0 := by
  have h : MvPolynomial.C (OfNat.ofNat n : R) = (OfNat.ofNat n : Binary R) := map_ofNat _ _
  rw [←h]
  exact MvPolynomial.pderiv_C
@[simp] private theorem dcast (i : Fin 2) (n : ℕ) :
    MvPolynomial.pderiv (R:=R) i (n : Binary R) = 0 := by
  have h : MvPolynomial.C (n:R) = (n : Binary R) := map_natCast _ _
  rw [←h]
  exact MvPolynomial.pderiv_C
set_option maxHeartbeats 2000000 in
theorem true_fourth (c : Fin 7 → R) (j : Fin 5) :
    derivativeCoeffs (form c) j =
      fourth (fun i => MvPolynomial.C (c i)) (MvPolynomial.X 0) (MvPolynomial.X 1) j := by
  classical
  fin_cases j <;>
    simp [derivativeCoeffs,fourth,form,sextic,MvPolynomial.pderiv_X,pow_succ] <;> ring

end SexticQuartic

namespace OMA.S_mo_222842
open Matrix
noncomputable section

variable {R : Type*} [CommRing R]
open SexticQuartic
private theorem croot (a b c d e f : R) (j:Fin 7) :
    MvPolynomial.C (σ:=Fin 2) (rootCoeffs a b c d e f j) =
      rootCoeffs (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c)
        (MvPolynomial.C d) (MvPolynomial.C e) (MvPolynomial.C f) j := by
  fin_cases j <;> simp [rootCoeffs]

private theorem hess_compare (a b c x y : R) : cubicH a b c x y = hess a b c x y := by
  simp [cubicH,h0,h1,h2,hess,qa,ca,cb,cr]; ring

private theorem scale_sextic (co:Fin 7→R) (k x y:R) :
    sextic (fun i=>k*co i) x y=k*sextic co x y := by simp [sextic];ring

private theorem quartic_id (k a b c d e f : R) :
    rawFourth (MvPolynomial.C k*cubicForm a b c*cubicForm d e f) =
      576*(MvPolynomial.C k)^2*splitHess (MvPolynomial.C a) (MvPolynomial.C b)
        (MvPolynomial.C c) (MvPolynomial.C d) (MvPolynomial.C e) (MvPolynomial.C f)
        (MvPolynomial.X 0) (MvPolynomial.X 1) := by
  let co : Fin 7→R := fun i=>k*rootCoeffs a b c d e f i
  have model : form co = MvPolynomial.C k*cubicForm a b c*cubicForm d e f := by
    simp only [form,co,map_mul,croot,scale_sextic,monic_factorization,cubicForm,cubic]
    ring
  rw [←model]
  have h : rawFourth (form co)=transvectant4 (fun i=>MvPolynomial.C (co i)) (MvPolynomial.X 0) (MvPolynomial.X 1) := by
    change 2*derivativeCoeffs (form co) 0*derivativeCoeffs (form co) 4 -
      8*derivativeCoeffs (form co) 1*derivativeCoeffs (form co) 3 + 6*derivativeCoeffs (form co) 2^2 = _
    simp only [true_fourth,transvectant4]
  rw [h]
  have scaled (u : Fin 7→MvPolynomial (Fin 2) R) (v x y:MvPolynomial (Fin 2) R) :
      transvectant4 (fun i=>v*u i) x y = v^2*transvectant4 u x y := by
    simp [transvectant4,fourth];ring
  simp only [co,map_mul,croot,scaled,fourth_transvectant,splitHess,partitionSum,hess_compare]
  ring

private theorem hessian_id {R:Type*} [CommRing R] (a b c:R) :
    let g:=cubicForm a b c
    let d₀:=MvPolynomial.pderiv (R:=R) (0:Fin 2)
    let d₁:=MvPolynomial.pderiv (R:=R) (1:Fin 2)
    d₀ (d₀ g)*d₁ (d₁ g)-(d₀ (d₁ g))^2 =
      -4*hess (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) (MvPolynomial.X 0) (MvPolynomial.X 1) := by
  classical
  dsimp only
  simp [cubicForm,cubic,hess,qa,ca,cb,cr,MvPolynomial.pderiv_X]
  ring

theorem data_action {R:Type*} [CommRing R] (r:Fin 6→R) :
    leftData (rho r)=leftData r ∧ rightData (rho r)=rightData r ∧
    leftData (tau r)=rightData r ∧ rightData (tau r)=leftData r := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
    simp [leftData,rightData,odd,even,rho,tau,qa,ca,cb,cr] <;> ring

theorem descend {K E:Type*} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (σ τ:E≃ₐ[K]E) (gen:Subgroup.closure ({σ,τ}:Set (E≃ₐ[K]E))=⊤)
    (x:E) (ss:σ x=x) (tt:τ x=x) : ∃b:K,algebraMap K E b=x := by
  let St:=MulAction.stabilizer (E≃ₐ[K]E) x
  have sub:Subgroup.closure ({σ,τ}:Set (E≃ₐ[K]E)) ≤ St := by
    apply (Subgroup.closure_le St).mpr
    intro g h;rcases Set.mem_insert_iff.mp h with h|h
    · subst g;exact ss
    · obtain rfl:=Set.mem_singleton_iff.mp h;exact tt
  have bot:x∈(⊥:IntermediateField K E):=by
    apply (IsGalois.mem_bot_iff_fixed x).mpr
    intro g;exact sub (gen.symm ▸ Subgroup.mem_top g)
  exact IntermediateField.mem_bot.mp bot

theorem map_data {K E:Type*} [Field K] [Field E] [Algebra K E]
    (g:E≃ₐ[K]E) (r:Fin 6→E) (i:Fin 4) :
    g (leftData r i)=leftData (g ∘ r) i ∧ g (rightData r i)=rightData (g ∘ r) i := by
  fin_cases i <;> simp [leftData,rightData,odd,even,qa,ca,cb,cr,map_ofNat]


namespace Biform
theorem bracket_action (p q s t : R) (v w : R × R) :
    br (act p q s t v) (act p q s t w) = (p*t-q*s)*br v w := by
  dsimp [act, br]; ring

theorem covariance (p q s t : R) (a b c z w : R × R) :
    orient (act p q s t a) (act p q s t b) (act p q s t c)
      (act p q s t z) (act p q s t w) = (p*t-q*s)^4 * orient a b c z w := by
  simp only [orient, bracket_action]; ring

theorem expansion (a b c x y u v : R) :
    orient (a,1) (b,1) (c,1) (x,y) (u,v) =
      (a^2+b^2+c^2-a*b-b*c-c*a)*x*u +
      (3*a*b*c-a*b^2-a^2*c-b*c^2)*x*v +
      (3*a*b*c-a^2*b-a*c^2-b^2*c)*y*u +
      ((a*b+b*c+c*a)^2-3*(a+b+c)*a*b*c)*y*v := by
  dsimp [orient, br]; ring

theorem cycle (a b c z w : R × R) :
    orient b c a z w = orient a b c z w := by
  dsimp [orient, br]; ring

theorem reverse (a b c z w : R × R) :
    orient a c b z w = orient a b c w z := by
  dsimp [orient, br]; ring

theorem pairing (r : Fin 6 → R × R) (z w : R × R) :
    paired (rotate r) z w = paired r z w ∧ paired (flip r) z w = paired r z w := by
  change orient (r 2) (r 4) (r 0) z w * orient (r 3) (r 5) (r 1) w z = _ ∧
    orient (r 1) (r 5) (r 3) z w * orient (r 0) (r 4) (r 2) w z = _
  constructor
  · rw [cycle (r 0), cycle (r 1)]; rfl
  · rw [reverse (r 1), reverse (r 0), mul_comm]; rfl

theorem rescale (i j k : R) (a b c z w : R × R) :
    orient (i • a) (j • b) (k • c) z w = (i*j*k)^2 * orient a b c z w := by
  dsimp [orient, br]; ring

theorem unmarked_perm (r : Fin 6 → R × R) (σ : Equiv.Perm (Fin 6)) (z w : R × R) :
    unmarked (r ∘ σ) z w = unmarked r z w := by
  unfold unmarked
  apply Fintype.prod_equiv (relabel σ)
  intro e
  rfl

theorem unmarked_covariance (r : Fin 6 → R × R) (p q s t : R) (z w : R × R) :
    unmarked (act p q s t ∘ r) (act p q s t z) (act p q s t w) =
      (p*t-q*s)^(4 * Fintype.card (Fin 3 ↪ Fin 6)) * unmarked r z w := by
  simp only [unmarked, Function.comp_apply, covariance, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, pow_mul]

theorem graph (a b c x y u v : R) :
    orient (a,1) (b,1) (c,1) (x,y) (u,v) =
      br (x,y) ((cycleMatrix a b c).mulVec ![u,v] 0,
        (cycleMatrix a b c).mulVec ![u,v] 1) := by
  rw [expansion]
  simp [br, cycleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, qa,ca,cb,cr]
  ring

theorem diagonal (a b c x y : R) :
    orient (a,1) (b,1) (c,1) (x,y) (x,y) = hess a b c x y := by
  rw [expansion]
  dsimp [hess, qa, ca, cb, cr]
  ring

theorem determinant (a b c : R) :
    qa a b c * cr a b c - cb a b c * ca a b c = (delta a b c)^2 := by
  dsimp [qa, ca, cb, cr, delta]; ring

theorem pairedPolynomial_map {F : Type*} [CommRing F] (g : R →+* F) (r : Fin 6 → R) :
    MvPolynomial.map g (pairedPolynomial r) = pairedPolynomial (g ∘ r) := by
  simp [pairedPolynomial, paired, orient, br, Function.comp_apply]

theorem pairedPolynomial_action (r : Fin 6 → R) :
    pairedPolynomial (rho r) = pairedPolynomial r ∧ pairedPolynomial (tau r) = pairedPolynomial r := by
  let a : Fin 6 → MvPolynomial (Fin 4) R × MvPolynomial (Fin 4) R :=
    fun i => (MvPolynomial.C (r i),1)
  have hr : (fun i => (MvPolynomial.C (rho r i), (1 : MvPolynomial (Fin 4) R))) = rotate a := by
    funext i; fin_cases i <;> rfl
  have ht : (fun i => (MvPolynomial.C (tau r i), (1 : MvPolynomial (Fin 4) R))) = flip a := by
    funext i; fin_cases i <;> rfl
  unfold pairedPolynomial
  rw [hr,ht]
  apply pairing

theorem coeff_descent {K E : Type*} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (σ τ : E ≃ₐ[K] E) (r : Fin 6 → E) (gen : Subgroup.closure ({σ,τ} : Set (E ≃ₐ[K] E)) = ⊤)
    (hr : ∀ i, σ (r i) = rho r i) (ht : ∀ i, τ (r i) = tau r i) (n : Fin 4 →₀ ℕ) :
    ∃ c : K, algebraMap K E c = (pairedPolynomial r).coeff n := by
  have hr' : (σ.toRingHom ∘ r) = rho r := funext hr
  have ht' : (τ.toRingHom ∘ r) = tau r := funext ht
  have fs := pairedPolynomial_map σ.toRingHom r
  have ft := pairedPolynomial_map τ.toRingHom r
  rw [hr', (pairedPolynomial_action r).1] at fs
  rw [ht', (pairedPolynomial_action r).2] at ft
  apply descend σ τ gen
  · change σ.toRingHom ((pairedPolynomial r).coeff n) = _
    rw [← MvPolynomial.coeff_map, fs]
  · change τ.toRingHom ((pairedPolynomial r).coeff n) = _
    rw [← MvPolynomial.coeff_map, ft]

end Biform

theorem result : type_of% @main := by
  refine ⟨@Biform.covariance, @Biform.expansion, @Biform.cycle, @Biform.reverse, @Biform.pairing, @Biform.rescale, @Biform.unmarked_perm, @Biform.unmarked_covariance, @Biform.graph, @Biform.diagonal, @Biform.determinant, @Biform.coeff_descent, ?_⟩
  refine ⟨fun R _ k a b c d e f => quartic_id k a b c d e f,?_⟩
  refine ⟨?_,@data_action,?_⟩
  · intro R _ a b c
    refine ⟨?_,hessian_id a b c⟩
    dsimp only
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · dsimp [ca,cb,delta];ring
    · rw [cycleMatrix,Matrix.trace_fin_two_of];dsimp [ca,cb,delta];ring
    · rw [cycleMatrix,Matrix.det_fin_two_of];dsimp [qa,ca,cb,cr,delta];ring
    · ext i j;fin_cases i <;> fin_cases j <;>
        norm_num [cycleMatrix,pow_succ,Matrix.mul_fin_two,Matrix.one_apply,qa,ca,cb,cr,delta] <;> ring
    · funext i;fin_cases i <;> simp [cycleMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two,qa,ca,cb,cr] <;> ring
    · funext i;fin_cases i <;> simp [cycleMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two,qa,ca,cb,cr] <;> ring
    · funext i;fin_cases i <;> simp [cycleMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two,qa,ca,cb,cr] <;> ring
    · ext i j;fin_cases i <;> fin_cases j <;> simp [cycleMatrix,qa,ca,cb,cr] <;> ring
    · ext i j;fin_cases i <;> fin_cases j <;> simp [cycleMatrix,Matrix.adjugate_fin_two_of,qa,ca,cb,cr] <;> ring
  · intro K E _ _ _ _ _ σ τ r gen rs rt j
    have rσ: (σ ∘ r)=rho r:=funext rs
    have rτ: (τ ∘ r)=tau r:=funext rt
    obtain ⟨sL,sR,tL,tR⟩:=data_action r
    obtain ⟨s1,s2⟩:=map_data σ r j
    obtain ⟨t1,t2⟩:=map_data τ r j
    rw [rσ,sL] at s1;rw [rσ,sR] at s2
    rw [rτ,tL] at t1;rw [rτ,tR] at t2
    obtain ⟨s,hs⟩:=descend σ τ gen (leftData r j+rightData r j)
      (by rw [map_add,s1,s2]) (by rw [map_add,t1,t2,add_comm])
    obtain ⟨p,hp⟩:=descend σ τ gen (leftData r j*rightData r j)
      (by rw [map_mul,s1,s2]) (by rw [map_mul,t1,t2,mul_comm])
    refine ⟨s,p,hs,hp,?_⟩
    rintro _ (rfl|rfl) <;> rw [hs,hp] <;> ring

end
end OMA.S_mo_222842

theorem OMA.solution : type_of% @OMA.S_mo_222842.main :=
  OMA.S_mo_222842.result
