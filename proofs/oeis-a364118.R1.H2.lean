import OMAReductions.R_oeis_a364118_R1

/-
Peter Bala proposed the A364118 congruences. Dabish's prime-level result
and Carbon's work on scaling the Legendre coefficients informed the project.
Jarossay's theory of harmonic Frobenius provides background on multiple
harmonic sums. The higher-level calculations used here are proved below.

Contributor: Laurits Rognerud, with OpenAI Codex.
-/

-- H2LocalCore
section
namespace BalaTower
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
def localBracket (a b : A) := a*b-b*a
def localD (a b f g : A) (x : R) := 1+x • a+x^2 • b+x^3 • f+x^4 • g

def dividedBracket (u a b f g : A) (x : R) :=
  localBracket u a + x • localBracket u b + x^2 • localBracket u f + x^3 • localBracket u g

def twiceDividedBracket (a b f g : A) (x : R) :=
  localBracket a b+x • localBracket a f+x^2 • localBracket a g

theorem localBracketOfD (u a b f g : A) (x : R) :
    localBracket u (localD a b f g x)=x • dividedBracket u a b f g x := by
  simp only [localBracket,localD,dividedBracket,mul_add,add_mul,mul_one,one_mul,
    Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_add,smul_sub,smul_smul]
  module

theorem localBracketLeading (a b f g : A) (x : R) :
    localBracket a (localD a b f g x)=x^2 • twiceDividedBracket a b f g x := by
  rw [localBracketOfD]
  simp only [twiceDividedBracket,dividedBracket,localBracket,sub_self,zero_add,smul_add,smul_smul,smul_sub]
  module

theorem firstBracket (a b : A) (h : R) :
    localBracket (b - h • (a*a)) a = -localBracket a b := by
  simp only [localBracket,sub_mul,mul_sub,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,mul_assoc]
  abel

theorem localErrorIdentity (F D : Aˣ) :
    (↑F:A)*D * ↑F⁻¹*↑D⁻¹-1=localBracket ((↑F:A)-1) (D:A)*↑F⁻¹*↑D⁻¹ := by
  have hb : localBracket ((F:A)-1) (D:A)=(F:A)*D - (D:A)*F := by
    simp only [localBracket,sub_mul,mul_sub,one_mul,mul_one]
    abel
  rw [hb,sub_mul,sub_mul]
  simp [mul_assoc]

theorem eraseUnitFactor (N : R) (Y L : A) (F : Aˣ) (U : A) (v : R)
    (hF : (F:A)-1=v • L) (h0 : N^3*v=0) :
    (N^3 • Y)*(↑F⁻¹:A)*U=(N^3 • Y)*U := by
  have he : (N^3 • Y)*((F:A)-1)=0 := by
    rw [hF,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,h0,zero_smul]
  have hp : (N^3 • Y)*(F:A)=N^3 • Y := by
    rw [mul_sub,mul_one] at he
    exact sub_eq_zero.mp he
  have hi : (N^3 • Y)*(↑F⁻¹:A)=N^3 • Y := by
    calc
      _ = ((N^3 • Y)*(F:A))*↑F⁻¹ := by rw [hp]
      _ = _ := by rw [mul_assoc,Units.mul_inv,mul_one]
  rw [hi]

theorem localMomentComm (a b f g b₀ C E₃ E₄ : A) (x N h V₁ V₂ U₁ H R₃ R₄ : R)
    (e : A)
    (he : e=V₁ • a + V₂ • b₀ + (N^2*h*U₁^2) • (a*a) +
      (N^3*H) • C + R₃ • E₃ + R₄ • E₄)
    (hquad : N^2*h*U₁^2*x=0) (h3 : R₃*x=0) (h4 : R₄*x=0) :
    localBracket e (localD a b f g x)=
      (V₁*x^2) • twiceDividedBracket a b f g x +
      (V₂*x) • dividedBracket b₀ a b f g x +
      (N^3*H) • localBracket C (localD a b f g x) := by
  have addb (l r u : A) : localBracket (l+r) u=localBracket l u+localBracket r u := by
    simp only [localBracket,add_mul,mul_add]; abel
  have scaleb (v : R) (u e' : A) : localBracket (v • u) e'=v • localBracket u e' := by
    simp [localBracket,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_sub]
  rw [he]; simp only [addb,scaleb]
  rw [localBracketLeading,localBracketOfD b₀,localBracketOfD (a*a),localBracketOfD E₃,
    localBracketOfD E₄]
  simp only [smul_smul,hquad,h3,h4,zero_smul,add_zero]

theorem localRenormalize (u v C : A) (x N J c d h h₄ H V₁ V₂ : R) (hN : N=J*x)
    (h1 : V₁*x^2=N*(-h*c*J^2-h₄*d*J^4)*x^2)
    (h2 : V₂*x=N^2*(c*J+d*J^3)*x) :
    (V₁*x^2) • u+(V₂*x) • v+(N^3*H) • C =
      N^3 • (c • (-h • u+v)+(d*J^2) • (-h₄ • u+v)+H • C) := by
  rw [h1,h2,hN]
  module
end BalaTower

namespace BalaTower
variable {R : Type*} [CommRing R]

theorem localValuation (p x U₁ N : R) (r t s : ℕ)
    (ht : 1 ≤ t) (hs : 1 ≤ s) (hrt : r=t+s)
    (hN : N=p^r) (hx : p^s ∣ x) (hU : p^(2*t) ∣ U₁)
    (nil : p^(3*r+3)=0) (h : R) :
    N^2*h*U₁^2*x=0 ∧ p^(3*r+2*t)*x=0 ∧ p^(4*r)*x=0 ∧
      N*p^(2*t+3)*x^2=0 ∧ N^2*p^(t+3)*x=0 ∧ N^3*p^3=0 := by
  obtain ⟨y,hy⟩ := hx
  obtain ⟨u,hu⟩ := hU
  have zeroAt (k : ℕ) (hk : 3*r+3 ≤ k) : p^k=0 := pow_eq_zero_of_le hk nil
  subst N x U₁
  constructor
  · calc
      _ = p^(r*2+(2*t)*2+s)*(h*u^2*y) := by simp only [pow_add,pow_mul]; ring
      _ = 0 := by rw [zeroAt _ (by omega),zero_mul]
  constructor
  · rw [←mul_assoc,←pow_add,zeroAt _ (by omega),zero_mul]
  constructor
  · rw [←mul_assoc,←pow_add,zeroAt _ (by omega),zero_mul]
  constructor
  · calc
      _ = p^(r+(2*t+3)+s*2)*y^2 := by simp only [pow_add,pow_mul]; ring
      _ = 0 := by rw [zeroAt _ (by omega),zero_mul]
  constructor
  · calc
      _ = p^(r*2+(t+3)+s)*y := by simp only [pow_add,pow_mul]; ring
      _ = 0 := by rw [zeroAt _ (by omega),zero_mul]
  · rw [←pow_mul,←pow_add,zeroAt _ (by omega)]

theorem scaledMomentInputs (N x J U₁ U₂ h h₄ c d p : R) (t : ℕ)
    (err1 : p^(2*t+3) ∣ U₁-(-h*c*J^2-h₄*d*J^4))
    (err2 : p^(t+3) ∣ U₂-(c*J+d*J^3))
    (k1 : N*p^(2*t+3)*x^2=0) (k2 : N^2*p^(t+3)*x=0) :
    (N*U₁)*x^2=N*(-h*c*J^2-h₄*d*J^4)*x^2 ∧
    (N^2*U₂)*x=N^2*(c*J+d*J^3)*x := by
  obtain ⟨a,ha⟩ := err1
  obtain ⟨b,hb⟩ := err2
  constructor
  · linear_combination (N*x^2)*ha + a*k1
  · linear_combination (N^2*x)*hb + b*k2

theorem prefixIsSmall (N p U₁ U₂ H : R) (r t : ℕ) (hr : 2 ≤ r) (ht : 1 ≤ t)
    (hN : N=p^r) (h1 : p^(2*t) ∣ U₁) (h2 : p^t ∣ U₂) :
    p^3 ∣ N*U₁ ∧ p^3 ∣ N^2*U₂ ∧ p^3 ∣ N^3*H ∧ p^3 ∣ N^4 := by
  obtain ⟨u,hu⟩ := h1
  obtain ⟨v,hv⟩ := h2
  subst N U₁ U₂
  constructor
  · rw [←mul_assoc,←pow_add]; exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) u
  constructor
  · rw [←mul_assoc,←pow_mul,←pow_add]; exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) v
  constructor
  · rw [←pow_mul]; exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) H
  · rw [←pow_mul]; exact pow_dvd_pow p (by omega)
end BalaTower

namespace BalaTower
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

def localG (a b f g b₀ : A) (x h : R) (dInv : A) :=
  (-h • twiceDividedBracket a b f g x + dividedBracket b₀ a b f g x) * dInv

theorem localG_zero (a b f g : A) (h : R) :
    localG a b f g (b-h • (a*a)) 0 h 1 = -(h+1) • localBracket a b := by
  simp only [localG,twiceDividedBracket,dividedBracket,zero_pow (by decide : 2≠0),
    zero_pow (by decide : 3≠0),zero_smul,add_zero,mul_one,firstBracket]
  module

private theorem divisibleSum (v : R) (a b : A)
    (ha : ∃ w : A, a=v • w) (hb : ∃ w : A, b=v • w) : ∃ w : A, a+b=v • w := by
  obtain ⟨y,rfl⟩ := ha
  obtain ⟨z,rfl⟩ := hb
  exact ⟨y+z,(smul_add ..).symm⟩

private theorem divisibleSmul (v k : R) (a : A) (hk : v ∣ k) : ∃ w : A, k • a=v • w := by
  obtain ⟨z,rfl⟩ := hk
  exact ⟨z • a,(smul_smul ..).symm⟩

theorem localPrefixSmall (p N U₁ U₂ H h : R) (r t : ℕ) (hr : 2 ≤ r) (ht : 1 ≤ t)
    (hN : N=p^r) (hu : p^(2*t) ∣ U₁) (hv : p^t ∣ U₂)
    (a b₀ C E₃ E₄ e : A)
    (he : e=(N*U₁) • a+(N^2*U₂) • b₀+(N^2*h*U₁^2) • (a*a)
        +(N^3*H) • C+p^(3*r+2*t) • E₃+p^(4*r) • E₄) :
    ∃ E : A, e=p^3 • E := by
  obtain ⟨q1,q2,q3,_⟩ := prefixIsSmall N p U₁ U₂ H r t hr ht hN hu hv
  have q11 : p^3 ∣ N^2*h*U₁^2 := by
    rw [hN,←pow_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _) _
  rw [he]
  repeat' apply divisibleSum
  all_goals apply divisibleSmul
  all_goals first | assumption | exact pow_dvd_pow p (by omega)

theorem localCorrection (p N x J c d h h₄ U₁ U₂ H : R) (r t s : ℕ) (a b f g b₀ C E₃ E₄ : A)
    (F D : Aˣ) (hD : (D:A)=localD a b f g x)
    (ht : 1 ≤ t) (hs : 1 ≤ s) (hrt : r=t+s) (hN : N=p^r) (hNx : N=J*x)
    (hx : p^s ∣ x) (hu : p^(2*t) ∣ U₁) (hv : p^t ∣ U₂) (nil : p^(3*r+3)=0)
    (err1 : p^(2*t+3) ∣ U₁-(-h*c*J^2-h₄*d*J^4))
    (err2 : p^(t+3) ∣ U₂-(c*J+d*J^3))
    (he : (F:A)-1=(N*U₁) • a+(N^2*U₂) • b₀+(N^2*h*U₁^2) • (a*a)
        +(N^3*H) • C+p^(3*r+2*t) • E₃+p^(4*r) • E₄) :
    (↑F:A)*D * ↑F⁻¹*↑D⁻¹-1 = N^3 • (c • localG a b f g b₀ x h ↑D⁻¹
      +(d*J^2) • localG a b f g b₀ x h₄ ↑D⁻¹
      +H • (localBracket C (D:A) * ↑D⁻¹)) := by
  obtain ⟨q,r3,r4,k1,k2,k3⟩ := localValuation p x U₁ N r t s ht hs hrt hN hx hu nil h
  obtain ⟨h1,h2⟩ := scaledMomentInputs N x J U₁ U₂ h h₄ c d p t err1 err2 k1 k2
  obtain ⟨L,hL⟩ := localPrefixSmall p N U₁ U₂ H h r t (by omega) ht hN hu hv a b₀ C E₃ E₄ _ he
  have hb := localMomentComm a b f g b₀ C E₃ E₄ x N h (N*U₁) (N^2*U₂) U₁ H
    (p^(3*r+2*t)) (p^(4*r)) _ he q r3 r4
  rw [← hD] at hb
  rw [localErrorIdentity,hb,localRenormalize _ _ _ x N J c d h h₄ H _ _ hNx h1 h2,
    eraseUnitFactor N _ L F _ (p^3) hL k3]
  simp only [localG,Algebra.smul_mul_assoc,add_mul]

end BalaTower

namespace BalaTower
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

theorem localEndpoint (p N c d h h₄ U₁ U₂ H : R) (r : ℕ) (a b₀ C E₃ : A)
    (F : A) (hr : 2 ≤ r) (hN : N=p^r) (hU : p^(2*r) ∣ U₁)
    (nil : p^(3*r+3)=0)
    (err1 : p^(2*r+3) ∣ U₁-(-h*c*N^2-h₄*d*N^4))
    (err2 : p^(r+3) ∣ U₂-(c*N+d*N^3))
    (he : F-1=(N*U₁) • a+(N^2*U₂) • b₀+(N^2*h*U₁^2) • (a*a)
        +(N^3*H) • C+p^(3*r+2*r) • E₃) :
    F-1=N^3 • (c • (b₀-h • a)+H • C) := by
  have zeroAt (k : ℕ) (hk : 3*r+3 ≤ k) : p^k=0 := pow_eq_zero_of_le hk nil
  have k1 : N*p^(2*r+3)*1^2=0 := by rw [hN,←pow_add,zeroAt _ (by omega),zero_mul]
  have k2 : N^2*p^(r+3)*1=0 := by rw [hN,←pow_mul,←pow_add,zeroAt _ (by omega),zero_mul]
  obtain ⟨h1,h2⟩ := scaledMomentInputs N 1 N U₁ U₂ h h₄ c d p r err1 err2 k1 k2
  simp only [one_pow,mul_one] at h1 h2
  obtain ⟨u,hu⟩ := hU
  have hq : N^2*h*U₁^2=0 := by
    calc
      _ = p^(r*2+(2*r)*2)*(h*u^2) := by rw [hu,hN]; simp only [pow_add,pow_mul]; ring
      _ = 0 := by rw [zeroAt _ (by omega),zero_mul]
  have h5 : N^5=0 := by rw [hN,←pow_mul,zeroAt _ (by omega)]
  have h1' : N*U₁ = N^3*(-h*c) := by linear_combination h1 - h₄*d*h5
  have h2' : N^2*U₂=N^3*c := by linear_combination h2+d*h5
  rw [he,hq,h1',h2',zeroAt (3*r+2*r) (by omega),zero_smul,zero_smul,add_zero,add_zero]
  module

end BalaTower

namespace BalaTower
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Exact degree-two expansion at a point, with no division by that point. -/
def hasLocalJet (x : R) (v u₀ u₁ u₂ : A) : Prop :=
  ∃ e : A, v=u₀+x • u₁+x^2 • u₂+x^3 • e

theorem localTruncProduct (x:R) (u v w a b f g:A) :
    hasLocalJet x ((u+x • v+x^2 • w)*localD a b f g x)
      u (v+u*a) (w+v*a+u*b) := by
  refine ⟨u*(f+x • g)+v*b+w*a+x • (v*(f+x • g)+w*b)+x^2 • (w*(f+x • g)),?_⟩
  simp only [localD,add_mul,mul_add,mul_one,smul_add,Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm,smul_smul]
  module

theorem localRationalJet (x : R) (v u₀ u₁ u₂ a b f g : A) (D : Aˣ)
    (hD : (D:A)=localD a b f g x) (hv : hasLocalJet x v u₀ u₁ u₂) :
    hasLocalJet x (v*↑D⁻¹) u₀ (u₁-u₀*a) (u₂-(u₁-u₀*a)*a-u₀*b) := by
  let v₁:=u₁-u₀*a
  let v₂:=u₂-v₁*a-u₀*b
  obtain ⟨e,he⟩ := localTruncProduct x u₀ v₁ v₂ a b f g
  obtain ⟨e',he'⟩ := hv
  rw [←hD,show v₁+u₀*a=u₁ by dsimp [v₁]; abel,
    show v₂+v₁*a+u₀*b=u₂ by dsimp [v₂]; abel] at he
  have eq : v=(u₀+x • v₁+x^2 • v₂)*(D:A)+x^3 • (e'-e) := by
    rw [he,he',smul_sub]
    abel
  refine ⟨(e'-e)*↑D⁻¹,?_⟩
  rw [eq,add_mul,mul_assoc,Units.mul_inv,mul_one,Algebra.smul_mul_assoc]

theorem localGJet (x h : R) (a b f g b₀ : A) (D : Aˣ) (hD : (D:A)=localD a b f g x) :
    let u₀ := -h • localBracket a b+localBracket b₀ a
    let u₁ := -h • localBracket a f+localBracket b₀ b
    let u₂ := -h • localBracket a g+localBracket b₀ f
    hasLocalJet x (localG a b f g b₀ x h ↑D⁻¹) u₀ (u₁-u₀*a) (u₂-(u₁-u₀*a)*a-u₀*b) := by
  dsimp only
  apply localRationalJet x _ _ _ _ a b f g D hD
  refine ⟨localBracket b₀ g,?_⟩
  simp only [twiceDividedBracket,dividedBracket,smul_add,smul_smul]
  module

theorem localHJet (x : R) (a b f g C : A) (D : Aˣ) (hD : (D:A)=localD a b f g x) :
    hasLocalJet x (localBracket C (D:A) * ↑D⁻¹) 0 (localBracket C a)
      (localBracket C b-localBracket C a*a) := by
  have h := localRationalJet x (localBracket C (D:A)) 0 (localBracket C a) (localBracket C b)
    a b f g D hD
  simp only [zero_mul,sub_zero] at h
  apply h
  refine ⟨localBracket C f+x • localBracket C g,?_⟩
  rw [hD,localBracketOfD]
  simp only [dividedBracket,smul_add,smul_smul,zero_add]
  module

theorem localGJet_atZero (x h : R) (a b f g : A) (D : Aˣ)
    (hD : (D:A)=localD a b f g x) (hh : 2*h=1) :
    let b₀:=b-h • (a*a)
    let C:=localBracket a b
    let u₀:=(-3*h) • C
    let u₁:=-h • localBracket a f+localBracket b₀ b
    let u₂:=-h • localBracket a g+localBracket b₀ f
    hasLocalJet x (localG a b f g b₀ x h ↑D⁻¹) u₀ (u₁-u₀*a) (u₂-(u₁-u₀*a)*a-u₀*b) := by
  have h0 : -h • localBracket a b + localBracket (b-h • (a*a)) a =
      (-3*h) • localBracket a b := by
    rw [firstBracket]
    calc
      _ = (-h-1) • localBracket a b := by module
      _ = _ := by congr 1; linear_combination hh
  simpa only [h0] using localGJet x h a b f g (b-h • (a*a)) D hD

end BalaTower
end

-- H2PartProjectionJet
section
namespace BalaTower
variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]

theorem projectMatrix_smul (π : R →+* S) (w : R) (A : Matrix ι ι R) :
    π.mapMatrix (w • A)=(π w) • π.mapMatrix A := by
  ext i j
  exact map_mul π w (A i j)

theorem projectLocalJet (π : R →+* S) (x : R) (a u v w : Matrix ι ι R)
    (hx : (π x)^3=0) (h : hasLocalJet x a u v w) :
    π.mapMatrix a=π.mapMatrix u+π x • π.mapMatrix v+(π x)^2 • π.mapMatrix w := by
  obtain ⟨r,hr⟩ := h
  rw [hr]
  simp only [map_add,projectMatrix_smul,map_pow,hx,zero_smul,add_zero]

/-- The same seven coefficient matrices work at every index. The projection
of the remainder vanishes because the matched arguments lie in p ZMod(p³). -/
theorem localJetCoefficients (a b f g : Matrix ι ι R) (q h : R) (hh : 2*h=1) :
    let b₀:=b-h • (a*a)
    let C:=localBracket a b
    ∃ U V U' V' W' W : Matrix ι ι R, ∀ (x : R) (D : (Matrix ι ι R)ˣ),
      (D:Matrix ι ι R)=localD a b f g x →
      hasLocalJet x (localG a b f g b₀ x h ↑D⁻¹) ((-3*h) • C) U V ∧
      hasLocalJet x (localG a b f g b₀ x q ↑D⁻¹) U' V' W' ∧
      hasLocalJet x (localBracket C (D:Matrix ι ι R)*(↑D⁻¹:Matrix ι ι R)) 0 (localBracket C a) W := by
  dsimp only
  let b₀:=b-h • (a*a)
  let C:=localBracket a b
  let G₀:=(-3*h) • C
  let U:=-h • localBracket a f+localBracket b₀ b-G₀*a
  let V:=-h • localBracket a g+localBracket b₀ f-U*a-G₀*b
  let U':=-q • localBracket a b+localBracket b₀ a
  let V':=-q • localBracket a f+localBracket b₀ b-U'*a
  let W':=-q • localBracket a g+localBracket b₀ f-V'*a-U'*b
  refine ⟨U,V,U',V',W',localBracket C b-localBracket C a*a,?_⟩
  intro x D hD
  exact ⟨localGJet_atZero x h a b f g D hD hh,localGJet x q a b f g b₀ D hD,localHJet x a b f g C D hD⟩
end BalaTower
end

-- H2PrefixAction
section
namespace BalaTower
open Finset
variable {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]

theorem polynomialAction (n : ℕ) (F : ℕ → Module.End S M) (x : ℕ → S)
   (h1 : ∑ i∈range n, x i • F i =0) (h2 : ∑ i∈range n,(x i)^2 • F i=0)
   (u v w : M) :
   ∑ i∈range n, F i (u+x i • v+x i^2 • w)=(∑ i∈range n,F i) u := by
  have h1v := congrArg (fun f : Module.End S M => f v) h1
  have h2w := congrArg (fun f : Module.End S M => f w) h2
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply] at h1v h2w
  simp only [map_add,map_smul,Finset.sum_add_distrib,LinearMap.sum_apply,h1v,h2w,add_zero]

theorem correctedAction (F e : Module.End S M) (Q h c : S) (C : M)
    (hS : -F+Q • (1-F*e)=1) :
    (-3*h*c) • F C + (3*h*c*Q) • (C - F (e C)) = (3*h*c) • C := by
  have hh := congrArg (fun f : Module.End S M => f C) hS
  simp only [LinearMap.add_apply,LinearMap.neg_apply,LinearMap.smul_apply,
    LinearMap.sub_apply,Module.End.one_apply,Module.End.mul_apply] at hh
  calc
    _ = (3*h*c) • (-F C+Q • (C-F (e C))) := by simp [smul_add,smul_smul]
    _ = _ := by rw [hh]

/-- Only the ordered moment times x is needed. The second prefix moment of
    the transported commutator disappears after using j*x = Q. -/
theorem orderedAction (n : ℕ) (P : ℕ → Module.End S M) (x H : ℕ → S)
    (Q H₀ : S) (c d : M)
    (hu : ∀ i < n,H i*x i=Q*H₀)
    (h1 : ∑ i∈range n,x i • P i=0) :
    ∑ i∈range n, P i (H i • (x i • c+x i^2 • d)) =
    (Q*H₀) • ((∑ i∈range n,P i) c) := by
  have h1d := congrArg (fun f : Module.End S M => f d) h1
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply] at h1d
  have h (i : ℕ) (hi : i∈range n) :
      P i (H i • (x i • c+x i^2 • d)) =
      (Q*H₀) • (P i c + x i • P i d) := by
    have hq := hu i (mem_range.mp hi)
    simp only [map_add,map_smul,smul_add,smul_smul,pow_two,←mul_assoc,hq]
  rw [sum_congr rfl h,←Finset.smul_sum,Finset.sum_add_distrib,h1d,add_zero,LinearMap.sum_apply]
end BalaTower
end

-- H2PartQuadratic
section
namespace BalaTower

def pairs {S : Type*} [CommRing S] : List S → S
  | [] => 0
  | x::xs => x*xs.sum+pairs xs

theorem twice_pairs {S : Type*} [CommRing S] (xs : List S) :
   2*pairs xs = xs.sum^2-(xs.map (fun x => x^2)).sum := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    simp only [pairs,List.sum_cons,List.map_cons,mul_add,ih]
    ring

/-- The second-order truncation of the ordered product over an arbitrary
central coefficient ring; only the scalars commute. -/
theorem ordered_two {S A : Type*} [CommRing S] [Ring A] [Algebra S A]
    (z : S) (hz : z^3=0) (a b : A) (xs : List S) :
    (xs.map (fun x => (1:A) + (z*x) • a + (z^2*x^2) • b)).prod =
    1+(z*xs.sum) • a+(z^2*(xs.map (fun x => x^2)).sum) • b+
      (z^2*pairs xs) • (a*a) := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    have hz4 : z^4=0 := by rw [show (4:ℕ)=3+1 by decide,pow_add,hz,zero_mul]
    simp only [List.map_cons,List.prod_cons, List.sum_cons, pairs, ih,add_mul,mul_add,
      Algebra.smul_mul_assoc,Algebra.mul_smul_comm,one_mul,mul_one]
    match_scalars <;> ring_nf <;> simp [hz,hz4]

/-- The lower-level product is the identity once its first two scalar
moments vanish and two is a unit. In the application S = ZMod (p^3). -/
theorem lowerProduct {S A : Type*} [CommRing S] [Ring A] [Algebra S A]
    (z : S) (hz : z^3=0) (h2 : IsUnit (2:S)) (a b : A) (xs : List S)
    (hfirst : z*xs.sum=0) (hsecond : z^2*(xs.map (fun x => x^2)).sum=0) :
    (xs.map (fun x => (1:A)+(z*x) • a+(z^2*x^2) • b)).prod=1 := by
  have hp : z^2*pairs xs=0 := by
    apply h2.mul_left_cancel
    calc
      2*(z^2*pairs xs) = z^2*(2*pairs xs) := by ring
      _ = (z*xs.sum)^2 - z^2*(xs.map (fun x => x^2)).sum := by rw [twice_pairs]; ring
      _ = 2*0 := by rw [hfirst,hsecond]; ring
  rw [ordered_two z hz, hfirst, hsecond, hp]
  simp

/-- Sum a contribution at each index, multiplied on the left by the
product of the earlier factors. -/
def prefixSum {A T : Type*} [Ring A] (D V : T → A) : List T → A
  | [] => 0
  | x::xs => V x + D x * prefixSum D V xs

theorem prefix_first_moment {S A : Type*} [CommRing S] [Ring A] [Algebra S A]
    (z : S) (hz : z^3=0) (a b : A) (xs : List S) :
    prefixSum (fun x => (1:A)+(z*x) • a+(z^2*x^2) • b) (fun x => (z*x) • (1:A)) xs =
    (z*xs.sum) • (1:A)+(z^2*pairs xs) • a := by
  induction xs with
  | nil => simp [prefixSum,pairs]
  | cons x xs ih =>
    have hz4 : z^4=0 := by rw [show (4:ℕ)=3+1 by decide,pow_add,hz,zero_mul]
    simp only [prefixSum, List.sum_cons,pairs,ih,add_mul,mul_add,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one]
    match_scalars <;> ring_nf <;> simp [hz,hz4]

theorem prefix_second_moment {S A : Type*} [CommRing S] [Ring A] [Algebra S A]
    (z : S) (hz : z^3=0) (a b : A) (xs : List S) :
    prefixSum (fun x => (1:A)+(z*x) • a+(z^2*x^2) • b) (fun x => (z^2*x^2) • (1:A)) xs =
    (z^2*(xs.map (fun x => x^2)).sum) • (1:A) := by
  induction xs with
  | nil => simp [prefixSum]
  | cons x xs ih =>
    have hz4 : z^4=0 := by rw [show (4:ℕ)=3+1 by decide,pow_add,hz,zero_mul]
    simp only [prefixSum, List.map_cons, List.sum_cons,ih,add_mul,mul_add,
      Algebra.smul_mul_assoc,Algebra.mul_smul_comm,one_mul,mul_one]
    match_scalars <;> ring_nf <;> simp [hz,hz4]

end BalaTower
end

-- H2IndexedPrefix
section
namespace BalaTower
open Finset

theorem prefix_append {A T : Type*} [Ring A] (D V : T → A) (xs ys : List T) :
    prefixSum D V (xs++ys)=prefixSum D V xs+(xs.map D).prod*prefixSum D V ys := by
  induction xs with
  | nil => simp [prefixSum]
  | cons x xs ih =>
    simp [prefixSum,ih,mul_add,mul_assoc,add_assoc]

def rawPref {S A : Type*} [Ring A] (D : S → A) (y : ℕ → S) (k : ℕ) :=
  (((List.range k).map y).map D).prod

theorem rawPref_succ {S A : Type*} [Ring A] (D : S → A) (y : ℕ → S) (k : ℕ) :
  rawPref D y (k+1)=rawPref D y k*D (y k) := by
  simp [rawPref,List.range_succ]

theorem indexedPrefix {S A : Type*} [Ring A] (D V : S → A) (y : ℕ → S) (n : ℕ) :
  ∑ i ∈ range n, rawPref D y i * V (y i) =
    prefixSum D V ((List.range n).map y) := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,List.range_succ,List.map_append,prefix_append]
    simp [rawPref,prefixSum]

section
variable {S A : Type*} [CommRing S] [Ring A] [Algebra S A]

def truncatedFactor (z : S) (a b : A) (y : S) := (1:A)+(z*y) • a+(z^2*y^2) • b

theorem momentPrefixZero (z : S) (a b : A) (y : ℕ → S) (n : ℕ)
    (hz : z^3=0) (h2 : IsUnit (2:S))
    (hfirst : z*((List.range n).map y).sum=0)
    (hsecond : z^2*(((List.range n).map y).map (fun x=>x^2)).sum=0) :
    rawPref (truncatedFactor z a b) y n=1 ∧
    (∑ i ∈ range n, (z*y i) • rawPref (truncatedFactor z a b) y i)=0 ∧
    (∑ i ∈ range n, (z^2*(y i)^2) • rawPref (truncatedFactor z a b) y i)=0 := by
  let xs := (List.range n).map y
  let D := truncatedFactor z a b
  have hp : z^2*pairs xs=0 := by
    apply h2.mul_left_cancel
    calc
      2*(z^2*pairs xs) = z^2*(2*pairs xs) := by ring
      _ = (z*xs.sum)^2-z^2*(xs.map (fun x=>x^2)).sum := by rw [twice_pairs]; ring
      _ = 2*0 := by rw [hfirst,hsecond]; ring
  refine ⟨lowerProduct z hz h2 a b xs hfirst hsecond, ?_, ?_⟩
  · have hw := indexedPrefix D (fun x => (z*x) • (1:A)) y n
    simp only [Algebra.mul_smul_comm,mul_one] at hw
    apply hw.trans
    apply (prefix_first_moment z hz a b xs).trans
    change z*xs.sum=0 at hfirst
    rw [hfirst,hp,zero_smul,zero_smul,add_zero]
  · have hw := indexedPrefix D (fun x => (z^2*x^2) • (1:A)) y n
    simp only [Algebra.mul_smul_comm,mul_one] at hw
    apply hw.trans
    apply (prefix_second_moment z hz a b xs).trans
    change z^2*(xs.map (fun x=>x^2)).sum=0 at hsecond
    rw [hsecond,zero_smul]

end
end BalaTower
end

-- H2ScaledSquares
section
namespace BalaTower
open Finset
variable {S : Type*} [CommRing S]

theorem squareSumSucc (n : ℕ) :
    6*(∑ i∈range n,((i+1:ℕ):S)^2)=(n:S)*((n:S)+1)*(2*(n:S)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    push_cast at ih ⊢
    linear_combination ih

theorem scaledSquareSum (z : S) (hz : z^3=0) (h6 : IsUnit (6:S)) (n : ℕ)
    (hn : z∣((n+1:ℕ):S)) : z^2*∑ i∈range n,((i+1:ℕ):S)^2=0 := by
  obtain ⟨w,hw⟩ := hn
  apply h6.mul_left_cancel
  calc
    6*(z^2*∑ i∈range n,((i+1:ℕ):S)^2) = z^2*(6*∑ i∈range n,((i+1:ℕ):S)^2) := by ring
    _ = z^2*((n:S)*((n:S)+1)*(2*(n:S)+1)) := by rw [squareSumSucc]
    _ = z^3*((n:S)*w*(2*(n:S)+1)) := by rw [←Nat.cast_succ,hw]; ring
    _ = 6*0 := by rw [hz]; ring

/-- A two-power scalar kills all positive-degree terms in every partial product. -/
theorem scaledPrefix {A : Type*} [Ring A] [Algebra S A] (z : S) (hz : z^3=0)
    (a b : A) (x : ℕ → S) (hx : ∀ i, z∣x i) (n : ℕ) :
    z^2 • rawPref (fun s : S => (1:A)+s • a+s^2 • b) x n=z^2 • (1:A) := by
  induction n with
  | zero => simp [rawPref]
  | succ n ih =>
    obtain ⟨w,hw⟩ := hx n
    have h1 : z^2*x n=0 := by rw [hw]; linear_combination w*hz
    have h2 : z^2*(x n)^2=0 := by rw [pow_two (x n),←mul_assoc,h1,zero_mul]
    rw [rawPref_succ]
    simp only [mul_add, mul_one, Algebra.mul_smul_comm, smul_add,smul_smul,h1,h2,
      zero_smul,add_zero,ih]

theorem scaledSquareAction {M : Type*} [AddCommGroup M] [Module S M] (z : S)
    (u v w : M) (F : ℕ → Module.End S M) (x : ℕ → S) (n : ℕ)
    (hz : z^3=0) (hx : ∀ i < n, z∣x i)
    (hF : ∀ i < n,z^2 • F i=z^2 • (1:Module.End S M))
    (h6 : IsUnit (6:S)) (hn : z∣((n+1:ℕ):S)) :
    ∑ i∈range n,(z^2*((i+1:ℕ):S)^2) • F i (u+x i • v+x i^2 • w)=0 := by
  have hi (i : ℕ) (hin : i∈range n) :
      (z^2*((i+1:ℕ):S)^2) • F i (u+x i • v+x i^2 • w)=
        (z^2*((i+1:ℕ):S)^2) • u := by
    have hf (y:M) : z^2 • F i y=z^2 • y :=
      congrArg (fun f : Module.End S M => f y) (hF i (mem_range.mp hin))
    obtain ⟨d,hd⟩ := hx i (mem_range.mp hin)
    have h1 : z^2*x i=0 := by rw [hd]; linear_combination d*hz
    have h2 : z^2*(x i)^2=0 := by rw [pow_two (x i),←mul_assoc,h1,zero_mul]
    have hk : z^2 • (u+x i • v+x i^2 • w) = z^2 • u := by
      simp only [smul_add,smul_smul,h1,h2,zero_smul,add_zero]
    calc
      _ = ((i+1:ℕ):S)^2 • (z^2 • F i (u+x i • v+x i^2 • w)) := by rw [smul_smul,mul_comm]
      _ = ((i+1:ℕ):S)^2 • (z^2 • u) := by rw [hf,hk]
      _ = _ := by rw [smul_smul,mul_comm]
  rw [sum_congr rfl hi,←Finset.sum_smul,←Finset.mul_sum,scaledSquareSum z hz h6 n hn,zero_smul]

end BalaTower
end

-- H2NormalizedSum
section
namespace BalaTower
open Finset
variable {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]

/-- Sum the normalized high-level errors after projecting them to ZMod (p^3).
    Both the endpoint and the local ordered corrections use the same H₀. -/
theorem normalizedSum (n : ℕ) (F : ℕ → Module.End S M) (e : Module.End S M)
    (x H : ℕ → S) (z Q c d h H₀ : S) (C Y U V U' V' W' W : M)
    (hz : z^3=0) (hx : ∀ i < n,z∣x i)
    (hF : ∀ i < n,z^2 • F i=z^2 • (1:Module.End S M))
    (h6 : IsUnit (6:S)) (hn : z∣((n+1:ℕ):S))
    (h1 : ∑ i∈range n,x i • F i=0) (h2 : ∑ i∈range n,x i^2 • F i=0)
    (ho : ∀ i < n,H i*x i=Q*H₀) (hend : Q*H₀=3*h*c*Q)
    (hcollapse : -(∑ i∈range n,F i)+Q • (1-(∑ i∈range n,F i)*e)=1) :
    (∑ i∈range n,F i (c • ((-3*h) • C+x i • U+x i^2 • V)
      + (d*(z*((i+1:ℕ):S))^2) • (U'+x i • V'+x i^2 • W')
      + H i • (x i • (-e C)+x i^2 • W))) +
        (c • Y+(Q*H₀) • C) = c • Y+(3*h*c) • C := by
  let T := ∑ i∈range n,F i
  have hzterm : ∑ i∈range n, (d*(z*((i+1:ℕ):S))^2) • F i (U'+x i • V'+x i^2 • W')=0 := by
    simp only [mul_pow,←smul_smul,←Finset.smul_sum]
    have h := scaledSquareAction z U' V' W' F x n hz hx hF h6 hn
    simp only [←smul_smul,←Finset.smul_sum] at h
    rw [h,smul_zero]
  let u₁ := fun i => (-3*h) • C+x i • U+x i^2 • V
  let u₂ := fun i => U'+x i • V'+x i^2 • W'
  let u₃ := fun i => x i • (-e C)+x i^2 • W
  have hc : (∑ i∈range n,c • F i (u₁ i))=c • ((-3*h) • T C) := by
    rw [←Finset.smul_sum,show (∑ i∈range n,F i (u₁ i))=T ((-3*h) • C) from
      polynomialAction n F x h1 h2 ((-3*h) • C) U V,map_smul]
  have hd : (∑ i∈range n,(d*(z*((i+1:ℕ):S))^2) • F i (u₂ i))=0 := hzterm
  have hh : (∑ i∈range n,H i • F i (u₃ i))=(Q*H₀) • T (-e C) := by
    simpa only [map_smul] using orderedAction n F x H Q H₀ (-e C) W ho h1
  change (∑ i∈range n,F i (c • u₁ i+(d*(z*((i+1:ℕ):S))^2) • u₂ i+H i • u₃ i))+
    (c • Y+(Q*H₀) • C)=_
  simp only [map_add,map_smul,Finset.sum_add_distrib,hc,hd,hh,add_zero,hend]
  rw [map_neg,smul_neg,smul_smul]
  have hcore := correctedAction T e Q h c C hcollapse
  rw [smul_sub] at hcore
  calc
    _ = c • Y+((-3*h*c) • T C+((3*h*c*Q) • C-(3*h*c*Q) • T (e C))) := by
      rw [show c*(-3*h)=-3*h*c by ring]; abel
    _ = _ := by rw [hcore]

end BalaTower
end

-- H2PartProjectedCorrections
section
namespace BalaTower
open Matrix Finset
variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]

/-- Project the normalized local errors once. Each source jet has a single
uniform set of coefficients for all indices. -/
theorem projectedCorrection (π : R →+* S) (c d J H x h : R)
    (cG dG bH C U V U' V' W' A W : Matrix ι ι R)
    (hx : (π x)^3=0)
    (hG : hasLocalJet x cG ((-3*h) • C) U V)
    (hD : hasLocalJet x dG U' V' W') (hH : hasLocalJet x bH 0 A W) :
    π.mapMatrix (c • cG+(d*J^2) • dG+H • bH) =
    π c • ((-3*π h) • π.mapMatrix C+π x • π.mapMatrix U+(π x)^2 • π.mapMatrix V)+
    (π d*(π J)^2) • (π.mapMatrix U'+π x • π.mapMatrix V'+(π x)^2 • π.mapMatrix W')+
    π H • (π x • π.mapMatrix A+(π x)^2 • π.mapMatrix W) := by
  have g := projectLocalJet π x _ _ _ _ hx hG
  have j := projectLocalJet π x _ _ _ _ hx hD
  have k := projectLocalJet π x _ _ _ _ hx hH
  simp only [map_add,projectMatrix_smul,g,j,k,map_zero,zero_add,map_mul,map_neg,map_ofNat,map_pow]

end BalaTower
end

-- H1PartOrbitBase
section
namespace BalaCubic
def modTransfer {R : Type*} [CommRing R] (w : R) (S : Fin 4 → R) : Fin 4 → R :=
  let c3 := w*(3*S 2-3*S 3)
  let c2 := w*(c3+2*S 1-S 2)
  let c1 := w*(2*c2+S 0+S 1)
  let c0 := w*(3*c1+3*S 0)
  ![S 0+c0,S 1+c1,S 2+c2,S 3+c3]
def modOrbit {R : Type*} [CommRing R] (P : R) (w : ℕ → R) : ℕ → Fin 4 → R
  | 0 => ![1,0,0,0]
  | k+1 => modTransfer (P*w k) (modOrbit P w k)
end BalaCubic
end

-- BridgeResidue
section
namespace BalaCubic

def Reduces {R : Type*} [CommRing R] (q : ℚ) (v : R) : Prop :=
  ∃ a b : ℤ, IsUnit (b:R) ∧ q*b=a ∧ v*b=a

namespace Reduces
variable {R : Type*} [CommRing R] {q r : ℚ} {u v : R}

theorem ofInt (a : ℤ) : Reduces (a:ℚ) (a:R) :=
  ⟨a,1,by simp,by simp,by simp⟩

theorem mul (h : Reduces q u) (j : Reduces r v) : Reduces (q*r) (u*v) := by
  obtain ⟨a,b,hb,hq,hu⟩ := h
  obtain ⟨c,d,hd,hr,hv⟩ := j
  refine ⟨a*c,b*d,by push_cast; exact hb.mul hd,?_,?_⟩
  · push_cast
    calc
      q*r*(b*d) = (q*b)*(r*d) := by ring
      _ = _ := by rw [hq,hr]
  · push_cast
    calc
      u*v*(b*d) = (u*b)*(v*d) := by ring
      _ = _ := by rw [hu,hv]

theorem add (h : Reduces q u) (j : Reduces r v) : Reduces (q+r) (u+v) := by
  obtain ⟨a,b,hb,hq,hu⟩ := h
  obtain ⟨c,d,hd,hr,hv⟩ := j
  refine ⟨a*d+c*b,b*d,by push_cast; exact hb.mul hd,?_,?_⟩
  · push_cast
    linear_combination d*hq+b*hr
  · push_cast
    linear_combination d*hu+b*hv

theorem neg (h : Reduces q u) : Reduces (-q) (-u) := by
  obtain ⟨a,b,hb,hq,hu⟩ := h
  exact ⟨-a,b,hb,by push_cast; rw [neg_mul,hq],by push_cast; rw [neg_mul,hu]⟩

theorem sub (h : Reduces q u) (j : Reduces r v) : Reduces (q-r) (u-v) := by
  simpa only [sub_eq_add_neg] using h.add j.neg

theorem eq_int {a : ℤ} (h : Reduces (a:ℚ) u) : u=(a:R) := by
  obtain ⟨c,b,hb,hq,hu⟩ := h
  have hZ : a*b=c := by exact_mod_cast hq
  have hR : (a:R)*b=c := by exact_mod_cast congrArg (Int.castRingHom R) hZ
  exact hb.mul_left_inj.mp (hu.trans hR.symm)

theorem transfer (hr : Reduces r v) {S : Fin 4 → ℚ} {T : Fin 4 → R}
    (h : ∀ i, Reduces (S i) (T i)) (i : Fin 4) :
    Reduces (modTransfer r S i) (modTransfer v T i) := by
  have h2 : Reduces 2 (2:R) := by simpa using (ofInt (R:=R) 2)
  have h3 : Reduces 3 (3:R) := by simpa using (ofInt (R:=R) 3)
  fin_cases i <;> simp only [modTransfer]
  all_goals
    repeat first | exact hr | exact h2 | exact h3 | exact h _ | apply add | apply sub | apply mul

theorem orbit (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : n < p)
    (u : ZMod (p^5)) (hc : Reduces q u) (i : Fin 4) :
    Reduces (modOrbit q (fun k => ((k+1:ℕ):ℚ)⁻¹) n i)
      (modOrbit u (fun k => ((k+1:ℕ):ZMod (p^5))⁻¹) n i) := by
  induction n generalizing i with
  | zero =>
    fin_cases i <;> simp [modOrbit] <;> first
      | simpa using (ofInt (R:=ZMod (p^5)) 1)
      | simpa using (ofInt (R:=ZMod (p^5)) 0)
  | succ k ih =>
    have hUnit := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 5) (a:=k+1)).mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) hn)
    have hr : Reduces (((k+1:ℕ):ℚ)⁻¹) (((k+1:ℕ):ZMod (p^5))⁻¹) := by
      refine ⟨1,(k+1:ℕ),by simpa using hUnit,?_,?_⟩
      · push_cast; rw [inv_mul_cancel₀ (by positivity)]
      · simpa only [Int.cast_natCast,Int.cast_one] using ZMod.inv_mul_of_unit _ hUnit
    exact transfer (hc.mul hr) (ih (by omega)) i
end Reduces
end BalaCubic
end

-- H2RowWeights
section
namespace BalaCubic

/-- The reduced argument p^r / (k+1) after cancelling the common p-power. -/
def towerWeight (p e r k : ℕ) : ZMod (p^e) :=
  (p : ZMod (p^e))^(r-(k+1).factorization p) *
    ((ordCompl[p] (k+1) : ℕ) : ZMod (p^e))⁻¹

theorem towerWeight_reduces (p e r k : ℕ) (hp : p.Prime) (he : 0 < e)
    (hk : k+1 ≤ p^r) :
    Reduces ((p:ℚ)^r / (k+1:ℕ)) (towerWeight p e r k) := by
  let t := (k+1).factorization p
  let b := ordCompl[p] (k+1)
  have hunit : IsUnit (b : ZMod (p^e)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).mpr (Nat.not_dvd_ordCompl hp (by omega : k+1 ≠ 0))
  have ht : t ≤ r := (Nat.pow_le_pow_iff_right hp.one_lt).1 ((Nat.ordProj_le p (by omega : k+1 ≠ 0)).trans hk)
  have hprod : p^t*b = k+1 := Nat.ordProj_mul_ordCompl_eq_self (k+1) p
  have hnum : p^r*b = p^(r-t)*(k+1) := by
    calc
      p^r*b = (p^(r-t)*p^t)*b := by rw [←pow_add,Nat.sub_add_cancel ht]
      _ = _ := by rw [mul_assoc,hprod]
  refine ⟨(p:ℤ)^(r-t),(b:ℤ),by simpa using hunit,?_,?_⟩
  · push_cast
    have hq : (p:ℚ)^r*b=(p:ℚ)^(r-t)*(k+1:ℕ) := by exact_mod_cast hnum
    push_cast at hq
    field_simp
    simpa [mul_comm,mul_left_comm,mul_assoc] using hq
  · change _*(_ : ZMod (p^e)) = _
    push_cast
    change ((p:ZMod (p^e))^(r-t)*(b : ZMod (p^e))⁻¹)*b = (p:ZMod (p^e))^(r-t)
    rw [mul_assoc,ZMod.inv_mul_of_unit _ hunit,mul_one]

/-- All coordinates of the exact rational orbit reduce at every step, even when p divides k+1. -/
theorem signedOrbit_reduces (p e r n : ℕ) (hp : p.Prime) (he : 0 < e)
    (hn : n ≤ p^r) (s : ℤ) (i : Fin 4) :
    Reduces (modOrbit ((s:ℚ)*(p:ℚ)^r) (fun k => ((k+1:ℕ):ℚ)⁻¹) n i)
      (modOrbit (s:ZMod (p^e)) (towerWeight p e r) n i) := by
  induction n generalizing i with
  | zero =>
    fin_cases i <;> simp only [modOrbit] <;> first
      | simpa using (Reduces.ofInt (R:=ZMod (p^e)) 1)
      | simpa using (Reduces.ofInt (R:=ZMod (p^e)) 0)
  | succ k ih =>
    apply Reduces.transfer _ (ih (by omega)) i
    simpa only [div_eq_mul_inv,mul_assoc] using
      (Reduces.ofInt (R:=ZMod (p^e)) s).mul (towerWeight_reduces p e r k hp he hn)

end BalaCubic
end

-- H2RowClasses
section
namespace BalaCubic

theorem towerWeight_unit (p e r k : ℕ) (h : ¬p ∣ k+1) :
    towerWeight p e r k = (p:ZMod (p^e))^r * ((k+1 : ℕ):ZMod (p^e))⁻¹ := by
  simp [towerWeight,Nat.factorization_eq_zero_of_not_dvd h]

theorem towerWeight_matched (p e r k : ℕ) (hp : p.Prime) :
    towerWeight p e (r+1) (p*(k+1)-1) = towerWeight p e r k := by
  have hn : 0 < p*(k+1) := Nat.mul_pos hp.pos (by omega)
  have hfac : (p*(k+1)).factorization p = (k+1).factorization p+1 := by
    rw [Nat.factorization_mul hp.ne_zero (by omega),Finsupp.add_apply,hp.factorization_self,Nat.add_comm]
  have hb : ordCompl[p] (p*(k+1)) = ordCompl[p] (k+1) := by
    simpa only [pow_one] using Nat.ordCompl_self_pow_mul (k+1) 1 hp
  rw [hfac] at hb
  simp only [towerWeight,Nat.sub_add_cancel (show 1 ≤ p*(k+1) by omega),hfac,hb,
    Nat.add_sub_add_right]
end BalaCubic
end

-- H2PartWeightArithmetic
section
namespace BalaCubic

theorem towerWeight_divisible (p e r i : ℕ) :
    (p:ZMod (p^e))^(r-(i+1).factorization p) ∣ towerWeight p e r i :=
  dvd_mul_right _ _

theorem towerWeight_valuation_lt (p r i : ℕ) (hp : p.Prime) (hi : i+1 < p^r) :
    (i+1).factorization p < r :=
  (Nat.pow_lt_pow_iff_right hp.one_lt).mp ((Nat.ordProj_le p (by omega : i+1≠0)).trans_lt hi)

theorem towerWeight_numerator (p e r i : ℕ) (hp : p.Prime) (he : 0 < e) (hi : i+1 ≤ p^r) :
    (p:ZMod (p^e))^r=((i+1:ℕ):ZMod (p^e))*towerWeight p e r i := by
  let t := (i+1).factorization p
  let b := ordCompl[p] (i+1)
  have ht : t ≤ r := (Nat.pow_le_pow_iff_right hp.one_lt).mp ((Nat.ordProj_le p (by omega : i+1≠0)).trans hi)
  have hfac : i+1=p^t*b := (Nat.ordProj_mul_ordCompl_eq_self (i+1) p).symm
  have hu : IsUnit (b:ZMod (p^e)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).mpr (Nat.not_dvd_ordCompl hp (by omega : i+1≠0))
  change (p:ZMod (p^e))^r=((i+1:ℕ):ZMod (p^e))*((p:ZMod (p^e))^(r-t)*(b:ZMod (p^e))⁻¹)
  have hb : (b:ZMod (p^e))*(b:ZMod (p^e))⁻¹=1 := ZMod.mul_inv_of_unit _ hu
  rw [hfac,Nat.cast_mul,Nat.cast_pow]
  calc
    (p:ZMod (p^e))^r = (p:ZMod (p^e))^t*(p:ZMod (p^e))^(r-t) := by rw [←pow_add,Nat.add_sub_of_le ht]
    _ = _ := by rw [show ((p:ZMod (p^e))^t * b) * ((p:ZMod (p^e))^(r-t) * (b:ZMod (p^e))⁻¹) =
        ((p:ZMod (p^e))^t*(p:ZMod (p^e))^(r-t))*((b:ZMod (p^e))*(b:ZMod (p^e))⁻¹) by ring,hb,mul_one]
end BalaCubic
end

-- H1PartCubicMatrix
section
namespace BalaCubic
open Matrix
variable {R : Type*} [CommRing R]

@[local simp] private theorem fourVec_two (a b c d:R) : ![a,b,c,d] (2:Fin 4)=c := rfl
@[local simp] private theorem fourVec_three (a b c d:R) : ![a,b,c,d] (3:Fin 4)=d := rfl

def cubicA (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![0,3,0,0;0,0,2,0;0,0,0,1;0,0,0,0]

def cubicB (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![3,0,0,0;1,1,0,0;0,2,-1,0;0,0,3,-3]

def cubicD (w : R) : Matrix (Fin 4) (Fin 4) R :=
  1 + w • ((1 + w • cubicA R + w^2 • cubicA R^2 + w^3 • cubicA R^3)*cubicB R)

def cubicL (s : R) : Matrix (Fin 4) (Fin 4) R :=
  cubicB R ^ 2 + s • cubicB R - (2:R) • (cubicA R*cubicB R)
    + (3*s) • (cubicB R*(cubicA R*cubicB R)-(cubicA R*cubicB R)*cubicB R)

def cubicE0 (R : Type*) [CommRing R] : Fin 4 → R := ![1,0,0,0]

theorem cubicA_action (v : Fin 4 → R) :
    cubicA R *ᵥ v = ![3*v 1,2*v 2,v 3,0] := by
  funext i
  fin_cases i <;> simp [cubicA,Matrix.mulVec,dotProduct,Fin.sum_univ_four]

theorem cubicB_action (v : Fin 4 → R) : cubicB R *ᵥ v =
    ![3*v 0,v 0+v 1,2*v 1-v 2,3*v 2-3*v 3] := by
  funext i
  fin_cases i <;> simp [cubicB,Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;> ring

theorem cubicA_four : (cubicA R)^4=0 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  simp only [pow_succ,pow_zero,one_mul,←Matrix.mulVec_mulVec,cubicA_action,Matrix.zero_mulVec]
  funext j
  fin_cases j <;> simp

theorem modTransfer_eq_matrix (w : R) (v : Fin 4 → R) :
    modTransfer w v = cubicD w *ᵥ v := by
  simp only [cubicD,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    pow_succ, pow_zero, one_mul, ←Matrix.mulVec_mulVec,cubicA_action,cubicB_action]
  funext i
  fin_cases i <;> simp [modTransfer] <;> ring

theorem cubicD_one_row : (cubicD (1:R)) 0 = ![7,15,12,-18] := by
  funext j
  have h := congrFun (modTransfer_eq_matrix (1:R) (Pi.single j 1)) 0
  rw [Matrix.mulVec_single_one] at h
  change modTransfer 1 (Pi.single j (1:R)) 0 = cubicD (1:R) 0 j at h
  rw [←h]
  fin_cases j <;> norm_num [modTransfer,Pi.single_apply,Fin.ext_iff]

theorem cubicL_plus : cubicL (1:R) *ᵥ cubicE0 R = ![-3,2,2,0] := by
  simp only [cubicL,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.sub_mulVec,
    pow_two,←Matrix.mulVec_mulVec,cubicA_action,cubicB_action]
  funext i
  fin_cases i <;> norm_num [cubicE0]

theorem cubicL_minus : cubicL (-1:R) *ᵥ cubicE0 R = ![9,6,2,0] := by
  simp only [cubicL,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.sub_mulVec,
    pow_two,←Matrix.mulVec_mulVec,cubicA_action,cubicB_action]
  funext i
  fin_cases i <;> norm_num [cubicE0]

theorem cubicEndpoints :
    ((cubicD (1:R) * cubicL 1) *ᵥ cubicE0 R) 0=33 ∧
    (cubicL (-1:R) *ᵥ cubicE0 R) 0=9 := by
  rw [←Matrix.mulVec_mulVec,cubicL_plus,←modTransfer_eq_matrix,cubicL_minus]
  norm_num [modTransfer]
end BalaCubic
end

-- H2PartCubicOrbit
section
namespace BalaCubic
open Matrix
variable {R : Type*} [CommRing R]

def ascendingCubic (e : R) (w : ℕ → R) (n : ℕ) : Matrix (Fin 4) (Fin 4) R :=
  ((List.range n).map (fun i => (cubicD (e*w i))ᵀ)).prod

theorem orbit_as_ascending (e : R) (w : ℕ → R) (n : ℕ) :
    modOrbit e w n=(ascendingCubic e w n)ᵀ *ᵥ cubicE0 R := by
  induction n with
  | zero => simp [modOrbit,ascendingCubic,cubicE0]
  | succ n ih =>
    simp only [modOrbit,modTransfer_eq_matrix,ih,ascendingCubic,List.range_succ,List.map_append,
      List.map_cons,List.map_nil,List.prod_append,List.prod_cons,List.prod_nil,mul_one,
      Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mulVec_mulVec]

theorem cubicD_transpose_isUnit (x : R) (hx : IsNilpotent x) : IsUnit (cubicD x)ᵀ := by
  obtain ⟨n,hn⟩ := hx
  rw [cubicD,Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_smul]
  apply IsNilpotent.isUnit_one_add
  refine ⟨n,?_⟩
  rw [smul_pow,hn,zero_smul]

/-- The modular orbit receives a single matrix difference before evaluation. -/
theorem endpoint_of_ascending (e K : R) (w v : ℕ → R) (n m : ℕ)
    (h : ascendingCubic e w n=ascendingCubic e v m+K • (cubicL e)ᵀ) :
    modOrbit e w n=modOrbit e v m+K • (cubicL e *ᵥ cubicE0 R) := by
  rw [orbit_as_ascending,orbit_as_ascending,h,Matrix.transpose_add,Matrix.transpose_smul,
    Matrix.transpose_transpose,Matrix.add_mulVec,Matrix.smul_mulVec]
end BalaCubic
end

-- H2PartMatrixUnit
section
namespace BalaCubic
open Matrix

theorem weight_nilpotent (p e r i : ℕ) (hp : p.Prime) (hi : i+1 < p^r) (ε : ZMod (p^e)) :
    IsNilpotent (ε*towerWeight p e r i) := by
  have ht := towerWeight_valuation_lt p r i hp hi
  have hpow : (p:ZMod (p^e)) ∣ (p:ZMod (p^e))^(r-(i+1).factorization p) :=
    dvd_pow_self _ (by omega)
  obtain ⟨y,hy⟩ := hpow.trans (towerWeight_divisible p e r i)
  refine ⟨e,?_⟩
  rw [hy,show ε*((p:ZMod (p^e))*y)=(p:ZMod (p^e))*(ε*y) by ring,mul_pow,←Nat.cast_pow,ZMod.natCast_self,zero_mul]

noncomputable def signedFactorUnit (p e r : ℕ) (hp : p.Prime) (ε : ZMod (p^e)) (i : ℕ) :
    (Matrix (Fin 4) (Fin 4) (ZMod (p^e)))ˣ :=
  if hi : i+1 < p^r then (cubicD_transpose_isUnit _ (weight_nilpotent p e r i hp hi ε)).unit else 1

theorem signedFactor_value (p e r : ℕ) (hp : p.Prime) (ε : ZMod (p^e)) (i : ℕ) (hi : i+1 < p^r) :
    (signedFactorUnit p e r hp ε i : Matrix (Fin 4) (Fin 4) (ZMod (p^e))) =
    (cubicD (ε*towerWeight p e r i))ᵀ := by simp [signedFactorUnit,hi]
end BalaCubic
end

-- H1PartShuffle
section
open scoped BigOperators
namespace BalaCubic
-- The leftmost letter carries the largest index.
def strictWord {R : Type*} [CommRing R] (w : ℕ → R) : List ℕ → ℕ → R
  | [], _ => 1
  | a::l, n => ∑ i ∈ Finset.range n, w i^a * strictWord w l i

theorem strictStep {R : Type*} [CommRing R] (w : ℕ → R) (a n : ℕ) (l : List ℕ) :
    strictWord w (a::l) (n+1)=strictWord w (a::l) n+w n^a * strictWord w l n := by
  simp only [strictWord,Finset.sum_range_succ]

theorem strictTwo {R : Type*} [CommRing R] (w : ℕ → R) (a b n : ℕ) :
    strictWord w [a] n*strictWord w [b] n =
    strictWord w [a,b] n + strictWord w [b,a] n + strictWord w [a+b] n := by
  induction n with
  | zero => simp [strictWord]
  | succ n ih =>
    simp only [strictStep,show strictWord w [] n=(1:R) from rfl,mul_one,pow_add]
    linear_combination ih

theorem strictThree {R : Type*} [CommRing R] (w : ℕ → R) (a b c n : ℕ) :
    strictWord w [a] n * strictWord w [b,c] n =
      strictWord w [a,b,c] n + strictWord w [b,a,c] n + strictWord w [b,c,a] n +
      strictWord w [a+b,c] n + strictWord w [b,a+c] n := by
  induction n with
  | zero => simp [strictWord]
  | succ n ih =>
    simp only [strictStep,show strictWord w [] n=(1:R) from rfl,mul_one,pow_add]
    linear_combination ih + (w n ^ b)* strictTwo w a c n

theorem strictFour {R : Type*} [CommRing R] (w : ℕ → R) (a b c d n : ℕ) :
    strictWord w [a] n * strictWord w [b,c,d] n =
      strictWord w [a,b,c,d] n + strictWord w [b,a,c,d] n + strictWord w [b,c,a,d] n +
      strictWord w [b,c,d,a] n + strictWord w [a+b,c,d] n + strictWord w [b,a+c,d] n +
      strictWord w [b,c,a+d] n := by
  induction n with
  | zero => simp [strictWord]
  | succ n ih =>
    simp only [strictStep,show strictWord w [] n=(1:R) from rfl,mul_one,pow_add]
    linear_combination ih + (w n ^ b)* strictThree w a c d n
end BalaCubic
end

-- H2UnitPrefix
section
namespace BalaTower
open BalaCubic
variable {S A : Type*} [CommRing S] [Ring A] [Algebra S A]

def fourJet (z:S) (a b c d:A) : A := 1 + z • a + z^2 • b + z^3 • c + z^4 • d

theorem fourJet_mul (z:S) (hz : z^5=0) (a b c d e f g h:A) :
    fourJet z a b c d * fourJet z e f g h =
    fourJet z (a+e) (b+a*e+f) (c+b*e+a*f+g) (d+c*e+b*f+a*g+h) := by
  have hp (k:ℕ) (hk:5 ≤ k) : z^k=0 := pow_eq_zero_of_le hk hz
  simp only [fourJet,add_mul,mul_add,one_mul,mul_one,Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm,smul_smul,smul_add]
  match_scalars <;> ring_nf <;> simp [hz,hp 6 (by decide),hp 7 (by decide),hp 8 (by decide)]

def coeffOne (w:ℕ→S) (a:A) (J:ℕ) : A :=
    strictWord w [1] J • a

def coeffTwo (w:ℕ→S) (a b:A) (J:ℕ) : A :=
    strictWord w [2] J • b +
    strictWord w [1,1] J • (a*a)

def coeffThree (w:ℕ→S) (a b c:A) (J:ℕ) : A :=
    strictWord w [3] J • c +
    strictWord w [2,1] J • (a*b) +
    strictWord w [1,2] J • (b*a) +
    strictWord w [1,1,1] J • ((a*a)*a)

def coeffFour (w:ℕ→S) (a b c d:A) (J:ℕ) : A :=
    strictWord w [4] J • d +
    strictWord w [3,1] J • (a*c) +
    strictWord w [1,3] J • (c*a) +
    strictWord w [2,2] J • (b*b) +
    strictWord w [2,1,1] J • ((a*a)*b) +
    strictWord w [1,2,1] J • ((a*b)*a) +
    strictWord w [1,1,2] J • ((b*a)*a) +
    strictWord w [1,1,1,1] J • (((a*a)*a)*a)

/-- Increasing indices appear from left to right. -/
theorem orderedFour (z:S) (hz : z^5=0) (w:ℕ→S) (a b c d:A) (J:ℕ) :
    ((List.range J).map (fun i => fourJet (z*w i) a b c d)).prod =
    fourJet z (coeffOne w a J) (coeffTwo w a b J) (coeffThree w a b c J)
      (coeffFour w a b c d J) := by
  induction J with
  | zero => simp [fourJet,coeffOne,coeffTwo,coeffThree,coeffFour,strictWord]
  | succ J ih =>
    rw [List.range_succ,List.map_append,List.prod_append,ih]
    simp only [List.map_singleton,List.prod_singleton]
    have hh : fourJet (z*w J) a b c d =
        fourJet z (w J • a) ((w J)^2 • b) ((w J)^3 • c) ((w J)^4 • d) := by
      simp only [fourJet,smul_smul,mul_pow]
    rw [hh,fourJet_mul z hz]
    have wn (j:ℕ) : strictWord w [] j=1 := rfl
    congr 1 <;>
      simp only [coeffOne,coeffTwo,coeffThree,coeffFour,strictStep,wn,
        mul_one,pow_one,add_smul,smul_smul,add_mul,Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc,mul_assoc] <;> match_scalars <;> ring

end BalaTower
end

-- H2PartCubicJet
section
namespace BalaCubic
open Matrix
variable {R : Type*} [CommRing R]

def linearJet (e : R) := e • (cubicB R)ᵀ

def squareJet (e : R) := e^2 • ((cubicA R)*(cubicB R))ᵀ

def cubeJet (e : R) := e^3 • ((cubicA R)^2*(cubicB R))ᵀ

def fourthJet (e : R) := e^4 • ((cubicA R)^3*(cubicB R))ᵀ

theorem transpose_cubic_jet (e x : R) :
    (cubicD (e*x))ᵀ=BalaTower.fourJet x (linearJet e) (squareJet e) (cubeJet e) (fourthJet e) := by
  unfold cubicD BalaTower.fourJet linearJet squareJet cubeJet fourthJet
  simp only [add_mul,Algebra.smul_mul_assoc,one_mul,Matrix.transpose_add,
    Matrix.transpose_smul,Matrix.transpose_one,smul_add,smul_smul,mul_pow]
  module

theorem normalized_cubic_jet (e h : R) (he : e^2=1) (hh : 2*h=1) :
    let a := linearJet e
    let b := squareJet e
    let C := a*b-b*a
    b-h • (a*a)-h • a+(3*h) • C=(-h) • (cubicL e)ᵀ := by
  dsimp only
  have hee : e*e=1 := by simpa only [pow_two] using he
  unfold linearJet squareJet cubicL
  simp only [he,one_smul,Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul,
    Matrix.transpose_mul, pow_two,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,
    hee,one_smul,smul_add,smul_sub]
  match_scalars <;> first | exact (mul_comm h 2 ▸ hh.symm) | (linear_combination -hh) | ring
end BalaCubic
end

-- H2PartSplit
section
namespace BalaTower
namespace Split
variable {ι G : Type*} [Group G]

/-- Each matched index is paired with the product of all earlier unmatched factors. -/
def prefixes (m : ι → Bool) (D : ι → G) (f : G) : List ι → List (ι × G)
  | [] => []
  | i::xs => if m i then (i,f)::prefixes m D f xs else prefixes m D (f*D i) xs

def matched (m : ι → Bool) (D : ι → G) (xs : List ι) : G := ((xs.filter m).map D).prod

def unmatched (m : ι → Bool) (D : ι → G) (xs : List ι) : G :=
  ((xs.filter (fun i => !(m i))).map D).prod

theorem indices (m : ι → Bool) (D : ι → G) (f : G) (xs : List ι) :
    (prefixes m D f xs).map Prod.fst = xs.filter m := by
  induction xs generalizing f with
  | nil => rfl
  | cons i xs ih => cases hm : m i <;> simp [prefixes,hm,ih]

theorem factorization (m : ι → Bool) (D : ι → G) (f : G) (xs : List ι) :
    ((prefixes m D f xs).map (fun ij => ij.2*D ij.1*ij.2⁻¹)).prod * (f*unmatched m D xs) =
      f*(xs.map D).prod := by
  induction xs generalizing f with
  | nil => simp [prefixes,unmatched]
  | cons i xs ih =>
    cases hm : m i
    · simpa [prefixes,unmatched,hm,mul_assoc] using ih (f*D i)
    · simp only [prefixes,hm,if_true,List.map_cons,List.prod_cons]
      have eq : unmatched m D (i::xs)=unmatched m D xs := by simp [unmatched,hm]
      rw [eq,mul_assoc,ih]
      simp [mul_assoc]

/-- The prefix attached to a marked index uses only the preceding unmarked factors. -/
theorem append (m : ι → Bool) (D : ι → G) (f : G) (xs ys : List ι) :
    prefixes m D f (xs++ys) = prefixes m D f xs ++ prefixes m D (f*unmatched m D xs) ys := by
  induction xs generalizing f with
  | nil => simp [prefixes,unmatched]
  | cons i xs ih =>
    cases hm : m i <;> simp [prefixes,unmatched,hm,ih,mul_assoc]
end Split
end BalaTower
end

-- H2PartIndices
section
namespace BalaTower

def multipleIndex (p k : ℕ) : ℕ := p*(k+1)-1

theorem multipleIndex_succ (p : ℕ) (hp : 0 < p) (k : ℕ) :
    multipleIndex p k+1=p*(k+1) := by
  exact Nat.sub_add_cancel (Nat.mul_pos hp (Nat.succ_pos k))

theorem matched_indices (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (List.range (p*q-1)).filter (fun i => decide (p ∣ i+1)) =
    (List.range (q-1)).map (multipleIndex p) := by
  apply List.Pairwise.eq_of_mem_iff (r:=fun x y : ℕ => x < y)
  · exact List.pairwise_lt_range.sublist List.filter_sublist
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun {a b} ab => by
      have hh : p*(a+1) < p*(b+1) := Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ ab) hp
      have ha := multipleIndex_succ p hp a
      have hb := multipleIndex_succ p hp b
      omega
  · intro i
    simp only [List.mem_filter,List.mem_range,decide_eq_true_eq,List.mem_map]
    constructor
    · rintro ⟨hi,j,hj⟩
      have hprod := Nat.mul_pos hp hq
      have hj0 : 0 < j := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hj
      have hjlt : j < q := (Nat.mul_lt_mul_left hp).mp (by omega)
      refine ⟨j-1,by omega,?_⟩
      dsimp [multipleIndex]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j),←hj]
      omega
    · rintro ⟨k,hk,rfl⟩
      have h := Nat.mul_lt_mul_of_pos_left (show k+1 < q by omega) hp
      have hkpos := multipleIndex_succ p hp k
      exact ⟨by omega,by rw [hkpos]; exact ⟨k+1,rfl⟩⟩
end BalaTower
end

-- H2PartPrefixIndices
section
namespace BalaTower
namespace Split
variable {G : Type*} [Group G]

theorem range_prefixes (m : ℕ → Bool) (D : ℕ → G) (f : G) (n : ℕ) :
    prefixes m D f (List.range n) = ((List.range n).filter m).map
      (fun k => (k,f*unmatched m D (List.range k))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,append,ih,List.filter_append,List.map_append]
    cases h : m n <;> simp [prefixes,h]

theorem exactPrimeSplit (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (D : ℕ → G) :
    let m := fun k : ℕ => decide (p∣k+1)
    let F := fun k => unmatched m D (List.range k)
    ((List.range (q-1)).map (fun j =>
      F (multipleIndex p j)*D (multipleIndex p j)*(F (multipleIndex p j))⁻¹)).prod *
      F (p*q-1) = ((List.range (p*q-1)).map D).prod := by
  dsimp only
  have h := factorization (fun k => decide (p ∣ k+1)) D 1 (List.range (p*q-1))
  rw [range_prefixes,matched_indices p q hp hq] at h
  simpa [List.map_map,Function.comp_def] using h
end Split
end BalaTower
end

-- H2PartPerturb
section
namespace BalaTower
namespace Perturb
variable {S A : Type*} [CommRing S] [Ring A] [Algebra S A]

def conjugate (g : Aˣ) (a : A) : A := (g:A)*a*(g⁻¹:Aˣ)

theorem conjugate_mul_unit (g : Aˣ) (a : A) : conjugate g a*(g:A)=(g:A)*a := by
  simp only [conjugate,mul_assoc,Units.inv_mul,mul_one]

def prefixErrors : List (Aˣ × A) → A
  | [] => 0
  | (g,e)::xs => e+conjugate g (prefixErrors xs)

def base (xs : List (Aˣ × A)) : A := (xs.map (fun x => (x.1:A))).prod

def near (t : S) (xs : List (Aˣ × A)) : A :=
  (xs.map (fun x => ((1:A)+t • x.2)*(x.1:A))).prod

theorem nilError (t : S) (h : t*t=0) (a b : A) : (t • a)*(t • b)=0 := by
  simp only [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,h,zero_smul]

theorem transport (t : S) (ht : t*t=0) (xs : List (Aˣ × A)) :
    near t xs=((1:A)+t • prefixErrors xs)*base xs := by
  induction xs with
  | nil => simp [near,base,prefixErrors]
  | cons x xs ih =>
    obtain ⟨g,e⟩ := x
    have hcon : (g:A)*(1+t • prefixErrors xs)=(1+t • conjugate g (prefixErrors xs))*(g:A) := by
      simp only [mul_add,add_mul,mul_one,one_mul,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,
        conjugate_mul_unit]
    have hprod (a b : A) : (1+t • a)*(1+t • b)=1+t • (a+b) := by
      simp only [mul_add,add_mul,mul_one,one_mul,smul_add,nilError t ht,add_zero]
      abel
    simp only [near,List.map_cons,List.prod_cons] at ih ⊢
    change ((1+t • e)*(g:A))*_ = (1+t • (e+conjugate g (prefixErrors xs)))*((g:A)*base xs)
    rw [ih,← mul_assoc, mul_assoc (1+t • e),hcon,←mul_assoc (1+t • e),hprod,mul_assoc]

/-- To the target precision, both the terminal unmatched correction and all
prefix-conjugated matched corrections add, whenever the base is 1 modulo s. -/
theorem total (t s : S) (ht : t*t=0) (hs : t*s=0) (xs : List (Aˣ × A))
    (b f : A) (hb : base xs=1+s • b) :
    near t xs*(1+t • f)-base xs=t • (prefixErrors xs+f) := by
  have hst : s*t=0 := (mul_comm s t).trans hs
  have kill (a c : A) : (t • a)*(s • c)=0 := by
    simp only [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,hs,hst,zero_smul]
  have kill' (a c : A) : (s • a)*(t • c)=0 := by
    simp only [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,hs,hst,zero_smul]
  rw [transport t ht,hb]
  simp only [mul_add,add_mul,one_mul,mul_one,kill,kill',nilError t ht,smul_add,add_zero]
  abel
end Perturb
end BalaTower
end

-- H2PartMixedDefect
section
namespace BalaTower
variable {S A : Type*} [CommRing S] [Ring A] [Algebra S A]

def unitPrefix (p : ℕ) (D : ℕ → Aˣ) (k : ℕ) : Aˣ :=
  Split.unmatched (fun i => decide (p ∣ i+1)) D (List.range k)

theorem exactMixedDefect (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (D : ℕ → Aˣ)
    (t s : S) (ht : t*t=0) (hs : t*s=0) (e : ℕ → A) (b f : A)
    (hf : (unitPrefix p D (p*q-1):A)-1=t • f)
    (hb : ((List.range (q-1)).map (fun j => (D (multipleIndex p j):A))).prod=1+s • b)
    (he : ∀ j < q-1, let k := multipleIndex p j
      (unitPrefix p D k:A)*D k*(↑(unitPrefix p D k)⁻¹:A)*(↑(D k)⁻¹:A)-1=t • e j) :
    ((List.range (p*q-1)).map (fun i => (D i:A))).prod-
      ((List.range (q-1)).map (fun j => (D (multipleIndex p j):A))).prod=
      t • (Perturb.prefixErrors ((List.range (q-1)).map (fun j => (D (multipleIndex p j),e j)))+f) := by
  let M := multipleIndex p
  let F := unitPrefix p D
  let xs := (List.range (q-1)).map (fun j => (D (M j),e j))
  have h1 : (F (p*q-1):A)=1+t • f := by dsimp [F]; rw [sub_eq_iff_eq_add] at hf; simpa [add_comm] using hf
  have he' (j : ℕ) (hj : j < q-1) : (F (M j):A)*D (M j)*(↑(F (M j))⁻¹:A)=
      (1+t • e j)*(D (M j):A) := by
    let g := D (M j)
    let h := F (M j)
    change (h:A)*g*(↑h⁻¹:A)=(1+t • e j)*(g:A)
    have hc : (h:A)*g*(↑h⁻¹:A)*(↑g⁻¹:A)=1+t • e j := by
      have h0 := he j hj
      rw [sub_eq_iff_eq_add] at h0
      simpa only [add_comm] using h0
    have hc' := congrArg (fun a : A => a*(g:A)) hc
    simpa only [mul_assoc,Units.inv_mul,mul_one] using hc'
  have hfactor := congrArg (Units.val : Aˣ → A) (Split.exactPrimeSplit p q hp hq D)
  dsimp only at hfactor
  change ((Units.coeHom A) _)*((F (p*q-1)):A)=(Units.coeHom A) _ at hfactor
  simp only [map_list_prod,List.map_map,Function.comp_def,Units.coeHom_apply,Units.val_mul] at hfactor
  have hnear : Perturb.near t xs = ((List.range (q-1)).map
      (fun j => (F (M j):A)*D (M j)*(↑(F (M j))⁻¹:A))).prod := by
    simp only [xs,Perturb.near,List.map_map,Function.comp_def]
    congr 1
    exact List.map_congr_left (fun j hj => (he' j (List.mem_range.mp hj)).symm)
  have hbase : Perturb.base xs=((List.range (q-1)).map (fun j => (D (M j):A))).prod := by
    simp [Perturb.base,xs,List.map_map,Function.comp_def]
  rw [←hfactor]
  change ((List.range (q-1)).map (fun j => (F (M j):A)*(D (M j):A)*(↑(F (M j))⁻¹:A))).prod *
    (F (p*q-1):A) - ((List.range (q-1)).map (fun j => (D (M j):A))).prod = t • (Perturb.prefixErrors xs+f)
  rw [←hnear,h1,←hbase]
  exact Perturb.total t s ht hs xs b f (hbase.trans hb)
end BalaTower
end

-- H2PartMasked
section
namespace BalaTower

theorem product_filter_map {I G : Type*} [Monoid G] (m : I → Bool) (F : I → G) (xs : List I) :
    ((xs.filter m).map F).prod=(xs.map (fun i => if m i then F i else 1)).prod := by
  induction xs with
  | nil => rfl
  | cons i xs ih => cases h : m i <;> simp [h,ih]

/-- With the value at zero chosen as one, multiplying on 0..k gives
exactly the original filtered positive-index product in the original order. -/
theorem product_positive_mask {G : Type*} [Monoid G] (p k : ℕ) (D J : ℕ → G)
    (h0 : J 0 = 1) (hyes : ∀ i < k, p ∣ i+1 → J (i+1)=1)
    (hno : ∀ i < k, ¬p ∣ i+1 → J (i+1)=D i) :
    (((List.range k).filter (fun i => !(decide (p ∣ i+1)))).map D).prod=
      ((List.range (k+1)).map J).prod := by
  rw [product_filter_map,List.range_succ_eq_map]
  simp only [List.map_cons,List.prod_cons,h0,one_mul,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hlt := List.mem_range.mp hi
  by_cases h : p ∣ i+1
  · simp [h,Function.comp_def,hyes i hlt h]
  · simp [h,Function.comp_def,hno i hlt h]
end BalaTower
end

-- H2PartComplete
section
namespace BalaTower

theorem unitMomentZero {S : Type*} [CommRing S] [Fintype Sˣ] (a : Sˣ) (e : ℕ)
    (h : IsUnit ((a:S)^e-1)) :
    (∑ u : Sˣ, ((↑(u⁻¹) : S)^e))=0 := by
  classical
  let s := ∑ u : Sˣ, (u:S)^e
  have hs : (a:S)^e*s=s := by
    dsimp [s]
    rw [Finset.mul_sum]
    have hperm := Equiv.sum_comp (Equiv.mulLeft a) (fun u : Sˣ => (u:S)^e)
    change (∑ u : Sˣ, (↑(a*u):S)^e)=_ at hperm
    simpa only [Units.val_mul,mul_pow] using hperm
  have hzero : s=0 := by
    apply h.mul_left_cancel
    rw [mul_zero]
    linear_combination hs
  calc
    _ = s := Equiv.sum_comp (Equiv.inv Sˣ) (fun u : Sˣ => (u:S)^e)
    _ = _ := hzero

/-- All complete inverse square and inverse fourth power sums vanish
modulo the full prime-power block length. -/
theorem completeTwoFour (p r : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (hr : 0 < r) :
    (∑ u : (ZMod (p^r))ˣ, (↑(u⁻¹):ZMod (p^r))^2)=0 ∧
    (∑ u : (ZMod (p^r))ˣ, (↑(u⁻¹):ZMod (p^r))^4)=0 := by
  have p2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have p3 : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have p5 : ¬ p ∣ 5 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have p15 : ¬ p ∣ 15 := by simpa only [show 15=3*5 by decide,hp.dvd_mul,not_or] using And.intro p3 p5
  have unitOf (a : ℕ) (h : ¬ p ∣ a) : IsUnit ((a:ℕ):ZMod (p^r)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mpr h
  let u := (unitOf 2 p2).unit
  have hu : (u : ZMod (p^r))=2 := by simpa [u] using (unitOf 2 p2).unit_spec
  constructor
  · apply unitMomentZero u
    rw [hu]
    convert unitOf 3 p3 using 1 <;> norm_num
  · apply unitMomentZero u
    rw [hu]
    convert unitOf 15 p15 using 1 <;> norm_num

theorem sumOverRepresentatives (p r : ℕ) [NeZero p] (hp : p.Prime) (hr : 0 < r) (e : ℕ) :
    ∑ i ∈ (Finset.range (p^r)).filter (fun t => ¬ p ∣ t), ((i:ZMod (p^r))⁻¹)^e =
    ∑ u : (ZMod (p^r))ˣ, (↑(u⁻¹):ZMod (p^r))^e := by
  classical
  let s := (Finset.range (p^r)).filter (fun t => ¬ p ∣ t)
  have ok (i : ℕ) (h : i ∈ s) : IsUnit (i:ZMod (p^r)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mpr (Finset.mem_filter.mp h).2
  apply Finset.sum_bij' (fun i hi => (ok i hi).unit)
    (fun u _ => (u:ZMod (p^r)).val)
  case hi => simp
  case hj =>
    intro u _
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_range.mpr (ZMod.val_lt (u:ZMod (p^r)))
    · apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mp
      rw [ZMod.natCast_zmod_val]
      exact u.isUnit
  case left_neg =>
    intro i hi
    rw [(ok i hi).unit_spec,ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)]
  case right_neg =>
    intro u _
    apply Units.ext
    rw [IsUnit.unit_spec,ZMod.natCast_zmod_val]
  case h =>
    intro i hi
    rw [←ZMod.inv_coe_unit,(ok i hi).unit_spec]

theorem completeSquareBlock (p r : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (hr : 0 < r) :
    ∑ i ∈ (Finset.range (p^r)).filter (fun t => ¬ p ∣ t), ((i:ZMod (p^r))⁻¹)^2=0 :=
  (sumOverRepresentatives p r hp hr 2).trans (completeTwoFour p r hp h7 hr).1

theorem completeFourthBlock (p r : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (hr : 0 < r) :
    ∑ i ∈ (Finset.range (p^r)).filter (fun t => ¬ p ∣ t), ((i:ZMod (p^r))⁻¹)^4=0 :=
  (sumOverRepresentatives p r hp hr 4).trans (completeTwoFour p r hp h7 hr).2

theorem completeOddBlock (p r : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (hr : 0 < r)
    (s : ℕ) (hs : Odd s) :
    ∑ i ∈ (Finset.range (p^r)).filter (fun t => ¬ p ∣ t), ((i:ZMod (p^r))⁻¹)^s=0 := by
  rw [sumOverRepresentatives p r hp hr]
  apply unitMomentZero (-1)
  change IsUnit ((-1:ZMod (p^r))^s-1)
  rw [hs.neg_one_pow]
  have h2 := (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr (a:=2)).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (show 2 < p by omega))
  convert h2.neg using 1 <;> norm_num

theorem shiftBlock (p r a e : ℕ) [NeZero p] (hr : 0 < r) :
    ∑ i ∈ (Finset.range (p^r)).filter (fun i => ¬ p ∣ a*p^r+i),
      (((a*p^r+i:ℕ):ZMod (p^r))⁻¹)^e =
    ∑ i ∈ (Finset.range (p^r)).filter (fun i => ¬ p ∣ i), ((i:ZMod (p^r))⁻¹)^e := by
  have hpow : p ∣ p^r := dvd_pow_self p (Nat.ne_of_gt hr)
  have hmul : p ∣ a*p^r := dvd_mul_of_dvd_right hpow a
  simp only [Nat.dvd_add_right hmul, Nat.cast_add, Nat.cast_mul,←Nat.cast_pow, ZMod.natCast_self,
    mul_zero,zero_add]

end BalaTower
end

-- H2PartReflect
section
namespace BalaTower

def indices (p N : ℕ) := (Finset.range N).filter (fun i => ¬p ∣ i)

theorem mirrorSum {A : Type*} [AddCommMonoid A] (p N : ℕ) (hpN : p ∣ N) (f : ℕ → A) :
    ∑ i ∈ indices p N, f (N-i) = ∑ i ∈ indices p N, f i := by
  have closed (i : ℕ) (hi : i ∈ indices p N) : N-i ∈ indices p N := by
    obtain ⟨hlt,hnd⟩ := Finset.mem_filter.mp hi
    have hn := Finset.mem_range.mp hlt
    have hpos : i>0 := Nat.pos_of_ne_zero (fun hz => hnd (hz ▸ dvd_zero p))
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    intro hd
    apply hnd
    convert Nat.dvd_sub hpN hd using 1
    omega
  apply Finset.sum_bij' (fun i _ => N-i) (fun i _ => N-i)
  case hi => exact closed
  case hj => exact closed
  case left_neg =>
    intro i hi
    have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    omega
  case right_neg =>
    intro i hi
    have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    omega
  case h => simp

/-- Reflection of the first inverse moment when the block length is
square-zero in the coefficient ring. -/
theorem mirrorInverse {A : Type*} [CommRing A] (n : A) (hn : n^2=0) (x y : Aˣ)
    (hm : (x:A)+(y:A)=n) : (↑(y⁻¹):A) + (↑(x⁻¹):A) = -n*(↑(x⁻¹):A)^2 := by
  apply (x*y).isUnit.mul_left_cancel
  rw [Units.val_mul,mul_add]
  obtain ⟨X,Xi,hx,_⟩ := x
  obtain ⟨Y,Yi,hy,_⟩ := y
  change X+Y=n at hm
  change X*Y*Yi+X*Y*Xi = X*Y*(-n*Xi^2)
  have h : (X+Y)^2=0 := hm ▸ hn
  calc
    X*Y*Yi+X*Y*Xi=X+Y := by linear_combination X*hy+Y*hx
    _ = X*Y*(-n*Xi^2) := by
      rw [←hm]
      linear_combination Xi*h - (X+Y)*(1-Y*Xi)*hx

theorem times_modulus_of_cast_zero (n : ℕ) [NeZero n] (u : ZMod (n^2))
    (hu : ZMod.castHom (dvd_pow_self n (by decide : 2 ≠ 0)) (ZMod n) u=0) :
    (n:ZMod (n^2))*u=0 := by
  rw [←ZMod.natCast_zmod_val u] at hu ⊢
  rw [map_natCast,ZMod.natCast_eq_zero_iff] at hu
  obtain ⟨b,hb⟩ := hu
  rw [hb,←Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact ⟨b,by ring⟩

end BalaTower
end

-- H2PartLift
section
namespace BalaTower

theorem blocksSum (p r k e : ℕ) [NeZero p] (hr : 0 < r) :
  (∑ i ∈ indices p (k*p^r), ((i:ZMod (p^r))⁻¹)^e) =
    k • (∑ i ∈ indices p (p^r), ((i:ZMod (p^r))⁻¹)^e) := by
  induction k with
  | zero => simp [indices]
  | succ k ih =>
    have cut := shiftBlock p r k e hr
    simp only [Finset.sum_filter] at cut
    simp only [indices,Finset.sum_filter] at ih ⊢
    rw [Nat.succ_mul,Finset.sum_range_add,ih,cut,add_nsmul,one_nsmul]

noncomputable def inverseMoment (m p J e : ℕ) : ZMod m :=
    ∑ i ∈ indices p J, ((i:ZMod m)⁻¹)^e

theorem projectInv {m n : ℕ} (h : n ∣ m) (a : ZMod m) (ha : IsUnit a) :
   ZMod.castHom h (ZMod n) a⁻¹ = (ZMod.castHom h (ZMod n) a)⁻¹ := by
  obtain ⟨u,rfl⟩ := ha
  rw [ZMod.inv_coe_unit]
  let f := ZMod.castHom h (ZMod n)
  let w := Units.map f.toMonoidHom u
  change (↑(w⁻¹) : ZMod n) = (↑w : ZMod n)⁻¹
  rw [ZMod.inv_coe_unit]

theorem projectMoment (p r J e : ℕ) (hp : p.Prime) (hr : 0 < r) :
    let n := p^r
    ZMod.castHom (dvd_pow_self n (by decide : 2≠0)) (ZMod n)
      (inverseMoment (n^2) p J e) = inverseMoment n p J e := by
  dsimp only
  unfold inverseMoment
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hunit : IsUnit (i:ZMod ((p^r)^2)) := by
    rw [←pow_mul]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr (Finset.mem_filter.mp hi).2
  rw [map_pow,projectInv _ _ hunit,map_natCast]

theorem reflectOneThree {A : Type*} [CommRing A] (n : A) (hn : n^2=0) (x y : Aˣ)
    (hm : (x:A)+(y:A)=n) (e : ℕ) (he : e=1 ∨ e=3) :
    (↑(y⁻¹):A)^e + (↑(x⁻¹):A)^e = -(e:A)*n*(↑(x⁻¹):A)^(e+1) := by
  have h := mirrorInverse n hn x y hm
  rcases he with rfl|rfl
  · simpa using h
  · have hy : (↑(y⁻¹):A) = -n*(↑(x⁻¹):A)^2 - (↑(x⁻¹):A) := by linear_combination h
    rw [hy]
    have hn3 : n^3=0 := by rw [pow_succ n 2,hn,zero_mul]
    push_cast; ring_nf; simp [hn,hn3]

theorem strongOdd (p r k e : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p)
    (hr : 0 < r) (he : e=1 ∨ e=3) :
    inverseMoment ((p^r)^2) p (k*p^r) e = 0 := by
  let n := p^r
  let J := k*n
  let R := ZMod (n^2)
  have hpn : p ∣ n := dvd_pow_self p (by omega : r≠0)
  have hpJ : p ∣ J := dvd_mul_of_dvd_right hpn _
  have nil : (J:R)^2=0 := by
    change (((k*n:ℕ):ZMod (n^2)))^2=0
    rw [←Nat.cast_pow,mul_pow,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have unitAt (i : ℕ) (h : ¬p ∣ i) : IsUnit (i:R) := by
    change IsUnit (i:ZMod ((p^r)^2))
    rw [←pow_mul]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr h
  have ref (i : ℕ) (hi : i∈indices p J) :
      (((J-i:ℕ):R)⁻¹)^e+((i:R)⁻¹)^e= -(e:R)*(J:R)*((i:R)⁻¹)^(e+1) := by
    obtain ⟨hi1,hi2⟩ := Finset.mem_filter.mp hi
    have hlt := Finset.mem_range.mp hi1
    have hnd : ¬p ∣ J-i := by
      intro h
      apply hi2
      convert Nat.dvd_sub hpJ h using 1
      omega
    let u := (unitAt i hi2).unit
    let v := (unitAt (J-i) hnd).unit
    have hu : (u:R)=i := (unitAt i hi2).unit_spec
    have hv : (v:R)=J-i := by rw [←Nat.cast_sub hlt.le]; exact (unitAt (J-i) hnd).unit_spec
    have hv' : (v:R)=((J-i:ℕ):R) := (unitAt (J-i) hnd).unit_spec
    have hsum : (u:R)+(v:R)=(J:R) := by rw [hu,hv]; ring
    have eqn := reflectOneThree (J:R) nil u v hsum e he
    have hui : (↑(u⁻¹):R)=(i:R)⁻¹ := by rw [←hu]; exact (ZMod.inv_coe_unit (n:=n^2) u).symm
    have hvi : (↑(v⁻¹):R)=((J-i:ℕ):R)⁻¹ := by rw [←hv']; exact (ZMod.inv_coe_unit (n:=n^2) v).symm
    simpa only [hui,hvi] using eqn
  have hpair : 2*inverseMoment (n^2) p J e =
    -(e:R)*(J:R)*inverseMoment (n^2) p J (e+1) := by
    unfold inverseMoment
    rw [two_mul]
    conv_lhs => lhs; rw [←mirrorSum p J hpJ (fun i => ((i:R)⁻¹)^e)]
    rw [←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact ref i hi
  have hlow : inverseMoment n p J (e+1)=0 := by
    unfold inverseMoment
    rw [blocksSum p r k _ hr]
    rcases he with rfl|rfl
    · rw [show (∑ i∈indices p n,((i:ZMod n)⁻¹)^(1+1))=0 from completeSquareBlock p r hp h7 hr,nsmul_zero]
    · rw [show (∑ i∈indices p n,((i:ZMod n)⁻¹)^(3+1))=0 from completeFourthBlock p r hp h7 hr,nsmul_zero]
  have hhigh := times_modulus_of_cast_zero n (inverseMoment (n^2) p J (e+1))
    ((projectMoment p r J (e+1) hp hr).trans hlow)
  have hJ : (J:R)=(k:R)*(n:R) := Nat.cast_mul k n
  have htwo := unitAt 2 (Nat.not_dvd_of_pos_of_lt (by decide) (show 2 < p by omega))
  apply htwo.mul_left_cancel
  change 2*inverseMoment (n^2) p J e=(2:R)*0
  rw [hpair,hJ]
  linear_combination (-(e:R)*(k:R))*hhigh

end BalaTower
end

-- H2PartPrecision
section
namespace BalaTower

theorem timesFactor_of_cast_zero (d m : ℕ) [NeZero (d*m)] (a : ZMod (d*m))
    (ha : ZMod.castHom (dvd_mul_right d m) (ZMod d) a=0) :
    (m:ZMod (d*m))*a=0 := by
  rw [←ZMod.natCast_zmod_val a] at ha ⊢
  rw [map_natCast,ZMod.natCast_eq_zero_iff] at ha
  obtain ⟨k,hk⟩ := ha
  rw [hk,←Nat.cast_mul,ZMod.natCast_eq_zero_iff]
  exact ⟨k,by ring⟩

theorem times_cofactor (M d m : ℕ) [NeZero M] (hd : d ∣ M) (hM : M=d*m)
    (a : ZMod M) (ha : ZMod.castHom hd (ZMod d) a=0) : (m:ZMod M)*a=0 := by
  subst M
  exact timesFactor_of_cast_zero d m a ha
end BalaTower
end

-- H2PartTranslate
section
namespace BalaTower

def shiftedUnit {S : Type*} [CommRing S] (u : Sˣ) (e : S) (he : e^3=0) : Sˣ :=
  u * ⟨1+e, 1-e+e^2, by linear_combination he, by linear_combination he⟩

theorem shiftedUnit_val {S : Type*} [CommRing S] (u : Sˣ) (e : S) (he : e^3=0) :
    ((shiftedUnit u e he : Sˣ) : S) = (u:S)*(1+e) := rfl

theorem shiftedUnit_inv {S : Type*} [CommRing S] (u : Sˣ) (e : S) (he : e^3=0) :
    (((shiftedUnit u e he)⁻¹:Sˣ):S) = (↑(u⁻¹):S)*(1-e+e^2) := by
  change (1-e+e^2)*_ = _
  rw [mul_comm]
  rfl

theorem shiftedUnit_inv_sq {S : Type*} [CommRing S] (u : Sˣ) (e : S) (he : e^3=0) :
    (((shiftedUnit u e he)⁻¹:Sˣ):S)^2 = (↑(u⁻¹):S)^2*(1-2*e+3*e^2) := by
  rw [shiftedUnit_inv, mul_pow]
  congr 1
  linear_combination (e-2)*he

theorem shiftedPair12 {S : Type*} [CommRing S] (u v : Sˣ) (d : S) (hd : d^3=0) :
    let a : S := ↑(u⁻¹)
    let b : S := ↑(v⁻¹)
    let u' := shiftedUnit u (d*a) (by rw [mul_pow,hd,zero_mul])
    let v' := shiftedUnit v (d*b) (by rw [mul_pow,hd,zero_mul])
    (↑(u'⁻¹):S) * (↑(v'⁻¹):S)^2 =
       a*b^2-d*(a^2*b^2+2*a*b^3)+d^2*(a^3*b^2+2*a^2*b^3+3*a*b^4) := by
  dsimp only
  rw [shiftedUnit_inv,shiftedUnit_inv_sq]
  have hd4 : d^4=0 := by rw [show (4:ℕ)=3+1 by decide,pow_add,hd,zero_mul]
  ring_nf
  simp [hd,hd4]

end BalaTower
end

-- H2PartSquareScale
section
namespace BalaTower

theorem mapMoment {M d : ℕ} (hd : d ∣ M) (p J e : ℕ)
    (hu : ∀ i ∈ indices p J, IsUnit (i:ZMod M)) :
    ZMod.castHom hd (ZMod d) (inverseMoment M p J e) = inverseMoment d p J e := by
  unfold inverseMoment
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_pow,projectInv _ _ (hu i hi),map_natCast]

theorem squareShiftMoment (p r k : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (hr : 0 < r) :
    let n := p^r
    ∑ i ∈ indices p n, (((k*n+i:ℕ):ZMod (n^3))⁻¹)^2 = inverseMoment (n^3) p n 2 := by
  let n := p^r
  let R := ZMod (n^3)
  let a : R := ((k*n:ℕ):R)
  have ha : a=(k:R)*(n:R) := Nat.cast_mul k n
  have ha3 : a^3=0 := by
    change (((k*n:ℕ):ZMod (n^3)))^3=0
    rw [←Nat.cast_pow,mul_pow,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have hu (i : ℕ) (hi : i∈indices p n) : IsUnit (i:R) := by
    change IsUnit (i:ZMod ((p^r)^3))
    rw [←pow_mul]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr (Finset.mem_filter.mp hi).2
  have decomp (i : ℕ) (hi : i∈indices p n) :
      (((k*n+i:ℕ):R)⁻¹)^2=((i:R)⁻¹)^2-2*a*((i:R)⁻¹)^3+3*a^2*((i:R)⁻¹)^4 := by
    let u := (hu i hi).unit
    let v : R := ↑(u⁻¹)
    have ui : (u:R)=i := (hu i hi).unit_spec
    have vi : v=(i:R)⁻¹ := by rw [←ui]; exact (ZMod.inv_coe_unit (n:=n^3) u).symm
    have he : (a*v)^3=0 := by rw [mul_pow,ha3,zero_mul]
    let t := shiftedUnit u (a*v) he
    have ht : (t:R)=((k*n+i:ℕ):R) := by
      rw [Nat.cast_add]
      change (u:R)*(1+a*v)=a+(i:R)
      rw [←ui,mul_add,mul_one,add_comm]
      congr 1
      calc
        (u:R)*(a*v) = a*((u:R)*v) := by ring
        _=a := by rw [show (u:R)*v=1 from u.val_inv,mul_one]
    have ti : (↑(t⁻¹):R)=((k*n+i:ℕ):R)⁻¹ := by rw [←ht]; exact (ZMod.inv_coe_unit (n:=n^3) t).symm
    rw [←ti,←vi]
    change (↑((shiftedUnit u (a*v) he)⁻¹):R)^2=_
    rw [shiftedUnit_inv_sq]
    change v^2*(1-2*(a*v)+3*(a*v)^2)=_
    ring
  have hsum := Finset.sum_congr rfl decomp
  have h3 : (n:R)*inverseMoment (n^3) p n 3 = 0 := by
    have hd : n^2 ∣ n^3 := pow_dvd_pow _ (by decide)
    apply times_cofactor _ _ _ hd (pow_succ n 2) _
    rw [mapMoment hd p n 3 hu]
    simpa only [one_mul] using strongOdd p r 1 3 hp h7 hr (Or.inr rfl)
  have h4 : (n:R)^2*inverseMoment (n^3) p n 4 = 0 := by
    have hd : n ∣ n^3 := dvd_pow_self _ (by decide)
    change (n:ZMod (n^3))^2 * _ = _
    rw [←Nat.cast_pow]
    apply times_cofactor _ _ _ hd (by ring) _
    rw [mapMoment hd p n 4 hu]
    exact completeFourthBlock p r hp h7 hr
  dsimp only
  rw [hsum,Finset.sum_add_distrib, Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
  change inverseMoment (n^3) p n 2 - 2*a*inverseMoment (n^3) p n 3 +
    3*a^2*inverseMoment (n^3) p n 4 = _
  rw [ha]
  linear_combination -2*(k:R)*h3+3*(k:R)^2*h4

theorem squareBlockScale (p r k : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (hr : 0 < r) :
    inverseMoment ((p^r)^3) p (k*p^r) 2 = k • inverseMoment ((p^r)^3) p (p^r) 2 := by
  induction k with
  | zero => simp [inverseMoment,indices]
  | succ k ih =>
    have hmul : p ∣ k*p^r := dvd_mul_of_dvd_right (dvd_pow_self _ (show r≠0 by omega)) _
    have hs := squareShiftMoment p r k hp h7 hr
    dsimp only at hs
    simp only [inverseMoment,indices,Finset.sum_filter] at ih ⊢
    rw [Nat.succ_mul,Finset.sum_range_add,ih,add_nsmul,one_nsmul]
    simp only [Nat.dvd_add_right hmul]
    simp only [inverseMoment,indices,Finset.sum_filter] at hs
    rw [hs]

end BalaTower
end

-- H2PartSquareTower
section
namespace BalaTower

theorem projectPow (p e d J w : ℕ) (hp : p.Prime) (he : 0 < e) (hd : d ≤ e) :
    ZMod.castHom (pow_dvd_pow p hd) (ZMod (p^d)) (inverseMoment (p^e) p J w) =
    inverseMoment (p^d) p J w := by
  apply mapMoment
  intro i hi
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).mpr
  exact (Finset.mem_filter.mp hi).2

theorem squareBlockScaleAt (p r k d : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (hr : 0 < r)
    (hd : d ≤ r*3) :
    inverseMoment (p^d) p (k*p^r) 2 = (k:ZMod (p^d))*inverseMoment (p^d) p (p^r) 2 := by
  have h := squareBlockScale p r k hp h7 hr
  rw [←pow_mul] at h
  simp only [nsmul_eq_mul] at h
  have h' := congrArg (ZMod.castHom (pow_dvd_pow p hd) (ZMod (p^d))) h
  simp only [map_mul,map_natCast,projectPow p (r*3) d _ 2 hp (by omega) hd] at h'
  exact h'

theorem squareTower (p : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (s : ℕ) :
    inverseMoment (p^(s+5)) p (p^(s+2)) 2 =
      (p:ZMod (p^(s+5)))^s*inverseMoment (p^(s+5)) p (p^2) 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    let lo := p^(s+5)
    let hi := p^(s+6)
    let P := (p:ZMod hi)
    have hd : lo∣hi := pow_dvd_pow _ (show s+5 ≤ s+6 by omega)
    have hscale := squareBlockScaleAt p (s+2) p (s+6) hp h7 (by omega) (by omega)
    rw [←pow_succ' p (s+2)] at hscale
    have kill : P*(inverseMoment hi p (p^(s+2)) 2 - P^s*inverseMoment hi p (p^2) 2)=0 := by
      apply times_cofactor hi lo p hd (pow_succ p (s+5)) _
      rw [map_sub,map_mul,map_pow]
      change _ - (ZMod.castHom hd (ZMod lo) (p:ZMod hi))^s*_ = 0
      rw [map_natCast]
      rw [projectPow p (s+6) (s+5) _ 2 hp (by omega) (by omega),
          projectPow p (s+6) (s+5) _ 2 hp (by omega) (by omega)]
      exact sub_eq_zero.mpr ih
    change inverseMoment hi p (p^(s+3)) 2=P^(s+1)*inverseMoment hi p (p^2) 2
    rw [hscale]
    linear_combination kill

end BalaTower
end

-- H2PartDouble
section
namespace BalaTower

def pairSum {S : Type*} [CommRing S] (f g : ℕ → S) (N : ℕ) : S :=
   ∑ j ∈ Finset.range N, (∑ i ∈ Finset.range j, f i)*g j

theorem splitPair {S : Type*} [CommRing S] (f g : ℕ → S) (m n : ℕ) :
    pairSum f g (m+n)=pairSum f g m+pairSum (fun i => f (m+i)) (fun i => g (m+i)) n+
      (∑ i∈Finset.range m, f i)*(∑ j∈Finset.range n,g (m+j)) := by
  unfold pairSum
  rw [Finset.sum_range_add,add_assoc,Finset.mul_sum,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_range_add,add_mul,add_comm]

noncomputable def invTerm (M p e i : ℕ) : ZMod M :=
    if p ∣ i then 0 else ((i:ZMod M)⁻¹)^e

theorem singleAsSum (M p J e : ℕ) :
    (∑ i∈Finset.range J, invTerm M p e i)=inverseMoment M p J e := by
  unfold invTerm inverseMoment indices
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h:p∣i <;> simp [h]

noncomputable def order12 (M p J : ℕ) : ZMod M :=
    pairSum (invTerm M p 1) (invTerm M p 2) J

theorem pairPeriod (p r k : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (hr : 0 < r) :
    let n := p^r
    order12 n p (k*n) = (k:ZMod n)*order12 n p n := by
  let n := p^r
  change order12 n p (k*n) = (k:ZMod n)*order12 n p n
  induction k with
  | zero => simp [order12,pairSum]
  | succ k ih =>
    have hmul : p ∣ k*n := dvd_mul_of_dvd_right (dvd_pow_self _ (show r≠0 by omega)) _
    have periodic (i e : ℕ) : invTerm n p e (k*n+i) = invTerm n p e i := by
      simp only [invTerm,Nat.dvd_add_right hmul,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,
        mul_zero,zero_add]
    change order12 n p ((k+1)*n)=_
    simp only [order12] at ih ⊢
    rw [Nat.succ_mul,splitPair]
    simp only [periodic]
    rw [singleAsSum n p n 2]
    have hz : inverseMoment n p n 2=0 := completeSquareBlock p r hp h7 hr
    rw [hz,mul_zero,add_zero,ih]
    push_cast
    ring

theorem mapInvTerm (M d : ℕ) (hd : d∣M) (p e i : ℕ)
    (hu : ¬p∣i → IsUnit (i:ZMod M)) :
    ZMod.castHom hd (ZMod d) (invTerm M p e i) = invTerm d p e i := by
  by_cases h : p∣i
  · simp [invTerm,h]
  · simp only [invTerm,h,if_false,map_pow,projectInv _ _ (hu h),map_natCast]

theorem projectOrder (p e d J : ℕ) (hp : p.Prime) (he : 0 < e) (hd : d ≤ e) :
    ZMod.castHom (pow_dvd_pow p hd) (ZMod (p^d)) (order12 (p^e) p J) =
    order12 (p^d) p J := by
  have hterm (s i : ℕ) := mapInvTerm (p^e) (p^d) (pow_dvd_pow p hd) p s i
    (fun hi => (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).mpr hi)
  simp only [order12,pairSum,map_sum,map_mul,hterm]

end BalaTower
end

-- H2PartActualFactors
section
namespace BalaCubic
open Matrix BalaTower

theorem actualUnitPrefix (p e r k : ℕ) (hp : p.Prime) (ε : ZMod (p^e)) (hk : k < p^r) :
    (unitPrefix p (signedFactorUnit p e r hp ε) k : Matrix (Fin 4) (Fin 4) (ZMod (p^e))) =
    ((List.range (k+1)).map (fun i => fourJet ((p:ZMod (p^e))^r*invTerm (p^e) p 1 i)
      (linearJet ε) (squareJet ε) (cubeJet ε) (fourthJet ε))).prod := by
  let D := signedFactorUnit p e r hp ε
  change (Units.coeHom _ ) (((List.range k).filter (fun i => !(decide (p∣i+1)))).map D).prod=_
  rw [map_list_prod,List.map_map]
  apply product_positive_mask
  · simp [invTerm,fourJet]
  · intro i _ hi
    simp [invTerm,hi,fourJet]
  · intro i hl hi
    change _ = (signedFactorUnit p e r hp ε i : Matrix (Fin 4) (Fin 4) (ZMod (p^e)))
    rw [signedFactor_value p e r hp ε i (by omega),towerWeight_unit p e r i hi,transpose_cubic_jet]
    simp [invTerm,hi]

theorem actualFullProduct (p e r : ℕ) (hp : p.Prime) (ε : ZMod (p^e)) :
    ((List.range (p^r-1)).map (fun i =>
      (signedFactorUnit p e r hp ε i : Matrix (Fin 4) (Fin 4) (ZMod (p^e))))).prod=
    ascendingCubic ε (towerWeight p e r) (p^r-1) := by
  unfold ascendingCubic
  congr 1
  apply List.map_congr_left
  intro i hi
  exact signedFactor_value p e r hp ε i (by have := List.mem_range.mp hi; omega)

theorem actualMatchedProduct (p e r : ℕ) (hp : p.Prime) (ε : ZMod (p^e)) :
    ((List.range (p^r-1)).map (fun i =>
      (signedFactorUnit p e (r+1) hp ε (multipleIndex p i) : Matrix (Fin 4) (Fin 4) (ZMod (p^e))))).prod=
    ascendingCubic ε (towerWeight p e r) (p^r-1) := by
  unfold ascendingCubic
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' : i+1 < p^r := by have := List.mem_range.mp hi; omega
  have hmul := Nat.mul_lt_mul_of_pos_left hi' hp.pos
  rw [signedFactor_value p e (r+1) hp ε (multipleIndex p i) (by rw [multipleIndex_succ p hp.pos,pow_succ']; exact hmul)]
  rw [multipleIndex,towerWeight_matched p e r i hp]
end BalaCubic
end

-- H1PartNewtonWord
section
namespace BalaCubic

theorem strictNewton {R : Type*} [CommRing R] (w : ℕ→R) (n : ℕ) :
    let W := fun s => strictWord w s n
    2*W [1,1] = W [1] ^ 2-W [2] ∧
    6*W [1,1,1] = W [1] ^ 3-3*W [1]*W [2]+2*W [3] ∧
    24*W [1,1,1,1] = W [1] ^ 4-6*W [1] ^ 2*W [2]+3*W [2] ^ 2+
       8*W [1]*W [3]-6*W [4] := by
  dsimp only
  induction n with
  | zero => simp [strictWord]
  | succ n ih =>
    obtain ⟨e2,e3,e4⟩ := ih
    simp only [strictStep,show strictWord w [] n = 1 from rfl,mul_one,pow_one]
    refine ⟨?_,?_,?_⟩
    · linear_combination e2
    · linear_combination e3+3*w n*e2
    · linear_combination e4+4*w n*e3
end BalaCubic
end

-- H2LowerMoments
section
namespace BalaTower

/-- p-adically integral reduction of p^r/j, with zero at the omitted index j=0. -/
noncomputable def layerRatio (p M : ℕ) : ℕ → ℕ → ZMod M
  | 0,j => if j=0 then 0 else (j:ZMod M)⁻¹
  | r+1,j => if p∣j then layerRatio p M r (j/p) else (p:ZMod M)^(r+1)*(j:ZMod M)⁻¹

theorem layerRatio_zero (p M r : ℕ) : layerRatio p M r 0=0 := by
  induction r with
  | zero => simp [layerRatio]
  | succ r ih => simpa [layerRatio] using ih

theorem layerRatio_mul (p m r j : ℕ) (hp : p.Prime) (hm : 0 < m)
    (hj : 0 < j) (hb : j < p^r) :
    (j:ZMod (p^m))*layerRatio p (p^m) r j = (p:ZMod (p^m))^r := by
  induction r generalizing j with
  | zero => simp only [pow_zero] at hb; omega
  | succ r ih =>
    by_cases h : p∣j
    · obtain ⟨k,rfl⟩ := h
      have hk : 0 < k := Nat.pos_of_mul_pos_left hj
      have hkr : k < p^r := by rw [pow_succ'] at hb; exact Nat.lt_of_mul_lt_mul_left hb
      rw [layerRatio,if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hp.pos,
        Nat.cast_mul,mul_assoc,ih k hk hkr,pow_succ']
    · rw [layerRatio,if_neg h,mul_left_comm,ZMod.mul_inv_of_unit,mul_one]
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp hm).mpr h

theorem layerRatio_dvd (p M r j : ℕ) (hp : 0 < p) (hb : j < p^r) :
    (p:ZMod M) ∣ layerRatio p M r j := by
  induction r generalizing j with
  | zero =>
    simp only [pow_zero] at hb
    have : j=0 := by omega
    simp [this,layerRatio_zero]
  | succ r ih =>
    by_cases h : p∣j
    · obtain ⟨k,rfl⟩ := h
      rw [pow_succ'] at hb
      simpa [layerRatio,Nat.mul_div_cancel_left _ hp] using ih k (Nat.lt_of_mul_lt_mul_left hb)
    · rw [layerRatio,if_neg h,pow_succ',mul_assoc]
      exact dvd_mul_right _ _

theorem sumMultiples {A : Type*} [AddCommMonoid A] (p n : ℕ) (hp : 0 < p) (f : ℕ→A) :
    (∑ j ∈ (Finset.range (p*n)).filter (p∣·), f (j/p)) = ∑ k ∈ Finset.range n,f k := by
  classical
  have e : (Finset.range (p*n)).filter (p∣·) = (Finset.range n).image (p*·) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_image]
    constructor
    · rintro ⟨hj,k,rfl⟩; exact ⟨k,Nat.lt_of_mul_lt_mul_left hj,rfl⟩
    · rintro ⟨k,hk,rfl⟩; exact ⟨Nat.mul_lt_mul_of_pos_left hk hp,dvd_mul_right _ _⟩
  rw [e,Finset.sum_image]
  · simp only [Nat.mul_div_cancel_left _ hp]
  · intro k _ l _ h; exact Nat.eq_of_mul_eq_mul_left hp h

theorem layerMomentStep (p M r e : ℕ) (hp : 0 < p) : 
    (∑j ∈ Finset.range (p^(r+1)), layerRatio p M (r+1) j^e) =
    (∑j ∈ Finset.range (p^r),layerRatio p M r j^e) +
      ((p:ZMod M)^(r+1))^e*inverseMoment M p (p^(r+1)) e := by
  classical
  let s := Finset.range (p^(r+1))
  have h := Finset.sum_filter_add_sum_filter_not s (p∣·) (fun j => layerRatio p M (r+1) j^e)
  rw [←h]
  congr 1
  · calc
      _ = ∑ j ∈ s.filter (p∣·), layerRatio p M r (j/p)^e := by
        apply Finset.sum_congr rfl; intro j hj; rw [layerRatio, if_pos (Finset.mem_filter.mp hj).2]
      _ = _ := by simpa only [s,pow_succ'] using sumMultiples p (p^r) hp (fun k => layerRatio p M r k^e)
  · unfold inverseMoment
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [layerRatio,if_neg (Finset.mem_filter.mp hj).2,mul_pow]

theorem lowerPowerZero (p s : ℕ) (hs : 3 ≤ s) : (p:ZMod (p^3))^s=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [pow_add,←Nat.cast_pow,ZMod.natCast_self,zero_mul]

theorem firstUnitLayer (p n : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (hn : 0 < n) :
    (p:ZMod (p^3))^n*inverseMoment (p^3) p (p^n) 1=0 := by
  by_cases hs : 3 ≤ n
  · rw [lowerPowerZero p n hs,zero_mul]
  rcases (show n=1 ∨ n=2 by omega) with rfl|rfl
  · rw [pow_one,pow_one]
    apply times_cofactor (p^3) (p^2) p (pow_dvd_pow p (by decide)) (pow_succ p 2) _
    rw [projectPow p 3 2 _ _ hp (by decide) (by decide)]
    have h (a : ℕ) (ha : p^1=a) : inverseMoment (a^2) p a 1=0 := by
      subst a
      simpa only [one_mul] using strongOdd p 1 1 1 hp h7 (by decide) (Or.inl rfl)
    exact h p (pow_one p)
  · have hz : (p:ZMod (p^3))*inverseMoment (p^3) p (p^2) 1=0 := by
      apply times_cofactor (p^3) (p^2) p (pow_dvd_pow p (by decide)) (pow_succ p 2) _
      rw [projectPow p 3 2 _ _ hp (by decide) (by decide)]
      exact completeOddBlock p 2 hp h7 (by decide) 1 (by decide)
    linear_combination (p:ZMod (p^3))*hz

theorem secondUnitLayer (p n : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (hn : 0 < n) :
    ((p:ZMod (p^3))^n)^2*inverseMoment (p^3) p (p^n) 2=0 := by
  by_cases hs : 2 ≤ n
  · rw [←pow_mul,lowerPowerZero p (n*2) (by omega),zero_mul]
  have e : n=1 := by omega
  subst n
  simp only [pow_one]
  rw [←Nat.cast_pow]
  apply times_cofactor (p^3) (p^1) (p^2) (pow_dvd_pow p (by decide)) (by ring) _
  rw [projectPow p 3 1 p 2 hp (by decide) (by decide)]
  exact (congrArg (fun J => inverseMoment (p^1) p J 2) (pow_one p).symm).trans
    (completeSquareBlock p 1 hp h7 (by decide))

theorem lowerMoments (p r : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) :
    (∑j ∈ Finset.range (p^r),layerRatio p (p^3) r j)=0 ∧
    (∑j ∈ Finset.range (p^r),layerRatio p (p^3) r j^2)=0 := by
  induction r with
  | zero => simp [layerRatio]
  | succ r ih =>
    have e := layerMomentStep p (p^3) r 1 hp.pos
    simp only [pow_one] at e
    rw [e,layerMomentStep p (p^3) r 2 hp.pos,ih.1,ih.2,
      firstUnitLayer p (r+1) hp h7 (by omega),secondUnitLayer p (r+1) hp h7 (by omega),add_zero]
    exact ⟨rfl,rfl⟩

theorem lowerPairMoment (p r : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) :
    BalaCubic.strictWord (layerRatio p (p^3) r) [1,1] (p^r)=0 := by
  obtain ⟨h1,h2⟩ := lowerMoments p r hp h7
  have hn := (BalaCubic.strictNewton (layerRatio p (p^3) r) (p^r)).1
  have hu : IsUnit (2 : ZMod (p^3)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 3) (a:=2)).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))
  apply hu.mul_right_injective
  dsimp only at hn ⊢
  rw [mul_zero,hn]
  simp only [BalaCubic.strictWord,mul_one,pow_one,h1,h2,zero_pow (by decide : 2≠0),sub_zero]

end BalaTower
end

-- H2LowerMomentsWeight
section
namespace BalaTower

/-- Identify the recursive valuation-layer representative with the argument in the row orbit. -/
theorem layerRatio_weight (p m r k : ℕ) (hp : p.Prime) (hb : k+1 < p^r) :
    layerRatio p (p^m) r (k+1)=BalaCubic.towerWeight p m r k := by
  induction r generalizing k with
  | zero => simp only [pow_zero] at hb; omega
  | succ r ih =>
    by_cases h : p∣k+1
    · obtain ⟨b,he⟩ := h
      have hb0 : b≠0 := by intro e; simp [e] at he
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0
      change k+1=p*(j+1) at he
      have hk : k=p*(j+1)-1 := by omega
      rw [layerRatio,if_pos (show p∣k+1 from ⟨j+1,he⟩),he,Nat.mul_div_cancel_left _ hp.pos,
        hk,BalaCubic.towerWeight_matched p m r j hp]
      apply ih
      rw [pow_succ',he] at hb
      exact Nat.lt_of_mul_lt_mul_left hb
    · rw [layerRatio,if_neg h,BalaCubic.towerWeight_unit p m (r+1) k h]

theorem lowerWeightPowerSum (p r e : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p)
    (he : e=1 ∨ e=2) :
    (∑ k ∈ Finset.range (p^r-1), BalaCubic.towerWeight p 3 r k^e)=0 := by
  have hn := pow_pos hp.pos r
  have hsucc : p^r-1+1=p^r := by omega
  obtain ⟨h1,h2⟩ := lowerMoments p r hp h7
  have hfull : (∑ j ∈ Finset.range (p^r), layerRatio p (p^3) r j^e)=0 := by
    rcases he with rfl|rfl
    · simpa only [pow_one] using h1
    · exact h2
  rw [←hsucc,Finset.sum_range_succ',layerRatio_zero,zero_pow (by omega : e≠0),add_zero] at hfull
  rw [←hfull]
  apply Finset.sum_congr rfl
  intro k hk
  rw [layerRatio_weight p 3 r k hp (by have := Finset.mem_range.mp hk; omega)]

theorem lowerWeightIndex (p m r k : ℕ) (hp : p.Prime) (hm : 0 < m) (hk : k < p^r-1) :
    ((k+1:ℕ):ZMod (p^m))*BalaCubic.towerWeight p m r k=(p:ZMod (p^m))^r := by
  rw [←layerRatio_weight p m r k hp (by omega)]
  exact layerRatio_mul p m r (k+1) hp hm (by omega) (by omega)

theorem lowerWeightDvd (p m r k : ℕ) (hp : p.Prime) (hk : k < p^r-1) :
    (p:ZMod (p^m))∣BalaCubic.towerWeight p m r k := by
  rw [←layerRatio_weight p m r k hp (by omega)]
  exact layerRatio_dvd p (p^m) r (k+1) hp.pos (by omega)

/-- Clamping extends p-divisibility to an unrestricted function without changing any prefix. -/
theorem lowerWeightDvdClamp (p m r k : ℕ) (hp : p.Prime) :
    (p:ZMod (p^m))∣(if k < p^r-1 then BalaCubic.towerWeight p m r k else 0) := by
  split_ifs with h
  · exact lowerWeightDvd p m r k hp h
  · exact dvd_zero _

theorem projectWeight (p m d r k : ℕ) (hp : p.Prime) (hm : 0 < m) (hd : d ≤ m) :
    ZMod.castHom (pow_dvd_pow p hd) (ZMod (p^d)) (BalaCubic.towerWeight p m r k)=
      BalaCubic.towerWeight p d r k := by
  have hu : IsUnit ((ordCompl[p] (k+1):ℕ):ZMod (p^m)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp hm).mpr (Nat.not_dvd_ordCompl hp (by omega))
  simp only [BalaCubic.towerWeight,map_mul,map_pow,projectInv _ _ hu,map_natCast]

end BalaTower
end

-- H2PartProjectedFactors
section
namespace BalaCubic
open Matrix BalaTower

theorem weight_at_multiple (p e r j : ℕ) (hp : p.Prime) (hr : 0 < r) :
    towerWeight p e r (multipleIndex p j)=towerWeight p e (r-1) j := by
  cases r with
  | zero => omega
  | succ s => exact towerWeight_matched p e s j hp

theorem factorAtMultiple (p e r i : ℕ) (hp : p.Prime) (hr : 0 < r) (ε : ZMod (p^e))
    (hi : i < p^(r-1)-1) :
    (signedFactorUnit p e r hp ε (multipleIndex p i):Matrix _ _ _) =
    fourJet (towerWeight p e (r-1) i) (linearJet ε) (squareJet ε) (cubeJet ε) (fourthJet ε) := by
  have hn : p*p^(r-1)=p^r := by rw [←pow_succ',Nat.sub_add_cancel hr]
  rw [signedFactor_value _ _ _ hp ε _ (by rw [multipleIndex_succ p hp.pos,←hn]; exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos),
    weight_at_multiple _ _ _ _ hp hr,transpose_cubic_jet]

noncomputable def lowerProjection (p r : ℕ) : ZMod (p^(3*r+3)) →+* ZMod (p^3) :=
  ZMod.castHom (pow_dvd_pow p (by omega)) _

noncomputable def projectedFactor (p r : ℕ) (hp : p.Prime) (ε : ZMod (p^(3*r+3))) (i : ℕ) :=
  Units.map ((lowerProjection p r).mapMatrix (m:=Fin 4)).toMonoidHom
    (signedFactorUnit p (3*r+3) r hp ε (multipleIndex p i))

theorem actualFactorTwo (p r i : ℕ) (hp : p.Prime) (hr : 0 < r) (ε : ZMod (p^(3*r+3)))
    (hi : i < p^(r-1)-1) :
    let π:=lowerProjection p r
    let x:=towerWeight p 3 (r-1) i
    (projectedFactor p r hp ε i:Matrix (Fin 4) (Fin 4) (ZMod (p^3)))=
      1+x • π.mapMatrix (linearJet ε)+x^2 • π.mapMatrix (squareJet ε) := by
  let π:=lowerProjection p r
  let x:=towerWeight p 3 (r-1) i
  have hπ : π (towerWeight p (3*r+3) (r-1) i)=x := projectWeight p (3*r+3) 3 (r-1) i hp (by omega) (by omega)
  have hnil : x^3=0 := by
    obtain ⟨u,hu⟩ := lowerWeightDvd p 3 (r-1) i hp hi
    change x=(p:ZMod (p^3))*u at hu
    rw [hu,mul_pow,←Nat.cast_pow,ZMod.natCast_self,zero_mul]
  have hnil4 : x^4=0 := pow_eq_zero_of_le (by decide) hnil
  change π.mapMatrix (signedFactorUnit p (3*r+3) r hp ε (multipleIndex p i):Matrix (Fin 4) (Fin 4) (ZMod (p^(3*r+3))))=_
  rw [factorAtMultiple p (3*r+3) r i hp hr ε hi]
  simp only [fourJet,map_add,map_one,projectMatrix_smul,map_pow,hπ,hnil,hnil4,zero_smul,add_zero]
  rfl
end BalaCubic
end

-- H2PartConstants
section
namespace BalaTower

structure HarmonicConstants (p : ℕ) (c d : ℤ) : Prop where
  square : inverseMoment (p^5) p p 2 = (p:ZMod (p^5))*(c:ZMod (p^5))+
    (p:ZMod (p^5))^3*(d:ZMod (p^5))
  fourth : inverseMoment (p^5) p p 4 = (p:ZMod (p^5))*(d:ZMod (p^5))

/-- Lift a vanishing projection to an actual multiple in the larger ring. -/
theorem multOfZeroProjection {M d : ℕ} [NeZero M] (hd : d∣M) (a : ZMod M)
    (ha : ZMod.castHom hd (ZMod d) a=0) :
    ∃ b : ℕ, a=(d:ZMod M)*(b:ZMod M) := by
  rw [←ZMod.natCast_zmod_val a] at ha
  rw [map_natCast,ZMod.natCast_eq_zero_iff] at ha
  obtain ⟨b,h⟩ := ha
  refine ⟨b,?_⟩
  rw [←Nat.cast_mul,←h,ZMod.natCast_zmod_val]

theorem chooseHarmonicConstants (p : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) :
    ∃ c d : ℤ, HarmonicConstants p c d := by
  let M:=p^5
  let hd : p∣M := dvd_pow_self p (by decide : 5≠0)
  have hu (i : ℕ) (hi : i∈indices p p) : IsUnit (i:ZMod M) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 5)).mpr (Finset.mem_filter.mp hi).2
  have h2 : ZMod.castHom hd (ZMod p) (inverseMoment M p p 2)=0 := by
    rw [mapMoment hd p p 2 hu]
    exact (congrArg (fun n : ℕ => inverseMoment n p n 2=0) (pow_one p)).mp
      (completeSquareBlock p 1 hp h7 (by decide))
  have h4 : ZMod.castHom hd (ZMod p) (inverseMoment M p p 4)=0 := by
    rw [mapMoment hd p p 4 hu]
    exact (congrArg (fun n : ℕ => inverseMoment n p n 4=0) (pow_one p)).mp
      (completeFourthBlock p 1 hp h7 (by decide))
  obtain ⟨a,ha⟩ := multOfZeroProjection hd _ h2
  obtain ⟨b,hb⟩ := multOfZeroProjection hd _ h4
  refine ⟨(a:ℤ)-(p:ℤ)^2*(b:ℤ), b, ?_, ?_⟩
  · push_cast
    rw [ha]
    ring
  · simpa using hb

theorem HarmonicConstants.atPrecision {p : ℕ} {c d : ℤ} (h : HarmonicConstants p c d)
    (hp : p.Prime) (w : ℕ) (hw : w ≤ 5) :
    inverseMoment (p^w) p p 2 = (p:ZMod (p^w))*(c:ZMod (p^w))+(p:ZMod (p^w))^3*(d:ZMod (p^w)) ∧
    inverseMoment (p^w) p p 4 = (p:ZMod (p^w))*(d:ZMod (p^w)) := by
  let π := ZMod.castHom (pow_dvd_pow p hw) (ZMod (p^w))
  have h2 := congrArg π h.square
  have h4 := congrArg π h.fourth
  dsimp only [π] at h2 h4
  simp only [map_add,map_mul,map_pow,map_intCast,map_natCast,projectPow p 5 w _ _ hp (by decide) hw] at h2 h4
  exact ⟨h2,h4⟩

end BalaTower
end

-- H2LocalHarmonicLift
section
namespace BalaTower

private theorem divByProjectedPower (p e v : ℕ) [NeZero p] (hv : v ≤ e)
    (y : ZMod (p^e)) (hy : ZMod.castHom (pow_dvd_pow p hv) (ZMod (p^v)) y=0) :
    (p:ZMod (p^e))^v ∣ y := by
  obtain ⟨a,ha⟩ := multOfZeroProjection (pow_dvd_pow p hv) y hy
  exact ⟨(a:ZMod (p^e)),by simpa [Nat.cast_pow] using ha⟩

theorem localHarmonicLift (p r t k : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (ht : 1 ≤ t)
    (htr : t ≤ r) (c d : ℤ)
    (first : 4*inverseMoment (p^(2*t+3)) p (k*p^t) 1 =
      -2*(c:ZMod (p^(2*t+3)))*((k*p^t:ℕ):ZMod (p^(2*t+3)))^2-
        (d:ZMod (p^(2*t+3)))*((k*p^t:ℕ):ZMod (p^(2*t+3)))^4)
    (second : inverseMoment (p^(t+3)) p (k*p^t) 2 =
      (c:ZMod (p^(t+3)))*((k*p^t:ℕ):ZMod (p^(t+3)))+
        (d:ZMod (p^(t+3)))*((k*p^t:ℕ):ZMod (p^(t+3)))^3)
    (q : ZMod (p^(3*r+3))) (hq : 4*q=1) :
    let M := p^(3*r+3)
    let J := k*p^t
    (p:ZMod M)^(2*t+3) ∣ inverseMoment M p J 1 -
      (-(2*q)*(c:ZMod M)*(J:ZMod M)^2-q*(d:ZMod M)*(J:ZMod M)^4) ∧
    (p:ZMod M)^(t+3) ∣ inverseMoment M p J 2 -
      ((c:ZMod M)*(J:ZMod M)+(d:ZMod M)*(J:ZMod M)^3) := by
  let e:=3*r+3
  let J:=k*p^t
  dsimp only
  constructor
  · have hv : 2*t+3 ≤ e := by dsimp [e]; omega
    apply divByProjectedPower p e (2*t+3) hv
    let π:=ZMod.castHom (pow_dvd_pow p hv) (ZMod (p^(2*t+3)))
    have h4 := congrArg π hq
    change π (4*q)=π 1 at h4
    simp only [map_mul,map_ofNat,map_one] at h4
    simp only [map_sub,map_mul,map_neg,map_pow,map_ofNat,map_intCast,map_natCast]
    rw [projectPow p (3*r+3) (2*t+3) (k*p^t) 1 hp (by omega) hv]
    linear_combination π q * first - inverseMoment (p^(2*t+3)) p J 1 * h4
  · have hv : t+3 ≤ e := by dsimp [e]; omega
    apply divByProjectedPower p e (t+3) hv
    simp only [map_sub,map_add,map_mul,map_pow,map_intCast,map_natCast]
    rw [projectPow p (3*r+3) (t+3) (k*p^t) 2 hp (by omega) hv]
    exact sub_eq_zero.mpr second

theorem unscaledBounds {R : Type*} [CommRing R] (p J q c d U₁ U₂ : R) (t : ℕ)
    (hJ : p^t∣J)
    (err1 : p^(2*t+3) ∣ U₁-(-(2*q)*c*J^2-q*d*J^4))
    (err2 : p^(t+3) ∣ U₂-(c*J+d*J^3)) :
    p^(2*t) ∣ U₁ ∧ p^t ∣ U₂ := by
  obtain ⟨a,ha⟩ := hJ
  obtain ⟨b,hb⟩ := err1
  obtain ⟨e,he⟩ := err2
  subst J
  constructor
  · refine ⟨p^3*b-(2*q)*c*a^2-q*d*(p^t)^2*a^4,?_⟩
    rw [pow_add] at hb
    rw [show 2*t=t*2 by omega,pow_mul] at hb ⊢
    linear_combination hb
  · refine ⟨p^3*e+c*a+d*(p^t)^2*a^3,?_⟩
    rw [pow_add] at he
    linear_combination he

end BalaTower
end

-- H2PartScalarInterface
section
namespace BalaTower

/-- Canonical prime-power residue sums and the two common integer coefficients
used by every row-three prefix and every level. -/
structure RowHarmonicData (p : ℕ) (c d : ℤ) : Prop where
  primeBlock : HarmonicConstants p c d
  first (t k : ℕ) (ht : 0 < t) :
    let M:=p^(2*t+3)
    let J:=k*p^t
    4*inverseMoment M p J 1= -2*(c:ZMod M)*(J:ZMod M)^2-(d:ZMod M)*(J:ZMod M)^4
  second (t k : ℕ) (ht : 0 < t) :
    let M:=p^(t+3)
    let J:=k*p^t
    inverseMoment M p J 2=(c:ZMod M)*(J:ZMod M)+(d:ZMod M)*(J:ZMod M)^3
  firstAndThird (t k : ℕ) (ht : 0 < t) :
    inverseMoment (p^(2*t)) p (k*p^t) 1=0 ∧ inverseMoment (p^(2*t)) p (k*p^t) 3=0
  evenAndFifth (t k : ℕ) (ht : 0 < t) :
    let n:=p^t
    inverseMoment n p (k*n) 2=0 ∧ inverseMoment n p (k*n) 4=0 ∧ inverseMoment n p (k*n) 5=0
  orderedBound (s k : ℕ) : order12 (p^s) p (k*p^(s+1))=0
  orderedScaling (t k : ℕ) (ht : 0 < t) :
    let M:=p^(t+1)
    order12 M p (k*p^t)=((k*p^(t-1):ℕ):ZMod M)*order12 M p p
  orderedPrime : 2*order12 (p^2) p p=3*(c:ZMod (p^2))

end BalaTower
end

-- H2LocalHarmonic
section
namespace BalaTower

theorem harmonicInputs (p r t k : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (ht : 1 ≤ t)
    (htr : t ≤ r) (c d : ℤ) (har : RowHarmonicData p c d)
    (q : ZMod (p^(3*r+3))) (hq : 4*q=1) :
    let M := p^(3*r+3)
    let J := k*p^t
    (p:ZMod M)^(2*t+3) ∣ inverseMoment M p J 1 -
      (-(2*q)*(c:ZMod M)*(J:ZMod M)^2-q*(d:ZMod M)*(J:ZMod M)^4) ∧
    (p:ZMod M)^(t+3) ∣ inverseMoment M p J 2 -
      ((c:ZMod M)*(J:ZMod M)+(d:ZMod M)*(J:ZMod M)^3) :=
  localHarmonicLift p r t k hp h7 ht htr c d (har.first t k ht)
    (har.second t k ht) q hq

end BalaTower
end

-- H2UnitCollect
section
namespace BalaTower
open BalaCubic

theorem orderedCoeffs {S A : Type*} [CommRing S] [Ring A] [Algebra S A]
    (w:ℕ→S) (J:ℕ) (a b c:A) (q h h6:S) (hh : 2*h=1) (hh6:6*h6=1)
    (h1d:q∣strictWord w [1] J) (h3d:q∣strictWord w [3] J) :
    let U := fun e => strictWord w [e] J
    coeffOne w a J = U 1 • a ∧
    coeffTwo w a b J = U 2 • (b - h • (a*a)) + (h*(U 1)^2) • (a*a) ∧
    ∃ err:A, coeffThree w a b c J = strictWord w [2,1] J • (a*b-b*a) + q • err := by
  dsimp only
  obtain ⟨t1,ht1⟩ := h1d
  obtain ⟨t3,ht3⟩ := h3d
  have ⟨n2,n3,_⟩ := strictNewton w J
  dsimp only at n2 n3
  have mix := strictTwo w 1 2 J
  change strictWord w [1] J * strictWord w [2] J = strictWord w [1,2] J +
    strictWord w [2,1] J + strictWord w [3] J at mix
  have hp2 : strictWord w [1,1] J = h*((strictWord w [1] J)^2-strictWord w [2] J) := by
    linear_combination strictWord w [1,1] J * -hh+h*n2
  let t111 := h6*(q^2*t1^3-3*t1*strictWord w [2] J+2*t3)
  have hp3 : strictWord w [1,1,1] J=q*t111 := by
    dsimp only [t111]
    rw [ht1,ht3] at n3
    linear_combination strictWord w [1,1,1] J * -hh6+h6*n3
  have hmix : strictWord w [1,2] J= -strictWord w [2,1] J+q*(t1*strictWord w [2] J-t3) := by
    rw [ht1,ht3] at mix
    linear_combination -mix
  refine ⟨rfl, ?_, ?_⟩
  · rw [coeffTwo,hp2]
    simp only [smul_sub,smul_smul]
    match_scalars <;> ring
  · refine ⟨t3 • c + (t1*strictWord w [2] J-t3) • (b*a) + t111 • ((a*a)*a), ?_⟩
    rw [coeffThree,ht3,hp3,hmix]
    simp only [smul_sub,smul_add,smul_smul,add_smul]
    match_scalars <;> ring

end BalaTower
end

-- H2UnitConcrete
section
namespace BalaTower
open BalaCubic

theorem word_single_units (M p J e:ℕ) (he:0 < e) :
    strictWord (invTerm M p 1) [e] J=inverseMoment M p J e := by
  rw [←singleAsSum]
  simp only [strictWord,mul_one]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi:p∣i <;> simp [invTerm,hi,he.ne']

theorem word_order_units (M p J:ℕ) :
    strictWord (invTerm M p 1) [2,1] J = order12 M p J := by
  unfold order12 pairSum
  simp only [strictWord,pow_one,mul_one]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi:p∣i <;> simp [invTerm,hi,mul_comm]

theorem oddMomentFactor (p e t k s:ℕ) [hp:Fact p.Prime] (h7:7 ≤ p) (ht:0 < t)
    (he:2*t ≤ e) (hs:s=1 ∨ s=3) :
    (p:ZMod (p^e))^(2*t) ∣ inverseMoment (p^e) p (k*p^t) s := by
  have hh := strongOdd p t k s hp.out h7 ht hs
  rw [←pow_mul,Nat.mul_comm t 2] at hh
  have hz := (projectPow p e (2*t) (k*p^t) s hp.out (by omega) he).trans hh
  let a := inverseMoment (p^e) p (k*p^t) s
  change (ZMod.cast a : ZMod (p^(2*t))) = 0 at hz
  rw [ZMod.cast_eq_val] at hz
  obtain ⟨j,hj⟩ := (ZMod.natCast_eq_zero_iff a.val _).mp hz
  change _ ∣ a
  refine ⟨(j:ZMod (p^e)),?_⟩
  rw [←ZMod.natCast_zmod_val a,hj,Nat.cast_mul,Nat.cast_pow]

theorem fullUnitExpansion (p r t k:ℕ) [hp:Fact p.Prime] (h7:7 ≤ p) (hr:2 ≤ r) (ht:0 < t) (htr:t ≤ r)
    {A:Type*} [Ring A] [Algebra (ZMod (p^(3*r+3))) A] (a b c d:A)
    (h:ZMod (p^(3*r+3))) (hh:2*h=1) :
    let M:=p^(3*r+3)
    let J:=k*p^t
    let P:ZMod M:=p
    let N:=P^r
    let U:=inverseMoment M p J
    let H:=order12 M p J
    let W:=invTerm M p 1
    ∃ E3:A,
      ((List.range J).map (fun i=>fourJet (N*W i) a b c d)).prod-1 =
        (N*U 1) • a + (N^2*U 2) • (b-h • (a*a)) + (N^2*h*(U 1)^2) • (a*a) +
        (N^3*H) • (a*b-b*a) + P^(3*r+2*t) • E3 + N^4 • coeffFour W a b c d J := by
  let M:=p^(3*r+3)
  let J:=k*p^t
  let P:ZMod M:=p
  let N:=P^r
  let U:=inverseMoment M p J
  let W:=invTerm M p 1
  let H:=order12 M p J
  have nilM : P^(3*r+3)=0 := by dsimp [P,M]; rw [←Nat.cast_pow,ZMod.natCast_self]
  have nil : N^5=0 := by
    dsimp [N]; rw [←pow_mul]; exact pow_eq_zero_of_le (by omega : 3*r+3 ≤ r*5) nilM
  have u6 : IsUnit (6:ZMod M) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (show 0 < 3*r+3 by omega) (a:=6)).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  obtain ⟨h6,hh6⟩ := u6.exists_right_inv
  have sing (i:ℕ) (hi : 0 < i) : strictWord W [i] J=U i := word_single_units M p J i hi
  have hOrder : strictWord W [2,1] J=H := word_order_units M p J
  have odd (i:ℕ) (hs:i=1∨i=3) : P^(2*t) ∣ strictWord W [i] J := by
    rw [sing i (by omega)]
    exact oddMomentFactor p (3*r+3) t k i h7 ht (by omega) hs
  obtain ⟨one,two,E3,three⟩ := orderedCoeffs W J a b c (P^(2*t)) h h6 hh hh6
    (odd 1 (Or.inl rfl)) (odd 3 (Or.inr rfl))
  dsimp only at one two
  rw [sing 1 (by decide)] at one
  rw [sing 1 (by decide),sing 2 (by decide)] at two
  rw [hOrder] at three
  refine ⟨E3,?_⟩
  change ((List.range J).map (fun i=>fourJet (N*W i) a b c d)).prod-1 = _
  rw [orderedFour N nil W a b c d J,fourJet,one,two,three]
  simp only [smul_add,smul_smul]
  change _=(N*U 1) • a + (N^2*U 2) • (b-h • (a*a)) + (N^2*h*(U 1)^2) • (a*a) +
      (N^3*H) • (a*b-b*a) + P^(3*r+2*t) • E3 + N^4 • coeffFour W a b c d J
  rw [show P^(3*r+2*t)=N^3*P^(2*t) by rw [pow_add,Nat.mul_comm 3 r,pow_mul]]
  match_scalars <;> ring

end BalaTower
end

-- H2UnitPeriod
section
namespace BalaTower
open BalaCubic
variable {S : Type*} [CommRing S]

private theorem strictNil (w:ℕ→S) (n:ℕ) : strictWord w [] n = 1 := rfl

theorem splitWord1 (w:ℕ→S) (m n a:ℕ) :
    strictWord w [a] (m+n) =
    strictWord w [a] m +
    strictWord (fun i => w (m+i)) [a] n := by
  induction n with
  | zero => simp [strictWord]
  | succ n ih =>
    rw [Nat.add_succ,strictStep,ih]
    simp only [strictStep,strictNil,mul_one]
    ring

theorem splitWord2 (w:ℕ→S) (m n a b:ℕ) :
    strictWord w [a,b] (m+n) =
    strictWord w [a,b] m +
    strictWord (fun i => w (m+i)) [a] n * strictWord w [b] m +
    strictWord (fun i => w (m+i)) [a,b] n := by
  induction n with
  | zero => simp [strictWord]
  | succ n ih =>
    rw [Nat.add_succ,strictStep,ih,splitWord1 w m n b]
    simp only [strictStep,strictNil,mul_one]
    ring

theorem splitWord3 (w:ℕ→S) (m n a b c:ℕ) :
    strictWord w [a,b,c] (m+n) =
    strictWord w [a,b,c] m +
    strictWord (fun i => w (m+i)) [a] n * strictWord w [b,c] m +
    strictWord (fun i => w (m+i)) [a,b] n * strictWord w [c] m +
    strictWord (fun i => w (m+i)) [a,b,c] n := by
  induction n with
  | zero => simp [strictWord]
  | succ n ih =>
    rw [Nat.add_succ,strictStep,ih,splitWord2 w m n b c]
    simp only [strictStep,strictNil,mul_one]
    ring

theorem splitWord4 (w:ℕ→S) (m n a b c d:ℕ) :
    strictWord w [a,b,c,d] (m+n) =
    strictWord w [a,b,c,d] m +
    strictWord (fun i => w (m+i)) [a] n * strictWord w [b,c,d] m +
    strictWord (fun i => w (m+i)) [a,b] n * strictWord w [c,d] m +
    strictWord (fun i => w (m+i)) [a,b,c] n * strictWord w [d] m +
    strictWord (fun i => w (m+i)) [a,b,c,d] n := by
  induction n with
  | zero => simp [strictWord]
  | succ n ih =>
    rw [Nat.add_succ,strictStep,ih,splitWord3 w m n b c d]
    simp only [strictStep,strictNil,mul_one]
    ring

theorem periodWord1 (w:ℕ→S) (m k a:ℕ)
    (hp:∀ j i, w (j*m+i)=w i) :
    strictWord w [a] (k*m) =
    (k:S)*(strictWord w [a] m) := by
  induction k with
  | zero => simp [strictWord]
  | succ k ih =>
    rw [Nat.succ_mul,splitWord1,ih]
    simp only [hp]
    simp only [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,Nat.cast_one,Nat.cast_succ]
    ring

theorem periodWord2 (w:ℕ→S) (m k a b:ℕ)
    (hp:∀ j i, w (j*m+i)=w i) :
    strictWord w [a,b] (k*m) =
    (k:S)*(strictWord w [a,b] m) +
    ((k.choose 2:ℕ):S)*(strictWord w [a] m*strictWord w [b] m) := by
  induction k with
  | zero => simp [strictWord]
  | succ k ih =>
    rw [Nat.succ_mul,splitWord2,ih]
    simp only [hp]
    rw [periodWord1 w m k b hp]
    simp only [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,Nat.cast_one,Nat.cast_succ]
    ring

theorem periodWord3 (w:ℕ→S) (m k a b c:ℕ)
    (hp:∀ j i, w (j*m+i)=w i) :
    strictWord w [a,b,c] (k*m) =
    (k:S)*(strictWord w [a,b,c] m) +
    ((k.choose 2:ℕ):S)*(strictWord w [a] m*strictWord w [b,c] m + strictWord w [a,b] m*strictWord w [c] m) +
    ((k.choose 3:ℕ):S)*(strictWord w [a] m*strictWord w [b] m*strictWord w [c] m) := by
  induction k with
  | zero => simp [strictWord]
  | succ k ih =>
    rw [Nat.succ_mul,splitWord3,ih]
    simp only [hp]
    rw [periodWord2 w m k b c hp]
    rw [periodWord1 w m k c hp]
    simp only [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,Nat.cast_one,Nat.cast_succ]
    ring

theorem periodWord4 (w:ℕ→S) (m k a b c d:ℕ)
    (hp:∀ j i, w (j*m+i)=w i) :
    strictWord w [a,b,c,d] (k*m) =
    (k:S)*(strictWord w [a,b,c,d] m) +
    ((k.choose 2:ℕ):S)*(strictWord w [a] m*strictWord w [b,c,d] m + strictWord w [a,b] m*strictWord w [c,d] m + strictWord w [a,b,c] m*strictWord w [d] m) +
    ((k.choose 3:ℕ):S)*(strictWord w [a] m*strictWord w [b] m*strictWord w [c,d] m + strictWord w [a] m*strictWord w [b,c] m*strictWord w [d] m + strictWord w [a,b] m*strictWord w [c] m*strictWord w [d] m) +
    ((k.choose 4:ℕ):S)*(strictWord w [a] m*strictWord w [b] m*strictWord w [c] m*strictWord w [d] m) := by
  induction k with
  | zero => simp [strictWord]
  | succ k ih =>
    rw [Nat.succ_mul,splitWord4,ih]
    simp only [hp]
    rw [periodWord3 w m k b c d hp]
    rw [periodWord2 w m k c d hp]
    rw [periodWord1 w m k d hp]
    simp only [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,Nat.cast_one,Nat.cast_succ]
    ring

end BalaTower
end

-- H2UnitEndScalar
section
namespace BalaTower
open BalaCubic

private theorem mapUnitWord {S T:Type*} [CommRing S] [CommRing T] (f:S→+*T)
    (w:ℕ→S) (v:ℕ→T) (l:List ℕ) (J:ℕ) (hh:∀ i, f (w i)=v i) :
    f (strictWord w l J)=strictWord v l J := by
  induction l generalizing J with
  | nil => simp [strictWord]
  | cons a l ih => simp only [strictWord,map_sum,map_mul,map_pow,hh,ih]

theorem unitWord_end_field (p:ℕ) (hp:p.Prime) (h7:7 ≤ p) (l:List ℕ)
    (hl:l∈[[4],[3,1],[1,3],[2,2],[2,1,1],[1,2,1],[1,1,2],[1,1,1,1]]) :
    strictWord (invTerm p p 1) l (p^2)=0 := by
  let w := invTerm p p 1
  have per (j i:ℕ) : w (j*p+i)=w i := by
    have hj : p ∣ j*p := dvd_mul_left p j
    simp only [w,invTerm,Nat.dvd_add_right hj,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,
      mul_zero,zero_add]
  have H (k:ℕ) (hk:0 < k) (ht:k < p) : ((p.choose k:ℕ):ZMod p)=0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_self hk.ne' ht)
  change strictWord w l (p^2)=0
  rw [pow_two]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | rw [periodWord1 w p p _ per] | rw [periodWord2 w p p _ _ per] |
            rw [periodWord3 w p p _ _ _ per] | rw [periodWord4 w p p _ _ _ _ per]
  all_goals simp [ZMod.natCast_self,H 2 (by decide) (by omega),H 3 (by decide) (by omega),
    H 4 (by decide) (by omega)]

theorem fourthWeighted_zero (p r:ℕ) [hp : Fact p.Prime] (h7:7 ≤ p) (hr:2 ≤ r)
    (l:List ℕ) (hl:l∈[[4],[3,1],[1,3],[2,2],[2,1,1],[1,2,1],[1,1,2],[1,1,1,1]]) :
    ((p:ZMod (p^(3*r+3)))^r)^4 * strictWord (invTerm (p^(3*r+3)) p 1) l (p^r)=0 := by
  rcases Nat.eq_or_lt_of_le hr with he|hrr
  · subst r
    change ((p:ZMod (p^9))^2)^4 * strictWord (invTerm (p^9) p 1) l (p^2)=0
    let f := ZMod.castHom (dvd_pow_self p (by decide : 9≠0)) (ZMod p)
    have hi (i:ℕ) : f (invTerm (p^9) p 1 i)=invTerm p p 1 i :=
      mapInvTerm _ _ _ p 1 i (fun h => (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out
        (by decide : 0 < 9)).mpr h)
    have hw := mapUnitWord f (invTerm (p^9) p 1) (invTerm p p 1) l (p^2) hi
    have hh := hw.trans (unitWord_end_field p hp.out h7 l hl)
    have hz := times_cofactor (p^9) p (p^8) (dvd_pow_self p (by decide : 9≠0))
      (by rw [←pow_succ']) _ hh
    simpa only [Nat.cast_pow,←pow_mul] using hz
  · have nil : (p:ZMod (p^(3*r+3)))^(3*r+3)=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
    rw [←pow_mul,pow_eq_zero_of_le (by omega : 3*r+3 ≤ r*4) nil,zero_mul]

end BalaTower
end

-- H2UnitEnd
section
namespace BalaTower
open BalaCubic

theorem fourthCoeff_end (p r:ℕ) [hp : Fact p.Prime] (h7:7 ≤ p) (hr:2 ≤ r)
    {A:Type*} [Ring A] [Algebra (ZMod (p^(3*r+3))) A] (a b c d:A) :
    ((p:ZMod (p^(3*r+3)))^r)^4 • coeffFour (invTerm (p^(3*r+3)) p 1) a b c d (p^r)=0 := by
  simp only [coeffFour,smul_add,smul_smul]
  simp only [fourthWeighted_zero p r h7 hr [4] (by decide),
    fourthWeighted_zero p r h7 hr [3,1] (by decide),
    fourthWeighted_zero p r h7 hr [1,3] (by decide),
    fourthWeighted_zero p r h7 hr [2,2] (by decide),
    fourthWeighted_zero p r h7 hr [2,1,1] (by decide),
    fourthWeighted_zero p r h7 hr [1,2,1] (by decide),
    fourthWeighted_zero p r h7 hr [1,1,2] (by decide),
    fourthWeighted_zero p r h7 hr [1,1,1,1] (by decide),zero_smul,add_zero]

end BalaTower
end

-- H2LocalProduct
section
namespace BalaTower

theorem unitProductLocal (p r t s k : ℕ) [hp : Fact p.Prime] (h7 : 7 ≤ p)
    (ht : 1 ≤ t) (hs : 1 ≤ s) (hrt : r=t+s) (c d : ℤ) (har : RowHarmonicData p c d)
    {A : Type*} [Ring A] [Algebra (ZMod (p^(3*r+3))) A] (a b f g : A)
    (F D : Aˣ) (x q : ZMod (p^(3*r+3))) (hq : 4*q=1)
    (hF : (F:A)=((List.range (k*p^t)).map
      (fun i=>fourJet ((p:ZMod (p^(3*r+3)))^r*invTerm (p^(3*r+3)) p 1 i) a b f g)).prod)
    (hD : (D:A)=fourJet x a b f g)
    (hx : (p:ZMod (p^(3*r+3)))^s ∣ x)
    (hNx : (p:ZMod (p^(3*r+3)))^r=((k*p^t:ℕ):ZMod (p^(3*r+3)))*x) :
    let M:=p^(3*r+3)
    let J:=k*p^t
    let N:ZMod M:=(p:ZMod M)^r
    let H:=order12 M p J
    let h:=2*q
    let b₀:=b-h • (a*a)
    (↑F:A)*D * ↑F⁻¹*↑D⁻¹-1 = N^3 • ((c:ZMod M) • localG a b f g b₀ x h ↑D⁻¹
      +((d:ZMod M)*(J:ZMod M)^2) • localG a b f g b₀ x q ↑D⁻¹
      +H • (localBracket (localBracket a b) (D:A) * ↑D⁻¹)) := by
  let : NeZero p:=⟨hp.out.ne_zero⟩
  dsimp only
  let M:=p^(3*r+3)
  let P:ZMod M:=p
  let N:=P^r
  let J:=k*p^t
  let h:=2*q
  have hh : 2*h=1 := by dsimp [h]; linear_combination hq
  let U:=inverseMoment M p J
  let H:=order12 M p J
  let W:=invTerm M p 1
  obtain ⟨E3,he⟩ := fullUnitExpansion p r t k h7 (by omega) ht (by omega) a b f g h hh
  rw [←hF] at he
  have p4 : P^(4*r)=N^4 := by dsimp [N]; rw [←pow_mul,Nat.mul_comm]
  obtain ⟨err1,err2⟩ := harmonicInputs p r t k hp.out h7 ht (by omega) c d har q hq
  have hJ : P^t ∣ (J:ZMod M) := by
    refine ⟨(k:ZMod M),?_⟩
    dsimp [J,P]; push_cast; ring
  obtain ⟨hu,hv⟩ := unscaledBounds P (J:ZMod M) q c d (U 1) (U 2) t hJ err1 err2
  exact localCorrection P N x J c d h q (U 1) (U 2) H r t s a b f g
    (b-h • (a*a)) (localBracket a b) E3 (coeffFour W a b f g J) F D hD ht hs hrt rfl hNx
    hx hu hv (by dsimp [P,M]; rw [←Nat.cast_pow,ZMod.natCast_self]) err1 err2 (by rw [p4]; exact he)

theorem unitProductEnd (p r : ℕ) [hp : Fact p.Prime] (h7 : 7 ≤ p)
    (hr : 2 ≤ r) (c d : ℤ) (har : RowHarmonicData p c d)
    {A : Type*} [Ring A] [Algebra (ZMod (p^(3*r+3))) A] (a b f g : A)
    (q : ZMod (p^(3*r+3))) (hq : 4*q=1) :
    let M:=p^(3*r+3)
    let n:=p^r
    let N:ZMod M:=(p:ZMod M)^r
    let H:=order12 M p n
    let h:=2*q
    let b₀:=b-h • (a*a)
    ((List.range n).map (fun i=>fourJet (N*invTerm M p 1 i) a b f g)).prod-1 =
        N^3 • ((c:ZMod M) • (b₀-h • a)+H • localBracket a b) := by
  let : NeZero p:=⟨hp.out.ne_zero⟩
  dsimp only
  let M:=p^(3*r+3)
  let P:ZMod M:=p
  let N:=P^r
  let n:=p^r
  let h:=2*q
  have hh : 2*h=1 := by dsimp [h]; linear_combination hq
  let U:=inverseMoment M p n
  let H:=order12 M p n
  obtain ⟨E3,he⟩ := fullUnitExpansion p r r 1 h7 hr (by omega) le_rfl a b f g h hh
  simp only [one_mul,fourthCoeff_end p r h7 hr,add_zero] at he
  obtain ⟨err1,err2⟩ := harmonicInputs p r r 1 hp.out h7 (by omega) le_rfl c d har q hq
  simp only [one_mul,Nat.cast_pow] at err1 err2
  obtain ⟨hu,_⟩ := unscaledBounds P N q c d (U 1) (U 2) r dvd_rfl err1 err2
  exact localEndpoint P N c d h q (U 1) (U 2) H r a (b-h • (a*a)) (localBracket a b)
    E3 _ hr rfl hu (by dsimp [P,M]; rw [←Nat.cast_pow,ZMod.natCast_self]) err1 err2 he

end BalaTower
end

-- H2PartActualLocal
section
namespace BalaCubic
open BalaTower Matrix

noncomputable def matchedLocalError (p r : ℕ) (hp : p.Prime) (c d : ℤ)
    (ε q : ZMod (p^(3*r+3))) (j : ℕ) : Matrix (Fin 4) (Fin 4) (ZMod (p^(3*r+3))) :=
  let M:=p^(3*r+3)
  let i:=multipleIndex p j
  let J:=p*(j+1)
  let D:=signedFactorUnit p (3*r+3) r hp ε i
  let x:=towerWeight p (3*r+3) r i
  let a:=linearJet ε
  let b:=squareJet ε
  let f:=cubeJet ε
  let g:=fourthJet ε
  let h:=2*q
  let b₀:=b-h • (a*a)
  (c:ZMod M) • localG a b f g b₀ x h (D⁻¹).val+
  ((d:ZMod M)*(J:ZMod M)^2) • localG a b f g b₀ x q (D⁻¹).val+
  order12 M p J • (localBracket (localBracket a b) D.val*(D⁻¹).val)

theorem actualLocal (p r : ℕ) [hp : Fact p.Prime] (h7 : 7 ≤ p) (hr : 2 ≤ r)
    (c d : ℤ) (har : RowHarmonicData p c d) (ε q : ZMod (p^(3*r+3))) (hq : 4*q=1)
    (j : ℕ) (hj : j < p^(r-1)-1) :
    let i:=multipleIndex p j
    let D:=signedFactorUnit p (3*r+3) r hp.out ε
    let F:=unitPrefix p D i
    F.val*(D i).val*(F⁻¹).val*((D i)⁻¹).val-1=
      (p:ZMod (p^(3*r+3)))^(3*r) • matchedLocalError p r hp.out c d ε q j := by
  let i:=multipleIndex p j
  let J:=i+1
  let t:=J.factorization p
  let k:=ordCompl[p] J
  let D:=signedFactorUnit p (3*r+3) r hp.out ε
  let F:=unitPrefix p D i
  let x:=towerWeight p (3*r+3) r i
  have hi : J=p*(j+1) := multipleIndex_succ p hp.out.pos j
  have hn : p*p^(r-1)=p^r := by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have hil : i+1 < p^r := by
    change J < p^r
    rw [hi,←hn]; exact Nat.mul_lt_mul_of_pos_left (by omega) hp.out.pos
  have hpJ : p∣J := by rw [hi]; exact dvd_mul_right _ _
  have ht : 1 ≤ t := hp.out.factorization_pos_of_dvd (Nat.succ_ne_zero i) hpJ
  have htr : t < r := towerWeight_valuation_lt p r i hp.out hil
  have hJ : k*p^t=J := by rw [mul_comm]; exact Nat.ordProj_mul_ordCompl_eq_self J p
  have hF := actualUnitPrefix p (3*r+3) r i hp.out ε (by omega)
  have hD := signedFactor_value p (3*r+3) r hp.out ε i hil
  rw [transpose_cubic_jet] at hD
  have hNx := towerWeight_numerator p (3*r+3) r i hp.out (by omega) hil.le
  have hloc := unitProductLocal p r t (r-t) k h7 ht (by omega) (by omega) c d har
    (linearJet ε) (squareJet ε) (cubeJet ε) (fourthJet ε) F (D i) x q hq
    (by rw [hJ]; exact hF) hD (towerWeight_divisible p (3*r+3) r i) (by rw [hJ]; exact hNx)
  dsimp only at hloc
  rw [hJ,hi] at hloc
  simpa only [matchedLocalError,i,D,F,x,←pow_mul,Nat.mul_comm r 3] using hloc
end BalaCubic
end

-- H2AdjointJet
section
namespace BalaTower
variable {S A : Type*} [CommRing S] [Ring A] [Algebra S A]

def sandwich (a b : A) : Module.End S A where
  toFun y := a*y*b
  map_add' _ _ := by simp [mul_add,add_mul]
  map_smul' _ _ := by simp [Algebra.mul_smul_comm,Algebra.smul_mul_assoc]

def adjointFirst (a : A) : Module.End S A := sandwich a 1 - sandwich 1 a

def adjointSecond (a b : A) : Module.End S A :=
  sandwich b 1 - sandwich a a + sandwich 1 (a*a-b)

theorem adjointFirst_apply (a y : A) : adjointFirst (S:=S) a y=a*y-y*a := by
  simp [adjointFirst,sandwich]

theorem adjointSecond_apply (a b y : A) :
    adjointSecond (S:=S) a b y = b*y-a*y*a+y*(a*a-b) := by
  simp [adjointSecond,sandwich]

/-- Quadratic expansion of conjugation by a unit with a nilpotent parameter.
    The inverse is eliminated by multiplying on the right by the unit. -/
theorem adjointJet_apply (g : Aˣ) (x : S) (a b y : A) (hx : x^3=0)
    (hg : (g:A)=1+x • a+x^2 • b) :
    (g:A)*y*(↑g⁻¹:A) = y+x • (adjointFirst (S:=S) a y)+x^2 • (adjointSecond (S:=S) a b y) := by
  have hx4 : x^4=0 := by rw [show (4:ℕ)=3+1 by decide,pow_succ,hx,zero_mul]
  let w := y+x • (adjointFirst (S:=S) a y)+x^2 • (adjointSecond (S:=S) a b y)
  have hw : (g:A)*y=w*(g:A) := by
    simp only [hg,w,adjointFirst_apply,adjointSecond_apply,add_mul,mul_add,mul_sub,
      sub_mul,one_mul,mul_one,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
      smul_add,smul_sub,smul_smul,mul_assoc]
    match_scalars <;> ring_nf <;> simp [hx,hx4]
  change (g:A)*y*(↑g⁻¹:A)=w
  rw [hw,mul_assoc,Units.mul_inv,mul_one]

end BalaTower
end

-- H2PartIndividual
section
namespace BalaCubic
open Matrix BalaTower

theorem individualCorrections (p r : ℕ) [hp : Fact p.Prime] (hr : 2 ≤ r)
    (c d : ℤ) (ε q : ZMod (p^(3*r+3))) (hq : 4*q=1) :
    let π:=lowerProjection p r
    let a:=linearJet ε
    let b:=squareJet ε
    let C:=π.mapMatrix (localBracket a b)
    let E:=adjointFirst (S:=ZMod (p^3)) (π.mapMatrix a)
    let h:=π (2*q)
    ∃ U V U' V' W' W : Matrix (Fin 4) (Fin 4) (ZMod (p^3)), ∀ i < p^(r-1)-1,
      let x:=towerWeight p 3 (r-1) i
      let H:=order12 (p^3) p (p*(i+1))
      π.mapMatrix (matchedLocalError p r hp.out c d ε q i)=
        (c:ZMod (p^3)) • ((-3*h) • C+x • U+x^2 • V)+
        ((d:ZMod (p^3))*((p:ZMod (p^3))*((i+1:ℕ):ZMod (p^3)))^2) • (U'+x • V'+x^2 • W')+
        H • (x • (-E C)+x^2 • W) := by
  let π:=lowerProjection p r
  let a:=linearJet ε
  let b:=squareJet ε
  let f:=cubeJet ε
  let g:=fourthJet ε
  let h:=2*q
  have hh : 2*h=1 := by dsimp [h]; linear_combination hq
  let C:=localBracket a b
  obtain ⟨U,V,U',V',W',W,hjet⟩:=localJetCoefficients a b f g q h hh
  refine ⟨π.mapMatrix U,π.mapMatrix V,π.mapMatrix U',π.mapMatrix V',π.mapMatrix W',π.mapMatrix W,?_⟩
  intro i hi
  let j:=multipleIndex p i
  let x:=towerWeight p (3*r+3) (r-1) i
  let D:=signedFactorUnit p (3*r+3) r hp.out ε j
  have hD : (D:Matrix _ _ _)=localD a b f g x := factorAtMultiple p (3*r+3) r i hp.out (by omega) ε hi
  have hπ : π x=towerWeight p 3 (r-1) i := projectWeight p (3*r+3) 3 (r-1) i hp.out (by omega) (by omega)
  obtain ⟨v,hv⟩ := lowerWeightDvd p 3 (r-1) i hp.out hi
  have hx : (π x)^3=0 := by rw [hπ,hv,mul_pow,←Nat.cast_pow,ZMod.natCast_self,zero_mul]
  obtain ⟨j₁,j₂,j₃⟩:=hjet x D hD
  have hk := projectedCorrection π (c:ZMod (p^(3*r+3))) (d:ZMod (p^(3*r+3)))
    ((p*(i+1):ℕ):ZMod (p^(3*r+3))) (order12 (p^(3*r+3)) p (p*(i+1))) x h
    _ _ _ C U V U' V' W' (localBracket C a) W hx j₁ j₂ j₃
  have hbr : π.mapMatrix (localBracket C a)= -(adjointFirst (S:=ZMod (p^3)) (π.mapMatrix a) (π.mapMatrix C)) := by
    simp only [localBracket,adjointFirst_apply,map_sub,map_mul,neg_sub]
  have hm := projectOrder p (3*r+3) 3 (p*(i+1)) hp.out (by omega) (by omega)
  change π (order12 (p^(3*r+3)) p (p*(i+1)))=_ at hm
  dsimp only
  simpa only [matchedLocalError,weight_at_multiple p _ r i hp.out (by omega),map_intCast,map_natCast,Nat.cast_mul,map_mul,
    hπ,hbr,hm,π,a,b,f,g,h,D,x,j,C] using hk
end BalaCubic
end

-- H2PartMatrixProjection
section
namespace BalaTower
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_projected_multiple {M d : ℕ} [NeZero M] (hd : d∣M) (A : Matrix ι ι (ZMod M))
    (hA : (ZMod.castHom hd (ZMod d)).mapMatrix A = 1) :
    ∃ B : Matrix ι ι (ZMod M), A=1+(d:ZMod M) • B := by
  let f := ZMod.castHom hd (ZMod d)
  have hz : f.mapMatrix (A-1)=0 := by rw [map_sub,map_one,hA,sub_self]
  have he (i j:ι) : f ((A-1) i j)=0 := congrFun (congrFun hz i) j
  choose q hq using fun i j => multOfZeroProjection hd _ (he i j)
  refine ⟨fun i j => (q i j:ZMod M),?_⟩
  rw [add_comm]
  apply sub_eq_iff_eq_add.mp
  ext i j
  exact hq i j

theorem matrix_cofactor_eq {M d t : ℕ} [NeZero M] (hd : d∣M) (hm : M=d*t)
    (A B : Matrix ι ι (ZMod M)) (h : (ZMod.castHom hd (ZMod d)).mapMatrix A=
      (ZMod.castHom hd (ZMod d)).mapMatrix B) : (t:ZMod M) • A=(t:ZMod M) • B := by
  ext i j
  have he : ZMod.castHom hd (ZMod d) ((A i j)-(B i j))=0 := by
    rw [map_sub,sub_eq_zero]
    exact congrFun (congrFun h i) j
  have ht := times_cofactor M d t hd hm _ he
  simpa only [Matrix.smul_apply,smul_eq_mul,mul_sub,sub_eq_zero] using ht

theorem prefixErrors_map {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (xs : List (Aˣ × A)) :
    f (Perturb.prefixErrors xs) = Perturb.prefixErrors (xs.map (fun u =>
      (Units.map f.toMonoidHom u.1,f u.2))) := by
  induction xs with
  | nil => simp [Perturb.prefixErrors]
  | cons x xs ih =>
    obtain ⟨g,a⟩ := x
    simp [Perturb.prefixErrors,Perturb.conjugate,map_add,map_mul,ih,Units.coe_map]
end BalaTower
end

-- H2PartActualDecomp
section
namespace BalaCubic
open Matrix BalaTower

noncomputable def unmatchedEndError (p r : ℕ) (c : ℤ) (ε q : ZMod (p^(3*r+3))) :=
  let a:=linearJet ε
  let b:=squareJet ε
  let h:=2*q
  (c:ZMod (p^(3*r+3))) • (b-h • (a*a)-h • a)+
    order12 (p^(3*r+3)) p (p^r) • localBracket a b

theorem actualEnd (p r : ℕ) [hp : Fact p.Prime] (h7 : 7 ≤ p) (hr : 2 ≤ r)
    (c d : ℤ) (har : RowHarmonicData p c d) (ε q : ZMod (p^(3*r+3))) (hq : 4*q=1) :
    let D:=signedFactorUnit p (3*r+3) r hp.out ε
    (unitPrefix p D (p^r-1)).val-1=
      (p:ZMod (p^(3*r+3)))^(3*r) • unmatchedEndError p r c ε q := by
  dsimp only
  have hn:=pow_pos hp.out.pos r
  rw [actualUnitPrefix p (3*r+3) r (p^r-1) hp.out ε (by omega),Nat.sub_add_cancel (show 1 ≤ p^r by omega)]
  have ht := unitProductEnd p r h7 hr c d har (linearJet ε) (squareJet ε) (cubeJet ε) (fourthJet ε) q hq
  simpa only [unmatchedEndError,←pow_mul,Nat.mul_comm r 3] using ht

noncomputable def normalizedCorrection (p r : ℕ) (hp : p.Prime) (c d : ℤ)
    (ε q : ZMod (p^(3*r+3))) :=
  let D:=signedFactorUnit p (3*r+3) r hp ε
  let e:=matchedLocalError p r hp c d ε q
  Perturb.prefixErrors ((List.range (p^(r-1)-1)).map (fun j => (D (multipleIndex p j),e j)))+
    unmatchedEndError p r c ε q

theorem actualDecomposition (p r : ℕ) [hp : Fact p.Prime] (h7 : 7 ≤ p) (hr : 2 ≤ r)
    (c d : ℤ) (har : RowHarmonicData p c d) (ε q : ZMod (p^(3*r+3))) (hq : 4*q=1)
    (hb : (ZMod.castHom (pow_dvd_pow p (by omega : 3 ≤ 3*r+3)) (ZMod (p^3))).mapMatrix
      (ascendingCubic ε (towerWeight p (3*r+3) (r-1)) (p^(r-1)-1))=1) :
    ascendingCubic ε (towerWeight p (3*r+3) r) (p^r-1)-
      ascendingCubic ε (towerWeight p (3*r+3) (r-1)) (p^(r-1)-1)=
      (p:ZMod (p^(3*r+3)))^(3*r) • normalizedCorrection p r hp.out c d ε q := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  let D:=signedFactorUnit p (3*r+3) r hp.out ε
  let P:ZMod (p^(3*r+3)):=p
  let Q:=p^(r-1)
  have hn : p*Q=p^r := by dsimp [Q]; rw [←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have hl := actualMatchedProduct p (3*r+3) (r-1) hp.out ε
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hl
  obtain ⟨b,hb'⟩ := matrix_projected_multiple _ _ hb
  rw [Nat.cast_pow] at hb'
  have nil : P^(3*r+3)=0 := by dsimp [P]; rw [←Nat.cast_pow,ZMod.natCast_self]
  have hs : P^(3*r)*P^3=0 := by rw [←pow_add,nil]
  have ht : P^(3*r)*P^(3*r)=0 := by
    rw [←pow_add]
    exact pow_eq_zero_of_le (by omega : 3*r+3 ≤ 3*r+(3*r)) nil
  have ht' := exactMixedDefect p Q hp.out.pos (pow_pos hp.out.pos _) D (P^(3*r)) (P^3) ht hs
    (matchedLocalError p r hp.out c d ε q) b (unmatchedEndError p r c ε q)
    (by rw [hn]; exact actualEnd p r h7 hr c d har ε q hq)
    (hl.trans hb') (actualLocal p r h7 hr c d har ε q hq)
  rw [hn,actualFullProduct,hl] at ht'
  exact ht'
end BalaCubic
end

-- H2PrefixCollapse
section
namespace BalaTower
open Finset
variable {S A : Type*} [CommRing S] [Ring A] [Algebra S A]

theorem weightedDifference (P : ℕ → A) (n : ℕ) :
    ∑ i ∈ range n, (i+1) • (P (i+1)-P i) = n • P n - ∑ i ∈ range n, P i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,ih,smul_sub]
    simp only [succ_nsmul]
    abel

theorem prefixMomentCollapse (n : ℕ) (q : S) (P : ℕ → A) (x : ℕ → S) (a b : A)
    (hu : P n=1)
    (hweight : ∀ i < n, (i+1) • (P (i+1)-P i) =
      q • (P i*a+(x i • P i)*b))
    (hzero : ∑ i ∈ range n, x i • P i=0) :
    (∑ i ∈ range n, P i)*(1+q • a) = n • (1:A) := by
  have h := weightedDifference P n
  rw [sum_congr rfl (fun i hi => hweight i (mem_range.mp hi)),
    ←Finset.smul_sum,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,
    hzero,zero_mul,add_zero,hu] at h
  rw [mul_add,mul_one,Algebra.mul_smul_comm]
  rw [h]
  abel

theorem indexWeight (i : ℕ) (q x : S) (P a b : A) (hix : ((i+1:ℕ):S)*x=q) :
    (i+1) • (P*(1+x • a+x^2 • b)-P) = q • (P*a+(x • P)*b) := by
  subst q
  rw [←Nat.cast_smul_eq_nsmul S]
  simp only [mul_add,mul_one,Algebra.smul_mul_assoc, Algebra.mul_smul_comm,smul_add,
    smul_sub,smul_smul]
  match_scalars <;> ring

theorem finalCommutatorCollapse (S₀ e : A) (Q : S) (hS : S₀*(1+Q • e)=Q • (1:A)-1) :
    -S₀+Q • (1-S₀*e)=1 := by
  rw [mul_add,mul_one,Algebra.mul_smul_comm] at hS
  calc
    _ = Q • (1:A) - (S₀+Q • (S₀*e)) := by rw [smul_sub]; abel
    _ = 1 := by rw [hS]; abel

end BalaTower
end

-- H2FinishSum
section
namespace BalaTower
open Finset
variable {S A : Type*} [CommRing S] [Ring A] [Algebra S A]

theorem evaluatePrefixPolynomial (n : ℕ) (P : ℕ → A) (x : ℕ → S) (a b c : A)
    (h1 : ∑ i ∈ range n, x i • P i=0)
    (h2 : ∑ i ∈ range n, x i^2 • P i=0) :
    ∑ i ∈ range n, P i*(a+x i • b+x i^2 • c)=(∑ i ∈ range n,P i)*a := by
  simp only [mul_add,Algebra.mul_smul_comm,←Algebra.smul_mul_assoc,
      Finset.sum_add_distrib,←Finset.sum_mul,h1,h2,zero_mul,add_zero]

theorem correctedPrefix (z : S) (a b : A) (y : ℕ → S) (n : ℕ)
    (hz : z^3=0) (h2 : IsUnit (2:S))
    (hfirst : z*((List.range n).map y).sum=0)
    (hsecond : z^2*(((List.range n).map y).map (fun x=>x^2)).sum=0)
    (hix : ∀ i < n, ((i+1:ℕ):S)*(z*y i)=((n+1:ℕ):S)) :
    let P := rawPref (truncatedFactor z a b) y
    let Q := ((n+1:ℕ):S)
    let total := ∑ i ∈ range n, P i
    (-total + Q • (1-total*a)) = 1 := by
  dsimp only
  let P := rawPref (truncatedFactor z a b) y
  obtain ⟨hu,hs,_⟩ := momentPrefixZero z a b y n hz h2 hfirst hsecond
  have hdiff (i : ℕ) (hi : i < n) :
      (i+1) • (P (i+1)-P i)=((n+1:ℕ):S) • (P i*a+((z*y i) • P i)*b) := by
    change (i+1) • (rawPref _ _ (i+1)-P i)=_
    rw [rawPref_succ]
    simpa only [P,truncatedFactor,mul_pow] using indexWeight i ((n+1:ℕ):S) (z*y i) (P i) a b (hix i hi)
  have h := prefixMomentCollapse n ((n+1:ℕ):S) P (fun i => z*y i) a b hu hdiff hs
  apply finalCommutatorCollapse _ _ _
  rw [h,Nat.cast_smul_eq_nsmul,succ_nsmul]
  abel

end BalaTower
end

-- H2PrefixConcrete
section
namespace BalaTower
open Finset

theorem listRangeSum {S : Type*} [AddCommMonoid S] (f : ℕ → S) (n : ℕ) :
    ((List.range n).map f).sum=∑ i∈range n, f i := by
  induction n with
  | zero => simp
  | succ n h => simp [List.range_succ,sum_range_succ,h]

theorem actualPrefix {S A : Type*} [CommRing S] [Ring A] [Algebra S A]
    (z : S) (a b : A) (x : ℕ → S) (n : ℕ)
    (hz : z^3=0) (h2 : IsUnit (2:S)) (hx : ∀ i, z∣x i)
    (h1 : ∑ i∈range n,x i=0) (hs : ∑ i∈range n,(x i)^2=0)
    (hix : ∀ i < n,((i+1:ℕ):S)*x i=((n+1:ℕ):S)) :
    let D := fun s : S => (1:A)+s • a+s^2 • b
    let P := rawPref D x
    let total := ∑ i∈range n, P i
    P n=1 ∧ (∑ i∈range n,x i • P i)=0 ∧ (∑ i∈range n,x i^2 • P i)=0 ∧ (∀ c d e : A, (∑ i∈range n,P i*(c+x i • d+x i^2 • e))=total*c) ∧
      -total+((n+1:ℕ):S) • (1-total*a)=1 := by
  choose y hy using hx
  let D := fun s : S => (1:A)+s • a+s^2 • b
  have hP (i : ℕ) : rawPref D x i=rawPref (truncatedFactor z a b) y i := by
    simp only [rawPref,List.map_map]
    have h : D ∘ x=(truncatedFactor z a b) ∘ y := by
      funext k
      simp [Function.comp_def,D,hy k,truncatedFactor,mul_pow]
    rw [h]
  have hfirst : z*((List.range n).map y).sum=0 := by
    rw [listRangeSum,Finset.mul_sum]
    simpa only [←hy] using h1
  have hsecond : z^2*(((List.range n).map y).map (fun s=>s^2)).sum=0 := by
    simp only [List.map_map,listRangeSum,Finset.mul_sum,Function.comp_apply,←mul_pow,←hy]
    exact hs
  obtain ⟨hu,hw₁,hw₂⟩ := momentPrefixZero z a b y n hz h2 hfirst hsecond
  dsimp only
  change rawPref D x n=1 ∧ _
  have hα : ∑ i∈range n,x i • rawPref D x i=0 := by simpa only [hP,hy] using hw₁
  have hβ : ∑ i∈range n,x i^2 • rawPref D x i=0 := by simpa only [hP,hy,mul_pow] using hw₂
  refine ⟨(hP n).trans hu,hα,hβ,?_,?_⟩
  · intro c d e
    exact evaluatePrefixPolynomial n _ _ c d e hα hβ
  · have hh := correctedPrefix z a b y n hz h2 hfirst hsecond (by simpa only [←hy] using hix)
    simpa only [D,rawPref,List.map_map,Function.comp_def,truncatedFactor,hy,mul_pow] using hh

end BalaTower
end

-- H2PartAdjoint
section
namespace BalaTower.Perturb
variable {S A : Type*} [CommRing S] [Ring A] [Algebra S A]

def adjoint (g : Aˣ) : Module.End S A where
  toFun := conjugate g
  map_add' a b := by simp [conjugate,mul_add,add_mul]
  map_smul' s a := by simp [conjugate,Algebra.mul_smul_comm,Algebra.smul_mul_assoc]

theorem adjoint_apply (g : Aˣ) (u : A) : adjoint (S:=S) g u = conjugate g u := rfl

theorem adjoint_mul (g h : Aˣ) : adjoint (S:=S) (g*h)=adjoint g*adjoint h := by
  ext x
  change conjugate (g*h) x=conjugate g (conjugate h x)
  simp [conjugate,mul_assoc]

theorem prefixErrors_append (xs ys : List (Aˣ × A)) :
    prefixErrors (xs++ys)=prefixErrors xs+conjugate ((xs.map Prod.fst).prod) (prefixErrors ys) := by
  induction xs with
  | nil => simp [prefixErrors,conjugate]
  | cons x xs ih =>
    obtain ⟨g,a⟩ := x
    simp [prefixErrors,ih,conjugate,mul_add,add_mul,mul_assoc,add_assoc]

theorem rangeErrors (g : ℕ → Aˣ) (e : ℕ → A) (n : ℕ) :
    prefixErrors ((List.range n).map (fun i => (g i,e i)))=
      ∑ i∈Finset.range n,adjoint (S:=S) (((List.range i).map g).prod) (e i) := by
  induction n with
  | zero => simp [prefixErrors]
  | succ n ih =>
    rw [List.range_succ,List.map_append,prefixErrors_append,ih,Finset.sum_range_succ]
    simp [prefixErrors,adjoint_apply,conjugate,List.map_map,Function.comp_def]
end BalaTower.Perturb
end

-- H2PrefixAdjoint
section
namespace BalaTower
variable {S A : Type*} [CommRing S] [Ring A] [Algebra S A]

theorem adjointJet (g : Aˣ) (x : S) (a b : A) (hx : x^3=0)
    (hg : (g:A)=1+x • a+x^2 • b) :
    Perturb.adjoint (S:=S) g=1+x • adjointFirst a+x^2 • adjointSecond a b := by
  ext y
  exact adjointJet_apply g x a b y hx hg

theorem adjointOfPrefix (g : ℕ → Aˣ) (i : ℕ) :
    Perturb.adjoint (S:=S) (((List.range i).map g).prod)=
      ((List.range i).map (fun j => Perturb.adjoint (S:=S) (g j))).prod := by
  induction i with
  | zero => ext; simp [Perturb.adjoint,Perturb.conjugate]
  | succ i ih =>
    simpa only [List.range_succ,List.map_append,List.prod_append,List.map_cons,
      List.map_nil,List.prod_cons,List.prod_nil,mul_one,Perturb.adjoint_mul,ih]

end BalaTower
end

-- H2ActualAdjoint
section
namespace BalaTower
open Finset
variable {S A : Type*} [CommRing S] [Ring A] [Algebra S A]

/-- Work with the adjoint of the actual matched factors. Only in-range indices
    need satisfy the factor expansion and valuation, since the sequence is
    clamped to zero outside the prefix. -/
theorem actualAdjoints (n : ℕ) (g : ℕ → Aˣ) (x : ℕ → S) (z : S) (a b : A)
    (hz : z^3=0) (h2 : IsUnit (2:S)) (hx : ∀ i < n,z∣x i)
    (hg : ∀ i < n,(g i:A)=1+x i • a+x i^2 • b)
    (h1 : ∑ i∈range n,x i=0) (hs : ∑ i∈range n,(x i)^2=0)
    (hi : ∀ i < n,((i+1:ℕ):S)*x i=((n+1:ℕ):S)) :
    let F := fun i => Perturb.adjoint (S:=S) (((List.range i).map g).prod)
    let T := ∑ i∈range n,F i
    F n=1 ∧ (∑ i∈range n,x i • F i)=0 ∧ (∑ i∈range n,(x i)^2 • F i)=0 ∧
      -T+((n+1:ℕ):S) • (1-T*adjointFirst a)=1 ∧
      ∀ i < n,z^2 • F i=z^2 • (1:Module.End S A) := by
  let y := fun i => if i < n then x i else 0
  have hy (i : ℕ) (hh : i < n) : y i=x i := if_pos hh
  have hyd (i : ℕ) : z∣y i := by
    by_cases h : i < n
    · rw [hy i h]; exact hx i h
    · simp [y,h]
  let d := fun s : S => (1 : Module.End S A)+s • adjointFirst a+s^2 • adjointSecond a b
  let P := rawPref d y
  let F := fun i => Perturb.adjoint (S:=S) (((List.range i).map g).prod)
  have hP (i : ℕ) (hh : i ≤ n) : F i=P i := by
    dsimp only [F,P,rawPref]
    rw [adjointOfPrefix,List.map_map]
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j < n := lt_of_lt_of_le (List.mem_range.mp hj) hh
    obtain ⟨w,hw⟩ := hx j hj'
    have hnil : (x j)^3=0 := by rw [hw,mul_pow,hz,zero_mul]
    change _=d (y j)
    rw [hy j hj']
    exact adjointJet (g j) (x j) a b hnil (hg j hj')
  have hys (k : ℕ) : (∑ i∈range n,(y i)^k)=(∑ i∈range n,(x i)^k) :=
    Finset.sum_congr rfl (fun i h=>by rw [hy i (mem_range.mp h)])
  have hsum : (∑ i∈range n,P i)=(∑ i∈range n,F i) :=
    Finset.sum_congr rfl (fun i h=>(hP i (mem_range.mp h).le).symm)
  obtain ⟨hu,hv,hw,_,hc⟩ := actualPrefix z (adjointFirst (S:=S) a) (adjointSecond a b)
    y n hz h2 hyd (by simpa only [pow_one] using (hys 1).trans (by simpa only [pow_one] using h1))
    ((hys 2).trans hs) (fun i h=>by rw [hy i h]; exact hi i h)
  change P n=1 at hu
  change - (∑ i∈range n,P i)+_ • (1-(∑ i∈range n,P i)*adjointFirst a)=1 at hc
  rw [hsum] at hc
  refine ⟨(hP n le_rfl).trans hu,?_,?_,hc,?_⟩
  · rw [←hv]
    apply Finset.sum_congr rfl
    intro i hin
    change x i • F i=y i • P i
    rw [hy i (mem_range.mp hin),hP i (mem_range.mp hin).le]
  · rw [←hw]
    apply Finset.sum_congr rfl
    intro i hin
    change x i^2 • F i=y i^2 • P i
    rw [hy i (mem_range.mp hin),hP i (mem_range.mp hin).le]
  · intro i h
    change z^2 • F i=_
    rw [hP i h.le]
    exact scaledPrefix z hz _ _ y hyd i

end BalaTower
end

-- H2PartKernel
section
namespace BalaTower

theorem endpointPowerZero (p e k : ℕ) (h : e ≤ k) : (p:ZMod (p^e))^k=0 := by
  rw [←Nat.cast_pow,ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow p h

theorem killByPower (p e l t : ℕ) [NeZero p] (hl : l ≤ e) (ht : e ≤ l+t)
   (a : ZMod (p^e)) (ha : ZMod.castHom (pow_dvd_pow p hl) (ZMod (p^l)) a=0) :
   (p:ZMod (p^e))^t*a=0 := by
  obtain ⟨b,h⟩ := multOfZeroProjection _ _ ha
  rw [h,Nat.cast_pow,←mul_assoc,←pow_add,endpointPowerZero p e (t+l) (by omega),zero_mul]

theorem cutoffPowerZero (p e t k a : ℕ) (h : e ≤ t*a) :
     (((k*p^t:ℕ):ZMod (p^e)))^a=0 := by
  rw [Nat.cast_mul,mul_pow,Nat.cast_pow,←pow_mul,endpointPowerZero p e _ h,mul_zero]

theorem weightedCutoffKill (p e l t k a : ℕ) [NeZero p] (hl : l ≤ e) (h : e ≤ l+t*a)
    (b : ZMod (p^e)) (hb : ZMod.castHom (pow_dvd_pow p hl) (ZMod (p^l)) b=0) :
    (((k*p^t:ℕ):ZMod (p^e)))^a*b=0 := by
  rw [Nat.cast_mul,mul_pow,Nat.cast_pow,←pow_mul,mul_assoc,
    killByPower p e l (t*a) hl h b hb,mul_zero]
end BalaTower
end

-- H2OrderedLow
section
namespace BalaTower

/-- All local ordered errors have the same linear coefficient in the lower ring.
    Multiply by p before using the modular relation at p². -/
theorem orderedLocalLow (p j : ℕ) [NeZero p] (hp : p.Prime) {c d : ℤ}
    (ar : RowHarmonicData p c d) (Q x : ZMod (p^3))
    (hx : (p:ZMod (p^3))∣x) (hj : (j:ZMod (p^3))*x=Q) :
    order12 (p^3) p (j*p)*x=Q*order12 (p^3) p p := by
  have hs := ar.orderedScaling 1 j (by decide)
  simp only [pow_one,Nat.sub_self,pow_zero,Nat.mul_one] at hs
  let P : ZMod (p^3) := p
  let H := order12 (p^3) p (j*p)
  let H₀ := order12 (p^3) p p
  have h : P*(H-(j:ZMod (p^3))*H₀)=0 := by
    simpa only [pow_one] using killByPower p 3 2 1 (by decide) (by decide)
      (H-(j:ZMod (p^3))*H₀) (by
        simp only [H,H₀,map_sub,map_mul,map_natCast,projectOrder p 3 2 _ hp (by decide) (by decide)]
        exact sub_eq_zero.mpr hs)
  obtain ⟨w,hw⟩ := hx
  change H*x=Q*H₀
  rw [←hj,hw]
  change H*(P*w)=j*(P*w)*H₀
  linear_combination w*h

theorem orderedEndLow (p r : ℕ) (hp : p.Prime) (hr : 2 ≤ r)
    {c d : ℤ} (ar : RowHarmonicData p c d) :
    order12 (p^3) p (p^r)=(p:ZMod (p^3))^(r-1)*order12 (p^3) p p := by
  have h := ar.orderedScaling r 1 (by omega)
  simp only [one_mul,Nat.cast_pow] at h
  have h' := congrArg (ZMod.castHom (pow_dvd_pow p (show 3 ≤ r+1 by omega)) (ZMod (p^3))) h
  simpa only [map_mul,map_pow,map_natCast,projectOrder p (r+1) 3 _ hp (by omega) (by omega)] using h'

theorem orderedPrimeLow (p : ℕ) [NeZero p] (hp : p.Prime) {c d : ℤ}
    (ar : RowHarmonicData p c d) (Q h : ZMod (p^3)) (hQ : (p:ZMod (p^3))∣Q)
    (hh : 2*h=1) :
    Q*order12 (p^3) p p=3*h*(c:ZMod (p^3))*Q := by
  let P : ZMod (p^3) := p
  let H := order12 (p^3) p p
  have hk : P*(2*H-3*(c:ZMod (p^3)))=0 := by
    simpa only [pow_one] using killByPower p 3 2 1 (by decide) (by decide)
      (2*H-3*(c:ZMod (p^3))) (by
        simp only [H,map_sub,map_mul,map_ofNat,map_intCast,projectOrder p 3 2 _ hp (by decide) (by decide)]
        exact sub_eq_zero.mpr ar.orderedPrime)
  obtain ⟨w,hw⟩ := hQ
  rw [hw]
  change P*w*H=3*h*(c:ZMod (p^3))*(P*w)
  linear_combination w*h*hk-P*w*H*hh

end BalaTower
end

-- H2PartLowEvaluation
section
namespace BalaCubic
open BalaTower Matrix Finset

theorem lowEvaluation (p r : ℕ) [hp : Fact p.Prime] (h7 : 7 ≤ p) (hr : 2 ≤ r)
    (c d : ℤ) (har : RowHarmonicData p c d) (ε q : ZMod (p^(3*r+3))) (hq : 4*q=1) :
    let π:=lowerProjection p r
    let a:=linearJet ε
    let b:=squareJet ε
    let h:=2*q
    π.mapMatrix (normalizedCorrection p r hp.out c d ε q)=
      π.mapMatrix ((c:ZMod (p^(3*r+3))) •
        (b-h • (a*a)-h • a+(3*h) • localBracket a b)) := by
  letI : NeZero p:=⟨hp.out.ne_zero⟩
  let π:=lowerProjection p r
  let s:=r-1
  let n:=p^s-1
  let Q:ZMod (p^3):=(p:ZMod (p^3))^s
  let a:=linearJet ε
  let b:=squareJet ε
  let C:=π.mapMatrix (localBracket a b)
  let h:=2*q
  let H₀:=order12 (p^3) p p
  let H i:=order12 (p^3) p (p*(i+1))
  let Y:=π.mapMatrix (b-h • (a*a)-h • a)
  let g:=projectedFactor p r hp.out ε
  let E:=adjointFirst (S:=ZMod (p^3)) (π.mapMatrix a)
  let F i:=Perturb.adjoint (S:=ZMod (p^3)) (((List.range i).map g).prod)
  let x i:=if i < n then towerWeight p 3 s i else 0
  have xval (i) (hi:i < n) : x i=towerWeight p 3 s i := if_pos hi
  have hx (i) : (p:ZMod (p^3))∣x i := lowerWeightDvdClamp p 3 s i hp.out
  have hnil : (p:ZMod (p^3))^3=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  have hun (u : ℕ) (hu : 0 < u) (hb : u < p) : IsUnit (u:ZMod (p^3)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (by decide)).mpr (Nat.not_dvd_of_pos_of_lt hu hb)
  have h2 : IsUnit (2:ZMod (p^3)) := hun 2 (by decide) (by omega)
  have h6 : IsUnit (6:ZMod (p^3)) := hun 6 (by decide) (by omega)
  have hn : n+1=p^s := Nat.sub_add_cancel (pow_pos hp.out.pos _)
  have hqcast : ((n+1:ℕ):ZMod (p^3))=Q := by rw [hn,Nat.cast_pow]
  have hqdiv : (p:ZMod (p^3))∣Q := dvd_pow_self _ (by dsimp [s]; omega)
  have hix (i : ℕ) (hi : i < n) : ((i+1:ℕ):ZMod (p^3))*x i=((n+1:ℕ):ZMod (p^3)) := by
    rw [xval i hi,hqcast]; exact lowerWeightIndex p 3 s i hp.out (by decide) hi
  have hm (k : ℕ) (hk : k=1 ∨ k=2) : (∑i∈range n,(x i)^k)=0 :=
    (sum_congr rfl (fun i hi=>congrArg (fun v:ZMod (p^3)=>v^k) (xval i (mem_range.mp hi)))).trans
      (lowerWeightPowerSum p s k hp.out h7 hk)
  obtain ⟨_,hF1,hF2,collapse,hF⟩ := actualAdjoints n g x (p:ZMod (p^3)) (π.mapMatrix a) (π.mapMatrix b)
    hnil h2 (fun i _=>hx i) (fun i hi=>by rw [xval i hi]; exact actualFactorTwo p r i hp.out (by omega) ε hi)
    (by simpa only [pow_one] using hm 1 (Or.inl rfl)) (hm 2 (Or.inr rfl)) hix
  have hh : 2*h=1 := by dsimp [h]; linear_combination hq
  have hhπ : 2*π h=1 := by simpa only [map_mul,map_ofNat,map_one] using congrArg π hh
  obtain ⟨U,V,U',V',W',W,hj⟩ := individualCorrections p r hr c d ε q hq
  have hlocal (i : ℕ) (hi : i < n) : H i*x i=Q*H₀ := by
    dsimp only [H,H₀]
    rw [Nat.mul_comm p (i+1)]
    exact orderedLocalLow p (i+1) hp.out har Q (x i) (hx i) ((hix i hi).trans hqcast)
  have hend:=orderedPrimeLow p hp.out har Q (π h) hqdiv hhπ
  rw [hqcast] at collapse
  have htotal:=normalizedSum n F E x H (p:ZMod (p^3)) Q (c:ZMod (p^3)) (d:ZMod (p^3)) (π h) H₀
    C Y U V U' V' W' W hnil (fun i _ => hx i) hF h6 (by rw [hqcast]; exact hqdiv) hF1 hF2 hlocal hend collapse
  have he:=orderedEndLow p r hp.out hr har
  have hπH : π (order12 (p^(3*r+3)) p (p^r))=Q*H₀ :=
    (projectOrder p (3*r+3) 3 _ hp.out (by omega) (by omega)).trans he
  let z i:=π.mapMatrix (matchedLocalError p r hp.out c d ε q i)
  have hsum : (∑i∈range n,F i (z i))=∑i∈range n,F i
      ((c:ZMod (p^3)) • ((-3*π h) • C+x i • U+x i^2 • V)+
      ((d:ZMod (p^3))*((p:ZMod (p^3))*((i+1:ℕ):ZMod (p^3)))^2) • (U'+x i • V'+x i^2 • W')+
      H i • (x i • (-E C)+x i^2 • W)) := by
    apply sum_congr rfl
    intro i hi
    have hmem := mem_range.mp hi
    rw [xval i hmem]
    exact congrArg (F i) (hj i hmem)
  rw [←hsum] at htotal
  have hcor : π.mapMatrix (normalizedCorrection p r hp.out c d ε q)=
      (∑ i∈range n,F i (z i))+((c:ZMod (p^3)) • Y+(Q*H₀) • C) := by
    rw [normalizedCorrection,map_add,prefixErrors_map,List.map_map]
    change Perturb.prefixErrors ((List.range n).map (fun i=>(g i,z i)))+_=_
    rw [Perturb.rangeErrors (S:=ZMod (p^3)) g z n]
    dsimp only [unmatchedEndError]
    simp only [map_add,projectMatrix_smul,map_intCast,hπH]
    rfl
  change π.mapMatrix (normalizedCorrection p r hp.out c d ε q) = π.mapMatrix ((c:ZMod (p^(3*r+3))) •
    (b-h • (a*a)-h • a+(3*h) • localBracket a b))
  rw [hcor,htotal]
  simp only [projectMatrix_smul,map_add,map_mul,map_intCast,map_ofNat,smul_add,smul_smul]
  dsimp only [Y,C,a,b,h,π]
  module
end BalaCubic
end

-- H2PartLowerProduct
section
namespace BalaTower
open Finset

theorem actualLowerProduct {S A : Type*} [CommRing S] [Ring A] [Algebra S A]
    (n : ℕ) (g : ℕ → A) (x : ℕ → S) (z : S) (a b : A)
    (hz : z^3=0) (h2 : IsUnit (2:S)) (hx : ∀ i < n,z∣x i)
    (hg : ∀ i < n,g i=1+x i • a+x i^2 • b)
    (hs : ∑ i∈range n,x i=0) (hs2 : ∑ i∈range n,(x i)^2=0)
    (_hi : ∀ i < n,((i+1:ℕ):S)*x i=((n+1:ℕ):S)) : ((List.range n).map g).prod=1 := by
  classical
  let y i := if h : i < n then (hx i h).choose else 0
  have hy (i : ℕ) (h : i < n) : x i=z*y i := by simpa only [y,dif_pos h] using (hx i h).choose_spec
  have hRange (f : ℕ → S) (m : ℕ) : ((List.range m).map f).sum=∑ i∈range m,f i := by
    induction m with
    | zero => simp
    | succ m ih => simp [List.range_succ,sum_range_succ,ih]
  have hfirst : z*((List.range n).map y).sum=0 := by
    rw [hRange,Finset.mul_sum,←hs]
    exact sum_congr rfl (fun i hi => (hy i (mem_range.mp hi)).symm)
  have hsecond : z^2*(((List.range n).map y).map (fun t => t^2)).sum=0 := by
    rw [List.map_map,hRange,Finset.mul_sum,←hs2]
    apply sum_congr rfl
    intro i hi
    change z^2*y i^2=x i^2
    rw [←mul_pow,←hy i (mem_range.mp hi)]
  have hprod := lowerProduct z hz h2 a b ((List.range n).map y) hfirst hsecond
  rw [List.map_map] at hprod
  refine Eq.trans (congrArg List.prod (List.map_congr_left (l:=List.range n) ?_)) hprod
  intro i hi
  have h := List.mem_range.mp hi
  simp only [Function.comp_apply,←mul_pow,←hy i h]
  exact hg i h
end BalaTower
end

-- H2PartActualBaseline
section
namespace BalaCubic
open BalaTower Matrix

theorem actualBaseline (p r : ℕ) [hp : Fact p.Prime] (h7 : 7 ≤ p) (hr : 2 ≤ r)
    (ε : ZMod (p^(3*r+3))) :
    (lowerProjection p r).mapMatrix
      (ascendingCubic ε (towerWeight p (3*r+3) (r-1)) (p^(r-1)-1))=1 := by
  let : NeZero p:=⟨hp.out.ne_zero⟩
  let π:=lowerProjection p r
  let n:=p^(r-1)-1
  let x:=towerWeight p 3 (r-1)
  let g:=projectedFactor p r hp.out ε
  have hN : n+1=p^(r-1) := Nat.sub_add_cancel (by exact pow_pos hp.out.pos _)
  have h2 : IsUnit (2:ZMod (p^3)) := by
    change IsUnit ((2:ℕ):ZMod (p^3))
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (by decide : 0 < 3) (a:=2)).mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hix (i : ℕ) (hi : i < n) : ((i+1:ℕ):ZMod (p^3))*x i=((n+1:ℕ):ZMod (p^3)) := by
    rw [hN,Nat.cast_pow]; exact lowerWeightIndex p 3 (r-1) i hp.out (by decide) hi
  have hprod := actualLowerProduct n (fun i => (g i:Matrix (Fin 4) (Fin 4) (ZMod (p^3)))) x (p:ZMod (p^3))
    (π.mapMatrix (linearJet ε)) (π.mapMatrix (squareJet ε)) (by rw [←Nat.cast_pow,ZMod.natCast_self]) h2
    (fun i hi=>lowerWeightDvd p 3 (r-1) i hp.out hi) (fun i hi=>actualFactorTwo p r i hp.out (by omega) ε hi)
    (by simpa only [pow_one] using lowerWeightPowerSum p (r-1) 1 hp.out h7 (Or.inl rfl))
    (lowerWeightPowerSum p (r-1) 2 hp.out h7 (Or.inr rfl)) hix
  have hl := actualMatchedProduct p (3*r+3) (r-1) hp.out ε
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hl
  rw [←hl,map_list_prod,List.map_map]
  exact hprod
end BalaCubic
end

-- BridgeTransfer
section
open Polynomial PowerSeries
namespace BalaCubic
noncomputable def t : PowerSeries ℚ := PowerSeries.X*(1-PowerSeries.X)⁻¹
noncomputable def kernelPoly (n : ℕ) : ℚ[X] := ∑ k ∈ Finset.range (n+1),
  monomial k ((n.choose k : ℚ)*((n+k).choose k : ℚ))
theorem legBridge (n : ℕ) : OMA.S_oeis_a364118.legP n = aeval t (kernelPoly n) := by
  unfold OMA.S_oeis_a364118.legP kernelPoly
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [aeval_monomial]
  simp [t]
noncomputable def theta (g : PowerSeries ℚ) := PowerSeries.X * (PowerSeries.derivative ℚ g)
theorem thetaT : theta t=t*(1+t) := by
  let X : PowerSeries ℚ := PowerSeries.X
  let F : PowerSeries ℚ := 1-X
  have hd : PowerSeries.derivative ℚ F = -1 := by simp [F,X]
  unfold theta t
  change X*((PowerSeries.derivative ℚ) (X*F⁻¹))=X*F⁻¹*(1+X*F⁻¹)
  rw [Derivation.leibniz,PowerSeries.derivative_inv']
  simp only [X,PowerSeries.derivative_X,smul_eq_mul,hd]
  ring
theorem thetaEval (f : ℚ[X]) :
    theta (aeval t f) = aeval t (Polynomial.derivative f)*theta t := by
  unfold theta
  rw [Derivation.map_aeval]
  simp only [smul_eq_mul]
  ring

theorem kernelCoeff (n k : ℕ) : (kernelPoly n).coeff k =
    (n.choose k : ℚ)*((n+k).choose k : ℚ) := by
  classical
  by_cases h : k < n+1
  · simp [kernelPoly,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finset.mem_range,h]
  · have hn : n < k := by omega
    simp [kernelPoly,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finset.mem_range,h,Nat.choose_eq_zero_of_lt hn]

def coeffZ (n k : ℕ) : ℚ := (n.choose k : ℚ)*( (n+k).choose k : ℚ)
theorem coeffZrec (n k : ℕ) : ((k:ℚ)+1)^2*coeffZ n (k+1) =
    ((n:ℚ)-k)*(n+k+1)*coeffZ n k := by
  by_cases h : k ≤ n
  · have h1 := Nat.choose_succ_right_eq n k
    have h2 := Nat.add_one_mul_choose_eq (n+k) k
    have h1q := congrArg (fun n : ℕ => (n:ℚ)) h1
    have h2q := congrArg (fun n : ℕ => (n:ℚ)) h2
    push_cast [Nat.cast_sub h] at h1q h2q
    unfold coeffZ
    rw [show n+(k+1)=n+k+1 by omega]
    calc
     _ = ((n.choose (k+1):ℚ)*((k:ℚ)+1)) *
       (((n+k+1).choose (k+1):ℚ)*((k:ℚ)+1)) := by ring
     _ = _ := by rw [h1q,←h2q]; ring
  · simp [coeffZ,Nat.choose_eq_zero_of_lt (show n < k by omega),
        Nat.choose_eq_zero_of_lt (show n < k+1 by omega)]

theorem legendreODE {f : ℚ[X]} (n : ℕ) (rec : ∀ k : ℕ,
    ((k:ℚ)+1)^2*f.coeff (k+1)=((n:ℚ)-k)*(n+k+1)*f.coeff k) :
    Polynomial.derivative (Polynomial.X*(1+Polynomial.X)*Polynomial.derivative f) = Polynomial.C ((n:ℚ)*(n+1))*f := by
  ext k
  rw [Polynomial.coeff_derivative,show (Polynomial.X*(1+Polynomial.X)*Polynomial.derivative f : ℚ[X]) =
    Polynomial.X * Polynomial.derivative f + Polynomial.X*(Polynomial.X*Polynomial.derivative f) by ring, coeff_add,
    Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
  cases k with
  | zero =>
    simpa [Polynomial.coeff_derivative] using rec 0
  | succ k =>
    rw [Polynomial.coeff_X_mul,Polynomial.coeff_derivative,Polynomial.coeff_derivative]
    have h := rec (k+1)
    push_cast at *
    linear_combination h

theorem kernelODE (n : ℕ) : Polynomial.derivative
    (Polynomial.X*(1+Polynomial.X)*Polynomial.derivative (kernelPoly n)) =
    Polynomial.C ((n:ℚ)*(n+1))*kernelPoly n := by
  apply legendreODE
  intro k
  simpa only [kernelCoeff,coeffZ] using coeffZrec n k

theorem catalogueODE (n : ℕ) : theta (theta (OMA.S_oeis_a364118.legP n)) =
    PowerSeries.C ((n:ℚ)*(n+1)) * t * (1+t) * OMA.S_oeis_a364118.legP n := by
  rw [legBridge]
  let D := Polynomial.X * (1+Polynomial.X) * Polynomial.derivative (kernelPoly n)
  have hD : theta (aeval t (kernelPoly n)) = aeval t D := by
    rw [thetaEval,thetaT]
    simp only [D,map_mul,map_add,map_one,aeval_X]
    ring
  rw [hD,thetaEval,show Polynomial.derivative D = _ from kernelODE n,thetaT,map_mul,aeval_C]
  rw [PowerSeries.algebraMap_eq]
  ring
theorem theta_mul (f g : PowerSeries ℚ) :
    theta (f*g)=theta f*g+f*theta g := by
  unfold theta
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

theorem cubicSystem (g h t : PowerSeries ℚ) (z : ℚ)
    (h0 : theta g = PowerSeries.C z*(h+t*g)) (h1 : theta h = PowerSeries.C z*t*(g-h)) :
    theta (g^3) = PowerSeries.C z*(3*g^2*h+3*t*g^3) ∧
    theta (g^2*h) = PowerSeries.C z*(2*g*h^2+t*(g^3+g^2*h)) ∧
    theta (g*h^2) = PowerSeries.C z*(h^3+t*(2*g^2*h-g*h^2)) ∧
    theta (h^3) = PowerSeries.C z*t*(3*g*h^2-3*h^3) := by
  simp only [pow_succ, pow_zero, one_mul, theta_mul,h0,h1]
  refine ⟨by ring,by ring,by ring,by ring⟩
theorem reduceOrder (z : ℚ) (hz : z ≠ 0) (t g : PowerSeries ℚ)
    (ht : theta t=t*(1+t))
    (hg : theta (theta g) = PowerSeries.C z*(PowerSeries.C z+1)*t*(1+t)*g) :
    let h := PowerSeries.C z⁻¹*theta g-t*g
    theta g = PowerSeries.C z*(h+t*g) ∧ theta h = PowerSeries.C z*t*(g-h) := by
  dsimp only
  have hi : PowerSeries.C z*PowerSeries.C z⁻¹ = (1:PowerSeries ℚ) := by rw [←map_mul,mul_inv_cancel₀ hz,map_one]
  have hi' : PowerSeries.C z⁻¹*PowerSeries.C z = (1:PowerSeries ℚ) := by rw [mul_comm,hi]
  have hh (a b : PowerSeries ℚ) : theta (a-b)=theta a-theta b := by simp [theta,mul_sub]
  have hconst : theta (PowerSeries.C z⁻¹) = 0 := by simp [theta]
  constructor
  · rw [sub_add_cancel,←mul_assoc,hi,one_mul]
  · rw [hh,theta_mul,theta_mul,hconst,hg,ht]
    linear_combination t*theta g*(hi) + (PowerSeries.C z+1)*t*(1+t)*g*(hi')
theorem catalogueFirstOrder (n : ℕ) (z : ℚ) (hz : z ≠ 0)
    (hparam : (n:ℚ)*(n+1) = z*(z+1)) :
    let g := OMA.S_oeis_a364118.legP n
    let h := PowerSeries.C z⁻¹*theta g-t*g
    theta g=PowerSeries.C z*(h+t*g) ∧ theta h=PowerSeries.C z*t*(g-h) := by
  apply reduceOrder z hz t _ thetaT
  rw [catalogueODE, hparam,map_mul,map_add,map_one]
theorem coeffShift (g : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff (k+1) (PowerSeries.X*g) = PowerSeries.coeff k g := by
  simpa only [pow_one, mul_comm g] using coeff_mul_X_pow g 1 k

theorem coeffEuler (g : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff (k+1) (theta g) = (k+1:ℚ)*PowerSeries.coeff (k+1) g := by
  rw [theta,coeffShift,PowerSeries.coeff_derivative,mul_comm]

theorem coeffPrefix (g : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k ((1-PowerSeries.X)⁻¹*g) = ∑ i ∈ Finset.range (k+1), PowerSeries.coeff i g := by
  let f := (1-PowerSeries.X)⁻¹*g
  have hf : (1-PowerSeries.X)*f=g := by
    dsimp [f]; rw [←mul_assoc,PowerSeries.mul_inv_cancel,one_mul]; simp
  induction k with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ k ih =>
    rw [Finset.sum_range_succ,←ih]
    change PowerSeries.coeff (k+1) f=PowerSeries.coeff k f+PowerSeries.coeff (k+1) g
    have hh := congrArg (PowerSeries.coeff (k+1)) hf
    rw [sub_mul,one_mul,map_sub,coeffShift] at hh
    linarith

theorem coeffT (g : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff (k+1) (t*g) = ∑ i ∈ Finset.range (k+1), PowerSeries.coeff i g := by
  rw [t,mul_assoc,coeffShift,coeffPrefix]

theorem coefficientStep (z : ℚ) (g a b : PowerSeries ℚ)
    (h : theta g = PowerSeries.C z*(a+t*b)) (k : ℕ) :
    (k+1:ℚ)*PowerSeries.coeff (k+1) g = z*(PowerSeries.coeff (k+1) a+∑ i ∈ Finset.range (k+1), PowerSeries.coeff i b) := by
  rw [←coeffEuler,h,PowerSeries.coeff_C_mul,map_add,coeffT]

theorem catalogueConstant (n : ℕ) : constantCoeff (OMA.S_oeis_a364118.legP n)=1 := by
  classical
  unfold OMA.S_oeis_a364118.legP
  simp only [map_sum,map_mul,map_pow,constantCoeff_X,zero_mul]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b hb hb0
    simp [zero_pow hb0]
  · simp

theorem cataloguePartial (n : ℕ) :
    OMA.S_oeis_a364118.u n =
      ∑ i ∈ Finset.range (n+1), PowerSeries.coeff i (OMA.S_oeis_a364118.legP n^3) := by
  exact coeffPrefix _ _

theorem cubicCatalogue (n : ℕ) (z : ℚ) (hz : z ≠ 0)
    (hparam : (n:ℚ)*(n+1)=z*(z+1)) :
    let g := OMA.S_oeis_a364118.legP n
    let h := PowerSeries.C z⁻¹*theta g-t*g
    constantCoeff g = 1 ∧ constantCoeff h = 0 ∧
    theta (g^3)=PowerSeries.C z*(3*g^2*h+3*t*g^3) ∧
    theta (g^2*h)=PowerSeries.C z*(2*g*h^2+t*(g^3+g^2*h)) ∧
    theta (g*h^2)=PowerSeries.C z*(h^3+t*(2*g^2*h-g*h^2)) ∧
    theta (h^3)=PowerSeries.C z*t*(3*g*h^2-3*h^3) := by
  dsimp only
  obtain ⟨hg,hh⟩ := catalogueFirstOrder n z hz hparam
  refine ⟨catalogueConstant n,?_,cubicSystem _ _ t z hg hh⟩
  simp [theta,t]

noncomputable def legendrePrefixSum (k : ℕ) : ℚ⟦X⟧ →ₗ[ℚ] ℚ := ∑ i ∈ Finset.range (k+1), PowerSeries.coeff i

theorem prefix_spec (k : ℕ) (g : ℚ⟦X⟧) :
    legendrePrefixSum k g = ∑ i ∈ Finset.range (k+1), PowerSeries.coeff i g := by
  simp [legendrePrefixSum,LinearMap.sum_apply]

theorem prefix_step (z : ℚ) (k : ℕ) (g a b : ℚ⟦X⟧)
    (h : theta g = PowerSeries.C z*(a+t*b)) :
    PowerSeries.coeff (k+1) g =
     z/((k:ℚ)+1)*(PowerSeries.coeff (k+1) a + legendrePrefixSum k b) := by
  have he := coefficientStep z g a b h k
  rw [prefix_spec]
  have hp : (k:ℚ)+1≠0 := by positivity
  field_simp
  linear_combination he

noncomputable def transfer (w : ℚ) (S : Fin 4 → ℚ) : Fin 4 → ℚ :=
  let c3 := w*(3*S 2-3*S 3)
  let c2 := w*(c3+2*S 1-S 2)
  let c1 := w*(2*c2+S 0+S 1)
  let c0 := w*(3*c1+3*S 0)
  ![S 0+c0,S 1+c1,S 2+c2,S 3+c3]

noncomputable def states (g h : ℚ⟦X⟧) (k : ℕ) : Fin 4 → ℚ :=
  ![legendrePrefixSum k (g^3),legendrePrefixSum k (g^2*h),legendrePrefixSum k (g*h^2),legendrePrefixSum k (h^3)]

theorem prefix_succ (k : ℕ) (f : ℚ⟦X⟧) : legendrePrefixSum (k+1) f = legendrePrefixSum k f + PowerSeries.coeff (k+1) f := by
  rw [prefix_spec,prefix_spec,Finset.sum_range_succ]

theorem states_step {g h : ℚ⟦X⟧} {z : ℚ}
    (hg : theta g = PowerSeries.C z*(h+t*g))
    (hh : theta h = PowerSeries.C z*t*(g-h)) (k : ℕ) :
    states g h (k+1) = transfer (z/((k:ℚ)+1)) (states g h k) := by
  obtain ⟨h0,h1,h2,h3⟩ := cubicSystem _ _ t _ hg hh
  let y0 := g^3
  let y1 := g^2*h
  let y2 := g*h^2
  let y3 := h^3
  let c := PowerSeries.coeff (R := ℚ) (k+1)
  let s := legendrePrefixSum k
  let w := z/((k:ℚ)+1)
  have step (f a b : ℚ⟦X⟧) (hf : theta f=PowerSeries.C z*(a+t*b)) :
      c f=w*(c a+s b) := prefix_step z k f a b hf
  have thr (L : ℚ⟦X⟧ →ₗ[ℚ] ℚ) (f : ℚ⟦X⟧) : L (3*f)=3*L f := by
    rw [show 3*f=f+f+f by ring, map_add,map_add]; ring
  have two (L : ℚ⟦X⟧ →ₗ[ℚ] ℚ) (f : ℚ⟦X⟧) : L (2*f)=2*L f := by
    rw [show 2*f=f+f by ring, map_add]; ring
  have c0 := step y0 (3*y1) (3*y0) (by rw [h0]; dsimp [y0,y1]; ring)
  have c1 := step y1 (2*y2) (y0+y1) (by rw [h1]; dsimp [y0,y1,y2]; ring)
  have c2 := step y2 y3 (2*y1-y2) (by rw [h2]; dsimp [y1,y2,y3]; ring)
  have c3 := step y3 0 (3*y2-3*y3) (by rw [h3]; dsimp [y2,y3]; ring)
  simp only [thr,two,map_add,map_sub,map_zero,zero_add] at c0 c1 c2 c3
  dsimp [c,s,w,y0,y1,y2,y3] at c0 c1 c2 c3
  funext i
  fin_cases i <;> simp [states,transfer,prefix_succ,c0,c1,c2,c3] <;> ring_nf <;> simp
noncomputable def orbit (z : ℚ) : ℕ → Fin 4 → ℚ
  | 0 => ![1,0,0,0]
  | k+1 => transfer (z/((k:ℚ)+1)) (orbit z k)

theorem catalogueOrbit (n : ℕ) (z : ℚ) (hz : z ≠ 0)
    (hparam : (n:ℚ)*(n+1)=z*(z+1)) :
    OMA.S_oeis_a364118.u n = orbit z n 0 := by
  let g := OMA.S_oeis_a364118.legP n
  let h := PowerSeries.C z⁻¹*theta g-t*g
  obtain ⟨hg,hh⟩ := catalogueFirstOrder n z hz hparam
  have hstates : ∀ k, states g h k=orbit z k := by
    intro k
    induction k with
    | zero =>
      obtain ⟨gc,hc,_⟩ := cubicCatalogue n z hz hparam
      change constantCoeff g = 1 at gc
      change constantCoeff h = 0 at hc
      simp [states,prefix_spec,orbit,coeff_zero_eq_constantCoeff,gc,hc]
    | succ k ih =>
      rw [states_step (g := g) (h := h) hg hh,ih]; rfl
  calc
    OMA.S_oeis_a364118.u n = legendrePrefixSum n (g^3) := by rw [cataloguePartial,prefix_spec]
    _ = states g h n 0 := rfl
    _ = _ := congrFun (hstates n) 0

theorem catalogueOrbitPlus (L : ℕ) (h : 0 < L) :
    OMA.S_oeis_a364118.u L = orbit (L:ℚ) L 0 := by
  exact catalogueOrbit L _ (by positivity) rfl

theorem catalogueOrbitMinus (L : ℕ) (h : 0 < L) :
    OMA.S_oeis_a364118.u (L-1) = orbit (-(L:ℚ)) (L-1) 0 := by
  apply catalogueOrbit
  · have : (L:ℚ) ≠ 0 := by positivity
    exact neg_ne_zero.mpr this
  · rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
    ring
end BalaCubic
end

-- BridgeInteger
section
namespace BalaCubic
open PowerSeries
open OMA.S_oeis_a364118

theorem uIntegral (n : ℕ) : ∃ z : ℤ, u n = (z : ℚ) := by
  let f := Int.castRingHom ℚ
  let G := invUnitsSub (1 : ℤˣ)
  let L : PowerSeries ℤ := ∑ k ∈ Finset.range (n + 1),
    (((n.choose k) * ((n + k).choose k) : ℕ) : PowerSeries ℤ) * (X * G)^k
  have hG : map f G = (1 - (X : PowerSeries ℚ))⁻¹ := by
    apply (eq_inv_iff_mul_eq_one (by simp)).2
    have h : G * (1 - X) = 1 := by simpa [G] using (invUnitsSub_mul_sub (1 : ℤˣ))
    simpa using congrArg (map f) h
  have hL : map f L = legP n := by simp [L,legP,hG]
  refine ⟨coeff n (G*L^3), ?_⟩
  change coeff n ((1-X)⁻¹*(legP n)^3) = f (coeff n (G*L^3))
  rw [← coeff_map, map_mul (map f), map_pow (map f), hL, hG]

end BalaCubic
end

-- BridgeWitness
section
namespace BalaCubic

theorem liftPairedDefects (p d q : ℕ) (U V U₀ V₀ : ℤ) (K : ZMod (p^(d+q)))
    (hK : (p : ZMod (p^(d+q)))^d ∣ K)
    (hU : (U : ZMod (p^(d+q))) = U₀+33*K)
    (hV : (V : ZMod (p^(d+q))) = V₀+9*K) :
    ∃ j x y : ℤ, U-U₀=(p:ℤ)^d*(33*j+(p:ℤ)^q*x) ∧
      V-V₀=(p:ℤ)^d*(9*j+(p:ℤ)^q*y) := by
  obtain ⟨residue,hresidue⟩ := hK
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective residue
  rw [hresidue] at hU hV
  have liftOne (A B c : ℤ)
      (h : (A : ZMod (p^(d+q))) = B+c*((p:ZMod (p^(d+q)))^d*j)) :
      ∃ x : ℤ, A-B=(p:ℤ)^d*(c*j+(p:ℤ)^q*x) := by
    have he : ((B+c*((p:ℤ)^d*j):ℤ):ZMod (p^(d+q))) = (A : ZMod (p^(d+q))) := by
      push_cast
      exact h.symm
    obtain ⟨x,hx⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
    push_cast at hx
    rw [pow_add] at hx
    exact ⟨x,by linear_combination hx⟩
  obtain ⟨x,hx⟩ := liftOne U U₀ 33 (by simpa using hU)
  obtain ⟨y,hy⟩ := liftOne V V₀ 9 (by simpa using hV)
  exact ⟨j,x,y,hx,hy⟩

theorem liftPrimeDefects (p : ℕ) (U V : ℤ) (K : ZMod (p^5))
    (hK : (p : ZMod (p^5))^3 ∣ K)
    (hU : (U : ZMod (p^5)) = 7+33*K)
    (hV : (V : ZMod (p^5)) = 1+9*K) :
    ∃ j x y : ℤ, U-7=(p:ℤ)^3*(33*j+(p:ℤ)^2*x) ∧
      V-1=(p:ℤ)^3*(9*j+(p:ℤ)^2*y) :=
  liftPairedDefects p 3 2 U V 7 1 K hK (by simpa using hU) (by simpa using hV)

end BalaCubic
end

-- H2RowLift
section
namespace BalaCubic
open OMA.S_oeis_a364118

theorem towerOrbitGeneric (z : ℚ) (k : ℕ) :
    orbit z k = modOrbit z (fun j => ((j+1:ℕ):ℚ)⁻¹) k := by
  induction k with
  | zero => rfl
  | succ j h =>
    rw [orbit,h,modOrbit]
    change modTransfer (z/((j:ℚ)+1)) _ = modTransfer (z*((j+1:ℕ):ℚ)⁻¹) _
    simp [div_eq_mul_inv]

def towerU (p e r : ℕ) : ZMod (p^e) :=
  modTransfer 1 (modOrbit 1 (towerWeight p e r) (p^r-1)) 0

def towerV (p e r : ℕ) : ZMod (p^e) :=
  modOrbit (-1) (towerWeight p e r) (p^r-1) 0

theorem towerEndpoints_reduce (p e r : ℕ) (hp : p.Prime) (he : 0 < e) :
    Reduces (u (p^r)) (towerU p e r) ∧ Reduces (u (p^r-1)) (towerV p e r) := by
  have hn : 0 < p^r := pow_pos hp.pos _
  have hN : (p^r-1)+1=p^r := Nat.sub_add_cancel (by omega)
  have hw : (p:ℚ)^r/(((p^r-1:ℕ):ℚ)+1)=1 := by
    have heq : (((p^r-1:ℕ):ℚ)+1)=(p:ℚ)^r := by exact_mod_cast hN
    rw [heq,div_self (pow_ne_zero r (by exact_mod_cast hp.ne_zero))]
  constructor
  · rw [catalogueOrbitPlus (p^r) hn,Nat.cast_pow]
    have hend : orbit ((p:ℚ)^r) (p^r) =
        transfer 1 (orbit ((p:ℚ)^r) (p^r-1)) := by
      calc
        _ = orbit ((p:ℚ)^r) ((p^r-1)+1) := congrArg _ hN.symm
        _ = _ := by rw [orbit,hw]
    rw [hend,towerOrbitGeneric]
    apply Reduces.transfer (by simpa using (Reduces.ofInt (R:=ZMod (p^e)) 1))
    intro i
    simpa only [Int.cast_one,one_mul] using
      signedOrbit_reduces p e r (p^r-1) hp he (by omega) 1 i
  · rw [catalogueOrbitMinus (p^r) hn,Nat.cast_pow,towerOrbitGeneric]
    simpa only [towerV,Int.cast_neg,Int.cast_one,neg_one_mul] using
      signedOrbit_reduces p e r (p^r-1) hp he (by omega) (-1) 0

theorem liftTowerDefects (p r : ℕ) (hp : p.Prime)
    (K : ZMod (p^(3*r+3))) (hK : (p:ZMod (p^(3*r+3)))^(3*r) ∣ K)
    (hU : towerU p (3*r+3) r = towerU p (3*r+3) (r-1)+33*K)
    (hV : towerV p (3*r+3) r = towerV p (3*r+3) (r-1)+9*K) :
    ∃ j a b : ℤ,
      u (p^r)-u (p^(r-1))=(p:ℚ)^(3*r)*(33*j+(p:ℚ)^3*a) ∧
      u (p^r-1)-u (p^(r-1)-1)=(p:ℚ)^(3*r)*(9*j+(p:ℚ)^3*b) := by
  obtain ⟨U,hu⟩ := uIntegral (p^r)
  obtain ⟨U₀,hu₀⟩ := uIntegral (p^(r-1))
  obtain ⟨V,hv⟩ := uIntegral (p^r-1)
  obtain ⟨V₀,hv₀⟩ := uIntegral (p^(r-1)-1)
  have he : 0 < 3*r+3 := by omega
  obtain ⟨hru,hrv⟩ := towerEndpoints_reduce p (3*r+3) r hp he
  obtain ⟨hru₀,hrv₀⟩ := towerEndpoints_reduce p (3*r+3) (r-1) hp he
  rw [hu] at hru
  rw [hu₀] at hru₀
  rw [hv] at hrv
  rw [hv₀] at hrv₀
  rw [hru.eq_int,hru₀.eq_int] at hU
  rw [hrv.eq_int,hrv₀.eq_int] at hV
  obtain ⟨j,a,b,ha,hb⟩ := liftPairedDefects p (3*r) 3 U V U₀ V₀ K hK hU hV
  rw [hu,hu₀,hv,hv₀]
  exact ⟨j,a,b,by exact_mod_cast ha,by exact_mod_cast hb⟩

end BalaCubic
end

-- H2PartReadout
section
namespace BalaCubic
open Matrix

theorem pairedAscendingDefects (p r : ℕ) (K : ZMod (p^(3*r+3)))
    (h : ∀ e : ZMod (p^(3*r+3)), e=1 ∨ e= -1 →
      ascendingCubic e (towerWeight p (3*r+3) r) (p^r-1)=
        ascendingCubic e (towerWeight p (3*r+3) (r-1)) (p^(r-1)-1)+K • (cubicL e)ᵀ) :
    towerU p (3*r+3) r=towerU p (3*r+3) (r-1)+33*K ∧
    towerV p (3*r+3) r=towerV p (3*r+3) (r-1)+9*K := by
  let R := ZMod (p^(3*r+3))
  have hplus := endpoint_of_ascending (1:R) K _ _ _ _ (h _ (Or.inl rfl))
  have hminus := endpoint_of_ascending (-1:R) K _ _ _ _ (h _ (Or.inr rfl))
  obtain ⟨hA,hB⟩ := cubicEndpoints (R:=R)
  constructor
  · simp only [towerU,modTransfer_eq_matrix,hplus,Matrix.mulVec_add,Matrix.mulVec_smul,
      Matrix.mulVec_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [hA,mul_comm K]
  · simp only [towerV,hminus,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [hB,mul_comm K]
end BalaCubic
end

-- H2PartNormalizedReadout
section
namespace BalaCubic
open Matrix

/-- Lift only the normalized matrix congruence modulo p³; the upper powers
are restored after the reduction, so no inverse of p is used. -/
theorem transportFromNormalized (p r : ℕ) [NeZero p] (c : ℤ) (e h : ZMod (p^(3*r+3)))
    (he : e^2=1) (hh : 2*h=1) (T : Matrix (Fin 4) (Fin 4) (ZMod (p^(3*r+3))))
    (hd : ascendingCubic e (towerWeight p (3*r+3) r) (p^r-1)-
        ascendingCubic e (towerWeight p (3*r+3) (r-1)) (p^(r-1)-1)=
      (p:ZMod (p^(3*r+3)))^(3*r) • T)
    (hc : let π:=ZMod.castHom (pow_dvd_pow p (by omega : 3 ≤ 3*r+3)) (ZMod (p^3))
      let a:=linearJet e
      let b:=squareJet e
      π.mapMatrix T=π.mapMatrix ((c:ZMod (p^(3*r+3))) •
        (b-h • (a*a)-h • a+(3*h) • (a*b-b*a)))) :
    ascendingCubic e (towerWeight p (3*r+3) r) (p^r-1)=
      ascendingCubic e (towerWeight p (3*r+3) (r-1)) (p^(r-1)-1)+
      ((p:ZMod (p^(3*r+3)))^(3*r)*((c:ZMod (p^(3*r+3)))*(-h))) • (cubicL e)ᵀ := by
  dsimp only at hc
  have hZ := BalaTower.matrix_cofactor_eq (M:=p^(3*r+3)) (d:=p^3) (t:=p^(3*r))
    (pow_dvd_pow p (by omega)) (by rw [pow_add,mul_comm]) _ _ hc
  rw [Nat.cast_pow,normalized_cubic_jet e h he hh,smul_smul,smul_smul] at hZ
  rw [mul_assoc] at hZ
  exact (sub_eq_iff_eq_add.mp (hd.trans hZ)).trans (add_comm _ _)

end BalaCubic
end

-- H2PartFirstFourth
section
namespace BalaTower

theorem mirrorFour {A : Type*} [CommRing A] (n : A) (hn : n^4=0) (x y : Aˣ)
    (hm : (x:A)+(y:A)=n) :
    (↑(y⁻¹):A)+(↑(x⁻¹):A) = -n*(↑(x⁻¹):A)^2-n^2*(↑(x⁻¹):A)^3-n^3*(↑(x⁻¹):A)^4 := by
  apply y.isUnit.mul_left_cancel
  rw [mul_add,show (y:A) * ↑(y⁻¹) =1 from y.val_inv]
  let v : A := ↑(x⁻¹)
  have hxi : (x:A)*v=1 := x.val_inv
  have hy : (y:A) = n-(x:A) := by linear_combination hm
  rw [hy]
  change 1+(n-(x:A))*v=(n-(x:A))*(-n*v^2-n^2*v^3-n^3*v^4)
  linear_combination -(1+n*v+n^2*v^2+n^3*v^3)*hxi+v^4*hn

/-- At cutoffs k·n with n a positive prime power, reflection reduces
the first moment to the second moment through precision n⁴. -/
theorem firstFromSecond (p r k : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (hr : 0 < r) :
    let n := p^r
    let J := k*n
    2*inverseMoment (n^4) p J 1= -((J:ℕ):ZMod (n^4))*inverseMoment (n^4) p J 2 := by
  let n := p^r
  let J := k*n
  let R := ZMod (n^4)
  have hpn : p∣n := dvd_pow_self p (by omega : r≠0)
  have hpJ : p∣J := dvd_mul_of_dvd_right hpn _
  have hJ : (J:R)=(k:R)*(n:R) := Nat.cast_mul k n
  have hn4 : (J:R)^4=0 := by
    change (((k*n:ℕ):ZMod (n^4)))^4=0
    rw [←Nat.cast_pow,mul_pow,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have unitAt (i : ℕ) (hi : ¬p∣i) : IsUnit (i:R) := by
    change IsUnit (i:ZMod ((p^r)^4))
    rw [←pow_mul]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr hi
  have hu (i : ℕ) (hi : i∈indices p J) : IsUnit (i:R) := unitAt i (Finset.mem_filter.mp hi).2
  have hpair : 2*inverseMoment (n^4) p J 1 =
    -(J:R)*inverseMoment (n^4) p J 2-(J:R)^2*inverseMoment (n^4) p J 3-
      (J:R)^3*inverseMoment (n^4) p J 4 := by
    unfold inverseMoment
    rw [two_mul]
    conv_lhs => lhs; rw [←mirrorSum p J hpJ (fun i => ((i:R)⁻¹)^1)]
    rw [←Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      ←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hi2 := (Finset.mem_filter.mp hi).2
    have hnd : ¬p ∣ J-i := by
      intro h
      apply hi2
      convert Nat.dvd_sub hpJ h using 1
      omega
    let u := (unitAt i hi2).unit
    let v := (unitAt (J-i) hnd).unit
    have hui : (u:R) = i := (unitAt i hi2).unit_spec
    have hvi : (v:R)=((J-i:ℕ):R) := (unitAt (J-i) hnd).unit_spec
    have hm : (u:R)+(v:R)=(J:R) := by rw [hui,hvi,Nat.cast_sub hlt.le]; ring
    have xu : (↑(u⁻¹):R)=(i:R)⁻¹ := by rw [←hui]; exact (ZMod.inv_coe_unit (n:=n^4) u).symm
    have xv : (↑(v⁻¹):R)=((J-i:ℕ):R)⁻¹ := by rw [←hvi]; exact (ZMod.inv_coe_unit (n:=n^4) v).symm
    simpa only [pow_one,xu,xv] using mirrorFour (J:R) hn4 u v hm
  have h3 : (n:R)^2*inverseMoment (n^4) p J 3=0 := by
    have hd : n^2∣n^4 := pow_dvd_pow _ (by decide)
    change (n:ZMod (n^4))^2 * _ = _
    rw [←Nat.cast_pow]
    apply times_cofactor _ _ _ hd (by ring) _
    rw [mapMoment hd p J 3 hu]
    exact strongOdd p r k 3 hp h7 hr (Or.inr rfl)
  have h4 : (n:R)^3*inverseMoment (n^4) p J 4=0 := by
    have hd : n∣n^4 := dvd_pow_self _ (by decide)
    change (n:ZMod (n^4))^3 * _ = _
    rw [←Nat.cast_pow]
    apply times_cofactor _ _ _ hd (by ring) _
    rw [mapMoment hd p J 4 hu]
    unfold inverseMoment
    rw [blocksSum p r k _ hr,show (∑ i∈indices p n,((i:ZMod n)⁻¹)^4)=0 from completeFourthBlock p r hp h7 hr,nsmul_zero]
  dsimp only
  rw [hpair,hJ]
  linear_combination -(k:R)^2*h3-(k:R)^3*h4

end BalaTower
end

-- H2PartCubicLift
section
namespace BalaTower

theorem nextOdd (p r : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (hr : 0 < r) :
    let n := p^r
    2*inverseMoment (n^3) p n 3= -3*(n:ZMod (n^3))*inverseMoment (n^3) p n 4 := by
  let n := p^r
  let R := ZMod (n^3)
  have hpn : p∣n := dvd_pow_self p (by omega : r≠0)
  have hn3 : (n:R)^3=0 := by change (n:ZMod (n^3))^3=0; rw [←Nat.cast_pow,ZMod.natCast_self]
  have unitAt (i : ℕ) (hi : ¬p∣i) : IsUnit (i:R) := by
    change IsUnit (i:ZMod ((p^r)^3))
    rw [←pow_mul]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr hi
  have hu (i : ℕ) (hi : i∈indices p n) : IsUnit (i:R) := unitAt i (Finset.mem_filter.mp hi).2
  have hpair : 2*inverseMoment (n^3) p n 3 =
    -3*(n:R)*inverseMoment (n^3) p n 4-6*(n:R)^2*inverseMoment (n^3) p n 5 := by
    unfold inverseMoment
    rw [two_mul]
    conv_lhs => lhs; rw [←mirrorSum p n hpn (fun i => ((i:R)⁻¹)^3)]
    rw [←Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hi2 := (Finset.mem_filter.mp hi).2
    have hnd : ¬p ∣ n-i := by
      intro h
      apply hi2
      convert Nat.dvd_sub hpn h using 1
      omega
    let u := (unitAt i hi2).unit
    let v := (unitAt (n-i) hnd).unit
    have hui : (u:R) = i := (unitAt i hi2).unit_spec
    have hvi : (v:R)=((n-i:ℕ):R) := (unitAt (n-i) hnd).unit_spec
    have hm : (u:R)+(v:R)=(n:R) := by rw [hui,hvi,Nat.cast_sub hlt.le]; ring
    have xu : (↑(u⁻¹):R)=(i:R)⁻¹ := by rw [←hui]; exact (ZMod.inv_coe_unit (n:=n^3) u).symm
    have xv : (↑(v⁻¹):R)=((n-i:ℕ):R)⁻¹ := by rw [←hvi]; exact (ZMod.inv_coe_unit (n:=n^3) v).symm
    have h := mirrorFour (n:R) (by rw [pow_succ _ 3,hn3,zero_mul]) u v hm
    rw [xv,xu,hn3,zero_mul,sub_zero] at h
    have h' : (((n-i:ℕ):R)⁻¹) = -(i:R)⁻¹ -(n:R)*((i:R)⁻¹)^2-(n:R)^2*((i:R)⁻¹)^3 := by linear_combination h
    rw [h']
    have hz (k : ℕ) (hk : 3 ≤ k) : (n:R)^k = 0 := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [pow_add,hn3,zero_mul]
    ring_nf
    simp [hz 3 (by decide),hz 4 (by decide),hz 5 (by decide),hz 6 (by decide)]
    ring
  have h5 : (n:R)^2*inverseMoment (n^3) p n 5=0 := by
    have hd : n∣n^3 := dvd_pow_self _ (by decide)
    change (n:ZMod (n^3))^2 * _ = _
    rw [←Nat.cast_pow]
    apply times_cofactor _ _ _ hd (by ring) _
    rw [mapMoment hd p n 5 hu]
    exact completeOddBlock p r hp h7 hr 5 (by decide)
  dsimp only
  rw [hpair]
  linear_combination -6*h5
end BalaTower
end

-- H2PartSquarePrime
section
namespace BalaTower

def shiftedUnit5 {S : Type*} [CommRing S] (u : Sˣ) (e : S) (he : e^5=0) : Sˣ :=
  u * ⟨1+e, 1-e+e^2-e^3+e^4, by linear_combination he, by linear_combination he⟩

theorem shiftedUnit5_inv_sq {S : Type*} [CommRing S] (u : Sˣ) (e : S) (he : e^5=0) :
    (((shiftedUnit5 u e he)⁻¹:Sˣ):S)^2 =
        (↑(u⁻¹):S)^2*(1-2*e+3*e^2-4*e^3+5*e^4) := by
  change ((1-e+e^2-e^3+e^4)*(↑(u⁻¹):S))^2 = _
  rw [mul_comm (1-e+e^2-e^3+e^4),mul_pow]
  congr 1
  linear_combination (-4+3*e-2*e^2+e^3)*he

theorem shiftSquareFive (p k : ℕ) (hp : p.Prime) :
    let n := p
    ∑ i ∈ indices p n, (((k*n+i:ℕ):ZMod (n^5))⁻¹)^2 =
      inverseMoment (n^5) p n 2-2*((k*n:ℕ):ZMod (n^5))*inverseMoment (n^5) p n 3+
      3*((k*n:ℕ):ZMod (n^5))^2*inverseMoment (n^5) p n 4-
      4*((k*n:ℕ):ZMod (n^5))^3*inverseMoment (n^5) p n 5+
      5*((k*n:ℕ):ZMod (n^5))^4*inverseMoment (n^5) p n 6 := by
  let n := p
  let R := ZMod (n^5)
  let a : R := ((k*n:ℕ):R)
  have ha : a=(k:R)*(n:R) := Nat.cast_mul k n
  have ha5 : a^5=0 := by
    change (((k*n:ℕ):ZMod (n^5)))^5=0
    rw [←Nat.cast_pow,mul_pow,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have hu (i : ℕ) (hi : i∈indices p n) : IsUnit (i:R) := by
    change IsUnit (i:ZMod (p^5))
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).mpr (Finset.mem_filter.mp hi).2
  have decomp (i : ℕ) (hi : i∈indices p n) :
      (((k*n+i:ℕ):R)⁻¹)^2=((i:R)⁻¹)^2-2*a*((i:R)⁻¹)^3+3*a^2*((i:R)⁻¹)^4-4*a^3*((i:R)⁻¹)^5+5*a^4*((i:R)⁻¹)^6 := by
    let u := (hu i hi).unit
    let v : R := ↑(u⁻¹)
    have ui : (u:R)=i := (hu i hi).unit_spec
    have vi : v=(i:R)⁻¹ := by rw [←ui]; exact (ZMod.inv_coe_unit (n:=n^5) u).symm
    have he : (a*v)^5=0 := by rw [mul_pow,ha5,zero_mul]
    let t := shiftedUnit5 u (a*v) he
    have ht : (t:R)=((k*n+i:ℕ):R) := by
      rw [Nat.cast_add]
      change (u:R)*(1+a*v)=a+(i:R)
      rw [←ui,mul_add,mul_one,add_comm]
      congr 1
      calc
        (u:R)*(a*v) = a*((u:R)*v) := by ring
        _=a := by rw [show (u:R)*v=1 from u.val_inv,mul_one]
    have ti : (↑(t⁻¹):R)=((k*n+i:ℕ):R)⁻¹ := by rw [←ht]; exact (ZMod.inv_coe_unit (n:=n^5) t).symm
    rw [←ti,←vi]
    change (↑((shiftedUnit5 u (a*v) he)⁻¹):R)^2=_
    rw [shiftedUnit5_inv_sq]
    change v^2*(1-2*(a*v)+3*(a*v)^2-4*(a*v)^3+5*(a*v)^4)=_
    ring
  have hsum := Finset.sum_congr rfl decomp
  dsimp only
  rw [hsum,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum]
  rfl

def clearedSquarePolynomial {R : Type*} [CommRing R] (x n h₂ h₃ h₄ h₅ h₆ : R) : R :=
  60*x*h₂ - 60*x*(x-1)*n*h₃ + 30*x*(x-1)*(2*x-1)*n^2*h₄ -
  60*x^2*(x-1)^2*n^3*h₅ + 10*x*(x-1)*(2*x-1)*(3*x^2-3*x-1)*n^4*h₆

theorem clearedSquarePrefix (p k : ℕ) (hp : p.Prime) :
    let R := ZMod (p^5)
    let H := inverseMoment (p^5) p p
    60*inverseMoment (p^5) p (k*p) 2 =
      clearedSquarePolynomial (k:R) (p:R) (H 2) (H 3) (H 4) (H 5) (H 6) := by
  dsimp only
  induction k with
  | zero => simp [inverseMoment,indices,clearedSquarePolynomial]
  | succ k ih =>
    have hshift := shiftSquareFive p k hp
    dsimp only at hshift
    have hmul : p∣k*p := dvd_mul_left p k
    simp only [inverseMoment,indices,Finset.sum_filter] at hshift ih ⊢
    rw [Nat.succ_mul,Finset.sum_range_add]
    simp only [Nat.dvd_add_right hmul]
    rw [mul_add,ih,hshift]
    unfold clearedSquarePolynomial
    push_cast
    ring

/-- A full p-block gains an extra precision digit beyond the generic block lift. -/
theorem squarePrimeBase (p : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) :
    let H := inverseMoment (p^5) p p
    inverseMoment (p^5) p (p^2) 2 = (p:ZMod (p^5))*H 2-(p:ZMod (p^5))^3*H 4 := by
  let R := ZMod (p^5)
  let P : R := p
  let H := inverseMoment (p^5) p p
  have hsum := clearedSquarePrefix p p hp
  dsimp only at hsum
  rw [←sq] at hsum
  change 60*inverseMoment (p^5) p (p^2) 2=clearedSquarePolynomial P P (H 2) (H 3) (H 4) (H 5) (H 6) at hsum
  have hu (i : ℕ) (hi : i∈indices p p) : IsUnit (i:R) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 5)).mpr (Finset.mem_filter.mp hi).2
  have h3 : P^2*(2*H 3+3*P*H 4)=0 := by
    have hd : p^3∣p^5 := pow_dvd_pow _ (by decide)
    change (p:ZMod (p^5))^2*_=0
    rw [←Nat.cast_pow]
    apply times_cofactor _ _ _ hd (by ring) _
    change ZMod.castHom hd (ZMod (p^3)) (2*inverseMoment (p^5) p p 3+3*(p:R)*inverseMoment (p^5) p p 4)=0
    rw [map_add,map_mul,map_mul,map_mul,map_natCast,map_ofNat,map_ofNat,mapMoment hd _ _ 3 hu,mapMoment hd _ _ 4 hu]
    have hh : 2*inverseMoment (p^3) p p 3= -3*(p:ZMod (p^3))*inverseMoment (p^3) p p 4 := by
      exact (congrArg (fun n : ℕ =>
        2*inverseMoment (n^3) p n 3= -3*(n:ZMod (n^3))*inverseMoment (n^3) p n 4)
        (pow_one p)).mp (nextOdd p 1 hp h7 (by decide))
    rw [hh]
    ring
  have hP : P^5=0 := by
    change (p:ZMod (p^5))^5=0
    rw [←Nat.cast_pow,ZMod.natCast_self]
  have unit60 : IsUnit (60:R) := by
    change IsUnit ((60:ℕ):ZMod (p^5))
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).mpr
    intro h
    have h2 : ¬p∣2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have h3' : ¬p∣3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have h5' : ¬p∣5 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    change p∣2*2*3*5 at h
    simp only [hp.dvd_mul,h2,h3',h5',or_self] at h
  dsimp only
  apply unit60.mul_left_cancel
  unfold clearedSquarePolynomial at hsum
  change 60*inverseMoment (p^5) p (p^2) 2=60*(P*H 2-P^3*H 4)
  rw [hsum]
  linear_combination -30*(P-1)*h3 + (60*(H 4)-60*(P-1)^2*(H 5)+10*(P-1)*(2*P-1)*(3*P^2-3*P-1)*(H 6))*hP
end BalaTower
end

-- H2PartSquareFour
section
namespace BalaTower

def shiftedUnit4 {S : Type*} [CommRing S] (u : Sˣ) (e : S) (he : e^4=0) : Sˣ :=
  u * ⟨1+e, 1-e+e^2-e^3, by linear_combination -he, by linear_combination -he⟩

theorem shiftedUnit4_inv_sq {S : Type*} [CommRing S] (u : Sˣ) (e : S) (he : e^4=0) :
    (((shiftedUnit4 u e he)⁻¹:Sˣ):S)^2 =
        (↑(u⁻¹):S)^2*(1-2*e+3*e^2-4*e^3) := by
  change ((1-e+e^2-e^3)*(↑(u⁻¹):S))^2 = _
  rw [mul_comm (1-e+e^2-e^3),mul_pow]
  congr 1
  linear_combination (3-2*e+e^2)*he

theorem shiftFourth (p r k : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (hr : 0 < r) :
    let n := p^r
    ∑ i ∈ indices p n, (((k*n+i:ℕ):ZMod (n^4))⁻¹)^2 = inverseMoment (n^4) p n 2+3*((k:ZMod (n^4))^2+(k:ZMod (n^4)))*(n:ZMod (n^4))^2*inverseMoment (n^4) p n 4 := by
  let n := p^r
  let R := ZMod (n^4)
  let a : R := ((k*n:ℕ):R)
  have ha : a=(k:R)*(n:R) := Nat.cast_mul k n
  have ha4 : a^4=0 := by
    change (((k*n:ℕ):ZMod (n^4)))^4=0
    rw [←Nat.cast_pow,mul_pow,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have hu (i : ℕ) (hi : i∈indices p n) : IsUnit (i:R) := by
    change IsUnit (i:ZMod ((p^r)^4))
    rw [←pow_mul]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr (Finset.mem_filter.mp hi).2
  have decomp (i : ℕ) (hi : i∈indices p n) :
      (((k*n+i:ℕ):R)⁻¹)^2=((i:R)⁻¹)^2-2*a*((i:R)⁻¹)^3+3*a^2*((i:R)⁻¹)^4-4*a^3*((i:R)⁻¹)^5 := by
    let u := (hu i hi).unit
    let v : R := ↑(u⁻¹)
    have ui : (u:R)=i := (hu i hi).unit_spec
    have vi : v=(i:R)⁻¹ := by rw [←ui]; exact (ZMod.inv_coe_unit (n:=n^4) u).symm
    have he : (a*v)^4=0 := by rw [mul_pow,ha4,zero_mul]
    let t := shiftedUnit4 u (a*v) he
    have ht : (t:R)=((k*n+i:ℕ):R) := by
      rw [Nat.cast_add]
      change (u:R)*(1+a*v)=a+(i:R)
      rw [←ui,mul_add,mul_one,add_comm]
      congr 1
      calc
        (u:R)*(a*v) = a*((u:R)*v) := by ring
        _=a := by rw [show (u:R)*v=1 from u.val_inv,mul_one]
    have ti : (↑(t⁻¹):R)=((k*n+i:ℕ):R)⁻¹ := by rw [←ht]; exact (ZMod.inv_coe_unit (n:=n^4) t).symm
    rw [←ti,←vi]
    change (↑((shiftedUnit4 u (a*v) he)⁻¹):R)^2=_
    rw [shiftedUnit4_inv_sq]
    change v^2*(1-2*(a*v)+3*(a*v)^2-4*(a*v)^3)=_
    ring
  have hsum := Finset.sum_congr rfl decomp
  have h3 : (n:R)*(2*inverseMoment (n^4) p n 3 + 3*(n:R)*inverseMoment (n^4) p n 4)=0 := by
    have hd : n^3∣n^4 := pow_dvd_pow _ (by decide)
    apply times_cofactor _ _ _ hd (pow_succ n 3) _
    rw [map_add,map_mul,map_mul,map_mul,map_natCast,map_ofNat,map_ofNat,
      mapMoment hd p n 3 hu, mapMoment hd p n 4 hu]
    have h := nextOdd p r hp h7 hr
    dsimp only at h
    linear_combination h
  have h5 : (n:R)^3*inverseMoment (n^4) p n 5=0 := by
    have hd : n ∣ n^4 := dvd_pow_self _ (by decide)
    change (n:ZMod (n^4))^3 * _ = _
    rw [←Nat.cast_pow]
    apply times_cofactor _ _ _ hd (by ring) _
    rw [mapMoment hd p n 5 hu]
    exact completeOddBlock p r hp h7 hr 5 (by decide)
  dsimp only
  rw [hsum,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum]
  change inverseMoment (n^4) p n 2 - 2*a*inverseMoment (n^4) p n 3 +
    3*a^2*inverseMoment (n^4) p n 4-4*a^3*inverseMoment (n^4) p n 5 = _
  rw [ha]
  linear_combination -(k:R)*h3-4*(k:R)^3*h5

theorem squareBlockScaleFour (p r k : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (hr : 0 < r) :
    let n := p^r
    inverseMoment (n^4) p (k*n) 2 =
    (k:ZMod (n^4))*inverseMoment (n^4) p n 2+((k:ZMod (n^4))^3-(k:ZMod (n^4)))*(n:ZMod (n^4))^2*inverseMoment (n^4) p n 4 := by
  let n := p^r
  change inverseMoment (n^4) p (k*n) 2=_
  induction k with
  | zero => simp [inverseMoment,indices]
  | succ k ih =>
    have hmul : p ∣ k*n := dvd_mul_of_dvd_right (dvd_pow_self p (show r≠0 by omega)) _
    have hshift := shiftFourth p r k hp h7 hr
    dsimp only at hshift
    simp only [inverseMoment,indices,Finset.sum_filter] at ih hshift ⊢
    rw [Nat.succ_mul,Finset.sum_range_add]
    simp only [Nat.dvd_add_right hmul] at *
    rw [ih,hshift]
    push_cast
    ring

end BalaTower
end

-- H2PartSecondNormalized
section
namespace BalaTower

theorem HarmonicConstants.secondBase {p : ℕ} [NeZero p] {c d : ℤ} (h : HarmonicConstants p c d)
    (hp : p.Prime) (h7 : 7 ≤ p) :
    inverseMoment (p^5) p (p^2) 2=(p:ZMod (p^5))^2*(c:ZMod (p^5)) := by
  have h1 := squarePrimeBase p hp h7
  dsimp only at h1
  rw [h1,h.square,h.fourth]
  ring

theorem HarmonicConstants.secondTower {p : ℕ} [NeZero p] {c d : ℤ} (h : HarmonicConstants p c d)
    (hp : p.Prime) (h7 : 7 ≤ p) (s : ℕ) :
    let M := p^(s+5)
    inverseMoment M p (p^(s+2)) 2=(p:ZMod M)^(s+2)*(c:ZMod M) := by
  let M:=p^(s+5)
  let P : ZMod M:=p
  have hzero : P^s*(inverseMoment M p (p^2) 2-P^2*(c:ZMod M))=0 := by
    apply killByPower p (s+5) 5 s (by omega) (by omega)
    simp only [map_sub,map_mul,map_pow,map_intCast,map_natCast,
      projectPow p (s+5) 5 _ _ hp (by omega) (by omega),h.secondBase hp h7,sub_self,P,M]
  change inverseMoment M p (p^(s+2)) 2=P^(s+2)*(c:ZMod M)
  rw [squareTower p hp h7 s]
  linear_combination hzero

theorem HarmonicConstants.secondCutoff {p : ℕ} [NeZero p] {c d : ℤ} (h : HarmonicConstants p c d)
    (hp : p.Prime) (h7 : 7 ≤ p) (t k : ℕ) (ht : 0 < t) :
    let M:=p^(t+3)
    let J:=k*p^t
    inverseMoment M p J 2=(c:ZMod M)*(J:ZMod M)+(d:ZMod M)*(J:ZMod M)^3 := by
  by_cases h1 : t=1
  · subst t
    simp only [pow_one]
    have hscale := (congrArg (fun n : ℕ =>
      inverseMoment (n^4) p (k*n) 2=(k:ZMod (n^4))*inverseMoment (n^4) p n 2+
        ((k:ZMod (n^4))^3-(k:ZMod (n^4)))*(n:ZMod (n^4))^2*inverseMoment (n^4) p n 4)
      (pow_one p)).mp (squareBlockScaleFour p 1 k hp h7 (by decide))
    rw [hscale,(h.atPrecision hp 4 (by decide)).1,(h.atPrecision hp 4 (by decide)).2,Nat.cast_mul]
    ring
  · obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
    rw [show t=s+2 by omega]
    let M:=p^(s+5)
    let P : ZMod M:=p
    have hscale := squareBlockScaleAt p (s+2) k (s+5) hp h7 (by omega) (by omega)
    rw [h.secondTower hp h7 s] at hscale
    dsimp only
    change inverseMoment M p (k*p^(s+2)) 2=_
    rw [hscale,cutoffPowerZero p (s+5) (s+2) k 3 (by omega)]
    push_cast
    ring
end BalaTower
end

-- H2PartCubicMultiple
section
namespace BalaTower
theorem nextOddMultiple (p r k : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (hr : 0 < r) :
    let n := p^r
    let J := k*n
    2*inverseMoment (n^3) p J 3= -3*(J:ZMod (n^3))*inverseMoment (n^3) p J 4 := by
  let n := p^r
  let J := k*n
  let R := ZMod (n^3)
  have hpn : p∣n := dvd_pow_self p (by omega : r≠0)
  have hpJ : p∣J := dvd_mul_of_dvd_right hpn _
  have hJ : (J:R)=(k:R)*(n:R) := Nat.cast_mul k n
  have hn3 : (J:R)^3=0 := by
    change (((k*n:ℕ):ZMod (n^3)))^3=0
    rw [←Nat.cast_pow,mul_pow,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have unitAt (i : ℕ) (hi : ¬p∣i) : IsUnit (i:R) := by
    change IsUnit (i:ZMod ((p^r)^3))
    rw [←pow_mul]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr hi
  have hu (i : ℕ) (hi : i∈indices p J) : IsUnit (i:R) := unitAt i (Finset.mem_filter.mp hi).2
  have hpair : 2*inverseMoment (n^3) p J 3 =
    -3*(J:R)*inverseMoment (n^3) p J 4-6*(J:R)^2*inverseMoment (n^3) p J 5 := by
    unfold inverseMoment
    rw [two_mul]
    conv_lhs => lhs; rw [←mirrorSum p J hpJ (fun i => ((i:R)⁻¹)^3)]
    rw [←Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hi2 := (Finset.mem_filter.mp hi).2
    have hnd : ¬p ∣ J-i := by
      intro h
      apply hi2
      convert Nat.dvd_sub hpJ h using 1
      omega
    let u := (unitAt i hi2).unit
    let v := (unitAt (J-i) hnd).unit
    have hui : (u:R) = i := (unitAt i hi2).unit_spec
    have hvi : (v:R)=((J-i:ℕ):R) := (unitAt (J-i) hnd).unit_spec
    have hm : (u:R)+(v:R)=(J:R) := by rw [hui,hvi,Nat.cast_sub hlt.le]; ring
    have xu : (↑(u⁻¹):R)=(i:R)⁻¹ := by rw [←hui]; exact (ZMod.inv_coe_unit (n:=n^3) u).symm
    have xv : (↑(v⁻¹):R)=((J-i:ℕ):R)⁻¹ := by rw [←hvi]; exact (ZMod.inv_coe_unit (n:=n^3) v).symm
    have h := mirrorFour (J:R) (by rw [pow_succ _ 3,hn3,zero_mul]) u v hm
    rw [xv,xu,hn3,zero_mul,sub_zero] at h
    have h' : (((J-i:ℕ):R)⁻¹) = -(i:R)⁻¹ -(J:R)*((i:R)⁻¹)^2-(J:R)^2*((i:R)⁻¹)^3 := by linear_combination h
    rw [h']
    have hz (k : ℕ) (hk : 3 ≤ k) : (J:R)^k = 0 := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [pow_add,hn3,zero_mul]
    ring_nf
    simp [hz 3 (by decide),hz 4 (by decide),hz 5 (by decide),hz 6 (by decide)]
    ring
  have h5 : (n:R)^2*inverseMoment (n^3) p J 5=0 := by
    have hd : n∣n^3 := dvd_pow_self _ (by decide)
    change (n:ZMod (n^3))^2 * _ = _
    rw [←Nat.cast_pow]
    apply times_cofactor _ _ _ hd (by ring) _
    rw [mapMoment hd p J 5 hu]
    unfold inverseMoment
    rw [blocksSum p r k _ hr,show (∑ i∈indices p n,((i:ZMod n)⁻¹)^5)=0 from completeOddBlock p r hp h7 hr 5 (by decide),nsmul_zero]
  dsimp only
  rw [hpair,hJ]
  linear_combination -6*(k:R)^2*h5
end BalaTower
end

-- H2PartFirstFive
section
namespace BalaTower

theorem mirrorFive {A : Type*} [CommRing A] (n : A) (hn : n^5=0) (x y : Aˣ)
    (hm : (x:A)+(y:A)=n) :
    (↑(y⁻¹):A)+(↑(x⁻¹):A) = -n*(↑(x⁻¹):A)^2-n^2*(↑(x⁻¹):A)^3-n^3*(↑(x⁻¹):A)^4-n^4*(↑(x⁻¹):A)^5 := by
  apply y.isUnit.mul_left_cancel
  rw [mul_add,show (y:A) * ↑(y⁻¹) =1 from y.val_inv]
  let v : A := ↑(x⁻¹)
  have hxi : (x:A)*v=1 := x.val_inv
  have hy : (y:A) = n-(x:A) := by linear_combination hm
  rw [hy]
  change 1+(n-(x:A))*v=(n-(x:A))*(-n*v^2-n^2*v^3-n^3*v^4-n^4*v^5)
  linear_combination -(1+n*v+n^2*v^2+n^3*v^3+n^4*v^4)*hxi+v^5*hn

/-- At cutoffs k·n with n a positive prime power, reflection reduces
the first moment to the second and fourth moments modulo n⁵. -/
theorem firstFromSecondFive (p r k : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (hr : 0 < r) :
    let n := p^r
    let J := k*n
    4*inverseMoment (n^5) p J 1= -2*((J:ℕ):ZMod (n^5))*inverseMoment (n^5) p J 2+((J:ℕ):ZMod (n^5))^3*inverseMoment (n^5) p J 4 := by
  let n := p^r
  let J := k*n
  let R := ZMod (n^5)
  have hpn : p∣n := dvd_pow_self p (by omega : r≠0)
  have hpJ : p∣J := dvd_mul_of_dvd_right hpn _
  have hJ : (J:R)=(k:R)*(n:R) := Nat.cast_mul k n
  have hn5 : (J:R)^5=0 := by
    change (((k*n:ℕ):ZMod (n^5)))^5=0
    rw [←Nat.cast_pow,mul_pow,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have unitAt (i : ℕ) (hi : ¬p∣i) : IsUnit (i:R) := by
    change IsUnit (i:ZMod ((p^r)^5))
    rw [←pow_mul]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr hi
  have hu (i : ℕ) (hi : i∈indices p J) : IsUnit (i:R) := unitAt i (Finset.mem_filter.mp hi).2
  have hpair : 2*inverseMoment (n^5) p J 1 =
    -(J:R)*inverseMoment (n^5) p J 2-(J:R)^2*inverseMoment (n^5) p J 3-
      (J:R)^3*inverseMoment (n^5) p J 4-(J:R)^4*inverseMoment (n^5) p J 5 := by
    unfold inverseMoment
    rw [two_mul]
    conv_lhs => lhs; rw [←mirrorSum p J hpJ (fun i => ((i:R)⁻¹)^1)]
    rw [←Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      ←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hi2 := (Finset.mem_filter.mp hi).2
    have hnd : ¬p ∣ J-i := by
      intro h
      apply hi2
      convert Nat.dvd_sub hpJ h using 1
      omega
    let u := (unitAt i hi2).unit
    let v := (unitAt (J-i) hnd).unit
    have hui : (u:R) = i := (unitAt i hi2).unit_spec
    have hvi : (v:R)=((J-i:ℕ):R) := (unitAt (J-i) hnd).unit_spec
    have hm : (u:R)+(v:R)=(J:R) := by rw [hui,hvi,Nat.cast_sub hlt.le]; ring
    have xu : (↑(u⁻¹):R)=(i:R)⁻¹ := by rw [←hui]; exact (ZMod.inv_coe_unit (n:=n^5) u).symm
    have xv : (↑(v⁻¹):R)=((J-i:ℕ):R)⁻¹ := by rw [←hvi]; exact (ZMod.inv_coe_unit (n:=n^5) v).symm
    simpa only [pow_one,xu,xv] using mirrorFive (J:R) hn5 u v hm
  have h3 : (n:R)^2*(2*inverseMoment (n^5) p J 3+3*(J:R)*inverseMoment (n^5) p J 4)=0 := by
    have hd : n^3∣n^5 := pow_dvd_pow _ (by decide)
    change (n:ZMod (n^5))^2 * _ = _
    rw [←Nat.cast_pow]
    apply times_cofactor _ _ _ hd (by ring) _
    simp only [map_add,map_mul,map_ofNat,map_natCast,mapMoment hd p J _ hu]
    have h := nextOddMultiple p r k hp h7 hr
    dsimp only at h
    linear_combination h
  have h5 : (n:R)^4*inverseMoment (n^5) p J 5=0 := by
    have hd : n∣n^5 := dvd_pow_self _ (by decide)
    change (n:ZMod (n^5))^4 * _ = _
    rw [←Nat.cast_pow]
    apply times_cofactor _ _ _ hd (by ring) _
    rw [mapMoment hd p J 5 hu]
    unfold inverseMoment
    rw [blocksSum p r k _ hr,show (∑ i∈indices p n,((i:ZMod n)⁻¹)^5)=0 from completeOddBlock p r hp h7 hr 5 (by decide),nsmul_zero]
  dsimp only
  rw [hJ] at hpair h3 ⊢
  linear_combination 2*hpair-(k:R)^2*h3-2*(k:R)^4*h5

end BalaTower
end

-- H2PartFourthScale
section
namespace BalaTower
theorem shiftFourthPower (p r k : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (hr : 0 < r) :
    let n := p^r
    ∑ i ∈ indices p n, (((k*n+i:ℕ):ZMod (n^2))⁻¹)^4 = inverseMoment (n^2) p n 4 := by
  let n := p^r
  let R := ZMod (n^2)
  let a : R := ((k*n:ℕ):R)
  have ha : a=(k:R)*(n:R) := Nat.cast_mul k n
  have ha3 : a^2=0 := by
    change (((k*n:ℕ):ZMod (n^2)))^2=0
    rw [←Nat.cast_pow,mul_pow,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have hu (i : ℕ) (hi : i∈indices p n) : IsUnit (i:R) := by
    change IsUnit (i:ZMod ((p^r)^2))
    rw [←pow_mul]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr (Finset.mem_filter.mp hi).2
  have decomp (i : ℕ) (hi : i∈indices p n) :
      (((k*n+i:ℕ):R)⁻¹)^4=((i:R)⁻¹)^4-4*a*((i:R)⁻¹)^5 := by
    let u := (hu i hi).unit
    let v : R := ↑(u⁻¹)
    have ui : (u:R)=i := (hu i hi).unit_spec
    have vi : v=(i:R)⁻¹ := by rw [←ui]; exact (ZMod.inv_coe_unit (n:=n^2) u).symm
    have he : (a*v)^2=0 := by rw [mul_pow,ha3,zero_mul]
    have he3 : (a*v)^3=0 := by rw [pow_succ _ 2,he,zero_mul]
    let t := shiftedUnit u (a*v) he3
    have ht : (t:R)=((k*n+i:ℕ):R) := by
      rw [Nat.cast_add]
      change (u:R)*(1+a*v)=a+(i:R)
      rw [←ui,mul_add,mul_one,add_comm]
      congr 1
      calc
        (u:R)*(a*v) = a*((u:R)*v) := by ring
        _=a := by rw [show (u:R)*v=1 from u.val_inv,mul_one]
    have ti : (↑(t⁻¹):R)=((k*n+i:ℕ):R)⁻¹ := by rw [←ht]; exact (ZMod.inv_coe_unit (n:=n^2) t).symm
    rw [←ti,←vi]
    change (↑((shiftedUnit u (a*v) he3)⁻¹):R)^4=_
    rw [shiftedUnit_inv, he, add_zero]
    change (v*(1-a*v))^4=_
    linear_combination v^4*(6-4*(a*v)+(a*v)^2)*he
  have hsum := Finset.sum_congr rfl decomp
  have h5 : (n:R)*inverseMoment (n^2) p n 5=0 := by
    apply times_modulus_of_cast_zero
    rw [projectMoment p r n 5 hp hr]
    exact completeOddBlock p r hp h7 hr 5 (by decide)
  dsimp only
  rw [hsum,Finset.sum_sub_distrib,←Finset.mul_sum]
  change inverseMoment (n^2) p n 4-4*a*inverseMoment (n^2) p n 5=_
  rw [ha]
  linear_combination -4*(k:R)*h5

theorem fourthPowerScale (p r k : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (hr : 0 < r) :
    inverseMoment ((p^r)^2) p (k*p^r) 4 = k • inverseMoment ((p^r)^2) p (p^r) 4 := by
  induction k with
  | zero => simp [inverseMoment,indices]
  | succ k ih =>
    have hmul : p ∣ k*p^r := dvd_mul_of_dvd_right (dvd_pow_self _ (show r≠0 by omega)) _
    have hs := shiftFourthPower p r k hp h7 hr
    dsimp only at hs
    simp only [inverseMoment,indices,Finset.sum_filter] at ih ⊢
    rw [Nat.succ_mul,Finset.sum_range_add,ih,add_nsmul,one_nsmul]
    simp only [Nat.dvd_add_right hmul]
    simp only [inverseMoment,indices,Finset.sum_filter] at hs
    rw [hs]
end BalaTower
end

-- H2PartFirstNormalized
section
namespace BalaTower

theorem ordinaryMoments (p t k : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (ht : 0 < t) :
    let n:=p^t
    inverseMoment n p (k*n) 2=0 ∧ inverseMoment n p (k*n) 4=0 ∧
      inverseMoment n p (k*n) 5=0 := by
  have ofBase (w : ℕ) (hw : inverseMoment (p^t) p (p^t) w=0) : inverseMoment (p^t) p (k*p^t) w=0 := by
    unfold inverseMoment at hw ⊢
    rw [blocksSum p t k w ht,hw,nsmul_zero]
  exact ⟨ofBase 2 (completeSquareBlock p t hp h7 ht),ofBase 4 (completeFourthBlock p t hp h7 ht),
    ofBase 5 (completeOddBlock p t hp h7 ht _ (by decide))⟩

theorem HarmonicConstants.fourthTiny {p : ℕ} [NeZero p] {c d : ℤ} (h : HarmonicConstants p c d)
    (hp : p.Prime) (h7 : 7 ≤ p) (k : ℕ) :
    inverseMoment (p^2) p (k*p) 4=(d:ZMod (p^2))*((k*p:ℕ):ZMod (p^2)) := by
  have h4 := (congrArg (fun n : ℕ =>
    inverseMoment (n^2) p (k*n) 4=k • inverseMoment (n^2) p n 4)
    (pow_one p)).mp (fourthPowerScale p 1 k hp h7 (by decide))
  simp only [nsmul_eq_mul] at h4
  rw [h4,(h.atPrecision hp 2 (by decide)).2,Nat.cast_mul]
  ring

theorem firstReflectedAt (p t k w : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p)
    (ht : 0 < t) (hw : w ≤ t*5) :
    let M:=p^w
    let J:=k*p^t
    4*inverseMoment M p J 1 = -2*(J:ZMod M)*inverseMoment M p J 2+
      (J:ZMod M)^3*inverseMoment M p J 4 := by
  have h := firstFromSecondFive p t k hp h7 ht
  dsimp only at h
  rw [←pow_mul] at h
  have hh := congrArg (ZMod.castHom (pow_dvd_pow p hw) (ZMod (p^w))) h
  simp only [map_add,map_mul,map_pow,map_neg,map_ofNat,map_natCast,
    projectPow p (t*5) w _ _ hp (by omega) hw] at hh
  exact hh

theorem HarmonicConstants.firstCutoff {p : ℕ} [NeZero p] {c d : ℤ} (h : HarmonicConstants p c d)
    (hp : p.Prime) (h7 : 7 ≤ p) (t k : ℕ) (ht : 0 < t) :
    let M:=p^(2*t+3)
    let J:=k*p^t
    4*inverseMoment M p J 1= -2*(c:ZMod M)*(J:ZMod M)^2-(d:ZMod M)*(J:ZMod M)^4 := by
  let e:=2*t+3
  let M:=p^e
  let J:=k*p^t
  let X:=((J:ℕ):ZMod M)
  have h2 : X*(inverseMoment M p J 2-((c:ZMod M)*X+(d:ZMod M)*X^3))=0 := by
    conv_lhs => lhs; rw [←pow_one X]
    apply weightedCutoffKill p e (t+3) t k 1 (by dsimp [e]; omega) (by dsimp [e]; omega)
    simp only [X,J,M,map_sub,map_add,map_pow,map_mul,map_natCast,map_intCast,
      projectPow p e (t+3) _ _ hp (by dsimp [e]; omega) (by dsimp [e]; omega)]
    exact sub_eq_zero.mpr (h.secondCutoff hp h7 t k ht)
  have h4 : X^3*(inverseMoment M p J 4-(d:ZMod M)*X)=0 := by
    by_cases h1 : t=1
    · apply weightedCutoffKill p e 2 t k 3 (by dsimp [e]; omega) (by dsimp [e]; omega)
      simp only [X,J,M,map_sub,map_mul,map_natCast,map_intCast,
        projectPow p e 2 _ _ hp (by dsimp [e]; omega) (by dsimp [e]; omega)]
      subst t
      rw [pow_one]
      exact sub_eq_zero.mpr (h.fourthTiny hp h7 k)
    · apply weightedCutoffKill p e t t k 3 (by dsimp [e]; omega) (by dsimp [e]; omega)
      simp only [X,J,M,map_sub,map_mul,map_natCast,map_intCast,
        projectPow p e t _ _ hp (by dsimp [e]; omega) (by dsimp [e]; omega)]
      rw [(ordinaryMoments p t k hp h7 ht).2.1,Nat.cast_mul,ZMod.natCast_self,mul_zero,mul_zero,sub_self]
  have hf := firstReflectedAt p t k e hp h7 ht (by dsimp [e]; omega)
  change 4*inverseMoment M p J 1= -2*X*inverseMoment M p J 2+X^3*inverseMoment M p J 4 at hf
  change 4*inverseMoment M p J 1= -2*(c:ZMod M)*X^2-(d:ZMod M)*X^4
  linear_combination hf-2*h2+h4
end BalaTower
end

-- H2PartEndpoint
section
namespace BalaTower

theorem HarmonicConstants.endpointSecond {p : ℕ} [NeZero p] {c d : ℤ}
    (h : HarmonicConstants p c d) (hp : p.Prime) (h7 : 7 ≤ p) (r : ℕ) (hr : 2 ≤ r) :
    inverseMoment (p^(r+3)) p (p^r) 2 = (p:ZMod (p^(r+3)))^r*(c:ZMod (p^(r+3))) := by
  have h2 := h.secondCutoff hp h7 r 1 (by omega)
  simp only [one_mul,Nat.cast_pow] at h2
  rw [h2,←pow_mul,endpointPowerZero p (r+3) (r*3) (by omega),mul_zero,add_zero,mul_comm]

theorem HarmonicConstants.endpointFirst {p : ℕ} [NeZero p] {c d : ℤ}
    (h : HarmonicConstants p c d) (hp : p.Prime) (h7 : 7 ≤ p) (r : ℕ) (hr : 2 ≤ r) :
    4*inverseMoment (p^(2*r+3)) p (p^r) 1 =
      -2*(c:ZMod (p^(2*r+3)))*(p:ZMod (p^(2*r+3)))^(2*r) := by
  have h1 := h.firstCutoff hp h7 r 1 (by omega)
  simp only [one_mul,Nat.cast_pow,←pow_mul] at h1
  rw [h1,endpointPowerZero p (2*r+3) (r*4) (by omega),mul_zero,sub_zero,
    show r*2=2*r by omega]

theorem HarmonicConstants.endpointK {p : ℕ} [NeZero p] {c d : ℤ}
    (h : HarmonicConstants p c d) (hp : p.Prime) (h7 : 7 ≤ p) (r : ℕ) (hr : 2 ≤ r) :
    let M:=p^(3*r+3)
    (p:ZMod M)^(2*r)*inverseMoment M p (p^r) 2=(p:ZMod M)^(3*r)*(c:ZMod M) := by
  let e := 3*r+3
  let M:=p^e
  let P:ZMod M:=p
  have hz : P^(2*r)*(inverseMoment M p (p^r) 2-P^r*(c:ZMod M))=0 := by
    apply killByPower p e (r+3) (2*r) (by dsimp [e]; omega) (by dsimp [e]; omega)
    simp only [P,M,map_sub,map_pow,map_mul,map_natCast,map_intCast,
      projectPow p e (r+3) _ _ hp (by dsimp [e]; omega) (by dsimp [e]; omega)]
    exact sub_eq_zero.mpr (h.endpointSecond hp h7 r hr)
  change P^(2*r)*inverseMoment M p (p^r) 2=P^(3*r)*(c:ZMod M)
  rw [show 3*r=2*r+r by omega,pow_add]
  linear_combination hz
end BalaTower
end

-- H2PartShuffle
section
namespace BalaTower

def triangular {A : Type*} [CommRing A] (s : Finset ℕ) (f g : ℕ→A) : A :=
    ∑ i∈s, ∑ j∈s, if i < j then f i*g j else 0

theorem shuffleTwo {A : Type*} [CommRing A] (s : Finset ℕ) (f g : ℕ→A) :
    triangular s f g + triangular s g f + (∑ i∈s, f i*g i) =
      (∑ i∈s, f i)*(∑ j∈s, g j) := by
  unfold triangular
  conv_lhs => lhs; rhs; rw [Finset.sum_comm]
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  have hdiag : f i*g i = ∑ j∈s, if i=j then f i*g j else 0 := by simp [hi]
  rw [hdiag,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rcases lt_trichotomy i j with h|h|h
  · simp [h,ne_of_lt h,not_lt_of_ge h.le]
  · subst j; simp
  · simp [h,ne_of_gt h,not_lt_of_ge h.le,mul_comm]

theorem rearrangeTriangle {A : Type*} [CommRing A] (p J : ℕ) (hpJ : p ∣ J)
    (f g : ℕ→A) (sig : A) (hsg : sig^2=1)
    (hf : ∀ i∈indices p J, f (J-i)=sig*f i)
    (hg : ∀ i∈indices p J, g (J-i)=sig*g i) :
    triangular (indices p J) f g=triangular (indices p J) g f := by
  let s:=indices p J
  change (∑ i∈s, ∑ j∈s, if i < j then f i*g j else 0)=_
  rw [←mirrorSum p J hpJ (fun i => ∑ j∈s, if i < j then f i*g j else 0)]
  unfold triangular
  rw [Finset.sum_comm (f:=fun i j => if i < j then g i*f j else 0)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←mirrorSum p J hpJ (fun j => if J-i < j then f (J-i)*g j else 0)]
  apply Finset.sum_congr rfl
  intro j hj
  have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have rev : J - i < J - j ↔ j < i := by omega
  by_cases hji : j < i
  · rw [if_pos (rev.mpr hji),if_pos hji,hf i hi,hg j hj]
    calc _ = sig^2*(g j*f i) := by ring
         _ = _ := by rw [hsg,one_mul]
  · rw [if_neg (fun hij=>hji (rev.mp hij)),if_neg hji]

end BalaTower
end

-- H2PartWeightFour
section
namespace BalaTower

noncomputable def strictTwo (M p J a b : ℕ) : ZMod M :=
    triangular (indices p J) (fun i => ((i:ZMod M)⁻¹)^a) (fun j => ((j:ZMod M)⁻¹)^b)

theorem strictShuffle (M p J a b : ℕ) :
    strictTwo M p J a b+strictTwo M p J b a+inverseMoment M p J (a+b)=
      inverseMoment M p J a*inverseMoment M p J b := by
  unfold strictTwo inverseMoment
  simpa only [pow_add] using (shuffleTwo (indices p J)
    (fun i => ((i:ZMod M)⁻¹)^a) (fun j => ((j:ZMod M)⁻¹)^b))

theorem strictFourZero (p r : ℕ) [NeZero p] (hp : p.Prime) (hr : 0 < r) (h7 : 7 ≤ p) :
    let n := p^r
    strictTwo n p n 1 3=0 ∧ strictTwo n p n 2 2=0 := by
  let n := p^r
  have hreflect (i : ℕ) (hi : i∈indices p n) :
      (((n-i:ℕ):ZMod n)⁻¹) = -(i:ZMod n)⁻¹ := by
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hnd := (Finset.mem_filter.mp hi).2
    have hunit := (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mpr hnd
    let u := hunit.unit
    have hu : (u:ZMod n)=i := hunit.unit_spec
    rw [Nat.cast_sub hlt.le,ZMod.natCast_self,zero_sub,←hu]
    change (↑(-u):ZMod n)⁻¹=-(↑u:ZMod n)⁻¹
    rw [ZMod.inv_coe_unit,ZMod.inv_coe_unit]
    simp
  have hsym : strictTwo n p n 1 3=strictTwo n p n 3 1 := by
    apply rearrangeTriangle p n (dvd_pow_self p (show r≠0 by omega)) _ _ (-1)
    · norm_num
    · intro i hi; rw [hreflect i hi]; ring
    · intro i hi; rw [hreflect i hi]; ring
  have h2unit : IsUnit (2:ZMod n) := by
    simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr (a:=2)).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (show 2 < p by omega))
  have hu1 : inverseMoment n p n 1=0 := completeOddBlock p r hp h7 hr 1 (by decide)
  have hu2 : inverseMoment n p n 2=0 := completeSquareBlock p r hp h7 hr
  have hu4 : inverseMoment n p n 4=0 := completeFourthBlock p r hp h7 hr
  dsimp only
  constructor
  · apply h2unit.mul_left_cancel
    have h := strictShuffle n p n 1 3
    rw [←hsym,hu1,show 1+3=4 by decide,hu4] at h
    linear_combination h
  · apply h2unit.mul_left_cancel
    have h := strictShuffle n p n 2 2
    rw [show 2+2=4 by decide,hu4,hu2] at h
    linear_combination h
end BalaTower
end

-- H2PartPairLinear
section
namespace BalaTower

section
variable {R : Type*} [CommRing R] (f g u v : ℕ→R) (a : R) (m : ℕ)

theorem pairSum_add_left : pairSum (fun i => f i + u i) g m =
    pairSum f g m+pairSum u g m := by
  simp only [pairSum,Finset.sum_add_distrib,add_mul]

theorem pairSum_add_right : pairSum f (fun i => g i + v i) m =
    pairSum f g m+pairSum f v m := by
  simp only [pairSum,mul_add,Finset.sum_add_distrib]

theorem pairSum_mul_left : pairSum (fun i => a*f i) g m=a*pairSum f g m := by
  simp only [pairSum,←Finset.mul_sum,mul_assoc]

theorem pairSum_mul_right : pairSum f (fun i => a*g i) m=a*pairSum f g m := by
  unfold pairSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem pairShiftThree (q w : ℕ→R) (ha : a^3=0) :
    pairSum (fun i=>f i-a*u i+a^2*q i) (fun i=>g i-2*a*v i+3*a^2*w i) m =
      pairSum f g m-a*(pairSum u g m+2*pairSum f v m)+
        a^2*(pairSum q g m+2*pairSum u v m+3*pairSum f w m) := by
  simp only [sub_eq_add_neg,←neg_mul,pairSum_add_left,pairSum_add_right,
    pairSum_mul_left,pairSum_mul_right]
  linear_combination (-3*pairSum u w m-2*pairSum q v m+3*a*pairSum q w m)*ha

end
end BalaTower
end

-- H2PartPairTaylor
section
namespace BalaTower

theorem pairTaylor {S : Type*} [CommRing S] (f g u v : ℕ→S) (z : S) (hz : z^2=0) (n : ℕ) :
    pairSum (fun i => f i+z*u i) (fun i => g i+z*v i) n =
      pairSum f g n + z*(pairSum u g n+pairSum f v n) := by
  simp only [pairSum_add_left,pairSum_add_right,pairSum_mul_left,pairSum_mul_right]
  linear_combination (pairSum u v n)*hz

theorem pairToTriangle (M p m a b : ℕ) :
    pairSum (invTerm M p a) (invTerm M p b) m =
    triangular (indices p m) (fun i => ((i:ZMod M)⁻¹)^a) (fun i => ((i:ZMod M)⁻¹)^b) := by
  unfold pairSum
  unfold triangular
  rw [Finset.sum_comm]
  rw [show ∑ j ∈ Finset.range m,(∑ i∈Finset.range j, invTerm M p a i)*invTerm M p b j =
    ∑ j∈indices p m, (∑ i∈Finset.range j, invTerm M p a i)*((j:ZMod M)⁻¹)^b by
      simp only [indices,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h:p∣j <;> simp [invTerm,h]]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_mul]
  have hjlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  rw [show (∑ i∈Finset.range j, invTerm M p a i*((j:ZMod M)⁻¹)^b) =
      ∑ i ∈ (Finset.range m).filter (fun i=>i < j),invTerm M p a i*((j:ZMod M)⁻¹)^b by
    congr 1; ext i; simp only [Finset.mem_filter,Finset.mem_range]; omega]
  simp only [indices,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p∣i <;> by_cases hij : i < j <;> simp [invTerm,h,hij]

theorem pairTaylor12 {S : Type*} [CommRing S] (f g u v : ℕ→S) (z : S) (hz : z^2=0) (n : ℕ) :
    pairSum (fun i => f i-z*u i) (fun i => g i-2*z*v i) n =
      pairSum f g n - z*(pairSum u g n+2*pairSum f v n) := by
  simp only [sub_eq_add_neg,←neg_mul,pairSum_add_left,pairSum_add_right,
    pairSum_mul_left,pairSum_mul_right]
  linear_combination 2*(pairSum u v n)*hz

end BalaTower
end

-- H2PartShiftTerm
section
namespace BalaTower

theorem shiftTwoTerms (p r k i : ℕ) [NeZero p] (hp : p.Prime) (hr : 0 < r) :
    let n := p^r
    let z := ((k*n:ℕ):ZMod (n^2))
    let F := invTerm (n^2) p
    F 1 (k*n+i) = F 1 i-z*F 2 i ∧ F 2 (k*n+i) = F 2 i-2*z*F 3 i := by
  let n := p^r
  let z := ((k*n:ℕ):ZMod (n^2))
  let R := ZMod (n^2)
  have hz : z^2=0 := by
    change (((k*n:ℕ):ZMod (n^2)))^2=0
    rw [←Nat.cast_pow,mul_pow,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have hmul : p∣k*n := dvd_mul_of_dvd_right (dvd_pow_self _ (show r≠0 by omega)) _
  dsimp only
  change invTerm (n^2) p 1 (k*n+i)=_ ∧ invTerm (n^2) p 2 (k*n+i)=_
  by_cases hi:p∣i
  · simp [invTerm,hi,Nat.dvd_add_right hmul]
  · have hunit : IsUnit (i:R) := by
      change IsUnit (i:ZMod ((p^r)^2))
      rw [←pow_mul]
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr hi
    let u:=hunit.unit
    let v : R := ↑(u⁻¹)
    have hui : (u:R)=i := hunit.unit_spec
    have hvi : v=(i:R)⁻¹ := by rw [←hui]; exact (ZMod.inv_coe_unit (n:=n^2) u).symm
    have he : (z*v)^2=0 := by rw [mul_pow,hz,zero_mul]
    have he3 : (z*v)^3=0 := by rw [pow_succ _ 2,he,zero_mul]
    let t:=shiftedUnit u (z*v) he3
    have ht : (t:R)=((k*n+i:ℕ):R) := by
      rw [Nat.cast_add]
      change (u:R)*(1+z*v)=z+(i:R)
      rw [←hui,mul_add,mul_one,add_comm]
      congr 1
      calc
        (u:R)*(z*v) = z*((u:R)*v) := by ring
        _=z := by rw [show (u:R)*v=1 from u.val_inv,mul_one]
    have hti : (↑(t⁻¹):R)=((k*n+i:ℕ):R)⁻¹ := by rw [←ht]; exact (ZMod.inv_coe_unit (n:=n^2) t).symm
    simp only [invTerm,Nat.dvd_add_right hmul,hi,if_false,pow_one]
    change (((k*n+i:ℕ):R)⁻¹)=(i:R)⁻¹-z*((i:R)⁻¹)^2 ∧
      (((k*n+i:ℕ):R)⁻¹)^2=((i:R)⁻¹)^2-2*z*((i:R)⁻¹)^3
    rw [←hti,←hvi]
    change (↑((shiftedUnit u (z*v) he3)⁻¹):R)=_ ∧ (↑((shiftedUnit u (z*v) he3)⁻¹):R)^2=_
    rw [shiftedUnit_inv,he,add_zero]
    change v*(1-z*v)=_ ∧ (v*(1-z*v))^2=_
    constructor
    · ring
    · linear_combination v^4*hz

end BalaTower
end

-- H2PartPairScale
section
namespace BalaTower

theorem projectTwoWeights {M d : ℕ} (hd : d∣M) (p n a b : ℕ)
   (hu : ∀ i : ℕ, ¬p∣i → IsUnit (i:ZMod M)) :
    ZMod.castHom hd (ZMod d) (pairSum (invTerm M p a) (invTerm M p b) n) =
      pairSum (invTerm d p a) (invTerm d p b) n := by
  have hterm (s i : ℕ) := mapInvTerm M d hd p s i (hu i)
  simp only [pairSum,map_sum,map_mul,hterm]

theorem shiftPairScale (p r k : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (hr : 0 < r) :
    let n:=p^r
    let M:=n^2
    pairSum (fun i => invTerm M p 1 (k*n+i)) (fun i => invTerm M p 2 (k*n+i)) n =
      order12 M p n := by
  let n := p^r
  let M := n^2
  let F := invTerm M p
  let z := ((k*n:ℕ):ZMod M)
  have hz : z^2=0 := by
    change (((k*n:ℕ):ZMod (n^2)))^2=0
    rw [←Nat.cast_pow,mul_pow,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have ht1 (i : ℕ) := (shiftTwoTerms p r k i hp hr).1
  have ht2 (i : ℕ) := (shiftTwoTerms p r k i hp hr).2
  have hp2 (i : ℕ) (h : ¬p∣i) : IsUnit (i:ZMod M) := by
    change IsUnit (i:ZMod ((p^r)^2))
    rw [←pow_mul]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr h
  have hu : (n:ZMod M)*(pairSum (F 2) (F 2) n+2*pairSum (F 1) (F 3) n)=0 := by
    apply times_modulus_of_cast_zero
    dsimp only [F]
    rw [map_add,map_mul,map_ofNat,projectTwoWeights _ _ _ _ _ hp2, projectTwoWeights _ _ _ _ _ hp2,
      pairToTriangle, pairToTriangle]
    obtain ⟨h13,h22⟩ := strictFourZero p r hp hr h7
    change strictTwo n p n 2 2+2*strictTwo n p n 1 3=0
    rw [h22,h13,mul_zero,add_zero]
  change pairSum (fun i => F 1 (k*n+i)) (fun i => F 2 (k*n+i)) n=pairSum (F 1) (F 2) n
  have h1 : (fun i => F 1 (k*n+i)) = fun i=>F 1 i-z*F 2 i := funext ht1
  have h2 : (fun i => F 2 (k*n+i)) = fun i=>F 2 i-2*z*F 3 i := funext ht2
  rw [h1,h2,pairTaylor12 _ _ _ _ z hz]
  have hzk : z=(k:ZMod M)*(n:ZMod M) := Nat.cast_mul k n
  rw [hzk]
  linear_combination -(k:ZMod M)*hu

theorem pairScaleSquare (p r k : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (hr : 0 < r) :
    let n := p^r
    order12 (n^2) p (k*n)=(k:ZMod (n^2))*order12 (n^2) p n := by
  let n:=p^r
  let M:=n^2
  let F:=invTerm M p
  change order12 M p (k*n) = _
  induction k with
  | zero => simp [order12,pairSum]
  | succ k ih =>
    change pairSum (F 1) (F 2) ((k+1)*n)=_
    rw [Nat.succ_mul,splitPair,shiftPairScale p r k hp h7 hr]
    change order12 M p (k*n) + _ + _ = _
    rw [ih,singleAsSum]
    have hz := strongOdd p r k 1 hp h7 hr (Or.inl rfl)
    rw [hz,zero_mul,add_zero]
    push_cast
    ring

end BalaTower
end

-- H2PartShiftThree
section
namespace BalaTower

theorem shiftTwoTermsThree (p r k i : ℕ) [NeZero p] (hp : p.Prime) (hr : 0 < r) :
    let n := p^r
    let z := ((k*n:ℕ):ZMod (n^3))
    let F := invTerm (n^3) p
    F 1 (k*n+i) = F 1 i-z*F 2 i+z^2*F 3 i ∧ F 2 (k*n+i) = F 2 i-2*z*F 3 i+3*z^2*F 4 i := by
  let n := p^r
  let z := ((k*n:ℕ):ZMod (n^3))
  let R := ZMod (n^3)
  have hz : z^3=0 := by
    change (((k*n:ℕ):ZMod (n^3)))^3=0
    rw [←Nat.cast_pow,mul_pow,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have hmul : p∣k*n := dvd_mul_of_dvd_right (dvd_pow_self _ (show r≠0 by omega)) _
  dsimp only
  change invTerm (n^3) p 1 (k*n+i)=_ ∧ invTerm (n^3) p 2 (k*n+i)=_
  by_cases hi:p∣i
  · simp [invTerm,hi,Nat.dvd_add_right hmul]
  · have hunit : IsUnit (i:R) := by
      change IsUnit (i:ZMod ((p^r)^3))
      rw [←pow_mul]
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr hi
    let u:=hunit.unit
    let v : R := ↑(u⁻¹)
    have hui : (u:R)=i := hunit.unit_spec
    have hvi : v=(i:R)⁻¹ := by rw [←hui]; exact (ZMod.inv_coe_unit (n:=n^3) u).symm
    have he3 : (z*v)^3=0 := by rw [mul_pow,hz,zero_mul]
    let t:=shiftedUnit u (z*v) he3
    have ht : (t:R)=((k*n+i:ℕ):R) := by
      rw [Nat.cast_add]
      change (u:R)*(1+z*v)=z+(i:R)
      rw [←hui,mul_add,mul_one,add_comm]
      congr 1
      calc
        (u:R)*(z*v) = z*((u:R)*v) := by ring
        _=z := by rw [show (u:R)*v=1 from u.val_inv,mul_one]
    have hti : (↑(t⁻¹):R)=((k*n+i:ℕ):R)⁻¹ := by rw [←ht]; exact (ZMod.inv_coe_unit (n:=n^3) t).symm
    simp only [invTerm,Nat.dvd_add_right hmul,hi,if_false,pow_one]
    change (((k*n+i:ℕ):R)⁻¹)=(i:R)⁻¹-z*((i:R)⁻¹)^2+z^2*((i:R)⁻¹)^3 ∧
      (((k*n+i:ℕ):R)⁻¹)^2=((i:R)⁻¹)^2-2*z*((i:R)⁻¹)^3+3*z^2*((i:R)⁻¹)^4
    rw [←hti,←hvi]
    change (↑((shiftedUnit u (z*v) he3)⁻¹):R)=_ ∧ (↑((shiftedUnit u (z*v) he3)⁻¹):R)^2=_
    rw [shiftedUnit_inv_sq,shiftedUnit_inv]
    change v*(1-z*v+(z*v)^2)=_ ∧ v^2*(1-2*(z*v)+3*(z*v)^2)=_
    constructor <;> ring

end BalaTower
end

-- H2PartCross
section
namespace BalaTower

theorem crossOfProjections (M d m : ℕ) [NeZero M] (hM : M=d*m)
    (hd : d∣M) (hm : m∣M) (a b : ZMod M)
    (ha : ZMod.castHom hd (ZMod d) a=0) (hb : ZMod.castHom hm (ZMod m) b=0) :
    a*b=0 := by
  rw [←ZMod.natCast_zmod_val a] at ha ⊢
  rw [←ZMod.natCast_zmod_val b] at hb ⊢
  rw [map_natCast,ZMod.natCast_eq_zero_iff] at ha hb
  rw [←Nat.cast_mul,ZMod.natCast_eq_zero_iff]
  exact dvd_trans (dvd_of_eq hM) (Nat.mul_dvd_mul ha hb)

theorem crossPrimeZero (p k : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) :
    let F := invTerm (p^3) p
    (∑ i∈Finset.range (k*p), F 1 i)*(∑ j∈Finset.range p,F 2 (k*p+j))=0 := by
  dsimp only
  let d : p^2∣p^3 := pow_dvd_pow _ (by decide)
  let m : p∣p^3 := dvd_pow_self _ (by decide)
  apply crossOfProjections (p^3) (p^2) p (pow_succ p 2) d m
  · rw [singleAsSum,projectPow p 3 2 _ 1 hp (by decide) (by decide)]
    exact (congrArg (fun n : ℕ => inverseMoment (n^2) p (k*n) 1=0) (pow_one p)).mp
      (strongOdd p 1 k 1 hp h7 (by decide) (Or.inl rfl))
  · have hterm (i : ℕ) := mapInvTerm (p^3) p m p 2 i
        (fun hi => (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).mpr hi)
    have hperiod (j : ℕ) : invTerm p p 2 (k*p+j)=invTerm p p 2 j := by
      simp only [invTerm,Nat.dvd_add_right (dvd_mul_left p k),Nat.cast_add,Nat.cast_mul,
        ZMod.natCast_self,mul_zero,zero_add]
    rw [map_sum]
    simp only [hterm,hperiod]
    rw [singleAsSum]
    exact (congrArg (fun n : ℕ => inverseMoment n p n 2=0) (pow_one p)).mp
      (completeSquareBlock p 1 hp h7 (by decide))
end BalaTower
end

-- H2PartPairPrime
section
namespace BalaTower

noncomputable def weightE (M p : ℕ) : ZMod M :=
  let F := invTerm M p
  pairSum (F 2) (F 2) p+2*pairSum (F 1) (F 3) p

noncomputable def weightE2 (M p : ℕ) : ZMod M :=
  let F := invTerm M p
  pairSum (F 3) (F 2) p+2*pairSum (F 2) (F 3) p+3*pairSum (F 1) (F 4) p

theorem shiftOrderFive (p k : ℕ) [NeZero p] (hp : p.Prime) :
    let M:=p^3
    let F:=invTerm M p
    let z:=((k*p:ℕ):ZMod M)
    pairSum (fun i=>F 1 (k*p+i)) (fun j=>F 2 (k*p+j)) p =
      order12 M p p-z*weightE M p+z^2*weightE2 M p := by
  let M:=p^3
  let F:=invTerm M p
  let z:=((k*p:ℕ):ZMod M)
  have hz : z^3=0 := by
    change (((k*p:ℕ):ZMod (p^3)))^3=0
    rw [←Nat.cast_pow,mul_pow,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have ht (i : ℕ) := (congrArg (fun n : ℕ =>
    let y:=((k*n:ℕ):ZMod (n^3))
    let f:=invTerm (n^3) p
    f 1 (k*n+i)=f 1 i-y*f 2 i+y^2*f 3 i ∧ f 2 (k*n+i)=f 2 i-2*y*f 3 i+3*y^2*f 4 i)
    (pow_one p)).mp (shiftTwoTermsThree p 1 k i hp (by decide))
  have h1 : (fun i=>F 1 (k*p+i))=fun i=>F 1 i-z*F 2 i+z^2*F 3 i := funext (fun i=>(ht i).1)
  have h2 : (fun i=>F 2 (k*p+i))=fun i=>F 2 i-2*z*F 3 i+3*z^2*F 4 i := funext (fun i=>(ht i).2)
  change pairSum (fun i=>F 1 (k*p+i)) (fun i=>F 2 (k*p+i)) p=_
  rw [h1,h2]
  exact pairShiftThree _ _ _ _ z p _ _ hz

def orderTaylorPolynomial {R : Type*} [CommRing R] (k n H E E₂ : R) : R :=
   6*k*H-3*k*(k-1)*n*E +k*(k-1)*(2*k-1)*n^2*E₂

theorem orderPrimePrefix (p k : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) :
    let M:=p^3
    6*order12 M p (k*p)=orderTaylorPolynomial (k:ZMod M) (p:ZMod M)
      (order12 M p p) (weightE M p) (weightE2 M p) := by
  let M:=p^3
  let F:=invTerm M p
  dsimp only
  induction k with
  | zero => simp [order12,pairSum,orderTaylorPolynomial]
  | succ k ih =>
    have hshift := shiftOrderFive p k hp
    have hcross := crossPrimeZero p k hp h7
    dsimp only at hshift hcross
    change 6*pairSum (F 1) (F 2) ((k+1)*p) = _
    rw [Nat.succ_mul,splitPair,hcross,add_zero,hshift,mul_add]
    change 6*order12 M p (k*p) + _ = _
    rw [ih]
    unfold orderTaylorPolynomial
    push_cast
    ring

theorem orderPrimeBase (p : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) :
    order12 (p^3) p (p^2)=(p:ZMod (p^3))*order12 (p^3) p p := by
  let M:=p^3
  let P : ZMod M:=p
  have h := orderPrimePrefix p p hp h7
  dsimp only at h
  rw [←sq] at h
  have hE : P^2*weightE M p=0 := by
    have hd : p∣M := dvd_pow_self p (by decide)
    change (p:ZMod M)^2*_=0
    rw [←Nat.cast_pow]
    apply times_cofactor M p (p^2) hd (by dsimp only [M]; ring) _
    have hu (i : ℕ) (hi : ¬p∣i) : IsUnit (i:ZMod M) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 3)).mpr hi
    unfold weightE
    rw [map_add,map_mul,map_ofNat,projectTwoWeights _ _ _ _ _ hu,projectTwoWeights _ _ _ _ _ hu,pairToTriangle,pairToTriangle]
    have hv := (congrArg (fun n : ℕ => strictTwo n p n 1 3=0 ∧ strictTwo n p n 2 2=0)
      (pow_one p)).mp (strictFourZero p 1 hp (by decide) h7)
    change strictTwo p p p 2 2 + 2*strictTwo p p p 1 3=0
    rw [hv.1,hv.2,mul_zero,add_zero]
  have hP : P^3=0 := by
    change (p:ZMod (p^3))^3=0
    rw [←Nat.cast_pow,ZMod.natCast_self]
  have h6 : IsUnit (6:ZMod M) :=
    by simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 3) (a:=6)).mpr
        (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  apply h6.mul_left_cancel
  change 6*order12 M p (p^2)=6*(P*order12 M p p)
  rw [h]
  unfold orderTaylorPolynomial
  linear_combination -3*(P-1)*hE+(P-1)*(2*P-1)*(weightE2 M p)*hP
end BalaTower
end

-- H2PartOrderNormalized
section
namespace BalaTower

theorem pairScaleAt (p t k w : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (ht : 0 < t)
    (hw : w ≤ t*2) :
    order12 (p^w) p (k*p^t)=(k:ZMod (p^w))*order12 (p^w) p (p^t) := by
  have h := pairScaleSquare p t k hp h7 ht
  dsimp only at h
  rw [←pow_mul] at h
  have h' := congrArg (ZMod.castHom (pow_dvd_pow p hw) (ZMod (p^w))) h
  simp only [map_mul,map_natCast,projectOrder p (t*2) w _ hp (by omega) hw] at h'
  exact h'

theorem fullOrderTower (p s : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) :
    let M:=p^(s+3)
    order12 M p (p^(s+2))=(p:ZMod M)^(s+1)*order12 M p p := by
  induction s with
  | zero =>
    change order12 (p^3) p (p^2) = (p:ZMod (p^3))^1*order12 (p^3) p p
    rw [pow_one]
    exact orderPrimeBase p hp h7
  | succ s ih =>
    let M:=p^(s+4)
    let P:ZMod M:=p
    have hscale := pairScaleAt p (s+2) p (s+4) hp h7 (by omega) (by omega)
    rw [←pow_succ' p (s+2)] at hscale
    have h : P*(order12 M p (p^(s+2))-P^(s+1)*order12 M p p)=0 := by
      conv_lhs => lhs; rw [←pow_one P]
      apply killByPower p (s+4) (s+3) 1 (by omega) (by omega)
      simp only [P,M,map_sub,map_mul,map_pow,map_natCast,
        projectOrder p (s+4) (s+3) _ hp (by omega) (by omega)]
      exact sub_eq_zero.mpr ih
    change order12 M p (p^(s+3))=P^(s+2)*order12 M p p
    rw [hscale]
    linear_combination h

/-- This holds uniformly for all t and gains a digit beyond the bound needed at r=3. -/
theorem orderRefinement (p t k : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) (ht : 0 < t) :
    let M:=p^(t+1)
    order12 M p (k*p^t)=((k*p^(t-1):ℕ):ZMod M)*order12 M p p := by
  have hs := pairScaleAt p t k (t+1) hp h7 ht (by omega)
  dsimp only
  rw [hs]
  by_cases ht1 : t=1
  · subst t; simp
  · obtain ⟨s,hs⟩ : ∃ s, t=s+2 := ⟨t-2,by omega⟩
    subst t
    rw [fullOrderTower p s hp h7]
    push_cast
    ring
end BalaTower
end

-- H2PartBoundMult
section
namespace BalaTower
theorem orderBound (p r : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) :
    order12 (p^r) p (p^(r+1)) = 0 := by
  induction r with
  | zero =>
    apply (congrArg (fun n : ℕ => order12 n p (p^(0+1))=0) (pow_zero p)).mpr
    exact Subsingleton.elim _ _
  | succ r ih =>
    have hscale := pairPeriod p (r+1) p hp h7 (by omega)
    dsimp only at hscale
    rw [←pow_succ' p (r+1)] at hscale
    rw [hscale]
    apply times_cofactor _ (p^r) p (pow_dvd_pow p (show r ≤ r+1 by omega)) (pow_succ p r) _
    rw [projectOrder p (r+1) r _ hp (by omega) (by omega)]
    exact ih

theorem orderBoundMultiple (p r k : ℕ) [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) :
    order12 (p^r) p (k*p^(r+1)) = 0 := by
  have hscale := pairPeriod p (r+1) k hp h7 (by omega)
  dsimp only at hscale
  have h := congrArg (ZMod.castHom (pow_dvd_pow p (show r ≤ r+1 by omega)) (ZMod (p^r))) hscale
  simp only [map_mul,map_natCast,projectOrder p (r+1) r _ hp (by omega) (by omega)] at h
  rw [h,orderBound p r hp h7,mul_zero]
end BalaTower
end

-- H1PartDual
section
namespace BalaCubic.BinomialDual
open Finset
namespace Modular
variable {R : Type*} [CommRing R]

def B' (u : ℕ → R) (n : ℕ) := ∑ k ∈ range n, (-1:R)^k * n.choose (k+1) * u (k+1)
def D' (a u : ℕ → R) (n : ℕ) := a n * u n
def V' (a u : ℕ → R) (n : ℕ) := ∑ k ∈ range n, a (k+1) * u (k+1)

private theorem invChoose (a : ℕ → R) {n k : ℕ}
    (hn : ((n+1:ℕ):R)*a (n+1)=1) (hk : ((k+1:ℕ):R)*a (k+1)=1) :
    (n.choose k:R)*a (k+1) = ((n+1).choose (k+1):R)*a (n+1) := by
  have h := congrArg (Nat.cast : ℕ → R) (Nat.add_one_mul_choose_eq n k)
  push_cast at *
  linear_combination a (n+1)*a (k+1)*h - (n.choose k:R)*a (k+1)*hn +
    ((n+1).choose (k+1):R)*a (n+1)*hk

theorem BD'_eq_VB' (a u : ℕ → R) {n : ℕ}
    (h : ∀ k < n, ((k+1:ℕ):R)*a (k+1)=1) : B' (D' a u) n = V' a (B' u) n := by
  induction n with
  | zero => simp [B',V']
  | succ n ih =>
    rw [V',sum_range_succ]
    change B' (D' a u) (n+1) = V' a (B' u) n + a (n+1)*B' u (n+1)
    rw [←ih (fun k hk => h k (by omega))]
    unfold B' D'
    rw [Finset.mul_sum]
    have padd : ∑ k ∈ range n, (-1:R)^k * n.choose (k+1) * (a (k+1)*u (k+1)) =
      ∑ k ∈ range (n+1), (-1:R)^k * n.choose (k+1) * (a (k+1)*u (k+1)) := by
      rw [sum_range_succ]; simp
    rw [padd, ←sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have hkey := invChoose a (h n (by omega)) (h k (mem_range.mp hk))
    have hsum := congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_succ n k)
    push_cast at hsum
    linear_combination ((-1:R)^k)*a (k+1)*u (k+1)*hsum + ((-1:R)^k)*u (k+1)*hkey

private theorem nParts (a s : ℕ → R) (n : ℕ) :
    ∑ k ∈ range n, (a k-a (k+1))*s (k+1) =
      (∑ k ∈ range n, a k*(s (k+1)-s k)) + a 0*s 0 - a n*s n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, sum_range_succ, ih]; ring

theorem BV'_eq_DB' (a u : ℕ → R) {n : ℕ}
    (h : ∀ k < n, ((k+1:ℕ):R)*a (k+1)=1) : B' (V' a u) n = D' a (B' u) n := by
  cases n with
  | zero => simp [B',D']
  | succ n =>
    let w (k : ℕ) : R := (-1:R)^k*(n.choose k:R)
    have hw (k : ℕ) : (-1:R)^k*((n+1).choose (k+1):R) = w k-w (k+1) := by
      dsimp [w]; rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]; ring
    have hs (k : ℕ) : V' a u (k+1)-V' a u k = a (k+1)*u (k+1) := by
      rw [V',V',sum_range_succ]; ring
    unfold D' B'
    simp_rw [hw]
    rw [nParts, show w (n+1)=0 by simp [w], zero_mul, sub_zero,
      show V' a u 0=0 by simp [V'], mul_zero, add_zero, mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [hs,←hw]
    dsimp [w]
    linear_combination ((-1:R)^k)*u (k+1)*(invChoose a (h n (by omega)) (h k (mem_range.mp hk)))

theorem B'_one_succ (n : ℕ) : B' (fun _ => (1:R)) (n+1) = 1 := by
  have h := Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero n)
  have hq := congrArg (Int.castRingHom R) h
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_zero,
    map_natCast] at hq
  rw [sum_range_succ'] at hq
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at hq
  unfold B'
  simp only [mul_one]
  simp only [pow_succ, mul_neg, mul_one, neg_mul, sum_neg_distrib] at hq
  linear_combination -hq

private theorem vCong {a u v : ℕ → R} {n : ℕ}
    (h : ∀ k < n, u (k+1)=v (k+1)) : V' a u n = V' a v n := by
  apply sum_congr rfl
  intro k hk
  rw [h k (mem_range.mp hk)]

theorem BD2'_at (a u : ℕ → R) {n : ℕ}
    (h : ∀ k < n, ((k+1:ℕ):R)*a (k+1)=1) :
    B' (D' a (D' a u)) n = V' a (V' a (B' u)) n := by
  rw [BD'_eq_VB' a _ h]
  apply vCong
  intro k hk
  exact BD'_eq_VB' a u (fun j hj => h j (by omega))

theorem dualTwo (a : ℕ → R) {n : ℕ}
    (h : ∀ k < n, ((k+1:ℕ):R)*a (k+1)=1) :
    B' (D' a (D' a (fun _ => 1))) n = V' a (V' a (fun _ => 1)) n := by
  rw [BD2'_at a _ h]
  apply vCong
  intro k hk
  apply vCong
  exact fun j _ => B'_one_succ j

theorem dualFour (a : ℕ → R) {n : ℕ}
    (h : ∀ k < n, ((k+1:ℕ):R)*a (k+1)=1) :
    B' (D' a (D' a (V' a (V' a (fun _ => 1))))) n =
    V' a (V' a (D' a (D' a (fun _ => 1)))) n := by
  rw [BD2'_at a _ h]
  apply vCong
  intro k hk
  apply vCong
  intro j hj
  have hh : ∀ i < j+1, ((i+1:ℕ):R)*a (i+1)=1 := fun i hi => h i (by omega)
  rw [BV'_eq_DB' a _ hh]
  dsimp [D']
  rw [BV'_eq_DB' a _ hh]
  simp [D',B'_one_succ]

def single (a : ℕ → R) (s n : ℕ) : R := ∑ i ∈ range n, a (i+1)^s
def duo (a : ℕ → R) (s t n : ℕ) : R := ∑ j ∈ range n, a (j+1)^t * single a s j
def trio (a : ℕ → R) (s t v n : ℕ) : R := ∑ j ∈ range n, a (j+1)^v * duo a s t j

private theorem vv11 (a : ℕ → R) (n : ℕ) :
    V' a (V' a (fun _ => 1)) n = duo a 1 1 n + single a 2 n := by
  unfold V'
  simp only [mul_one]
  unfold duo
  rw [show single a 2 n = ∑ j ∈ range n, a (j+1)^2 by rfl, ←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [sum_range_succ]
  simp [single]
  ring

theorem weightFourDuality (a : ℕ → R) {n : ℕ}
    (h : ∀ k < n, ((k+1:ℕ):R)*a (k+1)=1)
    (c : ∀ k < n, (-1:R)^k*(n.choose (k+1):R)= -1) :
    trio a 1 1 2 n + duo a 1 3 n + duo a 2 2 n + duo a 3 1 n + 2*single a 4 n=0 := by
  have hd := dualFour a h
  have lhs : B' (D' a (D' a (V' a (V' a (fun _ => 1))))) n =
      -(trio a 1 1 2 n + duo a 1 3 n + duo a 2 2 n + single a 4 n) := by
    unfold B' D' trio
    change _ = -( (∑ k ∈ range n, _) + (∑ k ∈ range n, a (k+1)^3*single a 1 k)
        + (∑ k ∈ range n, a (k+1)^2*single a 2 k) + (∑ k ∈ range n, a (k+1)^4))
    simp only [←sum_add_distrib,←sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    rw [c k (mem_range.mp hk), vv11,show duo a 1 1 (k+1) =
      duo a 1 1 k+a (k+1)^1*single a 1 k by exact sum_range_succ _ _,
      show single a 2 (k+1)=single a 2 k+a (k+1)^2 by exact sum_range_succ _ _]
    ring
  have rhs : V' a (V' a (D' a (D' a (fun _ => 1)))) n = duo a 3 1 n+single a 4 n := by
    unfold V' D' duo
    rw [show single a 4 n = ∑ k ∈ range n, a (k+1)^4 by rfl, ←sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rw [sum_range_succ]
    simp only [mul_one,←pow_succ',←pow_succ,pow_one]
    unfold single
    ring
  rw [lhs,rhs] at hd
  linear_combination -hd
end Modular
end BalaCubic.BinomialDual
end

-- H1PartOrdered
section
open scoped BigOperators
namespace BalaCubic
noncomputable def pairSum {n : ℕ} {R : Type*} [CommRing R] (f g : Fin n → R) : R :=
  ∑ i, ∑ j, if i < j then f i*g j else 0

theorem pairStuffle {n : ℕ} {R : Type*} [CommRing R] (f g : Fin n → R) :
    pairSum f g + pairSum g f + (∑ i, f i*g i)=(∑ i, f i)*(∑ i, g i) := by
  classical
  unfold pairSum
  rw [Finset.sum_comm (f:=fun i j => if i < j then g i*f j else 0)]
  rw [Finset.sum_mul,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hd : f i*g i = ∑ j : Fin n, if i=j then f i*g j else 0 := by simp
  rw [hd,←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h|h|h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h,h.ne',h.not_gt,mul_comm]

theorem pairRev {n : ℕ} {R : Type*} [CommRing R] (f g : Fin n → R) :
    pairSum (fun i => f i.rev) (fun i => g i.rev)=pairSum g f := by
  classical
  unfold pairSum
  rw [Finset.sum_comm (f:=fun i j => if i < j then g i*f j else 0)]
  have h : ∀ i : Fin n, (∑ j : Fin n, if i < j then f i.rev*g j.rev else 0) =
      ∑ j : Fin n, if j < i.rev then g j*f i.rev else 0 := by
    intro i
    have k := Equiv.sum_comp (M:=R) (Fin.revPerm (n:=n))
      (fun j => if j < i.rev then g j*f i.rev else 0)
    simpa [Fin.rev_lt_iff,mul_comm] using k
  simp_rw [h]
  exact Equiv.sum_comp Fin.revPerm (fun i : Fin n => ∑ j : Fin n, if j < i then g j*f i else 0)

theorem weightFourPairs {n : ℕ} {R : Type*} [CommRing R] (w : Fin n → R)
    (rev : ∀ i, w i.rev= -w i) (h1 : ∑i, w i=0) (h2 : ∑i, w i^2=0)
    (h4 : ∑i, w i^4=0) (htwo : IsUnit (2:R)) :
    pairSum w (fun i => w i^3)=0 ∧ pairSum (fun i => w i^2) (fun i => w i^2)=0 := by
  have h13 := pairStuffle w (fun i => w i^3)
  have h22 := pairStuffle (fun i => w i^2) (fun i => w i^2)
  have hrev := pairRev w (fun i => w i^3)
  have eq : pairSum (fun i => w i.rev) (fun i => (w i.rev)^3)=pairSum w (fun i => w i^3) := by
    simp [pairSum,rev,pow_succ]
  rw [eq] at hrev
  rw [←hrev,h1,zero_mul] at h13
  rw [h2,zero_mul] at h22
  have hw1 (i : Fin n) : w i * w i^3 = w i^4 := by ring
  have hw2 (i : Fin n) : w i^2*w i^2 = w i^4 := by ring
  simp_rw [hw1] at h13
  simp_rw [hw2] at h22
  rw [h4,add_zero] at h13 h22
  constructor <;> apply htwo.mul_right_injective
  · linear_combination h13
  · linear_combination h22
end BalaCubic
end

-- H1PartRange
section
namespace BalaCubic
open scoped BigOperators

theorem finStrictPrefixSum {R : Type*} [AddCommMonoid R] (f : ℕ→R) {k n : ℕ} (hk : k ≤ n) :
    (∑ i : Fin n, if i.val < k then f i.val else 0) = ∑ i ∈ Finset.range k, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then f i else 0),←Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  omega

theorem strictPair {R : Type*} [CommRing R] (w : ℕ→R) (a b n : ℕ) :
    strictWord w [a,b] n = pairSum (fun i : Fin n => w i.val^b) (fun j => w j.val^a) := by
  unfold pairSum
  rw [Finset.sum_comm]
  simp only [strictWord,mul_one]
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [←finStrictPrefixSum (fun i => w i^b) (Nat.le_of_lt j.isLt), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _ = if i.val < j.val then _ else _
  split <;> simp_all [mul_comm]

end BalaCubic
end

-- H1PartField
section
namespace BalaCubic
open scoped BigOperators

/-- The complete inverse-power sum, indexed by the integers from one to p-1. -/
theorem harmonicSum_field (p s : ℕ) [Fact p.Prime] (hs : 0 < s) (hsp : s < p-1) :
    (∑ i : Fin (p-1), (((i.val+1 : ℕ) : ZMod p)⁻¹)^s) = 0 := by
  have h := FiniteField.sum_pow_lt_card_sub_one (ZMod p) s (by simpa using hsp)
  have hi := Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x => x^s)
  change (∑ x : ZMod p, x⁻¹^s) = _ at hi
  have hall := hi.trans h
  cases p with
  | zero => omega
  | succ n =>
    let f : Fin (n+1) → ZMod (n+1) := fun i => ((i.val : ZMod (n+1))⁻¹)^s
    let e := (ZMod.finEquiv (n+1)).toEquiv
    have hf (i : Fin (n+1)) : f i = (e i)⁻¹^s :=
      congrArg (fun z : ZMod (n+1) => z⁻¹^s) (ZMod.natCast_zmod_val (e i))
    have hsum : (∑ i, f i) = 0 := by
      simp only [hf]
      exact (Equiv.sum_comp e (fun z => z⁻¹^s)).trans hall
    rw [Fin.sum_univ_succ] at hsum
    simpa [f, Nat.ne_of_gt hs] using hsum

/-- Descending from a prime power preserves the inverses of each denominator in the block. -/
theorem cast_reciprocal (p m : ℕ) [hp : Fact p.Prime] (hm : 0 < m) (i : Fin (p-1)) :
    ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p)
      (((i.val+1 : ℕ) : ZMod (p^m))⁻¹) = (((i.val+1 : ℕ) : ZMod p)⁻¹) := by
  have hlt : i.val+1 < p := by have := i.isLt; omega
  have hcop := (hp.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i.val) hlt)).symm
  have hi := congrArg (ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p))
    (ZMod.coe_mul_inv_eq_one (i.val+1) (hcop.pow_right m))
  rw [map_mul, map_natCast, map_one] at hi
  exact (ZMod.inv_eq_of_mul_eq_one p _ _ hi).symm

theorem dvd_of_zero_reduction (p m : ℕ) [Fact p.Prime] (hm : 0 < m) (S : ZMod (p^m))
    (hS : ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) S=0) : (p : ZMod (p^m)) ∣ S := by
  change (ZMod.cast S : ZMod p) = 0 at hS
  rw [ZMod.cast_eq_val] at hS
  obtain ⟨c,hc⟩ := (ZMod.natCast_eq_zero_iff S.val p).mp hS
  refine ⟨(c : ZMod (p^m)), ?_⟩
  rw [← ZMod.natCast_zmod_val S, hc, Nat.cast_mul]

theorem harmonicSum_primePower_dvd (p m s : ℕ) [Fact p.Prime] (hm : 0 < m)
    (hs : 0 < s) (hsp : s < p-1) :
    (p : ZMod (p^m)) ∣ ∑ i : Fin (p-1), (((i.val+1 : ℕ) : ZMod (p^m))⁻¹)^s := by
  apply dvd_of_zero_reduction p m hm
  simp only [map_sum, map_pow, cast_reciprocal p m hm]
  exact harmonicSum_field p s hs hsp
end BalaCubic
end

-- H1PartPairField
section
namespace BalaCubic

noncomputable def invBlockPair (p modulus a b : ℕ) : ZMod modulus :=
  pairSum (fun i : Fin (p-1) => (((i.val+1 : ℕ) : ZMod modulus)⁻¹)^a)
    (fun i : Fin (p-1) => (((i.val+1 : ℕ) : ZMod modulus)⁻¹)^b)

theorem pairFieldFour (p : ℕ) [hp : Fact p.Prime] (h7 : 7 ≤ p) :
    invBlockPair p p 1 3 = 0 ∧ invBlockPair p p 3 1 = 0 ∧ invBlockPair p p 2 2 = 0 := by
  let w (i : Fin (p-1)) : ZMod p := ((i.val+1 : ℕ) : ZMod p)⁻¹
  have rev (i : Fin (p-1)) : w i.rev = -w i := by
    have hi : i.rev.val+1+(i.val+1)=p := by rw [Fin.val_rev]; have := i.isLt; omega
    have hc := congrArg (fun a : ℕ => (a : ZMod p)) hi
    rw [Nat.cast_add, ZMod.natCast_self] at hc
    have he := eq_neg_of_add_eq_zero_left hc
    dsimp only [w]
    rw [he,inv_neg]
  have h1 : (∑ i, w i)=0 := by simpa only [pow_one,w] using harmonicSum_field p 1 (by decide) (by omega)
  have h2 := harmonicSum_field p 2 (by decide) (by omega)
  have h4 := harmonicSum_field p 4 (by decide) (by omega)
  have hu : IsUnit (2:ZMod p) := isUnit_iff_ne_zero.mpr (by
    exact (ZMod.natCast_eq_zero_iff 2 p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  obtain ⟨h13,h22⟩ := weightFourPairs w rev h1 h2 h4 hu
  have hrev := pairRev w (fun i => w i^3)
  have h31 : pairSum (fun i => w i^3) w = 0 := by
    rw [←hrev]
    simpa [pairSum,rev,pow_succ] using h13
  simpa only [invBlockPair,pow_one,w] using And.intro h13 (And.intro h31 h22)

theorem map_invBlockPair (p m a b : ℕ) [Fact p.Prime] (hm : 0 < m) :
    ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) (invBlockPair p (p^m) a b) =
      invBlockPair p p a b := by
  classical
  simp only [invBlockPair,pairSum,map_sum,apply_ite,map_mul,map_pow,cast_reciprocal p m hm,map_zero]

theorem pairPrimePowerFour (p m : ℕ) [Fact p.Prime] (hm : 0 < m) (h7 : 7 ≤ p) :
    (p : ZMod (p^m)) ∣ invBlockPair p (p^m) 1 3 ∧
    (p : ZMod (p^m)) ∣ invBlockPair p (p^m) 3 1 ∧
    (p : ZMod (p^m)) ∣ invBlockPair p (p^m) 2 2 := by
  obtain ⟨h13,h31,h22⟩ := pairFieldFour p h7
  refine ⟨dvd_of_zero_reduction p m hm _ ?_,dvd_of_zero_reduction p m hm _ ?_,
    dvd_of_zero_reduction p m hm _ ?_⟩ <;> rw [map_invBlockPair] <;> assumption

end BalaCubic
end

-- H1PartProduct
section
open scoped BigOperators
namespace BalaCubic

theorem signedChooseProduct (p m : ℕ) (hp : p.Prime) (hm : 0 < m) (k : ℕ) (hk : k < p) :
    ((-1:ZMod (p^m))^k)*((p-1).choose k:ZMod (p^m)) =
      ∏ j ∈ Finset.range k, (1-(p:ZMod (p^m))*((j+1 : ℕ):ZMod (p^m))⁻¹) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu : IsUnit ((k+1:ℕ):ZMod (p^m)) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp hm).2
      (Nat.not_dvd_of_pos_of_lt (by omega) hk)
    have hinv := ZMod.mul_inv_of_unit _ hu
    have h := congrArg (fun t : ℕ => (t:ZMod (p^m))) (Nat.choose_succ_right_eq (p-1) k)
    push_cast [Nat.cast_sub (show k ≤ p-1 by omega),Nat.cast_sub (show 1 ≤ p by omega)] at h
    rw [Finset.prod_range_succ,←ih (by omega),pow_succ]
    apply hu.mul_right_injective
    push_cast at *
    linear_combination -((-1:ZMod (p^m))^k)*h+
      (p:ZMod (p^m))*(-1)^k*((p-1).choose k:ZMod (p^m))*hinv

theorem truncatedProduct {R : Type*} [CommRing R] (P : R) (w : ℕ → R) (k : ℕ) :
    ∃ a : R, ∏ i ∈ Finset.range k, (1-P*w i) =
      1-P*(∑ i ∈ Finset.range k, w i)+
      P^2*(∑ j ∈ Finset.range k, (∑ i ∈ Finset.range j, w i)*w j)+P^3*a := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨a*(1-P*w k)-(∑ j ∈ Finset.range k, (∑ i ∈ Finset.range j, w i)*w j)*w k,?_⟩
    rw [Finset.prod_range_succ, ha,Finset.sum_range_succ,Finset.sum_range_succ]
    ring
end BalaCubic
end

-- H1PartH112
section
namespace BalaCubic
open BinomialDual.Modular

theorem field112 (p : ℕ) [hp : Fact p.Prime] (h7 : 7 ≤ p) :
    strictWord (fun i : ℕ => ((i+1 : ℕ) : ZMod p)⁻¹) [2,1,1] (p-1)=0 := by
  let a (i : ℕ) : ZMod p := (i : ZMod p)⁻¹
  let w (i : ℕ) : ZMod p := a (i+1)
  have hrec (k : ℕ) (hk : k < p-1) : ((k+1 : ℕ):ZMod p)*a (k+1) = 1 := by
    apply mul_inv_cancel₀
    exact (ZMod.natCast_eq_zero_iff (k+1) p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hsig (k : ℕ) (hk : k < p-1) : (-1:ZMod p)^k*((p-1).choose (k+1): ZMod p) = -1 := by
    have h := signedChooseProduct p 1 hp.out (by decide) (k+1) (by omega)
    rw [pow_one p] at h
    simp only [ZMod.natCast_self,zero_mul,sub_zero,Finset.prod_const_one,pow_succ] at h
    linear_combination -h
  have H := weightFourDuality a hrec hsig
  have HH : strictWord w [2,1,1] (p-1)+strictWord w [3,1] (p-1)+
      strictWord w [2,2] (p-1)+strictWord w [1,3] (p-1)+2*strictWord w [4] (p-1)=0 := by
    simpa only [strictWord,trio,duo,single,w,mul_one] using H
  have h4 : strictWord w [4] (p-1)=0 := by
    simp only [strictWord,mul_one]
    rw [←Fin.sum_univ_eq_sum_range]
    exact harmonicSum_field p 4 (by decide) (by omega)
  have Hpair (i j : ℕ) : strictWord w [j,i] (p-1)=invBlockPair p p i j :=
    strictPair w j i (p-1)
  obtain ⟨h13,h31,h22⟩ := pairFieldFour p h7
  rw [Hpair 1 3,Hpair 2 2,Hpair 3 1,h13,h22,h31,h4] at HH
  simpa only [add_zero,mul_zero] using HH

theorem strictMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : ℕ → R) (b : ℕ → S) (l : List ℕ) (n : ℕ)
    (h : ∀ k < n, f (a k) = b k) :
    f (strictWord a l n) = strictWord b l n := by
  induction l generalizing n with
  | nil => simp [strictWord]
  | cons s l ih =>
    simp only [strictWord,map_sum,map_mul,map_pow]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn := Finset.mem_range.mp hk
    rw [h k hkn,ih k (fun i hi => h i (by omega))]

theorem primePower112 (p m : ℕ) [Fact p.Prime] (hm : 0 < m) (h7 : 7 ≤ p) :
    (p : ZMod (p^m)) ∣ strictWord (fun i : ℕ => ((i+1 : ℕ) : ZMod (p^m))⁻¹) [2,1,1] (p-1) := by
  apply dvd_of_zero_reduction p m hm
  have h := strictMap (ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p))
    (fun i : ℕ => ((i+1 : ℕ) : ZMod (p^m))⁻¹)
    (fun i : ℕ => ((i+1 : ℕ) : ZMod p)⁻¹) [2,1,1] (p-1)
    (fun k hk => cast_reciprocal p m hm ⟨k,hk⟩)
  rw [h,field112 p h7]
end BalaCubic
end

-- H1PartExpand
section
namespace BalaCubic
open scoped BigOperators

theorem weightedBinomialTwo {R : Type*} [CommRing R] (P : R) (w c : ℕ→R) (n : ℕ)
    (nil : P^5=0) (hc : ∀ k < n, c k= -(∏ i ∈ Finset.range (k+1), (1-P*w i))) :
    P^2*(∑ k ∈ Finset.range n, c k*w k^2) =
    -P^2*strictWord w [2] n +
     P^3*(strictWord w [2,1] n +strictWord w [3] n)-
     P^4*(strictWord w [2,1,1] n+strictWord w [3,1] n) := by
  have term (k:ℕ) (hk:k < n) : P^2*(c k*w k^2) = -P^2*(w k^2)+
      P^3*(w k^2*strictWord w [1] k +w k^3)-
      P^4*(w k^2*strictWord w [1,1] k+w k^3*strictWord w [1] k) := by
    obtain ⟨e,he⟩ := truncatedProduct P w (k+1)
    rw [hc k hk,he]
    simp only [strictWord,pow_one,mul_one]
    rw [Finset.sum_range_succ (fun i => w i),
      Finset.sum_range_succ (fun j => (∑ i ∈ Finset.range j, w i)*w j)]
    have comm (j : ℕ) : (∑ i ∈ Finset.range j, w i)*w j = w j*(∑ i ∈ Finset.range j, w i) := mul_comm _ _
    simp_rw [comm]
    linear_combination -(w k^2*e)*nil
  rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun k hk => term k (Finset.mem_range.mp hk))]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,strictWord,pow_one,mul_one]

theorem identifyOrdered12 {R : Type*} [CommRing R] (P : R) (w c : ℕ→R) (n : ℕ)
    (nil : P^5=0) (hc : ∀ k < n, c k= -(∏ i ∈ Finset.range (k+1), (1-P*w i)))
    (dual : (∑ k ∈ Finset.range n, c k*w k^2)=strictWord w [1,1] n+strictWord w [2] n)
    (h11 : 2*P^2*strictWord w [1,1] n= -P^2*strictWord w [2] n)
    (h3 : P^3*strictWord w [3] n=0) (h112 : P^4*strictWord w [2,1,1] n=0)
    (h13 : P^4*strictWord w [3,1] n=0) :
    2*P^3*strictWord w [2,1] n = 3*P^2*strictWord w [2] n := by
  have h := weightedBinomialTwo P w c n nil hc
  rw [dual] at h
  linear_combination -2*h + h11 - 2*h3 + 2*h112 + 2*h13
end BalaCubic
end

-- H1PartReflect
section
namespace BalaCubic
open scoped BigOperators

noncomputable def reciprocal (p : ℕ) (i : Fin (p-1)) : ZMod (p^5) :=
  ((i.val+1 : ℕ) : ZMod (p^5))⁻¹

noncomputable def harmonicFive (p s : ℕ) : ZMod (p^5) := ∑ i : Fin (p-1), reciprocal p i ^ s

theorem reciprocalComplement (p : ℕ) (hp : p.Prime) (i : Fin (p-1)) :
    reciprocal p i + reciprocal p i.rev = (p : ZMod (p^5))*reciprocal p i*reciprocal p i.rev := by
  have hi (k : Fin (p-1)) : (((k.val+1 : ℕ) : ZMod (p^5)))*reciprocal p k=1 := by
    apply ZMod.mul_inv_of_unit
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 5)).mpr
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := k.isLt; omega)
  have hc : i.val+1+(i.rev.val+1)=p := by rw [Fin.val_rev]; have := i.isLt; omega
  have hc' := congrArg (fun a : ℕ => (a : ZMod (p^5))) hc
  push_cast at hc'
  rw [←hc']
  have ha := hi i
  have hb := hi i.rev
  push_cast at ha hb
  linear_combination -reciprocal p i.rev * ha - reciprocal p i * hb

theorem weightedReflection {R : Type*} [CommRing R] (P x y : R)
    (zero5 : P^5=0) (h : x+y=P*x*y) :
    P*(x+y)+P^2*x^2+P^3*x^3+P^4*x^4=0 ∧
    P^3*(x^3+y^3+3*P*x^4)=0 := by
  constructor
  · linear_combination (P+P^2*x+P^3*x^2+P^4*x^3)*h + x^4*y*zero5
  · have hy : y = -x-P*x^2+P^2*x^2*y := by linear_combination (1+P*x)*h
    rw [show y^3=(-x-P*x^2+P^2*x^2*y)^3 from congrArg (fun a:R => a^3) hy]
    have hz (n : ℕ) (hn : 5 ≤ n) : P^n=0 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [pow_add,zero5,zero_mul]
    ring_nf
    simp [hz 5 (by decide),hz 6 (by decide),hz 7 (by decide),hz 8 (by decide),hz 9 (by decide)]

theorem sumReflection (p : ℕ) (hp : p.Prime) :
    let P := (p : ZMod (p^5))
    2*P*harmonicFive p 1+P^2*harmonicFive p 2+P^3*harmonicFive p 3+P^4*harmonicFive p 4=0 ∧
    2*P^3*harmonicFive p 3+3*P^4*harmonicFive p 4=0 := by
  let P := (p : ZMod (p^5))
  have hn : P^5=0 := by dsimp [P]; rw [← Nat.cast_pow, ZMod.natCast_self]
  have h (i : Fin (p-1)) := weightedReflection P (reciprocal p i) (reciprocal p i.rev) hn (reciprocalComplement p hp i)
  have perm (s : ℕ) : (∑ i : Fin (p-1), reciprocal p i.rev^s) = harmonicFive p s :=
    Equiv.sum_comp Fin.revPerm (fun i => reciprocal p i^s)
  have h1 := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => (h i).1)
  have h3 := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => (h i).2)
  simp only [Finset.sum_add_distrib,Finset.sum_const_zero,←Finset.mul_sum] at h1 h3
  change _ ∧ _
  have e := perm 1
  simp only [pow_one,harmonicFive] at e
  rw [e] at h1
  rw [perm 3] at h3
  dsimp [harmonicFive] at *
  simp only [pow_one] at *
  constructor
  · linear_combination h1
  · linear_combination h3
theorem scalarReflection (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (h4 : (p:ZMod (p^5)) ∣ harmonicFive p 4) :
    (p:ZMod (p^5))^3 * harmonicFive p 3=0 ∧
    2*(p:ZMod (p^5))*harmonicFive p 1= -(p:ZMod (p^5))^2*harmonicFive p 2 := by
  let P := (p:ZMod (p^5))
  have hn : P^5=0 := by dsimp [P]; rw [← Nat.cast_pow, ZMod.natCast_self]
  obtain ⟨t,ht⟩ := h4
  have hv : P^4*harmonicFive p 4=0 := by
    rw [ht]; change P^4*(P*t)=0; rw [←mul_assoc,←pow_succ,hn,zero_mul]
  have htwo : IsUnit (2:ZMod (p^5)) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 5) (a:=2)).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  obtain ⟨a,b⟩ := sumReflection p hp
  have h3 : P^3*harmonicFive p 3=0 := by
    apply htwo.mul_right_injective
    change 2*(P^3*harmonicFive p 3)=2*0
    linear_combination b-3*hv
  exact ⟨h3,by linear_combination a-h3-hv⟩
end BalaCubic
end

-- H1PartSingle
section
open scoped BigOperators
namespace BalaCubic
theorem primeScalarWords (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
   let P := (p:ZMod (p^5))
   let w := reciprocal p
   let h := harmonicFive p
   2*P*h 1= -P^2*h 2 ∧ P^3*h 3=0 ∧ P^4*h 4=0 ∧
   P^2*(h 1)^2=0 ∧ 2*P^2*pairSum w w= -P^2*h 2 ∧
   P^3*(pairSum w (fun i => w i^2)+pairSum (fun i => w i^2) w)=0 := by
  let : Fact p.Prime := ⟨hp⟩
  let P := (p:ZMod (p^5))
  let w := reciprocal p
  let h := harmonicFive p
  have hn : P^5=0 := by dsimp [P]; rw [←Nat.cast_pow,ZMod.natCast_self]
  have htwo : IsUnit (2:ZMod (p^5)) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 5) (a:=2)).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have field (s:ℕ) (hs:0 < s) (hsp:s < p-1) : P ∣ h s :=
    harmonicSum_primePower_dvd p 5 s (by decide) hs hsp
  obtain ⟨h3,hr⟩ := scalarReflection p hp h7 (field 4 (by decide) (by omega))
  obtain ⟨b,hb⟩ := field 2 (by decide) (by omega)
  obtain ⟨a,ha⟩ := field 1 (by decide) (by omega)
  obtain ⟨c,hc⟩ := field 4 (by decide) (by omega)
  change 2*P*h 1= -P^2*h 2 at hr
  have hh4 : P^4*h 4=0 := by rw [hc,←mul_assoc,←pow_succ,hn,zero_mul]
  have hh11 : P^2*(h 1)^2=0 := by
    apply htwo.mul_right_injective
    apply htwo.mul_right_injective
    have eq := congrArg (fun z : ZMod (p^5) => z^2) hr
    change (2*P*h 1)^2=(-(P^2)*(h 2))^2 at eq
    rw [hb] at eq
    linear_combination eq + (P*b^2)*hn
  have hh12 : P^3*(h 1*h 2)=0 := by rw [ha,hb]; linear_combination (a*b)*hn
  have h11 := pairStuffle w w
  have h12 := pairStuffle w (fun i => w i^2)
  have e (i : Fin (p-1)) : w i*w i=w i^2 := by ring
  have f (i : Fin (p-1)) : w i*w i^2=w i^3 := by ring
  simp_rw [e] at h11
  simp_rw [f] at h12
  have one : ∑ i, w i = h 1 := by simp [h,harmonicFive,w]
  rw [one] at h11 h12
  change pairSum w w+pairSum w w+h 2 = h 1*h 1 at h11
  change pairSum w (fun i => w i^2)+pairSum (fun i => w i^2) w+h 3 = h 1*h 2 at h12
  change P^3*h 3=0 at h3
  refine ⟨hr,h3,hh4,hh11,?_,?_⟩
  · linear_combination P^2*h11 + hh11
  · linear_combination P^3*h12 + hh12 - h3
end BalaCubic
end

-- H1PartOrdered12
section
namespace BalaCubic
open BinomialDual.Modular

theorem weightedOrdered12 (p : ℕ) [hp : Fact p.Prime] (h7 : 7 ≤ p) :
    let P := (p : ZMod (p^5))
    let w := fun i : ℕ => ((i+1 : ℕ) : ZMod (p^5))⁻¹
    2*P^3*strictWord w [2,1] (p-1)=3*P^2*strictWord w [2] (p-1) := by
  let P := (p : ZMod (p^5))
  let a := fun i : ℕ => (i : ZMod (p^5))⁻¹
  let w := fun i : ℕ => a (i+1)
  let c := fun i : ℕ => (-1:ZMod (p^5))^i*((p-1).choose (i+1):ZMod (p^5))
  have nil : P^5=0 := by dsimp [P]; rw [←Nat.cast_pow,ZMod.natCast_self]
  have hc (k : ℕ) (hk : k < p-1) : c k= -(∏ i ∈ Finset.range (k+1), (1-P*w i)) := by
    have h := signedChooseProduct p 5 hp.out (by decide) (k+1) (by omega)
    dsimp [c,P,w,a]
    rw [pow_succ (-1 : ZMod (p^5)) k] at h
    linear_combination -h
  have inv (k : ℕ) (hk : k < p-1) : ((k+1:ℕ):ZMod (p^5))*a (k+1)=1 := by
    apply ZMod.mul_inv_of_unit
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (by decide : 0 < 5)).mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have dual := dualTwo a inv
  have heq : (∑ k ∈ Finset.range (p-1), c k*w k^2)=strictWord w [1,1] (p-1)+strictWord w [2] (p-1) := by
    have hl : B' (D' a (D' a (fun _ => 1))) (p-1) = ∑ k ∈ Finset.range (p-1), c k*w k^2 := by
      unfold B' D'
      apply Finset.sum_congr rfl
      intro k _
      simp [c,w,pow_two]
    have hr : V' a (V' a (fun _ => 1)) (p-1)=strictWord w [1,1] (p-1)+strictWord w [2] (p-1) := by
      simp only [V',strictWord,pow_one,mul_one,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_range_succ]
      dsimp [w]
      ring
    exact hl.symm.trans (dual.trans hr)
  obtain ⟨_,h3,_,_,h11,_⟩ := primeScalarWords p hp.out h7
  have singleEq (s : ℕ) : strictWord w [s] (p-1)=harmonicFive p s := by
    simp only [strictWord,mul_one,harmonicFive]
    rw [←Fin.sum_univ_eq_sum_range]
    rfl
  have hpair : strictWord w [1,1] (p-1)=pairSum (reciprocal p) (reciprocal p) := by
    have one (i : Fin (p-1)) : w i.val^1 = reciprocal p i := by rw [pow_one]; rfl
    rw [strictPair]; simp only [one]
  have kill (S : ZMod (p^5)) (h : P ∣ S) : P^4*S=0 := by
    obtain ⟨j,rfl⟩ := h
    rw [←mul_assoc,←pow_succ,nil,zero_mul]
  have h13 : P^4*strictWord w [3,1] (p-1)=0 := by
    rw [strictPair]
    apply kill
    exact (pairPrimePowerFour p 5 (by decide) h7).1
  apply identifyOrdered12 P w c (p-1) nil hc heq
  · rw [hpair,singleEq]; exact h11
  · rw [singleEq]; exact h3
  · exact kill _ (primePower112 p 5 (by decide) h7)
  · exact h13

theorem weightedOrdered21 (p : ℕ) [hp : Fact p.Prime] (h7 : 7 ≤ p) :
    let P := (p : ZMod (p^5))
    let w := fun i : ℕ => ((i+1 : ℕ) : ZMod (p^5))⁻¹
    2*P^3*strictWord w [1,2] (p-1)= -(3*P^2*strictWord w [2] (p-1)) := by
  let P := (p : ZMod (p^5))
  let w := fun i : ℕ => ((i+1 : ℕ) : ZMod (p^5))⁻¹
  have h12 := weightedOrdered12 p h7
  change 2*P^3*strictWord w [2,1] (p-1)= _ at h12
  have hpair := (primeScalarWords p hp.out h7).2.2.2.2.2
  have hsum : P^3*(strictWord w [2,1] (p-1) + strictWord w [1,2] (p-1))=0 := by
    rw [strictPair w 2 1,strictPair w 1 2]
    have one (i : Fin (p-1)) : w i.val^1 = reciprocal p i := by rw [pow_one]; rfl
    simp only [one]; exact hpair
  change 2*P^3*strictWord w [1,2] (p-1)= -(3*P^2*strictWord w [2] (p-1))
  linear_combination 2*hsum-h12

end BalaCubic
end

-- H1PartTowerBase
section
namespace BalaTower

theorem dropCofactor (M d t : ℕ) [NeZero M] (ht : 0 < t) (hd : d ∣ M)
    (hM : M=t*d) (x : ZMod M) (h : (t : ZMod M)*x=0) :
    ZMod.castHom hd (ZMod d) x = 0 := by
  subst M
  rw [←ZMod.natCast_zmod_val x] at h ⊢
  rw [←Nat.cast_mul,ZMod.natCast_eq_zero_iff] at h
  rw [map_natCast,ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mul_dvd_mul_left ht h

theorem invTermPrefix (M p n s : ℕ) (hn : n < p) :
    (∑ i ∈ Finset.range (n+1), invTerm M p s i) =
    ∑ k ∈ Finset.range n, (((k+1 : ℕ):ZMod M)⁻¹)^s := by
  rw [Finset.sum_range_succ']
  simp only [invTerm,dvd_zero,if_true,add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn := Finset.mem_range.mp hk
  rw [if_neg (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]

theorem orderStrictWord (M p n : ℕ) (hn : n < p) :
    order12 M p (n+1) = BalaCubic.strictWord
      (fun k : ℕ => ((k+1 : ℕ):ZMod M)⁻¹) [2,1] n := by
  unfold order12 pairSum
  rw [Finset.sum_range_succ']
  simp only [Finset.range_zero,Finset.sum_empty,zero_mul,add_zero,BalaCubic.strictWord,mul_one]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn := Finset.mem_range.mp hk
  rw [invTermPrefix M p k 1 (by omega),invTerm,
    if_neg (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),mul_comm]

theorem doubleMomentNormalization (p : ℕ) [hp : Fact p.Prime] (h7 : 7 ≤ p) :
    2*(p:ZMod (p^3))*order12 (p^3) p p=3*inverseMoment (p^3) p p 2 := by
  let : NeZero (p^5) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hn : p-1 < p := by omega
  have ho := orderStrictWord (p^5) p (p-1) hn
  have hs := invTermPrefix (p^5) p (p-1) 2 hn
  rw [show p-1+1=p by omega] at ho hs
  rw [singleAsSum] at hs
  have h := BalaCubic.weightedOrdered12 p h7
  dsimp only at h
  rw [←ho] at h
  have he : BalaCubic.strictWord (fun k : ℕ => ((k+1 : ℕ):ZMod (p^5))⁻¹) [2] (p-1) =
      inverseMoment (p^5) p p 2 := by simpa only [BalaCubic.strictWord,mul_one] using hs.symm
  rw [he] at h
  have hd : p^3 ∣ p^5 := pow_dvd_pow _ (by decide)
  let x : ZMod (p^5) := 2*(p:ZMod (p^5))*order12 (p^5) p p-3*inverseMoment (p^5) p p 2
  have hx : ((p^2:ℕ):ZMod (p^5))*x=0 := by
    dsimp [x]; push_cast; linear_combination h
  have hc := dropCofactor (p^5) (p^3) (p^2) (by positivity) hd (by ring) x hx
  dsimp only [x] at hc
  simp only [map_sub,map_mul,map_ofNat,map_natCast,
    projectOrder p 5 3 p hp.out (by decide) (by decide),
    projectPow p 5 3 p 2 hp.out (by decide) (by decide)] at hc
  exact sub_eq_zero.mp hc

theorem primeOrder12Scalar (p : ℕ) [hp : Fact p.Prime] (h7 : 7 ≤ p) (c d : ℤ)
    (hs : inverseMoment (p^5) p p 2=(p:ZMod (p^5))*(c:ZMod (p^5))+(p:ZMod (p^5))^3*(d:ZMod (p^5))) :
    2*order12 (p^2) p p = 3*(c:ZMod (p^2)) := by
  let : NeZero (p^3) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hs3 := congrArg (ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 5)) (ZMod (p^3))) hs
  simp only [projectPow p 5 3 p 2 hp.out (by decide) (by decide),map_add,map_mul,map_pow,
    map_intCast,map_natCast] at hs3
  have nil : (p:ZMod (p^3))^3=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  rw [nil,zero_mul,add_zero] at hs3
  have norm := doubleMomentNormalization p h7
  rw [hs3] at norm
  have hx : (p:ZMod (p^3))*(2*order12 (p^3) p p-3*(c:ZMod (p^3)))=0 := by
    linear_combination norm
  have hc := dropCofactor (p^3) (p^2) p hp.out.pos (pow_dvd_pow p (by decide)) (by ring) _ hx
  simp only [map_sub,map_mul,map_ofNat,map_intCast,
    projectOrder p 3 2 p hp.out (by decide) (by decide)] at hc
  exact sub_eq_zero.mp hc

end BalaTower
end

-- H2PartScalarData
section
namespace BalaTower

theorem rowHarmonicData (p : ℕ) [hp : Fact p.Prime] (h7 : 7 ≤ p) :
    ∃ c d : ℤ, RowHarmonicData p c d := by
  let _ : NeZero p:=⟨hp.out.ne_zero⟩
  obtain ⟨c,d,h⟩ := chooseHarmonicConstants p hp.out h7
  refine ⟨c,d,h,h.firstCutoff hp.out h7,h.secondCutoff hp.out h7,?_,
    (fun t k ht=>ordinaryMoments p t k hp.out h7 ht),?_,?_,primeOrder12Scalar p h7 c d h.square⟩
  · intro t k ht
    rw [Nat.mul_comm 2 t,pow_mul]
    exact ⟨strongOdd p t k 1 hp.out h7 ht (Or.inl rfl),
      strongOdd p t k 3 hp.out h7 ht (Or.inr rfl)⟩
  · intro s k; exact orderBoundMultiple p s k hp.out h7
  · intro t k ht; exact orderRefinement p t k hp.out h7 ht

end BalaTower
end

-- H2PartFull
section
namespace BalaCubic
open BalaTower OMA.S_oeis_a364118

theorem towerRowDefects (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (r : ℕ) (hr : 2 ≤ r) :
    ∃ j a b : ℤ,
      u (p^r)-u (p^(r-1))=(p:ℚ)^(3*r)*(33*j+(p:ℚ)^3*a) ∧
      u (p^r-1)-u (p^(r-1)-1)=(p:ℚ)^(3*r)*(9*j+(p:ℚ)^3*b) := by
  letI : Fact p.Prime:=⟨hp⟩
  letI : NeZero p:=⟨hp.ne_zero⟩
  let R:=ZMod (p^(3*r+3))
  obtain ⟨c,d,har⟩:=rowHarmonicData p h7
  let q:R:=(4:R)⁻¹
  have h4 : IsUnit (4:R) := by
    have hlt : (4:ℕ) < p := by omega
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (show 0 < 3*r+3 by omega) (a:=4)).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) hlt)
  have hq : 4*q=1 := ZMod.mul_inv_of_unit _ h4
  let h:=2*q
  have hh : 2*h=1 := by dsimp [h]; linear_combination hq
  let K:R:=(p:R)^(3*r)*((c:R)*(-h))
  have hK : (p:R)^(3*r) ∣ K := ⟨(c:R)*(-h),rfl⟩
  have hmat (e : R) (he : e=1 ∨ e= -1) := transportFromNormalized p r c e h
    (show e^2=1 by rcases he with rfl|rfl <;> norm_num) hh
    (normalizedCorrection p r hp c d e q)
    (actualDecomposition p r h7 hr c d har e q hq (actualBaseline p r h7 hr e))
    (lowEvaluation p r h7 hr c d har e q hq)
  obtain ⟨hU,hV⟩:=pairedAscendingDefects p r K hmat
  exact liftTowerDefects p r hp K hK hU hV
end BalaCubic
end

theorem OMA.solution : OMA.R_oeis_a364118_R1.H2 := BalaCubic.towerRowDefects
