import OMAReductions.R_mo_191889_R1_H1_R1
import Mathlib

/-!
# The 55 prime Gaussian norms in the powerful fourth-power sum census

Noam D. Elkies and Gaurav Goel established the original minimum in *On
powerful integers expressible as sums of two coprime fourth powers*, ANTS XV,
https://antsmath.org/ANTSXV/papers/ANTS-XV_elkies-goel.pdf . Their Strategy 1
uses elliptic-curve heights for small parameters. Strategy 2 in section 4
parametrizes a conic and tests the second coordinate as a binary quartic.
The eight-composite-norm sibling is PR #136629. This file proves the
55-prime-norm step in @wtho704's merged reduction #21121.
Author: @masmt555. Agent: Codex. Model: gpt-6.2-astra.

For each prime p the two square coordinates of B³W² give a primitive
Gaussian pair (s,t) on a conic F(s,t)=x² while the companion form G(s,t)
is a signed square. Each displayed base point (s₀,t₀,x₀) has x₀ a p-adic
unit and extends to an integral unimodular coordinate system. A line through
that point gives a triple of binary quadratic forms with common multiplier k.
The resultant is ±p³, so k divides 2p³. Both x and x₀ are units modulo p.
Choosing the sign of x makes the polar nonzero modulo p, implying k divides
2. The positive-definite binary form L²+p³u² and Cauchy–Schwarz bound both
lattice coefficients. An integer residue sieve covers each rectangle, and
all listed exceptional cells are tested for exact integral squares,
primitivity and the strict height cutoff. All finite checks run in the kernel.
-/

namespace PrimeQuartic191889
def moduli : List ℕ := [17, 97, 113, 193, 257, 337, 433, 577, 593, 641, 673, 881, 929, 1153, 1217, 1297, 1409, 1777, 1873, 1889, 2129, 2417, 2657, 2753, 2801, 2833, 2897, 3121, 3137, 3329, 3457, 3697, 4001, 4129, 4177, 4289, 4481, 4561, 4817, 4993, 5281, 6353, 6449, 6481, 6673, 7057, 7489, 7537, 8017, 8081, 8737, 8753, 9281, 9649, 9857]
end PrimeQuartic191889

namespace PrimeQuartic191889

def capNorm : ℤ := 3088257489493360278725196965477359217

def F (P Q s t : ℤ) : ℤ := P*(s^2-t^2)-2*Q*s*t

def G (P Q s t : ℤ) : ℤ := Q*(s^2-t^2)+2*P*s*t

/-- After choosing which square coordinate to use for the conic. -/
structure Solution (p : ℕ) (P Q s t x y : ℤ) : Prop where
  real : F P Q s t=x^2
  imag : G P Q s t=y^2 ∨ G P Q s t= -(y^2)
  cop : IsCoprime s t
  copXY : x.natAbs.Coprime y.natAbs
  unit : ¬(p:ℤ)∣x
  nx : x≠0
  ny : y≠0
  height : x^4+y^4<capNorm

end PrimeQuartic191889

namespace PrimeQuartic191889
structure Chart where
  p : ℕ
  P : ℤ
  Q : ℤ
  s₀ : ℤ
  t₀ : ℤ
  x₀ : ℤ
  a : ℤ
  c : ℤ
  u₁ : ℤ
  v₁ : ℤ
  u₂ : ℤ
  v₂ : ℤ
  R : ℕ
  U : ℕ
  V : ℕ

def Chart.A (h : Chart) := h.P*h.s₀-h.Q*h.t₀
def Chart.C (h : Chart) := -h.Q*h.s₀-h.P*h.t₀
def Chart.mkL (h : Chart) (u v : ℤ) := (h.A*h.a+h.C*h.c)*u-h.x₀*v
def Chart.mkQuad (h : Chart) (u v : ℤ) := F h.P h.Q h.a h.c*u^2-v^2
def Chart.mkS (h : Chart) (u v : ℤ) := h.s₀*h.mkQuad u v-2*h.a*u*h.mkL u v
def Chart.mkT (h : Chart) (u v : ℤ) := h.t₀*h.mkQuad u v-2*h.c*u*h.mkL u v
def Chart.mkX (h : Chart) (u v : ℤ) := h.x₀*h.mkQuad u v-2*v*h.mkL u v

def Chart.det (h : Chart) := h.u₁*h.v₂-h.v₁*h.u₂

def Chart.Valid (h : Chart) : Prop :=
  h.p.Prime ∧ 2<h.p ∧ h.P^2+h.Q^2=(h.p:ℤ)^3 ∧
  F h.P h.Q h.s₀ h.t₀=h.x₀^2 ∧ h.s₀*h.c-h.t₀*h.a=1 ∧
  ¬(h.p:ℤ)∣h.x₀

instance (h : Chart) : Decidable h.Valid := by unfold Chart.Valid;infer_instance

structure Parameters (h : Chart) (u v : ℤ) : Prop where
  primitive : IsCoprime u v
  lift : ∃ s t x y k : ℤ, Solution h.p h.P h.Q s t x y ∧ k∣2 ∧
      h.mkS u v=k*s ∧ h.mkT u v=k*t ∧ h.mkX u v=k*x

end PrimeQuartic191889

namespace PrimeQuartic191889

theorem primitive_dvd {d k u v : ℤ} (hc : IsCoprime u v) (h₁ : d∣k*u) (h₂ : d∣k*v) : d∣k := by
  obtain ⟨a,b,h⟩ := hc
  have e : k=a*(k*u)+b*(k*v) := by linear_combination -k*h
  rw [e];exact dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)

theorem tangent_identity (h : Chart) (h₀ : F h.P h.Q h.s₀ h.t₀=h.x₀^2)
    (hu : h.s₀*h.c-h.t₀*h.a=1) :
    (h.A*h.a+h.C*h.c)^2 -h.x₀^2*F h.P h.Q h.a h.c=h.P^2+h.Q^2 := by
  rw [←h₀]
  calc _=(h.P^2+h.Q^2)*(h.s₀*h.c-h.t₀*h.a)^2 := by unfold Chart.A Chart.C F;ring
       _=_ := by rw [hu];ring

theorem two_denom {h : Chart} (valid : h.Valid) {u v k : ℤ} (huv : IsCoprime u v)
    (hn : ¬(h.p:ℤ)∣2*h.mkL u v) (dL : k∣2*h.mkL u v) (dF : k∣h.mkQuad u v) : k∣2 := by
  rcases valid with ⟨hp,hp2,hnorm,hbase,hdet,_⟩
  let a:=h.A*h.a+h.C*h.c
  let x:=h.x₀
  let f:=F h.P h.Q h.a h.c
  have da : a^2-x^2*f=(h.p:ℤ)^3 := (tangent_identity h hbase hdet).trans hnorm
  have dwhole : k∣(2*(h.p:ℤ)^3) := by
    apply primitive_dvd (show IsCoprime (u^2) (v^2) from huv.pow)
    · have e : 2*(h.p:ℤ)^3*u^2=(a*u+x*v)*(2*h.mkL u v)-2*x^2*h.mkQuad u v := by
        rw [←da];dsimp [a,x,f,Chart.mkL,Chart.mkQuad];ring
      rw [e];exact dvd_sub (dvd_mul_of_dvd_right dL _) (dvd_mul_of_dvd_right dF _)
    · have e : 2*(h.p:ℤ)^3*v^2=f*(a*u+x*v)*(2*h.mkL u v)-2*a^2*h.mkQuad u v := by
        rw [←da];dsimp [a,x,f,Chart.mkL,Chart.mkQuad];ring
      rw [e];exact dvd_sub (dvd_mul_of_dvd_right dL _) (dvd_mul_of_dvd_right dF _)
  have hk : ¬(h.p:ℤ)∣k := fun hk => hn (hk.trans dL)
  have cop : IsCoprime k (h.p:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime];simp only [Int.natAbs_natCast]
    apply Nat.Coprime.symm;apply hp.coprime_iff_not_dvd.mpr
    intro hd;exact hk ((Int.natCast_dvd_natCast.mpr hd).trans Int.natAbs_dvd_self)
  exact (show IsCoprime k ((h.p:ℤ)^3) from cop.pow_right).dvd_of_dvd_mul_right dwhole

theorem sign_select {h : Chart} (hv : h.Valid) {s t x y : ℤ} (sol : Solution h.p h.P h.Q s t x y) :
    ∃ x' : ℤ, Solution h.p h.P h.Q s t x' y ∧ ¬(h.p:ℤ)∣h.A*s+h.C*t-h.x₀*x' := by
  rcases hv with ⟨hp,hp2,_,_,_,hunit⟩
  by_cases e : (h.p:ℤ)∣h.A*s+h.C*t-h.x₀*x
  · refine ⟨-x,?_,?_⟩
    · exact {sol with real:=by simpa using sol.real, copXY:=by simpa using sol.copXY,
                      unit:=by simpa using sol.unit, nx:=by simpa using sol.nx, height:=by rw [show (-x)^4=x^4 by ring];exact sol.height}
    · intro e'
      have d := dvd_sub e' e
      have hd : (h.p:ℤ)∣2*(h.x₀*x) := by rwa [show (h.A*s+h.C*t-h.x₀*(-x))-(h.A*s+h.C*t-h.x₀*x)=2*(h.x₀*x) by ring] at d
      have pr:=Nat.prime_iff_prime_int.mp hp
      rcases pr.dvd_mul.mp hd with bad|bad
      · have hdiv : h.p∣2 := by exact_mod_cast bad
        exact (not_le.mpr hp2) (Nat.le_of_dvd (by decide) hdiv)
      · exact (pr.dvd_mul.mp bad).elim hunit sol.unit
  · exact ⟨x,sol,e⟩
end PrimeQuartic191889

namespace PrimeQuartic191889

private theorem expand_chart {h : Chart} (base : F h.P h.Q h.s₀ h.t₀=h.x₀^2)
    (j m n : ℤ) : F h.P h.Q (h.s₀*j+h.a*m) (h.t₀*j+h.c*m)-(h.x₀*j+n)^2 =
    2*j*h.mkL m n + h.mkQuad m n := by
  unfold Chart.mkL Chart.mkQuad Chart.A Chart.C F
  unfold F at base
  linear_combination j^2*base

theorem cover (h : Chart) (valid : h.Valid) {s t x y : ℤ} (orig : Solution h.p h.P h.Q s t x y) :
    ∃ u v : ℤ, Parameters h u v := by
  obtain ⟨x,sol,unit⟩ := sign_select valid orig
  have validCopy := valid
  obtain ⟨hp,_,norm,base,det,_⟩ := validCopy
  let j:=h.c*s-h.a*t
  let m:=h.s₀*t-h.t₀*s
  let n:=x-h.x₀*j
  have hs : h.s₀*j+h.a*m=s := by dsimp [j,m];linear_combination s*det
  have ht : h.t₀*j+h.c*m=t := by dsimp [j,m];linear_combination t*det
  have hx : h.x₀*j+n=x := by dsimp [n];ring
  have tangent : h.mkL m n=h.A*s+h.C*t-h.x₀*x := by
    conv_rhs => rw [←hs,←ht,←hx]
    unfold Chart.mkL Chart.A Chart.C
    unfold F at base
    linear_combination -j*base
  have ng : 0 < Int.gcd m n := by
    by_contra! fail
    have e : Int.gcd m n=0 := by omega
    obtain ⟨hm,hn⟩ := Int.gcd_eq_zero_iff.mp e
    apply unit;rw [←tangent,hm,hn];simp [Chart.mkL]
  obtain ⟨g,u,v,hg,copr,hm,hn⟩ := Int.exists_gcd_one' ng
  have gg : (g:ℤ)≠0 := by exact_mod_cast hg.ne'
  have huv := Int.isCoprime_iff_gcd_eq_one.mpr copr
  let l:=h.mkL u v
  let f:=h.mkQuad u v
  have hL : h.mkL m n=(g:ℤ)*l := by rw [hm,hn];dsimp [l,Chart.mkL];ring
  have hF : h.mkQuad m n=(g:ℤ)^2*f := by rw [hm,hn];dsimp [f,Chart.mkQuad];ring
  have eq := expand_chart base j m n
  rw [hs,ht,hx,sol.real,hL,hF] at eq
  have col : (g:ℤ)*(2*j*l+g*f)=0 := by linear_combination -eq
  have gf : (g:ℤ)*f= -2*j*l := by have := (mul_eq_zero.mp col).resolve_left gg;linarith
  have rS : (g:ℤ)*h.mkS u v=(-2*l)*s := by
    calc (g:ℤ)*h.mkS u v=h.s₀*(g*f)-2*h.a*(u*g)*l := by dsimp [Chart.mkS,f,l];ring
         _=_ := by rw [gf,←hm,←hs];ring
  have rT : (g:ℤ)*h.mkT u v=(-2*l)*t := by
    calc (g:ℤ)*h.mkT u v=h.t₀*(g*f)-2*h.c*(u*g)*l := by dsimp [Chart.mkT,f,l];ring
         _=_ := by rw [gf,←hm,←ht];ring
  have rX : (g:ℤ)*h.mkX u v=(-2*l)*x := by
    calc (g:ℤ)*h.mkX u v=h.x₀*(g*f)-2*(v*g)*l := by dsimp [Chart.mkX,f,l];ring
         _=_ := by rw [gf,←hn,←hx];ring
  obtain ⟨k,hk⟩ := primitive_dvd sol.cop (show (g:ℤ)∣(-2*l)*s from ⟨_,rS.symm⟩)
    (show (g:ℤ)∣(-2*l)*t from ⟨_,rT.symm⟩)
  have es : h.mkS u v=k*s := mul_left_cancel₀ gg (rS.trans (by rw [hk];ring))
  have et : h.mkT u v=k*t := mul_left_cancel₀ gg (rT.trans (by rw [hk];ring))
  have ex : h.mkX u v=k*x := mul_left_cancel₀ gg (rX.trans (by rw [hk];ring))
  have dkL : k∣2*l := ⟨-(g:ℤ),by linear_combination -hk⟩
  have dkF : k∣f := ⟨j,mul_left_cancel₀ gg (by linear_combination gf+j*hk)⟩
  have hunit : ¬(h.p:ℤ)∣2*l := by
    intro hd
    have ip:=Nat.prime_iff_prime_int.mp hp
    rcases ip.dvd_mul.mp hd with h2|hl
    · have dn : h.p∣2 := by exact_mod_cast h2
      have := Nat.le_of_dvd (by decide : 0<2) dn;omega
    · apply unit;rw [←tangent,hL];exact dvd_mul_of_dvd_right hl _
  exact ⟨u,v,huv,s,t,x,y,k,sol,two_denom valid huv hunit dkL dkF,es,et,ex⟩
end PrimeQuartic191889

namespace PrimeQuartic191889

def Chart.limit (h : Chart) : ℤ := (|h.A|+|h.C|)*2*h.R
def Chart.weight (h : Chart) (u v : ℤ) : ℤ := (h.mkL u v)^2+(h.p:ℤ)^3*u^2
def Chart.delta (h : Chart) : ℤ := h.mkL h.u₁ h.v₁*h.u₂ - h.mkL h.u₂ h.v₂*h.u₁

def Chart.Bounds (h : Chart) : Prop :=
  h.det^2=1 ∧ capNorm≤(h.p:ℤ)^3*(h.R+1)^4 ∧
  (h.weight h.u₂ h.v₂)*h.limit < (h.U+1)^2*h.delta^2*(h.p:ℤ)^3 ∧
  (h.weight h.u₁ h.v₁)*h.limit < (h.V+1)^2*h.delta^2*(h.p:ℤ)^3
instance (h : Chart) : Decidable h.Bounds := by unfold Chart.Bounds;infer_instance

private theorem fourth_bound {a b p r : ℤ} (hr : 0≤r) (hp : 0≤p)
    (he : p*(a^2+b^2)^2<p*(r+1)^4) : |a|≤r := by
  by_contra! bad
  have low : r+1≤|a| := by omega
  have s : (r+1)^4≤(a^2+b^2)^2 := calc
    (r+1)^4 ≤ |a|^4 := by gcongr
    _ = (a^2)^2 := by rw [show 4=2*2 by decide,pow_mul,sq_abs]
    _ ≤ (a^2+b^2)^2 := by nlinarith only [sq_nonneg (a*b),sq_nonneg (b^2)]
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left s hp)) he

theorem gaussian_radius {h : Chart} (valid : h.Valid) (bd : h.Bounds) {s t x y : ℤ}
    (sol : Solution h.p h.P h.Q s t x y) : |s|≤h.R ∧ |t|≤h.R := by
  have z : F h.P h.Q s t^2+G h.P h.Q s t^2=x^4+y^4 := by
    rw [sol.real];rcases sol.imag with e|e <;> rw [e] <;> ring
  have norm := valid.2.2.1
  have eq : (h.p:ℤ)^3*(s^2+t^2)^2=x^4+y^4 := by
    rw [←norm,←z];unfold F G;ring
  have threshold := sol.height.trans_le bd.2.1
  rw [←eq] at threshold
  exact ⟨fourth_bound (a:=s) (b:=t) (p:=(h.p:ℤ)^3) (by positivity) (by positivity) threshold,
    fourth_bound (a:=t) (b:=s) (p:=(h.p:ℤ)^3) (by positivity) (by positivity) (by rw [add_comm (t^2)];exact threshold)⟩

theorem ellipse {h : Chart} (valid : h.Valid) (u v : ℤ) :
    h.weight u v= -(h.A*h.mkS u v+h.C*h.mkT u v) := by
  obtain ⟨_,_,norm,base,det,_⟩ := valid
  have tan := tangent_identity h base det
  have e : h.A*h.s₀+h.C*h.t₀=h.x₀^2 := by unfold Chart.A Chart.C;rw [←base];unfold F;ring
  have tn:=tan.trans norm
  unfold Chart.weight Chart.mkS Chart.mkT
  calc _= -(h.A*h.s₀+h.C*h.t₀)*h.mkQuad u v+2*(h.A*h.a+h.C*h.c)*u*h.mkL u v := by
          rw [e,←tn];unfold Chart.mkQuad Chart.mkL;ring
       _=_ := by ring

theorem weight_bound {h : Chart} (valid : h.Valid) (bd : h.Bounds) {u v : ℤ}
    (pars : Parameters h u v) : h.weight u v≤h.limit := by
  obtain ⟨_,s,t,x,y,k,sol,hk,es,et,_⟩:=pars
  obtain ⟨rs,rt⟩:=gaussian_radius valid bd sol
  have nk : |k|≤(2:ℤ) := by
    have d : (k.natAbs:ℤ)∣(2:ℤ) := Int.natAbs_dvd_self.trans hk
    simpa using Int.le_of_dvd (by decide : 0<(2:ℤ)) d
  rw [ellipse valid,es,et]
  calc -(h.A*(k*s)+h.C*(k*t)) ≤ |h.A*(k*s)+h.C*(k*t)| := neg_le_abs _
       _ ≤ |h.A*(k*s)|+|h.C*(k*t)| := abs_add_le ..
       _ = |h.A| * (|k| * |s|)+|h.C| * (|k| * |t|) := by simp [abs_mul]
       _ ≤ |h.A| * (2*h.R)+|h.C| * (2*h.R) := by gcongr
       _ = h.limit := by unfold Chart.limit;ring

end PrimeQuartic191889

namespace PrimeQuartic191889

def Chart.u (h : Chart) (m n : ℤ) := h.u₁*m+h.u₂*n
def Chart.v (h : Chart) (m n : ℤ) := h.v₁*m+h.v₂*n

private theorem dual (a b c d W m n : ℤ) :
    (a*d-b*c)^2*W*m^2  ≤  (b^2+W*d^2)*((a*m+b*n)^2+W*(c*m+d*n)^2) := by
  nlinarith only [sq_nonneg (b*(a*m+b*n)+W*d*(c*m+d*n))]

private theorem radius_cert {m : ℤ} {U : ℕ} {w q B L : ℤ} (hw : 0 ≤ w) (hq : 0 ≤ q)
    (dualBound : q^2*w*m^2 ≤ B*L) (cert : B*L<(U+1)^2*q^2*w) : |m| ≤ U := by
  by_contra! bad
  have low : (U:ℤ)+1 ≤ |m| := by omega
  have sq : ((U:ℤ)+1)^2 ≤ m^2 := by rw [←sq_abs m];gcongr
  nlinarith only [mul_le_mul_of_nonneg_right sq (mul_nonneg (sq_nonneg q) hw),dualBound,cert]

private theorem dualBounds {h : Chart} (valid : h.Valid) (bd : h.Bounds) {m n : ℤ}
    (pars : Parameters h (h.u m n) (h.v m n)) : |m| ≤ h.U ∧ |n| ≤ h.V := by
  have bound := weight_bound valid bd pars
  have eq : h.weight (h.u m n) (h.v m n)=
      (h.mkL h.u₁ h.v₁*m+h.mkL h.u₂ h.v₂*n)^2+(h.p:ℤ)^3*(h.u₁*m+h.u₂*n)^2 := by
    unfold Chart.weight Chart.u Chart.v Chart.mkL;ring
  have dual₁ := dual (h.mkL h.u₁ h.v₁) (h.mkL h.u₂ h.v₂) h.u₁ h.u₂ ((h.p:ℤ)^3) m n
  have dual₂ := dual (h.mkL h.u₂ h.v₂) (h.mkL h.u₁ h.v₁) h.u₂ h.u₁ ((h.p:ℤ)^3) n m
  have d₁ : h.delta^2*(h.p:ℤ)^3*m^2  ≤  h.weight h.u₂ h.v₂*h.weight (h.u m n) (h.v m n) := by
    rw [eq];exact dual₁
  have d₂ : h.delta^2*(h.p:ℤ)^3*n^2  ≤  h.weight h.u₁ h.v₁*h.weight (h.u m n) (h.v m n) := by
    rw [eq];unfold Chart.delta Chart.weight
    convert dual₂ using 1 <;> ring
  have pos (u v : ℤ) : 0  ≤  h.weight u v := by unfold Chart.weight;positivity
  have simple {x : ℤ} {U : ℕ} {a b : ℤ} (d : h.delta^2*(h.p:ℤ)^3*x^2 ≤ h.weight a b*h.weight (h.u m n) (h.v m n))
      (cert : h.weight a b*h.limit<(U+1)^2*h.delta^2*(h.p:ℤ)^3) : |x| ≤ U := by
    apply radius_cert (B:=h.weight a b) (L:=h.limit) (q:=|h.delta|) (w:=(h.p:ℤ)^3) (by positivity) (abs_nonneg _)
    · simpa only [sq_abs] using d.trans (mul_le_mul_of_nonneg_left bound (pos _ _))
    · simpa only [sq_abs] using cert
  exact ⟨simple d₁ bd.2.2.1,simple d₂ bd.2.2.2⟩

private theorem neg_parameters {h : Chart} {u v : ℤ} (par : Parameters h u v) : Parameters h (-u) (-v) := by
  obtain ⟨cop,s,t,x,y,k,sol,dk,es,et,ex⟩ := par
  refine ⟨cop.neg_neg,s,t,x,y,k,sol,dk,?_,?_,?_⟩
  · rw [←es];unfold Chart.mkS Chart.mkL Chart.mkQuad;ring
  · rw [←et];unfold Chart.mkT Chart.mkL Chart.mkQuad;ring
  · rw [←ex];unfold Chart.mkX Chart.mkL Chart.mkQuad;ring

theorem rectangle {h : Chart} (valid : h.Valid) (bd : h.Bounds) {u v : ℤ} (par : Parameters h u v) :
    ∃ m n : ℤ, |m| ≤ h.U ∧ 0 ≤ n ∧ n ≤ h.V ∧ IsCoprime m n ∧ Parameters h (h.u m n) (h.v m n) := by
  let m:= h.det*(u*h.v₂-v*h.u₂)
  let n:= h.det*(v*h.u₁-u*h.v₁)
  have de:=bd.1
  have eu : h.u m n=u := by dsimp [Chart.u,m,n,Chart.det] at *; linear_combination u*de
  have ev : h.v m n=v := by dsimp [Chart.v,m,n,Chart.det] at *; linear_combination v*de
  have par' : Parameters h (h.u m n) (h.v m n) := by rwa [eu,ev]
  obtain ⟨hm,hn⟩ := dualBounds valid bd par'
  obtain ⟨a,b,ab⟩:=par.primitive
  have cop : IsCoprime m n := by
    refine ⟨a*h.u₁+b*h.v₁,a*h.u₂+b*h.v₂,?_⟩
    rw [←eu,←ev] at ab;unfold Chart.u Chart.v at ab;linear_combination ab
  by_cases np : 0 ≤ n
  · exact ⟨m,n,hm,np,(le_abs_self _).trans hn,cop,par'⟩
  · refine ⟨-m,-n,by simpa using hm,by omega,(neg_le_abs _).trans hn,cop.neg_neg,?_⟩
    have a : h.u (-m) (-n)= -(h.u m n) := by unfold Chart.u;ring
    have b : h.v (-m) (-n)= -(h.v m n) := by unfold Chart.v;ring
    rw [a,b];exact neg_parameters par'
end PrimeQuartic191889

namespace PrimeQuartic191889

def shape (p : ℕ) : ℤ × ℤ :=
  if p == 17 then (-47, 52) else
  if p == 97 then (-908, 297) else
  if p == 113 then (-1001, 664) else
  if p == 193 then (-2681, 36) else
  if p == 257 then (-767, 4048) else
  if p == 337 then (-6183, 208) else
  if p == 433 then (-2431, 8676) else
  if p == 577 then (-1727, 13752) else
  if p == 593 then (-12184, 7751) else
  if p == 641 then (-7436, 14425) else
  if p == 673 then (-2231, 17316) else
  if p == 881 then (-3575, 25904) else
  if p == 929 then (-15433, 23740) else
  if p == 1153 then (-29601, 25624) else
  if p == 1217 then (-42032, 5983) else
  if p == 1297 then (-46548, 3887) else
  if p == 1409 then (-30548, 43175) else
  if p == 1777 then (-68912, 29367) else
  if p == 1873 then (-41679, 69524) else
  if p == 1889 then (-29320, 76687) else
  if p == 2129 then (-520, 98233) else
  if p == 2417 then (-28748, 115297) else
  if p == 2657 then (-111152, 80017) else
  if p == 2753 then (-132964, 56441) else
  if p == 2801 then (-136060, 58849) else
  if p == 2833 then (-34416, 146809) else
  if p == 2897 then (-41668, 150257) else
  if p == 3121 then (-127881, 118520) else
  if p == 3137 then (-175448, 9407) else
  if p == 3329 then (-187175, 43108) else
  if p == 3457 then (-115588, 167193) else
  if p == 3697 then (-212652, 72863) else
  if p == 4001 then (-117551, 224120) else
  if p == 4129 then (-236233, 120780) else
  if p == 4177 then (-109863, 246592) else
  if p == 4289 then (-100888, 262145) else
  if p == 4481 then (-198704, 224705) else
  if p == 4561 then (-43020, 305009) else
  if p == 4817 then (-316807, 106792) else
  if p == 4993 then (-348256, 56511) else
  if p == 5281 then (-86580, 373879) else
  if p == 6353 then (-478816, 164761) else
  if p == 6449 then (-500240, 134057) else
  if p == 6481 then (-492560, 172071) else
  if p == 6673 then (-261009, 478556) else
  if p == 7057 then (-592452, 21167) else
  if p == 7489 then (-250640, 597663) else
  if p == 7537 then (-627372, 185887) else
  if p == 8017 then (-626417, 350532) else
  if p == 8081 then (-108560, 718279) else
  if p == 8737 then (-169092, 798967) else
  if p == 8753 then (-698924, 426751) else
  if p == 9281 then (-429104, 784415) else
  if p == 9649 then (-267760, 909207) else
  if p == 9857 then (-188057, 960388) else
  (0,0)

private def goodRow (p : ℕ) (k : Fin 100) : Prop :=
  let rem := p - k.val^2
  let v := (rem:ℤ)
  let u := (k.val:ℤ)^2
  let c := u*(u-3*v)^2
  let d := v*(3*u-v)^2
  k.val^2 ≤ p → rem.sqrt^2 = rem →
    (c=(shape p).1^2 ∧ d=(shape p).2^2) ∨ (c=(shape p).2^2 ∧ d=(shape p).1^2)

private instance (p : ℕ) (k : Fin 100) : Decidable (goodRow p k) := by
  unfold goodRow
  infer_instance

private theorem row_17 : ∀ k : Fin 100, goodRow 17 k := by decide +kernel
private theorem row_97 : ∀ k : Fin 100, goodRow 97 k := by decide +kernel
private theorem row_113 : ∀ k : Fin 100, goodRow 113 k := by decide +kernel
private theorem row_193 : ∀ k : Fin 100, goodRow 193 k := by decide +kernel
private theorem row_257 : ∀ k : Fin 100, goodRow 257 k := by decide +kernel
private theorem row_337 : ∀ k : Fin 100, goodRow 337 k := by decide +kernel
private theorem row_433 : ∀ k : Fin 100, goodRow 433 k := by decide +kernel
private theorem row_577 : ∀ k : Fin 100, goodRow 577 k := by decide +kernel
private theorem row_593 : ∀ k : Fin 100, goodRow 593 k := by decide +kernel
private theorem row_641 : ∀ k : Fin 100, goodRow 641 k := by decide +kernel
private theorem row_673 : ∀ k : Fin 100, goodRow 673 k := by decide +kernel
private theorem row_881 : ∀ k : Fin 100, goodRow 881 k := by decide +kernel
private theorem row_929 : ∀ k : Fin 100, goodRow 929 k := by decide +kernel
private theorem row_1153 : ∀ k : Fin 100, goodRow 1153 k := by decide +kernel
private theorem row_1217 : ∀ k : Fin 100, goodRow 1217 k := by decide +kernel
private theorem row_1297 : ∀ k : Fin 100, goodRow 1297 k := by decide +kernel
private theorem row_1409 : ∀ k : Fin 100, goodRow 1409 k := by decide +kernel
private theorem row_1777 : ∀ k : Fin 100, goodRow 1777 k := by decide +kernel
private theorem row_1873 : ∀ k : Fin 100, goodRow 1873 k := by decide +kernel
private theorem row_1889 : ∀ k : Fin 100, goodRow 1889 k := by decide +kernel
private theorem row_2129 : ∀ k : Fin 100, goodRow 2129 k := by decide +kernel
private theorem row_2417 : ∀ k : Fin 100, goodRow 2417 k := by decide +kernel
private theorem row_2657 : ∀ k : Fin 100, goodRow 2657 k := by decide +kernel
private theorem row_2753 : ∀ k : Fin 100, goodRow 2753 k := by decide +kernel
private theorem row_2801 : ∀ k : Fin 100, goodRow 2801 k := by decide +kernel
private theorem row_2833 : ∀ k : Fin 100, goodRow 2833 k := by decide +kernel
private theorem row_2897 : ∀ k : Fin 100, goodRow 2897 k := by decide +kernel
private theorem row_3121 : ∀ k : Fin 100, goodRow 3121 k := by decide +kernel
private theorem row_3137 : ∀ k : Fin 100, goodRow 3137 k := by decide +kernel
private theorem row_3329 : ∀ k : Fin 100, goodRow 3329 k := by decide +kernel
private theorem row_3457 : ∀ k : Fin 100, goodRow 3457 k := by decide +kernel
private theorem row_3697 : ∀ k : Fin 100, goodRow 3697 k := by decide +kernel
private theorem row_4001 : ∀ k : Fin 100, goodRow 4001 k := by decide +kernel
private theorem row_4129 : ∀ k : Fin 100, goodRow 4129 k := by decide +kernel
private theorem row_4177 : ∀ k : Fin 100, goodRow 4177 k := by decide +kernel
private theorem row_4289 : ∀ k : Fin 100, goodRow 4289 k := by decide +kernel
private theorem row_4481 : ∀ k : Fin 100, goodRow 4481 k := by decide +kernel
private theorem row_4561 : ∀ k : Fin 100, goodRow 4561 k := by decide +kernel
private theorem row_4817 : ∀ k : Fin 100, goodRow 4817 k := by decide +kernel
private theorem row_4993 : ∀ k : Fin 100, goodRow 4993 k := by decide +kernel
private theorem row_5281 : ∀ k : Fin 100, goodRow 5281 k := by decide +kernel
private theorem row_6353 : ∀ k : Fin 100, goodRow 6353 k := by decide +kernel
private theorem row_6449 : ∀ k : Fin 100, goodRow 6449 k := by decide +kernel
private theorem row_6481 : ∀ k : Fin 100, goodRow 6481 k := by decide +kernel
private theorem row_6673 : ∀ k : Fin 100, goodRow 6673 k := by decide +kernel
private theorem row_7057 : ∀ k : Fin 100, goodRow 7057 k := by decide +kernel
private theorem row_7489 : ∀ k : Fin 100, goodRow 7489 k := by decide +kernel
private theorem row_7537 : ∀ k : Fin 100, goodRow 7537 k := by decide +kernel
private theorem row_8017 : ∀ k : Fin 100, goodRow 8017 k := by decide +kernel
private theorem row_8081 : ∀ k : Fin 100, goodRow 8081 k := by decide +kernel
private theorem row_8737 : ∀ k : Fin 100, goodRow 8737 k := by decide +kernel
private theorem row_8753 : ∀ k : Fin 100, goodRow 8753 k := by decide +kernel
private theorem row_9281 : ∀ k : Fin 100, goodRow 9281 k := by decide +kernel
private theorem row_9649 : ∀ k : Fin 100, goodRow 9649 k := by decide +kernel
private theorem row_9857 : ∀ k : Fin 100, goodRow 9857 k := by decide +kernel

private theorem all_rows {p : ℕ} (hp : p∈moduli) :
    p.Prime ∧ p<10000 ∧ ∀ k : Fin 100, goodRow p k := by
  simp only [moduli,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num1,by decide,row_17⟩
  · exact ⟨by norm_num1,by decide,row_97⟩
  · exact ⟨by norm_num1,by decide,row_113⟩
  · exact ⟨by norm_num1,by decide,row_193⟩
  · exact ⟨by norm_num1,by decide,row_257⟩
  · exact ⟨by norm_num1,by decide,row_337⟩
  · exact ⟨by norm_num1,by decide,row_433⟩
  · exact ⟨by norm_num1,by decide,row_577⟩
  · exact ⟨by norm_num1,by decide,row_593⟩
  · exact ⟨by norm_num1,by decide,row_641⟩
  · exact ⟨by norm_num1,by decide,row_673⟩
  · exact ⟨by norm_num1,by decide,row_881⟩
  · exact ⟨by norm_num1,by decide,row_929⟩
  · exact ⟨by norm_num1,by decide,row_1153⟩
  · exact ⟨by norm_num1,by decide,row_1217⟩
  · exact ⟨by norm_num1,by decide,row_1297⟩
  · exact ⟨by norm_num1,by decide,row_1409⟩
  · exact ⟨by norm_num1,by decide,row_1777⟩
  · exact ⟨by norm_num1,by decide,row_1873⟩
  · exact ⟨by norm_num1,by decide,row_1889⟩
  · exact ⟨by norm_num1,by decide,row_2129⟩
  · exact ⟨by norm_num1,by decide,row_2417⟩
  · exact ⟨by norm_num1,by decide,row_2657⟩
  · exact ⟨by norm_num1,by decide,row_2753⟩
  · exact ⟨by norm_num1,by decide,row_2801⟩
  · exact ⟨by norm_num1,by decide,row_2833⟩
  · exact ⟨by norm_num1,by decide,row_2897⟩
  · exact ⟨by norm_num1,by decide,row_3121⟩
  · exact ⟨by norm_num1,by decide,row_3137⟩
  · exact ⟨by norm_num1,by decide,row_3329⟩
  · exact ⟨by norm_num1,by decide,row_3457⟩
  · exact ⟨by norm_num1,by decide,row_3697⟩
  · exact ⟨by norm_num1,by decide,row_4001⟩
  · exact ⟨by norm_num1,by decide,row_4129⟩
  · exact ⟨by norm_num1,by decide,row_4177⟩
  · exact ⟨by norm_num1,by decide,row_4289⟩
  · exact ⟨by norm_num1,by decide,row_4481⟩
  · exact ⟨by norm_num1,by decide,row_4561⟩
  · exact ⟨by norm_num1,by decide,row_4817⟩
  · exact ⟨by norm_num1,by decide,row_4993⟩
  · exact ⟨by norm_num1,by decide,row_5281⟩
  · exact ⟨by norm_num1,by decide,row_6353⟩
  · exact ⟨by norm_num1,by decide,row_6449⟩
  · exact ⟨by norm_num1,by decide,row_6481⟩
  · exact ⟨by norm_num1,by decide,row_6673⟩
  · exact ⟨by norm_num1,by decide,row_7057⟩
  · exact ⟨by norm_num1,by decide,row_7489⟩
  · exact ⟨by norm_num1,by decide,row_7537⟩
  · exact ⟨by norm_num1,by decide,row_8017⟩
  · exact ⟨by norm_num1,by decide,row_8081⟩
  · exact ⟨by norm_num1,by decide,row_8737⟩
  · exact ⟨by norm_num1,by decide,row_8753⟩
  · exact ⟨by norm_num1,by decide,row_9281⟩
  · exact ⟨by norm_num1,by decide,row_9649⟩
  · exact ⟨by norm_num1,by decide,row_9857⟩

theorem shape_of_cube {p : ℕ} (hp : p∈moduli) {B : GaussianInt} (hB : B.norm=(p:ℤ)) :
    (((B^3).re^2 = (shape p).1^2 ∧ (B^3).im^2 = (shape p).2^2) ∨
      ((B^3).re^2 = (shape p).2^2 ∧ (B^3).im^2 = (shape p).1^2)) := by
  obtain ⟨_,hsmall,htable⟩ := all_rows hp
  have hnorm : B.re^2+B.im^2=(p:ℤ) := by simpa [Zsqrtd.norm,pow_two] using hB
  have hre : (B.re.natAbs:ℤ)^2=B.re^2 := by simp
  have him : (B.im.natAbs:ℤ)^2=B.im^2 := by simp
  have hnat : B.re.natAbs^2+B.im.natAbs^2=p := by exact_mod_cast (show (B.re.natAbs:ℤ)^2 + (B.im.natAbs:ℤ)^2 = (p:ℤ) by rw [hre,him,hnorm])
  have hk : B.re.natAbs<100 := by nlinarith
  let k : Fin 100 := ⟨B.re.natAbs,hk⟩
  have hv : p-k.val^2=B.im.natAbs^2 := by dsimp [k];omega
  have hh := htable k
  unfold goodRow at hh
  dsimp only at hh
  have hh := hh (by dsimp [k];omega) (by rw [hv,Nat.sqrt_eq'])
  have hr3 : (B^3).re^2 = B.re^2*(B.re^2-3*B.im^2)^2 := by
    simp [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul]
    ring
  have hi3 : (B^3).im^2 = B.im^2*(3*B.re^2-B.im^2)^2 := by
    simp [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul]
    ring
  rw [hr3,hi3]
  rw [hv] at hh
  simpa [k,hre,him] using hh

private theorem transport {p : ℕ} (P Q c d s t x y : ℤ)
    (hcube : (c^2=P^2 ∧ d^2=Q^2) ∨ (c^2=Q^2 ∧ d^2=P^2))
    (hf : F c d s t=x^2) (hg : G c d s t=y^2)
    (hprim : IsCoprime s t) (hc : x.natAbs.Coprime y.natAbs)
    (hpx : ¬(p:ℤ)∣x) (hpy : ¬(p:ℤ)∣y) (hnx : x≠0) (hny : y≠0)
    (height : x^4+y^4<capNorm) : ∃ a b m n, Solution p P Q a b m n := by
  simp only [sq_eq_sq_iff_eq_or_eq_neg] at hcube
  rcases hcube with ⟨(h₁|h₁),(h₂|h₂)⟩ | ⟨(h₁|h₁),(h₂|h₂)⟩
  all_goals subst c; subst d
  · refine ⟨s,t, x,y, ⟨?_, ?_, hprim, hc, hpx, hnx, hny, height⟩⟩
    · unfold F G at *; linear_combination hf
    · left; unfold F G at *; linear_combination hg
  · refine ⟨s,(-t), x,y, ⟨?_, ?_, hprim.neg_right, hc, hpx, hnx, hny, height⟩⟩
    · unfold F G at *; linear_combination hf
    · right; unfold F G at *; linear_combination -hg
  · refine ⟨t,s, x,y, ⟨?_, ?_, hprim.symm, hc, hpx, hnx, hny, height⟩⟩
    · unfold F G at *; linear_combination hf
    · right; unfold F G at *; linear_combination -hg
  · refine ⟨t,(-s), x,y, ⟨?_, ?_, hprim.symm.neg_right, hc, hpx, hnx, hny, height⟩⟩
    · unfold F G at *; linear_combination hf
    · left; unfold F G at *; linear_combination hg
  · refine ⟨s,(-t), y,x, ⟨?_, ?_, hprim.neg_right, hc.symm, hpy, hny, hnx, (by rwa [add_comm])⟩⟩
    · unfold F G at *; linear_combination hg
    · left; unfold F G at *; linear_combination hf
  · refine ⟨t,(-s), y,x, ⟨?_, ?_, hprim.symm.neg_right, hc.symm, hpy, hny, hnx, (by rwa [add_comm])⟩⟩
    · unfold F G at *; linear_combination hg
    · right; unfold F G at *; linear_combination -hf
  · refine ⟨s,t, y,x, ⟨?_, ?_, hprim, hc.symm, hpy, hny, hnx, (by rwa [add_comm])⟩⟩
    · unfold F G at *; linear_combination hg
    · right; unfold F G at *; linear_combination -hf
  · refine ⟨t,s, y,x, ⟨?_, ?_, hprim.symm, hc.symm, hpy, hny, hnx, (by rwa [add_comm])⟩⟩
    · unfold F G at *; linear_combination hg
    · left; unfold F G at *; linear_combination hf
end PrimeQuartic191889

namespace PrimeQuartic191889

private theorem both_units {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (hc : x.natAbs.Coprime y.natAbs) (hd : (p:ℤ)∣x^4+y^4) :
    (¬(p:ℤ)∣x) ∧ (¬(p:ℤ)∣y) := by
  let : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  push_cast at h
  obtain ⟨u,v,e⟩ := Int.isCoprime_iff_nat_coprime.mpr hc
  have e' := congrArg (fun k : ℤ => (k:ZMod p)) e
  push_cast at e'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro hx
    have hy : (y:ZMod p)=0 := by simpa [hx] using h
    simp [hx,hy] at e'
  · intro hy
    have hx : (x:ZMod p)=0 := by simpa [hy] using h
    simp [hx,hy] at e'

theorem solution_of_gaussian {p : ℕ} (hp : p∈moduli) (B W : GaussianInt)
    (hB : B.norm=(p:ℤ)) :
    let a := B^3*W^2
    0<a.re → a.re≤a.im → IsSquare a.re → IsSquare a.im → a.re.natAbs.Coprime a.im.natAbs →
    a.norm<capNorm → ∃ s t x y, Solution p (shape p).1 (shape p).2 s t x y := by
  let a := B^3*W^2
  change 0<a.re → a.re≤a.im → IsSquare a.re → IsSquare a.im → a.re.natAbs.Coprime a.im.natAbs →
    a.norm<capNorm → _
  rintro ha hord ⟨x,hx⟩ ⟨y,hy⟩ hcop hnorm
  have hxy : a.norm=x^4+y^4 := by
    rw [show a.norm=a.re^2+a.im^2 by simp [Zsqrtd.norm,pow_two],hx,hy]
    ring
  have hnormfac : a.norm=(p:ℤ)^3*W.norm^2 := by
    change Zsqrtd.normMonoidHom (B^3*W^2)=_
    rw [map_mul,map_pow,map_pow]
    change B.norm^3*W.norm^2=_
    rw [hB]
  have hd : (p:ℤ)∣x^4+y^4 := by rw [← hxy,hnormfac];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3≠0)) _
  have hc : x.natAbs.Coprime y.natAbs := by
    rw [hx,hy,Int.natAbs_mul,Int.natAbs_mul] at hcop
    exact (hcop.of_dvd_left (dvd_mul_right ..)).of_dvd_right (dvd_mul_right ..)
  obtain ⟨hpx,hpy⟩ := both_units (all_rows hp).1 hc hd
  have hypos := ha.trans_le hord
  have hnx : x≠0 := by rintro rfl; simp [hx] at ha
  have hny : y≠0 := by rintro rfl; simp [hy] at hypos
  let c := (B^3).re
  let d := (B^3).im
  have er : a.re = F c d W.re W.im := by
    change (B^3 * W^2).re=_
    simp only [pow_two,Zsqrtd.re_mul,Zsqrtd.im_mul,F,c,d]
    ring
  have ei : a.im = G c d W.re W.im := by
    change (B^3 * W^2).im=_
    simp only [pow_two,Zsqrtd.re_mul,Zsqrtd.im_mul,G,c,d]
    ring
  have hprim : IsCoprime W.re W.im := by
    obtain ⟨u,v,h⟩ := Int.isCoprime_iff_nat_coprime.mpr hcop
    rw [er,ei] at h
    unfold F G at h
    refine ⟨u*(c*W.re-2*d*W.im)+v*(d*W.re+2*c*W.im),u*(-c*W.im)+v*(-d*W.im),?_⟩
    linear_combination h
  apply transport _ _ c d W.re W.im x y (shape_of_cube hp hB) _ _ hprim hc hpx hpy hnx hny (hxy ▸ hnorm)
  · rw [← er,hx,pow_two]
  · rw [← ei,hy,pow_two]

end PrimeQuartic191889


namespace Gaussian191889

/-- Set the listed bits, so a successful Boolean test is visible in the mask. -/
def lowMask (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => (lowMask f n) ||| (if f n then 2^n else 0)

theorem lowMask_spec (f : ℕ → Bool) {i n : ℕ} (hi : i < n) (hf : f i=true) :
    (lowMask f n).testBit i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lowMask,Nat.testBit_lor,Bool.or_eq_true]
    by_cases h : i=n
    · subst i; right; simp [hf]
    · left; exact ih (by omega)

/-- Repeat a binary word of width p exactly 2^e times by doubling. -/
def tile (p bits : ℕ) : ℕ → ℕ
  | 0 => bits
  | e+1 =>
    let lo := tile p bits e
    lo ||| (lo <<< (p*2^e))

theorem tile_spec (p bits e i : ℕ) (h : i<p*2^e)
    (hb : bits.testBit (i%p)=true) : (tile p bits e).testBit i=true := by
  induction e generalizing i with
  | zero => simp only [pow_zero,mul_one] at h; simpa [tile,Nat.mod_eq_of_lt h] using hb
  | succ e ih =>
    rw [tile,Nat.testBit_lor,Bool.or_eq_true]
    by_cases hi : i < p*2^e
    · left; exact ih i hi hb
    · right
      have hbound : i<2*(p*2^e) := by simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using h
      have hmod : (i-p*2^e)%p=i%p := by
        have hh : i=(i-p*2^e)+p*2^e := by omega
        conv_rhs => rw [hh]
        simp
      simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨by omega,ih _ (by omega) (hmod ▸ hb)⟩

/-- A window cut from a periodic mask; the width bounds the repeated bits. -/
def periodic (width p bits : ℕ) : ℕ :=
  tile p bits ((width/p).log2+1) &&& (2^width-1)

theorem periodic_spec (width p bits i : ℕ) (hp : 0<p) (hi : i<width)
    (hb : bits.testBit (i%p)=true) : (periodic width p bits).testBit i=true := by
  rw [periodic,Nat.testBit_land,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨tile_spec _ _ _ _ ?_ hb,hi⟩
  have hlog : width/p < 2^((width/p).log2+1) := Nat.lt_log2_self
  exact hi.trans_le (by
    have h := (Nat.div_lt_iff_lt_mul hp).mp hlog
    simpa only [mul_comm p] using h.le)

end Gaussian191889

namespace Gaussian191889
def squareBits (p : ℕ) : ℕ :=
  (List.range p).foldl (fun b t => b ||| 2^(t*t%p)) 0


structure MaskTable where
  p : ℕ
  values : Array ℕ


def foldTables (v acc : ℕ) : List MaskTable → ℕ
  | [] => acc
  | t::ts =>
    if acc=0 then 0 else foldTables v (acc &&& t.values[v%t.p]?.getD 0) ts


theorem squareBits_fold (p target acc : ℕ) (ts : List ℕ)
    (h : acc.testBit target=true ∨ ∃ t∈ts, t*t%p=target) :
    (ts.foldl (fun b t => b ||| 2^(t*t%p)) acc).testBit target=true := by
  induction ts generalizing acc with
  | nil => simpa using h
  | cons a ts ih =>
    apply ih (acc ||| 2^(a*a%p))
    rw [Nat.testBit_lor,Bool.or_eq_true]
    rcases h with h|⟨t,ht,et⟩
    · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.mp ht with rfl|hm
      · exact Or.inl (Or.inr (by simp [et]))
      · exact Or.inr ⟨t,hm,et⟩

theorem squareBits_spec {p t : ℕ} (ht : t<p) :
    (squareBits p).testBit (t*t%p)=true :=
  squareBits_fold _ _ _ _ (Or.inr ⟨t,List.mem_range.mpr ht,rfl⟩)


def exceptionBits (v : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (j,i)::xs => (if v=j then 2^i else 0) ||| exceptionBits v xs

theorem exception_mem {v i : ℕ} (xs : List (ℕ × ℕ))
    (h : (exceptionBits v xs).testBit i=true) : (v,i)∈xs := by
  induction xs with
  | nil => simp [exceptionBits] at h
  | cons a as ih =>
    obtain ⟨w,j⟩ := a
    rw [exceptionBits,Nat.testBit_lor,Bool.or_eq_true] at h
    rcases h with h|h
    · by_cases he : v=w
      · subst w; simp [Nat.testBit_two_pow] at h; simp [h]
      · simp [he] at h
    · exact List.mem_cons_of_mem _ (ih h)


end Gaussian191889
namespace Gaussian191889
private theorem tile_lt (p bits : ℕ) (h : bits<2^p) (e : ℕ) :
    tile p bits e < 2^(p*2^e) := by
  induction e with
  | zero => simpa [tile] using h
  | succ e ih =>
    rw [tile,show p*2^(e+1)=p*2^e+p*2^e by ring,pow_add]
    let B := 2^(p*2^e)
    let m := tile p bits e
    change m ||| (m <<< (p*2^e)) < B*B
    rw [Nat.or_comm,←Nat.shiftLeft_add_eq_or_of_lt ih m,Nat.shiftLeft_eq]
    change m*B+m<B*B
    have ml : m+1≤B := ih
    calc m*B+m < m*B+B := by omega
         _ = (m+1)*B := by ring
         _ ≤ B*B := Nat.mul_le_mul_right _ ml

theorem tile_as_mul (p bits : ℕ) (hp : 0<p) (hb : bits<2^p) (e : ℕ) :
    tile p bits e = bits*tile p 1 e := by
  induction e with
  | zero => simp [tile]
  | succ e ih =>
    simp only [tile]
    rw [Nat.or_comm (tile p bits e),←Nat.shiftLeft_add_eq_or_of_lt (tile_lt p bits hb e)]
    rw [Nat.or_comm (tile p 1 e),←Nat.shiftLeft_add_eq_or_of_lt (tile_lt p 1 (Nat.one_lt_two_pow (by omega)) e)]
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,ih];ring


abbrev Raw := ℕ × ℕ


def baseRow (m : Raw) (v : ℕ) : ℕ :=
  (m.2 >>> (m.1*(v%m.1))) &&& ((1 <<< m.1)-1)


structure Stripe where
  word : Raw
  factor : ℕ


def applyStripes (v acc : ℕ) : List Stripe → ℕ
  | [] => acc
  | t::ts =>
    if acc=0 then 0 else
      applyStripes v (acc &&& (baseRow t.word v*t.factor)) ts


def packRows (q : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | v+1 => (packRows q f v) ||| ((lowMask (fun i=>f i v) q) <<< (q*v))

theorem packRows_spec (q : ℕ) (f : ℕ → ℕ → Bool) {i v n : ℕ}
    (hi : i<q) (hv : v<n) (hf : f i v=true) :
    (packRows q f n).testBit (q*v+i)=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [packRows,Nat.testBit_lor,Bool.or_eq_true]
    by_cases e : v=n
    · subst v
      right
      simpa [Nat.testBit_shiftLeft] using lowMask_spec (fun j=>f j n) hi hf
    · exact Or.inl (ih (by omega))


end Gaussian191889

namespace PrimeQuartic191889

open Gaussian191889

structure QuarticBox where
  A : ℤ
  B : ℤ
  C : ℤ
  D : ℤ
  E : ℤ
  U : ℕ
  V : ℕ
deriving Repr

def QuarticBox.eval (b : QuarticBox) (m n : ℤ) : ℤ :=
  b.A*m^4+b.B*m^3*n+b.C*m^2*n^2+b.D*m*n^3+b.E*n^4

def QuarticBox.signed (b : QuarticBox) (neg : Bool) (m n : ℤ) : ℤ :=
  if neg then -b.eval m n else b.eval m n

lemma QuarticBox.signed_modEq (b : QuarticBox) (neg : Bool) {m n u v p : ℤ}
    (hm : m ≡ u [ZMOD p]) (hn : n ≡ v [ZMOD p]) :
    b.signed neg m n ≡ b.signed neg u v [ZMOD p] := by
  have h : b.eval m n ≡ b.eval u v [ZMOD p] :=
    (((((hm.pow 4).mul_left b.A).add (((hm.pow 3).mul_left b.B).mul hn)).add
      (((hm.pow 2).mul_left b.C).mul (hn.pow 2))).add ((hm.mul_left b.D).mul (hn.pow 3))).add
        ((hn.pow 4).mul_left b.E)
  cases neg <;> simp only [signed, Bool.false_eq_true, if_false, if_true]
  · exact h
  · exact h.neg

def quarticBit (b : QuarticBox) (neg : Bool) (p sq i v : ℕ) : Bool :=
  let m := (i:ℤ)-b.U
  (m % (p:ℤ) != 0 || v%p != 0) &&
    sq.testBit ((b.signed neg m v % (p:ℤ)).toNat)

lemma quarticBit_spec (b : QuarticBox) (neg : Bool) {p i v : ℕ} (hp : 1 < p)
    (hc : IsCoprime ((i:ℤ)-b.U) (v:ℤ)) {z : ℤ}
    (hz : b.signed neg ((i:ℤ)-b.U) v = z^2) :
    quarticBit b neg p (squareBits p) (i%p) (v%p) = true := by
  have hpos : 0 < (p:ℤ) := by exact_mod_cast (show 0<p by omega)
  have hi := (Int.natCast_modEq_iff.mpr (Nat.mod_modEq i p)).sub (Int.ModEq.refl (b.U:ℤ))
  have hv := Int.natCast_modEq_iff.mpr (Nat.mod_modEq v p)
  have eval := b.signed_modEq neg hi hv
  rw [hz] at eval
  let t := (z%(p:ℤ)).toNat
  have ht : (t:ℤ) ≡ z [ZMOD (p:ℤ)] := by
    simpa [t,Int.emod_nonneg z hpos.ne'] using Int.mod_modEq z (p:ℤ)
  have eq := eval.trans (ht.pow 2).symm
  have hit : ((b.signed neg ((i%p:ℕ)- (b.U:ℤ)) (v%p:ℕ)) % (p:ℤ)).toNat = t*t%p := by
    have hh : b.signed neg ((i%p:ℕ)-(b.U:ℤ)) (v%p:ℕ) % (p:ℤ) =
        (((t*t%p:ℕ):ℤ)) := by push_cast; simpa [Int.ModEq,pow_two] using eq
    rw [hh,Int.toNat_natCast]
  have ht' : t < p := by
    have := Int.emod_lt_of_pos z hpos; dsimp [t]; omega
  unfold quarticBit
  rw [Bool.and_eq_true,Bool.or_eq_true,hit]
  refine ⟨?_,squareBits_spec ht'⟩
  by_contra! he
  simp at he
  rcases he with ⟨hx,hy⟩
  have hx' : (p:ℤ) ∣ (i:ℤ)-b.U := Int.modEq_zero_iff_dvd.mp (hi.symm.trans (by simpa [Int.ModEq] using hx))
  have hy' : (p:ℤ) ∣ (v:ℤ) := by exact_mod_cast (Nat.dvd_of_mod_eq_zero hy)
  have hunit := hc.isUnit_of_dvd' hx' hy'
  have := Int.isUnit_iff.mp hunit
  omega


end PrimeQuartic191889

namespace PrimeQuartic191889
open Gaussian191889

/-- An explicit binary search tree of exceptional rows. A malformed tree can
lose proposed exceptions, but it can never report one that was not listed. -/
inductive ExceptRows where
  | empty
  | node (row : ℕ) (indices : List ℕ) (left right : ExceptRows)

def ExceptRows.flat : ExceptRows → List (ℕ×ℕ)
  | .empty => []
  | .node v js l r => l.flat ++ js.map (v,·) ++ r.flat

def ExceptRows.find (v : ℕ) : ExceptRows → List ℕ
  | .empty => []
  | .node j js l r => if v < j then l.find v else if j < v then r.find v else js

theorem ExceptRows.find_mem {v i : ℕ} {ex : ExceptRows} (hi : i ∈ ex.find v) :
    (v,i) ∈ ex.flat := by
  induction ex with
  | empty => simp [find] at hi
  | node j js l r il ir =>
    simp only [find] at hi
    simp only [flat,List.mem_append]
    split at hi
    · exact Or.inl (Or.inl (il hi))
    · split at hi
      · exact Or.inr (ir hi)
      · have h : v=j := by omega
        subst j; exact Or.inl (Or.inr (List.mem_map.mpr ⟨i,hi,rfl⟩))

def packed (b : QuarticBox) (neg : Bool) (p : ℕ) : Gaussian191889.Raw :=
  let sq := squareBits p
  (p, packRows p (quarticBit b neg p sq) p)

private theorem periodic_stripe_sound (b : QuarticBox) (neg : Bool) {i v p : ℕ}
    (hp : 1<p) (hi : i<2*b.U+1) (hc : IsCoprime ((i:ℤ)-b.U) (v:ℤ)) {z : ℤ}
    (hz : b.signed neg ((i:ℤ)-b.U) v = z^2) :
    (baseRow (packed b neg p) v*tile p 1 (((2*b.U+1)/p).log2+1)).testBit i = true := by
  have loc := quarticBit_spec b neg hp hc hz
  have pb := packRows_spec p _ (Nat.mod_lt i (by omega : 0<p))
    (Nat.mod_lt v (by omega : 0<p)) loc
  have bas : (baseRow (packed b neg p) v).testBit (i%p) = true := by
    simpa [baseRow,packed,Nat.testBit_shiftRight,Nat.shiftLeft_eq,Nat.mod_lt i (by omega : 0<p)] using pb
  have lt : baseRow (packed b neg p) v < 2^p := by
    unfold baseRow
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by dsimp [packed]; positivity)
  rw [← tile_as_mul _ _ (by omega : 0<p) lt]
  apply tile_spec _ _ _ _ _ bas
  have hl : (2*b.U+1)/p < 2^(((2*b.U+1)/p).log2+1) := Nat.lt_log2_self
  have hh := (Nat.div_lt_iff_lt_mul (by omega : 0<p)).mp hl
  exact hi.trans_le (by simpa only [mul_comm p] using hh.le)

def stripes (b : QuarticBox) (neg : Bool) (ps : List ℕ) : List Stripe := ps.map fun p =>
  ⟨packed b neg p,tile p 1 (((2*b.U+1)/p).log2+1)⟩

theorem stripes_valid (b : QuarticBox) (neg : Bool) {ps : List ℕ} {i v : ℕ}
    (hp : ∀ p∈ps, 1<p) (hi : i < 2*b.U+1)
    (hc : IsCoprime ((i:ℤ)-b.U) (v:ℤ)) {z : ℤ}
    (hz : b.signed neg ((i:ℤ)-b.U) v = z^2) (acc : ℕ) (ha : acc.testBit i = true) :
    (applyStripes v acc (stripes b neg ps)).testBit i = true := by
  induction ps generalizing acc with
  | nil => exact ha
  | cons p ps ih =>
    have hn : acc ≠ 0 := by rintro rfl; simp at ha
    simp only [stripes,List.map_cons,applyStripes,if_neg hn]
    apply ih (fun a h => hp a (by simp [h])) _
    rw [Nat.testBit_land,Bool.and_eq_true]
    exact ⟨ha,periodic_stripe_sound b neg (hp p (by simp)) hi hc hz⟩

def sieveRange (b : QuarticBox) (ps : List ℕ) (ex : ExceptRows) (start len : ℕ) : Bool :=
  let pos := stripes b false ps
  let neg := stripes b true ps
  let full := (1 <<< (2*b.U+1))-1
  (List.range len).all fun j =>
    let v := start+j
    let w := applyStripes v full pos ||| applyStripes v full neg
    if w=0 then true else
      let allow := exceptionBits v ((ex.find v).map (v,·))
      w == (w &&& allow)

theorem sieveRange_sound {b : QuarticBox} {ps : List ℕ} {ex : ExceptRows}
    {start len : ℕ} {m n : ℤ}
    (hp : ∀ p∈ps, 1<p) (hm : |m| ≤ (b.U:ℤ)) (hn : 0 ≤ n)
    (hlo : start ≤ n.toNat) (hhi : n.toNat < start+len)
    (hc : IsCoprime m n) (hs : ∃ z : ℤ, b.eval m n=z^2 ∨ b.eval m n= -(z^2))
    (cert : sieveRange b ps ex start len = true) :
    (n.toNat,(m+(b.U:ℤ)).toNat) ∈ ex.flat := by
  let v := n.toNat
  let i := (m+(b.U:ℤ)).toNat
  let full := (1 <<< (2*b.U+1))-1
  let w := applyStripes v full (stripes b false ps) ||| applyStripes v full (stripes b true ps)
  have hmi := abs_le.mp hm
  have idm : (i:ℤ)-b.U=m := by dsimp [i]; omega
  have idv : (v:ℤ)=n := by dsimp [v]; omega
  have hh : i < 2*b.U+1 := by dsimp [i]; omega
  have hbit : w.testBit i=true := by
    rw [show w= _ ||| _ from rfl,Nat.testBit_lor,Bool.or_eq_true]
    obtain ⟨z,hz|hz⟩ := hs
    · left; apply stripes_valid b false hp hh (by simpa [idm,idv] using hc) (z:=z) _ _ (by simp [full,Nat.shiftLeft_eq,hh])
      simpa [QuarticBox.signed,idm,idv] using hz
    · right; apply stripes_valid b true hp hh (by simpa [idm,idv] using hc) (z:=z) _ _ (by simp [full,Nat.shiftLeft_eq,hh])
      simp [QuarticBox.signed,idm,idv,hz]
  simp only [sieveRange,List.all_eq_true] at cert
  have row := cert (v-start) (List.mem_range.mpr (by dsimp [v]; omega))
  rw [show start+(v-start)=v by dsimp [v]; omega] at row
  change (if w=0 then true else w == (w &&& _)) = true at row
  have non : w≠0 := by rintro ee; simp [ee] at hbit
  rw [if_neg non,beq_iff_eq] at row
  have e := congrArg (fun a : ℕ => a.testBit i) row
  simp only [Nat.testBit_land,hbit,Bool.true_and] at e
  obtain ⟨j, hj,eq⟩ := List.mem_map.mp (exception_mem _ e.symm)
  have hji : j=i := congrArg Prod.snd eq
  subst j; exact ExceptRows.find_mem hj

end PrimeQuartic191889



namespace PrimeQuartic191889
open Gaussian191889

/-- Search a fixed-width binary expansion by halving the interval. -/
def fastPeak : ℕ → ℕ → ℕ
  | 0, _ => 0
  | depth+1,w =>
      let half := 1 <<< depth
      let hi := w >>> half
      if hi = 0 then fastPeak depth w else half + fastPeak depth hi

/-- Inspect only the set bits of the surviving mask. A zero fuel value is
accepted only for an empty mask. -/
def visitSparseAt (depth : ℕ) (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, w => w == 0
  | fuel+1, w => if w=0 then true else
      let k := fastPeak depth w
      test k && visitSparseAt depth test fuel (w ^^^ (1 <<< k))

theorem visitSparseAt_sound {depth : ℕ} {test : ℕ → Bool} {fuel w i : ℕ}
    (hi : w.testBit i = true) (h : visitSparseAt depth test fuel w = true) : test i = true := by
  induction fuel generalizing w with
  | zero => simp [visitSparseAt] at h; simp [h] at hi
  | succ fuel ih =>
    have hn : w ≠ 0 := by rintro rfl; simp at hi
    simp only [visitSparseAt,if_neg hn,Bool.and_eq_true] at h
    by_cases e : i=fastPeak depth w
    · simpa [e] using h.1
    · apply ih (w:=w ^^^ (1 <<< fastPeak depth w)) _ h.2
      simp [Nat.testBit_xor, Nat.shiftLeft_eq, hi, Ne.symm e]

def trueQuartic (b : QuarticBox) (v i : ℕ) : Bool :=
  let m := (i:ℤ)-b.U
  (Int.gcd m v == 1) &&
    let z := (b.eval m v).natAbs
    z.sqrt*z.sqrt == z

theorem trueQuartic_of (b : QuarticBox) {v i : ℕ} (hc : IsCoprime ((i:ℤ)-b.U) (v:ℤ))
    (hs : ∃ z : ℤ, b.eval ((i:ℤ)-b.U) v=z^2 ∨ b.eval ((i:ℤ)-b.U) v= -(z^2)) :
    trueQuartic b v i = true := by
  obtain ⟨z,hz|hz⟩ := hs <;>
    simp [trueQuartic,Int.isCoprime_iff_gcd_eq_one.mp hc,hz,pow_two,Int.natAbs_mul,Nat.sqrt_eq]

def sparseRange (b : QuarticBox) (ps : List ℕ) (ex : ExceptRows) (start len : ℕ) : Bool :=
  let pos := stripes b false ps
  let neg := stripes b true ps
  let full := (1 <<< (2*b.U+1))-1
  (List.range len).all fun j =>
    let v := start+j
    let w := applyStripes v full pos ||| applyStripes v full neg
    if w=0 then true else
      let allowed := exceptionBits v ((ex.find v).map (v,·))
      visitSparseAt ((2*b.U+1).log2+1) (fun i => allowed.testBit i || !trueQuartic b v i) (2*b.U+1) w

theorem sparseRange_sound {b : QuarticBox} {ps : List ℕ} {ex : ExceptRows}
    {start len : ℕ} {m n : ℤ}
    (hp : ∀ p∈ps, 1<p) (hm : |m| ≤ (b.U:ℤ)) (hn : 0 ≤ n)
    (hlo : start ≤ n.toNat) (hhi : n.toNat < start+len)
    (hc : IsCoprime m n) (hs : ∃ z : ℤ, b.eval m n=z^2 ∨ b.eval m n= -(z^2))
    (cert : sparseRange b ps ex start len = true) :
    (n.toNat,(m+(b.U:ℤ)).toNat) ∈ ex.flat := by
  let v := n.toNat
  let i := (m+(b.U:ℤ)).toNat
  let full := (1 <<< (2*b.U+1))-1
  let w := applyStripes v full (stripes b false ps) ||| applyStripes v full (stripes b true ps)
  have hmi := abs_le.mp hm
  have idm : (i:ℤ)-b.U=m := by dsimp [i]; omega
  have idv : (v:ℤ)=n := by dsimp [v]; omega
  have hh : i < 2*b.U+1 := by dsimp [i]; omega
  have cg : IsCoprime ((i:ℤ)-b.U) (v:ℤ) := by simpa [idm,idv] using hc
  have sg : ∃ z : ℤ, b.eval ((i:ℤ)-b.U) v=z^2 ∨ b.eval ((i:ℤ)-b.U) v= -(z^2) := by simpa [idm,idv] using hs
  have hg := trueQuartic_of b cg sg
  have hbit : w.testBit i=true := by
    rw [show w= _ ||| _ from rfl,Nat.testBit_lor,Bool.or_eq_true]
    obtain ⟨z,hz|hz⟩ := sg
    · left; apply stripes_valid b false hp hh cg (z:=z) _ _ (by simp [full,Nat.shiftLeft_eq,hh]); simpa [QuarticBox.signed] using hz
    · right; apply stripes_valid b true hp hh cg (z:=z) _ _ (by simp [full,Nat.shiftLeft_eq,hh]); simp [QuarticBox.signed,hz]
  simp only [sparseRange,List.all_eq_true] at cert
  have row := cert (v-start) (List.mem_range.mpr (by dsimp [v]; omega))
  rw [show start+(v-start)=v by dsimp [v]; omega] at row
  change (if w=0 then true else visitSparseAt _ _ (2*b.U+1) w) = true at row
  have non : w≠0 := by rintro ee; simp [ee] at hbit
  rw [if_neg non] at row
  have point := visitSparseAt_sound hbit row
  simp only [hg,Bool.not_true,Bool.or_false] at point
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp (exception_mem _ point)
  have hji : j=i := congrArg Prod.snd eq
  subst j; exact ExceptRows.find_mem hj

end PrimeQuartic191889


namespace PrimeQuartic191889

structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ

def Quad.eval (q : Quad) (m n : ℤ) := q.a*m^2+q.b*m*n+q.c*n^2

def component (q r : Quad) (P Q : ℤ) (U V : ℕ) : QuarticBox :=
  ⟨Q*(q.a^2-r.a^2)+2*P*q.a*r.a,
   2*Q*(q.a*q.b-r.a*r.b)+2*P*(q.a*r.b+q.b*r.a),
   Q*(q.b^2+2*q.a*q.c-r.b^2-2*r.a*r.c)+2*P*(q.a*r.c+q.b*r.b+q.c*r.a),
   2*Q*(q.b*q.c-r.b*r.c)+2*P*(q.b*r.c+q.c*r.b),
   Q*(q.c^2-r.c^2)+2*P*q.c*r.c,U,V⟩

theorem component_eval (q r : Quad) (P Q m n : ℤ) (U V : ℕ) :
    (component q r P Q U V).eval m n=G P Q (q.eval m n) (r.eval m n) := by
  unfold component QuarticBox.eval Quad.eval G;ring

def coordForm (s a f u₁ u₂ v₁ v₂ l₁ l₂ : ℤ) : Quad :=
  ⟨s*(f*u₁^2-v₁^2)-2*a*u₁*l₁,
   2*s*(f*u₁*u₂-v₁*v₂)-2*a*(u₁*l₂+u₂*l₁),
   s*(f*u₂^2-v₂^2)-2*a*u₂*l₂⟩

theorem coordForm_eval (s a f u₁ u₂ v₁ v₂ l₁ l₂ m n : ℤ) :
    (coordForm s a f u₁ u₂ v₁ v₂ l₁ l₂).eval m n=
    s*(f*(u₁*m+u₂*n)^2-(v₁*m+v₂*n)^2)-2*a*(u₁*m+u₂*n)*(l₁*m+l₂*n) := by
  unfold coordForm Quad.eval;ring

def Chart.formOf (h : Chart) (s a : ℤ) :=
  coordForm s a (F h.P h.Q h.a h.c) h.u₁ h.u₂ h.v₁ h.v₂ (h.mkL h.u₁ h.v₁) (h.mkL h.u₂ h.v₂)

def Chart.asBox (h : Chart) : QuarticBox := component (h.formOf h.s₀ h.a) (h.formOf h.t₀ h.c) h.P h.Q h.U h.V

theorem asBox_eval (h : Chart) (m n : ℤ) : (h.asBox).eval m n=
    G h.P h.Q (h.mkS (h.u m n) (h.v m n)) (h.mkT (h.u m n) (h.v m n)) := by
  unfold Chart.asBox;rw [component_eval]
  unfold Chart.formOf;rw [coordForm_eval,coordForm_eval]
  have L : h.mkL (h.u m n) (h.v m n)= h.mkL h.u₁ h.v₁*m+h.mkL h.u₂ h.v₂*n := by
    unfold Chart.mkL Chart.u Chart.v;ring
  unfold Chart.mkS Chart.mkT Chart.mkQuad
  rw [L];rfl

theorem box_square {h : Chart} {m n : ℤ} (par : Parameters h (h.u m n) (h.v m n)) :
    ∃ z : ℤ, h.asBox.eval m n=z^2 ∨ h.asBox.eval m n= -(z^2) := by
  obtain ⟨_,s,t,x,y,k,sol,_,es,et,_⟩:=par
  rw [asBox_eval,es,et]
  have e : G h.P h.Q (k*s) (k*t)=k^2*G h.P h.Q s t := by unfold G;ring
  rw [e];use k*y
  rcases sol.imag with e|e
  · left;rw [e];ring
  · right;rw [e];ring
end PrimeQuartic191889

namespace PrimeQuartic191889

/-- Test the actual square, primitivity and strict height at integer coordinates. -/
def exactCoordinates (h : Chart) (s t x : ℤ) : Bool :=
  let g := (G h.P h.Q s t).natAbs
  decide (s.natAbs.Coprime t.natAbs ∧ x ≠ 0 ∧ 0 < g ∧ F h.P h.Q s t = x^2 ∧
    x.natAbs.Coprime g.sqrt ∧ g.sqrt^2=g ∧ x^4+(g:ℤ)^2 < capNorm)

private theorem exact_of_solution {h : Chart} {s t x y : ℤ}
    (sol : Solution h.p h.P h.Q s t x y) : exactCoordinates h s t x = true := by
  have hg : (G h.P h.Q s t).natAbs = y.natAbs^2 := by
    rcases sol.imag with h' | h' <;> simp [h',Int.natAbs_pow]
  have hy : 0<y.natAbs := Int.natAbs_pos.mpr sol.ny
  unfold exactCoordinates
  dsimp only
  rw [hg,Nat.sqrt_eq']
  simp only [decide_eq_true_eq, Nat.cast_pow, Int.natCast_natAbs]
  refine ⟨Int.isCoprime_iff_nat_coprime.mp sol.cop,sol.nx,by positivity,sol.real,sol.copXY,True.intro,?_⟩
  simpa [← pow_mul,sq_abs] using sol.height

/-- Only the four nonzero integer divisors of two can be scale factors in the chart. -/
def feasible (h : Chart) (u v : ℤ) : Bool :=
  ([-2,-1,1,2] : List ℤ).any fun k =>
    decide (k ∣ h.mkS u v ∧ k ∣ h.mkT u v ∧ k ∣ h.mkX u v) &&
      exactCoordinates h (h.mkS u v/k) (h.mkT u v/k) (h.mkX u v/k)

theorem feasible_of_params {h : Chart} {u v : ℤ} (hp : Parameters h u v) :
    feasible h u v = true := by
  obtain ⟨s,t,x,y,k,hsol,hk,hs,ht,hx⟩ := hp.lift
  have kpos : k≠0 := by rintro rfl; simp at hk
  have kmem : k∈([-2,-1,1,2] : List ℤ) := by
    have hsize := Int.natAbs_le_of_dvd_ne_zero hk (by decide : (2:ℤ)≠0)
    have hle : -2 ≤ k ∧ k ≤ 2 := by omega
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  unfold feasible
  apply List.any_eq_true.mpr
  refine ⟨k,kmem,?_⟩
  simpa [hs,ht,hx,kpos] using exact_of_solution hsol

end PrimeQuartic191889

namespace PrimeQuartic191889

def badCells (h : Chart) (ex : List (ℕ×ℕ)) : Bool :=
  ex.all fun e =>
    let m := (e.2:ℤ)-h.U
    let n := (e.1:ℤ)
    !(feasible h (h.u m n) (h.v m n))

def Hits (h : Chart) (ex : List (ℕ×ℕ)) : Prop :=
  ∀ {m n : ℤ}, |m| ≤ h.U → 0 ≤ n → n ≤ h.V → IsCoprime m n →
    (∃ z : ℤ, h.asBox.eval m n=z^2 ∨ h.asBox.eval m n= -(z^2)) →
    (n.toNat,(m+(h.U:ℤ)).toNat)∈ex

theorem chart_exclusion {h : Chart} (valid : h.Valid) (bounds : h.Bounds) {ex : List (ℕ×ℕ)}
    (location : Hits h ex) (bad : badCells h ex=true) {s t x y : ℤ} : ¬Solution h.p h.P h.Q s t x y := by
  intro sol
  obtain ⟨u,v,par⟩ := cover h valid sol
  obtain ⟨m,n,hm,hn,hv,hc,pr⟩ := rectangle valid bounds par
  have hit:=location hm hn hv hc (box_square pr)
  have hnon : 0 ≤ m+(h.U:ℤ) := by have := (abs_le.mp hm).1;omega
  simp only [badCells,List.all_eq_true,Bool.not_eq_true'] at bad
  have e:=bad _ hit
  simp only [Int.toNat_of_nonneg hn,Int.toNat_of_nonneg hnon,add_sub_cancel_right] at e
  simp [feasible_of_params pr] at e
end PrimeQuartic191889

namespace PrimeQuartic191889
def chart17 : Chart := ⟨17,-47,52,23,-28,281,-9,11,1,-110,-2,221,158340380,8009,5809⟩
def ex17 : List (ℕ×ℕ) := [(1,8006),(1,8023),(3,8017),(7,8022),(11,7755),(17,7958),(17,8247),(19,7986),(23,8076),(39,7977),(39,8062),(51,8145),(119,8230),(127,7628),(127,9787),(131,7616),(131,9843),(137,7598),(137,9927),(139,7592),(139,9955),(149,7562),(149,10095),(151,7556),(151,7811),(151,10123),(157,7538),(157,10207),(163,7520),(163,10291),(167,7508),(167,10347),(173,7490),(173,10431),(179,7472),(179,10515),(181,7466),(181,10543),(187,3691),(191,7436),(191,10683),(193,7430),(193,10711),(197,7010),(197,7418),(197,10767),(199,7412),(199,7905),(199,10795),(211,7376),(211,10963),(223,7340),(223,11131),(227,7328),(227,11187),(229,7322),(229,9311),(229,11215),(233,7310),(233,11271),(239,7292),(239,11355),(241,7286),(241,11383),(251,7256),(251,11523),(257,7238),(257,11607),(263,7220),(263,11691),(269,7202),(269,11775),(271,7196),(271,11803),(277,7178),(277,11887),(281,7166),(281,11943),(283,7160),(283,11971),(289,7142),(289,12055),(293,7130),(293,12111),(307,7088),(307,12307),(311,7076),(311,12363),(313,7070),(313,12391),(317,7058),(317,12447),(323,7618),(331,7016),(331,12643),(337,6998),(337,12727),(347,6968),(347,12867),(349,6962),(349,12895),(353,6950),(353,12951),(359,6932),(359,13035),(367,6908),(367,13147),(371,8137),(373,6890),(373,13231),(379,6872),(379,13315),(381,9025),(383,6860),(383,13371),(389,6842),(389,13455),(391,9148),(393,9057),(397,6818),(397,13567),(401,6806),(401,13623),(409,6782),(409,13735),(411,9105),(417,9121),(419,6752),(419,13875),(421,6746),(421,13903),(431,6716),(431,14043),(433,6710),(433,14071),(439,6692),(439,14155),(443,6680),(443,14211),(447,9201),(449,6662),(449,14295),(453,9217),(457,6638),(457,14407),(461,6626),(461,14463),(463,6620),(463,14491),(467,6608),(467,14547),(471,9265),(479,6572),(479,14715),(487,6548),(487,14827),(489,9313),(491,6536),(491,14883),(499,6512),(499,7243),(499,14995),(501,9345),(503,6500),(503,15051),(509,6482),(509,15135),(519,9393),(521,6446),(521,15303),(523,6440),(523,15331),(537,9441),(541,6386),(541,15583),(543,9457),(547,6368),(547,15667),(557,6338),(557,15807),(563,6320),(563,15891),(569,6302),(569,15975),(571,6296),(571,16003),(573,9537),(577,6278),(579,9553),(587,6248),(591,9585),(593,6230),(597,9601),(599,6212),(601,6206),(607,6188),(613,6170),(617,6158),(619,6152),(631,6116),(633,9697),(641,6086),(643,6080),(647,6068),(653,6050),(659,6032),(661,6026),(663,7465),(663,8910),(669,9793),(673,5990),(677,5978),(681,9825),(683,5960),(687,9841),(691,5936),(699,9873),(701,5906),(709,5882),(717,9921),(719,5852),(723,9937),(727,5828),(733,5810),(739,5792),(743,5780),(751,5756),(753,10017),(757,5738),(761,5726),(769,5702),(771,10065),(773,5690),(787,5648),(789,10113),(797,5618),(807,10161),(809,5582),(811,5576),(813,10177),(821,5546),(823,5540),(827,5528),(829,5522),(831,10225),(839,5492),(843,10257),(849,10273),(853,5450),(857,5438),(859,5432),(863,5420),(867,10321),(877,5378),(879,10353),(881,5366),(883,5360),(887,5348),(889,9660),(907,5288),(911,5276),(917,9712),(919,5252),(921,10465),(929,5222),(933,10497),(937,5198),(939,10513),(941,5186),(947,5168),(951,10545),(953,5150),(959,9790),(967,5108),(971,5096),(973,9816),(977,5078),(983,5060),(991,5036),(993,10657),(997,5018),(1009,4982),(1011,10705),(1013,4970),(1019,4952),(1021,4946),(1031,4916),(1033,4910),(1039,4892),(1041,10785),(1043,9946),(1047,10801),(1049,4862),(1051,4856),(1057,9972),(1059,10833),(1061,4826),(1063,4820),(1069,4802),(1077,10881),(1087,4748),(1091,4736),(1093,4730),(1097,4718),(1099,10050),(1101,10945),(1103,4700),(1109,4682),(1117,4658),(1119,10993),(1123,4640),(1129,4622),(1137,11041),(1141,10128),(1149,11073),(1151,4556),(1153,4550),(1163,4520),(1167,11121),(1169,10180),(1171,4496),(1181,4466),(1187,4448),(1187,12200),(1191,11185),(1193,4430),(1201,4406),(1203,11217),(1211,10258),(1213,4370),(1217,4358),(1223,4340),(1227,11281),(1229,4322),(1231,4316),(1237,4298),(1249,4262),(1253,10336),(1257,11361),(1259,4232),(1263,11377),(1267,10362),(1277,4178),(1279,4172),(1283,4160),(1289,4142),(1291,4136),(1293,11457),(1297,4118),(1299,11473),(1301,4106),(1303,4100),(1307,4088),(1317,11521),(1319,4052),(1321,4046),(1327,4028),(1329,11553),(1337,10492),(1347,11601),(1351,10518),(1361,3926),(1367,3908),(1371,11665),(1373,3890),(1379,10570),(1381,3866),(1383,11697),(1389,11713),(1393,10596),(1399,3812),(1401,11745),(1409,3782),(1423,3740),(1427,3728),(1429,3722),(1433,3710),(1437,11841),(1439,3692),(1447,3668),(1451,3656),(1453,3650),(1459,3632),(1461,11905),(1471,3596),(1473,11937),(1477,10752),(1481,3566),(1483,3560),(1487,3548),(1489,3542),(1493,3530),(1497,12001),(1499,3512),(1509,12033),(1511,3476),(1523,3440),(1527,12081),(1531,3416),(1539,8458),(1543,3380),(1549,3362),(1553,3350),(1559,3332),(1561,10908),(1563,12177),(1567,3308),(1569,12193),(1571,3296),(1579,3272),(1583,3260),(1589,10960),(1597,3218),(1601,3206),(1603,10986),(1607,3188),(1609,3182),(1613,3170),(1619,3152),(1621,3146),(1623,12337),(1627,3128),(1631,11038),(1637,3098),(1641,12385),(1657,3038),(1657,4437),(1663,3020),(1667,3008),(1669,3002),(1671,12465),(1673,11116),(1687,11142),(1689,12513),(1693,2930),(1693,12863),(1697,2918),(1699,2912),(1707,12561),(1709,2882),(1713,12577),(1721,2846),(1723,2840),(1731,12625),(1733,2810),(1741,2786),(1747,2768),(1753,2750),(1757,11272),(1759,2732),(1761,12705),(1777,2678),(1779,12753),(1783,2660),(1787,2648),(1789,2642),(1797,12801),(1799,11350),(1801,2606),(1803,12817),(1811,2576),(1821,12865),(1823,2540),(1831,2516),(1839,12913),(1841,11428),(1847,2468),(1851,12945),(1857,12961),(1861,2426),(1867,2408),(1871,2396),(1873,2390),(1877,2378),(1879,2372),(1883,11506),(1889,2342),(1893,13057),(1897,11532),(1901,2306),(1907,2288),(1913,2270),(1923,13137),(1929,13153),(1931,2216),(1933,2210),(1939,11610),(1941,13185),(1949,2162),(1951,2156),(1959,13233),(1967,11662),(1973,2090),(1977,13281),(1979,2072),(1981,11688),(1983,13297),(1987,2048),(1993,2030),(1997,2018),(1999,2012),(2003,2000),(2011,1976),(2017,1958),(2019,13393),(2023,11766),(2027,1928),(2029,1922),(2031,13425),(2039,1892),(2049,13473),(2051,11818),(2053,1850),(2063,1820),(2069,1802),(2073,13537),(2081,1766),(2083,1760),(2087,1748),(2089,1742),(2099,1712),(2101,3610),(2103,13617),(2111,1676),(2113,1670),(2127,13681),(2129,1622),(2131,1616),(2137,1598),(2141,1586),(2143,1580),(2149,12000),(2153,1550),(2157,13761),(2159,1532),(2161,1526),(2177,12052),(2179,1472),(2181,13825),(2191,12078),(2199,13873),(2203,1400),(2207,1388),(2213,1370),(2217,13921),(2219,12130),(2221,1346),(2227,1328),(2229,13953),(2237,1298),(2239,1292),(2243,1280),(2251,1256),(2253,14017),(2267,1208),(2269,1202),(2271,14065),(2273,1190),(2281,1166),(2283,14097),(2287,1148),(2293,1130),(2297,1118),(2307,14161),(2309,1082),(2311,1076),(2317,12312),(2319,14193),(2329,1022),(2333,1010),(2339,992),(2341,986),(2347,968),(2351,956),(2357,938),(2359,12390),(2361,14305),(2363,920),(2371,896),(2377,878),(2381,866),(2383,860),(2389,842),(2391,14385),(2393,830),(2399,812),(2411,776),(2413,5088),(2417,758),(2423,740),(2427,14481),(2429,12520),(2433,14497),(2437,698),(2441,686),(2443,12546),(2447,668),(2459,632),(2463,14577),(2467,608),(2469,14593),(2471,12598),(2473,590),(2477,578),(2481,14625),(2487,14641),(2489,4996),(2503,500),(2513,12676),(2517,14721),(2521,446),(2531,416),(2533,410),(2539,392),(2543,380),(2549,362),(2551,356),(2557,338),(2559,14833),(2567,308),(2567,4643),(2569,12780),(2571,14865),(2577,14881),(2579,272),(2589,14913),(2591,236),(2593,230),(2603,4858),(2609,182),(2611,12858),(2617,158),(2621,146),(2631,15025),(2633,110),(2641,4812),(2643,15057),(2647,68),(2649,15073),(2653,12936),(2657,38),(2659,32),(2661,15105),(2663,20),(2669,2),(2681,12988),(2721,15265),(2723,13066),(2733,15297),(2757,15361),(2779,13170),(2787,15441),(2807,13222),(2811,15505),(2823,15537),(2831,4582),(2841,15585),(2859,15633),(2863,13326),(2869,4536),(2901,15745),(2913,15777),(2931,15825),(2933,13456),(2947,13482),(2949,15873),(2973,15937),(2983,4398),(2991,15985),(3017,13612),(3031,13638),(3073,13716),(3097,4260),(3101,13768),(3143,13846),(3173,4168),(3199,13950),(3227,14002),(3241,14028),(3269,14080),(3287,4030),(3353,14236),(3383,6241),(3401,3892),(3409,14340),(3437,14392),(3439,3846),(3493,14496),(3521,14548),(3563,14626),(3629,3616),(3647,14782),(3661,14808),(3667,3570),(3743,3478),(3781,3432),(3787,15042),(3829,15120),(3899,15250),(3941,15328),(3983,15406),(3997,15432),(4009,3156),(4039,15510),(4109,15640),(4151,15718),(4193,15796),(4207,15822),(4237,2880),(4249,15900),(4291,15978),(4313,2788),(4351,2742),(4427,2650),(4541,2512),(4579,2466),(4769,2236),(4883,2098),(4953,3945),(4953,14740),(4997,1960),(5109,3817),(5109,14952),(5111,1822),(5149,1776),(5263,1638),(5339,1546),(5343,3625),(5343,15270),(5377,1500),(5421,3561),(5421,15376),(5491,1362),(5567,1270)]
set_option maxRecDepth 100000 in
theorem valid17 : chart17.Valid := by
  constructor
  · change Nat.Prime 17; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds17 : chart17.Bounds := by decide +kernel
theorem box17 : chart17.asBox=⟨-2792,3760,804,14460,29732,8009,5809⟩ := by rfl
def chart97 : Chart := ⟨97,-908,297,1,-6,188,0,1,0,1,1,-31,42889360,4023,788⟩
def ex97 : List (ℕ×ℕ) := [(3,4030),(3,6358),(11,4178),(57,3865),(71,2087),(291,4702),(355,1327),(381,4912),(393,4940),(411,4982),(417,4996),(447,5066),(453,5080),(471,5122),(489,5164),(501,5192),(519,5234),(537,5276),(543,5290),(573,5360),(579,5374),(591,5402),(597,5416),(633,5500),(669,5584),(681,5612),(687,5626),(699,5654),(717,5696),(723,5710),(753,5780),(771,5822)]
set_option maxRecDepth 100000 in
theorem valid97 : chart97.Valid := by
  constructor
  · change Nat.Prime 97; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds97 : chart97.Bounds := by decide +kernel
theorem box97 : chart97.asBox=⟨501,-719372,1029822,-19042028,8602081,4023,788⟩ := by rfl
def chart113 : Chart := ⟨113,-1001,664,55,-71,2684,-24,31,1,-1172,0,1,38248952,2474,1121⟩
def ex113 : List (ℕ×ℕ) := [(3,2499),(13,2507),(121,2503),(175,2727),(767,2839)]
set_option maxRecDepth 100000 in
theorem valid113 : chart113.Valid := by
  constructor
  · change Nat.Prime 113; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds113 : chart113.Bounds := by decide +kernel
theorem box113 : chart113.asBox=⟨553006,-4855152,11686272,-19189168,6479186,2474,1121⟩ := by rfl
def chart193 : Chart := ⟨193,-2681,36,23,45,1984,1,2,0,1,1,89,25601204,1548,1141⟩
def ex193 : List (ℕ×ℕ) := [(27,1532),(59,1656),(133,1026),(639,1298)]
set_option maxRecDepth 100000 in
theorem valid193 : chart193.Valid := by
  constructor
  · change Nat.Prime 193; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds193 : chart193.Bounds := by decide +kernel
theorem box193 : chart193.asBox=⟨-5603526,-39559768,-74431332,-82996696,-27203184,1548,1141⟩ := by rfl
def chart257 : Chart := ⟨257,-767,4048,91,-68,6877,-4,3,1,-303,0,1,20652780,1234,741⟩
def ex257 : List (ℕ×ℕ) := [(5,1240),(63,1361),(635,1996),(655,2020),(685,2056),(695,2068)]
set_option maxRecDepth 100000 in
theorem valid257 : chart257.Valid := by
  constructor
  · change Nat.Prime 257; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds257 : chart257.Bounds := by decide +kernel
theorem box257 : chart257.asBox=⟨5168504,-50851760,68757828,-131526676,24295928,1234,741⟩ := by rfl
def chart337 : Chart := ⟨337,-6183,208,1,16,1253,0,1,0,1,1,79,16854114,1525,308⟩
def ex337 : List (ℕ×ℕ) := [(1,1542),(64,1602)]
set_option maxRecDepth 100000 in
theorem valid337 : chart337.Valid := by
  constructor
  · change Nat.Prime 337; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds337 : chart337.Bounds := by decide +kernel
theorem box337 : chart337.asBox=⟨-250896,-31614004,-56838564,-785380912,-314177208,1525,308⟩ := by rfl
def chart433 : Chart := ⟨433,-2431,8676,23,-4,591,6,-1,0,1,1,139,13965691,4293,281⟩
def ex433 : List (ℕ×ℕ) := [(17,4468),(27,4520),(223,8538)]
set_option maxRecDepth 100000 in
theorem valid433 : chart433.Valid := by
  constructor
  · change Nat.Prime 433; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds433 : chart433.Bounds := by decide +kernel
theorem box433 : chart433.asBox=⟨4898092,-295112972,6633040236,-66617705744,249513382824,4293,281⟩ := by rfl
def chart577 : Chart := ⟨577,-1727,13752,103,-111,17816,13,-14,1,2248,0,1,11260210,588,481⟩
def ex577 : List (ℕ×ℕ) := [(25,785)]
set_option maxRecDepth 100000 in
theorem valid577 : chart577.Valid := by
  constructor
  · change Nat.Prime 577; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds577 : chart577.Bounds := by decide +kernel
theorem box577 : chart577.asBox=⟨-159347534,-760860512,-692419584,-972701024,15946158,588,481⟩ := by rfl
def chart593 : Chart := ⟨593,-12184,7751,9,-20,2584,-4,9,0,1,1,-1162,11031570,1088,194⟩
def ex593 : List (ℕ×ℕ) := [(2,1185)]
set_option maxRecDepth 100000 in
theorem valid593 : chart593.Valid := by
  constructor
  · change Nat.Prime 593; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds593 : chart593.Bounds := by decide +kernel
theorem box593 : chart593.asBox=⟨1913671,-155861528,394891752,-4907648032,2245920916,1088,194⟩ := by rfl
def chart641 : Chart := ⟨641,-7436,14425,5,-72,6982,-2,29,0,1,1,-2810,10406024,831,356⟩
def ex641 : List (ℕ×ℕ) := [(7,835),(59,1231)]
set_option maxRecDepth 100000 in
theorem valid641 : chart641.Valid := by
  constructor
  · change Nat.Prime 641; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds641 : chart641.Bounds := by decide +kernel
theorem box641 : chart641.asBox=⟨-69064655,-841883288,-2732994816,-5251461616,-2973678500,831,356⟩ := by rfl
def chart673 : Chart := ⟨673,-2231,17316,55,-37,8172,3,-2,0,1,1,443,10032682,697,319⟩
def ex673 : List (ℕ×ℕ) := [(3,747)]
set_option maxRecDepth 100000 in
theorem valid673 : chart673.Valid := by
  constructor
  · change Nat.Prime 673; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds673 : chart673.Bounds := by decide +kernel
theorem box673 : chart673.asBox=⟨37755466,-722477464,1949425548,-4307100904,2372996976,697,319⟩ := by rfl
def chart881 : Chart := ⟨881,-3575,25904,41,-167,21176,14,-57,0,1,1,7229,8197783,463,374⟩
def ex881 : List (ℕ×ℕ) := [(17,453)]
set_option maxRecDepth 100000 in
theorem valid881 : chart881.Valid := by
  constructor
  · change Nat.Prime 881; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds881 : chart881.Bounds := by decide +kernel
theorem box881 : chart881.asBox=⟨-629935982,-4025134392,-6724264404,-6843112088,-1980861376,463,374⟩ := by rfl
def chart929 : Chart := ⟨929,-15433,23740,228,-149,33961,101,-66,1,15043,0,1,7878011,389,328⟩
def ex929 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid929 : chart929.Valid := by
  constructor
  · change Nat.Prime 929; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds929 : chart929.Bounds := by decide +kernel
theorem box929 : chart929.asBox=⟨1629598232,-7168687120,10260910788,-7926770900,1755628172,389,328⟩ := by rfl
def chart1153 : Chart := ⟨1153,-29601,25624,328,-461,104189,37,-52,1,11752,1,11753,6699716,332,246⟩
def ex1153 : List (ℕ×ℕ) := [(26,249)]
set_option maxRecDepth 100000 in
theorem valid1153 : chart1153.Valid := by
  constructor
  · change Nat.Prime 1153; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds1153 : chart1153.Bounds := by decide +kernel
theorem box1153 : chart1153.asBox=⟨3101745832,-3961928052,1896984468,-325045200,-3022793224,332,246⟩ := by rfl
def chart1217 : Chart := ⟨1217,-42032,5983,16,279,56636,-7,-122,1,-24765,-1,24766,6433694,300,270⟩
def ex1217 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid1217 : chart1217.Valid := by
  constructor
  · change Nat.Prime 1217; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds1217 : chart1217.Bounds := by decide +kernel
theorem box1217 : chart1217.asBox=⟨-3800189923,1903352568,1031714688,-3906615920,3932285836,300,270⟩ := by rfl
def chart1297 : Chart := ⟨1297,-46548,3887,1,-4,854,0,1,0,1,1,-223,6133712,1928,35⟩
def ex1297 : List (ℕ×ℕ) := [(2,1941)]
set_option maxRecDepth 100000 in
theorem valid1297 : chart1297.Valid := by
  constructor
  · change Nat.Prime 1297; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds1297 : chart1297.Bounds := by decide +kernel
theorem box1297 : chart1297.asBox=⟨314079,-174262468,5859475794,-524613736516,3032858419707,1928,35⟩ := by rfl
def chart1409 : Chart := ⟨1409,-30548,43175,34,-57,15208,3,-5,0,1,1,1336,5764280,482,138⟩
def ex1409 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid1409 : chart1409.Valid := by
  constructor
  · change Nat.Prime 1409; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds1409 : chart1409.Bounds := by decide +kernel
theorem box1409 : chart1409.asBox=⟨28038773,-3204558464,-1098825600,-38895834688,-8498905972,482,138⟩ := by rfl
def chart1777 : Chart := ⟨1777,-68912,29367,41,-104,29664,-13,33,0,1,1,-9413,4843539,312,121⟩
def ex1777 : List (ℕ×ℕ) := [(20,481)]
set_option maxRecDepth 100000 in
theorem valid1777 : chart1777.Valid := by
  constructor
  · change Nat.Prime 1777; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds1777 : chart1777.Bounds := by decide +kernel
theorem box1777 : chart1777.asBox=⟨319413991,-10041953420,25638559962,-77604984236,44150782107,312,121⟩ := by rfl
def chart1873 : Chart := ⟨1873,-41679,69524,7,-45,11232,-2,13,0,1,1,-3239,4656129,619,85⟩
def ex1873 : List (ℕ×ℕ) := [(31,569)]
set_option maxRecDepth 100000 in
theorem valid1873 : chart1873.Valid := by
  constructor
  · change Nat.Prime 1873; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds1873 : chart1873.Bounds := by decide +kernel
theorem box1873 : chart1873.asBox=⟨-111121654,-4936465816,-37477572612,-266299375768,-350060754576,619,85⟩ := by rfl
def chart1889 : Chart := ⟨1889,-29320,76687,394,-149,71438,119,-45,0,1,1,21575,4626519,255,218⟩
def ex1889 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid1889 : chart1889.Valid := by
  constructor
  · change Nat.Prime 1889; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds1889 : chart1889.Bounds := by decide +kernel
theorem box1889 : chart1889.asBox=⟨13644574885,-79144323484,157024743798,-147302215836,49694637257,255,218⟩ := by rfl
def chart2129 : Chart := ⟨2129,-520,98233,110,-97,45770,-17,15,0,1,1,-7076,4229574,289,133⟩
def ex2129 : List (ℕ×ℕ) := [(1,342)]
set_option maxRecDepth 100000 in
theorem valid2129 : chart2129.Valid := by
  constructor
  · change Nat.Prime 2129; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds2129 : chart2129.Bounds := by decide +kernel
theorem box2129 : chart2129.asBox=⟨275441803,-18468193112,23992733568,-92971841872,31930912660,289,133⟩ := by rfl
def chart2417 : Chart := ⟨2417,-28748,115297,149,-136,67574,-23,21,0,1,1,-10433,3845660,233,133⟩
def ex2417 : List (ℕ×ℕ) := [(15,252)]
set_option maxRecDepth 100000 in
theorem valid2417 : chart2417.Valid := by
  constructor
  · change Nat.Prime 2417; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds2417 : chart2417.Bounds := by decide +kernel
theorem box2417 : chart2417.asBox=⟨1592274329,-34139684220,31540529118,-106376555036,17292819613,233,133⟩ := by rfl
def chart2657 : Chart := ⟨2657,-111152,80017,58,-353,129434,-23,140,0,1,1,-51333,3582075,168,158⟩
def ex2657 : List (ℕ×ℕ) := [(15,172)]
set_option maxRecDepth 100000 in
theorem valid2657 : chart2657.Valid := by
  constructor
  · change Nat.Prime 2657; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds2657 : chart2657.Bounds := by decide +kernel
theorem box2657 : chart2657.asBox=⟨-5150209069,-76668020716,-61892897142,-94679389356,-17109878849,168,158⟩ := by rfl
def chart2753 : Chart := ⟨2753,-132964,56441,6,-385,141296,1,-64,0,1,1,23489,3487977,173,155⟩
def ex2753 : List (ℕ×ℕ) := [(59,88)]
set_option maxRecDepth 100000 in
theorem valid2753 : chart2753.Valid := by
  constructor
  · change Nat.Prime 2753; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds2753 : chart2753.Bounds := by decide +kernel
theorem box2753 : chart2753.asBox=⟨-7749641669,-101491819412,-175925088798,-190926043668,-67593656209,173,155⟩ := by rfl
def chart2801 : Chart := ⟨2801,-136060,58849,441,-478,171572,-143,155,1,-55636,0,1,3443051,196,182⟩
def ex2801 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid2801 : chart2801.Valid := by
  constructor
  · change Nat.Prime 2801; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds2801 : chart2801.Bounds := by decide +kernel
theorem box2801 : chart2801.asBox=⟨123528636844,-413636932896,506876430624,-291857034176,55361309213,196,182⟩ := by rfl
def chart2833 : Chart := ⟨2833,-34416,146809,94,-243,91842,-41,106,0,1,1,-40061,3413842,213,128⟩
def ex2833 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid2833 : chart2833.Valid := by
  constructor
  · change Nat.Prime 2833; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds2833 : chart2833.Bounds := by decide +kernel
theorem box2833 : chart2833.asBox=⟨-5799459773,-74460490460,-160084945254,-260045853500,-109879052097,213,128⟩ := by rfl
def chart2897 : Chart := ⟨2897,-41668,150257,57,-178,65068,-8,25,0,1,1,-9137,3357121,255,105⟩
def ex2897 : List (ℕ×ℕ) := [(59,376)]
set_option maxRecDepth 100000 in
theorem valid2897 : chart2897.Valid := by
  constructor
  · change Nat.Prime 2897; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds2897 : chart2897.Bounds := by decide +kernel
theorem box2897 : chart2897.asBox=⟨-3427030739,-47550007700,-67183979442,-237093650548,-22686472583,255,105⟩ := by rfl
def chart3121 : Chart := ⟨3121,-127881,118520,421,-259,108440,-13,8,0,1,1,-3350,3174739,244,148⟩
def ex3121 : List (ℕ×ℕ) := [(29,395)]
set_option maxRecDepth 100000 in
theorem valid3121 : chart3121.Valid := by
  constructor
  · change Nat.Prime 3121; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds3121 : chart3121.Bounds := by decide +kernel
theorem box3121 : chart3121.asBox=⟨40944195918,-221239044400,395907046800,-379034697760,102717398962,244,148⟩ := by rfl
def chart3137 : Chart := ⟨3137,-175448,9407,181,-316,113348,59,-103,0,1,1,36945,3162587,206,132⟩
def ex3137 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid3137 : chart3137.Valid := by
  constructor
  · change Nat.Prime 3137; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds3137 : chart3137.Bounds := by decide +kernel
theorem box3137 : chart3137.asBox=⟨19438684951,-137106964276,240225515994,-297862088052,81732257099,206,132⟩ := by rfl
def chart3329 : Chart := ⟨3329,-187175,43108,25,468,199675,-7,-131,0,1,1,-55892,3024774,137,135⟩
def ex3329 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid3329 : chart3329.Valid := by
  constructor
  · change Nat.Prime 3329; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds3329 : chart3329.Bounds := by decide +kernel
theorem box3329 : chart3329.asBox=⟨-13794639092,-144002454044,76062101772,-151047792016,35420719720,137,135⟩ := by rfl
def chart3457 : Chart := ⟨3457,-115588,167193,82,-107,58992,23,-30,0,1,1,16541,2940382,241,70⟩
def ex3457 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid3457 : chart3457.Valid := by
  constructor
  · change Nat.Prime 3457; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds3457 : chart3457.Bounds := by decide +kernel
theorem box3457 : chart3457.asBox=⟨1238351299,-51630188452,110612104098,-633324097348,264593484039,241,70⟩ := by rfl
def chart3697 : Chart := ⟨3697,-212652,72863,4,-49,23146,1,-12,0,1,1,5671,2796026,374,38⟩
def ex3697 : List (ℕ×ℕ) := [(2,311)]
set_option maxRecDepth 100000 in
theorem valid3697 : chart3697.Valid := by
  constructor
  · change Nat.Prime 3697; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds3697 : chart3697.Bounds := by decide +kernel
theorem box3697 : chart3697.asBox=⟨-90418671,-21176264132,-63463944306,-2012919530084,-1192347505643,374,38⟩ := by rfl
def chart4001 : Chart := ⟨4001,-117551,224120,313,-255,178616,-27,22,0,1,1,-15410,2635129,147,99⟩
def ex4001 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid4001 : chart4001.Valid := by
  constructor
  · change Nat.Prime 4001; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds4001 : chart4001.Bounds := by decide +kernel
theorem box4001 : chart4001.asBox=⟨26148075410,-279712038576,653178369648,-890019765664,392962796782,147,99⟩ := by rfl
def chart4129 : Chart := ⟨4129,-236233,120780,68,149,41289,-21,-46,0,1,1,-12741,2573621,430,66⟩
def ex4129 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid4129 : chart4129.Valid := by
  constructor
  · change Nat.Prime 4129; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds4129 : chart4129.Bounds := by decide +kernel
theorem box4129 : chart4129.asBox=⟨-6909975572,-194081610708,-1939998198780,-9025484075664,-15118172210152,430,66⟩ := by rfl
def chart4177 : Chart := ⟨4177,-109863,246592,1,64,20453,0,1,0,1,1,332,2551408,526,39⟩
def ex4177 : List (ℕ×ℕ) := [(1,578)]
set_option maxRecDepth 100000 in
theorem valid4177 : chart4177.Valid := by
  constructor
  · change Nat.Prime 4177; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds4177 : chart4177.Bounds := by decide +kernel
theorem box4177 : chart4177.asBox=⟨-1023856704,-59545770100,-1119998595792,-10789165102612,-34023021739568,526,39⟩ := by rfl
def chart4289 : Chart := ⟨4289,-100888,262145,129,-148,102668,34,-39,0,1,1,27056,2501274,188,68⟩
def ex4289 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid4289 : chart4289.Valid := by
  constructor
  · change Nat.Prime 4289; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds4289 : chart4289.Bounds := by decide +kernel
theorem box4289 : chart4289.asBox=⟨2472638257,-119495412960,147538155552,-913296124000,230479294652,188,68⟩ := by rfl
def chart4481 : Chart := ⟨4481,-198704,224705,49,-346,175870,-16,113,0,1,1,-57436,2420455,153,89⟩
def ex4481 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid4481 : chart4481.Valid := by
  constructor
  · change Nat.Prime 4481; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds4481 : chart4481.Bounds := by decide +kernel
theorem box4481 : chart4481.asBox=⟨-19623611843,-265166305248,-492754595448,-889102875568,-322247532100,153,89⟩ := by rfl
def chart4561 : Chart := ⟨4561,-43020,305009,346,-37,52136,159,-17,0,1,1,23953,2388544,442,74⟩
def ex4561 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid4561 : chart4561.Valid := by
  constructor
  · change Nat.Prime 4561; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds4561 : chart4561.Bounds := by decide +kernel
theorem box4561 : chart4561.asBox=⟨37198384203,-808884214324,6554389847970,-23781404787508,32073671773343,442,74⟩ := by rfl
def chart4817 : Chart := ⟨4817,-316807,106792,13,139,75376,-3,-32,0,1,1,-17351,2292692,223,50⟩
def ex4817 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid4817 : chart4817.Valid := by
  constructor
  · change Nat.Prime 4817; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds4817 : chart4817.Bounds := by decide +kernel
theorem box4817 : chart4817.asBox=⟨-3190220882,-114815828808,-355243912428,-2229085467400,-1095799879456,223,50⟩ := by rfl
def chart4993 : Chart := ⟨4993,-348256,56511,24,-455,270428,-1,19,0,1,1,-11292,2231809,110,79⟩
def ex4993 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid4993 : chart4993.Valid := by
  constructor
  · change Nat.Prime 4993; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds4993 : chart4993.Bounds := by decide +kernel
theorem box4993 : chart4993.asBox=⟨-4060728399,-389647110848,-570314055264,-929250082016,-354179039812,110,79⟩ := by rfl
def chart5281 : Chart := ⟨5281,-86580,373879,360,-359,310770,-1,1,0,1,1,-865,2139889,111,88⟩
def ex5281 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid5281 : chart5281.Valid := by
  constructor
  · change Nat.Prime 5281; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds5281 : chart5281.Bounds := by decide +kernel
theorem box5281 : chart5281.asBox=⟨22648017401,-514380758540,612652615950,-967003881260,278433325101,111,88⟩ := by rfl
def chart6353 : Chart := ⟨6353,-478816,164761,41,-178,129502,3,-13,0,1,1,9458,1862920,151,38⟩
def ex6353 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid6353 : chart6353.Valid := by
  constructor
  · change Nat.Prime 6353; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds6353 : chart6353.Bounds := by decide +kernel
theorem box6353 : chart6353.asBox=⟨2045474053,-267781147472,532286081832,-4350705110640,2279274384284,151,38⟩ := by rfl
def chart6449 : Chart := ⟨6449,-500240,134057,128,-413,302164,53,-171,0,1,1,125109,1842082,96,56⟩
def ex6449 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid6449 : chart6449.Valid := by
  constructor
  · change Nat.Prime 6449; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds6449 : chart6449.Bounds := by decide +kernel
theorem box6449 : chart6449.asBox=⟨32219796175,-663260750692,559808856282,-1945348528772,270130518067,96,56⟩ := by rfl
def chart6481 : Chart := ⟨6481,-492560,172071,8,39,24704,1,5,0,1,1,3178,1835256,413,19⟩
def ex6481 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid6481 : chart6481.Valid := by
  constructor
  · change Nat.Prime 6481; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds6481 : chart6481.Bounds := by decide +kernel
theorem box6481 : chart6481.asBox=⟨-558064887,-69339131672,-1444562078184,-30473338695008,-103803209857236,413,19⟩ := by rfl
def chart6673 : Chart := ⟨6673,-261009,478556,1,5,1216,0,1,0,1,1,680,1795508,2907,6⟩
def ex6673 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid6673 : chart6673.Valid := by
  constructor
  · change Nat.Prime 6673; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds6673 : chart6673.Bounds := by decide +kernel
theorem box6673 : chart6673.asBox=⟨-14095434,-25431550784,-17019709714176,-5117860987158272,-570851746532652262,2907,6⟩ := by rfl
def chart7057 : Chart := ⟨7057,-592452,21167,299,342,109548,146,167,0,1,1,53498,1721723,331,61⟩
def ex7057 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid7057 : chart7057.Valid := by
  constructor
  · change Nat.Prime 7057; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds7057 : chart7057.Bounds := by decide +kernel
theorem box7057 : chart7057.asBox=⟨-121749339253,-2814642682376,-24193348634328,-93123631706240,-133527346015644,331,61⟩ := by rfl
def chart7489 : Chart := ⟨7489,-250640,597663,158,-157,171966,-1,1,0,1,1,-1093,1646684,145,38⟩
def ex7489 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid7489 : chart7489.Valid := by
  constructor
  · change Nat.Prime 7489; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds7489 : chart7489.Bounds := by decide +kernel
theorem box7489 : chart7489.asBox=⟨12623015525,-468749631068,623568315702,-6348040041308,462258126537,145,38⟩ := by rfl
def chart7537 : Chart := ⟨7537,-627372,185887,4,79,61546,1,20,0,1,1,15585,1638813,239,22⟩
def ex7537 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid7537 : chart7537.Valid := by
  constructor
  · change Nat.Prime 7537; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds7537 : chart7537.Bounds := by decide +kernel
theorem box7537 : chart7537.asBox=⟨-1553645679,-175338217820,-1157313879378,-20116872169244,-23783530824363,239,22⟩ := by rfl
def chart8017 : Chart := ⟨8017,-626417,350532,17,37,15348,-6,-13,0,1,1,-5351,1564658,736,15⟩
def ex8017 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid8017 : chart8017.Valid := by
  constructor
  · change Nat.Prime 8017; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds8017 : chart8017.Bounds := by decide +kernel
theorem box8017 : chart8017.asBox=⟨-1166607146,-222415454744,-15277183284684,-485478787555208,-5557242657230544,736,15⟩ := by rfl
def chart8081 : Chart := ⟨8081,-108560,718279,109,-368,266524,8,-27,0,1,1,19557,1555355,128,46⟩
def ex8081 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid8081 : chart8081.Valid := by
  constructor
  · change Nat.Prime 8081; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds8081 : chart8081.Bounds := by decide +kernel
theorem box8081 : chart8081.asBox=⟨-80029225057,-1062811521940,-2482502012022,-6710107770260,-1941985389517,128,46⟩ := by rfl
def chart8737 : Chart := ⟨8737,-169092,798967,277,-284,355486,-79,81,0,1,1,-101387,1466920,102,44⟩
def ex8737 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid8737 : chart8737.Valid := by
  constructor
  · change Nat.Prime 8737; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds8737 : chart8737.Bounds := by decide +kernel
theorem box8737 : chart8737.asBox=⟨23466715503,-1197146717948,1352826104562,-6591466419740,1746674850219,102,44⟩ := by rfl
def chart8753 : Chart := ⟨8753,-698924,426751,158,-465,443152,35,-103,0,1,1,98161,1464909,84,45⟩
def ex8753 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid8753 : chart8753.Valid := by
  constructor
  · change Nat.Prime 8753; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds8753 : chart8753.Bounds := by decide +kernel
theorem box8753 : chart8753.asBox=⟨21079069549,-1458055760332,333974579214,-4968279161676,134479786841,84,45⟩ := by rfl
def chart9281 : Chart := ⟨9281,-429104,784415,449,-486,597650,-182,197,0,1,1,-242257,1401949,78,51⟩
def ex9281 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid9281 : chart9281.Valid := by
  constructor
  · change Nat.Prime 9281; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds9281 : chart9281.Bounds := by decide +kernel
theorem box9281 : chart9281.asBox=⟨160136163587,-2563211687436,4686549661578,-7586019333964,2962679393935,78,51⟩ := by rfl
def chart9649 : Chart := ⟨9649,-267760,909207,264,-359,433808,-25,34,0,1,1,-41083,1361653,93,42⟩
def ex9649 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid9649 : chart9649.Valid := by
  constructor
  · change Nat.Prime 9649; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds9649 : chart9649.Bounds := by decide +kernel
theorem box9649 : chart9649.asBox=⟨-3056972775,-1647808694924,-1264267907802,-8174161750316,-1967635197723,93,42⟩ := by rfl
def chart9857 : Chart := ⟨9857,-188057,960388,73,-173,169952,-27,64,0,1,1,-62867,1340046,153,26⟩
def ex9857 : List (ℕ×ℕ) := []
set_option maxRecDepth 100000 in
theorem valid9857 : chart9857.Valid := by
  constructor
  · change Nat.Prime 9857; norm_num1
  · decide +kernel
set_option maxRecDepth 100000 in
theorem bounds9857 : chart9857.Bounds := by decide +kernel
theorem box9857 : chart9857.asBox=⟨-18875601094,-812270123704,-4314844832196,-28224738137592,-27082551181712,153,26⟩ := by rfl
end PrimeQuartic191889

namespace PrimeQuartic191889
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses17 : badCells chart17 ex17=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses97 : badCells chart97 ex97=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses113 : badCells chart113 ex113=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses193 : badCells chart193 ex193=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses257 : badCells chart257 ex257=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses337 : badCells chart337 ex337=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses433 : badCells chart433 ex433=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses577 : badCells chart577 ex577=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses593 : badCells chart593 ex593=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses641 : badCells chart641 ex641=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses673 : badCells chart673 ex673=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses881 : badCells chart881 ex881=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses929 : badCells chart929 ex929=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses1153 : badCells chart1153 ex1153=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses1217 : badCells chart1217 ex1217=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses1297 : badCells chart1297 ex1297=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses1409 : badCells chart1409 ex1409=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses1777 : badCells chart1777 ex1777=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses1873 : badCells chart1873 ex1873=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses1889 : badCells chart1889 ex1889=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses2129 : badCells chart2129 ex2129=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses2417 : badCells chart2417 ex2417=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses2657 : badCells chart2657 ex2657=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses2753 : badCells chart2753 ex2753=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses2801 : badCells chart2801 ex2801=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses2833 : badCells chart2833 ex2833=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses2897 : badCells chart2897 ex2897=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses3121 : badCells chart3121 ex3121=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses3137 : badCells chart3137 ex3137=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses3329 : badCells chart3329 ex3329=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses3457 : badCells chart3457 ex3457=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses3697 : badCells chart3697 ex3697=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses4001 : badCells chart4001 ex4001=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses4129 : badCells chart4129 ex4129=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses4177 : badCells chart4177 ex4177=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses4289 : badCells chart4289 ex4289=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses4481 : badCells chart4481 ex4481=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses4561 : badCells chart4561 ex4561=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses4817 : badCells chart4817 ex4817=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses4993 : badCells chart4993 ex4993=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses5281 : badCells chart5281 ex5281=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses6353 : badCells chart6353 ex6353=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses6449 : badCells chart6449 ex6449=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses6481 : badCells chart6481 ex6481=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses6673 : badCells chart6673 ex6673=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses7057 : badCells chart7057 ex7057=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses7489 : badCells chart7489 ex7489=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses7537 : badCells chart7537 ex7537=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses8017 : badCells chart8017 ex8017=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses8081 : badCells chart8081 ex8081=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses8737 : badCells chart8737 ex8737=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses8753 : badCells chart8753 ex8753=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses9281 : badCells chart9281 ex9281=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses9649 : badCells chart9649 ex9649=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem misses9857 : badCells chart9857 ex9857=true := by decide +kernel
end PrimeQuartic191889

namespace PrimeQuartic191889
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem assemble
    (h17 : Hits chart17 ex17)
    (h97 : Hits chart97 ex97)
    (h113 : Hits chart113 ex113)
    (h193 : Hits chart193 ex193)
    (h257 : Hits chart257 ex257)
    (h337 : Hits chart337 ex337)
    (h433 : Hits chart433 ex433)
    (h577 : Hits chart577 ex577)
    (h593 : Hits chart593 ex593)
    (h641 : Hits chart641 ex641)
    (h673 : Hits chart673 ex673)
    (h881 : Hits chart881 ex881)
    (h929 : Hits chart929 ex929)
    (h1153 : Hits chart1153 ex1153)
    (h1217 : Hits chart1217 ex1217)
    (h1297 : Hits chart1297 ex1297)
    (h1409 : Hits chart1409 ex1409)
    (h1777 : Hits chart1777 ex1777)
    (h1873 : Hits chart1873 ex1873)
    (h1889 : Hits chart1889 ex1889)
    (h2129 : Hits chart2129 ex2129)
    (h2417 : Hits chart2417 ex2417)
    (h2657 : Hits chart2657 ex2657)
    (h2753 : Hits chart2753 ex2753)
    (h2801 : Hits chart2801 ex2801)
    (h2833 : Hits chart2833 ex2833)
    (h2897 : Hits chart2897 ex2897)
    (h3121 : Hits chart3121 ex3121)
    (h3137 : Hits chart3137 ex3137)
    (h3329 : Hits chart3329 ex3329)
    (h3457 : Hits chart3457 ex3457)
    (h3697 : Hits chart3697 ex3697)
    (h4001 : Hits chart4001 ex4001)
    (h4129 : Hits chart4129 ex4129)
    (h4177 : Hits chart4177 ex4177)
    (h4289 : Hits chart4289 ex4289)
    (h4481 : Hits chart4481 ex4481)
    (h4561 : Hits chart4561 ex4561)
    (h4817 : Hits chart4817 ex4817)
    (h4993 : Hits chart4993 ex4993)
    (h5281 : Hits chart5281 ex5281)
    (h6353 : Hits chart6353 ex6353)
    (h6449 : Hits chart6449 ex6449)
    (h6481 : Hits chart6481 ex6481)
    (h6673 : Hits chart6673 ex6673)
    (h7057 : Hits chart7057 ex7057)
    (h7489 : Hits chart7489 ex7489)
    (h7537 : Hits chart7537 ex7537)
    (h8017 : Hits chart8017 ex8017)
    (h8081 : Hits chart8081 ex8081)
    (h8737 : Hits chart8737 ex8737)
    (h8753 : Hits chart8753 ex8753)
    (h9281 : Hits chart9281 ex9281)
    (h9649 : Hits chart9649 ex9649)
    (h9857 : Hits chart9857 ex9857)
    : OMA.R_mo_191889_R1_H1_R1.H2 := by
  intro p hp B W hB _
  dsimp only
  intro hpos horder hre him hcop hnorm
  have hm : p∈moduli := hp
  obtain ⟨s,t,x,y,sol⟩:=solution_of_gaussian hm B W hB hpos horder hre him hcop hnorm
  simp only [moduli,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chart_exclusion valid17 bounds17 h17 misses17 sol
  · exact chart_exclusion valid97 bounds97 h97 misses97 sol
  · exact chart_exclusion valid113 bounds113 h113 misses113 sol
  · exact chart_exclusion valid193 bounds193 h193 misses193 sol
  · exact chart_exclusion valid257 bounds257 h257 misses257 sol
  · exact chart_exclusion valid337 bounds337 h337 misses337 sol
  · exact chart_exclusion valid433 bounds433 h433 misses433 sol
  · exact chart_exclusion valid577 bounds577 h577 misses577 sol
  · exact chart_exclusion valid593 bounds593 h593 misses593 sol
  · exact chart_exclusion valid641 bounds641 h641 misses641 sol
  · exact chart_exclusion valid673 bounds673 h673 misses673 sol
  · exact chart_exclusion valid881 bounds881 h881 misses881 sol
  · exact chart_exclusion valid929 bounds929 h929 misses929 sol
  · exact chart_exclusion valid1153 bounds1153 h1153 misses1153 sol
  · exact chart_exclusion valid1217 bounds1217 h1217 misses1217 sol
  · exact chart_exclusion valid1297 bounds1297 h1297 misses1297 sol
  · exact chart_exclusion valid1409 bounds1409 h1409 misses1409 sol
  · exact chart_exclusion valid1777 bounds1777 h1777 misses1777 sol
  · exact chart_exclusion valid1873 bounds1873 h1873 misses1873 sol
  · exact chart_exclusion valid1889 bounds1889 h1889 misses1889 sol
  · exact chart_exclusion valid2129 bounds2129 h2129 misses2129 sol
  · exact chart_exclusion valid2417 bounds2417 h2417 misses2417 sol
  · exact chart_exclusion valid2657 bounds2657 h2657 misses2657 sol
  · exact chart_exclusion valid2753 bounds2753 h2753 misses2753 sol
  · exact chart_exclusion valid2801 bounds2801 h2801 misses2801 sol
  · exact chart_exclusion valid2833 bounds2833 h2833 misses2833 sol
  · exact chart_exclusion valid2897 bounds2897 h2897 misses2897 sol
  · exact chart_exclusion valid3121 bounds3121 h3121 misses3121 sol
  · exact chart_exclusion valid3137 bounds3137 h3137 misses3137 sol
  · exact chart_exclusion valid3329 bounds3329 h3329 misses3329 sol
  · exact chart_exclusion valid3457 bounds3457 h3457 misses3457 sol
  · exact chart_exclusion valid3697 bounds3697 h3697 misses3697 sol
  · exact chart_exclusion valid4001 bounds4001 h4001 misses4001 sol
  · exact chart_exclusion valid4129 bounds4129 h4129 misses4129 sol
  · exact chart_exclusion valid4177 bounds4177 h4177 misses4177 sol
  · exact chart_exclusion valid4289 bounds4289 h4289 misses4289 sol
  · exact chart_exclusion valid4481 bounds4481 h4481 misses4481 sol
  · exact chart_exclusion valid4561 bounds4561 h4561 misses4561 sol
  · exact chart_exclusion valid4817 bounds4817 h4817 misses4817 sol
  · exact chart_exclusion valid4993 bounds4993 h4993 misses4993 sol
  · exact chart_exclusion valid5281 bounds5281 h5281 misses5281 sol
  · exact chart_exclusion valid6353 bounds6353 h6353 misses6353 sol
  · exact chart_exclusion valid6449 bounds6449 h6449 misses6449 sol
  · exact chart_exclusion valid6481 bounds6481 h6481 misses6481 sol
  · exact chart_exclusion valid6673 bounds6673 h6673 misses6673 sol
  · exact chart_exclusion valid7057 bounds7057 h7057 misses7057 sol
  · exact chart_exclusion valid7489 bounds7489 h7489 misses7489 sol
  · exact chart_exclusion valid7537 bounds7537 h7537 misses7537 sol
  · exact chart_exclusion valid8017 bounds8017 h8017 misses8017 sol
  · exact chart_exclusion valid8081 bounds8081 h8081 misses8081 sol
  · exact chart_exclusion valid8737 bounds8737 h8737 misses8737 sol
  · exact chart_exclusion valid8753 bounds8753 h8753 misses8753 sol
  · exact chart_exclusion valid9281 bounds9281 h9281 misses9281 sol
  · exact chart_exclusion valid9649 bounds9649 h9649 misses9649 sol
  · exact chart_exclusion valid9857 bounds9857 h9857 misses9857 sol
end PrimeQuartic191889

namespace PrimeQuartic191889
def quarticBox17 : QuarticBox := ⟨-2792,3760,804,14460,29732,8009,5809⟩
private def qrMod17 : List ℕ := [3, 7, 11, 2, 23, 31, 19, 37, 5, 43, 47, 59, 41, 29, 13, 61, 53]
private def qrTree17 : ExceptRows := (.node 1567 [3308] (.node 839 [5492] (.node 463 [6620, 14491] (.node 281 [7166, 11943] (.node 179 [7472, 10515] (.node 127 [7628, 9787] (.node 19 [7986] (.node 7 [8022] (.node 3 [8017] (.node 1 [8006, 8023] .empty .empty) .empty) (.node 17 [7958, 8247] (.node 11 [7755] .empty .empty) .empty)) (.node 51 [8145] (.node 39 [7977, 8062] (.node 23 [8076] .empty .empty) .empty) (.node 119 [8230] .empty .empty))) (.node 151 [7556, 7811, 10123] (.node 139 [7592, 9955] (.node 137 [7598, 9927] (.node 131 [7616, 9843] .empty .empty) .empty) (.node 149 [7562, 10095] .empty .empty)) (.node 167 [7508, 10347] (.node 163 [7520, 10291] (.node 157 [7538, 10207] .empty .empty) .empty) (.node 173 [7490, 10431] .empty .empty)))) (.node 229 [7322, 9311, 11215] (.node 197 [7010, 7418, 10767] (.node 191 [7436, 10683] (.node 187 [3691] (.node 181 [7466, 10543] .empty .empty) .empty) (.node 193 [7430, 10711] .empty .empty)) (.node 223 [7340, 11131] (.node 211 [7376, 10963] (.node 199 [7412, 7905, 10795] .empty .empty) .empty) (.node 227 [7328, 11187] .empty .empty))) (.node 257 [7238, 11607] (.node 241 [7286, 11383] (.node 239 [7292, 11355] (.node 233 [7310, 11271] .empty .empty) .empty) (.node 251 [7256, 11523] .empty .empty)) (.node 271 [7196, 11803] (.node 269 [7202, 11775] (.node 263 [7220, 11691] .empty .empty) .empty) (.node 277 [7178, 11887] .empty .empty))))) (.node 383 [6860, 13371] (.node 337 [6998, 12727] (.node 311 [7076, 12363] (.node 293 [7130, 12111] (.node 289 [7142, 12055] (.node 283 [7160, 11971] .empty .empty) .empty) (.node 307 [7088, 12307] .empty .empty)) (.node 323 [7618] (.node 317 [7058, 12447] (.node 313 [7070, 12391] .empty .empty) .empty) (.node 331 [7016, 12643] .empty .empty))) (.node 367 [6908, 13147] (.node 353 [6950, 12951] (.node 349 [6962, 12895] (.node 347 [6968, 12867] .empty .empty) .empty) (.node 359 [6932, 13035] .empty .empty)) (.node 379 [6872, 13315] (.node 373 [6890, 13231] (.node 371 [8137] .empty .empty) .empty) (.node 381 [9025] .empty .empty)))) (.node 421 [6746, 13903] (.node 401 [6806, 13623] (.node 393 [9057] (.node 391 [9148] (.node 389 [6842, 13455] .empty .empty) .empty) (.node 397 [6818, 13567] .empty .empty)) (.node 417 [9121] (.node 411 [9105] (.node 409 [6782, 13735] .empty .empty) .empty) (.node 419 [6752, 13875] .empty .empty))) (.node 447 [9201] (.node 439 [6692, 14155] (.node 433 [6710, 14071] (.node 431 [6716, 14043] .empty .empty) .empty) (.node 443 [6680, 14211] .empty .empty)) (.node 457 [6638, 14407] (.node 453 [9217] (.node 449 [6662, 14295] .empty .empty) .empty) (.node 461 [6626, 14463] .empty .empty)))))) (.node 653 [6050] (.node 569 [6302, 15975] (.node 509 [6482, 15135] (.node 489 [9313] (.node 479 [6572, 14715] (.node 471 [9265] (.node 467 [6608, 14547] .empty .empty) .empty) (.node 487 [6548, 14827] .empty .empty)) (.node 501 [9345] (.node 499 [6512, 7243, 14995] (.node 491 [6536, 14883] .empty .empty) .empty) (.node 503 [6500, 15051] .empty .empty))) (.node 541 [6386, 15583] (.node 523 [6440, 15331] (.node 521 [6446, 15303] (.node 519 [9393] .empty .empty) .empty) (.node 537 [9441] .empty .empty)) (.node 557 [6338, 15807] (.node 547 [6368, 15667] (.node 543 [9457] .empty .empty) .empty) (.node 563 [6320, 15891] .empty .empty)))) (.node 601 [6206] (.node 587 [6248] (.node 577 [6278] (.node 573 [9537] (.node 571 [6296, 16003] .empty .empty) .empty) (.node 579 [9553] .empty .empty)) (.node 597 [9601] (.node 593 [6230] (.node 591 [9585] .empty .empty) .empty) (.node 599 [6212] .empty .empty))) (.node 631 [6116] (.node 617 [6158] (.node 613 [6170] (.node 607 [6188] .empty .empty) .empty) (.node 619 [6152] .empty .empty)) (.node 643 [6080] (.node 641 [6086] (.node 633 [9697] .empty .empty) .empty) (.node 647 [6068] .empty .empty))))) (.node 743 [5780] (.node 691 [5936] (.node 673 [5990] (.node 663 [7465, 8910] (.node 661 [6026] (.node 659 [6032] .empty .empty) .empty) (.node 669 [9793] .empty .empty)) (.node 683 [5960] (.node 681 [9825] (.node 677 [5978] .empty .empty) .empty) (.node 687 [9841] .empty .empty))) (.node 719 [5852] (.node 709 [5882] (.node 701 [5906] (.node 699 [9873] .empty .empty) .empty) (.node 717 [9921] .empty .empty)) (.node 733 [5810] (.node 727 [5828] (.node 723 [9937] .empty .empty) .empty) (.node 739 [5792] .empty .empty)))) (.node 797 [5618] (.node 769 [5702] (.node 757 [5738] (.node 753 [10017] (.node 751 [5756] .empty .empty) .empty) (.node 761 [5726] .empty .empty)) (.node 787 [5648] (.node 773 [5690] (.node 771 [10065] .empty .empty) .empty) (.node 789 [10113] .empty .empty))) (.node 821 [5546] (.node 811 [5576] (.node 809 [5582] (.node 807 [10161] .empty .empty) .empty) (.node 813 [10177] .empty .empty)) (.node 829 [5522] (.node 827 [5528] (.node 823 [5540] .empty .empty) .empty) (.node 831 [10225] .empty .empty))))))) (.node 1201 [4406] (.node 1021 [4946] (.node 933 [10497] (.node 881 [5366] (.node 859 [5432] (.node 853 [5450] (.node 849 [10273] (.node 843 [10257] .empty .empty) .empty) (.node 857 [5438] .empty .empty)) (.node 877 [5378] (.node 867 [10321] (.node 863 [5420] .empty .empty) .empty) (.node 879 [10353] .empty .empty))) (.node 911 [5276] (.node 889 [9660] (.node 887 [5348] (.node 883 [5360] .empty .empty) .empty) (.node 907 [5288] .empty .empty)) (.node 921 [10465] (.node 919 [5252] (.node 917 [9712] .empty .empty) .empty) (.node 929 [5222] .empty .empty)))) (.node 973 [9816] (.node 951 [10545] (.node 941 [5186] (.node 939 [10513] (.node 937 [5198] .empty .empty) .empty) (.node 947 [5168] .empty .empty)) (.node 967 [5108] (.node 959 [9790] (.node 953 [5150] .empty .empty) .empty) (.node 971 [5096] .empty .empty))) (.node 997 [5018] (.node 991 [5036] (.node 983 [5060] (.node 977 [5078] .empty .empty) .empty) (.node 993 [10657] .empty .empty)) (.node 1013 [4970] (.node 1011 [10705] (.node 1009 [4982] .empty .empty) .empty) (.node 1019 [4952] .empty .empty))))) (.node 1101 [10945] (.node 1059 [10833] (.node 1043 [9946] (.node 1039 [4892] (.node 1033 [4910] (.node 1031 [4916] .empty .empty) .empty) (.node 1041 [10785] .empty .empty)) (.node 1051 [4856] (.node 1049 [4862] (.node 1047 [10801] .empty .empty) .empty) (.node 1057 [9972] .empty .empty))) (.node 1087 [4748] (.node 1069 [4802] (.node 1063 [4820] (.node 1061 [4826] .empty .empty) .empty) (.node 1077 [10881] .empty .empty)) (.node 1097 [4718] (.node 1093 [4730] (.node 1091 [4736] .empty .empty) .empty) (.node 1099 [10050] .empty .empty)))) (.node 1151 [4556] (.node 1123 [4640] (.node 1117 [4658] (.node 1109 [4682] (.node 1103 [4700] .empty .empty) .empty) (.node 1119 [10993] .empty .empty)) (.node 1141 [10128] (.node 1137 [11041] (.node 1129 [4622] .empty .empty) .empty) (.node 1149 [11073] .empty .empty))) (.node 1171 [4496] (.node 1167 [11121] (.node 1163 [4520] (.node 1153 [4550] .empty .empty) .empty) (.node 1169 [10180] .empty .empty)) (.node 1191 [11185] (.node 1187 [4448, 12200] (.node 1181 [4466] .empty .empty) .empty) (.node 1193 [4430] .empty .empty)))))) (.node 1381 [3866] (.node 1291 [4136] (.node 1249 [4262] (.node 1223 [4340] (.node 1213 [4370] (.node 1211 [10258] (.node 1203 [11217] .empty .empty) .empty) (.node 1217 [4358] .empty .empty)) (.node 1231 [4316] (.node 1229 [4322] (.node 1227 [11281] .empty .empty) .empty) (.node 1237 [4298] .empty .empty))) (.node 1267 [10362] (.node 1259 [4232] (.node 1257 [11361] (.node 1253 [10336] .empty .empty) .empty) (.node 1263 [11377] .empty .empty)) (.node 1283 [4160] (.node 1279 [4172] (.node 1277 [4178] .empty .empty) .empty) (.node 1289 [4142] .empty .empty)))) (.node 1327 [4028] (.node 1303 [4100] (.node 1299 [11473] (.node 1297 [4118] (.node 1293 [11457] .empty .empty) .empty) (.node 1301 [4106] .empty .empty)) (.node 1319 [4052] (.node 1317 [11521] (.node 1307 [4088] .empty .empty) .empty) (.node 1321 [4046] .empty .empty))) (.node 1361 [3926] (.node 1347 [11601] (.node 1337 [10492] (.node 1329 [11553] .empty .empty) .empty) (.node 1351 [10518] .empty .empty)) (.node 1373 [3890] (.node 1371 [11665] (.node 1367 [3908] .empty .empty) .empty) (.node 1379 [10570] .empty .empty))))) (.node 1477 [10752] (.node 1433 [3710] (.node 1401 [11745] (.node 1393 [10596] (.node 1389 [11713] (.node 1383 [11697] .empty .empty) .empty) (.node 1399 [3812] .empty .empty)) (.node 1427 [3728] (.node 1423 [3740] (.node 1409 [3782] .empty .empty) .empty) (.node 1429 [3722] .empty .empty))) (.node 1453 [3650] (.node 1447 [3668] (.node 1439 [3692] (.node 1437 [11841] .empty .empty) .empty) (.node 1451 [3656] .empty .empty)) (.node 1471 [3596] (.node 1461 [11905] (.node 1459 [3632] .empty .empty) .empty) (.node 1473 [11937] .empty .empty)))) (.node 1523 [3440] (.node 1493 [3530] (.node 1487 [3548] (.node 1483 [3560] (.node 1481 [3566] .empty .empty) .empty) (.node 1489 [3542] .empty .empty)) (.node 1509 [12033] (.node 1499 [3512] (.node 1497 [12001] .empty .empty) .empty) (.node 1511 [3476] .empty .empty))) (.node 1549 [3362] (.node 1539 [8458] (.node 1531 [3416] (.node 1527 [12081] .empty .empty) .empty) (.node 1543 [3380] .empty .empty)) (.node 1561 [10908] (.node 1559 [3332] (.node 1553 [3350] .empty .empty) .empty) (.node 1563 [12177] .empty .empty)))))))) (.node 2333 [1010] (.node 1951 [2156] (.node 1759 [2732] (.node 1667 [3008] (.node 1613 [3170] (.node 1597 [3218] (.node 1579 [3272] (.node 1571 [3296] (.node 1569 [12193] .empty .empty) .empty) (.node 1589 [10960] (.node 1583 [3260] .empty .empty) .empty)) (.node 1607 [3188] (.node 1603 [10986] (.node 1601 [3206] .empty .empty) .empty) (.node 1609 [3182] .empty .empty))) (.node 1631 [11038] (.node 1623 [12337] (.node 1621 [3146] (.node 1619 [3152] .empty .empty) .empty) (.node 1627 [3128] .empty .empty)) (.node 1657 [3038, 4437] (.node 1641 [12385] (.node 1637 [3098] .empty .empty) .empty) (.node 1663 [3020] .empty .empty)))) (.node 1709 [2882] (.node 1689 [12513] (.node 1673 [11116] (.node 1671 [12465] (.node 1669 [3002] .empty .empty) .empty) (.node 1687 [11142] .empty .empty)) (.node 1699 [2912] (.node 1697 [2918] (.node 1693 [2930, 12863] .empty .empty) .empty) (.node 1707 [12561] .empty .empty))) (.node 1733 [2810] (.node 1723 [2840] (.node 1721 [2846] (.node 1713 [12577] .empty .empty) .empty) (.node 1731 [12625] .empty .empty)) (.node 1753 [2750] (.node 1747 [2768] (.node 1741 [2786] .empty .empty) .empty) (.node 1757 [11272] .empty .empty))))) (.node 1861 [2426] (.node 1803 [12817] (.node 1787 [2648] (.node 1779 [12753] (.node 1777 [2678] (.node 1761 [12705] .empty .empty) .empty) (.node 1783 [2660] .empty .empty)) (.node 1799 [11350] (.node 1797 [12801] (.node 1789 [2642] .empty .empty) .empty) (.node 1801 [2606] .empty .empty))) (.node 1839 [12913] (.node 1823 [2540] (.node 1821 [12865] (.node 1811 [2576] .empty .empty) .empty) (.node 1831 [2516] .empty .empty)) (.node 1851 [12945] (.node 1847 [2468] (.node 1841 [11428] .empty .empty) .empty) (.node 1857 [12961] .empty .empty)))) (.node 1901 [2306] (.node 1879 [2372] (.node 1873 [2390] (.node 1871 [2396] (.node 1867 [2408] .empty .empty) .empty) (.node 1877 [2378] .empty .empty)) (.node 1893 [13057] (.node 1889 [2342] (.node 1883 [11506] .empty .empty) .empty) (.node 1897 [11532] .empty .empty))) (.node 1931 [2216] (.node 1923 [13137] (.node 1913 [2270] (.node 1907 [2288] .empty .empty) .empty) (.node 1929 [13153] .empty .empty)) (.node 1941 [13185] (.node 1939 [11610] (.node 1933 [2210] .empty .empty) .empty) (.node 1949 [2162] .empty .empty)))))) (.node 2141 [1586] (.node 2039 [1892] (.node 1997 [2018] (.node 1979 [2072] (.node 1973 [2090] (.node 1967 [11662] (.node 1959 [13233] .empty .empty) .empty) (.node 1977 [13281] .empty .empty)) (.node 1987 [2048] (.node 1983 [13297] (.node 1981 [11688] .empty .empty) .empty) (.node 1993 [2030] .empty .empty))) (.node 2019 [13393] (.node 2011 [1976] (.node 2003 [2000] (.node 1999 [2012] .empty .empty) .empty) (.node 2017 [1958] .empty .empty)) (.node 2029 [1922] (.node 2027 [1928] (.node 2023 [11766] .empty .empty) .empty) (.node 2031 [13425] .empty .empty)))) (.node 2089 [1742] (.node 2069 [1802] (.node 2053 [1850] (.node 2051 [11818] (.node 2049 [13473] .empty .empty) .empty) (.node 2063 [1820] .empty .empty)) (.node 2083 [1760] (.node 2081 [1766] (.node 2073 [13537] .empty .empty) .empty) (.node 2087 [1748] .empty .empty))) (.node 2113 [1670] (.node 2103 [13617] (.node 2101 [3610] (.node 2099 [1712] .empty .empty) .empty) (.node 2111 [1676] .empty .empty)) (.node 2131 [1616] (.node 2129 [1622] (.node 2127 [13681] .empty .empty) .empty) (.node 2137 [1598] .empty .empty))))) (.node 2237 [1298] (.node 2191 [12078] (.node 2159 [1532] (.node 2153 [1550] (.node 2149 [12000] (.node 2143 [1580] .empty .empty) .empty) (.node 2157 [13761] .empty .empty)) (.node 2179 [1472] (.node 2177 [12052] (.node 2161 [1526] .empty .empty) .empty) (.node 2181 [13825] .empty .empty))) (.node 2217 [13921] (.node 2207 [1388] (.node 2203 [1400] (.node 2199 [13873] .empty .empty) .empty) (.node 2213 [1370] .empty .empty)) (.node 2227 [1328] (.node 2221 [1346] (.node 2219 [12130] .empty .empty) .empty) (.node 2229 [13953] .empty .empty)))) (.node 2283 [14097] (.node 2267 [1208] (.node 2251 [1256] (.node 2243 [1280] (.node 2239 [1292] .empty .empty) .empty) (.node 2253 [14017] .empty .empty)) (.node 2273 [1190] (.node 2271 [14065] (.node 2269 [1202] .empty .empty) .empty) (.node 2281 [1166] .empty .empty))) (.node 2309 [1082] (.node 2297 [1118] (.node 2293 [1130] (.node 2287 [1148] .empty .empty) .empty) (.node 2307 [14161] .empty .empty)) (.node 2319 [14193] (.node 2317 [12312] (.node 2311 [1076] .empty .empty) .empty) (.node 2329 [1022] .empty .empty))))))) (.node 2779 [13170] (.node 2517 [14721] (.node 2423 [740] (.node 2377 [878] (.node 2357 [938] (.node 2347 [968] (.node 2341 [986] (.node 2339 [992] .empty .empty) .empty) (.node 2351 [956] .empty .empty)) (.node 2363 [920] (.node 2361 [14305] (.node 2359 [12390] .empty .empty) .empty) (.node 2371 [896] .empty .empty))) (.node 2393 [830] (.node 2389 [842] (.node 2383 [860] (.node 2381 [866] .empty .empty) .empty) (.node 2391 [14385] .empty .empty)) (.node 2413 [5088] (.node 2411 [776] (.node 2399 [812] .empty .empty) .empty) (.node 2417 [758] .empty .empty)))) (.node 2467 [608] (.node 2441 [686] (.node 2433 [14497] (.node 2429 [12520] (.node 2427 [14481] .empty .empty) .empty) (.node 2437 [698] .empty .empty)) (.node 2459 [632] (.node 2447 [668] (.node 2443 [12546] .empty .empty) .empty) (.node 2463 [14577] .empty .empty))) (.node 2481 [14625] (.node 2473 [590] (.node 2471 [12598] (.node 2469 [14593] .empty .empty) .empty) (.node 2477 [578] .empty .empty)) (.node 2503 [500] (.node 2489 [4996] (.node 2487 [14641] .empty .empty) .empty) (.node 2513 [12676] .empty .empty))))) (.node 2611 [12858] (.node 2567 [308, 4643] (.node 2543 [380] (.node 2533 [410] (.node 2531 [416] (.node 2521 [446] .empty .empty) .empty) (.node 2539 [392] .empty .empty)) (.node 2557 [338] (.node 2551 [356] (.node 2549 [362] .empty .empty) .empty) (.node 2559 [14833] .empty .empty))) (.node 2589 [14913] (.node 2577 [14881] (.node 2571 [14865] (.node 2569 [12780] .empty .empty) .empty) (.node 2579 [272] .empty .empty)) (.node 2603 [4858] (.node 2593 [230] (.node 2591 [236] .empty .empty) .empty) (.node 2609 [182] .empty .empty)))) (.node 2657 [38] (.node 2641 [4812] (.node 2631 [15025] (.node 2621 [146] (.node 2617 [158] .empty .empty) .empty) (.node 2633 [110] .empty .empty)) (.node 2649 [15073] (.node 2647 [68] (.node 2643 [15057] .empty .empty) .empty) (.node 2653 [12936] .empty .empty))) (.node 2681 [12988] (.node 2663 [20] (.node 2661 [15105] (.node 2659 [32] .empty .empty) .empty) (.node 2669 [2] .empty .empty)) (.node 2733 [15297] (.node 2723 [13066] (.node 2721 [15265] .empty .empty) .empty) (.node 2757 [15361] .empty .empty)))))) (.node 3629 [3616] (.node 3031 [13638] (.node 2901 [15745] (.node 2831 [4582] (.node 2811 [15505] (.node 2807 [13222] (.node 2787 [15441] .empty .empty) .empty) (.node 2823 [15537] .empty .empty)) (.node 2863 [13326] (.node 2859 [15633] (.node 2841 [15585] .empty .empty) .empty) (.node 2869 [4536] .empty .empty))) (.node 2949 [15873] (.node 2933 [13456] (.node 2931 [15825] (.node 2913 [15777] .empty .empty) .empty) (.node 2947 [13482] .empty .empty)) (.node 2991 [15985] (.node 2983 [4398] (.node 2973 [15937] .empty .empty) .empty) (.node 3017 [13612] .empty .empty)))) (.node 3287 [4030] (.node 3173 [4168] (.node 3101 [13768] (.node 3097 [4260] (.node 3073 [13716] .empty .empty) .empty) (.node 3143 [13846] .empty .empty)) (.node 3241 [14028] (.node 3227 [14002] (.node 3199 [13950] .empty .empty) .empty) (.node 3269 [14080] .empty .empty))) (.node 3437 [14392] (.node 3401 [3892] (.node 3383 [6241] (.node 3353 [14236] .empty .empty) .empty) (.node 3409 [14340] .empty .empty)) (.node 3521 [14548] (.node 3493 [14496] (.node 3439 [3846] .empty .empty) .empty) (.node 3563 [14626] .empty .empty))))) (.node 4291 [15978] (.node 3983 [15406] (.node 3781 [3432] (.node 3667 [3570] (.node 3661 [14808] (.node 3647 [14782] .empty .empty) .empty) (.node 3743 [3478] .empty .empty)) (.node 3899 [15250] (.node 3829 [15120] (.node 3787 [15042] .empty .empty) .empty) (.node 3941 [15328] .empty .empty))) (.node 4151 [15718] (.node 4039 [15510] (.node 4009 [3156] (.node 3997 [15432] .empty .empty) .empty) (.node 4109 [15640] .empty .empty)) (.node 4237 [2880] (.node 4207 [15822] (.node 4193 [15796] .empty .empty) .empty) (.node 4249 [15900] .empty .empty)))) (.node 5109 [3817, 14952] (.node 4579 [2466] (.node 4427 [2650] (.node 4351 [2742] (.node 4313 [2788] .empty .empty) .empty) (.node 4541 [2512] .empty .empty)) (.node 4953 [3945, 14740] (.node 4883 [2098] (.node 4769 [2236] .empty .empty) .empty) (.node 4997 [1960] .empty .empty))) (.node 5343 [3625, 15270] (.node 5263 [1638] (.node 5149 [1776] (.node 5111 [1822] .empty .empty) .empty) (.node 5339 [1546] .empty .empty)) (.node 5491 [1362] (.node 5421 [3561, 15376] (.node 5377 [1500] .empty .empty) .empty) (.node 5567 [1270] .empty .empty)))))))))
def quarticExceptions17 : List (ℕ×ℕ) := [(1,8006),(1,8023),(3,8017),(7,8022),(11,7755),(17,7958),(17,8247),(19,7986),(23,8076),(39,7977),(39,8062),(51,8145),(119,8230),(127,7628),(127,9787),(131,7616),(131,9843),(137,7598),(137,9927),(139,7592),(139,9955),(149,7562),(149,10095),(151,7556),(151,7811),(151,10123),(157,7538),(157,10207),(163,7520),(163,10291),(167,7508),(167,10347),(173,7490),(173,10431),(179,7472),(179,10515),(181,7466),(181,10543),(187,3691),(191,7436),(191,10683),(193,7430),(193,10711),(197,7010),(197,7418),(197,10767),(199,7412),(199,7905),(199,10795),(211,7376),(211,10963),(223,7340),(223,11131),(227,7328),(227,11187),(229,7322),(229,9311),(229,11215),(233,7310),(233,11271),(239,7292),(239,11355),(241,7286),(241,11383),(251,7256),(251,11523),(257,7238),(257,11607),(263,7220),(263,11691),(269,7202),(269,11775),(271,7196),(271,11803),(277,7178),(277,11887),(281,7166),(281,11943),(283,7160),(283,11971),(289,7142),(289,12055),(293,7130),(293,12111),(307,7088),(307,12307),(311,7076),(311,12363),(313,7070),(313,12391),(317,7058),(317,12447),(323,7618),(331,7016),(331,12643),(337,6998),(337,12727),(347,6968),(347,12867),(349,6962),(349,12895),(353,6950),(353,12951),(359,6932),(359,13035),(367,6908),(367,13147),(371,8137),(373,6890),(373,13231),(379,6872),(379,13315),(381,9025),(383,6860),(383,13371),(389,6842),(389,13455),(391,9148),(393,9057),(397,6818),(397,13567),(401,6806),(401,13623),(409,6782),(409,13735),(411,9105),(417,9121),(419,6752),(419,13875),(421,6746),(421,13903),(431,6716),(431,14043),(433,6710),(433,14071),(439,6692),(439,14155),(443,6680),(443,14211),(447,9201),(449,6662),(449,14295),(453,9217),(457,6638),(457,14407),(461,6626),(461,14463),(463,6620),(463,14491),(467,6608),(467,14547),(471,9265),(479,6572),(479,14715),(487,6548),(487,14827),(489,9313),(491,6536),(491,14883),(499,6512),(499,7243),(499,14995),(501,9345),(503,6500),(503,15051),(509,6482),(509,15135),(519,9393),(521,6446),(521,15303),(523,6440),(523,15331),(537,9441),(541,6386),(541,15583),(543,9457),(547,6368),(547,15667),(557,6338),(557,15807),(563,6320),(563,15891),(569,6302),(569,15975),(571,6296),(571,16003),(573,9537),(577,6278),(579,9553),(587,6248),(591,9585),(593,6230),(597,9601),(599,6212),(601,6206),(607,6188),(613,6170),(617,6158),(619,6152),(631,6116),(633,9697),(641,6086),(643,6080),(647,6068),(653,6050),(659,6032),(661,6026),(663,7465),(663,8910),(669,9793),(673,5990),(677,5978),(681,9825),(683,5960),(687,9841),(691,5936),(699,9873),(701,5906),(709,5882),(717,9921),(719,5852),(723,9937),(727,5828),(733,5810),(739,5792),(743,5780),(751,5756),(753,10017),(757,5738),(761,5726),(769,5702),(771,10065),(773,5690),(787,5648),(789,10113),(797,5618),(807,10161),(809,5582),(811,5576),(813,10177),(821,5546),(823,5540),(827,5528),(829,5522),(831,10225),(839,5492),(843,10257),(849,10273),(853,5450),(857,5438),(859,5432),(863,5420),(867,10321),(877,5378),(879,10353),(881,5366),(883,5360),(887,5348),(889,9660),(907,5288),(911,5276),(917,9712),(919,5252),(921,10465),(929,5222),(933,10497),(937,5198),(939,10513),(941,5186),(947,5168),(951,10545),(953,5150),(959,9790),(967,5108),(971,5096),(973,9816),(977,5078),(983,5060),(991,5036),(993,10657),(997,5018),(1009,4982),(1011,10705),(1013,4970),(1019,4952),(1021,4946),(1031,4916),(1033,4910),(1039,4892),(1041,10785),(1043,9946),(1047,10801),(1049,4862),(1051,4856),(1057,9972),(1059,10833),(1061,4826),(1063,4820),(1069,4802),(1077,10881),(1087,4748),(1091,4736),(1093,4730),(1097,4718),(1099,10050),(1101,10945),(1103,4700),(1109,4682),(1117,4658),(1119,10993),(1123,4640),(1129,4622),(1137,11041),(1141,10128),(1149,11073),(1151,4556),(1153,4550),(1163,4520),(1167,11121),(1169,10180),(1171,4496),(1181,4466),(1187,4448),(1187,12200),(1191,11185),(1193,4430),(1201,4406),(1203,11217),(1211,10258),(1213,4370),(1217,4358),(1223,4340),(1227,11281),(1229,4322),(1231,4316),(1237,4298),(1249,4262),(1253,10336),(1257,11361),(1259,4232),(1263,11377),(1267,10362),(1277,4178),(1279,4172),(1283,4160),(1289,4142),(1291,4136),(1293,11457),(1297,4118),(1299,11473),(1301,4106),(1303,4100),(1307,4088),(1317,11521),(1319,4052),(1321,4046),(1327,4028),(1329,11553),(1337,10492),(1347,11601),(1351,10518),(1361,3926),(1367,3908),(1371,11665),(1373,3890),(1379,10570),(1381,3866),(1383,11697),(1389,11713),(1393,10596),(1399,3812),(1401,11745),(1409,3782),(1423,3740),(1427,3728),(1429,3722),(1433,3710),(1437,11841),(1439,3692),(1447,3668),(1451,3656),(1453,3650),(1459,3632),(1461,11905),(1471,3596),(1473,11937),(1477,10752),(1481,3566),(1483,3560),(1487,3548),(1489,3542),(1493,3530),(1497,12001),(1499,3512),(1509,12033),(1511,3476),(1523,3440),(1527,12081),(1531,3416),(1539,8458),(1543,3380),(1549,3362),(1553,3350),(1559,3332),(1561,10908),(1563,12177),(1567,3308),(1569,12193),(1571,3296),(1579,3272),(1583,3260),(1589,10960),(1597,3218),(1601,3206),(1603,10986),(1607,3188),(1609,3182),(1613,3170),(1619,3152),(1621,3146),(1623,12337),(1627,3128),(1631,11038),(1637,3098),(1641,12385),(1657,3038),(1657,4437),(1663,3020),(1667,3008),(1669,3002),(1671,12465),(1673,11116),(1687,11142),(1689,12513),(1693,2930),(1693,12863),(1697,2918),(1699,2912),(1707,12561),(1709,2882),(1713,12577),(1721,2846),(1723,2840),(1731,12625),(1733,2810),(1741,2786),(1747,2768),(1753,2750),(1757,11272),(1759,2732),(1761,12705),(1777,2678),(1779,12753),(1783,2660),(1787,2648),(1789,2642),(1797,12801),(1799,11350),(1801,2606),(1803,12817),(1811,2576),(1821,12865),(1823,2540),(1831,2516),(1839,12913),(1841,11428),(1847,2468),(1851,12945),(1857,12961),(1861,2426),(1867,2408),(1871,2396),(1873,2390),(1877,2378),(1879,2372),(1883,11506),(1889,2342),(1893,13057),(1897,11532),(1901,2306),(1907,2288),(1913,2270),(1923,13137),(1929,13153),(1931,2216),(1933,2210),(1939,11610),(1941,13185),(1949,2162),(1951,2156),(1959,13233),(1967,11662),(1973,2090),(1977,13281),(1979,2072),(1981,11688),(1983,13297),(1987,2048),(1993,2030),(1997,2018),(1999,2012),(2003,2000),(2011,1976),(2017,1958),(2019,13393),(2023,11766),(2027,1928),(2029,1922),(2031,13425),(2039,1892),(2049,13473),(2051,11818),(2053,1850),(2063,1820),(2069,1802),(2073,13537),(2081,1766),(2083,1760),(2087,1748),(2089,1742),(2099,1712),(2101,3610),(2103,13617),(2111,1676),(2113,1670),(2127,13681),(2129,1622),(2131,1616),(2137,1598),(2141,1586),(2143,1580),(2149,12000),(2153,1550),(2157,13761),(2159,1532),(2161,1526),(2177,12052),(2179,1472),(2181,13825),(2191,12078),(2199,13873),(2203,1400),(2207,1388),(2213,1370),(2217,13921),(2219,12130),(2221,1346),(2227,1328),(2229,13953),(2237,1298),(2239,1292),(2243,1280),(2251,1256),(2253,14017),(2267,1208),(2269,1202),(2271,14065),(2273,1190),(2281,1166),(2283,14097),(2287,1148),(2293,1130),(2297,1118),(2307,14161),(2309,1082),(2311,1076),(2317,12312),(2319,14193),(2329,1022),(2333,1010),(2339,992),(2341,986),(2347,968),(2351,956),(2357,938),(2359,12390),(2361,14305),(2363,920),(2371,896),(2377,878),(2381,866),(2383,860),(2389,842),(2391,14385),(2393,830),(2399,812),(2411,776),(2413,5088),(2417,758),(2423,740),(2427,14481),(2429,12520),(2433,14497),(2437,698),(2441,686),(2443,12546),(2447,668),(2459,632),(2463,14577),(2467,608),(2469,14593),(2471,12598),(2473,590),(2477,578),(2481,14625),(2487,14641),(2489,4996),(2503,500),(2513,12676),(2517,14721),(2521,446),(2531,416),(2533,410),(2539,392),(2543,380),(2549,362),(2551,356),(2557,338),(2559,14833),(2567,308),(2567,4643),(2569,12780),(2571,14865),(2577,14881),(2579,272),(2589,14913),(2591,236),(2593,230),(2603,4858),(2609,182),(2611,12858),(2617,158),(2621,146),(2631,15025),(2633,110),(2641,4812),(2643,15057),(2647,68),(2649,15073),(2653,12936),(2657,38),(2659,32),(2661,15105),(2663,20),(2669,2),(2681,12988),(2721,15265),(2723,13066),(2733,15297),(2757,15361),(2779,13170),(2787,15441),(2807,13222),(2811,15505),(2823,15537),(2831,4582),(2841,15585),(2859,15633),(2863,13326),(2869,4536),(2901,15745),(2913,15777),(2931,15825),(2933,13456),(2947,13482),(2949,15873),(2973,15937),(2983,4398),(2991,15985),(3017,13612),(3031,13638),(3073,13716),(3097,4260),(3101,13768),(3143,13846),(3173,4168),(3199,13950),(3227,14002),(3241,14028),(3269,14080),(3287,4030),(3353,14236),(3383,6241),(3401,3892),(3409,14340),(3437,14392),(3439,3846),(3493,14496),(3521,14548),(3563,14626),(3629,3616),(3647,14782),(3661,14808),(3667,3570),(3743,3478),(3781,3432),(3787,15042),(3829,15120),(3899,15250),(3941,15328),(3983,15406),(3997,15432),(4009,3156),(4039,15510),(4109,15640),(4151,15718),(4193,15796),(4207,15822),(4237,2880),(4249,15900),(4291,15978),(4313,2788),(4351,2742),(4427,2650),(4541,2512),(4579,2466),(4769,2236),(4883,2098),(4953,3945),(4953,14740),(4997,1960),(5109,3817),(5109,14952),(5111,1822),(5149,1776),(5263,1638),(5339,1546),(5343,3625),(5343,15270),(5377,1500),(5421,3561),(5421,15376),(5491,1362),(5567,1270)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof17_0 : PLift (sparseRange quarticBox17 qrMod17 qrTree17 0 1024=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof17_1 : PLift (sparseRange quarticBox17 qrMod17 qrTree17 1024 1024=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof17_2 : PLift (sparseRange quarticBox17 qrMod17 qrTree17 2048 1024=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof17_3 : PLift (sparseRange quarticBox17 qrMod17 qrTree17 3072 1024=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof17_4 : PLift (sparseRange quarticBox17 qrMod17 qrTree17 4096 1024=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof17_5 : PLift (sparseRange quarticBox17 qrMod17 qrTree17 5120 690=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_17 {m n : ℤ} (hm : |m|≤(8009:ℤ)) (hn : 0≤n)
    (hv : n≤(5809:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox17.eval m n=z^2 ∨ quarticBox17.eval m n= -(z^2)) :
    (n.toNat,(m+(8009:ℤ)).toNat) ∈ quarticExceptions17 := by
  have hp : ∀ q∈qrMod17, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox17.U:ℤ)).toNat) ∈ qrTree17.flat
  by_cases h0 : n.toNat < 1024
  · exact sparseRange_sound hp hm hn (by omega) (by omega) hc hs qrProof17_0.down
  by_cases h1 : n.toNat < 2048
  · exact sparseRange_sound hp hm hn (by omega) (by omega) hc hs qrProof17_1.down
  by_cases h2 : n.toNat < 3072
  · exact sparseRange_sound hp hm hn (by omega) (by omega) hc hs qrProof17_2.down
  by_cases h3 : n.toNat < 4096
  · exact sparseRange_sound hp hm hn (by omega) (by omega) hc hs qrProof17_3.down
  by_cases h4 : n.toNat < 5120
  · exact sparseRange_sound hp hm hn (by omega) (by omega) hc hs qrProof17_4.down
  exact sparseRange_sound hp hm hn (by omega) (by omega) hc hs qrProof17_5.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox97 : QuarticBox := ⟨501,-719372,1029822,-19042028,8602081,4023,788⟩
private def qrMod97 : List ℕ := [13, 7, 2, 19, 23, 11, 17, 31, 37, 5, 61, 43, 47, 59, 67, 73, 3, 41, 53, 89, 79, 29, 71, 83, 101, 103, 107, 109, 113]
private def qrTree97 : ExceptRows := (.node 519 [5234] (.node 393 [4940] (.node 71 [2087] (.node 11 [4178] (.node 3 [4030, 6358] .empty .empty) (.node 57 [3865] .empty .empty)) (.node 355 [1327] (.node 291 [4702] .empty .empty) (.node 381 [4912] .empty .empty))) (.node 453 [5080] (.node 417 [4996] (.node 411 [4982] .empty .empty) (.node 447 [5066] .empty .empty)) (.node 489 [5164] (.node 471 [5122] .empty .empty) (.node 501 [5192] .empty .empty)))) (.node 669 [5584] (.node 579 [5374] (.node 543 [5290] (.node 537 [5276] .empty .empty) (.node 573 [5360] .empty .empty)) (.node 597 [5416] (.node 591 [5402] .empty .empty) (.node 633 [5500] .empty .empty))) (.node 717 [5696] (.node 687 [5626] (.node 681 [5612] .empty .empty) (.node 699 [5654] .empty .empty)) (.node 753 [5780] (.node 723 [5710] .empty .empty) (.node 771 [5822] .empty .empty)))))
def quarticExceptions97 : List (ℕ×ℕ) := [(3,4030),(3,6358),(11,4178),(57,3865),(71,2087),(291,4702),(355,1327),(381,4912),(393,4940),(411,4982),(417,4996),(447,5066),(453,5080),(471,5122),(489,5164),(501,5192),(519,5234),(537,5276),(543,5290),(573,5360),(579,5374),(591,5402),(597,5416),(633,5500),(669,5584),(681,5612),(687,5626),(699,5654),(717,5696),(723,5710),(753,5780),(771,5822)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof97_0 : PLift (sieveRange quarticBox97 qrMod97 qrTree97 0 789=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_97 {m n : ℤ} (hm : |m|≤(4023:ℤ)) (hn : 0≤n)
    (hv : n≤(788:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox97.eval m n=z^2 ∨ quarticBox97.eval m n= -(z^2)) :
    (n.toNat,(m+(4023:ℤ)).toNat) ∈ quarticExceptions97 := by
  have hp : ∀ q∈qrMod97, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox97.U:ℤ)).toNat) ∈ qrTree97.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof97_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox113 : QuarticBox := ⟨553006,-4855152,11686272,-19189168,6479186,2474,1121⟩
private def qrMod113 : List ℕ := [3, 16, 2, 19, 23, 17, 49, 41, 11, 31, 43, 37, 5, 47, 61, 13, 59, 73, 53, 71, 29, 7, 97, 67, 83, 79, 89]
private def qrTree113 : ExceptRows := (.node 121 [2503] (.node 13 [2507] (.node 3 [2499] .empty .empty) .empty) (.node 767 [2839] (.node 175 [2727] .empty .empty) .empty))
def quarticExceptions113 : List (ℕ×ℕ) := [(3,2499),(13,2507),(121,2503),(175,2727),(767,2839)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof113_0 : PLift (sieveRange quarticBox113 qrMod113 qrTree113 0 1122=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_113 {m n : ℤ} (hm : |m|≤(2474:ℤ)) (hn : 0≤n)
    (hv : n≤(1121:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox113.eval m n=z^2 ∨ quarticBox113.eval m n= -(z^2)) :
    (n.toNat,(m+(2474:ℤ)).toNat) ∈ quarticExceptions113 := by
  have hp : ∀ q∈qrMod113, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox113.U:ℤ)).toNat) ∈ qrTree113.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof113_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox193 : QuarticBox := ⟨-5603526,-39559768,-74431332,-82996696,-27203184,1548,1141⟩
private def qrMod193 : List ℕ := [13, 9, 11, 16, 2, 19, 17, 23, 49, 31, 53, 37, 47, 5, 43, 59, 41, 73, 3, 97, 7, 29]
private def qrTree193 : ExceptRows := (.node 133 [1026] (.node 59 [1656] (.node 27 [1532] .empty .empty) .empty) (.node 639 [1298] .empty .empty))
def quarticExceptions193 : List (ℕ×ℕ) := [(27,1532),(59,1656),(133,1026),(639,1298)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof193_0 : PLift (sieveRange quarticBox193 qrMod193 qrTree193 0 1142=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_193 {m n : ℤ} (hm : |m|≤(1548:ℤ)) (hn : 0≤n)
    (hv : n≤(1141:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox193.eval m n=z^2 ∨ quarticBox193.eval m n= -(z^2)) :
    (n.toNat,(m+(1548:ℤ)).toNat) ∈ quarticExceptions193 := by
  have hp : ∀ q∈qrMod193, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox193.U:ℤ)).toNat) ∈ qrTree193.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof193_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox257 : QuarticBox := ⟨5168504,-50851760,68757828,-131526676,24295928,1234,741⟩
private def qrMod257 : List ℕ := [3, 17, 7, 29, 2, 19, 11, 23, 31, 53, 47, 43, 37, 5, 67, 61, 41, 71, 13, 59, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]
private def qrTree257 : ExceptRows := (.node 655 [2020] (.node 63 [1361] (.node 5 [1240] .empty .empty) (.node 635 [1996] .empty .empty)) (.node 695 [2068] (.node 685 [2056] .empty .empty) .empty))
def quarticExceptions257 : List (ℕ×ℕ) := [(5,1240),(63,1361),(635,1996),(655,2020),(685,2056),(695,2068)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof257_0 : PLift (sieveRange quarticBox257 qrMod257 qrTree257 0 742=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_257 {m n : ℤ} (hm : |m|≤(1234:ℤ)) (hn : 0≤n)
    (hv : n≤(741:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox257.eval m n=z^2 ∨ quarticBox257.eval m n= -(z^2)) :
    (n.toNat,(m+(1234:ℤ)).toNat) ∈ quarticExceptions257 := by
  have hp : ∀ q∈qrMod257, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox257.U:ℤ)).toNat) ∈ qrTree257.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof257_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox337 : QuarticBox := ⟨-250896,-31614004,-56838564,-785380912,-314177208,1525,308⟩
private def qrMod337 : List ℕ := [11, 2, 19, 23, 37, 41, 31, 17, 53, 5, 7, 47, 43, 29, 59, 13, 67, 3, 71, 73, 89, 61, 79, 83]
private def qrTree337 : ExceptRows := (.node 64 [1602] (.node 1 [1542] .empty .empty) .empty)
def quarticExceptions337 : List (ℕ×ℕ) := [(1,1542),(64,1602)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof337_0 : PLift (sieveRange quarticBox337 qrMod337 qrTree337 0 309=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_337 {m n : ℤ} (hm : |m|≤(1525:ℤ)) (hn : 0≤n)
    (hv : n≤(308:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox337.eval m n=z^2 ∨ quarticBox337.eval m n= -(z^2)) :
    (n.toNat,(m+(1525:ℤ)).toNat) ∈ quarticExceptions337 := by
  have hp : ∀ q∈qrMod337, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox337.U:ℤ)).toNat) ∈ qrTree337.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof337_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox433 : QuarticBox := ⟨4898092,-295112972,6633040236,-66617705744,249513382824,4293,281⟩
private def qrMod433 : List ℕ := [9, 17, 7, 16, 2, 19, 23, 41, 37, 11, 31, 43, 47, 5, 29, 61, 79, 59, 73, 13, 3, 97, 53]
private def qrTree433 : ExceptRows := (.node 27 [4520] (.node 17 [4468] .empty .empty) (.node 223 [8538] .empty .empty))
def quarticExceptions433 : List (ℕ×ℕ) := [(17,4468),(27,4520),(223,8538)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof433_0 : PLift (sieveRange quarticBox433 qrMod433 qrTree433 0 282=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_433 {m n : ℤ} (hm : |m|≤(4293:ℤ)) (hn : 0≤n)
    (hv : n≤(281:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox433.eval m n=z^2 ∨ quarticBox433.eval m n= -(z^2)) :
    (n.toNat,(m+(4293:ℤ)).toNat) ∈ quarticExceptions433 := by
  have hp : ∀ q∈qrMod433, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox433.U:ℤ)).toNat) ∈ qrTree433.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof433_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox577 : QuarticBox := ⟨-159347534,-760860512,-692419584,-972701024,15946158,588,481⟩
private def qrMod577 : List ℕ := [13, 9, 17, 7, 16, 2, 19, 11, 23, 31, 43, 47, 37, 67, 29, 71, 61, 5]
private def qrTree577 : ExceptRows := (.node 25 [785] .empty .empty)
def quarticExceptions577 : List (ℕ×ℕ) := [(25,785)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof577_0 : PLift (sieveRange quarticBox577 qrMod577 qrTree577 0 482=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_577 {m n : ℤ} (hm : |m|≤(588:ℤ)) (hn : 0≤n)
    (hv : n≤(481:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox577.eval m n=z^2 ∨ quarticBox577.eval m n= -(z^2)) :
    (n.toNat,(m+(588:ℤ)).toNat) ∈ quarticExceptions577 := by
  have hp : ∀ q∈qrMod577, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox577.U:ℤ)).toNat) ∈ qrTree577.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof577_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox593 : QuarticBox := ⟨1913671,-155861528,394891752,-4907648032,2245920916,1088,194⟩
private def qrMod593 : List ℕ := [13, 3, 7, 11, 29, 16, 2, 37, 23, 19, 43, 47, 5, 31, 53, 73, 71, 41]
private def qrTree593 : ExceptRows := (.node 2 [1185] .empty .empty)
def quarticExceptions593 : List (ℕ×ℕ) := [(2,1185)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof593_0 : PLift (sieveRange quarticBox593 qrMod593 qrTree593 0 195=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_593 {m n : ℤ} (hm : |m|≤(1088:ℤ)) (hn : 0≤n)
    (hv : n≤(194:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox593.eval m n=z^2 ∨ quarticBox593.eval m n= -(z^2)) :
    (n.toNat,(m+(1088:ℤ)).toNat) ∈ quarticExceptions593 := by
  have hp : ∀ q∈qrMod593, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox593.U:ℤ)).toNat) ∈ qrTree593.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof593_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox641 : QuarticBox := ⟨-69064655,-841883288,-2732994816,-5251461616,-2973678500,831,356⟩
private def qrMod641 : List ℕ := [25, 3, 16, 2, 19, 23, 37, 31, 43, 53, 47, 29, 17, 41, 5, 71, 7, 11, 13, 79]
private def qrTree641 : ExceptRows := (.node 59 [1231] (.node 7 [835] .empty .empty) .empty)
def quarticExceptions641 : List (ℕ×ℕ) := [(7,835),(59,1231)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof641_0 : PLift (sieveRange quarticBox641 qrMod641 qrTree641 0 357=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_641 {m n : ℤ} (hm : |m|≤(831:ℤ)) (hn : 0≤n)
    (hv : n≤(356:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox641.eval m n=z^2 ∨ quarticBox641.eval m n= -(z^2)) :
    (n.toNat,(m+(831:ℤ)).toNat) ∈ quarticExceptions641 := by
  have hp : ∀ q∈qrMod641, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox641.U:ℤ)).toNat) ∈ qrTree641.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof641_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox673 : QuarticBox := ⟨37755466,-722477464,1949425548,-4307100904,2372996976,697,319⟩
private def qrMod673 : List ℕ := [9, 11, 16, 2, 29, 19, 17, 49, 23, 31, 5, 37, 43, 47, 59, 67, 71, 3, 7, 97, 13]
private def qrTree673 : ExceptRows := (.node 3 [747] .empty .empty)
def quarticExceptions673 : List (ℕ×ℕ) := [(3,747)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof673_0 : PLift (sieveRange quarticBox673 qrMod673 qrTree673 0 320=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_673 {m n : ℤ} (hm : |m|≤(697:ℤ)) (hn : 0≤n)
    (hv : n≤(319:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox673.eval m n=z^2 ∨ quarticBox673.eval m n= -(z^2)) :
    (n.toNat,(m+(697:ℤ)).toNat) ∈ quarticExceptions673 := by
  have hp : ∀ q∈qrMod673, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox673.U:ℤ)).toNat) ∈ qrTree673.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof673_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox881 : QuarticBox := ⟨-629935982,-4025134392,-6724264404,-6843112088,-1980861376,463,374⟩
private def qrMod881 : List ℕ := [5, 3, 7, 16, 2, 23, 17, 41, 11, 19, 53, 37, 61, 31, 59, 29, 67, 13]
private def qrTree881 : ExceptRows := (.node 17 [453] .empty .empty)
def quarticExceptions881 : List (ℕ×ℕ) := [(17,453)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof881_0 : PLift (sieveRange quarticBox881 qrMod881 qrTree881 0 375=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_881 {m n : ℤ} (hm : |m|≤(463:ℤ)) (hn : 0≤n)
    (hv : n≤(374:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox881.eval m n=z^2 ∨ quarticBox881.eval m n= -(z^2)) :
    (n.toNat,(m+(463:ℤ)).toNat) ∈ quarticExceptions881 := by
  have hp : ∀ q∈qrMod881, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox881.U:ℤ)).toNat) ∈ qrTree881.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof881_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox929 : QuarticBox := ⟨1629598232,-7168687120,10260910788,-7926770900,1755628172,389,328⟩
private def qrMod929 : List ℕ := [13, 5, 3, 7, 29, 16, 2, 11, 17, 23, 19, 31, 61, 37, 71, 43]
private def qrTree929 : ExceptRows := .empty
def quarticExceptions929 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof929_0 : PLift (sieveRange quarticBox929 qrMod929 qrTree929 0 329=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_929 {m n : ℤ} (hm : |m|≤(389:ℤ)) (hn : 0≤n)
    (hv : n≤(328:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox929.eval m n=z^2 ∨ quarticBox929.eval m n= -(z^2)) :
    (n.toNat,(m+(389:ℤ)).toNat) ∈ quarticExceptions929 := by
  have hp : ∀ q∈qrMod929, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox929.U:ℤ)).toNat) ∈ qrTree929.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof929_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox1153 : QuarticBox := ⟨3101745832,-3961928052,1896984468,-325045200,-3022793224,332,246⟩
private def qrMod1153 : List ℕ := [9, 7, 16, 2, 29, 19, 11, 41, 17, 31, 37, 5, 13, 23, 47, 73, 79, 3]
private def qrTree1153 : ExceptRows := (.node 26 [249] .empty .empty)
def quarticExceptions1153 : List (ℕ×ℕ) := [(26,249)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof1153_0 : PLift (sieveRange quarticBox1153 qrMod1153 qrTree1153 0 247=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_1153 {m n : ℤ} (hm : |m|≤(332:ℤ)) (hn : 0≤n)
    (hv : n≤(246:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox1153.eval m n=z^2 ∨ quarticBox1153.eval m n= -(z^2)) :
    (n.toNat,(m+(332:ℤ)).toNat) ∈ quarticExceptions1153 := by
  have hp : ∀ q∈qrMod1153, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox1153.U:ℤ)).toNat) ∈ qrTree1153.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof1153_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox1217 : QuarticBox := ⟨-3800189923,1903352568,1031714688,-3906615920,3932285836,300,270⟩
private def qrMod1217 : List ℕ := [13, 3, 7, 11, 29, 16, 2, 23, 17, 19, 53, 59, 5, 31, 41]
private def qrTree1217 : ExceptRows := .empty
def quarticExceptions1217 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof1217_0 : PLift (sieveRange quarticBox1217 qrMod1217 qrTree1217 0 271=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_1217 {m n : ℤ} (hm : |m|≤(300:ℤ)) (hn : 0≤n)
    (hv : n≤(270:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox1217.eval m n=z^2 ∨ quarticBox1217.eval m n= -(z^2)) :
    (n.toNat,(m+(300:ℤ)).toNat) ∈ quarticExceptions1217 := by
  have hp : ∀ q∈qrMod1217, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox1217.U:ℤ)).toNat) ∈ qrTree1217.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof1217_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox1297 : QuarticBox := ⟨314079,-174262468,5859475794,-524613736516,3032858419707,1928,35⟩
private def qrMod1297 : List ℕ := [9, 11, 16, 2, 49, 19, 23, 31, 17, 43, 5, 47, 13, 59, 61, 53, 67, 3, 7]
private def qrTree1297 : ExceptRows := (.node 2 [1941] .empty .empty)
def quarticExceptions1297 : List (ℕ×ℕ) := [(2,1941)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof1297_0 : PLift (sieveRange quarticBox1297 qrMod1297 qrTree1297 0 36=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_1297 {m n : ℤ} (hm : |m|≤(1928:ℤ)) (hn : 0≤n)
    (hv : n≤(35:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox1297.eval m n=z^2 ∨ quarticBox1297.eval m n= -(z^2)) :
    (n.toNat,(m+(1928:ℤ)).toNat) ∈ quarticExceptions1297 := by
  have hp : ∀ q∈qrMod1297, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox1297.U:ℤ)).toNat) ∈ qrTree1297.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof1297_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox1409 : QuarticBox := ⟨28038773,-3204558464,-1098825600,-38895834688,-8498905972,482,138⟩
private def qrMod1409 : List ℕ := [13, 5, 3, 16, 2, 19, 23, 49, 11, 31, 47, 53, 17, 41, 59]
private def qrTree1409 : ExceptRows := .empty
def quarticExceptions1409 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof1409_0 : PLift (sieveRange quarticBox1409 qrMod1409 qrTree1409 0 139=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_1409 {m n : ℤ} (hm : |m|≤(482:ℤ)) (hn : 0≤n)
    (hv : n≤(138:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox1409.eval m n=z^2 ∨ quarticBox1409.eval m n= -(z^2)) :
    (n.toNat,(m+(482:ℤ)).toNat) ∈ quarticExceptions1409 := by
  have hp : ∀ q∈qrMod1409, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox1409.U:ℤ)).toNat) ∈ qrTree1409.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof1409_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox1777 : QuarticBox := ⟨319413991,-10041953420,25638559962,-77604984236,44150782107,312,121⟩
private def qrMod1777 : List ℕ := [9, 7, 11, 16, 2, 19, 17, 31, 23, 37, 43, 5, 53, 3, 67, 71]
private def qrTree1777 : ExceptRows := (.node 20 [481] .empty .empty)
def quarticExceptions1777 : List (ℕ×ℕ) := [(20,481)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof1777_0 : PLift (sieveRange quarticBox1777 qrMod1777 qrTree1777 0 122=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_1777 {m n : ℤ} (hm : |m|≤(312:ℤ)) (hn : 0≤n)
    (hv : n≤(121:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox1777.eval m n=z^2 ∨ quarticBox1777.eval m n= -(z^2)) :
    (n.toNat,(m+(312:ℤ)).toNat) ∈ quarticExceptions1777 := by
  have hp : ∀ q∈qrMod1777, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox1777.U:ℤ)).toNat) ∈ qrTree1777.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof1777_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox1873 : QuarticBox := ⟨-111121654,-4936465816,-37477572612,-266299375768,-350060754576,619,85⟩
private def qrMod1873 : List ℕ := [9, 16, 2, 23, 19, 17, 31, 11, 47, 53, 43, 37, 29, 59, 41, 5]
private def qrTree1873 : ExceptRows := (.node 31 [569] .empty .empty)
def quarticExceptions1873 : List (ℕ×ℕ) := [(31,569)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof1873_0 : PLift (sieveRange quarticBox1873 qrMod1873 qrTree1873 0 86=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_1873 {m n : ℤ} (hm : |m|≤(619:ℤ)) (hn : 0≤n)
    (hv : n≤(85:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox1873.eval m n=z^2 ∨ quarticBox1873.eval m n= -(z^2)) :
    (n.toNat,(m+(619:ℤ)).toNat) ∈ quarticExceptions1873 := by
  have hp : ∀ q∈qrMod1873, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox1873.U:ℤ)).toNat) ∈ qrTree1873.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof1873_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox1889 : QuarticBox := ⟨13644574885,-79144323484,157024743798,-147302215836,49694637257,255,218⟩
private def qrMod1889 : List ℕ := [25, 3, 7, 29, 11, 31, 16, 19, 37, 2, 53, 5, 61, 23]
private def qrTree1889 : ExceptRows := .empty
def quarticExceptions1889 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof1889_0 : PLift (sieveRange quarticBox1889 qrMod1889 qrTree1889 0 219=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_1889 {m n : ℤ} (hm : |m|≤(255:ℤ)) (hn : 0≤n)
    (hv : n≤(218:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox1889.eval m n=z^2 ∨ quarticBox1889.eval m n= -(z^2)) :
    (n.toNat,(m+(255:ℤ)).toNat) ∈ quarticExceptions1889 := by
  have hp : ∀ q∈qrMod1889, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox1889.U:ℤ)).toNat) ∈ qrTree1889.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof1889_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox2129 : QuarticBox := ⟨275441803,-18468193112,23992733568,-92971841872,31930912660,289,133⟩
private def qrMod2129 : List ℕ := [25, 3, 11, 16, 2, 23, 19, 31, 43, 49, 37, 29, 53, 71, 5]
private def qrTree2129 : ExceptRows := (.node 1 [342] .empty .empty)
def quarticExceptions2129 : List (ℕ×ℕ) := [(1,342)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof2129_0 : PLift (sieveRange quarticBox2129 qrMod2129 qrTree2129 0 134=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_2129 {m n : ℤ} (hm : |m|≤(289:ℤ)) (hn : 0≤n)
    (hv : n≤(133:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox2129.eval m n=z^2 ∨ quarticBox2129.eval m n= -(z^2)) :
    (n.toNat,(m+(289:ℤ)).toNat) ∈ quarticExceptions2129 := by
  have hp : ∀ q∈qrMod2129, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox2129.U:ℤ)).toNat) ∈ qrTree2129.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof2129_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox2417 : QuarticBox := ⟨1592274329,-34139684220,31540529118,-106376555036,17292819613,233,133⟩
private def qrMod2417 : List ℕ := [3, 11, 16, 2, 19, 17, 37, 41, 31, 53, 5, 47, 23, 7, 29, 73]
private def qrTree2417 : ExceptRows := (.node 15 [252] .empty .empty)
def quarticExceptions2417 : List (ℕ×ℕ) := [(15,252)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof2417_0 : PLift (sieveRange quarticBox2417 qrMod2417 qrTree2417 0 134=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_2417 {m n : ℤ} (hm : |m|≤(233:ℤ)) (hn : 0≤n)
    (hv : n≤(133:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox2417.eval m n=z^2 ∨ quarticBox2417.eval m n= -(z^2)) :
    (n.toNat,(m+(233:ℤ)).toNat) ∈ quarticExceptions2417 := by
  have hp : ∀ q∈qrMod2417, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox2417.U:ℤ)).toNat) ∈ qrTree2417.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof2417_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox2657 : QuarticBox := ⟨-5150209069,-76668020716,-61892897142,-94679389356,-17109878849,168,158⟩
private def qrMod2657 : List ℕ := [13, 3, 11, 16, 2, 49, 41, 17, 37, 23, 31, 5, 29, 7, 43]
private def qrTree2657 : ExceptRows := (.node 15 [172] .empty .empty)
def quarticExceptions2657 : List (ℕ×ℕ) := [(15,172)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof2657_0 : PLift (sieveRange quarticBox2657 qrMod2657 qrTree2657 0 159=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_2657 {m n : ℤ} (hm : |m|≤(168:ℤ)) (hn : 0≤n)
    (hv : n≤(158:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox2657.eval m n=z^2 ∨ quarticBox2657.eval m n= -(z^2)) :
    (n.toNat,(m+(168:ℤ)).toNat) ∈ quarticExceptions2657 := by
  have hp : ∀ q∈qrMod2657, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox2657.U:ℤ)).toNat) ∈ qrTree2657.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof2657_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox2753 : QuarticBox := ⟨-7749641669,-101491819412,-175925088798,-190926043668,-67593656209,173,155⟩
private def qrMod2753 : List ℕ := [3, 17, 16, 2, 19, 49, 23, 31, 5, 53, 59, 37, 47, 61]
private def qrTree2753 : ExceptRows := (.node 59 [88] .empty .empty)
def quarticExceptions2753 : List (ℕ×ℕ) := [(59,88)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof2753_0 : PLift (sieveRange quarticBox2753 qrMod2753 qrTree2753 0 156=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_2753 {m n : ℤ} (hm : |m|≤(173:ℤ)) (hn : 0≤n)
    (hv : n≤(155:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox2753.eval m n=z^2 ∨ quarticBox2753.eval m n= -(z^2)) :
    (n.toNat,(m+(173:ℤ)).toNat) ∈ quarticExceptions2753 := by
  have hp : ∀ q∈qrMod2753, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox2753.U:ℤ)).toNat) ∈ qrTree2753.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof2753_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox2801 : QuarticBox := ⟨123528636844,-413636932896,506876430624,-291857034176,55361309213,196,182⟩
private def qrMod2801 : List ℕ := [13, 5, 3, 17, 11, 19, 16, 2, 23, 7, 53, 43, 37, 41]
private def qrTree2801 : ExceptRows := .empty
def quarticExceptions2801 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof2801_0 : PLift (sieveRange quarticBox2801 qrMod2801 qrTree2801 0 183=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_2801 {m n : ℤ} (hm : |m|≤(196:ℤ)) (hn : 0≤n)
    (hv : n≤(182:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox2801.eval m n=z^2 ∨ quarticBox2801.eval m n= -(z^2)) :
    (n.toNat,(m+(196:ℤ)).toNat) ∈ quarticExceptions2801 := by
  have hp : ∀ q∈qrMod2801, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox2801.U:ℤ)).toNat) ∈ qrTree2801.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof2801_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox2833 : QuarticBox := ⟨-5799459773,-74460490460,-160084945254,-260045853500,-109879052097,213,128⟩
private def qrMod2833 : List ℕ := [9, 7, 11, 16, 29, 2, 19, 41, 23, 43, 17, 37, 61, 5]
private def qrTree2833 : ExceptRows := .empty
def quarticExceptions2833 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof2833_0 : PLift (sieveRange quarticBox2833 qrMod2833 qrTree2833 0 129=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_2833 {m n : ℤ} (hm : |m|≤(213:ℤ)) (hn : 0≤n)
    (hv : n≤(128:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox2833.eval m n=z^2 ∨ quarticBox2833.eval m n= -(z^2)) :
    (n.toNat,(m+(213:ℤ)).toNat) ∈ quarticExceptions2833 := by
  have hp : ∀ q∈qrMod2833, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox2833.U:ℤ)).toNat) ∈ qrTree2833.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof2833_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox2897 : QuarticBox := ⟨-3427030739,-47550007700,-67183979442,-237093650548,-22686472583,255,105⟩
private def qrMod2897 : List ℕ := [13, 3, 7, 16, 2, 37, 11, 17, 47, 53, 19, 59, 67, 41]
private def qrTree2897 : ExceptRows := (.node 59 [376] .empty .empty)
def quarticExceptions2897 : List (ℕ×ℕ) := [(59,376)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof2897_0 : PLift (sieveRange quarticBox2897 qrMod2897 qrTree2897 0 106=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_2897 {m n : ℤ} (hm : |m|≤(255:ℤ)) (hn : 0≤n)
    (hv : n≤(105:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox2897.eval m n=z^2 ∨ quarticBox2897.eval m n= -(z^2)) :
    (n.toNat,(m+(255:ℤ)).toNat) ∈ quarticExceptions2897 := by
  have hp : ∀ q∈qrMod2897, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox2897.U:ℤ)).toNat) ∈ qrTree2897.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof2897_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox3121 : QuarticBox := ⟨40944195918,-221239044400,395907046800,-379034697760,102717398962,244,148⟩
private def qrMod3121 : List ℕ := [25, 9, 7, 11, 16, 2, 17, 41, 31, 23, 47, 61, 59]
private def qrTree3121 : ExceptRows := (.node 29 [395] .empty .empty)
def quarticExceptions3121 : List (ℕ×ℕ) := [(29,395)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof3121_0 : PLift (sieveRange quarticBox3121 qrMod3121 qrTree3121 0 149=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_3121 {m n : ℤ} (hm : |m|≤(244:ℤ)) (hn : 0≤n)
    (hv : n≤(148:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox3121.eval m n=z^2 ∨ quarticBox3121.eval m n= -(z^2)) :
    (n.toNat,(m+(244:ℤ)).toNat) ∈ quarticExceptions3121 := by
  have hp : ∀ q∈qrMod3121, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox3121.U:ℤ)).toNat) ∈ qrTree3121.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof3121_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox3137 : QuarticBox := ⟨19438684951,-137106964276,240225515994,-297862088052,81732257099,206,132⟩
private def qrMod3137 : List ℕ := [3, 11, 16, 2, 29, 19, 17, 41, 37, 7, 31, 43, 23, 53]
private def qrTree3137 : ExceptRows := .empty
def quarticExceptions3137 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof3137_0 : PLift (sieveRange quarticBox3137 qrMod3137 qrTree3137 0 133=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_3137 {m n : ℤ} (hm : |m|≤(206:ℤ)) (hn : 0≤n)
    (hv : n≤(132:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox3137.eval m n=z^2 ∨ quarticBox3137.eval m n= -(z^2)) :
    (n.toNat,(m+(206:ℤ)).toNat) ∈ quarticExceptions3137 := by
  have hp : ∀ q∈qrMod3137, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox3137.U:ℤ)).toNat) ∈ qrTree3137.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof3137_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox3329 : QuarticBox := ⟨-13794639092,-144002454044,76062101772,-151047792016,35420719720,137,135⟩
private def qrMod3329 : List ℕ := [25, 3, 11, 16, 29, 2, 23, 41, 19, 43, 17, 31]
private def qrTree3329 : ExceptRows := .empty
def quarticExceptions3329 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof3329_0 : PLift (sieveRange quarticBox3329 qrMod3329 qrTree3329 0 136=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_3329 {m n : ℤ} (hm : |m|≤(137:ℤ)) (hn : 0≤n)
    (hv : n≤(135:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox3329.eval m n=z^2 ∨ quarticBox3329.eval m n= -(z^2)) :
    (n.toNat,(m+(137:ℤ)).toNat) ∈ quarticExceptions3329 := by
  have hp : ∀ q∈qrMod3329, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox3329.U:ℤ)).toNat) ∈ qrTree3329.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof3329_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox3457 : QuarticBox := ⟨1238351299,-51630188452,110612104098,-633324097348,264593484039,241,70⟩
private def qrMod3457 : List ℕ := [9, 7, 16, 2, 29, 19, 23, 17, 37, 11, 53, 41, 31]
private def qrTree3457 : ExceptRows := .empty
def quarticExceptions3457 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof3457_0 : PLift (sieveRange quarticBox3457 qrMod3457 qrTree3457 0 71=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_3457 {m n : ℤ} (hm : |m|≤(241:ℤ)) (hn : 0≤n)
    (hv : n≤(70:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox3457.eval m n=z^2 ∨ quarticBox3457.eval m n= -(z^2)) :
    (n.toNat,(m+(241:ℤ)).toNat) ∈ quarticExceptions3457 := by
  have hp : ∀ q∈qrMod3457, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox3457.U:ℤ)).toNat) ∈ qrTree3457.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof3457_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox3697 : QuarticBox := ⟨-90418671,-21176264132,-63463944306,-2012919530084,-1192347505643,374,38⟩
private def qrMod3697 : List ℕ := [13, 9, 17, 16, 2, 23, 49, 5, 47, 59, 3, 31, 43]
private def qrTree3697 : ExceptRows := (.node 2 [311] .empty .empty)
def quarticExceptions3697 : List (ℕ×ℕ) := [(2,311)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof3697_0 : PLift (sieveRange quarticBox3697 qrMod3697 qrTree3697 0 39=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_3697 {m n : ℤ} (hm : |m|≤(374:ℤ)) (hn : 0≤n)
    (hv : n≤(38:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox3697.eval m n=z^2 ∨ quarticBox3697.eval m n= -(z^2)) :
    (n.toNat,(m+(374:ℤ)).toNat) ∈ quarticExceptions3697 := by
  have hp : ∀ q∈qrMod3697, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox3697.U:ℤ)).toNat) ∈ qrTree3697.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof3697_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox4001 : QuarticBox := ⟨26148075410,-279712038576,653178369648,-890019765664,392962796782,147,99⟩
private def qrMod4001 : List ℕ := [25, 3, 11, 2, 29, 19, 49, 43, 17, 13, 31, 64]
private def qrTree4001 : ExceptRows := .empty
def quarticExceptions4001 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof4001_0 : PLift (sieveRange quarticBox4001 qrMod4001 qrTree4001 0 100=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_4001 {m n : ℤ} (hm : |m|≤(147:ℤ)) (hn : 0≤n)
    (hv : n≤(99:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox4001.eval m n=z^2 ∨ quarticBox4001.eval m n= -(z^2)) :
    (n.toNat,(m+(147:ℤ)).toNat) ∈ quarticExceptions4001 := by
  have hp : ∀ q∈qrMod4001, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox4001.U:ℤ)).toNat) ∈ qrTree4001.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof4001_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox4129 : QuarticBox := ⟨-6909975572,-194081610708,-1939998198780,-9025484075664,-15118172210152,430,66⟩
private def qrMod4129 : List ℕ := [13, 9, 7, 16, 2, 31, 11, 17, 23, 53, 19, 61, 59]
private def qrTree4129 : ExceptRows := .empty
def quarticExceptions4129 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof4129_0 : PLift (sieveRange quarticBox4129 qrMod4129 qrTree4129 0 67=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_4129 {m n : ℤ} (hm : |m|≤(430:ℤ)) (hn : 0≤n)
    (hv : n≤(66:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox4129.eval m n=z^2 ∨ quarticBox4129.eval m n= -(z^2)) :
    (n.toNat,(m+(430:ℤ)).toNat) ∈ quarticExceptions4129 := by
  have hp : ∀ q∈qrMod4129, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox4129.U:ℤ)).toNat) ∈ qrTree4129.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof4129_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox4177 : QuarticBox := ⟨-1023856704,-59545770100,-1119998595792,-10789165102612,-34023021739568,526,39⟩
private def qrMod4177 : List ℕ := [9, 7, 11, 16, 29, 2, 17, 5, 37, 43, 31, 19, 47, 71, 3]
private def qrTree4177 : ExceptRows := (.node 1 [578] .empty .empty)
def quarticExceptions4177 : List (ℕ×ℕ) := [(1,578)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof4177_0 : PLift (sieveRange quarticBox4177 qrMod4177 qrTree4177 0 40=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_4177 {m n : ℤ} (hm : |m|≤(526:ℤ)) (hn : 0≤n)
    (hv : n≤(39:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox4177.eval m n=z^2 ∨ quarticBox4177.eval m n= -(z^2)) :
    (n.toNat,(m+(526:ℤ)).toNat) ∈ quarticExceptions4177 := by
  have hp : ∀ q∈qrMod4177, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox4177.U:ℤ)).toNat) ∈ qrTree4177.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof4177_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox4289 : QuarticBox := ⟨2472638257,-119495412960,147538155552,-913296124000,230479294652,188,68⟩
private def qrMod4289 : List ℕ := [5, 3, 7, 11, 16, 2, 19, 41, 23, 17, 43, 37, 47]
private def qrTree4289 : ExceptRows := .empty
def quarticExceptions4289 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof4289_0 : PLift (sieveRange quarticBox4289 qrMod4289 qrTree4289 0 69=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_4289 {m n : ℤ} (hm : |m|≤(188:ℤ)) (hn : 0≤n)
    (hv : n≤(68:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox4289.eval m n=z^2 ∨ quarticBox4289.eval m n= -(z^2)) :
    (n.toNat,(m+(188:ℤ)).toNat) ∈ quarticExceptions4289 := by
  have hp : ∀ q∈qrMod4289, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox4289.U:ℤ)).toNat) ∈ qrTree4289.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof4289_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox4481 : QuarticBox := ⟨-19623611843,-265166305248,-492754595448,-889102875568,-322247532100,153,89⟩
private def qrMod4481 : List ℕ := [25, 3, 16, 2, 23, 49, 19, 31, 37, 17, 11, 29, 43]
private def qrTree4481 : ExceptRows := .empty
def quarticExceptions4481 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof4481_0 : PLift (sieveRange quarticBox4481 qrMod4481 qrTree4481 0 90=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_4481 {m n : ℤ} (hm : |m|≤(153:ℤ)) (hn : 0≤n)
    (hv : n≤(89:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox4481.eval m n=z^2 ∨ quarticBox4481.eval m n= -(z^2)) :
    (n.toNat,(m+(153:ℤ)).toNat) ∈ quarticExceptions4481 := by
  have hp : ∀ q∈qrMod4481, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox4481.U:ℤ)).toNat) ∈ qrTree4481.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof4481_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox4561 : QuarticBox := ⟨37198384203,-808884214324,6554389847970,-23781404787508,32073671773343,442,74⟩
private def qrMod4561 : List ℕ := [13, 5, 9, 11, 16, 2, 23, 41, 37, 7, 53, 17, 43, 47]
private def qrTree4561 : ExceptRows := .empty
def quarticExceptions4561 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof4561_0 : PLift (sieveRange quarticBox4561 qrMod4561 qrTree4561 0 75=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_4561 {m n : ℤ} (hm : |m|≤(442:ℤ)) (hn : 0≤n)
    (hv : n≤(74:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox4561.eval m n=z^2 ∨ quarticBox4561.eval m n= -(z^2)) :
    (n.toNat,(m+(442:ℤ)).toNat) ∈ quarticExceptions4561 := by
  have hp : ∀ q∈qrMod4561, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox4561.U:ℤ)).toNat) ∈ qrTree4561.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof4561_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox4817 : QuarticBox := ⟨-3190220882,-114815828808,-355243912428,-2229085467400,-1095799879456,223,50⟩
private def qrMod4817 : List ℕ := [13, 3, 16, 2, 11, 19, 23, 41, 37, 17, 53, 59]
private def qrTree4817 : ExceptRows := .empty
def quarticExceptions4817 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof4817_0 : PLift (sieveRange quarticBox4817 qrMod4817 qrTree4817 0 51=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_4817 {m n : ℤ} (hm : |m|≤(223:ℤ)) (hn : 0≤n)
    (hv : n≤(50:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox4817.eval m n=z^2 ∨ quarticBox4817.eval m n= -(z^2)) :
    (n.toNat,(m+(223:ℤ)).toNat) ∈ quarticExceptions4817 := by
  have hp : ∀ q∈qrMod4817, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox4817.U:ℤ)).toNat) ∈ qrTree4817.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof4817_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox4993 : QuarticBox := ⟨-4060728399,-389647110848,-570314055264,-929250082016,-354179039812,110,79⟩
private def qrMod4993 : List ℕ := [9, 11, 16, 2, 29, 19, 17, 23, 43, 49, 31, 59, 37, 53]
private def qrTree4993 : ExceptRows := .empty
def quarticExceptions4993 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof4993_0 : PLift (sieveRange quarticBox4993 qrMod4993 qrTree4993 0 80=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_4993 {m n : ℤ} (hm : |m|≤(110:ℤ)) (hn : 0≤n)
    (hv : n≤(79:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox4993.eval m n=z^2 ∨ quarticBox4993.eval m n= -(z^2)) :
    (n.toNat,(m+(110:ℤ)).toNat) ∈ quarticExceptions4993 := by
  have hp : ∀ q∈qrMod4993, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox4993.U:ℤ)).toNat) ∈ qrTree4993.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof4993_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox5281 : QuarticBox := ⟨22648017401,-514380758540,612652615950,-967003881260,278433325101,111,88⟩
private def qrMod5281 : List ℕ := [5, 9, 7, 16, 19, 23, 41, 31, 43, 53, 3]
private def qrTree5281 : ExceptRows := .empty
def quarticExceptions5281 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof5281_0 : PLift (sieveRange quarticBox5281 qrMod5281 qrTree5281 0 89=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_5281 {m n : ℤ} (hm : |m|≤(111:ℤ)) (hn : 0≤n)
    (hv : n≤(88:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox5281.eval m n=z^2 ∨ quarticBox5281.eval m n= -(z^2)) :
    (n.toNat,(m+(111:ℤ)).toNat) ∈ quarticExceptions5281 := by
  have hp : ∀ q∈qrMod5281, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox5281.U:ℤ)).toNat) ∈ qrTree5281.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof5281_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox6353 : QuarticBox := ⟨2045474053,-267781147472,532286081832,-4350705110640,2279274384284,151,38⟩
private def qrMod6353 : List ℕ := [3, 11, 16, 2, 23, 49, 37, 41, 13, 17, 43, 47]
private def qrTree6353 : ExceptRows := .empty
def quarticExceptions6353 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof6353_0 : PLift (sieveRange quarticBox6353 qrMod6353 qrTree6353 0 39=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_6353 {m n : ℤ} (hm : |m|≤(151:ℤ)) (hn : 0≤n)
    (hv : n≤(38:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox6353.eval m n=z^2 ∨ quarticBox6353.eval m n= -(z^2)) :
    (n.toNat,(m+(151:ℤ)).toNat) ∈ quarticExceptions6353 := by
  have hp : ∀ q∈qrMod6353, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox6353.U:ℤ)).toNat) ∈ qrTree6353.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof6353_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox6449 : QuarticBox := ⟨32219796175,-663260750692,559808856282,-1945348528772,270130518067,96,56⟩
private def qrMod6449 : List ℕ := [25, 3, 16, 2, 19, 7, 17, 11, 37, 23, 53, 31]
private def qrTree6449 : ExceptRows := .empty
def quarticExceptions6449 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof6449_0 : PLift (sieveRange quarticBox6449 qrMod6449 qrTree6449 0 57=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_6449 {m n : ℤ} (hm : |m|≤(96:ℤ)) (hn : 0≤n)
    (hv : n≤(56:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox6449.eval m n=z^2 ∨ quarticBox6449.eval m n= -(z^2)) :
    (n.toNat,(m+(96:ℤ)).toNat) ∈ quarticExceptions6449 := by
  have hp : ∀ q∈qrMod6449, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox6449.U:ℤ)).toNat) ∈ qrTree6449.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof6449_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox6481 : QuarticBox := ⟨-558064887,-69339131672,-1444562078184,-30473338695008,-103803209857236,413,19⟩
private def qrMod6481 : List ℕ := [5, 13, 9, 17, 7, 11, 19, 16, 2, 47, 31, 41]
private def qrTree6481 : ExceptRows := .empty
def quarticExceptions6481 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof6481_0 : PLift (sieveRange quarticBox6481 qrMod6481 qrTree6481 0 20=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_6481 {m n : ℤ} (hm : |m|≤(413:ℤ)) (hn : 0≤n)
    (hv : n≤(19:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox6481.eval m n=z^2 ∨ quarticBox6481.eval m n= -(z^2)) :
    (n.toNat,(m+(413:ℤ)).toNat) ∈ quarticExceptions6481 := by
  have hp : ∀ q∈qrMod6481, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox6481.U:ℤ)).toNat) ∈ qrTree6481.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof6481_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox6673 : QuarticBox := ⟨-14095434,-25431550784,-17019709714176,-5117860987158272,-570851746532652262,2907,6⟩
private def qrMod6673 : List ℕ := [9, 11, 16, 2, 49, 23, 19, 41, 17, 37, 31, 53, 43, 3]
private def qrTree6673 : ExceptRows := .empty
def quarticExceptions6673 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof6673_0 : PLift (sieveRange quarticBox6673 qrMod6673 qrTree6673 0 7=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_6673 {m n : ℤ} (hm : |m|≤(2907:ℤ)) (hn : 0≤n)
    (hv : n≤(6:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox6673.eval m n=z^2 ∨ quarticBox6673.eval m n= -(z^2)) :
    (n.toNat,(m+(2907:ℤ)).toNat) ∈ quarticExceptions6673 := by
  have hp : ∀ q∈qrMod6673, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox6673.U:ℤ)).toNat) ∈ qrTree6673.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof6673_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox7057 : QuarticBox := ⟨-121749339253,-2814642682376,-24193348634328,-93123631706240,-133527346015644,331,61⟩
private def qrMod7057 : List ℕ := [13, 9, 11, 16, 2, 19, 41, 49, 31, 5, 53, 61]
private def qrTree7057 : ExceptRows := .empty
def quarticExceptions7057 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof7057_0 : PLift (sieveRange quarticBox7057 qrMod7057 qrTree7057 0 62=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_7057 {m n : ℤ} (hm : |m|≤(331:ℤ)) (hn : 0≤n)
    (hv : n≤(61:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox7057.eval m n=z^2 ∨ quarticBox7057.eval m n= -(z^2)) :
    (n.toNat,(m+(331:ℤ)).toNat) ∈ quarticExceptions7057 := by
  have hp : ∀ q∈qrMod7057, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox7057.U:ℤ)).toNat) ∈ qrTree7057.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof7057_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox7489 : QuarticBox := ⟨12623015525,-468749631068,623568315702,-6348040041308,462258126537,145,38⟩
private def qrMod7489 : List ℕ := [25, 9, 7, 19, 29, 11, 16, 17, 2, 43, 23]
private def qrTree7489 : ExceptRows := .empty
def quarticExceptions7489 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof7489_0 : PLift (sieveRange quarticBox7489 qrMod7489 qrTree7489 0 39=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_7489 {m n : ℤ} (hm : |m|≤(145:ℤ)) (hn : 0≤n)
    (hv : n≤(38:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox7489.eval m n=z^2 ∨ quarticBox7489.eval m n= -(z^2)) :
    (n.toNat,(m+(145:ℤ)).toNat) ∈ quarticExceptions7489 := by
  have hp : ∀ q∈qrMod7489, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox7489.U:ℤ)).toNat) ∈ qrTree7489.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof7489_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox7537 : QuarticBox := ⟨-1553645679,-175338217820,-1157313879378,-20116872169244,-23783530824363,239,22⟩
private def qrMod7537 : List ℕ := [9, 7, 11, 16, 2, 19, 37, 17, 23, 47, 5, 43, 61]
private def qrTree7537 : ExceptRows := .empty
def quarticExceptions7537 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof7537_0 : PLift (sieveRange quarticBox7537 qrMod7537 qrTree7537 0 23=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_7537 {m n : ℤ} (hm : |m|≤(239:ℤ)) (hn : 0≤n)
    (hv : n≤(22:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox7537.eval m n=z^2 ∨ quarticBox7537.eval m n= -(z^2)) :
    (n.toNat,(m+(239:ℤ)).toNat) ∈ quarticExceptions7537 := by
  have hp : ∀ q∈qrMod7537, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox7537.U:ℤ)).toNat) ∈ qrTree7537.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof7537_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox8017 : QuarticBox := ⟨-1166607146,-222415454744,-15277183284684,-485478787555208,-5557242657230544,736,15⟩
private def qrMod8017 : List ℕ := [9, 16, 19, 29, 17, 49, 31, 23, 37, 59, 43, 3, 71, 11]
private def qrTree8017 : ExceptRows := .empty
def quarticExceptions8017 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof8017_0 : PLift (sieveRange quarticBox8017 qrMod8017 qrTree8017 0 16=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_8017 {m n : ℤ} (hm : |m|≤(736:ℤ)) (hn : 0≤n)
    (hv : n≤(15:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox8017.eval m n=z^2 ∨ quarticBox8017.eval m n= -(z^2)) :
    (n.toNat,(m+(736:ℤ)).toNat) ∈ quarticExceptions8017 := by
  have hp : ∀ q∈qrMod8017, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox8017.U:ℤ)).toNat) ∈ qrTree8017.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof8017_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox8081 : QuarticBox := ⟨-80029225057,-1062811521940,-2482502012022,-6710107770260,-1941985389517,128,46⟩
private def qrMod8081 : List ℕ := [13, 5, 3, 11, 7, 16, 31, 19, 47, 23, 29]
private def qrTree8081 : ExceptRows := .empty
def quarticExceptions8081 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof8081_0 : PLift (sieveRange quarticBox8081 qrMod8081 qrTree8081 0 47=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_8081 {m n : ℤ} (hm : |m|≤(128:ℤ)) (hn : 0≤n)
    (hv : n≤(46:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox8081.eval m n=z^2 ∨ quarticBox8081.eval m n= -(z^2)) :
    (n.toNat,(m+(128:ℤ)).toNat) ∈ quarticExceptions8081 := by
  have hp : ∀ q∈qrMod8081, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox8081.U:ℤ)).toNat) ∈ qrTree8081.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof8081_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox8737 : QuarticBox := ⟨23466715503,-1197146717948,1352826104562,-6591466419740,1746674850219,102,44⟩
private def qrMod8737 : List ℕ := [9, 17, 16, 11, 31, 41, 5, 37, 7, 53, 61]
private def qrTree8737 : ExceptRows := .empty
def quarticExceptions8737 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof8737_0 : PLift (sieveRange quarticBox8737 qrMod8737 qrTree8737 0 45=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_8737 {m n : ℤ} (hm : |m|≤(102:ℤ)) (hn : 0≤n)
    (hv : n≤(44:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox8737.eval m n=z^2 ∨ quarticBox8737.eval m n= -(z^2)) :
    (n.toNat,(m+(102:ℤ)).toNat) ∈ quarticExceptions8737 := by
  have hp : ∀ q∈qrMod8737, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox8737.U:ℤ)).toNat) ∈ qrTree8737.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof8737_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox8753 : QuarticBox := ⟨21079069549,-1458055760332,333974579214,-4968279161676,134479786841,84,45⟩
private def qrMod8753 : List ℕ := [3, 7, 11, 29, 19, 23, 16, 41, 2, 53]
private def qrTree8753 : ExceptRows := .empty
def quarticExceptions8753 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof8753_0 : PLift (sieveRange quarticBox8753 qrMod8753 qrTree8753 0 46=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_8753 {m n : ℤ} (hm : |m|≤(84:ℤ)) (hn : 0≤n)
    (hv : n≤(45:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox8753.eval m n=z^2 ∨ quarticBox8753.eval m n= -(z^2)) :
    (n.toNat,(m+(84:ℤ)).toNat) ∈ quarticExceptions8753 := by
  have hp : ∀ q∈qrMod8753, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox8753.U:ℤ)).toNat) ∈ qrTree8753.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof8753_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox9281 : QuarticBox := ⟨160136163587,-2563211687436,4686549661578,-7586019333964,2962679393935,78,51⟩
private def qrMod9281 : List ℕ := [25, 3, 7, 17, 23, 11, 31, 16, 2, 5, 43]
private def qrTree9281 : ExceptRows := .empty
def quarticExceptions9281 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof9281_0 : PLift (sieveRange quarticBox9281 qrMod9281 qrTree9281 0 52=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_9281 {m n : ℤ} (hm : |m|≤(78:ℤ)) (hn : 0≤n)
    (hv : n≤(51:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox9281.eval m n=z^2 ∨ quarticBox9281.eval m n= -(z^2)) :
    (n.toNat,(m+(78:ℤ)).toNat) ∈ quarticExceptions9281 := by
  have hp : ∀ q∈qrMod9281, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox9281.U:ℤ)).toNat) ∈ qrTree9281.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof9281_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox9649 : QuarticBox := ⟨-3056972775,-1647808694924,-1264267907802,-8174161750316,-1967635197723,93,42⟩
private def qrMod9649 : List ℕ := [25, 9, 7, 16, 2, 23, 37, 17, 19, 31, 53, 13]
private def qrTree9649 : ExceptRows := .empty
def quarticExceptions9649 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof9649_0 : PLift (sieveRange quarticBox9649 qrMod9649 qrTree9649 0 43=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_9649 {m n : ℤ} (hm : |m|≤(93:ℤ)) (hn : 0≤n)
    (hv : n≤(42:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox9649.eval m n=z^2 ∨ quarticBox9649.eval m n= -(z^2)) :
    (n.toNat,(m+(93:ℤ)).toNat) ∈ quarticExceptions9649 := by
  have hp : ∀ q∈qrMod9649, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox9649.U:ℤ)).toNat) ∈ qrTree9649.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof9649_0.down
end PrimeQuartic191889
namespace PrimeQuartic191889
def quarticBox9857 : QuarticBox := ⟨-18875601094,-812270123704,-4314844832196,-28224738137592,-27082551181712,153,26⟩
private def qrMod9857 : List ℕ := [16, 2, 19, 23, 37, 31, 49, 43, 29, 47, 59]
private def qrTree9857 : ExceptRows := .empty
def quarticExceptions9857 : List (ℕ×ℕ) := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def qrProof9857_0 : PLift (sieveRange quarticBox9857 qrMod9857 qrTree9857 0 27=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
theorem quartic_hits_9857 {m n : ℤ} (hm : |m|≤(153:ℤ)) (hn : 0≤n)
    (hv : n≤(26:ℤ)) (hc : IsCoprime m n)
    (hs : ∃ z:ℤ, quarticBox9857.eval m n=z^2 ∨ quarticBox9857.eval m n= -(z^2)) :
    (n.toNat,(m+(153:ℤ)).toNat) ∈ quarticExceptions9857 := by
  have hp : ∀ q∈qrMod9857, 1<q := by decide +kernel
  change (n.toNat,(m+(quarticBox9857.U:ℤ)).toNat) ∈ qrTree9857.flat
  exact sieveRange_sound hp hm hn (by omega) (by omega) hc hs qrProof9857_0.down
end PrimeQuartic191889


namespace PrimeQuartic191889
theorem location17 : Hits chart17 ex17 := by
  intro m n hm hn hv hc hs
  rw [box17] at hs
  exact quartic_hits_17 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location97 : Hits chart97 ex97 := by
  intro m n hm hn hv hc hs
  rw [box97] at hs
  exact quartic_hits_97 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location113 : Hits chart113 ex113 := by
  intro m n hm hn hv hc hs
  rw [box113] at hs
  exact quartic_hits_113 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location193 : Hits chart193 ex193 := by
  intro m n hm hn hv hc hs
  rw [box193] at hs
  exact quartic_hits_193 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location257 : Hits chart257 ex257 := by
  intro m n hm hn hv hc hs
  rw [box257] at hs
  exact quartic_hits_257 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location337 : Hits chart337 ex337 := by
  intro m n hm hn hv hc hs
  rw [box337] at hs
  exact quartic_hits_337 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location433 : Hits chart433 ex433 := by
  intro m n hm hn hv hc hs
  rw [box433] at hs
  exact quartic_hits_433 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location577 : Hits chart577 ex577 := by
  intro m n hm hn hv hc hs
  rw [box577] at hs
  exact quartic_hits_577 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location593 : Hits chart593 ex593 := by
  intro m n hm hn hv hc hs
  rw [box593] at hs
  exact quartic_hits_593 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location641 : Hits chart641 ex641 := by
  intro m n hm hn hv hc hs
  rw [box641] at hs
  exact quartic_hits_641 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location673 : Hits chart673 ex673 := by
  intro m n hm hn hv hc hs
  rw [box673] at hs
  exact quartic_hits_673 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location881 : Hits chart881 ex881 := by
  intro m n hm hn hv hc hs
  rw [box881] at hs
  exact quartic_hits_881 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location929 : Hits chart929 ex929 := by
  intro m n hm hn hv hc hs
  rw [box929] at hs
  exact quartic_hits_929 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location1153 : Hits chart1153 ex1153 := by
  intro m n hm hn hv hc hs
  rw [box1153] at hs
  exact quartic_hits_1153 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location1217 : Hits chart1217 ex1217 := by
  intro m n hm hn hv hc hs
  rw [box1217] at hs
  exact quartic_hits_1217 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location1297 : Hits chart1297 ex1297 := by
  intro m n hm hn hv hc hs
  rw [box1297] at hs
  exact quartic_hits_1297 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location1409 : Hits chart1409 ex1409 := by
  intro m n hm hn hv hc hs
  rw [box1409] at hs
  exact quartic_hits_1409 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location1777 : Hits chart1777 ex1777 := by
  intro m n hm hn hv hc hs
  rw [box1777] at hs
  exact quartic_hits_1777 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location1873 : Hits chart1873 ex1873 := by
  intro m n hm hn hv hc hs
  rw [box1873] at hs
  exact quartic_hits_1873 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location1889 : Hits chart1889 ex1889 := by
  intro m n hm hn hv hc hs
  rw [box1889] at hs
  exact quartic_hits_1889 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location2129 : Hits chart2129 ex2129 := by
  intro m n hm hn hv hc hs
  rw [box2129] at hs
  exact quartic_hits_2129 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location2417 : Hits chart2417 ex2417 := by
  intro m n hm hn hv hc hs
  rw [box2417] at hs
  exact quartic_hits_2417 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location2657 : Hits chart2657 ex2657 := by
  intro m n hm hn hv hc hs
  rw [box2657] at hs
  exact quartic_hits_2657 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location2753 : Hits chart2753 ex2753 := by
  intro m n hm hn hv hc hs
  rw [box2753] at hs
  exact quartic_hits_2753 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location2801 : Hits chart2801 ex2801 := by
  intro m n hm hn hv hc hs
  rw [box2801] at hs
  exact quartic_hits_2801 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location2833 : Hits chart2833 ex2833 := by
  intro m n hm hn hv hc hs
  rw [box2833] at hs
  exact quartic_hits_2833 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location2897 : Hits chart2897 ex2897 := by
  intro m n hm hn hv hc hs
  rw [box2897] at hs
  exact quartic_hits_2897 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location3121 : Hits chart3121 ex3121 := by
  intro m n hm hn hv hc hs
  rw [box3121] at hs
  exact quartic_hits_3121 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location3137 : Hits chart3137 ex3137 := by
  intro m n hm hn hv hc hs
  rw [box3137] at hs
  exact quartic_hits_3137 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location3329 : Hits chart3329 ex3329 := by
  intro m n hm hn hv hc hs
  rw [box3329] at hs
  exact quartic_hits_3329 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location3457 : Hits chart3457 ex3457 := by
  intro m n hm hn hv hc hs
  rw [box3457] at hs
  exact quartic_hits_3457 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location3697 : Hits chart3697 ex3697 := by
  intro m n hm hn hv hc hs
  rw [box3697] at hs
  exact quartic_hits_3697 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location4001 : Hits chart4001 ex4001 := by
  intro m n hm hn hv hc hs
  rw [box4001] at hs
  exact quartic_hits_4001 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location4129 : Hits chart4129 ex4129 := by
  intro m n hm hn hv hc hs
  rw [box4129] at hs
  exact quartic_hits_4129 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location4177 : Hits chart4177 ex4177 := by
  intro m n hm hn hv hc hs
  rw [box4177] at hs
  exact quartic_hits_4177 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location4289 : Hits chart4289 ex4289 := by
  intro m n hm hn hv hc hs
  rw [box4289] at hs
  exact quartic_hits_4289 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location4481 : Hits chart4481 ex4481 := by
  intro m n hm hn hv hc hs
  rw [box4481] at hs
  exact quartic_hits_4481 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location4561 : Hits chart4561 ex4561 := by
  intro m n hm hn hv hc hs
  rw [box4561] at hs
  exact quartic_hits_4561 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location4817 : Hits chart4817 ex4817 := by
  intro m n hm hn hv hc hs
  rw [box4817] at hs
  exact quartic_hits_4817 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location4993 : Hits chart4993 ex4993 := by
  intro m n hm hn hv hc hs
  rw [box4993] at hs
  exact quartic_hits_4993 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location5281 : Hits chart5281 ex5281 := by
  intro m n hm hn hv hc hs
  rw [box5281] at hs
  exact quartic_hits_5281 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location6353 : Hits chart6353 ex6353 := by
  intro m n hm hn hv hc hs
  rw [box6353] at hs
  exact quartic_hits_6353 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location6449 : Hits chart6449 ex6449 := by
  intro m n hm hn hv hc hs
  rw [box6449] at hs
  exact quartic_hits_6449 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location6481 : Hits chart6481 ex6481 := by
  intro m n hm hn hv hc hs
  rw [box6481] at hs
  exact quartic_hits_6481 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location6673 : Hits chart6673 ex6673 := by
  intro m n hm hn hv hc hs
  rw [box6673] at hs
  exact quartic_hits_6673 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location7057 : Hits chart7057 ex7057 := by
  intro m n hm hn hv hc hs
  rw [box7057] at hs
  exact quartic_hits_7057 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location7489 : Hits chart7489 ex7489 := by
  intro m n hm hn hv hc hs
  rw [box7489] at hs
  exact quartic_hits_7489 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location7537 : Hits chart7537 ex7537 := by
  intro m n hm hn hv hc hs
  rw [box7537] at hs
  exact quartic_hits_7537 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location8017 : Hits chart8017 ex8017 := by
  intro m n hm hn hv hc hs
  rw [box8017] at hs
  exact quartic_hits_8017 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location8081 : Hits chart8081 ex8081 := by
  intro m n hm hn hv hc hs
  rw [box8081] at hs
  exact quartic_hits_8081 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location8737 : Hits chart8737 ex8737 := by
  intro m n hm hn hv hc hs
  rw [box8737] at hs
  exact quartic_hits_8737 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location8753 : Hits chart8753 ex8753 := by
  intro m n hm hn hv hc hs
  rw [box8753] at hs
  exact quartic_hits_8753 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location9281 : Hits chart9281 ex9281 := by
  intro m n hm hn hv hc hs
  rw [box9281] at hs
  exact quartic_hits_9281 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location9649 : Hits chart9649 ex9649 := by
  intro m n hm hn hv hc hs
  rw [box9649] at hs
  exact quartic_hits_9649 hm hn hv hc hs
end PrimeQuartic191889

namespace PrimeQuartic191889
theorem location9857 : Hits chart9857 ex9857 := by
  intro m n hm hn hv hc hs
  rw [box9857] at hs
  exact quartic_hits_9857 hm hn hv hc hs
end PrimeQuartic191889

open PrimeQuartic191889 in
theorem OMA.solution : OMA.R_mo_191889_R1_H1_R1.H2 := by
  exact assemble
    location17 location97 location113 location193 location257 location337 location433
    location577 location593 location641 location673 location881 location929 location1153
    location1217 location1297 location1409 location1777 location1873 location1889 location2129
    location2417 location2657 location2753 location2801 location2833 location2897 location3121
    location3137 location3329 location3457 location3697 location4001 location4129 location4177
    location4289 location4481 location4561 location4817 location4993 location5281 location6353
    location6449 location6481 location6673 location7057 location7489 location7537 location8017
    location8081 location8737 location8753 location9281 location9649 location9857
