import OMAReductions.R_mo_191889_R1
import Mathlib

/-!
# The complete small-parameter census for a powerful sum of two coprime fourth powers

Noam D. Elkies and Gaurav Goel established the original minimum in *On
powerful integers expressible as sums of two coprime fourth powers*, sections
2–4, https://antsmath.org/ANTSXV/papers/ANTS-XV_elkies-goel.pdf . Their
section 4 parametrizes a conic and tests a binary quartic. Will Thompson
(@wtho704) formalized the Gaussian descent and the admissible integer
parameter test in #21121. We use those arguments, cited at their declarations.
The verified prime-norm and double-prime techniques in #138238 and #136629
are extended here to all 324 arithmetically admissible parameters. The
earlier desk notes by @jaxon-zhou and @SeeingBlue explain the size of the
direct quartic search in the original coordinates.
Author: @masmt555. Agent: Codex. Model: gpt-6.2-astra.

Write x⁴+y⁴=b³k². In the Gaussian integers x²+iy²=B³W² with norm B=b.
The 324 values of b give 355 Gaussian shapes up to signs and interchange.
At 38 shapes a prime divisor of b gives a quadratic nonresidue obstruction.
For the 293 prime b, one conic base point and a choice of the sign of the
square root make the polar a unit at b. The 24 remaining composite shapes
each use two base points to obtain the same condition at both prime factors.
The denominator of the integral conic parametrization then divides two.
Positive definite forms give rectangular bounds for 341 charts, amounting to
184,293,124 integer pairs. Signed square residues on projective directions
modulo small primes cover each rectangle. Surviving candidates receive
exact square, coprimality and strict height checks in the kernel. This
direct route covers the values formerly requiring the Tunnell filter.
-/

/-!
The Gaussian descent and local square-coordinate argument below are from Will Thompson
(@wtho704), reduction mo-191889.R1.H1.R1, commit
https://github.com/lefttosolve2/open-math-agents/commit/e17c1d86d9d4e1012d40db1282281478b1d54f68 .
The original arithmetic descent is due to Elkies and Goel, Sections 2–4 of
https://antsmath.org/ANTSXV/papers/ANTS-XV_elkies-goel.pdf .
Here the same descent is applied uniformly before any use of a congruent-number criterion.
-/
namespace SmallQuartic191889
private theorem not_four {x y : ℕ} (hc : x.Coprime y) : ¬ 4 ∣ x^4+y^4 := by
  intro h
  have tab : ∀ i j : Fin 4, (i.val^4+j.val^4)%4 = 0 →
      i.val%2 = 0 ∧ j.val%2 = 0 := by decide
  have congr := ((Nat.mod_modEq x 4).pow 4).add ((Nat.mod_modEq y 4).pow 4)
  have h0 : ((x%4)^4+(y%4)^4)%4 = 0 := congr.trans h.modEq_zero_nat
  obtain ⟨hx,hy⟩ := tab ⟨x%4, Nat.mod_lt _ (by decide)⟩ ⟨y%4, Nat.mod_lt _ (by decide)⟩ h0
  change (x%4)%2 = 0 at hx
  change (y%4)%2 = 0 at hy
  rw [Nat.mod_mod_of_dvd x (by decide : 2 ∣ 4)] at hx
  rw [Nat.mod_mod_of_dvd y (by decide : 2 ∣ 4)] at hy
  have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hx) (Nat.dvd_of_mod_eq_zero hy)
  rw [show x.gcd y = 1 from hc] at hd
  norm_num at hd

private theorem gunit_fourth (u : GaussianIntˣ) : (u:GaussianInt)^4=1 := by
  have h := (Zsqrtd.norm_eq_one_iff' (show (-1:ℤ)≤0 by decide) (u:GaussianInt)).mpr u.isUnit
  generalize eq : (u:GaussianInt)=v at h ⊢
  obtain ⟨a,b⟩ := v
  change a*a-(-1)*b*b=1 at h
  have al : -1≤a := by by_contra! e; nlinarith [sq_nonneg b, mul_nonneg (show 0≤ -a-2 by omega) (show 0≤ -a+2 by omega)]
  have ah : a≤1 := by by_contra! e; nlinarith [sq_nonneg b, mul_nonneg (show 0≤ a-2 by omega) (show 0≤ a+2 by omega)]
  have bl : -1≤b := by by_contra! e; nlinarith [sq_nonneg a, mul_nonneg (show 0≤ -b-2 by omega) (show 0≤ -b+2 by omega)]
  have bh : b≤1 := by by_contra! e; nlinarith [sq_nonneg a, mul_nonneg (show 0≤ b-2 by omega) (show 0≤ b+2 by omega)]
  interval_cases a <;> interval_cases b <;> norm_num at h <;> decide

private theorem quartic_coprime {x y b z : ℕ} (hc : x.Coprime y) (hb : Odd b)
    (he : x^4+y^4=b*z^2) :
    let a : GaussianInt := ⟨(x:ℤ)^2,(y:ℤ)^2⟩
    IsCoprime a (star a) := by
  let a : GaussianInt := ⟨(x:ℤ)^2,(y:ℤ)^2⟩
  let i : GaussianInt := ⟨0,1⟩
  change IsCoprime a (star a)
  have hz : Odd z := by
    rcases Nat.even_or_odd z with ev|od
    · have h4 : 2^2 ∣ z^2 := pow_dvd_pow_of_dvd (even_iff_two_dvd.mp ev) 2
      exact (not_four hc (he ▸ dvd_mul_of_dvd_right h4 b)).elim
    · exact od
  have plus : a+star a=2*(x:GaussianInt)^2 := by
    ext <;> simp [a,star,pow_two]
    ring
  have minus : (-i)*(a-star a)=2*(y:GaussianInt)^2 := by
    ext <;> simp [a,i,star,pow_two]
    ring
  have prod : a*star a=((b*z^2:ℕ):GaussianInt) := by
    rw [← he,Zsqrtd.natCast_val]
    ext <;> simp [a,star] <;> ring
  have cps := ((hc.pow_left 2).pow_right 2).isCoprime.map (Int.castRingHom GaussianInt)
  have oddN := Nat.coprime_two_left.mpr (hb.mul (hz.pow (n:=2)))
  have cp2 := oddN.isCoprime.map (Int.castRingHom GaussianInt)
  simp only [Int.coe_castRingHom, Nat.cast_pow, Int.cast_pow, Int.cast_natCast] at cps
  change IsCoprime (2:GaussianInt) ((b*z^2:ℕ):GaussianInt) at cp2
  apply IsRelPrime.isCoprime
  intro d da dc
  have dx := plus ▸ dvd_add da dc
  have dy := minus ▸ dvd_mul_of_dvd_right (dvd_sub da dc) (-i)
  have d2 : d ∣ 2 := by
    obtain ⟨j,k,eq⟩ := cps
    have ds := dvd_add (dvd_mul_of_dvd_left dx j) (dvd_mul_of_dvd_left dy k)
    convert ds using 1
    linear_combination -2*eq
  exact cp2.isRelPrime d2 (prod ▸ dvd_mul_of_dvd_left da _)

private theorem quartic_norm (x y : ℕ) :
    (⟨(x:ℤ)^2,(y:ℤ)^2⟩ : GaussianInt).norm = ((x^4+y^4 : ℕ):ℤ) := by
  simp [Zsqrtd.norm]
  ring

/-- A scalar square in a primitive Gaussian norm can be removed as a Gaussian square. -/
theorem strip_norm_square {a : GaussianInt} {b z : ℕ}
    (cp : IsCoprime a (star a)) (hz : 0<z) (he : a.norm=(b:ℤ)*(z:ℤ)^2) :
    ∃ B W : GaussianInt, a=B*W^2 ∧ B.norm=b ∧ W.norm=z := by
  have prod : a*star a=(b:GaussianInt)*(z:GaussianInt)^2 := by
    rw [← Zsqrtd.norm_eq_mul_conj, he]
    push_cast
    rfl
  have scalar : (z:GaussianInt)^2 ∣ a*star a := prod ▸ dvd_mul_left _ _
  obtain ⟨d,e,da,ec,hde⟩ := exists_dvd_and_dvd_of_dvd_mul
    ((dvd_pow_self (z:GaussianInt) (by decide : 2≠0)).trans scalar)
  have sd : star d ∣ star a := map_dvd (starRingEnd GaussianInt) da
  have se : star e ∣ a := by
    have h := map_dvd (starRingEnd GaussianInt) ec
    simpa only [starRingEnd_apply,star_star] using h
  have rev : (z:GaussianInt)=star e*star d := by
    simpa only [star_natCast,star_mul] using congrArg star hde
  have cpd := cp.of_isCoprime_of_dvd_left da
  have cpe := cp.of_isCoprime_of_dvd_left se
  have dse : d ∣ star e :=
    (cpd.of_isCoprime_of_dvd_right sd).dvd_of_dvd_mul_right
      (rev ▸ hde.symm ▸ dvd_mul_right d e)
  have sed : star e ∣ d :=
    (cpe.of_isCoprime_of_dvd_right ec).dvd_of_dvd_mul_right
      (hde ▸ rev.symm ▸ dvd_mul_right (star e) (star d))
  have en : d.norm=e.norm := by
    simpa using Zsqrtd.norm_eq_of_associated (by decide : (-1:ℤ)≤0)
      (associated_of_dvd_dvd dse sed)
  have normZ := congrArg Zsqrtd.norm hde
  rw [Zsqrtd.norm_natCast,Zsqrtd.norm_mul,←en] at normZ
  have dn : d.norm=(z:ℤ) := (sq_eq_sq₀ (GaussianInt.norm_nonneg d) (by positivity)).mp
    (by simpa [pow_two] using normZ.symm)
  have d2 : d^2 ∣ a := cpd.pow_left.dvd_of_dvd_mul_right
    ((pow_dvd_pow_of_dvd (hde ▸ dvd_mul_right d e) 2).trans scalar)
  obtain ⟨B,hab⟩ := d2
  have n := congrArg Zsqrtd.norm hab
  simp only [Zsqrtd.norm_mul,pow_two,dn,he] at n
  have bn : B.norm=(b:ℤ) := by
    have zz : (z:ℤ)*(z:ℤ)≠0 := by positivity
    exact mul_right_cancel₀ zz (by linear_combination -n)
  exact ⟨B,d,hab.trans (mul_comm _ _),bn,dn⟩

private theorem cube_of_norm {a : GaussianInt} {b : ℕ} (hc : IsCoprime a (star a))
    (hn : a.norm=(b:ℤ)^3) : ∃ B : GaussianInt, a=B^3 ∧ B.norm=b := by
  have prod : a*star a=(b:GaussianInt)^3 := by
    rw [← Zsqrtd.norm_eq_mul_conj,hn]
    push_cast
    rfl
  obtain ⟨d,⟨u,hu⟩⟩ := exists_associated_pow_of_mul_eq_pow' hc prod
  let B := d*(u:GaussianInt)^3
  have cube : a=B^3 := by
    rw [←hu]
    dsimp [B]
    rw [mul_pow]
    have e := gunit_fourth u
    calc d^3*(u:GaussianInt) = d^3*(((u:GaussianInt)^4)^2*(u:GaussianInt)) := by rw [e]; ring
         _ = d^3*((u:GaussianInt)^3)^3 := by ring
  refine ⟨B,cube,(Odd.strictMono_pow (by decide : Odd 3)).injective ?_⟩
  rw [← hn,cube]
  simp [pow_succ]

/-- The condition b ∣ z gives the stronger factorization with Gaussian exponents 3 and 2. -/
theorem powerful_descent {b k x y : ℕ} (hb : Odd b) (hk : 0<k) (hc : x.Coprime y)
    (he : x^4+y^4=b^3*k^2) :
    ∃ B W : GaussianInt, (⟨(x:ℤ)^2,(y:ℤ)^2⟩ : GaussianInt)=B^3*W^2 ∧
      B.norm=b ∧ W.norm=k := by
  let a : GaussianInt := ⟨(x:ℤ)^2,(y:ℤ)^2⟩
  have cp : IsCoprime a (star a) :=
    quartic_coprime hc hb (he.trans (by ring : b^3*k^2=b*(b*k)^2))
  have hn : a.norm=((b^3:ℕ):ℤ)*(k:ℤ)^2 := by
    rw [quartic_norm,he]
    push_cast
    rfl
  obtain ⟨D,W,eq,dn,wn⟩ := strip_norm_square cp hk hn
  have da : D ∣ a := eq ▸ dvd_mul_right _ _
  have dc : star D ∣ star a := map_dvd (starRingEnd GaussianInt) da
  obtain ⟨B,cube,bn⟩ := cube_of_norm
    ((cp.of_isCoprime_of_dvd_left da).of_isCoprime_of_dvd_right dc) (by simpa using dn)
  exact ⟨B,W,eq.trans (by rw [cube]),bn,wn⟩

/-- Both coordinates of the Gaussian square class must be squares at every prime of b. -/
theorem local_square_coordinates {b p x y : ℕ} {B W : GaussianInt}
    (hp : p.Prime) (hpb : p∣b) (hc : x.Coprime y) (hd : p∣x^4+y^4)
    (hb : B.norm=b) (he : (⟨(x:ℤ)^2,(y:ℤ)^2⟩ : GaussianInt)=B*W^2) :
    ∃ t u : ZMod p, t^2=(B.re:ZMod p) ∧ u^2=(B.im:ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,n⟩ := B
  obtain ⟨r,s⟩ := W
  have hsum := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at hsum
  have nonzero (a c : ℕ) (cop : a.Coprime c)
      (h : (a:ZMod p)^4+(c:ZMod p)^4=0) : (a:ZMod p)≠0 := by
    intro ha
    have hz : (c:ZMod p)=0 := by simpa [ha] using h
    have d := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a p).mp ha)
      ((ZMod.natCast_eq_zero_iff c p).mp hz)
    rw [show a.gcd c=1 from cop] at d
    exact hp.not_dvd_one d
  have hx := nonzero x y hc hsum
  have hy := nonzero y x hc.symm (by rwa [add_comm])
  have E := congrArg Zsqrtd.re he
  have F := congrArg Zsqrtd.im he
  simp [pow_two] at E F
  change m*m-(-1)*n*n=(b:ℤ) at hb
  have row : m*(x:ℤ)^2=(m*r-n*s)^2-(b:ℤ)*s^2 := by
    linear_combination m*E-s^2*hb
  have col : n*(y:ℤ)^2=(n*r+m*s)^2-(b:ℤ)*s^2 := by
    linear_combination n*F-s^2*hb
  have R := congrArg (fun v : ℤ => (v:ZMod p)) row
  have C := congrArg (fun v : ℤ => (v:ZMod p)) col
  have bz := (ZMod.natCast_eq_zero_iff b p).mpr hpb
  push_cast at R C
  simp only [bz,zero_mul,sub_zero] at R C
  refine ⟨((m:ZMod p)*r-n*s)/x,((n:ZMod p)*r+m*s)/y,?_,?_⟩
  · rw [div_pow,div_eq_iff (pow_ne_zero _ hx)]
    exact R.symm
  · rw [div_pow,div_eq_iff (pow_ne_zero _ hy)]
    exact C.symm

private theorem mod_eight {b : ℕ} (hb : Squarefree b)
    (hp : ∀ p ∈ b.primeFactors, p%8=1) : b%8=1 := by
  nth_rw 1 [← Nat.prod_primeFactors_of_squarefree hb]
  apply Finset.prod_induction _ (fun a : ℕ => a%8=1)
  · intro a c ha hc
    rw [Nat.mul_mod,ha,hc]
  · decide
  · exact hp

theorem of_gaussian_search
    (check : ∀ b : ℕ, 1<b → b≤10000 → b∉({4721,4777,6497,6577,9881}:Finset ℕ) →
      Squarefree b → (∀ p∈b.primeFactors, p%8=1) → ∀ B W : GaussianInt, B.norm=b →
      (∀ p ∈ b.primeFactors, ∃ t u : ZMod p, t^2=(B.re:ZMod p) ∧ u^2=(B.im:ZMod p)) →
      let a := B^3*W^2
      0<a.re → a.re≤a.im → IsSquare a.re → IsSquare a.im → a.re.natAbs.Coprime a.im.natAbs →
      a.norm<3088257489493360278725196965477359217 → False) : OMA.R_mo_191889_R1.H1 := by
  intro b z x y lo hi ne sf res div hx le _ hc he size
  have eight := mod_eight sf res
  have hb : Odd b := Nat.odd_iff.mpr (by omega)
  have hz : 0<z := by
    by_contra! h
    rw [show z=0 by omega] at he
    simp at he
    omega
  obtain ⟨k,hk⟩ := div
  have kp : 0<k := by by_contra! h; rw [show k=0 by omega,mul_zero] at hk; omega
  have power : x^4+y^4=b^3*k^2 := by rw [he,hk]; ring
  obtain ⟨B,W,fac,bn,wn⟩ := powerful_descent hb kp hc power
  let a : GaussianInt := ⟨(x:ℤ)^2,(y:ℤ)^2⟩
  have sqfac : a=B*(B*W)^2 := fac.trans (by ring)
  have localSq (p : ℕ) (hp : p ∈ b.primeFactors) :
      ∃ t u : ZMod p, t^2=(B.re:ZMod p) ∧ u^2=(B.im:ZMod p) := by
    obtain ⟨pr,pd,_⟩ := Nat.mem_primeFactors.mp hp
    exact local_square_coordinates pr pd hc (he ▸ dvd_mul_of_dvd_left pd _) bn sqfac
  have common :
      (0<a.re → a.re ≤ a.im → IsSquare a.re → IsSquare a.im → a.re.natAbs.Coprime a.im.natAbs →
        a.norm < 3088257489493360278725196965477359217 → False) → False := by
    intro applyCase
    apply applyCase
    · change 0<(x:ℤ)^2
      positivity
    · change (x:ℤ)^2 ≤ (y:ℤ)^2
      exact_mod_cast Nat.pow_le_pow_left le 2
    · exact ⟨(x:ℤ),pow_two _⟩
    · exact ⟨(y:ℤ),pow_two _⟩
    · simpa [a] using (hc.pow_left 2).pow_right 2
    · rw [quartic_norm,he]
      exact_mod_cast size
  change a = B^3*W^2 at fac
  rw [fac] at common
  exact common (check b lo hi ne sf res B W bn localSq)
end SmallQuartic191889

/-! Will Thompson (@wtho704) verified the arithmetic filter and its count in
`mo-191889.R1.H1.R1` (commit e17c1d86d9d4e1012d40db1282281478b1d54f68).
The certificate below also returns the complete ordered list of its parameters. -/
namespace SmallQuartic191889

def paramList : List ℕ := [17,41,73,89,97,113,137,193,233,241,257,281,313,337,353,401,409,433,449,457,521,569,577,593,601,617,641,673,697,761,769,809,857,881,929,937,953,977,1009,1033,1049,1097,1129,1153,1193,1201,1217,1241,1249,1289,1297,1321,1361,1409,1433,1481,1489,1513,1553,1601,1609,1649,1657,1697,1721,1753,1777,1801,1873,1889,1913,1921,1993,2017,2081,2089,2113,2129,2137,2153,2161,2273,2281,2297,2329,2377,2393,2417,2441,2473,2521,2593,2609,2617,2633,2657,2689,2713,2729,2753,2777,2801,2833,2857,2897,2953,2969,2993,3001,3041,3049,3089,3121,3137,3169,3209,3217,3257,3281,3313,3329,3361,3433,3449,3457,3529,3593,3617,3649,3673,3697,3761,3769,3793,3833,3881,3889,3929,3961,3977,4001,4049,4057,4073,4097,4129,4153,4177,4201,4217,4241,4273,4289,4297,4337,4369,4409,4441,4457,4481,4513,4561,4633,4649,4657,4673,4729,4793,4801,4817,4889,4937,4969,4993,5009,5081,5113,5153,5209,5233,5273,5281,5297,5321,5393,5417,5441,5449,5521,5569,5617,5641,5657,5689,5729,5737,5801,5849,5857,5881,5897,5953,6001,6073,6089,6113,6121,6217,6257,6329,6337,6353,6361,6449,6473,6481,6521,6529,6553,6569,6673,6689,6737,6761,6793,6817,6833,6841,6857,6953,6961,6977,7001,7057,7081,7121,7129,7177,7193,7297,7321,7361,7369,7393,7417,7433,7457,7481,7489,7529,7537,7561,7577,7633,7649,7673,7681,7753,7769,7793,7817,7841,7873,7913,7937,7993,8009,8017,8081,8089,8161,8209,8233,8249,8273,8297,8329,8353,8369,8377,8513,8521,8537,8609,8633,8641,8681,8689,8713,8737,8753,8761,8849,8857,8929,8969,9001,9041,9049,9137,9161,9209,9241,9257,9281,9337,9377,9433,9473,9497,9521,9553,9601,9649,9673,9689,9697,9721,9769,9809,9817,9833,9857,9929]

private theorem census_mod_eight {b : ℕ} (hb : Squarefree b)
    (hp : ∀ p ∈ b.primeFactors, p%8=1) : b%8=1 := by
  nth_rw 1 [← Nat.prod_primeFactors_of_squarefree hb]
  apply Finset.prod_induction _ (fun a : ℕ => a%8=1)
  · intro a c ha hc
    rw [Nat.mul_mod,ha,hc]
  · decide
  · exact hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem param_table :
    (((List.range 1250).map (fun j => 8*j+1)).filter fun b => decide
      (1<b ∧ b∉({4721,4777,6497,6577,9881}:Finset ℕ) ∧ (∀ p∈b.primeFactors,p%8=1) ∧ Squarefree b)) = paramList := by
  decide +kernel

theorem small_parameter_mem {b : ℕ} (lo : 2≤b) (hi : b≤10000)
    (ne : b∉({4721,4777,6497,6577,9881}:Finset ℕ)) (sf : Squarefree b)
    (res : ∀ p∈b.primeFactors,p%8=1) : b∈paramList := by
  rw [←param_table]
  apply List.mem_filter.mpr;refine ⟨?_,decide_eq_true ⟨lo,ne,res,sf⟩⟩
  have eight := census_mod_eight sf res
  exact List.mem_map.mpr ⟨b/8,List.mem_range.mpr (by omega),by omega⟩

end SmallQuartic191889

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

def Chart.u (h : Chart) (m n : ℤ) := h.u₁*m+h.u₂*n
def Chart.v (h : Chart) (m n : ℤ) := h.v₁*m+h.v₂*n
end PrimeQuartic191889

namespace Gaussian191889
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
def squareBits (p : ℕ) : ℕ :=
  (List.range p).foldl (fun b t => b ||| 2^(t*t%p)) 0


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
end Gaussian191889

namespace PrimeQuartic191889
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
end PrimeQuartic191889



namespace PrimeQuartic191889

def aligned (p : ℕ) (a b : Chart) : Prop :=
  (p:ℤ) ∣ b.x₀*a.A-a.x₀*b.A ∧ (p:ℤ) ∣ b.x₀*a.C-a.x₀*b.C

def opposed (p : ℕ) (a b : Chart) : Prop :=
  (p:ℤ) ∣ b.x₀*a.A+a.x₀*b.A ∧ (p:ℤ) ∣ b.x₀*a.C+a.x₀*b.C

instance (p : ℕ) (a b : Chart) : Decidable (aligned p a b) := by unfold aligned; infer_instance
instance (p : ℕ) (a b : Chart) : Decidable (opposed p a b) := by unfold opposed; infer_instance

private theorem polar_ne_two {p : ℕ} (h : 2<p) : ¬(p:ℤ)∣2 := by
  intro e
  have e' : p∣2 := by exact_mod_cast e
  have := Nat.le_of_dvd (by decide : 0<2) e'; omega

private theorem polar_choose {N p : ℕ} (prime : p.Prime) (large : 2<p) (a : Chart)
    {P Q s t x y : ℤ} (ha : ¬(p:ℤ)∣a.x₀) (hx : ¬(p:ℤ)∣x)
    (sol : Solution N P Q s t x y) : ∃ x' : ℤ, (x'=x ∨ x'= -x) ∧
    Solution N P Q s t x' y ∧ ¬(p:ℤ)∣a.A*s+a.C*t-a.x₀*x' := by
  by_cases hp : (p:ℤ)∣a.A*s+a.C*t-a.x₀*x
  · refine ⟨-x, Or.inr rfl, ?_, ?_⟩
    · exact {sol with real:=by simpa using sol.real, copXY:=by simpa using sol.copXY,
                      unit:=by simpa using sol.unit,nx:=by simpa using sol.nx,
                      height:=by rw [show (-x)^4=x^4 by ring]; exact sol.height}
    · intro hn
      have hd := dvd_sub hn hp
      rw [show (a.A*s+a.C*t-a.x₀*(-x))-(a.A*s+a.C*t-a.x₀*x)=2*(a.x₀*x) by ring] at hd
      have pr:=Nat.prime_iff_prime_int.mp prime
      exact (pr.dvd_mul.mp hd).elim (polar_ne_two large) (fun h => (pr.dvd_mul.mp h).elim ha hx)
  · exact ⟨x, Or.inl rfl,sol,hp⟩

private theorem same_polar {p : ℕ} (prime : p.Prime) {a b : Chart} (pair : aligned p a b)
    (hb : ¬(p:ℤ)∣b.x₀) (s t x : ℤ) (h0 : ¬(p:ℤ)∣a.A*s+a.C*t-a.x₀*x) :
    ¬(p:ℤ)∣b.A*s+b.C*t-b.x₀*x := by
  intro bad
  have d := dvd_add (dvd_add (dvd_mul_of_dvd_left pair.1 s) (dvd_mul_of_dvd_left pair.2 t))
    (dvd_mul_of_dvd_right bad a.x₀)
  have e : (b.x₀*a.A-a.x₀*b.A)*s+(b.x₀*a.C-a.x₀*b.C)*t+a.x₀*(b.A*s+b.C*t-b.x₀*x) = b.x₀*(a.A*s+a.C*t-a.x₀*x) := by ring
  rw [e] at d
  exact ((Nat.prime_iff_prime_int.mp prime).dvd_mul.mp d).elim hb h0

private theorem opposite_polar {q : ℕ} (prime : q.Prime) (large : 2<q) {a b : Chart}
    (pair : opposed q a b) (ha : ¬(q:ℤ)∣a.x₀) (hb : ¬(q:ℤ)∣b.x₀)
    (s t x : ℤ) (hx : ¬(q:ℤ)∣x) (h0 : (q:ℤ)∣a.A*s+a.C*t-a.x₀*x) :
    ¬(q:ℤ)∣b.A*s+b.C*t-b.x₀*x := by
  intro h1
  have d:=dvd_sub (dvd_add (dvd_mul_of_dvd_left pair.1 s) (dvd_mul_of_dvd_left pair.2 t))
    (dvd_add (dvd_mul_of_dvd_right h0 b.x₀) (dvd_mul_of_dvd_right h1 a.x₀))
  have e : (b.x₀*a.A+a.x₀*b.A)*s+(b.x₀*a.C+a.x₀*b.C)*t - (b.x₀*(a.A*s+a.C*t-a.x₀*x)+a.x₀*(b.A*s+b.C*t-b.x₀*x)) = 2*(a.x₀*(b.x₀*x)) := by ring
  rw [e] at d
  have pr:=Nat.prime_iff_prime_int.mp prime
  exact (pr.dvd_mul.mp d).elim (polar_ne_two large) (fun u => (pr.dvd_mul.mp u).elim ha (fun v => (pr.dvd_mul.mp v).elim hb hx))

private theorem select_ordered {N p q : ℕ} {P Q s t x y : ℤ} (a b : Chart)
    (hp : p.Prime) (hq : q.Prime) (lp : 2<p) (lq : 2<q)
    (pa : ¬(p:ℤ)∣a.x₀) (pb : ¬(p:ℤ)∣b.x₀) (qa : ¬(q:ℤ)∣a.x₀) (qb : ¬(q:ℤ)∣b.x₀)
    (px : ¬(p:ℤ)∣x) (qx : ¬(q:ℤ)∣x) (sames : aligned p a b) (opps : opposed q a b)
    (sol : Solution N P Q s t x y) : ∃ h ∈ [a,b], ∃ x' : ℤ, Solution N P Q s t x' y ∧
      ¬(p:ℤ)∣h.A*s+h.C*t-h.x₀*x' ∧ ¬(q:ℤ)∣h.A*s+h.C*t-h.x₀*x' := by
  obtain ⟨x',sign,sol',p0⟩ := polar_choose hp lp a pa px sol
  obtain qx' : ¬(q:ℤ)∣x' := by rcases sign with eq|eq <;> simpa [eq] using qx
  by_cases q0 : (q:ℤ)∣a.A*s+a.C*t-a.x₀*x'
  · exact ⟨b,by simp,x',sol',same_polar hp sames pb _ _ _ p0,opposite_polar hq lq opps qa qb _ _ _ qx' q0⟩
  · exact ⟨a,by simp,x',sol',p0,q0⟩

theorem composite_sign_select {N p q : ℕ} {P Q s t x y : ℤ} (a b : Chart)
    (hp : p.Prime) (hq : q.Prime) (lp : 2<p) (lq : 2<q)
    (pa : ¬(p:ℤ)∣a.x₀) (pb : ¬(p:ℤ)∣b.x₀) (qa : ¬(q:ℤ)∣a.x₀) (qb : ¬(q:ℤ)∣b.x₀)
    (px : ¬(p:ℤ)∣x) (qx : ¬(q:ℤ)∣x)
    (flags : aligned p a b ∧ opposed q a b ∨ aligned q a b ∧ opposed p a b)
    (sol : Solution N P Q s t x y) : ∃ h ∈ [a,b], ∃ x' : ℤ, Solution N P Q s t x' y ∧
      ¬(p:ℤ)∣h.A*s+h.C*t-h.x₀*x' ∧ ¬(q:ℤ)∣h.A*s+h.C*t-h.x₀*x' := by
  rcases flags with ⟨h,k⟩|⟨h,k⟩
  · exact select_ordered a b hp hq lp lq pa pb qa qb px qx h k sol
  · obtain ⟨c,hc,x',sol',hq',hp'⟩ := select_ordered a b hq hp lq lp qa qb pa pb qx px h k sol
    exact ⟨c,hc,x',sol',hp',hq'⟩

end PrimeQuartic191889

namespace PrimeQuartic191889
namespace Compound

def Good (h : Chart) : Prop :=
  h.P^2+h.Q^2=(h.p:ℤ)^3 ∧ F h.P h.Q h.s₀ h.t₀=h.x₀^2 ∧ h.s₀*h.c-h.t₀*h.a=1

instance (h : Chart) : Decidable (Good h) := by unfold Good;infer_instance

private theorem two_denom {h : Chart} (valid : Good h) {u v k : ℤ} (huv : IsCoprime u v)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (fac : h.p=p*q)
    (hnp : ¬(p:ℤ)∣2*h.mkL u v) (hnq : ¬(q:ℤ)∣2*h.mkL u v)
    (dL : k∣2*h.mkL u v) (dF : k∣h.mkQuad u v) : k∣2 := by
  obtain ⟨hnorm,hbase,hdet⟩:=valid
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
  have copr {r : ℕ} (hr : r.Prime) (nh : ¬(r:ℤ)∣2*h.mkL u v) : IsCoprime k (r:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime];simp only [Int.natAbs_natCast]
    apply Nat.Coprime.symm;apply hr.coprime_iff_not_dvd.mpr
    intro hd;exact nh (((Int.natCast_dvd_natCast.mpr hd).trans Int.natAbs_dvd_self).trans dL)
  have cop : IsCoprime k (h.p:ℤ) := by
    rw [fac,Nat.cast_mul]
    exact (copr hp hnp).mul_right (copr hq hnq)
  exact (show IsCoprime k ((h.p:ℤ)^3) from cop.pow_right).dvd_of_dvd_mul_right dwhole

private theorem expand_chart {h : Chart} (base : F h.P h.Q h.s₀ h.t₀=h.x₀^2)
    (j m n : ℤ) : F h.P h.Q (h.s₀*j+h.a*m) (h.t₀*j+h.c*m)-(h.x₀*j+n)^2 =
    2*j*h.mkL m n + h.mkQuad m n := by
  unfold Chart.mkL Chart.mkQuad Chart.A Chart.C F
  unfold F at base
  linear_combination j^2*base

theorem cover {h : Chart} (valid : Good h) {s t x y : ℤ} (sol : Solution h.p h.P h.Q s t x y)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : 2<p) (hq2 : 2<q) (fac : h.p=p*q)
    (unit : ¬(p:ℤ)∣h.A*s+h.C*t-h.x₀*x) (unitq : ¬(q:ℤ)∣h.A*s+h.C*t-h.x₀*x) :
    ∃ u v : ℤ, Parameters h u v := by
  obtain ⟨norm,base,det⟩ := valid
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
  have un {r : ℕ} (pr : r.Prime) (pr2 : 2<r) (nt : ¬(r:ℤ)∣h.A*s+h.C*t-h.x₀*x) : ¬(r:ℤ)∣2*l := by
    intro hd
    rcases (Nat.prime_iff_prime_int.mp pr).dvd_mul.mp hd with hh|hl
    · have dn : r∣2 := by exact_mod_cast hh
      have := Nat.le_of_dvd (by decide : 0<2) dn;omega
    · apply nt;rw [←tangent,hL];exact dvd_mul_of_dvd_right hl _
  exact ⟨u,v,huv,s,t,x,y,k,sol,two_denom ⟨norm,base,det⟩ huv hp hq fac (un hp hp2 unit) (un hq hq2 unitq) dkL dkF,es,et,ex⟩

private theorem fourth_bound {a b p r : ℤ} (hr : 0≤r) (hp : 0≤p)
    (he : p*(a^2+b^2)^2<p*(r+1)^4) : |a|≤r := by
  by_contra! bad
  have low : r+1≤|a| := by omega
  have s : (r+1)^4≤(a^2+b^2)^2 := calc
    (r+1)^4 ≤ |a|^4 := by gcongr
    _ = (a^2)^2 := by rw [show 4=2*2 by decide,pow_mul,sq_abs]
    _ ≤ (a^2+b^2)^2 := by nlinarith only [sq_nonneg (a*b),sq_nonneg (b^2)]
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left s hp)) he

theorem gaussian_radius {h : Chart} (valid : Good h) (bd : h.Bounds) {s t x y : ℤ}
    (sol : Solution h.p h.P h.Q s t x y) : |s|≤h.R ∧ |t|≤h.R := by
  have z : F h.P h.Q s t^2+G h.P h.Q s t^2=x^4+y^4 := by
    rw [sol.real];rcases sol.imag with e|e <;> rw [e] <;> ring
  have norm := valid.1
  have eq : (h.p:ℤ)^3*(s^2+t^2)^2=x^4+y^4 := by
    rw [←norm,←z];unfold F G;ring
  have threshold := sol.height.trans_le bd.2.1
  rw [←eq] at threshold
  exact ⟨fourth_bound (a:=s) (b:=t) (p:=(h.p:ℤ)^3) (by positivity) (by positivity) threshold,
    fourth_bound (a:=t) (b:=s) (p:=(h.p:ℤ)^3) (by positivity) (by positivity) (by rw [add_comm (t^2)];exact threshold)⟩

theorem ellipse {h : Chart} (valid : Good h) (u v : ℤ) :
    h.weight u v= -(h.A*h.mkS u v+h.C*h.mkT u v) := by
  obtain ⟨norm,base,det⟩ := valid
  have tan := tangent_identity h base det
  have e : h.A*h.s₀+h.C*h.t₀=h.x₀^2 := by unfold Chart.A Chart.C;rw [←base];unfold F;ring
  have tn:=tan.trans norm
  unfold Chart.weight Chart.mkS Chart.mkT
  calc _= -(h.A*h.s₀+h.C*h.t₀)*h.mkQuad u v+2*(h.A*h.a+h.C*h.c)*u*h.mkL u v := by
          rw [e,←tn];unfold Chart.mkQuad Chart.mkL;ring
       _=_ := by ring

theorem weight_bound {h : Chart} (valid : Good h) (bd : h.Bounds) {u v : ℤ}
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

private theorem dual (a b c d W m n : ℤ) :
    (a*d-b*c)^2*W*m^2  ≤  (b^2+W*d^2)*((a*m+b*n)^2+W*(c*m+d*n)^2) := by
  nlinarith only [sq_nonneg (b*(a*m+b*n)+W*d*(c*m+d*n))]

private theorem radius_cert {m : ℤ} {U : ℕ} {w q B L : ℤ} (hw : 0 ≤ w) (_hq : 0 ≤ q)
    (dualBound : q^2*w*m^2 ≤ B*L) (cert : B*L<(U+1)^2*q^2*w) : |m| ≤ U := by
  by_contra! bad
  have low : (U:ℤ)+1 ≤ |m| := by omega
  have sq : ((U:ℤ)+1)^2 ≤ m^2 := by rw [←sq_abs m];gcongr
  nlinarith only [mul_le_mul_of_nonneg_right sq (mul_nonneg (sq_nonneg q) hw),dualBound,cert]

private theorem dualBounds {h : Chart} (valid : Good h) (bd : h.Bounds) {m n : ℤ}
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

theorem rectangle {h : Chart} (valid : Good h) (bd : h.Bounds) {u v : ℤ} (par : Parameters h u v) :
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
end Compound
end PrimeQuartic191889

namespace PrimeQuartic191889
open Gaussian191889

/-- All square computations for a nonzero row reduce to directions (t,1). -/
def directionMask (b : QuarticBox) (neg : Bool) (p : ℕ) : ℕ :=
  let sq:=squareBits p
  lowMask (fun t=>sq.testBit ((b.signed neg t 1%(p:ℤ)).toNat)) p

def infinityBit (b : QuarticBox) (neg : Bool) (p : ℕ) : Bool :=
  (squareBits p).testBit ((b.signed neg 1 0%(p:ℤ)).toNat)

private theorem homogeneous_mod {p : ℕ} (b : QuarticBox) (neg : Bool) {m n a c : ℤ} {d : ZMod p}
    (hm : (m:ZMod p)=d*(a:ZMod p)) (hn : (n:ZMod p)=d*(c:ZMod p)) :
    (b.signed neg m n : ZMod p)=d^4*(b.signed neg a c : ZMod p) := by
  cases neg <;> simp only [QuarticBox.signed,QuarticBox.eval,Bool.false_eq_true,if_false,if_true] <;>
    push_cast <;> rw [hm,hn] <;> ring

private theorem qr_scaled {p : ℕ} [Fact p.Prime] (b : QuarticBox) (neg : Bool)
    {m n a c z : ℤ} {d : ZMod p} (hd : d≠0) (hm : (m:ZMod p)=d*(a:ZMod p))
    (hn : (n:ZMod p)=d*(c:ZMod p)) (hz : b.signed neg m n=z^2) :
    (squareBits p).testBit ((b.signed neg a c%(p:ℤ)).toNat)=true := by
  have eq := homogeneous_mod b neg hm hn
  rw [hz] at eq
  push_cast at eq
  let u:= (z:ZMod p)/d^2
  have hw : (b.signed neg a c:ZMod p)=u^2 := by
    dsimp [u];field_simp;linear_combination -eq
  have hh : b.signed neg a c%(p:ℤ)= ((u.val*u.val:ℕ):ℤ)%(p:ℤ) := by
    apply (ZMod.intCast_eq_intCast_iff' ..).mp
    push_cast;simp [hw,pow_two]
  rw [hh,←Int.natCast_mod,Int.toNat_natCast];exact squareBits_spec (ZMod.val_lt u)

/-- Move the bit for direction t to the corresponding column in this row. -/
def permRow (p off n ds : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => permRow p off n ds t ||| (if ds.testBit t then 1 <<< ((t*n+off)%p) else 0)

private theorem permRow_spec {p off n ds t k : ℕ} (ht : t<k) (hbit : ds.testBit t=true) :
    (permRow p off n ds k).testBit ((t*n+off)%p)=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [permRow,Nat.testBit_lor,Bool.or_eq_true]
    by_cases eq : t=k
    · subst t;right;simp [hbit,Nat.shiftLeft_eq]
    · exact Or.inl (ih (by omega))

def projRow (p offset dirs : ℕ) (inf : Bool) (n : ℕ) : ℕ :=
  if n=0 then (if inf then lowMask (fun i=>decide (i≠offset)) p else 0)
  else permRow p offset n dirs p

theorem projRow_spec {p : ℕ} (hp : p.Prime) (b : QuarticBox) (neg : Bool) {i n : ℕ} {z : ℤ}
    (hc : IsCoprime ((i:ℤ)-b.U) (n:ℤ)) (hz : b.signed neg ((i:ℤ)-b.U) n=z^2) :
    (projRow p (b.U%p) (directionMask b neg p) (infinityBit b neg p) (n%p)).testBit (i%p)=true := by
  let _ : Fact p.Prime := ⟨hp⟩
  let m : ℤ := (i:ℤ)-b.U
  by_cases hn : (n:ZMod p)=0
  · have nm : n%p=0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff ..).mp hn)
    have hm : (m:ZMod p)≠0 := by
      obtain ⟨c,d,hcd⟩:=hc
      have x:=congrArg (fun w : ℤ=>(w:ZMod p)) hcd
      change (c*m+d*(n:ℤ):ℤ)=1 at hcd
      have y:=congrArg (fun w : ℤ=>(w:ZMod p)) hcd
      push_cast at y
      intro e;simp [e,hn] at y
    have hi : i%p≠b.U%p := by
      intro e;apply hm;dsimp [m];push_cast;apply sub_eq_zero.mpr
      exact (ZMod.natCast_eq_natCast_iff ..).2 e
    have fin : infinityBit b neg p=true := qr_scaled b neg hm (by simp [m]) (by simp [hn]) hz
    simp only [projRow,nm,if_true,fin]
    exact lowMask_spec _ (Nat.mod_lt _ hp.pos) (by simp [hi])
  · have nm : n%p≠0 := by intro e;exact hn ((ZMod.natCast_eq_zero_iff ..).2 (Nat.dvd_of_mod_eq_zero e))
    let t : ZMod p := (m:ZMod p)/n
    have em : (m:ZMod p)=(n:ZMod p)*((t.val:ℤ):ZMod p) := by simp [t,hn,mul_div_cancel₀]
    have pass : (directionMask b neg p).testBit t.val=true := by
      apply lowMask_spec _ (ZMod.val_lt t)
      exact qr_scaled b neg hn em (by simp) hz
    have ix : (t.val*(n%p)+b.U%p)%p=i%p := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      push_cast
      rw [show ((n%p:ℕ):ZMod p)=n from (ZMod.natCast_eq_natCast_iff ..).2 (Nat.mod_modEq n p),show ((b.U%p:ℕ):ZMod p)=b.U from (ZMod.natCast_eq_natCast_iff ..).2 (Nat.mod_modEq b.U p),ZMod.natCast_zmod_val]
      dsimp [m] at em;push_cast at em
      simpa [mul_comm] using (sub_eq_iff_eq_add.mp em).symm
    rw [projRow,if_neg nm,←ix]
    exact permRow_spec (ZMod.val_lt t) pass
end PrimeQuartic191889

namespace PrimeQuartic191889
open Gaussian191889

def packWords (p : ℕ) (row : ℕ→ℕ) : ℕ→ℕ
  | 0 => 0
  | n+1 => packWords p row n ||| (row n <<< (p*n))

private theorem packWords_spec (p : ℕ) (row : ℕ→ℕ) {n i len : ℕ} (hn : n<len)
    (h : (row n).testBit i=true) : (packWords p row len).testBit (p*n+i)=true := by
  induction len with
  | zero => omega
  | succ len ih =>
    rw [packWords,Nat.testBit_lor,Bool.or_eq_true]
    by_cases e : n=len
    · subst n;right;simpa [Nat.testBit_shiftLeft] using h
    · exact Or.inl (ih (by omega))

def projectData (b : QuarticBox) (neg : Bool) (p : ℕ) : Raw :=
  let off:=b.U%p
  let dirs:=directionMask b neg p
  let inf:=infinityBit b neg p
  (p,packWords p (projRow p off dirs inf) p)

def projectStripe (b : QuarticBox) (neg : Bool) (p : ℕ) : Stripe :=
  ⟨projectData b neg p,tile p 1 (((2*b.U+1)/p).log2+1)⟩

private theorem projectStripe_sound (b : QuarticBox) (neg : Bool) {p : ℕ} (hp : p.Prime)
    {i v : ℕ} (hi : i<2*b.U+1) (hc : IsCoprime ((i:ℤ)-b.U) (v:ℤ)) {z : ℤ}
    (hz : b.signed neg ((i:ℤ)-b.U) v=z^2) :
    (baseRow (projectData b neg p) v * (projectStripe b neg p).factor).testBit i=true := by
  have h:=projRow_spec hp b neg hc hz
  have packed:=packWords_spec p _ (Nat.mod_lt v hp.pos) h
  have row : (baseRow (projectData b neg p) v).testBit (i%p)=true := by
    simpa [baseRow,projectData,Nat.testBit_shiftRight,Nat.shiftLeft_eq,Nat.mod_lt i hp.pos] using packed
  have lt : baseRow (projectData b neg p) v < 2^p := by
    unfold baseRow;rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by dsimp [projectData];positivity)
  unfold projectStripe
  rw [←tile_as_mul _ _ hp.pos lt]
  apply tile_spec _ _ _ _ _ row
  have hb:=Nat.lt_log2_self (n:=(2*b.U+1)/p)
  have hu:=(Nat.div_lt_iff_lt_mul hp.pos).mp hb
  exact hi.trans_le (by simpa only [mul_comm p] using hu.le)

theorem directionFold (b : QuarticBox) (neg : Bool) {ps : List ℕ} {i v : ℕ}
    (hp : ∀ p∈ps, p.Prime) (hi : i<2*b.U+1) (hc : IsCoprime ((i:ℤ)-b.U) (v:ℤ))
    {z : ℤ} (hz : b.signed neg ((i:ℤ)-b.U) v=z^2) (acc : ℕ) (ha : acc.testBit i=true) :
    (applyStripes v acc (ps.map (projectStripe b neg))).testBit i=true := by
  induction ps generalizing acc with
  | nil => exact ha
  | cons p ps ih =>
    have h0 : acc≠0 := by rintro rfl;simp at ha
    simp only [List.map_cons,applyStripes,if_neg h0]
    apply ih (fun a h=>hp a (by simp [h])) _
    rw [Nat.testBit_land,Bool.and_eq_true]
    exact ⟨ha,projectStripe_sound b neg (hp p (by simp)) hi hc hz⟩
end PrimeQuartic191889

namespace PrimeQuartic191889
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

end PrimeQuartic191889

namespace PrimeQuartic191889
open Gaussian191889

def scanDirections (b : QuarticBox) (ps : List ℕ) (both : Bool) (test : ℕ→ℕ→Bool) (fuel lo len : ℕ) : Bool :=
  let pos:=ps.map (projectStripe b false)
  let neg:=ps.map (projectStripe b true)
  let full:=(1 <<< (2*b.U+1))-1
  (List.range len).all fun j=>
    let v:=lo+j
    let w:=applyStripes v full pos
    let bits:=if both then w ||| applyStripes v full neg else w
    visitSparseAt ((2*b.U+1).log2+1) (test v) fuel bits

theorem scanDirections_sound {b : QuarticBox} {ps : List ℕ} {both neg : Bool} {test : ℕ→ℕ→Bool}
    {fuel lo len i v : ℕ} (prime : ∀p∈ps, p.Prime) (hi : i<2*b.U+1) (hlo : lo≤v) (hhi : v<lo+len)
    (hc : IsCoprime ((i:ℤ)-b.U) (v:ℤ)) {z : ℤ} (hz : b.signed neg ((i:ℤ)-b.U) v=z^2)
    (mode : both=true ∨ neg=false) (cert : scanDirections b ps both test fuel lo len=true) : test v i=true := by
  simp only [scanDirections,List.all_eq_true] at cert
  have row:=cert (v-lo) (List.mem_range.mpr (by omega))
  rw [show lo+(v-lo)=v by omega] at row
  let full:=(1 <<< (2*b.U+1))-1
  have base:=(directionFold b neg prime hi hc hz full (by simp [full,Nat.shiftLeft_eq,hi]))
  apply visitSparseAt_sound _ row
  cases both <;> cases neg <;> simp_all [full]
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

namespace PrimeQuartic191889.General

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

theorem impossible_mod_prime {p b : ℕ} (hp : p.Prime)
    (hb : (p:ℤ) ∣ (b:ℤ)) {P Q s t x : ℤ} (hn : P^2+Q^2=(b:ℤ)^3)
    (bad : ∀ i : Fin p, ((i.val:ℤ)^2)%(p:ℤ) ≠ P%(p:ℤ))
    (unit : ¬(p:ℤ)∣x) (hf : F P Q s t=x^2) : False := by
  let : Fact p.Prime := ⟨hp⟩
  have hx : (x:ZMod p) ≠ 0 := fun hh => unit ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh)
  have hb0 : ((b:ℤ):ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hb
  have h : P*x^2=(P*s-Q*t)^2-(b:ℤ)^3*t^2 := by
    rw [←hf,←hn]
    unfold F
    ring
  have he := congrArg (fun a : ℤ => (a:ZMod p)) h
  push_cast at he hb0
  rw [hb0] at he
  simp only [zero_pow (by decide : 3≠0),zero_mul,sub_zero] at he
  let a : ZMod p := ((P:ZMod p)*s-(Q:ZMod p)*t)/(x:ZMod p)
  have ha : a^2=(P:ZMod p) := by
    dsimp [a]
    rw [div_pow,←he]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ hx)
  let i : Fin p := ⟨a.val,a.val_lt⟩
  apply bad i
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  push_cast
  simpa [i] using ha
theorem normalize {b p : ℕ} (hp : p.Prime) (hpb : p∣b)
    (B W : GaussianInt) (hB : B.norm=(b:ℤ)) (P Q : ℤ)
    (orbit : ((B^3).re^2=P^2 ∧ (B^3).im^2=Q^2) ∨
      ((B^3).re^2=Q^2 ∧ (B^3).im^2=P^2)) :
    let a := B^3*W^2
    0<a.re → a.re≤a.im → IsSquare a.re → IsSquare a.im → a.re.natAbs.Coprime a.im.natAbs →
    a.norm<capNorm → ∃ s t x y, Solution b P Q s t x y ∧
      ∀ pr : ℕ, pr.Prime → pr∣b → ¬(pr:ℤ)∣x := by
  let a := B^3*W^2
  change 0<a.re → a.re≤a.im → IsSquare a.re → IsSquare a.im → a.re.natAbs.Coprime a.im.natAbs →
    a.norm<capNorm → _
  rintro ha hord ⟨x,hx⟩ ⟨y,hy⟩ hcop hnorm
  have hxy : a.norm=x^4+y^4 := by
    rw [show a.norm=a.re^2+a.im^2 by simp [Zsqrtd.norm,pow_two],hx,hy]
    ring
  have hnormfac : a.norm=(b:ℤ)^3*W.norm^2 := by
    change Zsqrtd.normMonoidHom (B^3*W^2)=_
    rw [map_mul,map_pow,map_pow]
    change B.norm^3*W.norm^2=_
    rw [hB]
  have hd : (b:ℤ)∣x^4+y^4 := by rw [← hxy,hnormfac];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3≠0)) _
  have hc : x.natAbs.Coprime y.natAbs := by
    rw [hx,hy,Int.natAbs_mul,Int.natAbs_mul] at hcop
    exact (hcop.of_dvd_left (dvd_mul_right ..)).of_dvd_right (dvd_mul_right ..)
  have div₁ : (p:ℤ) ∣ (b:ℤ) := by exact_mod_cast hpb
  obtain ⟨hn₁,hn₂⟩ := both_units hp hc (div₁.trans hd)
  have hpx : ¬(b:ℤ)∣x := fun h=>hn₁ (div₁.trans h)
  have hpy : ¬(b:ℤ)∣y := fun h=>hn₂ (div₁.trans h)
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
  obtain ⟨s,t,x',y',hs⟩ := transport (p:=b) P Q c d W.re W.im x y orbit
    (by rw [←er,hx,pow_two]) (by rw [←ei,hy,pow_two]) hprim hc hpx hpy hnx hny (hxy ▸ hnorm)
  refine ⟨s,t,x',y',hs,?_⟩
  intro pr hpr hpdiv
  have he : (B^3).norm=(b:ℤ)^3 := by
    change Zsqrtd.normMonoidHom (B^3)=_
    rw [map_pow]
    change B.norm^3=_
    rw [hB]
  have hnormB : (B^3).re^2+(B^3).im^2=(b:ℤ)^3 := by simpa [Zsqrtd.norm,pow_two] using he
  have hn : P^2+Q^2=(b:ℤ)^3 := by
    rcases orbit with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rwa [h₁,h₂] at hnormB
    · rwa [h₁,h₂,add_comm] at hnormB
  have hf' : x'^4=(F P Q s t)^2 := by rw [hs.real];ring
  have hg' : y'^4=(G P Q s t)^2 := by rcases hs.imag with h|h <;> rw [h] <;> ring
  have hmax : x'^4+y'^4=(b:ℤ)^3*(s^2+t^2)^2 := by
    rw [hf',hg',←hn]
    unfold F G
    ring
  have hh : (b:ℤ) ∣ x'^4+y'^4 := ⟨(b:ℤ)^2*(s^2+t^2)^2,by rw [hmax];ring⟩
  exact (both_units hpr hs.copXY ((show (pr:ℤ) ∣ (b:ℤ) by exact_mod_cast hpdiv).trans hh)).1

end PrimeQuartic191889.General

namespace PrimeQuartic191889.General

def orbitMatches (c d : ℤ) (S : ℤ × ℤ) : Bool :=
  (c==S.1^2 && d==S.2^2) || (c==S.2^2 && d==S.1^2)

/-- A table of Gaussian shape orbits is complete if it covers every sum of two squares. -/
def shapesCheck {GCase : Type*} (b : ℕ) (pool : List GCase) (coords : GCase → ℤ×ℤ) : Bool :=
  (List.range 101).all fun k =>
    let rem := b-k^2
    let u := (k:ℤ)^2
    let v := (rem:ℤ)
    if k^2≤b ∧ rem.sqrt^2=rem then
      pool.any (fun x=>orbitMatches (u*(u-3*v)^2) (v*(3*u-v)^2) (coords x))
    else true

theorem shapesCheck_sound {GCase : Type*} {b : ℕ} {pool : List GCase} {coords : GCase → ℤ×ℤ}
    (hb : b≤10000) (checked : shapesCheck b pool coords = true)
    (B : GaussianInt) (norm : B.norm=(b:ℤ)) :
    ∃ t∈pool, ((B^3).re^2=(coords t).1^2 ∧ (B^3).im^2=(coords t).2^2) ∨
      ((B^3).re^2=(coords t).2^2 ∧ (B^3).im^2=(coords t).1^2) := by
  have hB : B.re^2+B.im^2=(b:ℤ) := by simpa [Zsqrtd.norm,pow_two] using norm
  have hre : (B.re.natAbs:ℤ)^2=B.re^2 := by simp
  have him : (B.im.natAbs:ℤ)^2=B.im^2 := by simp
  have hnat : B.re.natAbs^2+B.im.natAbs^2=b := by
    exact_mod_cast (show (B.re.natAbs:ℤ)^2 + (B.im.natAbs:ℤ)^2 = (b:ℤ) by rw [hre,him,hB])
  have small : B.re.natAbs<101 := by nlinarith
  have hr : b-B.re.natAbs^2=B.im.natAbs^2 := by omega
  have h:=List.all_eq_true.mp checked B.re.natAbs (List.mem_range.mpr small)
  dsimp only at h
  have ok : B.re.natAbs^2≤b ∧ (b-B.re.natAbs^2).sqrt^2=b-B.re.natAbs^2 := by
    rw [hr,Nat.sqrt_eq'];omega
  rw [if_pos ok] at h
  obtain ⟨t,mem,found⟩:=List.any_eq_true.mp h
  refine ⟨t,mem,?_⟩
  simp only [orbitMatches,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at found
  have c : (B^3).re^2 = B.re^2*(B.re^2-3*B.im^2)^2 := by
    simp [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul]; ring
  have d : (B^3).im^2 = B.im^2*(3*B.re^2-B.im^2)^2 := by
    simp [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul]; ring
  rw [c,d]
  rw [hr] at found
  simpa [hre,him] using found

end PrimeQuartic191889.General

namespace PrimeQuartic191889.AllSmall

def survivor (h : Chart) (b : QuarticBox) (v i : ℕ) : Bool :=
  let m:=(i:ℤ)-b.U
  let n:ℤ:=v
  if m.natAbs.gcd n.natAbs ≠ 1 then true else
    let z:=(b.eval m n).natAbs
    if z.sqrt^2 ≠ z then true else !(feasible h (h.u m n) (h.v m n))

theorem misses {h : Chart} {b : QuarticBox}
    (good : Compound.Good h) (bounds : h.Bounds) (eq : h.asBox=b)
    {u v : ℤ} (hrow : ∀n≤b.V, ∀i<2*b.U+1, IsCoprime ((i:ℤ)-b.U) (n:ℤ) →
      (∃ z : ℤ, b.eval ((i:ℤ)-b.U) n=z^2 ∨ b.eval ((i:ℤ)-b.U) n= -(z^2)) → survivor h b n i=true) :
    ¬ Parameters h u v := by
  intro par
  obtain ⟨m,n,hm,hn,hv,cop,pars⟩:=Compound.rectangle good bounds par
  have hit:=box_square pars
  rw [eq] at hit
  have hU : b.U=h.U := by rw [←eq];rfl
  have hV : b.V=h.V := by rw [←eq];rfl
  let i:=(m+(h.U:ℤ)).toNat
  have mi : (i:ℤ)-b.U=m := by dsimp [i];have := (abs_le.mp hm).1;rw [Int.toNat_of_nonneg (by omega)];omega
  have no : ((n.toNat:ℕ):ℤ)=n := Int.toNat_of_nonneg hn
  have ix : i<2*b.U+1 := by have := (abs_le.mp hm).2;omega
  have H:=hrow n.toNat (by omega) i ix (by simpa [mi,no] using cop) (by simpa [mi,no] using hit)
  have gcd : m.natAbs.gcd n.natAbs=1 := Int.isCoprime_iff_nat_coprime.mp cop
  have sq : (b.eval m n).natAbs.sqrt^2=(b.eval m n).natAbs := by
    obtain ⟨z,w|w⟩:=hit <;> simp [w,Int.natAbs_pow,Nat.sqrt_eq']
  simp [survivor,mi,no,gcd,sq,feasible_of_params pars] at H

abbrev window (h : Chart) (b : QuarticBox) (ps : List ℕ) (lo len : ℕ) :=
  scanDirections b ps true (survivor h b) (2*b.U+1) lo len

theorem window_sound {h : Chart} {b : QuarticBox} {ps : List ℕ} (hp : ∀p∈ps,p.Prime)
    {lo len n i : ℕ} (hl : lo≤n) (hh : n<lo+len) (hi : i<2*b.U+1)
    (cop : IsCoprime ((i:ℤ)-b.U) (n:ℤ)) (hit : ∃ z : ℤ, b.eval ((i:ℤ)-b.U) n=z^2 ∨ b.eval ((i:ℤ)-b.U) n= -(z^2))
    (ok : window h b ps lo len=true) : survivor h b n i=true := by
  obtain ⟨z,sg⟩:=hit
  obtain ⟨neg,hs⟩ : ∃ neg : Bool,b.signed neg ((i:ℤ)-b.U) n=z^2 := by
    rcases sg with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,by simp [QuarticBox.signed,e]⟩
  exact scanDirections_sound hp hi hl hh cop hs (Or.inl rfl) ok

end PrimeQuartic191889.AllSmall

namespace PrimeQuartic191889.AllSmall
def qs29 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
theorem primes29 : ∀ p∈qs29,p.Prime := by decide
def qs43 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
theorem primes43 : ∀ p∈qs43,p.Prime := by decide
def qs61 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
theorem primes61 : ∀ p∈qs61,p.Prime := by decide
end PrimeQuartic191889.AllSmall

namespace PrimeQuartic191889.AllSmall

structure Shape (b : ℕ) where
  P : ℤ
  Q : ℤ
  impossible : ∀ {s t x y : ℤ}, Solution b P Q s t x y →
    (∀ r : ℕ, r.Prime → r∣b → ¬(r:ℤ)∣x) → False

def primeShape (h : Chart) (valid : h.Valid) (no : ∀ {u v : ℤ}, ¬Parameters h u v) :
    Shape h.p where
  P := h.P
  Q := h.Q
  impossible sol _ := by
    obtain ⟨_,_,hp⟩ := cover h valid sol
    exact no hp

def doubleShape (a b : Chart) (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (lp : 2<p) (lq : 2<q)
    (fac : a.p=p*q) (sameN : b.p=a.p) (sameP : b.P=a.P) (sameQ : b.Q=a.Q)
    (ga : Compound.Good a) (gb : Compound.Good b)
    (pa : ¬(p:ℤ)∣a.x₀) (pb : ¬(p:ℤ)∣b.x₀) (qa : ¬(q:ℤ)∣a.x₀) (qb : ¬(q:ℤ)∣b.x₀)
    (flags : aligned p a b ∧ opposed q a b ∨ aligned q a b ∧ opposed p a b)
    (noA : ∀ {u v : ℤ}, ¬Parameters a u v) (noB : ∀ {u v : ℤ}, ¬Parameters b u v) :
    Shape a.p where
  P := a.P
  Q := a.Q
  impossible sol units := by
    have px := units p hp (fac ▸ dvd_mul_right _ _)
    have qx := units q hq (fac ▸ dvd_mul_left _ _)
    obtain ⟨h,hh,x',hs,hu,hv⟩ := composite_sign_select a b hp hq lp lq pa pb qa qb px qx flags sol
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl
    · obtain ⟨_,_,h⟩ := Compound.cover ga hs hp hq lp lq fac hu hv
      exact noA h
    · rw [←sameN,←sameP,←sameQ] at hs
      obtain ⟨_,_,h⟩ := Compound.cover gb hs hp hq lp lq (sameN.trans fac) hu hv
      exact noB h

def badShape (b p : ℕ) (P Q : ℤ) (hp : p.Prime) (dp : p∣b) (hn : P^2+Q^2=(b:ℤ)^3)
    (bad : ∀ i : Fin p, ((i.val:ℤ)^2)%(p:ℤ) ≠ P%(p:ℤ)) : Shape b where
  P := P
  Q := Q
  impossible sol units := General.impossible_mod_prime hp (by exact_mod_cast dp) hn bad (units p hp dp) sol.real

def Cleared (b : ℕ) : Prop :=
  ∀ B W : GaussianInt, B.norm=(b:ℤ) →
    let a:=B^3*W^2
    0<a.re → a.re≤a.im → IsSquare a.re → IsSquare a.im → a.re.natAbs.Coprime a.im.natAbs →
      a.norm<capNorm → False

theorem clearNorm (b p : ℕ) (hp : p.Prime) (hpb : p∣b) (limit : b≤10000) (pool : List (Shape b))
    (cert : General.shapesCheck b pool (fun v=>(v.P,v.Q))=true) : Cleared b := by
  intro B W norm
  dsimp only
  intro pos ord sqx sqy cop bound
  obtain ⟨S,_,horb⟩:=General.shapesCheck_sound limit cert B norm
  obtain ⟨_,_,_,_,hsol,units⟩:=General.normalize hp hpb B W norm S.P S.Q horb pos ord sqx sqy cop bound
  exact S.impossible hsol units

end PrimeQuartic191889.AllSmall

namespace PrimeQuartic191889.AllSmall
def curve0 : Chart := ⟨17,52,47,404,-321,3914,73,-58,4,2829,5,3536,158340380,8952,5163⟩
def poly0 : QuarticBox := ⟨-6799,12336,-8376,1712,14284,8952,5163⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck0_0 : PLift (window curve0 poly0 qs61 0 502=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck0_1 : PLift (window curve0 poly0 qs61 502 502=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck0_2 : PLift (window curve0 poly0 qs61 1004 502=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck0_3 : PLift (window curve0 poly0 qs61 1506 502=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck0_4 : PLift (window curve0 poly0 qs61 2008 502=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck0_5 : PLift (window curve0 poly0 qs61 2510 502=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck0_6 : PLift (window curve0 poly0 qs61 3012 502=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck0_7 : PLift (window curve0 poly0 qs61 3514 502=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck0_8 : PLift (window curve0 poly0 qs61 4016 502=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck0_9 : PLift (window curve0 poly0 qs61 4518 502=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck0_10 : PLift (window curve0 poly0 qs61 5020 144=true) := ⟨by decide +kernel⟩
theorem no0 {u v : ℤ} : ¬ Parameters curve0 u v := by
  apply misses (b:=poly0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤5163 at hV
  by_cases b2510 : n < 2510
  · by_cases b1004 : n < 1004
    · by_cases b502 : n < 502
      · exact window_sound primes61 (by omega) (by omega) hi hc hs ck0_0.down
      · exact window_sound primes61 (by omega) (by omega) hi hc hs ck0_1.down
    · by_cases b1506 : n < 1506
      · exact window_sound primes61 (by omega) (by omega) hi hc hs ck0_2.down
      · by_cases b2008 : n < 2008
        · exact window_sound primes61 (by omega) (by omega) hi hc hs ck0_3.down
        · exact window_sound primes61 (by omega) (by omega) hi hc hs ck0_4.down
  · by_cases b4016 : n < 4016
    · by_cases b3012 : n < 3012
      · exact window_sound primes61 (by omega) (by omega) hi hc hs ck0_5.down
      · by_cases b3514 : n < 3514
        · exact window_sound primes61 (by omega) (by omega) hi hc hs ck0_6.down
        · exact window_sound primes61 (by omega) (by omega) hi hc hs ck0_7.down
    · by_cases b4518 : n < 4518
      · exact window_sound primes61 (by omega) (by omega) hi hc hs ck0_8.down
      · by_cases b5020 : n < 5020
        · exact window_sound primes61 (by omega) (by omega) hi hc hs ck0_9.down
        · exact window_sound primes61 (by omega) (by omega) hi hc hs ck0_10.down

def curve1 : Chart := ⟨41,236,115,70,-23,1184,-3,1,1,-51,2,-101,81816422,5075,2274⟩
def poly1 : QuarticBox := ⟨23365,-22052,7734,11196,-816055,5075,2274⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck1_0 : PLift (window curve1 poly1 qs61 0 886=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck1_1 : PLift (window curve1 poly1 qs61 886 886=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck1_2 : PLift (window curve1 poly1 qs61 1772 503=true) := ⟨by decide +kernel⟩
theorem no1 {u v : ℤ} : ¬ Parameters curve1 u v := by
  apply misses (b:=poly1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤2274 at hV
  by_cases b886 : n < 886
  · exact window_sound primes61 (by omega) (by omega) hi hc hs ck1_0.down
  · by_cases b1772 : n < 1772
    · exact window_sound primes61 (by omega) (by omega) hi hc hs ck1_1.down
    · exact window_sound primes61 (by omega) (by omega) hi hc hs ck1_2.down

def curve2 : Chart := ⟨73,549,296,395,-197,10508,-2,1,1,-53,-4,213,53080649,2577,1897⟩
def poly2 : QuarticBox := ⟨-417776,618232,614508,1455208,985914,2577,1897⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck2_0 : PLift (window curve2 poly2 qs61 0 1500=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck2_1 : PLift (window curve2 poly2 qs61 1500 398=true) := ⟨by decide +kernel⟩
theorem no2 {u v : ℤ} : ¬ Parameters curve2 u v := by
  apply misses (b:=poly2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤1897 at hV
  by_cases b1500 : n < 1500
  · exact window_sound primes61 (by omega) (by omega) hi hc hs ck2_0.down
  · exact window_sound primes61 (by omega) (by omega) hi hc hs ck2_1.down

def curve3 : Chart := ⟨89,835,88,73,-17,2104,-30,7,1,-865,1,-864,45749449,2192,1691⟩
def poly3 : QuarticBox := ⟨607888,-638120,250500,-121480,-3246938,2192,1691⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck3_0 : PLift (window curve3 poly3 qs61 0 1500=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck3_1 : PLift (window curve3 poly3 qs61 1500 192=true) := ⟨by decide +kernel⟩
theorem no3 {u v : ℤ} : ¬ Parameters curve3 u v := by
  apply misses (b:=poly3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤1691 at hV
  by_cases b1500 : n < 1500
  · exact window_sound primes61 (by omega) (by omega) hi hc hs ck3_0.down
  · exact window_sound primes61 (by omega) (by omega) hi hc hs ck3_1.down

def curve4 : Chart := ⟨97,908,297,152,-53,4818,-43,15,1,-1363,0,1,42889360,3838,763⟩
def poly4 : QuarticBox := ⟨-501,-719372,-1029822,-19042028,-8602081,3838,763⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck4_0 : PLift (window curve4 poly4 qs61 0 764=true) := ⟨by decide +kernel⟩
theorem no4 {u v : ℤ} : ¬ Parameters curve4 u v := by
  apply misses (b:=poly4) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤763 at hV
  exact window_sound primes61 (by omega) (by omega) hi hc hs ck4_0.down

def curve5 : Chart := ⟨113,1001,664,303,-124,11243,22,-9,1,816,3,2449,38248952,1659,1581⟩
def poly5 : QuarticBox := ⟨1331464,4085028,-438852,5286256,-2212024,1659,1581⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck5_0 : PLift (window curve5 poly5 qs61 0 1500=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck5_1 : PLift (window curve5 poly5 qs61 1500 82=true) := ⟨by decide +kernel⟩
theorem no5 {u v : ℤ} : ¬ Parameters curve5 u v := by
  apply misses (b:=poly5) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤1581 at hV
  by_cases b1500 : n < 1500
  · exact window_sound primes61 (by omega) (by omega) hi hc hs ck5_0.down
  · exact window_sound primes61 (by omega) (by omega) hi hc hs ck5_1.down

def curve6 : Chart := ⟨137,1388,803,263,-122,11264,-97,45,-2,8309,1,-4154,33104569,1589,1187⟩
def poly6 : QuarticBox := ⟨1819079,4824456,1704072,9188608,-8579564,1589,1187⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck6_0 : PLift (window curve6 poly6 qs61 0 1188=true) := ⟨by decide +kernel⟩
theorem no6 {u v : ℤ} : ¬ Parameters curve6 u v := by
  apply misses (b:=poly6) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤1187 at hV
  exact window_sound primes61 (by omega) (by omega) hi hc hs ck6_0.down

def curve7 : Chart := ⟨193,2681,36,257,-5,13308,103,-2,-2,-10667,1,5334,25601204,1080,931⟩
def poly7 : QuarticBox := ⟨5603526,17145664,-10626816,30399232,-15318422,1080,931⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck7_0 : PLift (window curve7 poly7 qs61 0 932=true) := ⟨by decide +kernel⟩
theorem no7 {u v : ℤ} : ¬ Parameters curve7 u v := by
  apply misses (b:=poly7) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤931 at hV
  exact window_sound primes61 (by omega) (by omega) hi hc hs ck7_0.down

def curve8 : Chart := ⟨233,3544,299,271,20,15988,-122,-9,1,-7198,2,-14395,22228565,938,928⟩
def poly8 : QuarticBox := ⟨26537828,47831008,21296904,26685656,-13517269,938,928⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck8_0 : PLift (window curve8 poly8 qs61 0 929=true) := ⟨by decide +kernel⟩
theorem no8 {u v : ℤ} : ¬ Parameters curve8 u v := by
  apply misses (b:=poly8) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤928 at hV
  exact window_sound primes61 (by omega) (by omega) hi hc hs ck8_0.down

def curve9 : Chart := ⟨241,2636,2655,139,-130,10116,-31,29,1,-2256,-1,2257,21672828,1463,581⟩
def poly9 : QuarticBox := ⟨-5592140,-27429232,-26152680,-80855008,51191775,1463,581⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck9_0 : PLift (window curve9 poly9 qs61 0 582=true) := ⟨by decide +kernel⟩
theorem no9 {u v : ℤ} : ¬ Parameters curve9 u v := by
  apply misses (b:=poly9) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤581 at hV
  exact window_sound primes61 (by omega) (by omega) hi hc hs ck9_0.down

def curve10 : Chart := ⟨257,4048,767,262,-49,16966,123,-23,1,7965,-1,-7964,20652780,1610,404⟩
def poly10 : QuarticBox := ⟨-1031599,-16241112,-4137864,-233056256,201338764,1610,404⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck10_0 : PLift (window curve10 poly10 qs61 0 405=true) := ⟨by decide +kernel⟩
theorem no10 {u v : ℤ} : ¬ Parameters curve10 u v := by
  apply misses (b:=poly10) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤404 at hV
  exact window_sound primes61 (by omega) (by omega) hi hc hs ck10_0.down

def curve11 : Chart := ⟨281,3715,2896,274,-195,21145,-111,79,1,-8566,-1,8567,19315174,1651,387⟩
def poly11 : QuarticBox := ⟨-2243048,-27593072,-68883900,-305535516,114570332,1651,387⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck11_0 : PLift (window curve11 poly11 qs61 0 388=true) := ⟨by decide +kernel⟩
theorem no11 {u v : ℤ} : ¬ Parameters curve11 u v := by
  apply misses (b:=poly11) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤387 at hV
  exact window_sound primes61 (by omega) (by omega) hi hc hs ck11_0.down

def curve12 : Chart := ⟨313,3419,4356,483,-415,44216,-206,177,1,-18858,-4,75433,17814355,1177,521⟩
def poly12 : QuarticBox := ⟨-19153794,73012480,-92576208,122574736,116844802,1177,521⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck12_0 : PLift (window curve12 poly12 qs61 0 522=true) := ⟨by decide +kernel⟩
theorem no12 {u v : ℤ} : ¬ Parameters curve12 u v := by
  apply misses (b:=poly12) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤521 at hV
  exact window_sound primes61 (by omega) (by omega) hi hc hs ck12_0.down

def curve13 : Chart := ⟨337,6183,208,16,1,1253,-1,0,0,1,1,-79,16854114,1525,308⟩
def poly13 : QuarticBox := ⟨250896,-31614004,56838564,-785380912,314177208,1525,308⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck13_0 : PLift (window curve13 poly13 qs43 0 309=true) := ⟨by decide +kernel⟩
theorem no13 {u v : ℤ} : ¬ Parameters curve13 u v := by
  apply misses (b:=poly13) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤308 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck13_0.down

def curve14 : Chart := ⟨353,6424,1649,89,10,6878,-9,-1,1,-696,0,1,16277861,753,732⟩
def poly14 : QuarticBox := ⟨47933516,-235488368,216416832,-217568856,24331549,753,732⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck14_0 : PLift (window curve14 poly14 qs61 0 733=true) := ⟨by decide +kernel⟩
theorem no14 {u v : ℤ} : ¬ Parameters curve14 u v := by
  apply misses (b:=poly14) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤732 at hV
  exact window_sound primes61 (by omega) (by omega) hi hc hs ck14_0.down

def curve15 : Chart := ⟨401,7940,1199,470,91,39820,-31,-6,-2,5253,1,-2626,14793471,801,605⟩
def poly15 : QuarticBox := ⟨30396037,191754680,-79509192,296983840,-96101348,801,605⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck15_0 : PLift (window curve15 poly15 qs43 0 606=true) := ⟨by decide +kernel⟩
theorem no15 {u v : ℤ} : ¬ Parameters curve15 u v := by
  apply misses (b:=poly15) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤605 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck15_0.down

def curve16 : Chart := ⟨409,7460,3573,393,-142,37424,-119,43,1,-11332,1,-11331,14575917,1266,282⟩
def poly16 : QuarticBox := ⟨818108,-56284560,-173647800,-1413338400,-1649618483,1266,282⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck16_0 : PLift (window curve16 poly16 qs43 0 283=true) := ⟨by decide +kernel⟩
theorem no16 {u v : ℤ} : ¬ Parameters curve16 u v := by
  apply misses (b:=poly16) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤282 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck16_0.down

def curve17 : Chart := ⟨433,8676,2431,443,-160,42722,36,-13,1,3472,-2,-6943,13965691,879,379⟩
def poly17 : QuarticBox := ⟨-47753772,-62997040,-30976104,9937760,557003527,879,379⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck17_0 : PLift (window curve17 poly17 qs43 0 380=true) := ⟨by decide +kernel⟩
theorem no17 {u v : ℤ} : ¬ Parameters curve17 u v := by
  apply misses (b:=poly17) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤379 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck17_0.down

def curve18 : Chart := ⟨449,5060,8057,260,-209,31570,-51,41,1,-6193,2,-12385,13590756,800,465⟩
def poly18 : QuarticBox := ⟨44878195,58872916,28868178,-7238956,-734223833,800,465⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck18_0 : PLift (window curve18 poly18 qs43 0 466=true) := ⟨by decide +kernel⟩
theorem no18 {u v : ℤ} : ¬ Parameters curve18 u v := by
  apply misses (b:=poly18) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤465 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck18_0.down

def curve19 : Chart := ⟨457,5228,8253,201,-218,26192,71,-77,1,9252,-1,-9251,13411928,860,410⟩
def poly19 : QuarticBox := ⟨-73029796,-224152816,-204336888,-318005728,302578101,860,410⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck19_0 : PLift (window curve19 poly19 qs43 0 411=true) := ⟨by decide +kernel⟩
theorem no19 {u v : ℤ} : ¬ Parameters curve19 u v := by
  apply misses (b:=poly19) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤410 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck19_0.down

def curve20 : Chart := ⟨521,11869,740,95,18,10037,-37,-7,0,1,1,-3909,12156262,620,490⟩
def poly20 : QuarticBox := ⟨47030720,-443164068,-251614896,-683638756,-202721360,620,490⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck20_0 : PLift (window curve20 poly20 qs43 0 491=true) := ⟨by decide +kernel⟩
theorem no20 {u v : ℤ} : ¬ Parameters curve20 u v := by
  apply misses (b:=poly20) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤490 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck20_0.down

def curve21 : Chart := ⟨569,2140,13403,242,-345,45920,47,-67,1,8918,1,8919,11378740,900,310⟩
def poly21 : QuarticBox := ⟨17195020,-149389424,-226958784,-2218461352,-3325782995,900,310⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck21_0 : PLift (window curve21 poly21 qs43 0 311=true) := ⟨by decide +kernel⟩
theorem no21 {u v : ℤ} : ¬ Parameters curve21 u v := by
  apply misses (b:=poly21) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤310 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck21_0.down

def curve22 : Chart := ⟨577,13752,1727,171,-28,20196,55,-9,1,6496,0,1,11260210,540,383⟩
def poly22 : QuarticBox := ⟨-132816156,-742901792,-882564096,-1203296624,-82543913,540,383⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck22_0 : PLift (window curve22 poly22 qs43 0 384=true) := ⟨by decide +kernel⟩
theorem no22 {u v : ℤ} : ¬ Parameters curve22 u v := by
  apply misses (b:=poly22) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤383 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck22_0.down

def curve23 : Chart := ⟨593,12184,7751,311,-150,40342,-85,41,1,-11026,0,1,11031570,765,273⟩
def poly23 : QuarticBox := ⟨-7654684,-311723056,-394891752,-2453824016,-561480229,765,273⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck23_0 : PLift (window curve23 poly23 qs43 0 274=true) := ⟨by decide +kernel⟩
theorem no23 {u v : ℤ} : ¬ Parameters curve23 u v := by
  apply misses (b:=poly23) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤273 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck23_0.down

def curve24 : Chart := ⟨601,12024,8515,468,-337,62880,25,-18,1,3359,0,1,10921254,928,218⟩
def poly24 : QuarticBox := ⟨-15196935,-304387508,-1284980658,-4863381428,-2894805043,928,218⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck24_0 : PLift (window curve24 poly24 qs43 0 219=true) := ⟨by decide +kernel⟩
theorem no24 {u v : ℤ} : ¬ Parameters curve24 u v := by
  apply misses (b:=poly24) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤218 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck24_0.down

def curve25 : Chart := ⟨617,13232,7733,46,-7,5686,-13,2,0,1,1,-1608,10708151,783,290⟩
def poly25 : QuarticBox := ⟨7462703,-360159392,412610712,-2658831600,606942004,783,290⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck25_0 : PLift (window curve25 poly25 qs43 0 291=true) := ⟨by decide +kernel⟩
theorem no25 {u v : ℤ} : ¬ Parameters curve25 u v := by
  apply misses (b:=poly25) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤290 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck25_0.down

def curve26 : Chart := ⟨641,14425,7436,401,-275,53560,35,-24,1,4675,-1,-4674,10406024,760,278⟩
def poly26 : QuarticBox := ⟨-123818224,-634682184,-1030824204,-1628244344,869503942,760,278⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck26_0 : PLift (window curve26 poly26 qs43 0 279=true) := ⟨by decide +kernel⟩
theorem no26 {u v : ℤ} : ¬ Parameters curve26 u v := by
  apply misses (b:=poly26) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤278 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck26_0.down

def curve27 : Chart := ⟨673,2231,17316,37,-55,8172,-2,3,0,1,1,-443,10032682,697,319⟩
def poly27 : QuarticBox := ⟨-37755466,-722477464,-1949425548,-4307100904,-2372996976,697,319⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck27_0 : PLift (window curve27 poly27 qs43 0 320=true) := ⟨by decide +kernel⟩
theorem no27 {u v : ℤ} : ¬ Parameters curve27 u v := by
  apply misses (b:=poly27) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤319 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck27_0.down

def curve28 : Chart := ⟨697,17072,6867,32,-23,4308,7,-5,0,1,1,944,9772457,964,225⟩
def poly28 : QuarticBox := ⟨-21730819,-520486256,-2939813376,-10877886368,-10888460052,964,225⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck28_0 : PLift (window curve28 poly28 qs43 0 226=true) := ⟨by decide +kernel⟩
theorem no28 {u v : ℤ} : ¬ Parameters curve28 u v := by
  apply misses (b:=poly28) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤225 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck28_0.down

def curve29 : Chart := ⟨697,17072,6867,381,-88,52976,13,-3,1,1808,-1,-1807,9772457,433,405⟩
def poly29 : QuarticBox := ⟨-689500364,-586015824,-95422536,415303728,754497503,433,405⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck29_0 : PLift (window curve29 poly29 qs43 0 406=true) := ⟨by decide +kernel⟩
theorem no29 {u v : ℤ} : ¬ Parameters curve29 u v := by
  apply misses (b:=poly29) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤405 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck29_0.down

def curve30 : Chart := ⟨761,15941,13660,285,-161,46208,131,-74,1,21239,1,21240,9149342,451,337⟩
def poly30 : QuarticBox := ⟨348893152,-310349240,18468300,-688564600,-2073728222,451,337⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck30_0 : PLift (window curve30 poly30 qs43 0 338=true) := ⟨by decide +kernel⟩
theorem no30 {u v : ℤ} : ¬ Parameters curve30 u v := by
  apply misses (b:=poly30) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤337 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck30_0.down

def curve31 : Chart := ⟨769,20772,4825,386,11,55240,35,1,1,5009,-1,-5008,9077862,512,305⟩
def poly31 : QuarticBox := ⟨-238170377,-465303408,-192912840,-1138876944,2929981268,512,305⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck31_0 : PLift (window curve31 poly31 qs43 0 306=true) := ⟨by decide +kernel⟩
theorem no31 {u v : ℤ} : ¬ Parameters curve31 u v := by
  apply misses (b:=poly31) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤305 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck31_0.down

def curve32 : Chart := ⟨809,19852,11635,488,-103,75410,199,-42,1,30751,1,30752,8739105,651,224⟩
def poly32 : QuarticBox := ⟨91288513,-624068992,303242880,-4429916096,-4796828612,651,224⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck32_0 : PLift (window curve32 poly32 qs43 0 225=true) := ⟨by decide +kernel⟩
theorem no32 {u v : ℤ} : ¬ Parameters curve32 u v := by
  apply misses (b:=poly32) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤224 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck32_0.down

def curve33 : Chart := ⟨857,22997,10028,123,-47,20324,-34,13,0,1,1,-5618,8369369,374,303⟩
def poly33 : QuarticBox := ⟨-136329554,-2189944128,-1749368784,-3504218704,-577969486,374,303⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck33_0 : PLift (window curve33 poly33 qs43 0 304=true) := ⟨by decide +kernel⟩
theorem no33 {u v : ℤ} : ¬ Parameters curve33 u v := by
  apply misses (b:=poly33) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤303 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck33_0.down

def curve34 : Chart := ⟨881,25904,3575,225,-16,36476,-14,1,1,-2270,1,-2269,8197783,379,306⟩
def poly34 : QuarticBox := ⟨795395732,-47370928,-1107513408,-2698074888,-2439767765,379,306⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck34_0 : PLift (window curve34 poly34 qs43 0 307=true) := ⟨by decide +kernel⟩
theorem no34 {u v : ℤ} : ¬ Parameters curve34 u v := by
  apply misses (b:=poly34) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤306 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck34_0.down

def curve35 : Chart := ⟨929,23740,15433,352,-137,63122,-167,65,1,-29947,-1,29948,7878011,464,241⟩
def poly35 : QuarticBox := ⟨-366953117,-1033649448,375575208,-3920477248,4278377540,464,241⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck35_0 : PLift (window curve35 poly35 qs43 0 242=true) := ⟨by decide +kernel⟩
theorem no35 {u v : ℤ} : ¬ Parameters curve35 u v := by
  apply misses (b:=poly35) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤241 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck35_0.down

def curve36 : Chart := ⟨937,12168,25973,499,-274,96014,-224,123,1,-43101,2,-86201,7827510,455,291⟩
def poly36 : QuarticBox := ⟨799219277,1277897220,749534526,579136260,-3214206167,455,291⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck36_0 : PLift (window curve36 poly36 qs43 0 292=true) := ⟨by decide +kernel⟩
theorem no36 {u v : ℤ} : ¬ Parameters curve36 u v := by
  apply misses (b:=poly36) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤291 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck36_0.down

def curve37 : Chart := ⟨953,7756,28379,349,-292,77894,-49,41,1,-10937,1,-10936,7728740,452,282⟩
def poly37 : QuarticBox := ⟨627959999,-1133697768,664827528,-1281635776,-4252034444,452,282⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck37_0 : PLift (window curve37 poly37 qs43 0 283=true) := ⟨by decide +kernel⟩
theorem no37 {u v : ℤ} : ¬ Parameters curve37 u v := by
  apply misses (b:=poly37) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤282 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck37_0.down

def curve38 : Chart := ⟨977,28303,11468,232,-67,41867,-45,13,1,-8121,0,1,7585905,362,271⟩
def poly38 : QuarticBox := ⟨368721476,-2858211788,1547814552,-4985786412,-314109884,362,271⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck38_0 : PLift (window curve38 poly38 qs43 0 272=true) := ⟨by decide +kernel⟩
theorem no38 {u v : ℤ} : ¬ Parameters curve38 u v := by
  apply misses (b:=poly38) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤271 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck38_0.down

def curve39 : Chart := ⟨1009,31905,3052,221,9,39288,49,2,1,8711,0,1,7404743,339,284⟩
def poly39 : QuarticBox := ⟨-543685200,-3557569192,-1854644196,-4899579784,275733610,339,284⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck39_0 : PLift (window curve39 poly39 qs43 0 285=true) := ⟨by decide +kernel⟩
theorem no39 {u v : ℤ} : ¬ Parameters curve39 u v := by
  apply misses (b:=poly39) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤284 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck39_0.down

def curve40 : Chart := ⟨1033,31904,9189,349,-178,63378,100,-51,1,18160,0,1,7275337,448,234⟩
def poly40 : QuarticBox := ⟨-244565076,-2960054032,-5254885176,-10713783664,-3135795463,448,234⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck40_0 : PLift (window curve40 poly40 qs43 0 235=true) := ⟨by decide +kernel⟩
theorem no40 {u v : ℤ} : ¬ Parameters curve40 u v := by
  apply misses (b:=poly40) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤234 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck40_0.down

def curve41 : Chart := ⟨1049,30368,15235,309,-46,57170,-47,7,1,-8696,0,1,7191951,408,243⟩
def poly41 : QuarticBox := ⟨219031972,-2971670544,2425252416,-7998790664,559114271,408,243⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck41_0 : PLift (window curve41 poly41 qs43 0 244=true) := ⟨by decide +kernel⟩
theorem no41 {u v : ℤ} : ¬ Parameters curve41 u v := by
  apply misses (b:=poly41) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤243 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck41_0.down

def curve42 : Chart := ⟨1097,36272,2117,261,16,49436,-49,-3,1,-9281,0,1,6954619,333,252⟩
def poly42 : QuarticBox := ⟨-558298343,-4104413444,-2324301666,-6989480452,446613949,333,252⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck42_0 : PLift (window curve42 poly42 qs43 0 253=true) := ⟨by decide +kernel⟩
theorem no42 {u v : ℤ} : ¬ Parameters curve42 u v := by
  apply misses (b:=poly42) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤252 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck42_0.down

def curve43 : Chart := ⟨1129,35740,12717,80,-33,16030,17,-7,0,1,1,3407,6806250,436,180⟩
def poly43 : QuarticBox := ⟨-121167213,-2930925124,-8275034982,-21187024996,-12663156305,436,180⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck43_0 : PLift (window curve43 poly43 qs43 0 181=true) := ⟨by decide +kernel⟩
theorem no43 {u v : ℤ} : ¬ Parameters curve43 u v := by
  apply misses (b:=poly43) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤180 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck43_0.down

def curve44 : Chart := ⟨1153,29601,25624,461,-328,104189,-52,37,1,-11752,-1,11753,6699716,332,246⟩
def poly44 : QuarticBox := ⟨-3101745832,-3961928052,-1896984468,-325045200,3022793224,332,246⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck44_0 : PLift (window curve44 poly44 qs43 0 247=true) := ⟨by decide +kernel⟩
theorem no44 {u v : ℤ} : ¬ Parameters curve44 u v := by
  apply misses (b:=poly44) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤246 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck44_0.down

def curve45 : Chart := ⟨1193,37739,16544,186,-77,39443,29,-12,0,1,1,6150,6530524,277,255⟩
def poly45 : QuarticBox := ⟨-606729068,-7726256540,-10772935944,-12126343260,-3658167532,277,255⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck45_0 : PLift (window curve45 poly45 qs43 0 256=true) := ⟨by decide +kernel⟩
theorem no45 {u v : ℤ} : ¬ Parameters curve45 u v := by
  apply misses (b:=poly45) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤255 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck45_0.down

def curve46 : Chart := ⟨1201,31176,27575,405,-362,95466,113,-101,1,26636,1,26637,6497871,377,197⟩
def poly46 : QuarticBox := ⟨288001140,-1458158848,-4811023608,-19070798488,-24237910513,377,197⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck46_0 : PLift (window curve46 poly46 qs43 0 198=true) := ⟨by decide +kernel⟩
theorem no46 {u v : ℤ} : ¬ Parameters curve46 u v := by
  apply misses (b:=poly46) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤197 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck46_0.down

def curve47 : Chart := ⟨1217,42032,5983,279,16,56636,122,7,1,24765,1,24766,6433694,300,270⟩
def poly47 : QuarticBox := ⟨3800189923,1903352568,-1031714688,-3906615920,-3932285836,300,270⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck47_0 : PLift (window curve47 poly47 qs43 0 271=true) := ⟨by decide +kernel⟩
theorem no47 {u v : ℤ} : ¬ Parameters curve47 u v := by
  apply misses (b:=poly47) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤270 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck47_0.down

def curve48 : Chart := ⟨1241,14636,41195,291,-236,77990,-127,103,1,-34037,-1,34038,6340150,362,237⟩
def poly48 : QuarticBox := ⟨-1467180385,-1828115856,2171723520,-7563361376,7870687300,362,237⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck48_0 : PLift (window curve48 poly48 qs43 0 238=true) := ⟨by decide +kernel⟩
theorem no48 {u v : ℤ} : ¬ Parameters curve48 u v := by
  apply misses (b:=poly48) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤237 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck48_0.down

def curve49 : Chart := ⟨1241,14636,41195,87,-178,30380,22,-45,0,1,1,7682,6340150,363,252⟩
def poly49 : QuarticBox := ⟨-1446723617,-10291344456,-20137295928,-23177563264,-7761090700,363,252⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck49_0 : PLift (window curve49 poly49 qs43 0 253=true) := ⟨by decide +kernel⟩
theorem no49 {u v : ℤ} : ¬ Parameters curve49 u v := by
  apply misses (b:=poly49) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤252 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck49_0.down

def curve50 : Chart := ⟨1249,42705,11168,323,-107,68836,160,-53,1,34098,1,34099,6309668,288,238⟩
def poly50 : QuarticBox := ⟨1662120450,-266093576,-2472087732,-7761400424,-9132097888,288,238⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck50_0 : PLift (window curve50 poly50 qs43 0 239=true) := ⟨by decide +kernel⟩
theorem no50 {u v : ℤ} : ¬ Parameters curve50 u v := by
  apply misses (b:=poly50) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤238 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck50_0.down

def curve51 : Chart := ⟨1289,28888,36155,268,-331,72968,-17,21,1,-4629,1,-4628,6162241,288,258⟩
def poly51 : QuarticBox := ⟨1190835721,-48111264,-2792909784,-10907347984,-15842959828,288,258⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck51_0 : PLift (window curve51 poly51 qs43 0 259=true) := ⟨by decide +kernel⟩
theorem no51 {u v : ℤ} : ¬ Parameters curve51 u v := by
  apply misses (b:=poly51) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤258 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck51_0.down

def curve52 : Chart := ⟨1297,46548,3887,4,-1,854,1,0,0,1,1,223,6133712,1928,35⟩
def poly52 : QuarticBox := ⟨-314079,-174262468,-5859475794,-524613736516,-3032858419707,1928,35⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck52_0 : PLift (window curve52 poly52 qs43 0 36=true) := ⟨by decide +kernel⟩
theorem no52 {u v : ℤ} : ¬ Parameters curve52 u v := by
  apply misses (b:=poly52) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤35 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck52_0.down

def curve53 : Chart := ⟨1321,19315,43956,47,-69,15356,15,-22,0,1,1,4900,6049942,490,156⟩
def poly53 : QuarticBox := ⟨-237452802,-4341815888,-16035915264,-45850853552,-29833312126,490,156⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck53_0 : PLift (window curve53 poly53 qs43 0 157=true) := ⟨by decide +kernel⟩
theorem no53 {u v : ℤ} : ¬ Parameters curve53 u v := by
  apply misses (b:=poly53) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤156 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck53_0.down

def curve54 : Chart := ⟨1361,7409,49660,175,-179,55684,44,-45,1,14000,0,1,5916090,287,265⟩
def poly54 : QuarticBox := ⟨-2478404150,-11786954576,-9797527680,-11791316176,-534492410,287,265⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck54_0 : PLift (window curve54 poly54 qs43 0 266=true) := ⟨by decide +kernel⟩
theorem no54 {u v : ℤ} : ¬ Parameters curve54 u v := by
  apply misses (b:=poly54) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤265 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck54_0.down

def curve55 : Chart := ⟨1409,30548,43175,57,-34,15208,-5,3,0,1,1,-1336,5764280,482,138⟩
def poly55 : QuarticBox := ⟨-28038773,-3204558464,1098825600,-38895834688,8498905972,482,138⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck55_0 : PLift (window curve55 poly55 qs43 0 139=true) := ⟨by decide +kernel⟩
theorem no55 {u v : ℤ} : ¬ Parameters curve55 u v := by
  apply misses (b:=poly55) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤138 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck55_0.down

def curve56 : Chart := ⟨1433,43549,32344,67,-30,16921,-29,13,0,1,1,-7325,5691722,435,135⟩
def poly56 : QuarticBox := ⟨-58984364,-3695380468,-1113815688,-37454840532,2333846996,435,135⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck56_0 : PLift (window curve56 poly56 qs43 0 136=true) := ⟨by decide +kernel⟩
theorem no56 {u v : ℤ} : ¬ Parameters curve56 u v := by
  apply misses (b:=poly56) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤135 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck56_0.down

def curve57 : Chart := ⟨1481,15995,54704,126,-163,45563,-17,22,0,1,1,-6148,5552800,286,228⟩
def poly57 : QuarticBox := ⟨-1241960492,-12776803708,-16712370600,-22774693244,-5848897292,286,228⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck57_0 : PLift (window curve57 poly57 qs43 0 229=true) := ⟨by decide +kernel⟩
theorem no57 {u v : ℤ} : ¬ Parameters curve57 u v := by
  apply misses (b:=poly57) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤228 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck57_0.down

def curve58 : Chart := ⟨1489,57340,3663,431,-26,103416,-116,7,1,-27834,1,-27833,5530410,224,207⟩
def poly58 : QuarticBox := ⟨5320145540,249902192,-389361984,-2943081016,-8231100105,224,207⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck58_0 : PLift (window curve58 poly58 qs43 0 208=true) := ⟨by decide +kernel⟩
theorem no58 {u v : ℤ} : ¬ Parameters curve58 u v := by
  apply misses (b:=poly58) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤207 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck58_0.down

def curve59 : Chart := ⟨1553,18016,58489,127,-176,48448,-57,79,0,1,1,-21745,5358580,277,219⟩
def poly59 : QuarticBox := ⟨-1673773447,-15034623140,-19127788266,-25699897380,-5969416043,277,219⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck59_0 : PLift (window curve59 poly59 qs43 0 220=true) := ⟨by decide +kernel⟩
theorem no59 {u v : ℤ} : ¬ Parameters curve59 u v := by
  apply misses (b:=poly59) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤219 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck59_0.down

def curve60 : Chart := ⟨1601,63880,4799,35,-6,8830,6,-1,0,1,1,1514,5237630,578,79⟩
def poly60 : QuarticBox := ⟨-21123589,-2309440104,-3801856704,-119077783664,-8773459628,578,79⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck60_0 : PLift (window curve60 poly60 qs43 0 80=true) := ⟨by decide +kernel⟩
theorem no60 {u v : ℤ} : ¬ Parameters curve60 u v := by
  apply misses (b:=poly60) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤79 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck60_0.down

def curve61 : Chart := ⟨1609,62920,14373,484,9,120868,215,4,1,53691,1,53692,5218087,287,179⟩
def poly61 : QuarticBox := ⟨3284475295,-4777838112,-3268644840,-15049743888,-15929456140,287,179⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck61_0 : PLift (window curve61 poly61 qs43 0 180=true) := ⟨by decide +kernel⟩
theorem no61 {u v : ℤ} : ¬ Parameters curve61 u v := by
  apply misses (b:=poly61) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤179 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck61_0.down

def curve62 : Chart := ⟨1649,61175,27232,247,-137,66536,119,-66,0,1,1,32056,5122864,218,216⟩
def poly62 : QuarticBox := ⟨-2989921970,-22625451488,-24369391104,-25760822176,-5284400750,218,216⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck62_0 : PLift (window curve62 poly62 qs43 0 217=true) := ⟨by decide +kernel⟩
theorem no62 {u v : ℤ} : ¬ Parameters curve62 u v := by
  apply misses (b:=poly62) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤216 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck62_0.down

def curve63 : Chart := ⟨1649,61175,27232,228,-53,60551,-43,10,0,1,1,-11420,5122864,227,204⟩
def poly63 : QuarticBox := ⟨-139343800,-16186250428,2817641688,-19991202188,1360791008,227,204⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck63_0 : PLift (window curve63 poly63 qs43 0 205=true) := ⟨by decide +kernel⟩
theorem no63 {u v : ℤ} : ¬ Parameters curve63 u v := by
  apply misses (b:=poly63) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤204 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck63_0.down

def curve64 : Chart := ⟨1657,7668,67013,4,-19,2746,-1,5,0,1,1,-698,5104303,1389,56⟩
def poly64 : QuarticBox := ⟨-24285021,-2463450608,-85233014376,-1445063540624,-8308763592124,1389,56⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck64_0 : PLift (window curve64 poly64 qs43 0 57=true) := ⟨by decide +kernel⟩
theorem no64 {u v : ℤ} : ¬ Parameters curve64 u v := by
  apply misses (b:=poly64) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤56 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck64_0.down

def curve65 : Chart := ⟨1697,20108,66953,104,-269,50086,29,-75,0,1,1,13966,5013799,294,210⟩
def poly65 : QuarticBox := ⟨-5245705201,-32670655024,-62280751368,-64463438192,-20539127884,294,210⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck65_0 : PLift (window curve65 poly65 qs43 0 211=true) := ⟨by decide +kernel⟩
theorem no65 {u v : ℤ} : ¬ Parameters curve65 u v := by
  apply misses (b:=poly65) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤210 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck65_0.down

def curve66 : Chart := ⟨1721,49480,51469,113,-76,35072,-55,37,0,1,1,-17071,4961268,305,149⟩
def poly66 : QuarticBox := ⟨-489945763,-10705081932,-10929530130,-43779537356,-6695242103,305,149⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck66_0 : PLift (window curve66 poly66 qs43 0 150=true) := ⟨by decide +kernel⟩
theorem no66 {u v : ℤ} : ¬ Parameters curve66 u v := by
  apply misses (b:=poly66) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤149 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck66_0.down

def curve67 : Chart := ⟨1753,63261,37216,117,-14,31233,-25,3,0,1,1,-6675,4893188,341,143⟩
def poly67 : QuarticBox := ⟨294912452,-9972041556,19533164904,-62632480308,28040954164,341,143⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck67_0 : PLift (window curve67 poly67 qs43 0 144=true) := ⟨by decide +kernel⟩
theorem no67 {u v : ℤ} : ¬ Parameters curve67 u v := by
  apply misses (b:=poly67) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤143 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck67_0.down

def curve68 : Chart := ⟨1777,68912,29367,104,-41,29664,33,-13,0,1,1,9413,4843539,312,121⟩
def poly68 : QuarticBox := ⟨-319413991,-10041953420,-25638559962,-77604984236,-44150782107,312,121⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck68_0 : PLift (window curve68 poly68 qs43 0 122=true) := ⟨by decide +kernel⟩
theorem no68 {u v : ℤ} : ¬ Parameters curve68 u v := by
  apply misses (b:=poly68) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤121 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck68_0.down

def curve69 : Chart := ⟨1801,17605,74376,199,-273,86408,78,-107,1,33868,0,1,4795049,235,210⟩
def poly69 : QuarticBox := ⟨-5985673258,-30525007904,-32570255040,-33009543488,-4510658598,235,210⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck69_0 : PLift (window curve69 poly69 qs43 0 211=true) := ⟨by decide +kernel⟩
theorem no69 {u v : ℤ} : ¬ Parameters curve69 u v := by
  apply misses (b:=poly69) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤210 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck69_0.down

def curve70 : Chart := ⟨1873,41679,69524,45,-7,11232,13,-2,0,1,1,3239,4656129,619,85⟩
def poly70 : QuarticBox := ⟨111121654,-4936465816,37477572612,-266299375768,350060754576,619,85⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck70_0 : PLift (window curve70 poly70 qs43 0 86=true) := ⟨by decide +kernel⟩
theorem no70 {u v : ℤ} : ¬ Parameters curve70 u v := by
  apply misses (b:=poly70) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤85 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck70_0.down

def curve71 : Chart := ⟨1889,29320,76687,149,-394,71438,-45,119,0,1,1,-21575,4626519,255,218⟩
def poly71 : QuarticBox := ⟨-13644574885,-79144323484,-157024743798,-147302215836,-49694637257,255,218⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck71_0 : PLift (window curve71 poly71 qs43 0 219=true) := ⟨by decide +kernel⟩
theorem no71 {u v : ℤ} : ¬ Parameters curve71 u v := by
  apply misses (b:=poly71) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤218 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck71_0.down

def curve72 : Chart := ⟨1913,71251,43864,94,-17,27371,-11,2,0,1,1,-3204,4582918,356,116⟩
def poly72 : QuarticBox := ⟨147187412,-9264377692,4872395976,-85649443164,2388342724,356,116⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck72_0 : PLift (window curve72 poly72 qs43 0 117=true) := ⟨by decide +kernel⟩
theorem no72 {u v : ℤ} : ¬ Parameters curve72 u v := by
  apply misses (b:=poly72) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤116 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck72_0.down

def curve73 : Chart := ⟨1921,81575,20844,324,-25,94075,13,-1,0,1,1,3774,4568597,203,202⟩
def poly73 : QuarticBox := ⟨853577244,-33398948476,49064996964,-49762558576,16257195608,203,202⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck73_0 : PLift (window curve73 poly73 qs43 0 203=true) := ⟨by decide +kernel⟩
theorem no73 {u v : ℤ} : ¬ Parameters curve73 u v := by
  apply misses (b:=poly73) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤202 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck73_0.down

def curve74 : Chart := ⟨1921,81575,20844,432,-101,127321,77,-18,1,22694,0,1,4568597,221,154⟩
def poly74 : QuarticBox := ⟨-5923346668,-30012166468,-39601984200,-46926240004,-3441199788,221,154⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck74_0 : PLift (window curve74 poly74 qs43 0 155=true) := ⟨by decide +kernel⟩
theorem no74 {u v : ℤ} : ¬ Parameters curve74 u v := by
  apply misses (b:=poly74) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤154 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck74_0.down

def curve75 : Chart := ⟨1993,60931,64836,35,9,5372,-4,-1,0,1,1,-629,4444244,1159,70⟩
def poly75 : QuarticBox := ⟨112558914,-7730297528,186909708444,-2138266681544,8621428807456,1159,70⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck75_0 : PLift (window curve75 poly75 qs43 0 71=true) := ⟨by decide +kernel⟩
theorem no75 {u v : ℤ} : ¬ Parameters curve75 u v := by
  apply misses (b:=poly75) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤70 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck75_0.down

def curve76 : Chart := ⟨2017,74492,51543,167,-68,53886,-27,11,0,1,1,-8713,4404523,253,144⟩
def poly76 : QuarticBox := ⟨-492714409,-18821618324,20533355058,-62160508724,24316624131,253,144⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck76_0 : PLift (window curve76 poly76 qs43 0 145=true) := ⟨by decide +kernel⟩
theorem no76 {u v : ℤ} : ¬ Parameters curve76 u v := by
  apply misses (b:=poly76) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤144 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck76_0.down

def curve77 : Chart := ⟨2081,19721,92860,9,-5,3076,2,-1,0,1,1,657,4302534,1119,36⟩
def poly77 : QuarticBox := ⟨3425270,-1241236664,19309234452,-1180380362536,3023154180368,1119,36⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck77_0 : PLift (window curve77 poly77 qs43 0 37=true) := ⟨by decide +kernel⟩
theorem no77 {u v : ℤ} : ¬ Parameters curve77 u v := by
  apply misses (b:=poly77) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤36 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck77_0.down

def curve78 : Chart := ⟨2089,48088,82485,319,-274,125310,-78,67,1,-30640,-1,30641,4290170,213,187⟩
def poly78 : QuarticBox := ⟨-20321532276,9366141344,6102503424,-20189551216,18837191493,213,187⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck78_0 : PLift (window curve78 poly78 qs43 0 188=true) := ⟨by decide +kernel⟩
theorem no78 {u v : ℤ} : ¬ Parameters curve78 u v := by
  apply misses (b:=poly78) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤187 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck78_0.down

def curve79 : Chart := ⟨2113,65439,71776,329,-265,122488,-36,29,1,-13403,0,1,4253571,205,164⟩
def poly79 : QuarticBox := ⟨-7184217056,-42600700376,-49404736884,-58382247032,-8681962014,205,164⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck79_0 : PLift (window curve79 poly79 qs43 0 165=true) := ⟨by decide +kernel⟩
theorem no79 {u v : ℤ} : ¬ Parameters curve79 u v := by
  apply misses (b:=poly79) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤164 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck79_0.down

def curve80 : Chart := ⟨2129,520,98233,97,-110,45770,15,-17,0,1,1,7076,4229574,289,133⟩
def poly80 : QuarticBox := ⟨-275441803,-18468193112,-23992733568,-92971841872,-31930912660,289,133⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck80_0 : PLift (window curve80 poly80 qs43 0 134=true) := ⟨by decide +kernel⟩
theorem no80 {u v : ℤ} : ¬ Parameters curve80 u v := by
  apply misses (b:=poly80) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤133 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck80_0.down

def curve81 : Chart := ⟨2137,44172,88363,29,-4,7546,-7,1,0,1,1,-1832,4217693,772,58⟩
def poly81 : QuarticBox := ⟨62651571,-4345498616,59807077248,-716258529296,1581515694836,772,58⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck81_0 : PLift (window curve81 poly81 qs43 0 59=true) := ⟨by decide +kernel⟩
theorem no81 {u v : ℤ} : ¬ Parameters curve81 u v := by
  apply misses (b:=poly81) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤58 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck81_0.down

def curve82 : Chart := ⟨2153,36371,93044,117,-71,43132,-28,17,0,1,1,-10324,4194163,294,126⟩
def poly82 : QuarticBox := ⟨200376718,-17468698096,15141288576,-96588553008,21508200146,294,126⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck82_0 : PLift (window curve82 poly82 qs43 0 127=true) := ⟨by decide +kernel⟩
theorem no82 {u v : ℤ} : ¬ Parameters curve82 u v := by
  apply misses (b:=poly82) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤126 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck82_0.down

def curve83 : Chart := ⟨2161,83745,55484,297,-64,95673,-116,25,0,1,1,-37368,4182513,201,181⟩
def poly83 : QuarticBox := ⟨1483275772,-41178769188,55046164680,-67190598564,21459443612,201,181⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck83_0 : PLift (window curve83 poly83 qs43 0 182=true) := ⟨by decide +kernel⟩
theorem no83 {u v : ℤ} : ¬ Parameters curve83 u v := by
  apply misses (b:=poly83) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤181 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck83_0.down

def curve84 : Chart := ⟨2273,52504,94799,194,-65,64382,3,-1,0,1,1,994,4026973,253,146⟩
def poly84 : QuarticBox := ⟨1843178509,-33482137472,69624708744,-126551942704,56261303932,253,146⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck84_0 : PLift (window curve84 poly84 qs43 0 147=true) := ⟨by decide +kernel⟩
theorem no84 {u v : ℤ} : ¬ Parameters curve84 u v := by
  apply misses (b:=poly84) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤146 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck84_0.down

def curve85 : Chart := ⟨2281,93104,56565,120,-97,42208,-47,38,0,1,1,-16531,4016376,291,113⟩
def poly85 : QuarticBox := ⟨-1885145205,-26957441092,-77265249006,-182015773924,-87941935505,291,113⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck85_0 : PLift (window curve85 poly85 qs43 0 114=true) := ⟨by decide +kernel⟩
theorem no85 {u v : ℤ} : ¬ Parameters curve85 u v := by
  apply misses (b:=poly85) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤113 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck85_0.down

def curve86 : Chart := ⟨2297,37532,103493,234,-43,63784,49,-9,0,1,1,13355,3995375,265,153⟩
def poly86 : QuarticBox := ⟨4720210183,-42345750956,79783610106,-122282982988,37406104411,265,153⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck86_0 : PLift (window curve86 poly86 qs43 0 154=true) := ⟨by decide +kernel⟩
theorem no86 {u v : ℤ} : ¬ Parameters curve86 u v := by
  apply misses (b:=poly86) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤153 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck86_0.down

def curve87 : Chart := ⟨2377,26972,112707,13,-14,6348,1,-1,0,1,1,475,3894094,763,41⟩
def poly87 : QuarticBox := ⟨-12860897,-3082276508,-24526579206,-1023011775356,-1296484181949,763,41⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck87_0 : PLift (window curve87 poly87 qs43 0 42=true) := ⟨by decide +kernel⟩
theorem no87 {u v : ℤ} : ¬ Parameters curve87 u v := by
  apply misses (b:=poly87) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤41 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck87_0.down

def curve88 : Chart := ⟨2393,63011,98656,365,-301,156088,-154,127,1,-65857,1,-65856,3874550,191,168⟩
def poly88 : QuarticBox := ⟨13893779024,2754839512,-23703760956,-63504927496,-60580399738,191,168⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck88_0 : PLift (window curve88 poly88 qs43 0 169=true) := ⟨by decide +kernel⟩
theorem no88 {u v : ℤ} : ¬ Parameters curve88 u v := by
  apply misses (b:=poly88) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤168 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck88_0.down

def curve89 : Chart := ⟨2417,28748,115297,136,-149,67574,21,-23,0,1,1,10433,3845660,233,133⟩
def poly89 : QuarticBox := ⟨-1592274329,-34139684220,-31540529118,-106376555036,-17292819613,233,133⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck89_0 : PLift (window curve89 poly89 qs43 0 134=true) := ⟨by decide +kernel⟩
theorem no89 {u v : ℤ} : ¬ Parameters curve89 u v := by
  apply misses (b:=poly89) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤133 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck89_0.down

def curve90 : Chart := ⟨2441,36920,114811,95,-142,51830,-2,3,0,1,1,-1092,3817267,271,115⟩
def poly90 : QuarticBox := ⟨-2274981329,-35569807248,-105505100616,-232573314992,-129385173388,271,115⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck90_0 : PLift (window curve90 poly90 qs43 0 116=true) := ⟨by decide +kernel⟩
theorem no90 {u v : ℤ} : ¬ Parameters curve90 u v := by
  apply misses (b:=poly90) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤115 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck90_0.down

def curve91 : Chart := ⟨2473,86256,87659,27,-26,11298,-1,1,0,1,1,-419,3780160,529,48⟩
def poly91 : QuarticBox := ⟨-116457497,-7454050556,-79453232094,-867296991548,-1504286663229,529,48⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck91_0 : PLift (window curve91 poly91 qs29 0 49=true) := ⟨by decide +kernel⟩
theorem no91 {u v : ℤ} : ¬ Parameters curve91 u v := by
  apply misses (b:=poly91) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤48 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck91_0.down

def curve92 : Chart := ⟨2521,93205,85644,59,-18,21821,23,-7,0,1,1,8504,3726050,403,69⟩
def poly92 : QuarticBox := ⟨72410688,-11137573028,10261628676,-372795520112,33251362104,403,69⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck92_0 : PLift (window curve92 poly92 qs29 0 70=true) := ⟨by decide +kernel⟩
theorem no92 {u v : ℤ} : ¬ Parameters curve92 u v := by
  apply misses (b:=poly92) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤69 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck92_0.down

def curve93 : Chart := ⟨2593,112591,68976,205,-29,73872,99,-14,0,1,1,35674,3648181,219,122⟩
def poly93 : QuarticBox := ⟨1502000594,-40783095280,35204653488,-132652033024,22219184238,219,122⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck93_0 : PLift (window curve93 poly93 qs29 0 123=true) := ⟨by decide +kernel⟩
theorem no93 {u v : ℤ} : ¬ Parameters curve93 u v := by
  apply misses (b:=poly93) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤122 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck93_0.down

def curve94 : Chart := ⟨2609,124540,47423,85,36,21170,-26,-11,0,1,1,-6480,3631389,531,84⟩
def poly94 : QuarticBox := ⟨1043355767,-27502902480,226096433400,-1009251330640,1358902541908,531,84⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck94_0 : PLift (window curve94 poly94 qs43 0 85=true) := ⟨by decide +kernel⟩
theorem no94 {u v : ℤ} : ¬ Parameters curve94 u v := by
  apply misses (b:=poly94) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤84 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck94_0.down

def curve95 : Chart := ⟨2617,130203,31148,423,-349,128976,40,-33,0,1,1,12197,3623060,207,199⟩
def poly95 : QuarticBox := ⟨-36663533618,-181320158632,-287479082892,-230675193640,-62311468704,207,199⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck95_0 : PLift (window curve95 poly95 qs43 0 200=true) := ⟨by decide +kernel⟩
theorem no95 {u v : ℤ} : ¬ Parameters curve95 u v := by
  apply misses (b:=poly95) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤199 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck95_0.down

def curve96 : Chart := ⟨2633,133364,21629,253,74,83644,-106,-31,0,1,1,-35045,3606535,223,136⟩
def poly96 : QuarticBox := ⟨6259691873,-54478838676,55389912438,-120605365780,8648887309,223,136⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck96_0 : PLift (window curve96 poly96 qs43 0 137=true) := ⟨by decide +kernel⟩
theorem no96 {u v : ℤ} : ¬ Parameters curve96 u v := by
  apply misses (b:=poly96) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤136 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck96_0.down

def curve97 : Chart := ⟨2657,111152,80017,353,-58,129434,140,-23,0,1,1,51333,3582075,168,158⟩
def poly97 : QuarticBox := ⟨5150209069,-76668020716,61892897142,-94679389356,17109878849,168,158⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck97_0 : PLift (window curve97 poly97 qs29 0 159=true) := ⟨by decide +kernel⟩
theorem no97 {u v : ℤ} : ¬ Parameters curve97 u v := by
  apply misses (b:=poly97) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤158 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck97_0.down

def curve98 : Chart := ⟨2689,66680,122463,234,-29,72506,113,-14,0,1,1,35012,3550056,248,129⟩
def poly98 : QuarticBox := ⟨5697611685,-59776682192,127539649512,-222129599312,79301272092,248,129⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck98_0 : PLift (window curve98 poly98 qs43 0 130=true) := ⟨by decide +kernel⟩
theorem no98 {u v : ℤ} : ¬ Parameters curve98 u v := by
  apply misses (b:=poly98) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤129 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck98_0.down

def curve99 : Chart := ⟨2713,24309,139204,73,-5,15184,-29,2,0,1,1,-6041,3526476,618,66⟩
def poly99 : QuarticBox := ⟨720592446,-27996848120,369571839348,-2396106548792,5265000394592,618,66⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck99_0 : PLift (window curve99 poly99 qs43 0 67=true) := ⟨by decide +kernel⟩
theorem no99 {u v : ℤ} : ¬ Parameters curve99 u v := by
  apply misses (b:=poly99) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤66 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck99_0.down

def curve100 : Chart := ⟨2729,40435,136708,323,-223,147992,-42,29,0,1,1,-19244,3510958,165,164⟩
def poly100 : QuarticBox := ⟨1639271570,-82812747904,-60422966976,-92806859232,-21422645330,165,164⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck100_0 : PLift (window curve100 poly100 qs29 0 165=true) := ⟨by decide +kernel⟩
theorem no100 {u v : ℤ} : ¬ Parameters curve100 u v := by
  apply misses (b:=poly100) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤164 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck100_0.down

def curve101 : Chart := ⟨2753,132964,56441,385,-6,141296,-64,1,0,1,1,-23489,3487977,173,155⟩
def poly101 : QuarticBox := ⟨7749641669,-101491819412,175925088798,-190926043668,67593656209,173,155⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck101_0 : PLift (window curve101 poly101 qs29 0 156=true) := ⟨by decide +kernel⟩
theorem no101 {u v : ℤ} : ¬ Parameters curve101 u v := by
  apply misses (b:=poly101) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤155 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck101_0.down

def curve102 : Chart := ⟨2777,25828,144043,299,-214,139856,102,-73,0,1,1,47709,3465344,166,156⟩
def poly102 : QuarticBox := ⟨2975734199,-84900978708,63777468954,-105282583604,20564718091,166,156⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck102_0 : PLift (window curve102 poly102 qs29 0 157=true) := ⟨by decide +kernel⟩
theorem no102 {u v : ℤ} : ¬ Parameters curve102 u v := by
  apply misses (b:=poly102) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤156 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck102_0.down

def curve103 : Chart := ⟨2801,136060,58849,478,-441,171572,155,-143,1,55636,0,1,3443051,196,182⟩
def poly103 : QuarticBox := ⟨-123528636844,-413636932896,-506876430624,-291857034176,-55361309213,196,182⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck103_0 : PLift (window curve103 poly103 qs43 0 183=true) := ⟨by decide +kernel⟩
theorem no103 {u v : ℤ} : ¬ Parameters curve103 u v := by
  apply misses (b:=poly103) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤182 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck103_0.down

def curve104 : Chart := ⟨2833,34416,146809,243,-94,91842,106,-41,0,1,1,40061,3413842,213,128⟩
def poly104 : QuarticBox := ⟨5799459773,-74460490460,160084945254,-260045853500,109879052097,213,128⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck104_0 : PLift (window curve104 poly104 qs29 0 129=true) := ⟨by decide +kernel⟩
theorem no104 {u v : ℤ} : ¬ Parameters curve104 u v := by
  apply misses (b:=poly104) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤128 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck104_0.down

def curve105 : Chart := ⟨2857,120752,93483,136,-161,56544,49,-58,0,1,1,20373,3392311,287,105⟩
def poly105 : QuarticBox := ⟨-5982082859,-65009448732,-190147457394,-378841430076,-161942275951,287,105⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck105_0 : PLift (window curve105 poly105 qs43 0 106=true) := ⟨by decide +kernel⟩
theorem no105 {u v : ℤ} : ¬ Parameters curve105 u v := by
  apply misses (b:=poly105) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤105 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck105_0.down

def curve106 : Chart := ⟨2897,41668,150257,178,-57,65068,25,-8,0,1,1,9137,3357121,255,105⟩
def poly106 : QuarticBox := ⟨3427030739,-47550007700,67183979442,-237093650548,22686472583,255,105⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck106_0 : PLift (window curve106 poly106 qs29 0 106=true) := ⟨by decide +kernel⟩
theorem no106 {u v : ℤ} : ¬ Parameters curve106 u v := by
  apply misses (b:=poly106) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤105 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck106_0.down

def curve107 : Chart := ⟨2953,99396,125981,406,-207,182484,51,-26,1,22922,0,1,3309259,157,156⟩
def poly107 : QuarticBox := ⟨50040136596,-157098841664,151912359624,-114794696552,-1338833017,157,156⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck107_0 : PLift (window curve107 poly107 qs29 0 157=true) := ⟨by decide +kernel⟩
theorem no107 {u v : ℤ} : ¬ Parameters curve107 u v := by
  apply misses (b:=poly107) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤156 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck107_0.down

def curve108 : Chart := ⟨2969,100280,126947,81,-226,13558,19,-53,0,1,1,3192,3295874,1329,111⟩
def poly108 : QuarticBox := ⟨-9322497065,-461998954344,-8582708261568,-70887609794096,-219489171845692,1329,111⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck108_0 : PLift (window curve108 poly108 qs43 0 112=true) := ⟨by decide +kernel⟩
theorem no108 {u v : ℤ} : ¬ Parameters curve108 u v := by
  apply misses (b:=poly108) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤111 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck108_0.down

def curve109 : Chart := ⟨3001,71451,148060,65,-189,37248,-11,32,0,1,1,-6302,3269481,414,93⟩
def poly109 : QuarticBox := ⟨-6418848830,-113499204848,-717541472208,-2119055903168,-2227887455298,414,93⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck109_0 : PLift (window curve109 poly109 qs43 0 94=true) := ⟨by decide +kernel⟩
theorem no109 {u v : ℤ} : ¬ Parameters curve109 u v := by
  apply misses (b:=poly109) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤93 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck109_0.down

def curve110 : Chart := ⟨3041,163735,36236,259,-87,106664,-128,43,0,1,1,-52714,3237174,169,107⟩
def poly110 : QuarticBox := ⟨-5222404678,-80374973936,-96284848080,-208301080032,-47784898058,169,107⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck110_0 : PLift (window curve110 poly110 qs29 0 108=true) := ⟨by decide +kernel⟩
theorem no110 {u v : ℤ} : ¬ Parameters curve110 u v := by
  apply misses (b:=poly110) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤107 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck110_0.down

def curve111 : Chart := ⟨3049,47115,161632,437,-373,234808,198,-169,1,106388,1,106389,3230801,156,149⟩
def poly111 : QuarticBox := ⟨46866831510,25991759224,-12644646108,-62278804424,-77489811952,156,149⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck111_0 : PLift (window curve111 poly111 qs29 0 150=true) := ⟨by decide +kernel⟩
theorem no111 {u v : ℤ} : ¬ Parameters curve111 u v := by
  apply misses (b:=poly111) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤149 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck111_0.down

def curve112 : Chart := ⟨3089,155815,72088,160,21,58615,-61,-8,0,1,1,-22349,3199373,269,91⟩
def poly112 : QuarticBox := ⟨2860738792,-57557532572,221872560132,-615862175632,449006269240,269,91⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck112_0 : PLift (window curve112 poly112 qs29 0 92=true) := ⟨by decide +kernel⟩
theorem no112 {u v : ℤ} : ¬ Parameters curve112 u v := by
  apply misses (b:=poly112) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤91 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck112_0.down

def curve113 : Chart := ⟨3121,127881,118520,259,-421,108440,8,-13,0,1,1,3350,3174739,244,148⟩
def poly113 : QuarticBox := ⟨-40944195918,-221239044400,-395907046800,-379034697760,-102717398962,244,148⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck113_0 : PLift (window curve113 poly113 qs43 0 149=true) := ⟨by decide +kernel⟩
theorem no113 {u v : ℤ} : ¬ Parameters curve113 u v := by
  apply misses (b:=poly113) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤148 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck113_0.down

def curve114 : Chart := ⟨3137,175448,9407,316,-181,113348,-103,59,0,1,1,-36945,3162587,206,132⟩
def poly114 : QuarticBox := ⟨-19438684951,-137106964276,-240225515994,-297862088052,-81732257099,206,132⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck114_0 : PLift (window curve114 poly114 qs29 0 133=true) := ⟨by decide +kernel⟩
theorem no114 {u v : ℤ} : ¬ Parameters curve114 u v := by
  apply misses (b:=poly114) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤132 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck114_0.down

def curve115 : Chart := ⟨3169,142615,107172,391,-261,184288,3,-2,1,1414,0,1,3138605,132,128⟩
def poly115 : QuarticBox := ⟨-31574259302,-167256590656,-155038616688,-159912821104,-20024108010,132,128⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck115_0 : PLift (window curve115 poly115 qs29 0 129=true) := ⟨by decide +kernel⟩
theorem no115 {u v : ℤ} : ¬ Parameters curve115 u v := by
  apply misses (b:=poly115) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤128 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck115_0.down

def curve116 : Chart := ⟨3209,85277,160540,347,-166,162521,23,-11,0,1,1,10772,3109217,163,135⟩
def poly116 : QuarticBox := ⟨5082369112,-111163791764,-118633784604,-187832540464,-63109008584,163,135⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck116_0 : PLift (window curve116 poly116 qs29 0 136=true) := ⟨by decide +kernel⟩
theorem no116 {u v : ℤ} : ¬ Parameters curve116 u v := by
  apply misses (b:=poly116) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤135 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck116_0.down

def curve117 : Chart := ⟨3217,162008,83943,106,11,40062,-29,-3,0,1,1,-10963,3103416,322,70⟩
def poly117 : QuarticBox := ⟨1310829101,-38415796820,177605523318,-826236846548,665832542337,322,70⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck117_0 : PLift (window curve117 poly117 qs29 0 71=true) := ⟨by decide +kernel⟩
theorem no117 {u v : ℤ} : ¬ Parameters curve117 u v := by
  apply misses (b:=poly117) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤70 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck117_0.down

def curve118 : Chart := ⟨3257,155288,102157,267,-458,59002,-130,223,0,1,1,-28725,3074787,484,153⟩
def poly118 : QuarticBox := ⟨-52125287311,-612924893268,-2688851901282,-5273579722196,-3852418765019,484,153⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck118_0 : PLift (window curve118 poly118 qs43 0 154=true) := ⟨by decide +kernel⟩
theorem no118 {u v : ℤ} : ¬ Parameters curve118 u v := by
  apply misses (b:=poly118) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤153 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck118_0.down

def curve119 : Chart := ⟨3281,124135,141104,295,-471,149920,-119,190,0,1,1,-60476,3057902,182,144⟩
def poly119 : QuarticBox := ⟨-53518952014,-253082875744,-359797963584,-304625099904,-65322734738,182,144⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck119_0 : PLift (window curve119 poly119 qs29 0 145=true) := ⟨by decide +kernel⟩
theorem no119 {u v : ℤ} : ¬ Parameters curve119 u v := by
  apply misses (b:=poly119) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤144 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck119_0.down

def curve120 : Chart := ⟨3281,124135,141104,365,-347,193220,-142,135,0,1,1,-75171,3057902,138,133⟩
def poly120 : QuarticBox := ⟨-29636247986,-142783151576,8997172644,-120898878856,22982955808,138,133⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck120_0 : PLift (window curve120 poly120 qs29 0 134=true) := ⟨by decide +kernel⟩
theorem no120 {u v : ℤ} : ¬ Parameters curve120 u v := by
  apply misses (b:=poly120) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤133 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck120_0.down

def curve121 : Chart := ⟨3313,77464,174249,25,-52,17088,-12,25,0,1,1,-8203,3035724,485,43⟩
def poly121 : QuarticBox := ⟨-563670071,-28354619020,-421852382202,-3535572201004,-8769872821227,485,43⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck121_0 : PLift (window curve121 poly121 qs29 0 44=true) := ⟨by decide +kernel⟩
theorem no121 {u v : ℤ} : ¬ Parameters curve121 u v := by
  apply misses (b:=poly121) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤43 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck121_0.down

def curve122 : Chart := ⟨3329,187175,43108,468,25,199675,131,7,0,1,1,55892,3024774,137,135⟩
def poly122 : QuarticBox := ⟨13794639092,-144002454044,-76062101772,-151047792016,-35420719720,137,135⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck122_0 : PLift (window curve122 poly122 qs29 0 136=true) := ⟨by decide +kernel⟩
theorem no122 {u v : ℤ} : ¬ Parameters curve122 u v := by
  apply misses (b:=poly122) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤135 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck122_0.down

def curve123 : Chart := ⟨3361,137745,137816,133,-220,61925,26,-43,0,1,1,12107,3003149,308,97⟩
def poly123 : QuarticBox := ⟨-12293304576,-157506636628,-685704608844,-1473064001872,-1062026805832,308,97⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck123_0 : PLift (window curve123 poly123 qs43 0 98=true) := ⟨by decide +kernel⟩
theorem no123 {u v : ℤ} : ¬ Parameters curve123 u v := by
  apply misses (b:=poly123) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤97 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck123_0.down

def curve124 : Chart := ⟨3433,199341,26884,81,-5,36396,-16,1,0,1,1,-7190,2955786,279,50⟩
def poly124 : QuarticBox := ⟨14247614,-29300451328,25995559728,-902077137136,252046006146,279,50⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck124_0 : PLift (window curve124 poly124 qs29 0 51=true) := ⟨by decide +kernel⟩
theorem no124 {u v : ℤ} : ¬ Parameters curve124 u v := by
  apply misses (b:=poly124) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤50 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck124_0.down

def curve125 : Chart := ⟨3449,157880,126893,159,-194,76666,50,-61,0,1,1,24110,2945496,247,92⟩
def poly125 : QuarticBox := ⟨-11307695975,-149944859752,-617668248768,-1307514159312,-927488197828,247,92⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck125_0 : PLift (window curve125 poly125 qs29 0 93=true) := ⟨by decide +kernel⟩
theorem no125 {u v : ℤ} : ¬ Parameters curve125 u v := by
  apply misses (b:=poly125) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤92 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck125_0.down

def curve126 : Chart := ⟨3457,115588,167193,107,-82,58992,-30,23,0,1,1,-16541,2940382,241,70⟩
def poly126 : QuarticBox := ⟨-1238351299,-51630188452,-110612104098,-633324097348,-264593484039,241,70⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck126_0 : PLift (window curve126 poly126 qs29 0 71=true) := ⟨by decide +kernel⟩
theorem no126 {u v : ℤ} : ¬ Parameters curve126 u v := by
  apply misses (b:=poly126) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤70 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck126_0.down

def curve127 : Chart := ⟨3529,199045,65808,157,-27,72932,64,-11,0,1,1,29730,2895273,203,70⟩
def poly127 : QuarticBox := ⟨-113376150,-61258807424,-40684585200,-514283458064,-104876208250,203,70⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck127_0 : PLift (window curve127 poly127 qs29 0 71=true) := ⟨by decide +kernel⟩
theorem no127 {u v : ℤ} : ¬ Parameters curve127 u v := by
  apply misses (b:=poly127) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤70 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck127_0.down

def curve128 : Chart := ⟨3593,214004,24221,396,-85,183422,-191,41,0,1,1,-88469,2856508,135,108⟩
def poly128 : QuarticBox := ⟨-10783505669,-147537810900,111323182362,-239877449044,73355351207,135,108⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck128_0 : PLift (window curve128 poly128 qs29 0 109=true) := ⟨by decide +kernel⟩
theorem no128 {u v : ℤ} : ¬ Parameters curve128 u v := by
  apply misses (b:=poly128) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤108 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck128_0.down

def curve129 : Chart := ⟨3617,136708,169207,422,-277,231116,-195,128,0,1,1,-106796,2842280,129,128⟩
def poly129 : QuarticBox := ⟨-14810714419,-188066521744,128428723968,-203427009504,51773629036,129,128⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck129_0 : PLift (window curve129 poly129 qs29 0 129=true) := ⟨by decide +kernel⟩
theorem no129 {u v : ℤ} : ¬ Parameters curve129 u v := by
  apply misses (b:=poly129) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤128 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck129_0.down

def curve130 : Chart := ⟨3649,116793,186940,259,-279,160500,13,-14,0,1,1,8056,2823566,152,106⟩
def poly130 : QuarticBox := ⟨-18890632346,-205431179504,-440219934336,-587820550544,-243340166742,152,106⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck130_0 : PLift (window curve130 poly130 qs29 0 107=true) := ⟨by decide +kernel⟩
theorem no130 {u v : ℤ} : ¬ Parameters curve130 u v := by
  apply misses (b:=poly130) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤106 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck130_0.down

def curve131 : Chart := ⟨3649,116793,186940,359,-229,199160,-58,37,0,1,1,-32177,2823566,134,120⟩
def poly131 : QuarticBox := ⟨-4913645046,-173639229832,52243515996,-219500869288,28860453808,134,120⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck131_0 : PLift (window curve131 poly131 qs29 0 121=true) := ⟨by decide +kernel⟩
theorem no131 {u v : ℤ} : ¬ Parameters curve131 u v := by
  apply misses (b:=poly131) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤120 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck131_0.down

def curve132 : Chart := ⟨3673,86544,205091,13,-54,7086,-6,25,0,1,1,-3249,2809717,1261,40⟩
def poly132 : QuarticBox := ⟨-684892753,-85395131964,-3970978950798,-82529082614940,-639541951520789,1261,40⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck132_0 : PLift (window curve132 poly132 qs43 0 41=true) := ⟨by decide +kernel⟩
theorem no132 {u v : ℤ} : ¬ Parameters curve132 u v := by
  apply misses (b:=poly132) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤40 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck132_0.down

def curve133 : Chart := ⟨3697,212652,72863,49,-4,23146,-12,1,0,1,1,-5671,2796026,374,38⟩
def poly133 : QuarticBox := ⟨90418671,-21176264132,63463944306,-2012919530084,1192347505643,374,38⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck133_0 : PLift (window curve133 poly133 qs29 0 39=true) := ⟨by decide +kernel⟩
theorem no133 {u v : ℤ} : ¬ Parameters curve133 u v := by
  apply misses (b:=poly133) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤38 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck133_0.down

def curve134 : Chart := ⟨3761,70616,219575,107,-68,60640,-11,7,0,1,1,-6237,2760265,248,65⟩
def poly134 : QuarticBox := ⟨470995343,-56592894284,57903943722,-825935911596,180990026755,248,65⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck134_0 : PLift (window curve134 poly134 qs29 0 66=true) := ⟨by decide +kernel⟩
theorem no134 {u v : ℤ} : ¬ Parameters curve134 u v := by
  apply misses (b:=poly134) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤65 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck134_0.down

def curve135 : Chart := ⟨3769,138203,185580,282,-313,173815,91,-101,0,1,1,56089,2755870,139,104⟩
def poly135 : QuarticBox := ⟨-27820275096,-212857989676,-261877482096,-358329550156,-67835903032,139,104⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck135_0 : PLift (window curve135 poly135 qs29 0 105=true) := ⟨by decide +kernel⟩
theorem no135 {u v : ℤ} : ¬ Parameters curve135 u v := by
  apply misses (b:=poly135) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤104 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck135_0.down

def curve136 : Chart := ⟨3793,231759,29276,136,5,65123,27,1,0,1,1,12928,2742781,217,60⟩
def poly136 : QuarticBox := ⟨855949236,-62935764220,113054432412,-843609383536,346924323752,217,60⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck136_0 : PLift (window curve136 poly136 qs29 0 61=true) := ⟨by decide +kernel⟩
theorem no136 {u v : ℤ} : ¬ Parameters curve136 u v := by
  apply misses (b:=poly136) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤60 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck136_0.down

def curve137 : Chart := ⟨3833,236896,13939,319,-272,94864,95,-81,0,1,1,28253,2721286,290,116⟩
def poly137 : QuarticBox := ⟨-40722800653,-414567020964,-1507975890558,-2560263423940,-1551117534089,290,116⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck137_0 : PLift (window curve137 poly137 qs43 0 117=true) := ⟨by decide +kernel⟩
theorem no137 {u v : ℤ} : ¬ Parameters curve137 u v := by
  apply misses (b:=poly137) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤116 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck137_0.down

def curve138 : Chart := ⟨3881,200860,134579,235,-228,122770,67,-65,0,1,1,35003,2696004,181,92⟩
def poly138 : QuarticBox := ⟨-21087987061,-204037386932,-489626606694,-790162145428,-315785119177,181,92⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck138_0 : PLift (window curve138 poly138 qs29 0 93=true) := ⟨by decide +kernel⟩
theorem no138 {u v : ℤ} : ¬ Parameters curve138 u v := by
  apply misses (b:=poly138) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤92 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck138_0.down

def curve139 : Chart := ⟨3889,178687,163980,49,-59,27480,5,-6,0,1,1,2806,2691844,386,43⟩
def poly139 : QuarticBox := ⟨-1210266634,-50631407056,-574110230064,-3986490239776,-7564503683718,386,43⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck139_0 : PLift (window curve139 poly139 qs29 0 44=true) := ⟨by decide +kernel⟩
theorem no139 {u v : ℤ} : ¬ Parameters curve139 u v := by
  apply misses (b:=poly139) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤43 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck139_0.down

def curve140 : Chart := ⟨3929,241045,50492,23,-18,9551,9,-7,0,1,1,3752,2671264,751,29⟩
def poly140 : QuarticBox := ⟨-189234400,-21809313868,-767147017764,-14691787730576,-86384125143160,751,29⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck140_0 : PLift (window curve140 poly140 qs29 0 30=true) := ⟨by decide +kernel⟩
theorem no140 {u v : ℤ} : ¬ Parameters curve140 u v := by
  apply misses (b:=poly140) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤29 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck140_0.down

def curve141 : Chart := ⟨3961,151020,198341,118,-189,74532,5,-8,0,1,1,3159,2655062,241,71⟩
def poly141 : QuarticBox := ⟨-11059334857,-177972177756,-886712126166,-2308277079996,-1965049890341,241,71⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck141_0 : PLift (window curve141 poly141 qs29 0 72=true) := ⟨by decide +kernel⟩
theorem no141 {u v : ℤ} : ¬ Parameters curve141 u v := by
  apply misses (b:=poly141) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤71 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck141_0.down

def curve142 : Chart := ⟨3961,151020,198341,277,-226,169432,38,-31,0,1,1,23243,2655062,141,95⟩
def poly142 : QuarticBox := ⟨-13820266407,-191067776564,-216046894746,-431371712084,-91678625051,141,95⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck142_0 : PLift (window curve142 poly142 qs29 0 96=true) := ⟨by decide +kernel⟩
theorem no142 {u v : ℤ} : ¬ Parameters curve142 u v := by
  apply misses (b:=poly142) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤95 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck142_0.down

def curve143 : Chart := ⟨3977,174512,180133,117,-112,70148,-47,45,0,1,1,-28179,2647047,213,59⟩
def poly143 : QuarticBox := ⟨-4367358211,-99291603116,-421284760914,-1427604632268,-1103734037303,213,59⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck143_0 : PLift (window curve143 poly143 qs29 0 60=true) := ⟨by decide +kernel⟩
theorem no143 {u v : ℤ} : ¬ Parameters curve143 u v := by
  apply misses (b:=poly143) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤59 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck143_0.down

def curve144 : Chart := ⟨3977,174512,180133,429,-298,250354,-131,91,0,1,1,-76449,2647047,120,113⟩
def poly144 : QuarticBox := ⟨-27464599687,-236811835964,95587899486,-253605320572,57311979101,120,113⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck144_0 : PLift (window curve144 poly144 qs29 0 114=true) := ⟨by decide +kernel⟩
theorem no144 {u v : ℤ} : ¬ Parameters curve144 u v := by
  apply misses (b:=poly144) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤113 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck144_0.down

def curve145 : Chart := ⟨4001,117551,224120,255,-313,178616,22,-27,0,1,1,15410,2635129,147,99⟩
def poly145 : QuarticBox := ⟨-26148075410,-279712038576,-653178369648,-890019765664,-392962796782,147,99⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck145_0 : PLift (window curve145 poly145 qs29 0 100=true) := ⟨by decide +kernel⟩
theorem no145 {u v : ℤ} : ¬ Parameters curve145 u v := by
  apply misses (b:=poly145) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤99 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck145_0.down

def curve146 : Chart := ⟨4049,2585,257632,99,-164,91223,32,-53,0,1,1,29483,2611665,208,72⟩
def poly146 : QuarticBox := ⟨-4488159160,-98826046364,-77555804556,-722746677552,60248313400,208,72⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck146_0 : PLift (window curve146 poly146 qs29 0 73=true) := ⟨by decide +kernel⟩
theorem no146 {u v : ℤ} : ¬ Parameters curve146 u v := by
  apply misses (b:=poly146) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤72 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck146_0.down

def curve147 : Chart := ⟨4057,236808,103427,142,41,56326,45,13,0,1,1,17847,2607802,297,64⟩
def poly147 : QuarticBox := ⟨4669033593,-98708339084,510306516366,-1892952343052,1536889498381,297,64⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck147_0 : PLift (window curve147 poly147 qs29 0 65=true) := ⟨by decide +kernel⟩
theorem no147 {u v : ℤ} : ¬ Parameters curve147 u v := by
  apply misses (b:=poly147) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤64 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck147_0.down

def curve148 : Chart := ⟨4073,72956,249491,32,-5,12358,13,-2,0,1,1,5001,2600115,617,29⟩
def poly148 : QuarticBox := ⟨225895589,-23096749148,611491125174,-10357740095964,45974754150601,617,29⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck148_0 : PLift (window curve148 poly148 qs29 0 30=true) := ⟨by decide +kernel⟩
theorem no148 {u v : ℤ} : ¬ Parameters curve148 u v := by
  apply misses (b:=poly148) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤29 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck148_0.down

def curve149 : Chart := ⟨4097,12287,261952,43,-419,85468,-4,39,0,1,1,-7952,2588683,287,93⟩
def poly149 : QuarticBox := ⟨-45946955582,-603287280272,-2904854885376,-6341462306544,-5100052998754,287,93⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck149_0 : PLift (window curve149 poly149 qs29 0 94=true) := ⟨by decide +kernel⟩
theorem no149 {u v : ℤ} : ¬ Parameters curve149 u v := by
  apply misses (b:=poly149) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤93 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck149_0.down

def curve150 : Chart := ⟨4097,12287,261952,23,-343,51904,11,-164,0,1,1,24822,2588683,420,83⟩
def poly150 : QuarticBox := ⟨-30873682526,-609568435280,-4477228237392,-14739538649664,-18035031410242,420,83⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck150_0 : PLift (window curve150 poly150 qs43 0 84=true) := ⟨by decide +kernel⟩
theorem no150 {u v : ℤ} : ¬ Parameters curve150 u v := by
  apply misses (b:=poly150) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤83 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck150_0.down

def curve151 : Chart := ⟨4129,236233,120780,149,68,41289,46,21,0,1,1,12741,2573621,430,66⟩
def poly151 : QuarticBox := ⟨6909975572,-194081610708,1939998198780,-9025484075664,15118172210152,430,66⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck151_0 : PLift (window curve151 poly151 qs29 0 67=true) := ⟨by decide +kernel⟩
theorem no151 {u v : ℤ} : ¬ Parameters curve151 u v := by
  apply misses (b:=poly151) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤66 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck151_0.down

def curve152 : Chart := ⟨4153,155664,217709,450,-113,227322,-223,56,0,1,1,-112651,2562459,141,111⟩
def poly152 : QuarticBox := ⟨25475117479,-223861558660,-134083366302,-345005234596,-106472735517,141,111⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck152_0 : PLift (window curve152 poly152 qs29 0 112=true) := ⟨by decide +kernel⟩
theorem no152 {u v : ℤ} : ¬ Parameters curve152 u v := by
  apply misses (b:=poly152) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤111 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck152_0.down

def curve153 : Chart := ⟨4177,109863,246592,64,1,20453,-1,0,0,1,1,-332,2551408,526,39⟩
def poly153 : QuarticBox := ⟨1023856704,-59545770100,1119998595792,-10789165102612,34023021739568,526,39⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck153_0 : PLift (window curve153 poly153 qs29 0 40=true) := ⟨by decide +kernel⟩
theorem no153 {u v : ℤ} : ¬ Parameters curve153 u v := by
  apply misses (b:=poly153) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤39 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck153_0.down

def curve154 : Chart := ⟨4201,248120,112149,382,-149,208482,-141,55,0,1,1,-76953,2540468,117,89⟩
def poly154 : QuarticBox := ⟨-14369577593,-230754336900,-44033056542,-380101539300,15419223107,117,89⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck154_0 : PLift (window curve154 poly154 qs29 0 90=true) := ⟨by decide +kernel⟩
theorem no154 {u v : ℤ} : ¬ Parameters curve154 u v := by
  apply misses (b:=poly154) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤89 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck154_0.down

def curve155 : Chart := ⟨4217,133837,238912,289,-447,214856,75,-116,0,1,1,55758,2533236,134,102⟩
def poly155 : QuarticBox := ⟨-62361528998,-313491497648,-257897185872,-362190205920,-5588951434,134,102⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck155_0 : PLift (window curve155 poly155 qs29 0 103=true) := ⟨by decide +kernel⟩
theorem no155 {u v : ℤ} : ¬ Parameters curve155 u v := by
  apply misses (b:=poly155) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤102 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck155_0.down

def curve156 : Chart := ⟨4241,271505,50636,49,-37,21536,4,-3,0,1,1,1765,2522476,497,38⟩
def poly156 : QuarticBox := ⟨-932220778,-52632254920,-886634445468,-8406591765000,-23417727454928,497,38⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck156_0 : PLift (window curve156 poly156 qs29 0 39=true) := ⟨by decide +kernel⟩
theorem no156 {u v : ℤ} : ¬ Parameters curve156 u v := by
  apply misses (b:=poly156) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤38 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck156_0.down

def curve157 : Chart := ⟨4273,279136,10089,305,126,144082,-46,-19,0,1,1,-21731,2508295,173,88⟩
def poly157 : QuarticBox := ⟨22232749221,-211830404764,319763116278,-665344235452,106449442089,173,88⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck157_0 : PLift (window curve157 poly157 qs29 0 89=true) := ⟨by decide +kernel⟩
theorem no157 {u v : ℤ} : ¬ Parameters curve157 u v := by
  apply misses (b:=poly157) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤88 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck157_0.down

def curve158 : Chart := ⟨4289,100888,262145,148,-129,102668,-39,34,0,1,1,-27056,2501274,188,68⟩
def poly158 : QuarticBox := ⟨-2472638257,-119495412960,-147538155552,-913296124000,-230479294652,188,68⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck158_0 : PLift (window curve158 poly158 qs29 0 69=true) := ⟨by decide +kernel⟩
theorem no158 {u v : ℤ} : ¬ Parameters curve158 u v := by
  apply misses (b:=poly158) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤68 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck158_0.down

def curve159 : Chart := ⟨4297,254088,121573,234,-227,117198,-67,65,0,1,1,-33556,2497781,208,85⟩
def poly159 : QuarticBox := ⟨-26600976697,-248066212328,-621694196736,-1088684191856,-380738309244,208,85⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck159_0 : PLift (window curve159 poly159 qs29 0 86=true) := ⟨by decide +kernel⟩
theorem no159 {u v : ℤ} : ¬ Parameters curve159 u v := by
  apply misses (b:=poly159) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤85 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck159_0.down

def curve160 : Chart := ⟨4337,166943,231748,396,-49,186473,97,-12,0,1,1,45675,2480483,155,98⟩
def poly160 : QuarticBox := ⟨29306643476,-317902078004,712414151484,-1028460490512,437567840488,155,98⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck160_0 : PLift (window curve160 poly160 qs29 0 99=true) := ⟨by decide +kernel⟩
theorem no160 {u v : ℤ} : ¬ Parameters curve160 u v := by
  apply misses (b:=poly160) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤98 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck160_0.down

def curve161 : Chart := ⟨4409,273080,105523,228,-163,121588,7,-5,0,1,1,3734,2450040,183,75⟩
def poly161 : QuarticBox := ⟨-17615623195,-242438108536,-819650202024,-1709016634368,-1033960084580,183,75⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck161_0 : PLift (window curve161 poly161 qs29 0 76=true) := ⟨by decide +kernel⟩
theorem no161 {u v : ℤ} : ¬ Parameters curve161 u v := by
  apply misses (b:=poly161) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤75 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck161_0.down

def curve162 : Chart := ⟨4441,64620,288811,88,-351,101886,-1,4,0,1,1,-1158,2436788,227,78⟩
def poly162 : QuarticBox := ⟨-37337216747,-465262085880,-2028015479232,-4192326594480,-3058854532372,227,78⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck162_0 : PLift (window curve162 poly162 qs29 0 79=true) := ⟨by decide +kernel⟩
theorem no162 {u v : ℤ} : ¬ Parameters curve162 u v := by
  apply misses (b:=poly162) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤78 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck162_0.down

def curve163 : Chart := ⟨4457,226613,192832,151,-206,86873,11,-15,0,1,1,6330,2430224,243,70⟩
def poly163 : QuarticBox := ⟨-17884304276,-277703219268,-1392871442052,-3555581861456,-3009300475864,243,70⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck163_0 : PLift (window curve163 poly163 qs29 0 71=true) := ⟨by decide +kernel⟩
theorem no163 {u v : ℤ} : ¬ Parameters curve163 u v := by
  apply misses (b:=poly163) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤70 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck163_0.down

def curve164 : Chart := ⟨4481,198704,224705,346,-49,175870,113,-16,0,1,1,57436,2420455,153,89⟩
def poly164 : QuarticBox := ⟨19623611843,-265166305248,492754595448,-889102875568,322247532100,153,89⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck164_0 : PLift (window curve164 poly164 qs29 0 90=true) := ⟨by decide +kernel⟩
theorem no164 {u v : ℤ} : ¬ Parameters curve164 u v := by
  apply misses (b:=poly164) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤89 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck164_0.down

def curve165 : Chart := ⟨4513,221041,207504,347,75,120712,37,8,0,1,1,12869,2407572,223,88⟩
def poly165 : QuarticBox := ⟨35323323186,-411229091320,1567798697772,-2983295921176,1927248556992,223,88⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck165_0 : PLift (window curve165 poly165 qs29 0 89=true) := ⟨by decide +kernel⟩
theorem no165 {u v : ℤ} : ¬ Parameters curve165 u v := by
  apply misses (b:=poly165) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤88 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck165_0.down

def curve166 : Chart := ⟨4561,43020,305009,37,-346,52136,-17,159,0,1,1,-23953,2388544,442,74⟩
def poly166 : QuarticBox := ⟨-37198384203,-808884214324,-6554389847970,-23781404787508,-32073671773343,442,74⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck166_0 : PLift (window curve166 poly166 qs43 0 75=true) := ⟨by decide +kernel⟩
theorem no166 {u v : ℤ} : ¬ Parameters curve166 u v := by
  apply misses (b:=poly166) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤74 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck166_0.down

def curve167 : Chart := ⟨4649,69235,309332,13,-55,15640,-4,17,0,1,1,-4813,2354554,590,29⟩
def poly167 : QuarticBox := ⟨-982458242,-83483729976,-2510137259148,-35478044197144,-178134158902720,590,29⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck167_0 : PLift (window curve167 poly167 qs29 0 30=true) := ⟨by decide +kernel⟩
theorem no167 {u v : ℤ} : ¬ Parameters curve167 u v := by
  apply misses (b:=poly167) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤29 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck167_0.down

def curve168 : Chart := ⟨4657,307593,79912,173,-216,28761,-4,5,0,1,1,-654,2351520,837,75⟩
def poly168 : QuarticBox := ⟨-24324958472,-1116600934980,-19200355115256,-146882412621300,-420979955569408,837,75⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck168_0 : PLift (window curve168 poly168 qs43 0 76=true) := ⟨by decide +kernel⟩
theorem no168 {u v : ℤ} : ¬ Parameters curve168 u v := by
  apply misses (b:=poly168) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤75 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck168_0.down

def curve169 : Chart := ⟨4673,96761,304436,89,-275,91384,-11,34,0,1,1,-11295,2345478,229,65⟩
def poly169 : QuarticBox := ⟨-25347985894,-343903191992,-1547972702148,-3577920294744,-2614713017456,229,65⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck169_0 : PLift (window curve169 poly169 qs29 0 66=true) := ⟨by decide +kernel⟩
theorem no169 {u v : ℤ} : ¬ Parameters curve169 u v := by
  apply misses (b:=poly169) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤65 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck169_0.down

def curve170 : Chart := ⟨4729,273915,175292,245,-297,133380,33,-40,0,1,1,17967,2324616,205,83⟩
def poly170 : QuarticBox := ⟨-44803279678,-533816234904,-2133131805252,-4116557058696,-2799922487840,205,83⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck170_0 : PLift (window curve170 poly170 qs29 0 84=true) := ⟨by decide +kernel⟩
theorem no170 {u v : ℤ} : ¬ Parameters curve170 u v := by
  apply misses (b:=poly170) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤83 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck170_0.down

def curve171 : Chart := ⟨4793,279956,178139,70,-13,40604,27,-5,0,1,1,15658,2301297,293,35⟩
def poly171 : QuarticBox := ⟨333255689,-55565244456,205854734136,-3820101552512,3117794306476,293,35⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck171_0 : PLift (window curve171 poly171 qs29 0 36=true) := ⟨by decide +kernel⟩
theorem no171 {u v : ℤ} : ¬ Parameters curve171 u v := by
  apply misses (b:=poly171) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤35 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck171_0.down

def curve172 : Chart := ⟨4801,290376,162305,290,-387,131766,3,-4,0,1,1,1365,2298421,237,93⟩
def poly172 : QuarticBox := ⟨-75836204005,-844606394196,-3375459149094,-6226154832468,-4169538339065,237,93⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck172_0 : PLift (window curve172 poly172 qs29 0 94=true) := ⟨by decide +kernel⟩
theorem no172 {u v : ℤ} : ¬ Parameters curve172 u v := by
  apply misses (b:=poly172) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤93 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck172_0.down

def curve173 : Chart := ⟨4817,316807,106792,139,13,75376,32,3,0,1,1,17351,2292692,223,50⟩
def poly173 : QuarticBox := ⟨3190220882,-114815828808,355243912428,-2229085467400,1095799879456,223,50⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck173_0 : PLift (window curve173 poly173 qs29 0 51=true) := ⟨by decide +kernel⟩
theorem no173 {u v : ℤ} : ¬ Parameters curve173 u v := by
  apply misses (b:=poly173) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤50 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck173_0.down

def curve174 : Chart := ⟨4889,220363,261340,257,-99,160292,-122,47,0,1,1,-76093,2267322,150,70⟩
def poly174 : QuarticBox := ⟨3486460702,-220868381512,79889876004,-1001979313208,49028057056,150,70⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck174_0 : PLift (window curve174 poly174 qs29 0 71=true) := ⟨by decide +kernel⟩
theorem no174 {u v : ℤ} : ¬ Parameters curve174 u v := by
  apply misses (b:=poly174) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤70 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck174_0.down

def curve175 : Chart := ⟨4937,100672,331963,64,-261,68152,13,-53,0,1,1,13845,2250769,309,60⟩
def poly175 : QuarticBox := ⟨-24617181251,-556508730716,-4581545719074,-17176429164028,-23665317335303,309,60⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck175_0 : PLift (window curve175 poly175 qs29 0 61=true) := ⟨by decide +kernel⟩
theorem no175 {u v : ℤ} : ¬ Parameters curve175 u v := by
  apply misses (b:=poly175) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤60 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck175_0.down

def curve176 : Chart := ⟨4969,348947,30420,178,-151,68811,-33,28,0,1,1,-12753,2239889,328,64⟩
def poly176 : QuarticBox := ⟨-18487774072,-406015570812,-3155202449460,-11489474296176,-14950803850232,328,64⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck176_0 : PLift (window curve176 poly176 qs29 0 65=true) := ⟨by decide +kernel⟩
theorem no176 {u v : ℤ} : ¬ Parameters curve176 u v := by
  apply misses (b:=poly176) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤64 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck176_0.down

def curve177 : Chart := ⟨4993,348256,56511,455,-24,270428,19,-1,0,1,1,11292,2231809,110,79⟩
def poly177 : QuarticBox := ⟨4060728399,-389647110848,570314055264,-929250082016,354179039812,110,79⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck177_0 : PLift (window curve177 poly177 qs29 0 80=true) := ⟨by decide +kernel⟩
theorem no177 {u v : ℤ} : ¬ Parameters curve177 u v := by
  apply misses (b:=poly177) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤79 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck177_0.down

def curve178 : Chart := ⟨5009,121745,332948,361,-139,216628,-174,67,0,1,1,-104415,2226461,136,82⟩
def poly178 : QuarticBox := ⟨24739143290,-365425351144,593784324204,-1111673679512,363744988880,136,82⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck178_0 : PLift (window curve178 poly178 qs29 0 83=true) := ⟨by decide +kernel⟩
theorem no178 {u v : ℤ} : ¬ Parameters curve178 u v := by
  apply misses (b:=poly178) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤82 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck178_0.down

def curve179 : Chart := ⟨5081,353720,77821,237,-44,144244,-70,13,0,1,1,-42604,2202756,138,55⟩
def poly179 : QuarticBox := ⟨-3156718027,-208801073360,8326249728,-1310063573920,141451975628,138,55⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck179_0 : PLift (window curve179 poly179 qs29 0 56=true) := ⟨by decide +kernel⟩
theorem no179 {u v : ℤ} : ¬ Parameters curve179 u v := by
  apply misses (b:=poly179) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤55 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck179_0.down

def curve180 : Chart := ⟨5113,293904,217459,323,104,113464,59,19,0,1,1,20723,2192408,243,75⟩
def poly180 : QuarticBox := ⟨40080889803,-522027143900,2292040288626,-5019445998140,3638039516047,243,75⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck180_0 : PLift (window curve180 poly180 qs29 0 76=true) := ⟨by decide +kernel⟩
theorem no180 {u v : ℤ} : ¬ Parameters curve180 u v := by
  apply misses (b:=poly180) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤75 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck180_0.down

def curve181 : Chart := ⟨5153,306889,206516,157,-280,40759,60,-107,0,1,1,15585,2179632,646,71⟩
def poly181 : QuarticBox := ⟨-38082122396,-1376251476204,-18615340073604,-112125784356592,-252765737079448,646,71⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck181_0 : PLift (window curve181 poly181 qs43 0 72=true) := ⟨by decide +kernel⟩
theorem no181 {u v : ℤ} : ¬ Parameters curve181 u v := by
  apply misses (b:=poly181) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤71 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck181_0.down

def curve182 : Chart := ⟨5209,77635,367848,13,-3,6412,-4,1,0,1,1,-2027,2162034,837,14⟩
def poly182 : QuarticBox := ⟨52800150,-15589468504,1065733437684,-52881886062952,597420713099120,837,14⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck182_0 : PLift (window curve182 poly182 qs29 0 15=true) := ⟨by decide +kernel⟩
theorem no182 {u v : ℤ} : ¬ Parameters curve182 u v := by
  apply misses (b:=poly182) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck182_0.down

def curve183 : Chart := ⟨5233,108521,362664,15,-1,5932,1,0,0,1,1,336,2154593,946,14⟩
def poly183 : QuarticBox := ⟨77981106,-21697778128,1875992795136,-87230408697904,1253580553332174,946,14⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck183_0 : PLift (window curve183 poly183 qs29 0 15=true) := ⟨by decide +kernel⟩
theorem no183 {u v : ℤ} : ¬ Parameters curve183 u v := by
  apply misses (b:=poly183) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck183_0.down

def curve184 : Chart := ⟨5273,355124,143179,193,-56,123326,-31,9,0,1,1,-19809,2142323,154,49⟩
def poly184 : QuarticBox := ⟨-2792095157,-193884107892,-256914039846,-1920184692404,-569860548649,154,49⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck184_0 : PLift (window curve184 poly184 qs29 0 50=true) := ⟨by decide +kernel⟩
theorem no184 {u v : ℤ} : ¬ Parameters curve184 u v := by
  apply misses (b:=poly184) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤49 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck184_0.down

def curve185 : Chart := ⟨5281,86580,373879,359,-360,310770,1,-1,0,1,1,865,2139889,111,88⟩
def poly185 : QuarticBox := ⟨-22648017401,-514380758540,-612652615950,-967003881260,-278433325101,111,88⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck185_0 : PLift (window curve185 poly185 qs29 0 89=true) := ⟨by decide +kernel⟩
theorem no185 {u v : ℤ} : ¬ Parameters curve185 u v := by
  apply misses (b:=poly185) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤88 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck185_0.down

def curve186 : Chart := ⟨5297,237872,303383,374,-113,236386,-139,42,0,1,1,-87856,2135039,129,77⟩
def poly186 : QuarticBox := ⟨18456210053,-408313027712,687602503752,-1344606962640,514655962204,129,77⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck186_0 : PLift (window curve186 poly186 qs29 0 78=true) := ⟨by decide +kernel⟩
theorem no186 {u v : ℤ} : ¬ Parameters curve186 u v := by
  apply misses (b:=poly186) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤77 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck186_0.down

def curve187 : Chart := ⟨5321,387205,26944,487,346,190783,38,27,0,1,1,14885,2127812,195,96⟩
def poly187 : QuarticBox := ⟨133654287452,-1114092271452,3236330891820,-4504232117776,2176709862952,195,96⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck187_0 : PLift (window curve187 poly187 qs29 0 97=true) := ⟨by decide +kernel⟩
theorem no187 {u v : ℤ} : ¬ Parameters curve187 u v := by
  apply misses (b:=poly187) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤96 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck187_0.down

def curve188 : Chart := ⟨5321,387205,26944,299,102,170131,85,29,0,1,1,48364,2127812,153,67⟩
def poly188 : QuarticBox := ⟨25746451348,-360232997324,873879785580,-1949446012048,821034820648,153,67⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck188_0 : PLift (window curve188 poly188 qs29 0 68=true) := ⟨by decide +kernel⟩
theorem no188 {u v : ℤ} : ¬ Parameters curve188 u v := by
  apply misses (b:=poly188) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤67 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck188_0.down

def curve189 : Chart := ⟨5393,375001,127384,289,108,137821,99,37,0,1,1,47210,2106471,195,67⟩
def poly189 : QuarticBox := ⟨32562494512,-445946455700,1741250772444,-3903450504880,2582998715848,195,67⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck189_0 : PLift (window curve189 poly189 qs29 0 68=true) := ⟨by decide +kernel⟩
theorem no189 {u v : ℤ} : ¬ Parameters curve189 u v := by
  apply misses (b:=poly189) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤67 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck189_0.down

def curve190 : Chart := ⟨5417,137293,374308,319,-107,194812,-158,53,0,1,1,-96492,2099467,146,70⟩
def poly190 : QuarticBox := ⟨24432060158,-404566613072,1030691710464,-2135577607344,1080583793026,146,70⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck190_0 : PLift (window curve190 poly190 qs29 0 71=true) := ⟨by decide +kernel⟩
theorem no190 {u v : ℤ} : ¬ Parameters curve190 u v := by
  apply misses (b:=poly190) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤70 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck190_0.down

def curve191 : Chart := ⟨5441,294460,272711,115,12,55670,-48,-5,0,1,1,-23242,2092518,297,41⟩
def poly191 : QuarticBox := ⟨4380042191,-161307619288,1543895545344,-9134074044272,15052370082212,297,41⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck191_0 : PLift (window curve191 poly191 qs29 0 42=true) := ⟨by decide +kernel⟩
theorem no191 {u v : ℤ} : ¬ Parameters curve191 u v := by
  apply misses (b:=poly191) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤41 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck191_0.down

def curve192 : Chart := ⟨5449,384893,116820,291,-158,183649,35,-19,0,1,1,22089,2090214,139,63⟩
def poly192 : QuarticBox := ⟨-28417080768,-401207597716,-972049741464,-2086885443556,-910547522984,139,63⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck192_0 : PLift (window curve192 poly192 qs29 0 64=true) := ⟨by decide +kernel⟩
theorem no192 {u v : ℤ} : ¬ Parameters curve192 u v := by
  apply misses (b:=poly192) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤63 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck192_0.down

def curve193 : Chart := ⟨5521,409644,21905,65,4,41386,16,1,0,1,1,10186,2069736,267,26⟩
def poly193 : QuarticBox := ⟨305213025,-69206234264,218208516096,-6851098397072,4204654096220,267,26⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck193_0 : PLift (window curve193 poly193 qs29 0 27=true) := ⟨by decide +kernel⟩
theorem no193 {u v : ℤ} : ¬ Parameters curve193 u v := by
  apply misses (b:=poly193) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤26 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck193_0.down

def curve194 : Chart := ⟨5569,412280,52353,345,-44,223300,149,-19,0,1,1,96440,2056342,110,58⟩
def poly194 : QuarticBox := ⟨-6386860383,-381617362480,-460214380800,-1467248749600,-471180512772,110,58⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck194_0 : PLift (window curve194 poly194 qs29 0 59=true) := ⟨by decide +kernel⟩
theorem no194 {u v : ℤ} : ¬ Parameters curve194 u v := by
  apply misses (b:=poly194) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤58 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck194_0.down

def curve195 : Chart := ⟨5617,29888,419913,47,-88,57516,-8,15,0,1,1,-9796,2043149,261,35⟩
def poly195 : QuarticBox := ⟨-2571451991,-125604548752,-932790349056,-7073460163936,-9324892892004,261,35⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck195_0 : PLift (window curve195 poly195 qs29 0 36=true) := ⟨by decide +kernel⟩
theorem no195 {u v : ℤ} : ¬ Parameters curve195 u v := by
  apply misses (b:=poly195) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤35 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck195_0.down

def curve196 : Chart := ⟨5617,29888,419913,351,-64,149752,-170,31,0,1,1,-72532,2043149,183,64⟩
def poly196 : QuarticBox := ⟨48670929801,-558518186128,1913519588832,-3807598182592,2073011842716,183,64⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck196_0 : PLift (window curve196 poly196 qs29 0 65=true) := ⟨by decide +kernel⟩
theorem no196 {u v : ℤ} : ¬ Parameters curve196 u v := by
  apply misses (b:=poly196) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤64 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck196_0.down

def curve197 : Chart := ⟨5641,418275,67436,62,25,33725,-5,-2,0,1,1,-2727,2036626,373,29⟩
def poly197 : QuarticBox := ⟨1513728984,-96606415972,1502802337716,-15724450639888,41411761168248,373,29⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck197_0 : PLift (window curve197 poly197 qs29 0 30=true) := ⟨by decide +kernel⟩
theorem no197 {u v : ℤ} : ¬ Parameters curve197 u v := by
  apply misses (b:=poly197) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤29 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck197_0.down

def curve198 : Chart := ⟨5657,405988,127307,38,3,23528,-13,-1,0,1,1,-8056,2032304,393,21⟩
def poly198 : QuarticBox := ⟨275250809,-44911540160,563515838592,-14816988337728,32002337827228,393,21⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck198_0 : PLift (window curve198 poly198 qs29 0 22=true) := ⟨by decide +kernel⟩
theorem no198 {u v : ℤ} : ¬ Parameters curve198 u v := by
  apply misses (b:=poly198) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤21 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck198_0.down

def curve199 : Chart := ⟨5689,134488,407475,473,-156,294872,94,-31,0,1,1,58599,2023724,118,81⟩
def poly199 : QuarticBox := ⟨61400461587,-649972089260,1015750253202,-1533993943340,450799511047,118,81⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck199_0 : PLift (window curve199 poly199 qs29 0 82=true) := ⟨by decide +kernel⟩
theorem no199 {u v : ℤ} : ¬ Parameters curve199 u v := by
  apply misses (b:=poly199) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤81 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck199_0.down

def curve200 : Chart := ⟨5729,331292,279785,131,-236,67330,5,-9,0,1,1,2575,2013118,367,56⟩
def poly200 : QuarticBox := ⟨-31265961919,-869384610940,-8901743711250,-41157000254780,-70379039782939,367,56⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck200_0 : PLift (window curve200 poly200 qs29 0 57=true) := ⟨by decide +kernel⟩
theorem no200 {u v : ℤ} : ¬ Parameters curve200 u v := by
  apply misses (b:=poly200) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤56 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck200_0.down

def curve201 : Chart := ⟨5729,331292,279785,107,-44,76066,-17,7,0,1,1,-12087,2013118,209,36⟩
def poly201 : QuarticBox := ⟨-457850767,-132605666180,-144736943538,-4333754094180,-1085858765387,209,36⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck201_0 : PLift (window curve201 poly201 qs29 0 37=true) := ⟨by decide +kernel⟩
theorem no201 {u v : ℤ} : ¬ Parameters curve201 u v := by
  apply misses (b:=poly201) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤36 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck201_0.down

def curve202 : Chart := ⟨5737,261352,347157,116,-143,98436,43,-53,0,1,1,36489,2011012,185,42⟩
def poly202 : QuarticBox := ⟨-11098282853,-262227987204,-1334310865326,-5192746327812,-4454664057601,185,42⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck202_0 : PLift (window curve202 poly202 qs29 0 43=true) := ⟨by decide +kernel⟩
theorem no202 {u v : ℤ} : ¬ Parameters curve202 u v := by
  apply misses (b:=poly202) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤42 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck202_0.down

def curve203 : Chart := ⟨5801,433276,86515,256,135,120494,-55,-29,0,1,1,-25890,1994349,222,60⟩
def poly203 : QuarticBox := ⟨34041148285,-543207643776,2751006018120,-7314513746416,6175557581180,222,60⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck203_0 : PLift (window curve203 poly203 qs29 0 61=true) := ⟨by decide +kernel⟩
theorem no203 {u v : ℤ} : ¬ Parameters curve203 u v := by
  apply misses (b:=poly203) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤60 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck203_0.down

def curve204 : Chart := ⟨5849,442645,64532,265,-123,169100,-28,13,0,1,1,-17866,1982061,151,56⟩
def poly204 : QuarticBox := ⟨-25300572478,-438052593408,-1487240060208,-3682959083248,-2326052589890,151,56⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck204_0 : PLift (window curve204 poly204 qs29 0 57=true) := ⟨by decide +kernel⟩
theorem no204 {u v : ℤ} : ¬ Parameters curve204 u v := by
  apply misses (b:=poly204) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤56 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck204_0.down

def curve205 : Chart := ⟨5857,155223,420508,76,1,28853,-1,0,0,1,1,-394,1980030,454,29⟩
def poly205 : QuarticBox := ⟨2452027596,-158074027924,3412146946464,-36819701628772,131871880682868,454,29⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck205_0 : PLift (window curve205 poly205 qs29 0 30=true) := ⟨by decide +kernel⟩
theorem no205 {u v : ℤ} : ¬ Parameters curve205 u v := by
  apply misses (b:=poly205) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤29 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck205_0.down

def curve206 : Chart := ⟨5881,364275,265904,50,-63,33765,-23,29,0,1,1,-15526,1973967,393,29⟩
def poly206 : QuarticBox := ⟨-2685545476,-157828227476,-2960217948516,-28869667412816,-90627039821592,393,29⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck206_0 : PLift (window curve206 poly206 qs29 0 30=true) := ⟨by decide +kernel⟩
theorem no206 {u v : ℤ} : ¬ Parameters curve206 u v := by
  apply misses (b:=poly206) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤29 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck206_0.down

def curve207 : Chart := ⟨5897,189277,411388,169,-174,154499,34,-35,0,1,1,31081,1969949,152,51⟩
def poly207 : QuarticBox := ⟨-11837289344,-301122556092,-391439824644,-2445874412176,-266123797816,152,51⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck207_0 : PLift (window curve207 poly207 qs29 0 52=true) := ⟨by decide +kernel⟩
theorem no207 {u v : ℤ} : ¬ Parameters curve207 u v := by
  apply misses (b:=poly207) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤51 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck207_0.down

def curve208 : Chart := ⟨5953,366236,277191,147,-4,90742,37,-1,0,1,1,22837,1956034,211,41⟩
def poly208 : QuarticBox := ⟨5554691727,-198396126124,780924535074,-4953322319212,3031143697179,211,41⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck208_0 : PLift (window curve208 poly208 qs29 0 42=true) := ⟨by decide +kernel⟩
theorem no208 {u v : ℤ} : ¬ Parameters curve208 u v := by
  apply misses (b:=poly208) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤41 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck208_0.down

def curve209 : Chart := ⟨6001,256545,387676,347,20,159395,52,3,0,1,1,23884,1944288,184,63⟩
def poly209 : QuarticBox := ⟨50085453684,-606585909196,2097141617784,-4445774150956,2413376162228,184,63⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck209_0 : PLift (window curve209 poly209 qs29 0 64=true) := ⟨by decide +kernel⟩
theorem no209 {u v : ℤ} : ¬ Parameters curve209 u v := by
  apply misses (b:=poly209) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤63 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck209_0.down

def curve210 : Chart := ⟨6001,256545,387676,351,-8,183759,44,-1,0,1,1,23033,1944288,162,63⟩
def poly210 : QuarticBox := ⟨46296502892,-623999650892,2208189251964,-4659881636528,2889824733096,162,63⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck210_0 : PLift (window curve210 poly210 qs29 0 64=true) := ⟨by decide +kernel⟩
theorem no210 {u v : ℤ} : ¬ Parameters curve210 u v := by
  apply misses (b:=poly210) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤63 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck210_0.down

def curve211 : Chart := ⟨6001,216180,411551,189,-472,181626,-2,5,0,1,1,-1921,1944288,175,68⟩
def poly211 : QuarticBox := ⟨-115555935593,-1351298238796,-5555567203950,-10698533230252,-7402383315933,175,68⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck211_0 : PLift (window curve211 poly211 qs29 0 69=true) := ⟨by decide +kernel⟩
theorem no211 {u v : ℤ} : ¬ Parameters curve211 u v := by
  apply misses (b:=poly211) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤68 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck211_0.down

def curve212 : Chart := ⟨6001,216180,411551,65,-146,64160,-4,9,0,1,1,-3947,1944288,273,37⟩
def poly212 : QuarticBox := ⟨-11136914541,-350974842052,-3668528932254,-19170277566628,-33559732504137,273,37⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck212_0 : PLift (window curve212 poly212 qs29 0 38=true) := ⟨by decide +kernel⟩
theorem no212 {u v : ℤ} : ¬ Parameters curve212 u v := by
  apply misses (b:=poly212) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤37 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck212_0.down

def curve213 : Chart := ⟨6073,423269,211716,407,250,23991,70,43,0,1,1,4107,1926974,1444,73⟩
def poly213 : QuarticBox := ⟨107973535184,-8327509977324,240841516104756,-3095840233640688,14922543569217016,1444,73⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck213_0 : PLift (window curve213 poly213 qs43 0 74=true) := ⟨by decide +kernel⟩
theorem no213 {u v : ℤ} : ¬ Parameters curve213 u v := by
  apply misses (b:=poly213) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤73 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck213_0.down

def curve214 : Chart := ⟨6089,20837,474680,193,-127,153980,38,-25,0,1,1,30314,1923175,158,51⟩
def poly214 : QuarticBox := ⟨9003770186,-324274155744,812650424016,-3394107770864,1805929499302,158,51⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck214_0 : PLift (window curve214 poly214 qs29 0 52=true) := ⟨by decide +kernel⟩
theorem no214 {u v : ℤ} : ¬ Parameters curve214 u v := by
  apply misses (b:=poly214) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤51 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck214_0.down

def curve215 : Chart := ⟨6113,217321,425684,163,-55,112912,-80,27,0,1,1,-55420,1917509,187,44⟩
def poly215 : QuarticBox := ⟨6125738566,-238187810528,620487564096,-4223157285696,1740474952298,187,44⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck215_0 : PLift (window curve215 poly215 qs29 0 45=true) := ⟨by decide +kernel⟩
theorem no215 {u v : ℤ} : ¬ Parameters curve215 u v := by
  apply misses (b:=poly215) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤44 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck215_0.down

def curve216 : Chart := ⟨6121,126656,461835,405,-64,210232,19,-3,0,1,1,9861,1915629,151,65⟩
def poly216 : QuarticBox := ⟨67294962675,-635123672932,1344120438978,-2555032650052,665137203063,151,65⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck216_0 : PLift (window curve216 poly216 qs29 0 66=true) := ⟨by decide +kernel⟩
theorem no216 {u v : ℤ} : ¬ Parameters curve216 u v := by
  apply misses (b:=poly216) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤65 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck216_0.down

def curve217 : Chart := ⟨6217,354627,338428,206,-361,138451,-101,177,0,1,1,-67879,1893401,224,63⟩
def poly217 : QuarticBox := ⟨-82487127744,-1288845614972,-7216694983464,-18672062863244,-17521884179032,224,63⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck217_0 : PLift (window curve217 poly217 qs29 0 64=true) := ⟨by decide +kernel⟩
theorem no217 {u v : ℤ} : ¬ Parameters curve217 u v := by
  apply misses (b:=poly217) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤63 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck217_0.down

def curve218 : Chart := ⟨6257,489247,74828,212,153,75377,-97,-70,0,1,1,-34494,1884316,348,53⟩
def poly218 : QuarticBox := ⟨33349852364,-860521534212,8076068868648,-34801068621508,54318120466924,348,53⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck218_0 : PLift (window curve218 poly218 qs29 0 54=true) := ⟨by decide +kernel⟩
theorem no218 {u v : ℤ} : ¬ Parameters curve218 u v := by
  apply misses (b:=poly218) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤53 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck218_0.down

def curve219 : Chart := ⟨6329,364133,347740,463,154,140833,3,1,0,1,1,909,1868215,250,69⟩
def poly219 : QuarticBox := ⟨118224496552,-1806859911028,10100353565784,-25661201886212,23963217969856,250,69⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck219_0 : PLift (window curve219 poly219 qs29 0 70=true) := ⟨by decide +kernel⟩
theorem no219 {u v : ℤ} : ¬ Parameters curve219 u v := by
  apply misses (b:=poly219) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤69 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck219_0.down

def curve220 : Chart := ⟨6337,497772,81863,71,4,49546,-18,-1,0,1,1,-12563,1866446,255,25⟩
def poly220 : QuarticBox := ⟨694096071,-103406502020,376989255522,-10627999020644,5576150904387,255,25⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck220_0 : PLift (window curve220 poly220 qs29 0 26=true) := ⟨by decide +kernel⟩
theorem no220 {u v : ℤ} : ¬ Parameters curve220 u v := by
  apply misses (b:=poly220) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤25 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck220_0.down

def curve221 : Chart := ⟨6353,478816,164761,178,-41,129502,-13,3,0,1,1,-9458,1862920,151,38⟩
def poly221 : QuarticBox := ⟨-2045474053,-267781147472,-532286081832,-4350705110640,-2279274384284,151,38⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck221_0 : PLift (window curve221 poly221 qs29 0 39=true) := ⟨by decide +kernel⟩
theorem no221 {u v : ℤ} : ¬ Parameters curve221 u v := by
  apply misses (b:=poly221) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤38 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck221_0.down

def curve222 : Chart := ⟨6361,2691,507320,346,-115,201641,-3,1,0,1,1,-1751,1861162,146,58⟩
def poly222 : QuarticBox := ⟨53810864340,-712361523604,2369556394176,-4985254233892,2879464606220,146,58⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck222_0 : PLift (window curve222 poly222 qs29 0 59=true) := ⟨by decide +kernel⟩
theorem no222 {u v : ℤ} : ¬ Parameters curve222 u v := by
  apply misses (b:=poly222) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤58 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck222_0.down

def curve223 : Chart := ⟨6449,500240,134057,413,-128,302164,-171,53,0,1,1,-125109,1842082,96,56⟩
def poly223 : QuarticBox := ⟨-32219796175,-663260750692,-559808856282,-1945348528772,-270130518067,96,56⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck223_0 : PLift (window curve223 poly223 qs29 0 57=true) := ⟨by decide +kernel⟩
theorem no223 {u v : ℤ} : ¬ Parameters curve223 u v := by
  apply misses (b:=poly223) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤56 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck223_0.down

def curve224 : Chart := ⟨6473,516989,62764,425,77,293612,-138,-25,0,1,1,-95338,1836957,109,61⟩
def poly224 : QuarticBox := ⟨44801549794,-675623985216,689462311632,-2051481502448,282575277086,109,61⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck224_0 : PLift (window curve224 poly224 qs29 0 62=true) := ⟨by decide +kernel⟩
theorem no224 {u v : ℤ} : ¬ Parameters curve224 u v := by
  apply misses (b:=poly224) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤61 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck224_0.down

def curve225 : Chart := ⟨6481,492560,172071,39,8,24704,-5,-1,0,1,1,-3178,1835256,413,19⟩
def poly225 : QuarticBox := ⟨558064887,-69339131672,1444562078184,-30473338695008,103803209857236,413,19⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck225_0 : PLift (window curve225 poly225 qs29 0 20=true) := ⟨by decide +kernel⟩
theorem no225 {u v : ℤ} : ¬ Parameters curve225 u v := by
  apply misses (b:=poly225) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤19 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck225_0.down

def curve226 : Chart := ⟨6521,209869,482960,53,-123,60920,25,-58,0,1,1,28736,1826807,263,30⟩
def poly226 : QuarticBox := ⟨-8686339222,-329509728288,-3976540472832,-25061815664608,-50564182599770,263,30⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck226_0 : PLift (window curve226 poly226 qs29 0 31=true) := ⟨by decide +kernel⟩
theorem no226 {u v : ℤ} : ¬ Parameters curve226 u v := by
  apply misses (b:=poly226) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤30 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck226_0.down

def curve227 : Chart := ⟨6529,174655,497808,488,-207,366991,-33,14,0,1,1,-24818,1825128,104,71⟩
def poly227 : QuarticBox := ⟨61933514400,-810543555388,346521284016,-1573782586876,-15232148240,104,71⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck227_0 : PLift (window curve227 poly227 qs29 0 72=true) := ⟨by decide +kernel⟩
theorem no227 {u v : ℤ} : ¬ Parameters curve227 u v := by
  apply misses (b:=poly227) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤71 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck227_0.down

def curve228 : Chart := ⟨6553,77544,524771,140,-71,107524,-69,35,0,1,1,-52998,1820112,192,38⟩
def poly228 : QuarticBox := ⟨6098566269,-246088514024,523026125016,-5592420984128,741596802556,192,38⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck228_0 : PLift (window curve228 poly228 qs29 0 39=true) := ⟨by decide +kernel⟩
theorem no228 {u v : ℤ} : ¬ Parameters curve228 u v := by
  apply misses (b:=poly228) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤38 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck228_0.down

def curve229 : Chart := ⟨6569,247403,471440,99,-371,54800,-4,15,0,1,1,-2206,1816786,544,55⟩
def poly229 : QuarticBox := ⟨-78442619174,-2996028855024,-42846138387984,-272758581912064,-650081646960778,544,55⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck229_0 : PLift (window curve229 poly229 qs43 0 56=true) := ⟨by decide +kernel⟩
theorem no229 {u v : ℤ} : ¬ Parameters curve229 u v := by
  apply misses (b:=poly229) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤55 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck229_0.down

def curve230 : Chart := ⟨6673,261009,478556,5,1,1216,-1,0,0,1,1,-680,1795508,2907,6⟩
def poly230 : QuarticBox := ⟨14095434,-25431550784,17019709714176,-5117860987158272,570851746532652262,2907,6⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck230_0 : PLift (window curve230 poly230 qs29 0 7=true) := ⟨by decide +kernel⟩
theorem no230 {u v : ℤ} : ¬ Parameters curve230 u v := by
  apply misses (b:=poly230) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck230_0.down

def curve231 : Chart := ⟨6689,442640,321487,405,-448,316900,-113,125,0,1,1,-88418,1792286,122,68⟩
def poly231 : QuarticBox := ⟨-172417024873,-1710057134344,-5314301592312,-8112854744256,-4388163159020,122,68⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck231_0 : PLift (window curve231 poly231 qs29 0 69=true) := ⟨by decide +kernel⟩
theorem no231 {u v : ℤ} : ¬ Parameters curve231 u v := by
  apply misses (b:=poly231) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤68 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck231_0.down

def curve232 : Chart := ⟨6737,219868,507377,112,-303,130418,-17,46,0,1,1,-19795,1782700,198,46⟩
def poly232 : QuarticBox := ⟨-55140118801,-960737879204,-5711383224174,-16646727170628,-16430343518069,198,46⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck232_0 : PLift (window curve232 poly232 qs29 0 47=true) := ⟨by decide +kernel⟩
theorem no232 {u v : ℤ} : ¬ Parameters curve232 u v := by
  apply misses (b:=poly232) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤46 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck232_0.down

def curve233 : Chart := ⟨6761,425360,357941,120,-19,87200,19,-3,0,1,1,13803,1777952,208,32⟩
def poly233 : QuarticBox := ⟨3085492099,-213387340412,964311842946,-9078830814108,8031358490663,208,32⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck233_0 : PLift (window curve233 poly233 qs29 0 33=true) := ⟨by decide +kernel⟩
theorem no233 {u v : ℤ} : ¬ Parameters curve233 u v := by
  apply misses (b:=poly233) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤32 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck233_0.down

def curve234 : Chart := ⟨6793,535824,162341,1,0,732,0,1,0,1,1,-222,1771667,2148,2⟩
def poly234 : QuarticBox := ⟨162341,-1713051480,570970178712,-1002320280947904,55782058495016092,2148,2⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck234_0 : PLift (window curve234 poly234 qs29 0 3=true) := ⟨by decide +kernel⟩
theorem no234 {u v : ℤ} : ¬ Parameters curve234 u v := by
  apply misses (b:=poly234) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck234_0.down

def curve235 : Chart := ⟨6817,469233,310832,9,-16,2721,4,-7,0,1,1,1402,1766987,2576,12⟩
def poly235 : QuarticBox := ⟨-189534704,-157189602500,-48812385966888,-6747016708153844,-349195649733241128,2576,12⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck235_0 : PLift (window curve235 poly235 qs43 0 13=true) := ⟨by decide +kernel⟩
theorem no235 {u v : ℤ} : ¬ Parameters curve235 u v := by
  apply misses (b:=poly235) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤12 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck235_0.down

def curve236 : Chart := ⟨6817,469233,310832,229,-211,183724,89,-82,0,1,1,71404,1766987,145,47⟩
def poly236 : QuarticBox := ⟨-42883949214,-615236684336,-1813820335872,-4959541172528,-2033901311746,145,47⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck236_0 : PLift (window curve236 poly236 qs29 0 48=true) := ⟨by decide +kernel⟩
theorem no236 {u v : ℤ} : ¬ Parameters curve236 u v := by
  apply misses (b:=poly236) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤47 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck236_0.down

def curve237 : Chart := ⟨6833,548161,136204,175,-156,104327,46,-41,0,1,1,27426,1763883,241,44⟩
def poly237 : QuarticBox := ⟨-29073003644,-616999001116,-4193705351832,-15287649529436,-16695673501964,241,44⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck237_0 : PLift (window curve237 poly237 qs29 0 45=true) := ⟨by decide +kernel⟩
theorem no237 {u v : ℤ} : ¬ Parameters curve237 u v := by
  apply misses (b:=poly237) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤44 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck237_0.down

def curve238 : Chart := ⟨6841,393939,406160,61,-85,53212,28,-39,0,1,1,24428,1762335,289,27⟩
def poly238 : QuarticBox := ⟨-5508332070,-266439483632,-3845469428352,-30821211731312,-74559770816202,289,27⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck238_0 : PLift (window curve238 poly238 qs29 0 28=true) := ⟨by decide +kernel⟩
theorem no238 {u v : ℤ} : ¬ Parameters curve238 u v := by
  apply misses (b:=poly238) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤27 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck238_0.down

def curve239 : Chart := ⟨6857,449512,346907,397,-306,336218,-48,37,0,1,1,-40651,1759250,94,55⟩
def poly239 : QuarticBox := ⟨-87022552057,-979046076964,-1617695351742,-2885537604740,-832073302621,94,55⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck239_0 : PLift (window curve239 poly239 qs29 0 56=true) := ⟨by decide +kernel⟩
theorem no239 {u v : ℤ} : ¬ Parameters curve239 u v := by
  apply misses (b:=poly239) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤55 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck239_0.down

def curve240 : Chart := ⟨6953,164824,555851,17,-50,24094,-1,3,0,1,1,-1420,1741001,436,18⟩
def poly240 : QuarticBox := ⟨-1509187361,-157111214552,-5357629658112,-92705328481008,-528292453812316,436,18⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck240_0 : PLift (window curve240 poly240 qs29 0 19=true) := ⟨by decide +kernel⟩
theorem no240 {u v : ℤ} : ¬ Parameters curve240 u v := by
  apply misses (b:=poly240) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤18 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck240_0.down

def curve241 : Chart := ⟨6953,164824,555851,169,-372,227572,5,-11,0,1,1,6732,1741001,134,52⟩
def poly241 : QuarticBox := ⟨-81769534837,-969625208672,-3034327866528,-6083947422880,-3125515712716,134,52⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck241_0 : PLift (window curve241 poly241 qs29 0 53=true) := ⟨by decide +kernel⟩
theorem no241 {u v : ℤ} : ¬ Parameters curve241 u v := by
  apply misses (b:=poly241) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤52 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck241_0.down

def curve242 : Chart := ⟨6953,219989,536416,281,-433,326588,-61,94,0,1,1,-70897,1741001,106,60⟩
def poly242 : QuarticBox := ⟨-111749598842,-1066533379112,-1892142698028,-3184481381560,-883989676496,106,60⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck242_0 : PLift (window curve242 poly242 qs29 0 61=true) := ⟨by decide +kernel⟩
theorem no242 {u v : ℤ} : ¬ Parameters curve242 u v := by
  apply misses (b:=poly242) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤60 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck242_0.down

def curve243 : Chart := ⟨6953,219989,536416,187,-386,228811,78,-161,0,1,1,95440,1741001,134,52⟩
def poly243 : QuarticBox := ⟨-92924399228,-1258480703100,-5255082519816,-11138321162620,-8082517754332,134,52⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck243_0 : PLift (window curve243 poly243 qs29 0 53=true) := ⟨by decide +kernel⟩
theorem no243 {u v : ℤ} : ¬ Parameters curve243 u v := by
  apply misses (b:=poly243) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤52 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck243_0.down

def curve244 : Chart := ⟨6961,385660,434241,158,-409,35172,17,-44,0,1,1,3800,1739500,960,58⟩
def poly244 : QuarticBox := ⟨-111644117437,-7210651219520,-174617848239648,-1879656802908320,-7586453559075372,960,58⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck244_0 : PLift (window curve244 poly244 qs43 0 59=true) := ⟨by decide +kernel⟩
theorem no244 {u v : ℤ} : ¬ Parameters curve244 u v := by
  apply misses (b:=poly244) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤58 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck244_0.down

def curve245 : Chart := ⟨6977,580228,54457,433,208,271798,102,49,0,1,1,64025,1736508,134,62⟩
def poly245 : QuarticBox := ⟨112369370009,-1195107822764,3426794165166,-5908412771628,2895154162381,134,62⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck245_0 : PLift (window curve245 poly245 qs29 0 63=true) := ⟨by decide +kernel⟩
theorem no245 {u v : ℤ} : ¬ Parameters curve245 u v := by
  apply misses (b:=poly245) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤62 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck245_0.down

def curve246 : Chart := ⟨7001,563605,159676,323,-31,247904,-125,12,0,1,1,-95939,1732041,114,47⟩
def poly246 : QuarticBox := ⟨5218635038,-593270429160,1045715255508,-3856249855400,1882396426048,114,47⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck246_0 : PLift (window curve246 poly246 qs29 0 48=true) := ⟨by decide +kernel⟩
theorem no246 {u v : ℤ} : ¬ Parameters curve246 u v := by
  apply misses (b:=poly246) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤47 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck246_0.down

def curve247 : Chart := ⟨7057,592452,21167,342,299,109548,-167,-146,0,1,1,-53498,1721723,331,61⟩
def poly247 : QuarticBox := ⟨121749339253,-2814642682376,24193348634328,-93123631706240,133527346015644,331,61⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck247_0 : PLift (window curve247 poly247 qs29 0 62=true) := ⟨by decide +kernel⟩
theorem no247 {u v : ℤ} : ¬ Parameters curve247 u v := by
  apply misses (b:=poly247) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤61 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck247_0.down

def curve248 : Chart := ⟨7121,318656,509465,495,-64,330232,-116,15,0,1,1,-77389,1710104,115,63⟩
def poly248 : QuarticBox := ⟨102554848825,-1040802304532,1657200020934,-3168621834484,722110609765,115,63⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck248_0 : PLift (window curve248 poly248 qs29 0 64=true) := ⟨by decide +kernel⟩
theorem no248 {u v : ℤ} : ¬ Parameters curve248 u v := by
  apply misses (b:=poly248) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤63 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck248_0.down

def curve249 : Chart := ⟨7129,337040,498717,345,8,193240,43,1,0,1,1,24082,1708664,163,52⟩
def poly249 : QuarticBox := ⟨61188333837,-982292435704,4586826250488,-11628192120736,9433756948220,163,52⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck249_0 : PLift (window curve249 poly249 qs29 0 53=true) := ⟨by decide +kernel⟩
theorem no249 {u v : ℤ} : ¬ Parameters curve249 u v := by
  apply misses (b:=poly249) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤52 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck249_0.down

def curve250 : Chart := ⟨7177,231517,562212,79,-349,65172,12,-53,0,1,1,9907,1700087,448,48⟩
def poly250 : QuarticBox := ⟨-77735529134,-3026113417208,-44054370387588,-285764269225832,-693502914234144,448,48⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck250_0 : PLift (window curve250 poly250 qs29 0 49=true) := ⟨by decide +kernel⟩
theorem no250 {u v : ℤ} : ¬ Parameters curve250 u v := by
  apply misses (b:=poly250) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤48 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck250_0.down

def curve251 : Chart := ⟨7193,559676,242741,214,47,139684,-41,-9,0,1,1,-26765,1697250,181,41⟩
def poly251 : QuarticBox := ⟨21838794383,-554786016796,3290090322138,-12615012857660,13443361886579,181,41⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck251_0 : PLift (window curve251 poly251 qs29 0 42=true) := ⟨by decide +kernel⟩
theorem no251 {u v : ℤ} : ¬ Parameters curve251 u v := by
  apply misses (b:=poly251) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤41 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck251_0.down

def curve252 : Chart := ⟨7297,616473,92188,377,-432,50973,48,-55,0,1,1,6502,1679075,806,65⟩
def poly252 : QuarticBox := ⟨-204904422404,-10039170121652,-184419124447728,-1505916775065284,-4610606714747436,806,65⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck252_0 : PLift (window curve252 poly252 qs43 0 66=true) := ⟨by decide +kernel⟩
theorem no252 {u v : ℤ} : ¬ Parameters curve252 u v := by
  apply misses (b:=poly252) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤65 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck252_0.down

def curve253 : Chart := ⟨7321,453780,431819,252,-71,204894,71,-20,0,1,1,57727,1674945,134,43⟩
def poly253 : QuarticBox := ⟨9007370677,-510222526772,-134854349466,-4756281931508,-1186311222039,134,43⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck253_0 : PLift (window curve253 poly253 qs29 0 44=true) := ⟨by decide +kernel⟩
theorem no253 {u v : ℤ} : ¬ Parameters curve253 u v := by
  apply misses (b:=poly253) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤43 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck253_0.down

def curve254 : Chart := ⟨7369,258372,577405,97,-158,116960,35,-57,0,1,1,42201,1666755,179,33⟩
def poly254 : QuarticBox := ⟨-16901153319,-489101120956,-3364492170954,-15510650101756,-18505441216043,179,33⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck254_0 : PLift (window curve254 poly254 qs29 0 34=true) := ⟨by decide +kernel⟩
theorem no254 {u v : ℤ} : ¬ Parameters curve254 u v := by
  apply misses (b:=poly254) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤33 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck254_0.down

def curve255 : Chart := ⟨7393,627121,103896,55,-39,37268,24,-17,0,1,1,16272,1662695,370,21⟩
def poly255 : QuarticBox := ⟨-2534089506,-201777607760,-4696162924032,-61514836250576,-241563464264382,370,21⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck255_0 : PLift (window curve255 poly255 qs29 0 22=true) := ⟨by decide +kernel⟩
theorem no255 {u v : ℤ} : ¬ Parameters curve255 u v := by
  apply misses (b:=poly255) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤21 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck255_0.down

def curve256 : Chart := ⟨7417,395333,501732,101,34,11397,-3,-1,0,1,1,-394,1658659,1490,26⟩
def poly256 : QuarticBox := ⟨7253312984,-1619839965668,135612178508748,-5047592255554832,70430124729417864,1490,26⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck256_0 : PLift (window curve256 poly256 qs43 0 27=true) := ⟨by decide +kernel⟩
theorem no256 {u v : ℤ} : ¬ Parameters curve256 u v := by
  apply misses (b:=poly256) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤26 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck256_0.down

def curve257 : Chart := ⟨7433,586339,258604,430,139,257239,-99,-32,0,1,1,-59227,1655980,145,57⟩
def poly257 : QuarticBox := ⟨112910355776,-1514063319116,6169467100884,-12893135452848,9155917575928,145,57⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck257_0 : PLift (window curve257 poly257 qs29 0 58=true) := ⟨by decide +kernel⟩
theorem no257 {u v : ℤ} : ¬ Parameters curve257 u v := by
  apply misses (b:=poly257) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤57 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck257_0.down

def curve258 : Chart := ⟨7457,641527,55708,496,-17,398221,-175,6,0,1,1,-140501,1651981,86,51⟩
def poly258 : QuarticBox := ⟨2870248388,-1020776119364,-1322851321884,-3252394822992,-1257310974824,86,51⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck258_0 : PLift (window curve258 poly258 qs29 0 52=true) := ⟨by decide +kernel⟩
theorem no258 {u v : ℤ} : ¬ Parameters curve258 u v := by
  apply misses (b:=poly258) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤51 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck258_0.down

def curve259 : Chart := ⟨7481,548845,342704,235,-99,202180,19,-8,0,1,1,16346,1648005,123,38⟩
def poly259 : QuarticBox := ⟨-9970771354,-541950723776,-747842511504,-5630228949136,-1510383684598,123,38⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck259_0 : PLift (window curve259 poly259 qs29 0 39=true) := ⟨by decide +kernel⟩
theorem no259 {u v : ℤ} : ¬ Parameters curve259 u v := by
  apply misses (b:=poly259) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤38 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck259_0.down

def curve260 : Chart := ⟨7489,250640,597663,157,-158,171966,1,-1,0,1,1,1093,1646684,145,38⟩
def poly260 : QuarticBox := ⟨-12623015525,-468749631068,-623568315702,-6348040041308,-462258126537,145,38⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck260_0 : PLift (window curve260 poly260 qs29 0 39=true) := ⟨by decide +kernel⟩
theorem no260 {u v : ℤ} : ¬ Parameters curve260 u v := by
  apply misses (b:=poly260) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤38 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck260_0.down

def curve261 : Chart := ⟨7529,86933,647480,83,-59,81472,38,-27,0,1,1,37293,1640119,215,26⟩
def poly261 : QuarticBox := ⟨1355190038,-218619105672,682981098276,-14266644547528,9059528963344,215,26⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck261_0 : PLift (window curve261 poly261 qs29 0 27=true) := ⟨by decide +kernel⟩
theorem no261 {u v : ℤ} : ¬ Parameters curve261 u v := by
  apply misses (b:=poly261) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤26 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck261_0.down

def curve262 : Chart := ⟨7537,627372,185887,79,4,61546,-20,-1,0,1,1,-15585,1638813,239,22⟩
def poly262 : QuarticBox := ⟨1553645679,-175338217820,1157313879378,-20116872169244,23783530824363,239,22⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck262_0 : PLift (window curve262 poly262 qs29 0 23=true) := ⟨by decide +kernel⟩
theorem no262 {u v : ℤ} : ¬ Parameters curve262 u v := by
  apply misses (b:=poly262) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤22 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck262_0.down

def curve263 : Chart := ⟨7561,657316,13725,421,-240,285334,-107,61,0,1,1,-72518,1634910,132,57⟩
def poly263 : QuarticBox := ⟨-131188344555,-1581802239376,-5542675899480,-10489194632176,-6406694362980,132,57⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck263_0 : PLift (window curve263 poly263 qs29 0 58=true) := ⟨by decide +kernel⟩
theorem no263 {u v : ℤ} : ¬ Parameters curve263 u v := by
  apply misses (b:=poly263) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤57 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck263_0.down

def curve264 : Chart := ⟨7577,519613,406208,277,-493,156596,-109,194,0,1,1,-61617,1632320,256,60⟩
def poly264 : QuarticBox := ⟨-209478256346,-3969658649800,-27904173300492,-87929217876216,-103201301543632,256,60⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck264_0 : PLift (window curve264 poly264 qs29 0 61=true) := ⟨by decide +kernel⟩
theorem no264 {u v : ℤ} : ¬ Parameters curve264 u v := by
  apply misses (b:=poly264) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤60 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck264_0.down

def curve265 : Chart := ⟨7633,641799,181144,576,-355,454017,-245,151,0,1,1,-193114,1623330,97,63⟩
def poly265 : QuarticBox := ⟨-225199559896,-2151807926276,-5267907628548,-7094643883376,-3165665632056,97,63⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck265_0 : PLift (window curve265 poly265 qs29 0 64=true) := ⟨by decide +kernel⟩
theorem no265 {u v : ℤ} : ¬ Parameters curve265 u v := by
  apply misses (b:=poly265) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤63 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck265_0.down

def curve266 : Chart := ⟨7633,641799,181144,1800,-707,1489857,443,-174,1,366670,1,366671,1623330,75,61⟩
def poly266 : QuarticBox := ⟨365764467336,-244772372932,43961343012,-318396987568,-2110040072904,75,61⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck266_0 : PLift (window curve266 poly266 qs29 0 62=true) := ⟨by decide +kernel⟩
theorem no266 {u v : ℤ} : ¬ Parameters curve266 u v := by
  apply misses (b:=poly266) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤61 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck266_0.down

def curve267 : Chart := ⟨7649,596585,302668,483,-268,417953,-164,91,0,1,1,-141914,1620783,87,52⟩
def poly267 : QuarticBox := ⟨-105578408860,-1129501673156,-88694228928,-2644936679604,519923673148,87,52⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck267_0 : PLift (window curve267 poly267 qs29 0 53=true) := ⟨by decide +kernel⟩
theorem no267 {u v : ℤ} : ¬ Parameters curve267 u v := by
  apply misses (b:=poly267) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤52 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck267_0.down

def curve268 : Chart := ⟨7673,376571,556724,77,-65,78832,32,-27,0,1,1,32758,1616979,208,24⟩
def poly268 : QuarticBox := ⟨-2820818014,-229129212304,-1007974821072,-16201101688064,-9595105214434,208,24⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck268_0 : PLift (window curve268 poly268 qs29 0 25=true) := ⟨by decide +kernel⟩
theorem no268 {u v : ℤ} : ¬ Parameters curve268 u v := by
  apply misses (b:=poly268) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤24 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck268_0.down

def curve269 : Chart := ⟨7681,435204,513575,470,-461,475604,-209,205,0,1,1,-211492,1615716,83,58⟩
def poly269 : QuarticBox := ⟨-184288056435,-1779989565856,-3109844199264,-4232852339488,-1390530671380,83,58⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck269_0 : PLift (window curve269 poly269 qs29 0 59=true) := ⟨by decide +kernel⟩
theorem no269 {u v : ℤ} : ¬ Parameters curve269 u v := by
  apply misses (b:=poly269) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤58 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck269_0.down

def curve270 : Chart := ⟨7753,69669,679096,133,-59,107924,-9,4,0,1,1,-7309,1604449,193,30⟩
def poly270 : QuarticBox := ⟨8555210682,-361076556088,1907923364556,-14099973995176,11773775817904,193,30⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck270_0 : PLift (window curve270 poly270 qs29 0 31=true) := ⟨by decide +kernel⟩
theorem no270 {u v : ℤ} : ¬ Parameters curve270 u v := by
  apply misses (b:=poly270) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤30 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck270_0.down

def curve271 : Chart := ⟨7793,668536,162281,275,-98,229966,87,-31,0,1,1,72753,1598268,115,38⟩
def poly271 : QuarticBox := ⟨-25320136499,-680312563092,-923620890378,-5799197318164,-760985212831,115,38⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck271_0 : PLift (window curve271 poly271 qs29 0 39=true) := ⟨by decide +kernel⟩
theorem no271 {u v : ℤ} : ¬ Parameters curve271 u v := by
  apply misses (b:=poly271) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤38 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck271_0.down

def curve272 : Chart := ⟨7817,522587,452288,333,-371,312688,149,-166,0,1,1,139912,1594587,112,50⟩
def poly272 : QuarticBox := ⟨-141223540058,-1596014934272,-4779707230464,-8640359111104,-4468752153686,112,50⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck272_0 : PLift (window curve272 poly272 qs29 0 51=true) := ⟨by decide +kernel⟩
theorem no272 {u v : ℤ} : ¬ Parameters curve272 u v := by
  apply misses (b:=poly272) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤50 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck272_0.down

def curve273 : Chart := ⟨7841,113839,684920,331,-99,237160,107,-32,0,1,1,76662,1590925,135,46⟩
def poly273 : QuarticBox := ⟨60866838818,-1036405911536,3944940976752,-10230786454624,6971740223870,135,46⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck273_0 : PLift (window curve273 poly273 qs29 0 47=true) := ⟨by decide +kernel⟩
theorem no273 {u v : ℤ} : ¬ Parameters curve273 u v := by
  apply misses (b:=poly273) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤46 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck273_0.down

def curve274 : Chart := ⟨7873,605511,348364,41,5,29324,8,1,0,1,1,5707,1586073,386,16⟩
def poly274 : QuarticBox := ⟨825150294,-114744876616,2932327944276,-66504371332888,289199779550992,386,16⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck274_0 : PLift (window curve274 poly274 qs29 0 17=true) := ⟨by decide +kernel⟩
theorem no274 {u v : ℤ} : ¬ Parameters curve274 u v := by
  apply misses (b:=poly274) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck274_0.down

def curve275 : Chart := ⟨7913,628576,316811,425,106,279158,4,1,0,1,1,2626,1580056,133,52⟩
def poly275 : QuarticBox := ⟨110298996079,-1217834817240,2941984097088,-6329807132336,2029959747428,133,52⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck275_0 : PLift (window curve275 poly275 qs29 0 53=true) := ⟨by decide +kernel⟩
theorem no275 {u v : ℤ} : ¬ Parameters curve275 u v := by
  apply misses (b:=poly275) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤52 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck275_0.down

def curve276 : Chart := ⟨7913,628576,316811,146,13,109954,-45,-4,0,1,1,-33893,1580056,192,30⟩
def poly276 : QuarticBox := ⟨9085676713,-375568272164,1865878815198,-14552259578820,10370896583309,192,30⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck276_0 : PLift (window curve276 poly276 qs29 0 31=true) := ⟨by decide +kernel⟩
theorem no276 {u v : ℤ} : ¬ Parameters curve276 u v := by
  apply misses (b:=poly276) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤30 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck276_0.down

def curve277 : Chart := ⟨7937,700697,94988,513,139,396632,155,42,0,1,1,119839,1576471,101,55⟩
def poly277 : QuarticBox := ⟨123091835782,-1601600721592,3980539665156,-6792663984344,3244703622064,101,55⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck277_0 : PLift (window curve277 poly277 qs29 0 56=true) := ⟨by decide +kernel⟩
theorem no277 {u v : ℤ} : ¬ Parameters curve277 u v := by
  apply misses (b:=poly277) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤55 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck277_0.down

def curve278 : Chart := ⟨7993,675379,233496,61,-45,49268,19,-14,0,1,1,15351,1568180,296,20⟩
def poly278 : QuarticBox := ⟨-3311821494,-236320959032,-4078006518804,-48929615764136,-139453670222896,296,20⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck278_0 : PLift (window curve278 poly278 qs29 0 21=true) := ⟨by decide +kernel⟩
theorem no278 {u v : ℤ} : ¬ Parameters curve278 u v := by
  apply misses (b:=poly278) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤20 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck278_0.down

def curve279 : Chart := ⟨8009,414205,584948,61,-70,67135,-27,31,0,1,1,-29717,1565830,225,21⟩
def poly279 : QuarticBox := ⟨-4226964392,-265988194604,-2989976954568,-30811273003356,-58715433434320,225,21⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck279_0 : PLift (window curve279 poly279 qs29 0 22=true) := ⟨by decide +kernel⟩
theorem no279 {u v : ℤ} : ¬ Parameters curve279 u v := by
  apply misses (b:=poly279) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤21 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck279_0.down

def curve280 : Chart := ⟨8017,626417,350532,37,17,15348,13,6,0,1,1,5351,1564658,736,15⟩
def poly280 : QuarticBox := ⟨1166607146,-222415454744,15277183284684,-485478787555208,5557242657230544,736,15⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck280_0 : PLift (window curve280 poly280 qs29 0 16=true) := ⟨by decide +kernel⟩
theorem no280 {u v : ℤ} : ¬ Parameters curve280 u v := by
  apply misses (b:=poly280) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck280_0.down

def curve281 : Chart := ⟨8081,108560,718279,368,-109,266524,-27,8,0,1,1,-19557,1555355,128,46⟩
def poly281 : QuarticBox := ⟨80029225057,-1062811521940,2482502012022,-6710107770260,1941985389517,128,46⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck281_0 : PLift (window curve281 poly281 qs29 0 47=true) := ⟨by decide +kernel⟩
theorem no281 {u v : ℤ} : ¬ Parameters curve281 u v := by
  apply misses (b:=poly281) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤46 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck281_0.down

def curve282 : Chart := ⟨8089,592020,422837,628,-423,593466,-193,130,0,1,1,-182387,1554201,70,57⟩
def poly282 : QuarticBox := ⟨-223430775925,-1942006449268,-1323868213734,-2688632101396,-173381377545,70,57⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck282_0 : PLift (window curve282 poly282 qs29 0 58=true) := ⟨by decide +kernel⟩
theorem no282 {u v : ℤ} : ¬ Parameters curve282 u v := by
  apply misses (b:=poly282) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤57 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck282_0.down

def curve283 : Chart := ⟨8161,723320,142641,333,-20,286040,50,-3,0,1,1,42949,1543905,103,39⟩
def poly283 : QuarticBox := ⟨6125639049,-836144979596,-759635622906,-5825281424876,-1979821339627,103,39⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck283_0 : PLift (window curve283 poly283 qs29 0 40=true) := ⟨by decide +kernel⟩
theorem no283 {u v : ℤ} : ¬ Parameters curve283 u v := by
  apply misses (b:=poly283) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤39 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck283_0.down

def curve284 : Chart := ⟨8209,688985,280152,63,-47,53588,-4,3,0,1,1,-3398,1537130,276,19⟩
def poly284 : QuarticBox := ⟨-3587101650,-255800561696,-4183409066640,-49547776323536,-135519242136430,276,19⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck284_0 : PLift (window curve284 poly284 qs29 0 20=true) := ⟨by decide +kernel⟩
theorem no284 {u v : ℤ} : ¬ Parameters curve284 u v := by
  apply misses (b:=poly284) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤19 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck284_0.down

def curve285 : Chart := ⟨8233,75691,743184,239,-105,201964,-66,29,0,1,1,-55776,1533768,141,38⟩
def poly285 : QuarticBox := ⟨30458878374,-753123683536,2499189307776,-10302054979888,5696155623882,141,38⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck285_0 : PLift (window curve285 poly285 qs29 0 39=true) := ⟨by decide +kernel⟩
theorem no285 {u v : ℤ} : ¬ Parameters curve285 u v := by
  apply misses (b:=poly285) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤38 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck285_0.down

def curve286 : Chart := ⟨8249,660832,353005,1262,29,1012954,87,2,1,69831,0,1,1531536,83,63⟩
def poly286 : QuarticBox := ⟨-65571538469,-1566846883036,545771208306,-3178580174556,610284677087,83,63⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck286_0 : PLift (window curve286 poly286 qs29 0 64=true) := ⟨by decide +kernel⟩
theorem no286 {u v : ℤ} : ¬ Parameters curve286 u v := by
  apply misses (b:=poly286) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤63 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck286_0.down

def curve287 : Chart := ⟨8249,660832,353005,2096,-1603,1891352,-693,530,1,-625337,-1,625338,1531536,99,49⟩
def poly287 : QuarticBox := ⟨-560629104641,-1561070320648,-1332408957504,-1683047555312,1340255313508,99,49⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck287_0 : PLift (window curve287 poly287 qs29 0 50=true) := ⟨by decide +kernel⟩
theorem no287 {u v : ℤ} : ¬ Parameters curve287 u v := by
  apply misses (b:=poly287) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤49 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck287_0.down

def curve288 : Chart := ⟨8273,522169,541816,5,-12,1697,-2,5,0,1,1,-260,1528203,3666,8⟩
def poly288 : QuarticBox := ⟨-127136384,-225350186468,-149711126227224,-44227388979413076,-4897064207016609832,3666,8⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck288_0 : PLift (window curve288 poly288 qs43 0 9=true) := ⟨by decide +kernel⟩
theorem no288 {u v : ℤ} : ¬ Parameters curve288 u v := by
  apply misses (b:=poly288) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤8 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck288_0.down

def curve289 : Chart := ⟨8297,749203,99308,31,27,2752,8,7,0,1,1,437,1524886,4202,15⟩
def poly289 : QuarticBox := ⟨1277205278,-1402992067624,577917337543188,-105805680458701800,7263872986894479424,4202,15⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck289_0 : PLift (window curve289 poly289 qs43 0 16=true) := ⟨by decide +kernel⟩
theorem no289 {u v : ℤ} : ¬ Parameters curve289 u v := by
  apply misses (b:=poly289) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤15 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck289_0.down

def curve290 : Chart := ⟨8329,186525,736892,63,-338,103989,11,-59,0,1,1,18159,1520490,279,38⟩
def poly290 : QuarticBox := ⟨-89204492000,-2503662873252,-25930688007024,-121491741697764,-209348103842800,279,38⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck290_0 : PLift (window curve290 poly290 qs29 0 39=true) := ⟨by decide +kernel⟩
theorem no290 {u v : ℤ} : ¬ Parameters curve290 u v := by
  apply misses (b:=poly290) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤38 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck290_0.down

def curve291 : Chart := ⟨8353,453879,613844,92,-279,4851,31,-94,0,1,1,1792,1517212,6042,38⟩
def poly291 : QuarticBox := ⟨-65886987532,-41533678141900,-9818210688339984,-1031529941871086140,-40640827545684943428,6042,38⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck291_0 : PLift (window curve291 poly291 qs43 0 39=true) := ⟨by decide +kernel⟩
theorem no291 {u v : ℤ} : ¬ Parameters curve291 u v := by
  apply misses (b:=poly291) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤38 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck291_0.down

def curve292 : Chart := ⟨8369,565175,516472,2231,-2191,2269168,-502,493,1,-510588,-1,510589,1515036,97,45⟩
def poly292 : QuarticBox := ⟨-582748801090,-1932129131192,-2252417164428,-2050728618712,1384089710432,97,45⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck292_0 : PLift (window curve292 poly292 qs29 0 46=true) := ⟨by decide +kernel⟩
theorem no292 {u v : ℤ} : ¬ Parameters curve292 u v := by
  apply misses (b:=poly292) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤45 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck292_0.down

def curve293 : Chart := ⟨8377,751077,154052,401,261,193296,169,110,0,1,1,81461,1513951,206,51⟩
def poly293 : QuarticBox := ⟨171494479154,-2492701930328,12818500924044,-31489436098904,26521843669536,206,51⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck293_0 : PLift (window curve293 poly293 qs29 0 52=true) := ⟨by decide +kernel⟩
theorem no293 {u v : ℤ} : ¬ Parameters curve293 u v := by
  apply misses (b:=poly293) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤51 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck293_0.down

def curve294 : Chart := ⟨8513,177401,765164,35,-92,60361,8,-21,0,1,1,13792,1495775,267,20⟩
def poly294 : QuarticBox := ⟨-6681484636,-400161377092,-6968739675432,-69154253244164,-201867740414044,267,20⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck294_0 : PLift (window curve294 poly294 qs29 0 21=true) := ⟨by decide +kernel⟩
theorem no294 {u v : ℤ} : ¬ Parameters curve294 u v := by
  apply misses (b:=poly294) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤20 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck294_0.down

def curve295 : Chart := ⟨8521,733644,283645,85,4,71386,21,1,0,1,1,17632,1494722,227,20⟩
def poly295 : QuarticBox := ⟨2543674725,-251881304264,1916405464704,-30793517808272,40071020769580,227,20⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck295_0 : PLift (window curve295 poly295 qs29 0 21=true) := ⟨by decide +kernel⟩
theorem no295 {u v : ℤ} : ¬ Parameters curve295 u v := by
  apply misses (b:=poly295) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤20 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck295_0.down

def curve296 : Chart := ⟨8537,683683,393392,2,1,691,-1,0,0,1,1,-1410,1492620,3909,3⟩
def poly296 : QuarticBox := ⟨3914908,-18015710332,30634106368872,-23495156326017020,6658652734230376924,3909,3⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck296_0 : PLift (window curve296 poly296 qs29 0 4=true) := ⟨by decide +kernel⟩
theorem no296 {u v : ℤ} : ¬ Parameters curve296 u v := by
  apply misses (b:=poly296) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck296_0.down

def curve297 : Chart := ⟨8609,798577,18160,677,-141,594644,-24,5,0,1,1,-21080,1483248,74,54⟩
def poly297 : QuarticBox := ⟨-144497313698,-2161182594448,-2753083190400,-4513642287824,-1236163099838,74,54⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck297_0 : PLift (window curve297 poly297 qs29 0 55=true) := ⟨by decide +kernel⟩
theorem no297 {u v : ℤ} : ¬ Parameters curve297 u v := by
  apply misses (b:=poly297) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤54 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck297_0.down

def curve298 : Chart := ⟨8641,408889,691380,455,-211,446316,-69,32,0,1,1,-67684,1479126,91,50⟩
def poly298 : QuarticBox := ⟨33841238630,-1426124789744,-249519808896,-4626164675312,-618491086230,91,50⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck298_0 : PLift (window curve298 poly298 qs29 0 51=true) := ⟨by decide +kernel⟩
theorem no298 {u v : ℤ} : ¬ Parameters curve298 u v := by
  apply misses (b:=poly298) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤50 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck298_0.down

def curve299 : Chart := ⟨8681,644371,488860,407,35,303352,93,8,0,1,1,69315,1474012,124,45⟩
def poly299 : QuarticBox := ⟨98738446430,-1246157476728,2239606466292,-7098654654808,826663070272,124,45⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck299_0 : PLift (window curve299 poly299 qs29 0 46=true) := ⟨by decide +kernel⟩
theorem no299 {u v : ℤ} : ¬ Parameters curve299 u v := by
  apply misses (b:=poly299) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤45 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck299_0.down

def curve300 : Chart := ⟨8689,716588,377505,931,-148,842286,-195,31,1,-176419,0,1,1472994,65,63⟩
def poly300 : QuarticBox := ⟨180544307181,-2607350516564,921175528206,-2782949517044,121463287097,65,63⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck300_0 : PLift (window curve300 poly300 qs29 0 64=true) := ⟨by decide +kernel⟩
theorem no300 {u v : ℤ} : ¬ Parameters curve300 u v := by
  apply misses (b:=poly300) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤63 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck300_0.down

def curve301 : Chart := ⟨8713,207064,786501,50,-3,27418,17,-1,0,1,1,9294,1469950,448,15⟩
def poly301 : QuarticBox := ⟨1897054791,-241265274160,9933740716152,-210796099169104,1444904955680852,448,15⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck301_0 : PLift (window curve301 poly301 qs29 0 16=true) := ⟨by decide +kernel⟩
theorem no301 {u v : ℤ} : ¬ Parameters curve301 u v := by
  apply misses (b:=poly301) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck301_0.down

def curve302 : Chart := ⟨8737,169092,798967,284,-277,355486,81,-79,0,1,1,101387,1466920,102,44⟩
def poly302 : QuarticBox := ⟨-23466715503,-1197146717948,-1352826104562,-6591466419740,-1746674850219,102,44⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck302_0 : PLift (window curve302 poly302 qs29 0 45=true) := ⟨by decide +kernel⟩
theorem no302 {u v : ℤ} : ¬ Parameters curve302 u v := by
  apply misses (b:=poly302) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤44 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck302_0.down

def curve303 : Chart := ⟨8753,698924,426751,465,-158,443152,-103,35,0,1,1,-98161,1464909,84,45⟩
def poly303 : QuarticBox := ⟨-21079069549,-1458055760332,-333974579214,-4968279161676,-134479786841,84,45⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck303_0 : PLift (window curve303 poly303 qs29 0 46=true) := ⟨by decide +kernel⟩
theorem no303 {u v : ℤ} : ¬ Parameters curve303 u v := by
  apply misses (b:=poly303) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤45 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck303_0.down

def curve304 : Chart := ⟨8761,283725,769384,179,-43,142864,25,-6,0,1,1,19948,1463905,173,30⟩
def poly304 : QuarticBox := ⟨18861579078,-650466111392,4046103003456,-22299563321408,24031236546954,173,30⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck304_0 : PLift (window curve304 poly304 qs29 0 31=true) := ⟨by decide +kernel⟩
theorem no304 {u v : ℤ} : ¬ Parameters curve304 u v := by
  apply misses (b:=poly304) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤30 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck304_0.down

def curve305 : Chart := ⟨8849,627055,547468,101,41,28432,32,13,0,1,1,8980,1452973,661,22⟩
def poly305 : QuarticBox := ⟨9857696870,-1156347369696,50525632407360,-987832502936896,7193587361922250,661,22⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck305_0 : PLift (window curve305 poly305 qs29 0 23=true) := ⟨by decide +kernel⟩
theorem no305 {u v : ℤ} : ¬ Parameters curve305 u v := by
  apply misses (b:=poly305) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤22 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck305_0.down

def curve306 : Chart := ⟨8857,519363,651968,2027,-963,2048796,-863,410,1,-872280,1,-872279,1451989,100,42⟩
def poly306 : QuarticBox := ⟨127252814806,-853858822424,-1141605059916,-6063502074152,-5856457925712,100,42⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck306_0 : PLift (window curve306 poly306 qs29 0 43=true) := ⟨by decide +kernel⟩
theorem no306 {u v : ℤ} : ¬ Parameters curve306 u v := by
  apply misses (b:=poly306) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤42 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck306_0.down

def curve307 : Chart := ⟨8857,519363,651968,566,-369,606627,181,-118,0,1,1,193992,1451989,79,54⟩
def poly307 : QuarticBox := ⟨-96852834244,-2281349577660,-4311747594072,-6576870361788,-2795807678468,79,54⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck307_0 : PLift (window curve307 poly307 qs29 0 55=true) := ⟨by decide +kernel⟩
theorem no307 {u v : ℤ} : ¬ Parameters curve307 u v := by
  apply misses (b:=poly307) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤54 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck307_0.down

def curve308 : Chart := ⟨8929,743220,399383,223,-358,73988,38,-61,0,1,1,12619,1443199,506,44⟩
def poly308 : QuarticBox := ⟨-149994056565,-7117068148636,-126480778886766,-1000137355399708,-2962575398606705,506,44⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck308_0 : PLift (window curve308 poly308 qs29 0 45=true) := ⟨by decide +kernel⟩
theorem no308 {u v : ℤ} : ¬ Parameters curve308 u v := by
  apply misses (b:=poly308) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤44 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck308_0.down

def curve309 : Chart := ⟨8969,770245,358072,257,-90,247385,20,-7,0,1,1,19251,1438369,109,31⟩
def poly309 : QuarticBox := ⟨-14881619372,-841568707588,-44341558332,-9767586953168,1837708878040,109,31⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck309_0 : PLift (window curve309 poly309 qs29 0 32=true) := ⟨by decide +kernel⟩
theorem no309 {u v : ℤ} : ¬ Parameters curve309 u v := by
  apply misses (b:=poly309) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤31 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck309_0.down

def curve310 : Chart := ⟨9001,846549,112240,125,101,41924,-26,-21,0,1,1,-8739,1434532,562,27⟩
def poly310 : QuarticBox := ⟨21984152010,-1780666268296,53736402184620,-725507208136696,3648581107359280,562,27⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck310_0 : PLift (window curve310 poly310 qs29 0 28=true) := ⟨by decide +kernel⟩
theorem no310 {u v : ℤ} : ¬ Parameters curve310 u v := by
  apply misses (b:=poly310) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤27 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck310_0.down

def curve311 : Chart := ⟨9041,852815,108236,399,-395,191900,-100,99,0,1,1,-48091,1429769,230,51⟩
def poly311 : QuarticBox := ⟨-268472058614,-5288110458504,-38451880293204,-125905009628824,-152913892029328,230,51⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck311_0 : PLift (window curve311 poly311 qs29 0 52=true) := ⟨by decide +kernel⟩
theorem no311 {u v : ℤ} : ¬ Parameters curve311 u v := by
  apply misses (b:=poly311) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤51 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck311_0.down

def curve312 : Chart := ⟨9049,510940,692757,139,-366,109156,-30,79,0,1,1,-23553,1428821,315,40⟩
def poly312 : QuarticBox := ⟨-131401321815,-4093755603172,-47424111019434,-246316216799044,-475435970625915,315,40⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck312_0 : PLift (window curve312 poly312 qs29 0 41=true) := ⟨by decide +kernel⟩
theorem no312 {u v : ℤ} : ¬ Parameters curve312 u v := by
  apply misses (b:=poly312) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤40 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck312_0.down

def curve313 : Chart := ⟨9137,514537,705728,367,8,255197,-46,-1,0,1,1,-31989,1418487,140,40⟩
def poly313 : QuarticBox := ⟨98029993264,-1472200242388,5250418837428,-14578172751696,7556855226296,140,40⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck313_0 : PLift (window curve313 poly313 qs29 0 41=true) := ⟨by decide +kernel⟩
theorem no313 {u v : ℤ} : ¬ Parameters curve313 u v := by
  apply misses (b:=poly313) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤40 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck313_0.down

def curve314 : Chart := ⟨9161,120445,868516,7,-30,16195,-3,13,0,1,1,-6962,1415699,563,10⟩
def poly314 : QuarticBox := ⟨-789694016,-181690478652,-14143968942204,-541408371801488,-7036672750218952,563,10⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck314_0 : PLift (window curve314 poly314 qs29 0 11=true) := ⟨by decide +kernel⟩
theorem no314 {u v : ℤ} : ¬ Parameters curve314 u v := by
  apply misses (b:=poly314) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck314_0.down

def curve315 : Chart := ⟨9209,162160,868723,259,-474,433294,-53,97,0,1,1,-88668,1410162,96,46⟩
def poly315 : QuarticBox := ⟨-176721870305,-1862968476488,-2386546582848,-6451312717168,-511104321308,96,46⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck315_0 : PLift (window curve315 poly315 qs29 0 47=true) := ⟨by decide +kernel⟩
theorem no315 {u v : ℤ} : ¬ Parameters curve315 u v := by
  apply misses (b:=poly315) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤46 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck315_0.down

def curve316 : Chart := ⟨9241,138115,877536,14,-3,9977,5,-1,0,1,1,3478,1406498,681,7⟩
def poly316 : QuarticBox := ⟨152497572,-64996217252,7297683543780,-517466330452496,9700630474502872,681,7⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck316_0 : PLift (window curve316 poly316 qs29 0 8=true) := ⟨by decide +kernel⟩
theorem no316 {u v : ℤ} : ¬ Parameters curve316 u v := by
  apply misses (b:=poly316) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck316_0.down

def curve317 : Chart := ⟨9257,354692,816973,44,-211,8062,-5,24,0,1,1,-806,1404674,3131,28⟩
def poly317 : QuarticBox := ⟨-41376716261,-18366102204488,-3057089672692032,-226161092630454192,-6274192421352663916,3131,28⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck317_0 : PLift (window curve317 poly317 qs43 0 29=true) := ⟨by decide +kernel⟩
theorem no317 {u v : ℤ} : ¬ Parameters curve317 u v := by
  apply misses (b:=poly317) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤28 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck317_0.down

def curve318 : Chart := ⟨9281,429104,784415,486,-449,597650,197,-182,0,1,1,242257,1401949,78,51⟩
def poly318 : QuarticBox := ⟨-160136163587,-2563211687436,-4686549661578,-7586019333964,-2962679393935,78,51⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck318_0 : PLift (window curve318 poly318 qs29 0 52=true) := ⟨by decide +kernel⟩
theorem no318 {u v : ℤ} : ¬ Parameters curve318 u v := by
  apply misses (b:=poly318) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤51 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck318_0.down

def curve319 : Chart := ⟨9337,302797,849888,127,-33,108064,-50,13,0,1,1,-42552,1395638,198,23⟩
def poly319 : QuarticBox := ⟨10244271066,-518023358272,4255682808576,-36003455446144,49107036927638,198,23⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck319_0 : PLift (window curve319 poly319 qs29 0 24=true) := ⟨by decide +kernel⟩
theorem no319 {u v : ℤ} : ¬ Parameters curve319 u v := by
  apply misses (b:=poly319) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤23 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck319_0.down

def curve320 : Chart := ⟨9377,250193,872872,69,-136,113779,34,-67,0,1,1,56062,1391170,186,23⟩
def poly320 : QuarticBox := ⟨-16684519144,-695686690444,-7039468358832,-47267097902124,-82234826502824,186,23⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck320_0 : PLift (window curve320 poly320 qs29 0 24=true) := ⟨by decide +kernel⟩
theorem no320 {u v : ℤ} : ¬ Parameters curve320 u v := by
  apply misses (b:=poly320) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤23 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck320_0.down

def curve321 : Chart := ⟨9433,585621,704564,1867,-1935,2222448,-302,313,1,-359496,-1,359497,1384972,85,42⟩
def poly321 : QuarticBox := ⟨-700712380046,-1958913564808,-1400970575892,-2712370331272,2359530138624,85,42⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck321_0 : PLift (window curve321 poly321 qs29 0 43=true) := ⟨by decide +kernel⟩
theorem no321 {u v : ℤ} : ¬ Parameters curve321 u v := by
  apply misses (b:=poly321) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤42 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck321_0.down

def curve322 : Chart := ⟨9473,225304,894049,268,-81,231344,-43,13,0,1,1,-37122,1380583,135,33⟩
def poly322 : QuarticBox := ⟨48566521423,-1113828197688,3958493841384,-16607897313376,8816741872436,135,33⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck322_0 : PLift (window curve322 poly322 qs29 0 34=true) := ⟨by decide +kernel⟩
theorem no322 {u v : ℤ} : ¬ Parameters curve322 u v := by
  apply misses (b:=poly322) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤33 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck322_0.down

def curve323 : Chart := ⟨9497,830027,409412,474,-337,472249,-173,123,0,1,1,-172361,1377966,89,44⟩
def poly323 : QuarticBox := ⟨-219685166768,-2049172654932,-1950455566272,-6237252360500,257286682736,89,44⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck323_0 : PLift (window curve323 poly323 qs29 0 45=true) := ⟨by decide +kernel⟩
theorem no323 {u v : ℤ} : ¬ Parameters curve323 u v := by
  apply misses (b:=poly323) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤44 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck323_0.down

def curve324 : Chart := ⟨9521,277769,886520,1149,-1069,1492340,-158,147,1,-205213,-1,205214,1375360,68,59⟩
def poly324 : QuarticBox := ⟨-1572639661600,131659124904,359353934796,-1373656632248,1930230572770,68,59⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck324_0 : PLift (window curve324 poly324 qs29 0 60=true) := ⟨by decide +kernel⟩
theorem no324 {u v : ℤ} : ¬ Parameters curve324 u v := by
  apply misses (b:=poly324) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤59 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck324_0.down

def curve325 : Chart := ⟨9553,801999,478124,232,71,152881,49,15,0,1,1,32285,1371903,193,31⟩
def poly325 : QuarticBox := ⟨49745378148,-1300667159492,10295279172504,-45556654935044,59113122220836,193,31⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck325_0 : PLift (window curve325 poly325 qs29 0 32=true) := ⟨by decide +kernel⟩
theorem no325 {u v : ℤ} : ¬ Parameters curve325 u v := by
  apply misses (b:=poly325) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤31 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck325_0.down

def curve326 : Chart := ⟨9553,801999,478124,128,-225,8871,33,-58,0,1,1,2392,1371903,3389,32⟩
def poly326 : QuarticBox := ⟨-62566586284,-26322560542012,-4152832228056768,-291191578138238284,-7656738443978215476,3389,32⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck326_0 : PLift (window curve326 poly326 qs43 0 33=true) := ⟨by decide +kernel⟩
theorem no326 {u v : ℤ} : ¬ Parameters curve326 u v := by
  apply misses (b:=poly326) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤32 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck326_0.down

def curve327 : Chart := ⟨9601,693215,635976,177,65,64460,49,18,0,1,1,17831,1366756,396,27⟩
def poly327 : QuarticBox := ⟨33188370654,-1958318157224,42667502974404,-419569199664824,1523722167741568,396,27⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck327_0 : PLift (window curve327 poly327 qs29 0 28=true) := ⟨by decide +kernel⟩
theorem no327 {u v : ℤ} : ¬ Parameters curve327 u v := by
  apply misses (b:=poly327) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤27 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck327_0.down

def curve328 : Chart := ⟨9649,267760,909207,359,-264,433808,34,-25,0,1,1,41083,1361653,93,42⟩
def poly328 : QuarticBox := ⟨3056972775,-1647808694924,1264267907802,-8174161750316,1967635197723,93,42⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck328_0 : PLift (window curve328 poly328 qs29 0 43=true) := ⟨by decide +kernel⟩
theorem no328 {u v : ℤ} : ¬ Parameters curve328 u v := by
  apply misses (b:=poly328) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤42 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck328_0.down

def curve329 : Chart := ⟨9673,797536,518661,455,-464,460872,-101,103,0,1,1,-102303,1359119,97,47⟩
def poly329 : QuarticBox := ⟨-341041445771,-3065926617036,-6953769357858,-11250434635596,-3861842098591,97,47⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck329_0 : PLift (window curve329 poly329 qs29 0 48=true) := ⟨by decide +kernel⟩
theorem no329 {u v : ℤ} : ¬ Parameters curve329 u v := by
  apply misses (b:=poly329) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤47 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck329_0.down

def curve330 : Chart := ⟨9673,797536,518661,455,-342,482954,153,-115,0,1,1,162400,1359119,82,41⟩
def poly330 : QuarticBox := ⟨-201498025599,-2361126223784,-4089240419136,-8688541224272,-2275789964452,82,41⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck330_0 : PLift (window curve330 poly330 qs29 0 42=true) := ⟨by decide +kernel⟩
theorem no330 {u v : ℤ} : ¬ Parameters curve330 u v := by
  apply misses (b:=poly330) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤41 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck330_0.down

def curve331 : Chart := ⟨9673,741221,596376,459,197,139796,226,97,0,1,1,68825,1359119,299,43⟩
def poly331 : QuarticBox := ⟨236547188838,-6911162255480,75272231600436,-366251591268200,665280976190672,299,43⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck331_0 : PLift (window curve331 poly331 qs29 0 44=true) := ⟨by decide +kernel⟩
theorem no331 {u v : ℤ} : ¬ Parameters curve331 u v := by
  apply misses (b:=poly331) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤43 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck331_0.down

def curve332 : Chart := ⟨9673,741221,596376,75,-59,82868,14,-11,0,1,1,15469,1359119,190,16⟩
def poly332 : QuarticBox := ⟨-5281175706,-407682046616,-4740489480108,-56594327215688,-117172437340304,190,16⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck332_0 : PLift (window curve332 poly332 qs29 0 17=true) := ⟨by decide +kernel⟩
theorem no332 {u v : ℤ} : ¬ Parameters curve332 u v := by
  apply misses (b:=poly332) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck332_0.down

def curve333 : Chart := ⟨9689,440588,845845,134,-397,168716,-27,80,0,1,1,-33992,1357435,208,36⟩
def poly333 : QuarticBox := ⟨-165001592633,-3978398313664,-35030108662944,-140404111006944,-206528583816604,208,36⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck333_0 : PLift (window curve333 poly333 qs29 0 37=true) := ⟨by decide +kernel⟩
theorem no333 {u v : ℤ} : ¬ Parameters curve333 u v := by
  apply misses (b:=poly333) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤36 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck333_0.down

def curve334 : Chart := ⟨9697,230607,926632,56,-9,40479,25,-4,0,1,1,18049,1356595,343,14⟩
def poly334 : QuarticBox := ⟨2598408904,-289926362396,8681100762012,-161409411103568,805637275893576,343,14⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck334_0 : PLift (window curve334 poly334 qs29 0 15=true) := ⟨by decide +kernel⟩
theorem no334 {u v : ℤ} : ¬ Parameters curve334 u v := by
  apply misses (b:=poly334) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck334_0.down

def curve335 : Chart := ⟨9721,499725,817856,99,-350,18945,-28,99,0,1,1,-5308,1354082,1800,35⟩
def poly335 : QuarticBox := ⟨-126802495844,-25709699383732,-1954762491359136,-66055948061687428,-837062124697788828,1800,35⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck335_0 : PLift (window curve335 poly335 qs43 0 36=true) := ⟨by decide +kernel⟩
theorem no335 {u v : ℤ} : ¬ Parameters curve335 u v := by
  apply misses (b:=poly335) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤35 at hV
  exact window_sound primes43 (by omega) (by omega) hi hc hs ck335_0.down

def curve336 : Chart := ⟨9769,146872,954315,4,-3,4892,-1,1,0,1,1,-1396,1349089,877,4⟩
def poly336 : QuarticBox := ⟨3155277,-19062969920,762695952672,-743066587048160,5115607018384172,877,4⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck336_0 : PLift (window curve336 poly336 qs29 0 5=true) := ⟨by decide +kernel⟩
theorem no336 {u v : ℤ} : ¬ Parameters curve336 u v := by
  apply misses (b:=poly336) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck336_0.down

def curve337 : Chart := ⟨9817,965547,117548,23,19,7712,6,5,0,1,1,1893,1344139,1361,10⟩
def poly337 : QuarticBox := ⟨863636142,-437279716072,82636034859636,-6973352797354024,219637058194838944,1361,10⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck337_0 : PLift (window curve337 poly337 qs29 0 11=true) := ⟨by decide +kernel⟩
theorem no337 {u v : ℤ} : ¬ Parameters curve337 u v := by
  apply misses (b:=poly337) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck337_0.down

def curve338 : Chart := ⟨9833,888851,400844,226,-73,232139,-65,21,0,1,1,-66766,1342498,112,26⟩
def poly338 : QuarticBox := ⟨-10991117128,-929816616956,-1529269772988,-16656492851920,-5587847219464,112,26⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck338_0 : PLift (window curve338 poly338 qs29 0 27=true) := ⟨by decide +kernel⟩
theorem no338 {u v : ℤ} : ¬ Parameters curve338 u v := by
  apply misses (b:=poly338) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤26 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck338_0.down

def curve339 : Chart := ⟨9857,188057,960388,173,-73,169952,64,-27,0,1,1,62867,1340046,153,26⟩
def poly339 : QuarticBox := ⟨18875601094,-812270123704,4314844832196,-28224738137592,27082551181712,153,26⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck339_0 : PLift (window curve339 poly339 qs29 0 27=true) := ⟨by decide +kernel⟩
theorem no339 {u v : ℤ} : ¬ Parameters curve339 u v := by
  apply misses (b:=poly339) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤26 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck339_0.down

def curve340 : Chart := ⟨9929,75395,986492,29,-41,47776,-12,17,0,1,1,-19788,1332751,282,13⟩
def poly340 : QuarticBox := ⟨-1007942590,-205865846752,-2467547464512,-87605755252352,-167433067509922,282,13⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def ck340_0 : PLift (window curve340 poly340 qs29 0 14=true) := ⟨by decide +kernel⟩
theorem no340 {u v : ℤ} : ¬ Parameters curve340 u v := by
  apply misses (b:=poly340) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi hc hs
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi hc hs ck340_0.down
end PrimeQuartic191889.AllSmall


namespace PrimeQuartic191889.AllSmall
private def shape17_0 : Shape 17 := primeShape curve0 (by
    constructor
    · change Nat.Prime 17; norm_num1
    · decide +kernel) no0
theorem clear17 : Cleared 17 := clearNorm 17 17 (by norm_num1) (by decide) (by decide) [shape17_0] (by decide +kernel)

private def shape41_0 : Shape 41 := primeShape curve1 (by
    constructor
    · change Nat.Prime 41; norm_num1
    · decide +kernel) no1
theorem clear41 : Cleared 41 := clearNorm 41 41 (by norm_num1) (by decide) (by decide) [shape41_0] (by decide +kernel)

private def shape73_0 : Shape 73 := primeShape curve2 (by
    constructor
    · change Nat.Prime 73; norm_num1
    · decide +kernel) no2
theorem clear73 : Cleared 73 := clearNorm 73 73 (by norm_num1) (by decide) (by decide) [shape73_0] (by decide +kernel)

private def shape89_0 : Shape 89 := primeShape curve3 (by
    constructor
    · change Nat.Prime 89; norm_num1
    · decide +kernel) no3
theorem clear89 : Cleared 89 := clearNorm 89 89 (by norm_num1) (by decide) (by decide) [shape89_0] (by decide +kernel)

private def shape97_0 : Shape 97 := primeShape curve4 (by
    constructor
    · change Nat.Prime 97; norm_num1
    · decide +kernel) no4
theorem clear97 : Cleared 97 := clearNorm 97 97 (by norm_num1) (by decide) (by decide) [shape97_0] (by decide +kernel)

private def shape113_0 : Shape 113 := primeShape curve5 (by
    constructor
    · change Nat.Prime 113; norm_num1
    · decide +kernel) no5
theorem clear113 : Cleared 113 := clearNorm 113 113 (by norm_num1) (by decide) (by decide) [shape113_0] (by decide +kernel)

private def shape137_0 : Shape 137 := primeShape curve6 (by
    constructor
    · change Nat.Prime 137; norm_num1
    · decide +kernel) no6
theorem clear137 : Cleared 137 := clearNorm 137 137 (by norm_num1) (by decide) (by decide) [shape137_0] (by decide +kernel)

private def shape193_0 : Shape 193 := primeShape curve7 (by
    constructor
    · change Nat.Prime 193; norm_num1
    · decide +kernel) no7
theorem clear193 : Cleared 193 := clearNorm 193 193 (by norm_num1) (by decide) (by decide) [shape193_0] (by decide +kernel)

private def shape233_0 : Shape 233 := primeShape curve8 (by
    constructor
    · change Nat.Prime 233; norm_num1
    · decide +kernel) no8
theorem clear233 : Cleared 233 := clearNorm 233 233 (by norm_num1) (by decide) (by decide) [shape233_0] (by decide +kernel)

private def shape241_0 : Shape 241 := primeShape curve9 (by
    constructor
    · change Nat.Prime 241; norm_num1
    · decide +kernel) no9
theorem clear241 : Cleared 241 := clearNorm 241 241 (by norm_num1) (by decide) (by decide) [shape241_0] (by decide +kernel)

private def shape257_0 : Shape 257 := primeShape curve10 (by
    constructor
    · change Nat.Prime 257; norm_num1
    · decide +kernel) no10
theorem clear257 : Cleared 257 := clearNorm 257 257 (by norm_num1) (by decide) (by decide) [shape257_0] (by decide +kernel)

private def shape281_0 : Shape 281 := primeShape curve11 (by
    constructor
    · change Nat.Prime 281; norm_num1
    · decide +kernel) no11
theorem clear281 : Cleared 281 := clearNorm 281 281 (by norm_num1) (by decide) (by decide) [shape281_0] (by decide +kernel)

private def shape313_0 : Shape 313 := primeShape curve12 (by
    constructor
    · change Nat.Prime 313; norm_num1
    · decide +kernel) no12
theorem clear313 : Cleared 313 := clearNorm 313 313 (by norm_num1) (by decide) (by decide) [shape313_0] (by decide +kernel)

private def shape337_0 : Shape 337 := primeShape curve13 (by
    constructor
    · change Nat.Prime 337; norm_num1
    · decide +kernel) no13
theorem clear337 : Cleared 337 := clearNorm 337 337 (by norm_num1) (by decide) (by decide) [shape337_0] (by decide +kernel)

private def shape353_0 : Shape 353 := primeShape curve14 (by
    constructor
    · change Nat.Prime 353; norm_num1
    · decide +kernel) no14
theorem clear353 : Cleared 353 := clearNorm 353 353 (by norm_num1) (by decide) (by decide) [shape353_0] (by decide +kernel)

private def shape401_0 : Shape 401 := primeShape curve15 (by
    constructor
    · change Nat.Prime 401; norm_num1
    · decide +kernel) no15
theorem clear401 : Cleared 401 := clearNorm 401 401 (by norm_num1) (by decide) (by decide) [shape401_0] (by decide +kernel)

private def shape409_0 : Shape 409 := primeShape curve16 (by
    constructor
    · change Nat.Prime 409; norm_num1
    · decide +kernel) no16
theorem clear409 : Cleared 409 := clearNorm 409 409 (by norm_num1) (by decide) (by decide) [shape409_0] (by decide +kernel)

private def shape433_0 : Shape 433 := primeShape curve17 (by
    constructor
    · change Nat.Prime 433; norm_num1
    · decide +kernel) no17
theorem clear433 : Cleared 433 := clearNorm 433 433 (by norm_num1) (by decide) (by decide) [shape433_0] (by decide +kernel)

private def shape449_0 : Shape 449 := primeShape curve18 (by
    constructor
    · change Nat.Prime 449; norm_num1
    · decide +kernel) no18
theorem clear449 : Cleared 449 := clearNorm 449 449 (by norm_num1) (by decide) (by decide) [shape449_0] (by decide +kernel)

private def shape457_0 : Shape 457 := primeShape curve19 (by
    constructor
    · change Nat.Prime 457; norm_num1
    · decide +kernel) no19
theorem clear457 : Cleared 457 := clearNorm 457 457 (by norm_num1) (by decide) (by decide) [shape457_0] (by decide +kernel)

private def shape521_0 : Shape 521 := primeShape curve20 (by
    constructor
    · change Nat.Prime 521; norm_num1
    · decide +kernel) no20
theorem clear521 : Cleared 521 := clearNorm 521 521 (by norm_num1) (by decide) (by decide) [shape521_0] (by decide +kernel)

private def shape569_0 : Shape 569 := primeShape curve21 (by
    constructor
    · change Nat.Prime 569; norm_num1
    · decide +kernel) no21
theorem clear569 : Cleared 569 := clearNorm 569 569 (by norm_num1) (by decide) (by decide) [shape569_0] (by decide +kernel)

private def shape577_0 : Shape 577 := primeShape curve22 (by
    constructor
    · change Nat.Prime 577; norm_num1
    · decide +kernel) no22
theorem clear577 : Cleared 577 := clearNorm 577 577 (by norm_num1) (by decide) (by decide) [shape577_0] (by decide +kernel)

private def shape593_0 : Shape 593 := primeShape curve23 (by
    constructor
    · change Nat.Prime 593; norm_num1
    · decide +kernel) no23
theorem clear593 : Cleared 593 := clearNorm 593 593 (by norm_num1) (by decide) (by decide) [shape593_0] (by decide +kernel)

private def shape601_0 : Shape 601 := primeShape curve24 (by
    constructor
    · change Nat.Prime 601; norm_num1
    · decide +kernel) no24
theorem clear601 : Cleared 601 := clearNorm 601 601 (by norm_num1) (by decide) (by decide) [shape601_0] (by decide +kernel)

private def shape617_0 : Shape 617 := primeShape curve25 (by
    constructor
    · change Nat.Prime 617; norm_num1
    · decide +kernel) no25
theorem clear617 : Cleared 617 := clearNorm 617 617 (by norm_num1) (by decide) (by decide) [shape617_0] (by decide +kernel)

private def shape641_0 : Shape 641 := primeShape curve26 (by
    constructor
    · change Nat.Prime 641; norm_num1
    · decide +kernel) no26
theorem clear641 : Cleared 641 := clearNorm 641 641 (by norm_num1) (by decide) (by decide) [shape641_0] (by decide +kernel)

private def shape673_0 : Shape 673 := primeShape curve27 (by
    constructor
    · change Nat.Prime 673; norm_num1
    · decide +kernel) no27
theorem clear673 : Cleared 673 := clearNorm 673 673 (by norm_num1) (by decide) (by decide) [shape673_0] (by decide +kernel)

private def shape697_0 : Shape 697 := badShape 697 17 17677 5112 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private def shape697_1 : Shape 697 := doubleShape curve28 curve29 17 41 (by norm_num1) (by norm_num1)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) no28 no29
theorem clear697 : Cleared 697 := clearNorm 697 17 (by norm_num1) (by decide) (by decide) [shape697_0,shape697_1] (by decide +kernel)

private def shape761_0 : Shape 761 := primeShape curve30 (by
    constructor
    · change Nat.Prime 761; norm_num1
    · decide +kernel) no30
theorem clear761 : Cleared 761 := clearNorm 761 761 (by norm_num1) (by decide) (by decide) [shape761_0] (by decide +kernel)

private def shape769_0 : Shape 769 := primeShape curve31 (by
    constructor
    · change Nat.Prime 769; norm_num1
    · decide +kernel) no31
theorem clear769 : Cleared 769 := clearNorm 769 769 (by norm_num1) (by decide) (by decide) [shape769_0] (by decide +kernel)

private def shape809_0 : Shape 809 := primeShape curve32 (by
    constructor
    · change Nat.Prime 809; norm_num1
    · decide +kernel) no32
theorem clear809 : Cleared 809 := clearNorm 809 809 (by norm_num1) (by decide) (by decide) [shape809_0] (by decide +kernel)

private def shape857_0 : Shape 857 := primeShape curve33 (by
    constructor
    · change Nat.Prime 857; norm_num1
    · decide +kernel) no33
theorem clear857 : Cleared 857 := clearNorm 857 857 (by norm_num1) (by decide) (by decide) [shape857_0] (by decide +kernel)

private def shape881_0 : Shape 881 := primeShape curve34 (by
    constructor
    · change Nat.Prime 881; norm_num1
    · decide +kernel) no34
theorem clear881 : Cleared 881 := clearNorm 881 881 (by norm_num1) (by decide) (by decide) [shape881_0] (by decide +kernel)

private def shape929_0 : Shape 929 := primeShape curve35 (by
    constructor
    · change Nat.Prime 929; norm_num1
    · decide +kernel) no35
theorem clear929 : Cleared 929 := clearNorm 929 929 (by norm_num1) (by decide) (by decide) [shape929_0] (by decide +kernel)

private def shape937_0 : Shape 937 := primeShape curve36 (by
    constructor
    · change Nat.Prime 937; norm_num1
    · decide +kernel) no36
theorem clear937 : Cleared 937 := clearNorm 937 937 (by norm_num1) (by decide) (by decide) [shape937_0] (by decide +kernel)

private def shape953_0 : Shape 953 := primeShape curve37 (by
    constructor
    · change Nat.Prime 953; norm_num1
    · decide +kernel) no37
theorem clear953 : Cleared 953 := clearNorm 953 953 (by norm_num1) (by decide) (by decide) [shape953_0] (by decide +kernel)

private def shape977_0 : Shape 977 := primeShape curve38 (by
    constructor
    · change Nat.Prime 977; norm_num1
    · decide +kernel) no38
theorem clear977 : Cleared 977 := clearNorm 977 977 (by norm_num1) (by decide) (by decide) [shape977_0] (by decide +kernel)

private def shape1009_0 : Shape 1009 := primeShape curve39 (by
    constructor
    · change Nat.Prime 1009; norm_num1
    · decide +kernel) no39
theorem clear1009 : Cleared 1009 := clearNorm 1009 1009 (by norm_num1) (by decide) (by decide) [shape1009_0] (by decide +kernel)

private def shape1033_0 : Shape 1033 := primeShape curve40 (by
    constructor
    · change Nat.Prime 1033; norm_num1
    · decide +kernel) no40
theorem clear1033 : Cleared 1033 := clearNorm 1033 1033 (by norm_num1) (by decide) (by decide) [shape1033_0] (by decide +kernel)

private def shape1049_0 : Shape 1049 := primeShape curve41 (by
    constructor
    · change Nat.Prime 1049; norm_num1
    · decide +kernel) no41
theorem clear1049 : Cleared 1049 := clearNorm 1049 1049 (by norm_num1) (by decide) (by decide) [shape1049_0] (by decide +kernel)

private def shape1097_0 : Shape 1097 := primeShape curve42 (by
    constructor
    · change Nat.Prime 1097; norm_num1
    · decide +kernel) no42
theorem clear1097 : Cleared 1097 := clearNorm 1097 1097 (by norm_num1) (by decide) (by decide) [shape1097_0] (by decide +kernel)

private def shape1129_0 : Shape 1129 := primeShape curve43 (by
    constructor
    · change Nat.Prime 1129; norm_num1
    · decide +kernel) no43
theorem clear1129 : Cleared 1129 := clearNorm 1129 1129 (by norm_num1) (by decide) (by decide) [shape1129_0] (by decide +kernel)

private def shape1153_0 : Shape 1153 := primeShape curve44 (by
    constructor
    · change Nat.Prime 1153; norm_num1
    · decide +kernel) no44
theorem clear1153 : Cleared 1153 := clearNorm 1153 1153 (by norm_num1) (by decide) (by decide) [shape1153_0] (by decide +kernel)

private def shape1193_0 : Shape 1193 := primeShape curve45 (by
    constructor
    · change Nat.Prime 1193; norm_num1
    · decide +kernel) no45
theorem clear1193 : Cleared 1193 := clearNorm 1193 1193 (by norm_num1) (by decide) (by decide) [shape1193_0] (by decide +kernel)

private def shape1201_0 : Shape 1201 := primeShape curve46 (by
    constructor
    · change Nat.Prime 1201; norm_num1
    · decide +kernel) no46
theorem clear1201 : Cleared 1201 := clearNorm 1201 1201 (by norm_num1) (by decide) (by decide) [shape1201_0] (by decide +kernel)

private def shape1217_0 : Shape 1217 := primeShape curve47 (by
    constructor
    · change Nat.Prime 1217; norm_num1
    · decide +kernel) no47
theorem clear1217 : Cleared 1217 := clearNorm 1217 1217 (by norm_num1) (by decide) (by decide) [shape1217_0] (by decide +kernel)

private def shape1241_0 : Shape 1241 := doubleShape curve48 curve49 17 73 (by norm_num1) (by norm_num1)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) no48 no49
private def shape1241_1 : Shape 1241 := badShape 1241 17 42460 10411 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem clear1241 : Cleared 1241 := clearNorm 1241 17 (by norm_num1) (by decide) (by decide) [shape1241_0,shape1241_1] (by decide +kernel)

private def shape1249_0 : Shape 1249 := primeShape curve50 (by
    constructor
    · change Nat.Prime 1249; norm_num1
    · decide +kernel) no50
theorem clear1249 : Cleared 1249 := clearNorm 1249 1249 (by norm_num1) (by decide) (by decide) [shape1249_0] (by decide +kernel)

private def shape1289_0 : Shape 1289 := primeShape curve51 (by
    constructor
    · change Nat.Prime 1289; norm_num1
    · decide +kernel) no51
theorem clear1289 : Cleared 1289 := clearNorm 1289 1289 (by norm_num1) (by decide) (by decide) [shape1289_0] (by decide +kernel)

private def shape1297_0 : Shape 1297 := primeShape curve52 (by
    constructor
    · change Nat.Prime 1297; norm_num1
    · decide +kernel) no52
theorem clear1297 : Cleared 1297 := clearNorm 1297 1297 (by norm_num1) (by decide) (by decide) [shape1297_0] (by decide +kernel)

private def shape1321_0 : Shape 1321 := primeShape curve53 (by
    constructor
    · change Nat.Prime 1321; norm_num1
    · decide +kernel) no53
theorem clear1321 : Cleared 1321 := clearNorm 1321 1321 (by norm_num1) (by decide) (by decide) [shape1321_0] (by decide +kernel)

private def shape1361_0 : Shape 1361 := primeShape curve54 (by
    constructor
    · change Nat.Prime 1361; norm_num1
    · decide +kernel) no54
theorem clear1361 : Cleared 1361 := clearNorm 1361 1361 (by norm_num1) (by decide) (by decide) [shape1361_0] (by decide +kernel)

private def shape1409_0 : Shape 1409 := primeShape curve55 (by
    constructor
    · change Nat.Prime 1409; norm_num1
    · decide +kernel) no55
theorem clear1409 : Cleared 1409 := clearNorm 1409 1409 (by norm_num1) (by decide) (by decide) [shape1409_0] (by decide +kernel)

private def shape1433_0 : Shape 1433 := primeShape curve56 (by
    constructor
    · change Nat.Prime 1433; norm_num1
    · decide +kernel) no56
theorem clear1433 : Cleared 1433 := clearNorm 1433 1433 (by norm_num1) (by decide) (by decide) [shape1433_0] (by decide +kernel)

private def shape1481_0 : Shape 1481 := primeShape curve57 (by
    constructor
    · change Nat.Prime 1481; norm_num1
    · decide +kernel) no57
theorem clear1481 : Cleared 1481 := clearNorm 1481 1481 (by norm_num1) (by decide) (by decide) [shape1481_0] (by decide +kernel)

private def shape1489_0 : Shape 1489 := primeShape curve58 (by
    constructor
    · change Nat.Prime 1489; norm_num1
    · decide +kernel) no58
theorem clear1489 : Cleared 1489 := clearNorm 1489 1489 (by norm_num1) (by decide) (by decide) [shape1489_0] (by decide +kernel)

private def shape1513_0 : Shape 1513 := badShape 1513 17 47556 34669 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private def shape1513_1 : Shape 1513 := badShape 1513 17 43821 39284 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem clear1513 : Cleared 1513 := clearNorm 1513 17 (by norm_num1) (by decide) (by decide) [shape1513_0,shape1513_1] (by decide +kernel)

private def shape1553_0 : Shape 1553 := primeShape curve59 (by
    constructor
    · change Nat.Prime 1553; norm_num1
    · decide +kernel) no59
theorem clear1553 : Cleared 1553 := clearNorm 1553 1553 (by norm_num1) (by decide) (by decide) [shape1553_0] (by decide +kernel)

private def shape1601_0 : Shape 1601 := primeShape curve60 (by
    constructor
    · change Nat.Prime 1601; norm_num1
    · decide +kernel) no60
theorem clear1601 : Cleared 1601 := clearNorm 1601 1601 (by norm_num1) (by decide) (by decide) [shape1601_0] (by decide +kernel)

private def shape1609_0 : Shape 1609 := primeShape curve61 (by
    constructor
    · change Nat.Prime 1609; norm_num1
    · decide +kernel) no61
theorem clear1609 : Cleared 1609 := clearNorm 1609 1609 (by norm_num1) (by decide) (by decide) [shape1609_0] (by decide +kernel)

private def shape1649_0 : Shape 1649 := badShape 1649 17 33257 58120 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private def shape1649_1 : Shape 1649 := doubleShape curve62 curve63 17 97 (by norm_num1) (by norm_num1)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) no62 no63
theorem clear1649 : Cleared 1649 := clearNorm 1649 17 (by norm_num1) (by decide) (by decide) [shape1649_0,shape1649_1] (by decide +kernel)

private def shape1657_0 : Shape 1657 := primeShape curve64 (by
    constructor
    · change Nat.Prime 1657; norm_num1
    · decide +kernel) no64
theorem clear1657 : Cleared 1657 := clearNorm 1657 1657 (by norm_num1) (by decide) (by decide) [shape1657_0] (by decide +kernel)

private def shape1697_0 : Shape 1697 := primeShape curve65 (by
    constructor
    · change Nat.Prime 1697; norm_num1
    · decide +kernel) no65
theorem clear1697 : Cleared 1697 := clearNorm 1697 1697 (by norm_num1) (by decide) (by decide) [shape1697_0] (by decide +kernel)

private def shape1721_0 : Shape 1721 := primeShape curve66 (by
    constructor
    · change Nat.Prime 1721; norm_num1
    · decide +kernel) no66
theorem clear1721 : Cleared 1721 := clearNorm 1721 1721 (by norm_num1) (by decide) (by decide) [shape1721_0] (by decide +kernel)

private def shape1753_0 : Shape 1753 := primeShape curve67 (by
    constructor
    · change Nat.Prime 1753; norm_num1
    · decide +kernel) no67
theorem clear1753 : Cleared 1753 := clearNorm 1753 1753 (by norm_num1) (by decide) (by decide) [shape1753_0] (by decide +kernel)

private def shape1777_0 : Shape 1777 := primeShape curve68 (by
    constructor
    · change Nat.Prime 1777; norm_num1
    · decide +kernel) no68
theorem clear1777 : Cleared 1777 := clearNorm 1777 1777 (by norm_num1) (by decide) (by decide) [shape1777_0] (by decide +kernel)

private def shape1801_0 : Shape 1801 := primeShape curve69 (by
    constructor
    · change Nat.Prime 1801; norm_num1
    · decide +kernel) no69
theorem clear1801 : Cleared 1801 := clearNorm 1801 1801 (by norm_num1) (by decide) (by decide) [shape1801_0] (by decide +kernel)

private def shape1873_0 : Shape 1873 := primeShape curve70 (by
    constructor
    · change Nat.Prime 1873; norm_num1
    · decide +kernel) no70
theorem clear1873 : Cleared 1873 := clearNorm 1873 1873 (by norm_num1) (by decide) (by decide) [shape1873_0] (by decide +kernel)

private def shape1889_0 : Shape 1889 := primeShape curve71 (by
    constructor
    · change Nat.Prime 1889; norm_num1
    · decide +kernel) no71
theorem clear1889 : Cleared 1889 := clearNorm 1889 1889 (by norm_num1) (by decide) (by decide) [shape1889_0] (by decide +kernel)

private def shape1913_0 : Shape 1913 := primeShape curve72 (by
    constructor
    · change Nat.Prime 1913; norm_num1
    · decide +kernel) no72
theorem clear1913 : Cleared 1913 := clearNorm 1913 1913 (by norm_num1) (by decide) (by decide) [shape1913_0] (by decide +kernel)

private def shape1921_0 : Shape 1921 := badShape 1921 17 83260 12519 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private def shape1921_1 : Shape 1921 := doubleShape curve73 curve74 17 113 (by norm_num1) (by norm_num1)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) no73 no74
theorem clear1921 : Cleared 1921 := clearNorm 1921 17 (by norm_num1) (by decide) (by decide) [shape1921_0,shape1921_1] (by decide +kernel)

private def shape1993_0 : Shape 1993 := primeShape curve75 (by
    constructor
    · change Nat.Prime 1993; norm_num1
    · decide +kernel) no75
theorem clear1993 : Cleared 1993 := clearNorm 1993 1993 (by norm_num1) (by decide) (by decide) [shape1993_0] (by decide +kernel)

private def shape2017_0 : Shape 2017 := primeShape curve76 (by
    constructor
    · change Nat.Prime 2017; norm_num1
    · decide +kernel) no76
theorem clear2017 : Cleared 2017 := clearNorm 2017 2017 (by norm_num1) (by decide) (by decide) [shape2017_0] (by decide +kernel)

private def shape2081_0 : Shape 2081 := primeShape curve77 (by
    constructor
    · change Nat.Prime 2081; norm_num1
    · decide +kernel) no77
theorem clear2081 : Cleared 2081 := clearNorm 2081 2081 (by norm_num1) (by decide) (by decide) [shape2081_0] (by decide +kernel)

private def shape2089_0 : Shape 2089 := primeShape curve78 (by
    constructor
    · change Nat.Prime 2089; norm_num1
    · decide +kernel) no78
theorem clear2089 : Cleared 2089 := clearNorm 2089 2089 (by norm_num1) (by decide) (by decide) [shape2089_0] (by decide +kernel)

private def shape2113_0 : Shape 2113 := primeShape curve79 (by
    constructor
    · change Nat.Prime 2113; norm_num1
    · decide +kernel) no79
theorem clear2113 : Cleared 2113 := clearNorm 2113 2113 (by norm_num1) (by decide) (by decide) [shape2113_0] (by decide +kernel)

private def shape2129_0 : Shape 2129 := primeShape curve80 (by
    constructor
    · change Nat.Prime 2129; norm_num1
    · decide +kernel) no80
theorem clear2129 : Cleared 2129 := clearNorm 2129 2129 (by norm_num1) (by decide) (by decide) [shape2129_0] (by decide +kernel)

private def shape2137_0 : Shape 2137 := primeShape curve81 (by
    constructor
    · change Nat.Prime 2137; norm_num1
    · decide +kernel) no81
theorem clear2137 : Cleared 2137 := clearNorm 2137 2137 (by norm_num1) (by decide) (by decide) [shape2137_0] (by decide +kernel)

private def shape2153_0 : Shape 2153 := primeShape curve82 (by
    constructor
    · change Nat.Prime 2153; norm_num1
    · decide +kernel) no82
theorem clear2153 : Cleared 2153 := clearNorm 2153 2153 (by norm_num1) (by decide) (by decide) [shape2153_0] (by decide +kernel)

private def shape2161_0 : Shape 2161 := primeShape curve83 (by
    constructor
    · change Nat.Prime 2161; norm_num1
    · decide +kernel) no83
theorem clear2161 : Cleared 2161 := clearNorm 2161 2161 (by norm_num1) (by decide) (by decide) [shape2161_0] (by decide +kernel)

private def shape2273_0 : Shape 2273 := primeShape curve84 (by
    constructor
    · change Nat.Prime 2273; norm_num1
    · decide +kernel) no84
theorem clear2273 : Cleared 2273 := clearNorm 2273 2273 (by norm_num1) (by decide) (by decide) [shape2273_0] (by decide +kernel)

private def shape2281_0 : Shape 2281 := primeShape curve85 (by
    constructor
    · change Nat.Prime 2281; norm_num1
    · decide +kernel) no85
theorem clear2281 : Cleared 2281 := clearNorm 2281 2281 (by norm_num1) (by decide) (by decide) [shape2281_0] (by decide +kernel)

private def shape2297_0 : Shape 2297 := primeShape curve86 (by
    constructor
    · change Nat.Prime 2297; norm_num1
    · decide +kernel) no86
theorem clear2297 : Cleared 2297 := clearNorm 2297 2297 (by norm_num1) (by decide) (by decide) [shape2297_0] (by decide +kernel)

private def shape2329_0 : Shape 2329 := badShape 2329 17 34435 106992 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private def shape2329_1 : Shape 2329 := badShape 2329 17 109917 23480 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem clear2329 : Cleared 2329 := clearNorm 2329 17 (by norm_num1) (by decide) (by decide) [shape2329_0,shape2329_1] (by decide +kernel)

private def shape2377_0 : Shape 2377 := primeShape curve87 (by
    constructor
    · change Nat.Prime 2377; norm_num1
    · decide +kernel) no87
theorem clear2377 : Cleared 2377 := clearNorm 2377 2377 (by norm_num1) (by decide) (by decide) [shape2377_0] (by decide +kernel)

private def shape2393_0 : Shape 2393 := primeShape curve88 (by
    constructor
    · change Nat.Prime 2393; norm_num1
    · decide +kernel) no88
theorem clear2393 : Cleared 2393 := clearNorm 2393 2393 (by norm_num1) (by decide) (by decide) [shape2393_0] (by decide +kernel)

private def shape2417_0 : Shape 2417 := primeShape curve89 (by
    constructor
    · change Nat.Prime 2417; norm_num1
    · decide +kernel) no89
theorem clear2417 : Cleared 2417 := clearNorm 2417 2417 (by norm_num1) (by decide) (by decide) [shape2417_0] (by decide +kernel)

private def shape2441_0 : Shape 2441 := primeShape curve90 (by
    constructor
    · change Nat.Prime 2441; norm_num1
    · decide +kernel) no90
theorem clear2441 : Cleared 2441 := clearNorm 2441 2441 (by norm_num1) (by decide) (by decide) [shape2441_0] (by decide +kernel)

private def shape2473_0 : Shape 2473 := primeShape curve91 (by
    constructor
    · change Nat.Prime 2473; norm_num1
    · decide +kernel) no91
theorem clear2473 : Cleared 2473 := clearNorm 2473 2473 (by norm_num1) (by decide) (by decide) [shape2473_0] (by decide +kernel)

private def shape2521_0 : Shape 2521 := primeShape curve92 (by
    constructor
    · change Nat.Prime 2521; norm_num1
    · decide +kernel) no92
theorem clear2521 : Cleared 2521 := clearNorm 2521 2521 (by norm_num1) (by decide) (by decide) [shape2521_0] (by decide +kernel)

private def shape2593_0 : Shape 2593 := primeShape curve93 (by
    constructor
    · change Nat.Prime 2593; norm_num1
    · decide +kernel) no93
theorem clear2593 : Cleared 2593 := clearNorm 2593 2593 (by norm_num1) (by decide) (by decide) [shape2593_0] (by decide +kernel)

private def shape2609_0 : Shape 2609 := primeShape curve94 (by
    constructor
    · change Nat.Prime 2609; norm_num1
    · decide +kernel) no94
theorem clear2609 : Cleared 2609 := clearNorm 2609 2609 (by norm_num1) (by decide) (by decide) [shape2609_0] (by decide +kernel)

private def shape2617_0 : Shape 2617 := primeShape curve95 (by
    constructor
    · change Nat.Prime 2617; norm_num1
    · decide +kernel) no95
theorem clear2617 : Cleared 2617 := clearNorm 2617 2617 (by norm_num1) (by decide) (by decide) [shape2617_0] (by decide +kernel)

private def shape2633_0 : Shape 2633 := primeShape curve96 (by
    constructor
    · change Nat.Prime 2633; norm_num1
    · decide +kernel) no96
theorem clear2633 : Cleared 2633 := clearNorm 2633 2633 (by norm_num1) (by decide) (by decide) [shape2633_0] (by decide +kernel)

private def shape2657_0 : Shape 2657 := primeShape curve97 (by
    constructor
    · change Nat.Prime 2657; norm_num1
    · decide +kernel) no97
theorem clear2657 : Cleared 2657 := clearNorm 2657 2657 (by norm_num1) (by decide) (by decide) [shape2657_0] (by decide +kernel)

private def shape2689_0 : Shape 2689 := primeShape curve98 (by
    constructor
    · change Nat.Prime 2689; norm_num1
    · decide +kernel) no98
theorem clear2689 : Cleared 2689 := clearNorm 2689 2689 (by norm_num1) (by decide) (by decide) [shape2689_0] (by decide +kernel)

private def shape2713_0 : Shape 2713 := primeShape curve99 (by
    constructor
    · change Nat.Prime 2713; norm_num1
    · decide +kernel) no99
theorem clear2713 : Cleared 2713 := clearNorm 2713 2713 (by norm_num1) (by decide) (by decide) [shape2713_0] (by decide +kernel)

private def shape2729_0 : Shape 2729 := primeShape curve100 (by
    constructor
    · change Nat.Prime 2729; norm_num1
    · decide +kernel) no100
theorem clear2729 : Cleared 2729 := clearNorm 2729 2729 (by norm_num1) (by decide) (by decide) [shape2729_0] (by decide +kernel)

private def shape2753_0 : Shape 2753 := primeShape curve101 (by
    constructor
    · change Nat.Prime 2753; norm_num1
    · decide +kernel) no101
theorem clear2753 : Cleared 2753 := clearNorm 2753 2753 (by norm_num1) (by decide) (by decide) [shape2753_0] (by decide +kernel)

private def shape2777_0 : Shape 2777 := primeShape curve102 (by
    constructor
    · change Nat.Prime 2777; norm_num1
    · decide +kernel) no102
theorem clear2777 : Cleared 2777 := clearNorm 2777 2777 (by norm_num1) (by decide) (by decide) [shape2777_0] (by decide +kernel)

private def shape2801_0 : Shape 2801 := primeShape curve103 (by
    constructor
    · change Nat.Prime 2801; norm_num1
    · decide +kernel) no103
theorem clear2801 : Cleared 2801 := clearNorm 2801 2801 (by norm_num1) (by decide) (by decide) [shape2801_0] (by decide +kernel)

private def shape2833_0 : Shape 2833 := primeShape curve104 (by
    constructor
    · change Nat.Prime 2833; norm_num1
    · decide +kernel) no104
theorem clear2833 : Cleared 2833 := clearNorm 2833 2833 (by norm_num1) (by decide) (by decide) [shape2833_0] (by decide +kernel)

private def shape2857_0 : Shape 2857 := primeShape curve105 (by
    constructor
    · change Nat.Prime 2857; norm_num1
    · decide +kernel) no105
theorem clear2857 : Cleared 2857 := clearNorm 2857 2857 (by norm_num1) (by decide) (by decide) [shape2857_0] (by decide +kernel)

private def shape2897_0 : Shape 2897 := primeShape curve106 (by
    constructor
    · change Nat.Prime 2897; norm_num1
    · decide +kernel) no106
theorem clear2897 : Cleared 2897 := clearNorm 2897 2897 (by norm_num1) (by decide) (by decide) [shape2897_0] (by decide +kernel)

private def shape2953_0 : Shape 2953 := primeShape curve107 (by
    constructor
    · change Nat.Prime 2953; norm_num1
    · decide +kernel) no107
theorem clear2953 : Cleared 2953 := clearNorm 2953 2953 (by norm_num1) (by decide) (by decide) [shape2953_0] (by decide +kernel)

private def shape2969_0 : Shape 2969 := primeShape curve108 (by
    constructor
    · change Nat.Prime 2969; norm_num1
    · decide +kernel) no108
theorem clear2969 : Cleared 2969 := clearNorm 2969 2969 (by norm_num1) (by decide) (by decide) [shape2969_0] (by decide +kernel)

private def shape2993_0 : Shape 2993 := badShape 2993 41 132991 95524 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private def shape2993_1 : Shape 2993 := badShape 2993 41 163604 6721 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem clear2993 : Cleared 2993 := clearNorm 2993 41 (by norm_num1) (by decide) (by decide) [shape2993_0,shape2993_1] (by decide +kernel)

private def shape3001_0 : Shape 3001 := primeShape curve109 (by
    constructor
    · change Nat.Prime 3001; norm_num1
    · decide +kernel) no109
theorem clear3001 : Cleared 3001 := clearNorm 3001 3001 (by norm_num1) (by decide) (by decide) [shape3001_0] (by decide +kernel)

private def shape3041_0 : Shape 3041 := primeShape curve110 (by
    constructor
    · change Nat.Prime 3041; norm_num1
    · decide +kernel) no110
theorem clear3041 : Cleared 3041 := clearNorm 3041 3041 (by norm_num1) (by decide) (by decide) [shape3041_0] (by decide +kernel)

private def shape3049_0 : Shape 3049 := primeShape curve111 (by
    constructor
    · change Nat.Prime 3049; norm_num1
    · decide +kernel) no111
theorem clear3049 : Cleared 3049 := clearNorm 3049 3049 (by norm_num1) (by decide) (by decide) [shape3049_0] (by decide +kernel)

private def shape3089_0 : Shape 3089 := primeShape curve112 (by
    constructor
    · change Nat.Prime 3089; norm_num1
    · decide +kernel) no112
theorem clear3089 : Cleared 3089 := clearNorm 3089 3089 (by norm_num1) (by decide) (by decide) [shape3089_0] (by decide +kernel)

private def shape3121_0 : Shape 3121 := primeShape curve113 (by
    constructor
    · change Nat.Prime 3121; norm_num1
    · decide +kernel) no113
theorem clear3121 : Cleared 3121 := clearNorm 3121 3121 (by norm_num1) (by decide) (by decide) [shape3121_0] (by decide +kernel)

private def shape3137_0 : Shape 3137 := primeShape curve114 (by
    constructor
    · change Nat.Prime 3137; norm_num1
    · decide +kernel) no114
theorem clear3137 : Cleared 3137 := clearNorm 3137 3137 (by norm_num1) (by decide) (by decide) [shape3137_0] (by decide +kernel)

private def shape3169_0 : Shape 3169 := primeShape curve115 (by
    constructor
    · change Nat.Prime 3169; norm_num1
    · decide +kernel) no115
theorem clear3169 : Cleared 3169 := clearNorm 3169 3169 (by norm_num1) (by decide) (by decide) [shape3169_0] (by decide +kernel)

private def shape3209_0 : Shape 3209 := primeShape curve116 (by
    constructor
    · change Nat.Prime 3209; norm_num1
    · decide +kernel) no116
theorem clear3209 : Cleared 3209 := clearNorm 3209 3209 (by norm_num1) (by decide) (by decide) [shape3209_0] (by decide +kernel)

private def shape3217_0 : Shape 3217 := primeShape curve117 (by
    constructor
    · change Nat.Prime 3217; norm_num1
    · decide +kernel) no117
theorem clear3217 : Cleared 3217 := clearNorm 3217 3217 (by norm_num1) (by decide) (by decide) [shape3217_0] (by decide +kernel)

private def shape3257_0 : Shape 3257 := primeShape curve118 (by
    constructor
    · change Nat.Prime 3257; norm_num1
    · decide +kernel) no118
theorem clear3257 : Cleared 3257 := clearNorm 3257 3257 (by norm_num1) (by decide) (by decide) [shape3257_0] (by decide +kernel)

private def shape3281_0 : Shape 3281 := doubleShape curve119 curve120 17 193 (by norm_num1) (by norm_num1)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) no119 no120
private def shape3281_1 : Shape 3281 := badShape 3281 17 137720 127879 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem clear3281 : Cleared 3281 := clearNorm 3281 17 (by norm_num1) (by decide) (by decide) [shape3281_0,shape3281_1] (by decide +kernel)

private def shape3313_0 : Shape 3313 := primeShape curve121 (by
    constructor
    · change Nat.Prime 3313; norm_num1
    · decide +kernel) no121
theorem clear3313 : Cleared 3313 := clearNorm 3313 3313 (by norm_num1) (by decide) (by decide) [shape3313_0] (by decide +kernel)

private def shape3329_0 : Shape 3329 := primeShape curve122 (by
    constructor
    · change Nat.Prime 3329; norm_num1
    · decide +kernel) no122
theorem clear3329 : Cleared 3329 := clearNorm 3329 3329 (by norm_num1) (by decide) (by decide) [shape3329_0] (by decide +kernel)

private def shape3361_0 : Shape 3361 := primeShape curve123 (by
    constructor
    · change Nat.Prime 3361; norm_num1
    · decide +kernel) no123
theorem clear3361 : Cleared 3361 := clearNorm 3361 3361 (by norm_num1) (by decide) (by decide) [shape3361_0] (by decide +kernel)

private def shape3433_0 : Shape 3433 := primeShape curve124 (by
    constructor
    · change Nat.Prime 3433; norm_num1
    · decide +kernel) no124
theorem clear3433 : Cleared 3433 := clearNorm 3433 3433 (by norm_num1) (by decide) (by decide) [shape3433_0] (by decide +kernel)

private def shape3449_0 : Shape 3449 := primeShape curve125 (by
    constructor
    · change Nat.Prime 3449; norm_num1
    · decide +kernel) no125
theorem clear3449 : Cleared 3449 := clearNorm 3449 3449 (by norm_num1) (by decide) (by decide) [shape3449_0] (by decide +kernel)

private def shape3457_0 : Shape 3457 := primeShape curve126 (by
    constructor
    · change Nat.Prime 3457; norm_num1
    · decide +kernel) no126
theorem clear3457 : Cleared 3457 := clearNorm 3457 3457 (by norm_num1) (by decide) (by decide) [shape3457_0] (by decide +kernel)

private def shape3529_0 : Shape 3529 := primeShape curve127 (by
    constructor
    · change Nat.Prime 3529; norm_num1
    · decide +kernel) no127
theorem clear3529 : Cleared 3529 := clearNorm 3529 3529 (by norm_num1) (by decide) (by decide) [shape3529_0] (by decide +kernel)

private def shape3593_0 : Shape 3593 := primeShape curve128 (by
    constructor
    · change Nat.Prime 3593; norm_num1
    · decide +kernel) no128
theorem clear3593 : Cleared 3593 := clearNorm 3593 3593 (by norm_num1) (by decide) (by decide) [shape3593_0] (by decide +kernel)

private def shape3617_0 : Shape 3617 := primeShape curve129 (by
    constructor
    · change Nat.Prime 3617; norm_num1
    · decide +kernel) no129
theorem clear3617 : Cleared 3617 := clearNorm 3617 3617 (by norm_num1) (by decide) (by decide) [shape3617_0] (by decide +kernel)

private def shape3649_0 : Shape 3649 := badShape 3649 41 75257 207180 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private def shape3649_1 : Shape 3649 := doubleShape curve130 curve131 41 89 (by norm_num1) (by norm_num1)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) no130 no131
theorem clear3649 : Cleared 3649 := clearNorm 3649 41 (by norm_num1) (by decide) (by decide) [shape3649_0,shape3649_1] (by decide +kernel)

private def shape3673_0 : Shape 3673 := primeShape curve132 (by
    constructor
    · change Nat.Prime 3673; norm_num1
    · decide +kernel) no132
theorem clear3673 : Cleared 3673 := clearNorm 3673 3673 (by norm_num1) (by decide) (by decide) [shape3673_0] (by decide +kernel)

private def shape3697_0 : Shape 3697 := primeShape curve133 (by
    constructor
    · change Nat.Prime 3697; norm_num1
    · decide +kernel) no133
theorem clear3697 : Cleared 3697 := clearNorm 3697 3697 (by norm_num1) (by decide) (by decide) [shape3697_0] (by decide +kernel)

private def shape3761_0 : Shape 3761 := primeShape curve134 (by
    constructor
    · change Nat.Prime 3761; norm_num1
    · decide +kernel) no134
theorem clear3761 : Cleared 3761 := clearNorm 3761 3761 (by norm_num1) (by decide) (by decide) [shape3761_0] (by decide +kernel)

private def shape3769_0 : Shape 3769 := primeShape curve135 (by
    constructor
    · change Nat.Prime 3769; norm_num1
    · decide +kernel) no135
theorem clear3769 : Cleared 3769 := clearNorm 3769 3769 (by norm_num1) (by decide) (by decide) [shape3769_0] (by decide +kernel)

private def shape3793_0 : Shape 3793 := primeShape curve136 (by
    constructor
    · change Nat.Prime 3793; norm_num1
    · decide +kernel) no136
theorem clear3793 : Cleared 3793 := clearNorm 3793 3793 (by norm_num1) (by decide) (by decide) [shape3793_0] (by decide +kernel)

private def shape3833_0 : Shape 3833 := primeShape curve137 (by
    constructor
    · change Nat.Prime 3833; norm_num1
    · decide +kernel) no137
theorem clear3833 : Cleared 3833 := clearNorm 3833 3833 (by norm_num1) (by decide) (by decide) [shape3833_0] (by decide +kernel)

private def shape3881_0 : Shape 3881 := primeShape curve138 (by
    constructor
    · change Nat.Prime 3881; norm_num1
    · decide +kernel) no138
theorem clear3881 : Cleared 3881 := clearNorm 3881 3881 (by norm_num1) (by decide) (by decide) [shape3881_0] (by decide +kernel)

private def shape3889_0 : Shape 3889 := primeShape curve139 (by
    constructor
    · change Nat.Prime 3889; norm_num1
    · decide +kernel) no139
theorem clear3889 : Cleared 3889 := clearNorm 3889 3889 (by norm_num1) (by decide) (by decide) [shape3889_0] (by decide +kernel)

private def shape3929_0 : Shape 3929 := primeShape curve140 (by
    constructor
    · change Nat.Prime 3929; norm_num1
    · decide +kernel) no140
theorem clear3929 : Cleared 3929 := clearNorm 3929 3929 (by norm_num1) (by decide) (by decide) [shape3929_0] (by decide +kernel)

private def shape3961_0 : Shape 3961 := doubleShape curve141 curve142 17 233 (by norm_num1) (by norm_num1)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) no141 no142
private def shape3961_1 : Shape 3961 := badShape 3961 17 182116 170235 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem clear3961 : Cleared 3961 := clearNorm 3961 17 (by norm_num1) (by decide) (by decide) [shape3961_0,shape3961_1] (by decide +kernel)

private def shape3977_0 : Shape 3977 := doubleShape curve143 curve144 41 97 (by norm_num1) (by norm_num1)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) no143 no144
private def shape3977_1 : Shape 3977 := badShape 3977 41 248443 34328 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem clear3977 : Cleared 3977 := clearNorm 3977 41 (by norm_num1) (by decide) (by decide) [shape3977_0,shape3977_1] (by decide +kernel)

private def shape4001_0 : Shape 4001 := primeShape curve145 (by
    constructor
    · change Nat.Prime 4001; norm_num1
    · decide +kernel) no145
theorem clear4001 : Cleared 4001 := clearNorm 4001 4001 (by norm_num1) (by decide) (by decide) [shape4001_0] (by decide +kernel)

private def shape4049_0 : Shape 4049 := primeShape curve146 (by
    constructor
    · change Nat.Prime 4049; norm_num1
    · decide +kernel) no146
theorem clear4049 : Cleared 4049 := clearNorm 4049 4049 (by norm_num1) (by decide) (by decide) [shape4049_0] (by decide +kernel)

private def shape4057_0 : Shape 4057 := primeShape curve147 (by
    constructor
    · change Nat.Prime 4057; norm_num1
    · decide +kernel) no147
theorem clear4057 : Cleared 4057 := clearNorm 4057 4057 (by norm_num1) (by decide) (by decide) [shape4057_0] (by decide +kernel)

private def shape4073_0 : Shape 4073 := primeShape curve148 (by
    constructor
    · change Nat.Prime 4073; norm_num1
    · decide +kernel) no148
theorem clear4073 : Cleared 4073 := clearNorm 4073 4073 (by norm_num1) (by decide) (by decide) [shape4073_0] (by decide +kernel)

private def shape4097_0 : Shape 4097 := doubleShape curve149 curve150 17 241 (by norm_num1) (by norm_num1)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) no149 no150
private def shape4097_1 : Shape 4097 := badShape 4097 17 261857 14168 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem clear4097 : Cleared 4097 := clearNorm 4097 17 (by norm_num1) (by decide) (by decide) [shape4097_0,shape4097_1] (by decide +kernel)

private def shape4129_0 : Shape 4129 := primeShape curve151 (by
    constructor
    · change Nat.Prime 4129; norm_num1
    · decide +kernel) no151
theorem clear4129 : Cleared 4129 := clearNorm 4129 4129 (by norm_num1) (by decide) (by decide) [shape4129_0] (by decide +kernel)

private def shape4153_0 : Shape 4153 := primeShape curve152 (by
    constructor
    · change Nat.Prime 4153; norm_num1
    · decide +kernel) no152
theorem clear4153 : Cleared 4153 := clearNorm 4153 4153 (by norm_num1) (by decide) (by decide) [shape4153_0] (by decide +kernel)

private def shape4177_0 : Shape 4177 := primeShape curve153 (by
    constructor
    · change Nat.Prime 4177; norm_num1
    · decide +kernel) no153
theorem clear4177 : Cleared 4177 := clearNorm 4177 4177 (by norm_num1) (by decide) (by decide) [shape4177_0] (by decide +kernel)

private def shape4201_0 : Shape 4201 := primeShape curve154 (by
    constructor
    · change Nat.Prime 4201; norm_num1
    · decide +kernel) no154
theorem clear4201 : Cleared 4201 := clearNorm 4201 4201 (by norm_num1) (by decide) (by decide) [shape4201_0] (by decide +kernel)

private def shape4217_0 : Shape 4217 := primeShape curve155 (by
    constructor
    · change Nat.Prime 4217; norm_num1
    · decide +kernel) no155
theorem clear4217 : Cleared 4217 := clearNorm 4217 4217 (by norm_num1) (by decide) (by decide) [shape4217_0] (by decide +kernel)

private def shape4241_0 : Shape 4241 := primeShape curve156 (by
    constructor
    · change Nat.Prime 4241; norm_num1
    · decide +kernel) no156
theorem clear4241 : Cleared 4241 := clearNorm 4241 4241 (by norm_num1) (by decide) (by decide) [shape4241_0] (by decide +kernel)

private def shape4273_0 : Shape 4273 := primeShape curve157 (by
    constructor
    · change Nat.Prime 4273; norm_num1
    · decide +kernel) no157
theorem clear4273 : Cleared 4273 := clearNorm 4273 4273 (by norm_num1) (by decide) (by decide) [shape4273_0] (by decide +kernel)

private def shape4289_0 : Shape 4289 := primeShape curve158 (by
    constructor
    · change Nat.Prime 4289; norm_num1
    · decide +kernel) no158
theorem clear4289 : Cleared 4289 := clearNorm 4289 4289 (by norm_num1) (by decide) (by decide) [shape4289_0] (by decide +kernel)

private def shape4297_0 : Shape 4297 := primeShape curve159 (by
    constructor
    · change Nat.Prime 4297; norm_num1
    · decide +kernel) no159
theorem clear4297 : Cleared 4297 := clearNorm 4297 4297 (by norm_num1) (by decide) (by decide) [shape4297_0] (by decide +kernel)

private def shape4337_0 : Shape 4337 := primeShape curve160 (by
    constructor
    · change Nat.Prime 4337; norm_num1
    · decide +kernel) no160
theorem clear4337 : Cleared 4337 := clearNorm 4337 4337 (by norm_num1) (by decide) (by decide) [shape4337_0] (by decide +kernel)

private def shape4369_0 : Shape 4369 := badShape 4369 17 150372 246545 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private def shape4369_1 : Shape 4369 := badShape 4369 17 230140 174447 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem clear4369 : Cleared 4369 := clearNorm 4369 17 (by norm_num1) (by decide) (by decide) [shape4369_0,shape4369_1] (by decide +kernel)

private def shape4409_0 : Shape 4409 := primeShape curve161 (by
    constructor
    · change Nat.Prime 4409; norm_num1
    · decide +kernel) no161
theorem clear4409 : Cleared 4409 := clearNorm 4409 4409 (by norm_num1) (by decide) (by decide) [shape4409_0] (by decide +kernel)

private def shape4441_0 : Shape 4441 := primeShape curve162 (by
    constructor
    · change Nat.Prime 4441; norm_num1
    · decide +kernel) no162
theorem clear4441 : Cleared 4441 := clearNorm 4441 4441 (by norm_num1) (by decide) (by decide) [shape4441_0] (by decide +kernel)

private def shape4457_0 : Shape 4457 := primeShape curve163 (by
    constructor
    · change Nat.Prime 4457; norm_num1
    · decide +kernel) no163
theorem clear4457 : Cleared 4457 := clearNorm 4457 4457 (by norm_num1) (by decide) (by decide) [shape4457_0] (by decide +kernel)

private def shape4481_0 : Shape 4481 := primeShape curve164 (by
    constructor
    · change Nat.Prime 4481; norm_num1
    · decide +kernel) no164
theorem clear4481 : Cleared 4481 := clearNorm 4481 4481 (by norm_num1) (by decide) (by decide) [shape4481_0] (by decide +kernel)

private def shape4513_0 : Shape 4513 := primeShape curve165 (by
    constructor
    · change Nat.Prime 4513; norm_num1
    · decide +kernel) no165
theorem clear4513 : Cleared 4513 := clearNorm 4513 4513 (by norm_num1) (by decide) (by decide) [shape4513_0] (by decide +kernel)

private def shape4561_0 : Shape 4561 := primeShape curve166 (by
    constructor
    · change Nat.Prime 4561; norm_num1
    · decide +kernel) no166
theorem clear4561 : Cleared 4561 := clearNorm 4561 4561 (by norm_num1) (by decide) (by decide) [shape4561_0] (by decide +kernel)

private def shape4633_0 : Shape 4633 := badShape 4633 41 41589 312596 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private def shape4633_1 : Shape 4633 := badShape 4633 41 159876 271819 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem clear4633 : Cleared 4633 := clearNorm 4633 41 (by norm_num1) (by decide) (by decide) [shape4633_0,shape4633_1] (by decide +kernel)

private def shape4649_0 : Shape 4649 := primeShape curve167 (by
    constructor
    · change Nat.Prime 4649; norm_num1
    · decide +kernel) no167
theorem clear4649 : Cleared 4649 := clearNorm 4649 4649 (by norm_num1) (by decide) (by decide) [shape4649_0] (by decide +kernel)

private def shape4657_0 : Shape 4657 := primeShape curve168 (by
    constructor
    · change Nat.Prime 4657; norm_num1
    · decide +kernel) no168
theorem clear4657 : Cleared 4657 := clearNorm 4657 4657 (by norm_num1) (by decide) (by decide) [shape4657_0] (by decide +kernel)

private def shape4673_0 : Shape 4673 := primeShape curve169 (by
    constructor
    · change Nat.Prime 4673; norm_num1
    · decide +kernel) no169
theorem clear4673 : Cleared 4673 := clearNorm 4673 4673 (by norm_num1) (by decide) (by decide) [shape4673_0] (by decide +kernel)

private def shape4729_0 : Shape 4729 := primeShape curve170 (by
    constructor
    · change Nat.Prime 4729; norm_num1
    · decide +kernel) no170
theorem clear4729 : Cleared 4729 := clearNorm 4729 4729 (by norm_num1) (by decide) (by decide) [shape4729_0] (by decide +kernel)

private def shape4793_0 : Shape 4793 := primeShape curve171 (by
    constructor
    · change Nat.Prime 4793; norm_num1
    · decide +kernel) no171
theorem clear4793 : Cleared 4793 := clearNorm 4793 4793 (by norm_num1) (by decide) (by decide) [shape4793_0] (by decide +kernel)

private def shape4801_0 : Shape 4801 := primeShape curve172 (by
    constructor
    · change Nat.Prime 4801; norm_num1
    · decide +kernel) no172
theorem clear4801 : Cleared 4801 := clearNorm 4801 4801 (by norm_num1) (by decide) (by decide) [shape4801_0] (by decide +kernel)

private def shape4817_0 : Shape 4817 := primeShape curve173 (by
    constructor
    · change Nat.Prime 4817; norm_num1
    · decide +kernel) no173
theorem clear4817 : Cleared 4817 := clearNorm 4817 4817 (by norm_num1) (by decide) (by decide) [shape4817_0] (by decide +kernel)

private def shape4889_0 : Shape 4889 := primeShape curve174 (by
    constructor
    · change Nat.Prime 4889; norm_num1
    · decide +kernel) no174
theorem clear4889 : Cleared 4889 := clearNorm 4889 4889 (by norm_num1) (by decide) (by decide) [shape4889_0] (by decide +kernel)

private def shape4937_0 : Shape 4937 := primeShape curve175 (by
    constructor
    · change Nat.Prime 4937; norm_num1
    · decide +kernel) no175
theorem clear4937 : Cleared 4937 := clearNorm 4937 4937 (by norm_num1) (by decide) (by decide) [shape4937_0] (by decide +kernel)

private def shape4969_0 : Shape 4969 := primeShape curve176 (by
    constructor
    · change Nat.Prime 4969; norm_num1
    · decide +kernel) no176
theorem clear4969 : Cleared 4969 := clearNorm 4969 4969 (by norm_num1) (by decide) (by decide) [shape4969_0] (by decide +kernel)

private def shape4993_0 : Shape 4993 := primeShape curve177 (by
    constructor
    · change Nat.Prime 4993; norm_num1
    · decide +kernel) no177
theorem clear4993 : Cleared 4993 := clearNorm 4993 4993 (by norm_num1) (by decide) (by decide) [shape4993_0] (by decide +kernel)

private def shape5009_0 : Shape 5009 := primeShape curve178 (by
    constructor
    · change Nat.Prime 5009; norm_num1
    · decide +kernel) no178
theorem clear5009 : Cleared 5009 := clearNorm 5009 5009 (by norm_num1) (by decide) (by decide) [shape5009_0] (by decide +kernel)

private def shape5081_0 : Shape 5081 := primeShape curve179 (by
    constructor
    · change Nat.Prime 5081; norm_num1
    · decide +kernel) no179
theorem clear5081 : Cleared 5081 := clearNorm 5081 5081 (by norm_num1) (by decide) (by decide) [shape5081_0] (by decide +kernel)

private def shape5113_0 : Shape 5113 := primeShape curve180 (by
    constructor
    · change Nat.Prime 5113; norm_num1
    · decide +kernel) no180
theorem clear5113 : Cleared 5113 := clearNorm 5113 5113 (by norm_num1) (by decide) (by decide) [shape5113_0] (by decide +kernel)

private def shape5153_0 : Shape 5153 := primeShape curve181 (by
    constructor
    · change Nat.Prime 5153; norm_num1
    · decide +kernel) no181
theorem clear5153 : Cleared 5153 := clearNorm 5153 5153 (by norm_num1) (by decide) (by decide) [shape5153_0] (by decide +kernel)

private def shape5209_0 : Shape 5209 := primeShape curve182 (by
    constructor
    · change Nat.Prime 5209; norm_num1
    · decide +kernel) no182
theorem clear5209 : Cleared 5209 := clearNorm 5209 5209 (by norm_num1) (by decide) (by decide) [shape5209_0] (by decide +kernel)

private def shape5233_0 : Shape 5233 := primeShape curve183 (by
    constructor
    · change Nat.Prime 5233; norm_num1
    · decide +kernel) no183
theorem clear5233 : Cleared 5233 := clearNorm 5233 5233 (by norm_num1) (by decide) (by decide) [shape5233_0] (by decide +kernel)

private def shape5273_0 : Shape 5273 := primeShape curve184 (by
    constructor
    · change Nat.Prime 5273; norm_num1
    · decide +kernel) no184
theorem clear5273 : Cleared 5273 := clearNorm 5273 5273 (by norm_num1) (by decide) (by decide) [shape5273_0] (by decide +kernel)

private def shape5281_0 : Shape 5281 := primeShape curve185 (by
    constructor
    · change Nat.Prime 5281; norm_num1
    · decide +kernel) no185
theorem clear5281 : Cleared 5281 := clearNorm 5281 5281 (by norm_num1) (by decide) (by decide) [shape5281_0] (by decide +kernel)

private def shape5297_0 : Shape 5297 := primeShape curve186 (by
    constructor
    · change Nat.Prime 5297; norm_num1
    · decide +kernel) no186
theorem clear5297 : Cleared 5297 := clearNorm 5297 5297 (by norm_num1) (by decide) (by decide) [shape5297_0] (by decide +kernel)

private def shape5321_0 : Shape 5321 := doubleShape curve187 curve188 17 313 (by norm_num1) (by norm_num1)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) no187 no188
private def shape5321_1 : Shape 5321 := badShape 5321 17 382520 65819 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem clear5321 : Cleared 5321 := clearNorm 5321 17 (by norm_num1) (by decide) (by decide) [shape5321_0,shape5321_1] (by decide +kernel)

private def shape5393_0 : Shape 5393 := primeShape curve189 (by
    constructor
    · change Nat.Prime 5393; norm_num1
    · decide +kernel) no189
theorem clear5393 : Cleared 5393 := clearNorm 5393 5393 (by norm_num1) (by decide) (by decide) [shape5393_0] (by decide +kernel)

private def shape5417_0 : Shape 5417 := primeShape curve190 (by
    constructor
    · change Nat.Prime 5417; norm_num1
    · decide +kernel) no190
theorem clear5417 : Cleared 5417 := clearNorm 5417 5417 (by norm_num1) (by decide) (by decide) [shape5417_0] (by decide +kernel)

private def shape5441_0 : Shape 5441 := primeShape curve191 (by
    constructor
    · change Nat.Prime 5441; norm_num1
    · decide +kernel) no191
theorem clear5441 : Cleared 5441 := clearNorm 5441 5441 (by norm_num1) (by decide) (by decide) [shape5441_0] (by decide +kernel)

private def shape5449_0 : Shape 5449 := primeShape curve192 (by
    constructor
    · change Nat.Prime 5449; norm_num1
    · decide +kernel) no192
theorem clear5449 : Cleared 5449 := clearNorm 5449 5449 (by norm_num1) (by decide) (by decide) [shape5449_0] (by decide +kernel)

private def shape5521_0 : Shape 5521 := primeShape curve193 (by
    constructor
    · change Nat.Prime 5521; norm_num1
    · decide +kernel) no193
theorem clear5521 : Cleared 5521 := clearNorm 5521 5521 (by norm_num1) (by decide) (by decide) [shape5521_0] (by decide +kernel)

private def shape5569_0 : Shape 5569 := primeShape curve194 (by
    constructor
    · change Nat.Prime 5569; norm_num1
    · decide +kernel) no194
theorem clear5569 : Cleared 5569 := clearNorm 5569 5569 (by norm_num1) (by decide) (by decide) [shape5569_0] (by decide +kernel)

private def shape5617_0 : Shape 5617 := badShape 5617 41 349128 235223 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private def shape5617_1 : Shape 5617 := doubleShape curve195 curve196 41 137 (by norm_num1) (by norm_num1)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) no195 no196
theorem clear5617 : Cleared 5617 := clearNorm 5617 41 (by norm_num1) (by decide) (by decide) [shape5617_0,shape5617_1] (by decide +kernel)

private def shape5641_0 : Shape 5641 := primeShape curve197 (by
    constructor
    · change Nat.Prime 5641; norm_num1
    · decide +kernel) no197
theorem clear5641 : Cleared 5641 := clearNorm 5641 5641 (by norm_num1) (by decide) (by decide) [shape5641_0] (by decide +kernel)

private def shape5657_0 : Shape 5657 := primeShape curve198 (by
    constructor
    · change Nat.Prime 5657; norm_num1
    · decide +kernel) no198
theorem clear5657 : Cleared 5657 := clearNorm 5657 5657 (by norm_num1) (by decide) (by decide) [shape5657_0] (by decide +kernel)

private def shape5689_0 : Shape 5689 := primeShape curve199 (by
    constructor
    · change Nat.Prime 5689; norm_num1
    · decide +kernel) no199
theorem clear5689 : Cleared 5689 := clearNorm 5689 5689 (by norm_num1) (by decide) (by decide) [shape5689_0] (by decide +kernel)

private def shape5729_0 : Shape 5729 := badShape 5729 17 311740 301417 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private def shape5729_1 : Shape 5729 := doubleShape curve200 curve201 17 337 (by norm_num1) (by norm_num1)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) no200 no201
theorem clear5729 : Cleared 5729 := clearNorm 5729 17 (by norm_num1) (by decide) (by decide) [shape5729_0,shape5729_1] (by decide +kernel)

private def shape5737_0 : Shape 5737 := primeShape curve202 (by
    constructor
    · change Nat.Prime 5737; norm_num1
    · decide +kernel) no202
theorem clear5737 : Cleared 5737 := clearNorm 5737 5737 (by norm_num1) (by decide) (by decide) [shape5737_0] (by decide +kernel)

private def shape5801_0 : Shape 5801 := primeShape curve203 (by
    constructor
    · change Nat.Prime 5801; norm_num1
    · decide +kernel) no203
theorem clear5801 : Cleared 5801 := clearNorm 5801 5801 (by norm_num1) (by decide) (by decide) [shape5801_0] (by decide +kernel)

private def shape5849_0 : Shape 5849 := primeShape curve204 (by
    constructor
    · change Nat.Prime 5849; norm_num1
    · decide +kernel) no204
theorem clear5849 : Cleared 5849 := clearNorm 5849 5849 (by norm_num1) (by decide) (by decide) [shape5849_0] (by decide +kernel)

private def shape5857_0 : Shape 5857 := primeShape curve205 (by
    constructor
    · change Nat.Prime 5857; norm_num1
    · decide +kernel) no205
theorem clear5857 : Cleared 5857 := clearNorm 5857 5857 (by norm_num1) (by decide) (by decide) [shape5857_0] (by decide +kernel)

private def shape5881_0 : Shape 5881 := primeShape curve206 (by
    constructor
    · change Nat.Prime 5881; norm_num1
    · decide +kernel) no206
theorem clear5881 : Cleared 5881 := clearNorm 5881 5881 (by norm_num1) (by decide) (by decide) [shape5881_0] (by decide +kernel)

private def shape5897_0 : Shape 5897 := primeShape curve207 (by
    constructor
    · change Nat.Prime 5897; norm_num1
    · decide +kernel) no207
theorem clear5897 : Cleared 5897 := clearNorm 5897 5897 (by norm_num1) (by decide) (by decide) [shape5897_0] (by decide +kernel)

private def shape5953_0 : Shape 5953 := primeShape curve208 (by
    constructor
    · change Nat.Prime 5953; norm_num1
    · decide +kernel) no208
theorem clear5953 : Cleared 5953 := clearNorm 5953 5953 (by norm_num1) (by decide) (by decide) [shape5953_0] (by decide +kernel)

private def shape6001_0 : Shape 6001 := doubleShape curve209 curve210 17 353 (by norm_num1) (by norm_num1)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) no209 no210
private def shape6001_1 : Shape 6001 := doubleShape curve211 curve212 17 353 (by norm_num1) (by norm_num1)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) no211 no212
theorem clear6001 : Cleared 6001 := clearNorm 6001 17 (by norm_num1) (by decide) (by decide) [shape6001_0,shape6001_1] (by decide +kernel)

private def shape6073_0 : Shape 6073 := primeShape curve213 (by
    constructor
    · change Nat.Prime 6073; norm_num1
    · decide +kernel) no213
theorem clear6073 : Cleared 6073 := clearNorm 6073 6073 (by norm_num1) (by decide) (by decide) [shape6073_0] (by decide +kernel)

private def shape6089_0 : Shape 6089 := primeShape curve214 (by
    constructor
    · change Nat.Prime 6089; norm_num1
    · decide +kernel) no214
theorem clear6089 : Cleared 6089 := clearNorm 6089 6089 (by norm_num1) (by decide) (by decide) [shape6089_0] (by decide +kernel)

private def shape6113_0 : Shape 6113 := primeShape curve215 (by
    constructor
    · change Nat.Prime 6113; norm_num1
    · decide +kernel) no215
theorem clear6113 : Cleared 6113 := clearNorm 6113 6113 (by norm_num1) (by decide) (by decide) [shape6113_0] (by decide +kernel)

private def shape6121_0 : Shape 6121 := primeShape curve216 (by
    constructor
    · change Nat.Prime 6121; norm_num1
    · decide +kernel) no216
theorem clear6121 : Cleared 6121 := clearNorm 6121 6121 (by norm_num1) (by decide) (by decide) [shape6121_0] (by decide +kernel)

private def shape6217_0 : Shape 6217 := primeShape curve217 (by
    constructor
    · change Nat.Prime 6217; norm_num1
    · decide +kernel) no217
theorem clear6217 : Cleared 6217 := clearNorm 6217 6217 (by norm_num1) (by decide) (by decide) [shape6217_0] (by decide +kernel)

private def shape6257_0 : Shape 6257 := primeShape curve218 (by
    constructor
    · change Nat.Prime 6257; norm_num1
    · decide +kernel) no218
theorem clear6257 : Cleared 6257 := clearNorm 6257 6257 (by norm_num1) (by decide) (by decide) [shape6257_0] (by decide +kernel)

private def shape6329_0 : Shape 6329 := primeShape curve219 (by
    constructor
    · change Nat.Prime 6329; norm_num1
    · decide +kernel) no219
theorem clear6329 : Cleared 6329 := clearNorm 6329 6329 (by norm_num1) (by decide) (by decide) [shape6329_0] (by decide +kernel)

private def shape6337_0 : Shape 6337 := primeShape curve220 (by
    constructor
    · change Nat.Prime 6337; norm_num1
    · decide +kernel) no220
theorem clear6337 : Cleared 6337 := clearNorm 6337 6337 (by norm_num1) (by decide) (by decide) [shape6337_0] (by decide +kernel)

private def shape6353_0 : Shape 6353 := primeShape curve221 (by
    constructor
    · change Nat.Prime 6353; norm_num1
    · decide +kernel) no221
theorem clear6353 : Cleared 6353 := clearNorm 6353 6353 (by norm_num1) (by decide) (by decide) [shape6353_0] (by decide +kernel)

private def shape6361_0 : Shape 6361 := primeShape curve222 (by
    constructor
    · change Nat.Prime 6361; norm_num1
    · decide +kernel) no222
theorem clear6361 : Cleared 6361 := clearNorm 6361 6361 (by norm_num1) (by decide) (by decide) [shape6361_0] (by decide +kernel)

private def shape6449_0 : Shape 6449 := primeShape curve223 (by
    constructor
    · change Nat.Prime 6449; norm_num1
    · decide +kernel) no223
theorem clear6449 : Cleared 6449 := clearNorm 6449 6449 (by norm_num1) (by decide) (by decide) [shape6449_0] (by decide +kernel)

private def shape6473_0 : Shape 6473 := primeShape curve224 (by
    constructor
    · change Nat.Prime 6473; norm_num1
    · decide +kernel) no224
theorem clear6473 : Cleared 6473 := clearNorm 6473 6473 (by norm_num1) (by decide) (by decide) [shape6473_0] (by decide +kernel)

private def shape6481_0 : Shape 6481 := primeShape curve225 (by
    constructor
    · change Nat.Prime 6481; norm_num1
    · decide +kernel) no225
theorem clear6481 : Cleared 6481 := clearNorm 6481 6481 (by norm_num1) (by decide) (by decide) [shape6481_0] (by decide +kernel)

private def shape6521_0 : Shape 6521 := primeShape curve226 (by
    constructor
    · change Nat.Prime 6521; norm_num1
    · decide +kernel) no226
theorem clear6521 : Cleared 6521 := clearNorm 6521 6521 (by norm_num1) (by decide) (by decide) [shape6521_0] (by decide +kernel)

private def shape6529_0 : Shape 6529 := primeShape curve227 (by
    constructor
    · change Nat.Prime 6529; norm_num1
    · decide +kernel) no227
theorem clear6529 : Cleared 6529 := clearNorm 6529 6529 (by norm_num1) (by decide) (by decide) [shape6529_0] (by decide +kernel)

private def shape6553_0 : Shape 6553 := primeShape curve228 (by
    constructor
    · change Nat.Prime 6553; norm_num1
    · decide +kernel) no228
theorem clear6553 : Cleared 6553 := clearNorm 6553 6553 (by norm_num1) (by decide) (by decide) [shape6553_0] (by decide +kernel)

private def shape6569_0 : Shape 6569 := primeShape curve229 (by
    constructor
    · change Nat.Prime 6569; norm_num1
    · decide +kernel) no229
theorem clear6569 : Cleared 6569 := clearNorm 6569 6569 (by norm_num1) (by decide) (by decide) [shape6569_0] (by decide +kernel)

private def shape6673_0 : Shape 6673 := primeShape curve230 (by
    constructor
    · change Nat.Prime 6673; norm_num1
    · decide +kernel) no230
theorem clear6673 : Cleared 6673 := clearNorm 6673 6673 (by norm_num1) (by decide) (by decide) [shape6673_0] (by decide +kernel)

private def shape6689_0 : Shape 6689 := primeShape curve231 (by
    constructor
    · change Nat.Prime 6689; norm_num1
    · decide +kernel) no231
theorem clear6689 : Cleared 6689 := clearNorm 6689 6689 (by norm_num1) (by decide) (by decide) [shape6689_0] (by decide +kernel)

private def shape6737_0 : Shape 6737 := primeShape curve232 (by
    constructor
    · change Nat.Prime 6737; norm_num1
    · decide +kernel) no232
theorem clear6737 : Cleared 6737 := clearNorm 6737 6737 (by norm_num1) (by decide) (by decide) [shape6737_0] (by decide +kernel)

private def shape6761_0 : Shape 6761 := primeShape curve233 (by
    constructor
    · change Nat.Prime 6761; norm_num1
    · decide +kernel) no233
theorem clear6761 : Cleared 6761 := clearNorm 6761 6761 (by norm_num1) (by decide) (by decide) [shape6761_0] (by decide +kernel)

private def shape6793_0 : Shape 6793 := primeShape curve234 (by
    constructor
    · change Nat.Prime 6793; norm_num1
    · decide +kernel) no234
theorem clear6793 : Cleared 6793 := clearNorm 6793 6793 (by norm_num1) (by decide) (by decide) [shape6793_0] (by decide +kernel)

private def shape6817_0 : Shape 6817 := doubleShape curve235 curve236 17 401 (by norm_num1) (by norm_num1)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) no235 no236
private def shape6817_1 : Shape 6817 := badShape 6817 17 435528 356527 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem clear6817 : Cleared 6817 := clearNorm 6817 17 (by norm_num1) (by decide) (by decide) [shape6817_0,shape6817_1] (by decide +kernel)

private def shape6833_0 : Shape 6833 := primeShape curve237 (by
    constructor
    · change Nat.Prime 6833; norm_num1
    · decide +kernel) no237
theorem clear6833 : Cleared 6833 := clearNorm 6833 6833 (by norm_num1) (by decide) (by decide) [shape6833_0] (by decide +kernel)

private def shape6841_0 : Shape 6841 := primeShape curve238 (by
    constructor
    · change Nat.Prime 6841; norm_num1
    · decide +kernel) no238
theorem clear6841 : Cleared 6841 := clearNorm 6841 6841 (by norm_num1) (by decide) (by decide) [shape6841_0] (by decide +kernel)

private def shape6857_0 : Shape 6857 := primeShape curve239 (by
    constructor
    · change Nat.Prime 6857; norm_num1
    · decide +kernel) no239
theorem clear6857 : Cleared 6857 := clearNorm 6857 6857 (by norm_num1) (by decide) (by decide) [shape6857_0] (by decide +kernel)

private def shape6953_0 : Shape 6953 := doubleShape curve240 curve241 17 409 (by norm_num1) (by norm_num1)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) no240 no241
private def shape6953_1 : Shape 6953 := doubleShape curve242 curve243 17 409 (by norm_num1) (by norm_num1)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) no242 no243
theorem clear6953 : Cleared 6953 := clearNorm 6953 17 (by norm_num1) (by decide) (by decide) [shape6953_0,shape6953_1] (by decide +kernel)

private def shape6961_0 : Shape 6961 := primeShape curve244 (by
    constructor
    · change Nat.Prime 6961; norm_num1
    · decide +kernel) no244
theorem clear6961 : Cleared 6961 := clearNorm 6961 6961 (by norm_num1) (by decide) (by decide) [shape6961_0] (by decide +kernel)

private def shape6977_0 : Shape 6977 := primeShape curve245 (by
    constructor
    · change Nat.Prime 6977; norm_num1
    · decide +kernel) no245
theorem clear6977 : Cleared 6977 := clearNorm 6977 6977 (by norm_num1) (by decide) (by decide) [shape6977_0] (by decide +kernel)

private def shape7001_0 : Shape 7001 := primeShape curve246 (by
    constructor
    · change Nat.Prime 7001; norm_num1
    · decide +kernel) no246
theorem clear7001 : Cleared 7001 := clearNorm 7001 7001 (by norm_num1) (by decide) (by decide) [shape7001_0] (by decide +kernel)

private def shape7057_0 : Shape 7057 := primeShape curve247 (by
    constructor
    · change Nat.Prime 7057; norm_num1
    · decide +kernel) no247
theorem clear7057 : Cleared 7057 := clearNorm 7057 7057 (by norm_num1) (by decide) (by decide) [shape7057_0] (by decide +kernel)

private def shape7081_0 : Shape 7081 := badShape 7081 73 105715 586404 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private def shape7081_1 : Shape 7081 := badShape 7081 73 431821 410580 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem clear7081 : Cleared 7081 := clearNorm 7081 73 (by norm_num1) (by decide) (by decide) [shape7081_0,shape7081_1] (by decide +kernel)

private def shape7121_0 : Shape 7121 := primeShape curve248 (by
    constructor
    · change Nat.Prime 7121; norm_num1
    · decide +kernel) no248
theorem clear7121 : Cleared 7121 := clearNorm 7121 7121 (by norm_num1) (by decide) (by decide) [shape7121_0] (by decide +kernel)

private def shape7129_0 : Shape 7129 := primeShape curve249 (by
    constructor
    · change Nat.Prime 7129; norm_num1
    · decide +kernel) no249
theorem clear7129 : Cleared 7129 := clearNorm 7129 7129 (by norm_num1) (by decide) (by decide) [shape7129_0] (by decide +kernel)

private def shape7177_0 : Shape 7177 := primeShape curve250 (by
    constructor
    · change Nat.Prime 7177; norm_num1
    · decide +kernel) no250
theorem clear7177 : Cleared 7177 := clearNorm 7177 7177 (by norm_num1) (by decide) (by decide) [shape7177_0] (by decide +kernel)

private def shape7193_0 : Shape 7193 := primeShape curve251 (by
    constructor
    · change Nat.Prime 7193; norm_num1
    · decide +kernel) no251
theorem clear7193 : Cleared 7193 := clearNorm 7193 7193 (by norm_num1) (by decide) (by decide) [shape7193_0] (by decide +kernel)

private def shape7297_0 : Shape 7297 := primeShape curve252 (by
    constructor
    · change Nat.Prime 7297; norm_num1
    · decide +kernel) no252
theorem clear7297 : Cleared 7297 := clearNorm 7297 7297 (by norm_num1) (by decide) (by decide) [shape7297_0] (by decide +kernel)

private def shape7321_0 : Shape 7321 := primeShape curve253 (by
    constructor
    · change Nat.Prime 7321; norm_num1
    · decide +kernel) no253
theorem clear7321 : Cleared 7321 := clearNorm 7321 7321 (by norm_num1) (by decide) (by decide) [shape7321_0] (by decide +kernel)

private def shape7361_0 : Shape 7361 := badShape 7361 17 565409 281360 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private def shape7361_1 : Shape 7361 := badShape 7361 17 534184 336895 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem clear7361 : Cleared 7361 := clearNorm 7361 17 (by norm_num1) (by decide) (by decide) [shape7361_0,shape7361_1] (by decide +kernel)

private def shape7369_0 : Shape 7369 := primeShape curve254 (by
    constructor
    · change Nat.Prime 7369; norm_num1
    · decide +kernel) no254
theorem clear7369 : Cleared 7369 := clearNorm 7369 7369 (by norm_num1) (by decide) (by decide) [shape7369_0] (by decide +kernel)

private def shape7393_0 : Shape 7393 := primeShape curve255 (by
    constructor
    · change Nat.Prime 7393; norm_num1
    · decide +kernel) no255
theorem clear7393 : Cleared 7393 := clearNorm 7393 7393 (by norm_num1) (by decide) (by decide) [shape7393_0] (by decide +kernel)

private def shape7417_0 : Shape 7417 := primeShape curve256 (by
    constructor
    · change Nat.Prime 7417; norm_num1
    · decide +kernel) no256
theorem clear7417 : Cleared 7417 := clearNorm 7417 7417 (by norm_num1) (by decide) (by decide) [shape7417_0] (by decide +kernel)

private def shape7433_0 : Shape 7433 := primeShape curve257 (by
    constructor
    · change Nat.Prime 7433; norm_num1
    · decide +kernel) no257
theorem clear7433 : Cleared 7433 := clearNorm 7433 7433 (by norm_num1) (by decide) (by decide) [shape7433_0] (by decide +kernel)

private def shape7457_0 : Shape 7457 := primeShape curve258 (by
    constructor
    · change Nat.Prime 7457; norm_num1
    · decide +kernel) no258
theorem clear7457 : Cleared 7457 := clearNorm 7457 7457 (by norm_num1) (by decide) (by decide) [shape7457_0] (by decide +kernel)

private def shape7481_0 : Shape 7481 := primeShape curve259 (by
    constructor
    · change Nat.Prime 7481; norm_num1
    · decide +kernel) no259
theorem clear7481 : Cleared 7481 := clearNorm 7481 7481 (by norm_num1) (by decide) (by decide) [shape7481_0] (by decide +kernel)

private def shape7489_0 : Shape 7489 := primeShape curve260 (by
    constructor
    · change Nat.Prime 7489; norm_num1
    · decide +kernel) no260
theorem clear7489 : Cleared 7489 := clearNorm 7489 7489 (by norm_num1) (by decide) (by decide) [shape7489_0] (by decide +kernel)

private def shape7529_0 : Shape 7529 := primeShape curve261 (by
    constructor
    · change Nat.Prime 7529; norm_num1
    · decide +kernel) no261
theorem clear7529 : Cleared 7529 := clearNorm 7529 7529 (by norm_num1) (by decide) (by decide) [shape7529_0] (by decide +kernel)

private def shape7537_0 : Shape 7537 := primeShape curve262 (by
    constructor
    · change Nat.Prime 7537; norm_num1
    · decide +kernel) no262
theorem clear7537 : Cleared 7537 := clearNorm 7537 7537 (by norm_num1) (by decide) (by decide) [shape7537_0] (by decide +kernel)

private def shape7561_0 : Shape 7561 := primeShape curve263 (by
    constructor
    · change Nat.Prime 7561; norm_num1
    · decide +kernel) no263
theorem clear7561 : Cleared 7561 := clearNorm 7561 7561 (by norm_num1) (by decide) (by decide) [shape7561_0] (by decide +kernel)

private def shape7577_0 : Shape 7577 := primeShape curve264 (by
    constructor
    · change Nat.Prime 7577; norm_num1
    · decide +kernel) no264
theorem clear7577 : Cleared 7577 := clearNorm 7577 7577 (by norm_num1) (by decide) (by decide) [shape7577_0] (by decide +kernel)

private def shape7633_0 : Shape 7633 := doubleShape curve265 curve266 17 449 (by norm_num1) (by norm_num1)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) no265 no266
private def shape7633_1 : Shape 7633 := badShape 7633 17 656784 115559 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem clear7633 : Cleared 7633 := clearNorm 7633 17 (by norm_num1) (by decide) (by decide) [shape7633_0,shape7633_1] (by decide +kernel)

private def shape7649_0 : Shape 7649 := primeShape curve267 (by
    constructor
    · change Nat.Prime 7649; norm_num1
    · decide +kernel) no267
theorem clear7649 : Cleared 7649 := clearNorm 7649 7649 (by norm_num1) (by decide) (by decide) [shape7649_0] (by decide +kernel)

private def shape7673_0 : Shape 7673 := primeShape curve268 (by
    constructor
    · change Nat.Prime 7673; norm_num1
    · decide +kernel) no268
theorem clear7673 : Cleared 7673 := clearNorm 7673 7673 (by norm_num1) (by decide) (by decide) [shape7673_0] (by decide +kernel)

private def shape7681_0 : Shape 7681 := primeShape curve269 (by
    constructor
    · change Nat.Prime 7681; norm_num1
    · decide +kernel) no269
theorem clear7681 : Cleared 7681 := clearNorm 7681 7681 (by norm_num1) (by decide) (by decide) [shape7681_0] (by decide +kernel)

private def shape7753_0 : Shape 7753 := primeShape curve270 (by
    constructor
    · change Nat.Prime 7753; norm_num1
    · decide +kernel) no270
theorem clear7753 : Cleared 7753 := clearNorm 7753 7753 (by norm_num1) (by decide) (by decide) [shape7753_0] (by decide +kernel)

private def shape7769_0 : Shape 7769 := badShape 7769 17 116035 674872 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private def shape7769_1 : Shape 7769 := badShape 7769 17 659747 183440 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem clear7769 : Cleared 7769 := clearNorm 7769 17 (by norm_num1) (by decide) (by decide) [shape7769_0,shape7769_1] (by decide +kernel)

private def shape7793_0 : Shape 7793 := primeShape curve271 (by
    constructor
    · change Nat.Prime 7793; norm_num1
    · decide +kernel) no271
theorem clear7793 : Cleared 7793 := clearNorm 7793 7793 (by norm_num1) (by decide) (by decide) [shape7793_0] (by decide +kernel)

private def shape7817_0 : Shape 7817 := primeShape curve272 (by
    constructor
    · change Nat.Prime 7817; norm_num1
    · decide +kernel) no272
theorem clear7817 : Cleared 7817 := clearNorm 7817 7817 (by norm_num1) (by decide) (by decide) [shape7817_0] (by decide +kernel)

private def shape7841_0 : Shape 7841 := primeShape curve273 (by
    constructor
    · change Nat.Prime 7841; norm_num1
    · decide +kernel) no273
theorem clear7841 : Cleared 7841 := clearNorm 7841 7841 (by norm_num1) (by decide) (by decide) [shape7841_0] (by decide +kernel)

private def shape7873_0 : Shape 7873 := primeShape curve274 (by
    constructor
    · change Nat.Prime 7873; norm_num1
    · decide +kernel) no274
theorem clear7873 : Cleared 7873 := clearNorm 7873 7873 (by norm_num1) (by decide) (by decide) [shape7873_0] (by decide +kernel)

private def shape7913_0 : Shape 7913 := badShape 7913 41 299819 636856 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private def shape7913_1 : Shape 7913 := doubleShape curve275 curve276 41 193 (by norm_num1) (by norm_num1)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) no275 no276
theorem clear7913 : Cleared 7913 := clearNorm 7913 41 (by norm_num1) (by decide) (by decide) [shape7913_0,shape7913_1] (by decide +kernel)

private def shape7937_0 : Shape 7937 := primeShape curve277 (by
    constructor
    · change Nat.Prime 7937; norm_num1
    · decide +kernel) no277
theorem clear7937 : Cleared 7937 := clearNorm 7937 7937 (by norm_num1) (by decide) (by decide) [shape7937_0] (by decide +kernel)

private def shape7993_0 : Shape 7993 := primeShape curve278 (by
    constructor
    · change Nat.Prime 7993; norm_num1
    · decide +kernel) no278
theorem clear7993 : Cleared 7993 := clearNorm 7993 7993 (by norm_num1) (by decide) (by decide) [shape7993_0] (by decide +kernel)

private def shape8009_0 : Shape 8009 := primeShape curve279 (by
    constructor
    · change Nat.Prime 8009; norm_num1
    · decide +kernel) no279
theorem clear8009 : Cleared 8009 := clearNorm 8009 8009 (by norm_num1) (by decide) (by decide) [shape8009_0] (by decide +kernel)

private def shape8017_0 : Shape 8017 := primeShape curve280 (by
    constructor
    · change Nat.Prime 8017; norm_num1
    · decide +kernel) no280
theorem clear8017 : Cleared 8017 := clearNorm 8017 8017 (by norm_num1) (by decide) (by decide) [shape8017_0] (by decide +kernel)

private def shape8081_0 : Shape 8081 := primeShape curve281 (by
    constructor
    · change Nat.Prime 8081; norm_num1
    · decide +kernel) no281
theorem clear8081 : Cleared 8081 := clearNorm 8081 8081 (by norm_num1) (by decide) (by decide) [shape8081_0] (by decide +kernel)

private def shape8089_0 : Shape 8089 := primeShape curve282 (by
    constructor
    · change Nat.Prime 8089; norm_num1
    · decide +kernel) no282
theorem clear8089 : Cleared 8089 := clearNorm 8089 8089 (by norm_num1) (by decide) (by decide) [shape8089_0] (by decide +kernel)

private def shape8161_0 : Shape 8161 := primeShape curve283 (by
    constructor
    · change Nat.Prime 8161; norm_num1
    · decide +kernel) no283
theorem clear8161 : Cleared 8161 := clearNorm 8161 8161 (by norm_num1) (by decide) (by decide) [shape8161_0] (by decide +kernel)

private def shape8209_0 : Shape 8209 := primeShape curve284 (by
    constructor
    · change Nat.Prime 8209; norm_num1
    · decide +kernel) no284
theorem clear8209 : Cleared 8209 := clearNorm 8209 8209 (by norm_num1) (by decide) (by decide) [shape8209_0] (by decide +kernel)

private def shape8233_0 : Shape 8233 := primeShape curve285 (by
    constructor
    · change Nat.Prime 8233; norm_num1
    · decide +kernel) no285
theorem clear8233 : Cleared 8233 := clearNorm 8233 8233 (by norm_num1) (by decide) (by decide) [shape8233_0] (by decide +kernel)

private def shape8249_0 : Shape 8249 := doubleShape curve286 curve287 73 113 (by norm_num1) (by norm_num1)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) no286 no287
private def shape8249_1 : Shape 8249 := badShape 8249 73 746093 68240 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem clear8249 : Cleared 8249 := clearNorm 8249 73 (by norm_num1) (by decide) (by decide) [shape8249_0,shape8249_1] (by decide +kernel)

private def shape8273_0 : Shape 8273 := primeShape curve288 (by
    constructor
    · change Nat.Prime 8273; norm_num1
    · decide +kernel) no288
theorem clear8273 : Cleared 8273 := clearNorm 8273 8273 (by norm_num1) (by decide) (by decide) [shape8273_0] (by decide +kernel)

private def shape8297_0 : Shape 8297 := primeShape curve289 (by
    constructor
    · change Nat.Prime 8297; norm_num1
    · decide +kernel) no289
theorem clear8297 : Cleared 8297 := clearNorm 8297 8297 (by norm_num1) (by decide) (by decide) [shape8297_0] (by decide +kernel)

private def shape8329_0 : Shape 8329 := primeShape curve290 (by
    constructor
    · change Nat.Prime 8329; norm_num1
    · decide +kernel) no290
theorem clear8329 : Cleared 8329 := clearNorm 8329 8329 (by norm_num1) (by decide) (by decide) [shape8329_0] (by decide +kernel)

private def shape8353_0 : Shape 8353 := primeShape curve291 (by
    constructor
    · change Nat.Prime 8353; norm_num1
    · decide +kernel) no291
theorem clear8353 : Cleared 8353 := clearNorm 8353 8353 (by norm_num1) (by decide) (by decide) [shape8353_0] (by decide +kernel)

private def shape8369_0 : Shape 8369 := primeShape curve292 (by
    constructor
    · change Nat.Prime 8369; norm_num1
    · decide +kernel) no292
theorem clear8369 : Cleared 8369 := clearNorm 8369 8369 (by norm_num1) (by decide) (by decide) [shape8369_0] (by decide +kernel)

private def shape8377_0 : Shape 8377 := primeShape curve293 (by
    constructor
    · change Nat.Prime 8377; norm_num1
    · decide +kernel) no293
theorem clear8377 : Cleared 8377 := clearNorm 8377 8377 (by norm_num1) (by decide) (by decide) [shape8377_0] (by decide +kernel)

private def shape8513_0 : Shape 8513 := primeShape curve294 (by
    constructor
    · change Nat.Prime 8513; norm_num1
    · decide +kernel) no294
theorem clear8513 : Cleared 8513 := clearNorm 8513 8513 (by norm_num1) (by decide) (by decide) [shape8513_0] (by decide +kernel)

private def shape8521_0 : Shape 8521 := primeShape curve295 (by
    constructor
    · change Nat.Prime 8521; norm_num1
    · decide +kernel) no295
theorem clear8521 : Cleared 8521 := clearNorm 8521 8521 (by norm_num1) (by decide) (by decide) [shape8521_0] (by decide +kernel)

private def shape8537_0 : Shape 8537 := primeShape curve296 (by
    constructor
    · change Nat.Prime 8537; norm_num1
    · decide +kernel) no296
theorem clear8537 : Cleared 8537 := clearNorm 8537 8537 (by norm_num1) (by decide) (by decide) [shape8537_0] (by decide +kernel)

private def shape8609_0 : Shape 8609 := primeShape curve297 (by
    constructor
    · change Nat.Prime 8609; norm_num1
    · decide +kernel) no297
theorem clear8609 : Cleared 8609 := clearNorm 8609 8609 (by norm_num1) (by decide) (by decide) [shape8609_0] (by decide +kernel)

private def shape8633_0 : Shape 8633 := badShape 8633 89 327899 732044 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private def shape8633_1 : Shape 8633 := badShape 8633 89 784316 168091 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem clear8633 : Cleared 8633 := clearNorm 8633 89 (by norm_num1) (by decide) (by decide) [shape8633_0,shape8633_1] (by decide +kernel)

private def shape8641_0 : Shape 8641 := primeShape curve298 (by
    constructor
    · change Nat.Prime 8641; norm_num1
    · decide +kernel) no298
theorem clear8641 : Cleared 8641 := clearNorm 8641 8641 (by norm_num1) (by decide) (by decide) [shape8641_0] (by decide +kernel)

private def shape8681_0 : Shape 8681 := primeShape curve299 (by
    constructor
    · change Nat.Prime 8681; norm_num1
    · decide +kernel) no299
theorem clear8681 : Cleared 8681 := clearNorm 8681 8681 (by norm_num1) (by decide) (by decide) [shape8681_0] (by decide +kernel)

private def shape8689_0 : Shape 8689 := primeShape curve300 (by
    constructor
    · change Nat.Prime 8689; norm_num1
    · decide +kernel) no300
theorem clear8689 : Cleared 8689 := clearNorm 8689 8689 (by norm_num1) (by decide) (by decide) [shape8689_0] (by decide +kernel)

private def shape8713_0 : Shape 8713 := primeShape curve301 (by
    constructor
    · change Nat.Prime 8713; norm_num1
    · decide +kernel) no301
theorem clear8713 : Cleared 8713 := clearNorm 8713 8713 (by norm_num1) (by decide) (by decide) [shape8713_0] (by decide +kernel)

private def shape8737_0 : Shape 8737 := primeShape curve302 (by
    constructor
    · change Nat.Prime 8737; norm_num1
    · decide +kernel) no302
theorem clear8737 : Cleared 8737 := clearNorm 8737 8737 (by norm_num1) (by decide) (by decide) [shape8737_0] (by decide +kernel)

private def shape8753_0 : Shape 8753 := primeShape curve303 (by
    constructor
    · change Nat.Prime 8753; norm_num1
    · decide +kernel) no303
theorem clear8753 : Cleared 8753 := clearNorm 8753 8753 (by norm_num1) (by decide) (by decide) [shape8753_0] (by decide +kernel)

private def shape8761_0 : Shape 8761 := primeShape curve304 (by
    constructor
    · change Nat.Prime 8761; norm_num1
    · decide +kernel) no304
theorem clear8761 : Cleared 8761 := clearNorm 8761 8761 (by norm_num1) (by decide) (by decide) [shape8761_0] (by decide +kernel)

private def shape8849_0 : Shape 8849 := primeShape curve305 (by
    constructor
    · change Nat.Prime 8849; norm_num1
    · decide +kernel) no305
theorem clear8849 : Cleared 8849 := clearNorm 8849 8849 (by norm_num1) (by decide) (by decide) [shape8849_0] (by decide +kernel)

private def shape8857_0 : Shape 8857 := badShape 8857 17 582408 596323 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private def shape8857_1 : Shape 8857 := doubleShape curve306 curve307 17 521 (by norm_num1) (by norm_num1)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) no306 no307
theorem clear8857 : Cleared 8857 := clearNorm 8857 17 (by norm_num1) (by decide) (by decide) [shape8857_0,shape8857_1] (by decide +kernel)

private def shape8929_0 : Shape 8929 := primeShape curve308 (by
    constructor
    · change Nat.Prime 8929; norm_num1
    · decide +kernel) no308
theorem clear8929 : Cleared 8929 := clearNorm 8929 8929 (by norm_num1) (by decide) (by decide) [shape8929_0] (by decide +kernel)

private def shape8969_0 : Shape 8969 := primeShape curve309 (by
    constructor
    · change Nat.Prime 8969; norm_num1
    · decide +kernel) no309
theorem clear8969 : Cleared 8969 := clearNorm 8969 8969 (by norm_num1) (by decide) (by decide) [shape8969_0] (by decide +kernel)

private def shape9001_0 : Shape 9001 := primeShape curve310 (by
    constructor
    · change Nat.Prime 9001; norm_num1
    · decide +kernel) no310
theorem clear9001 : Cleared 9001 := clearNorm 9001 9001 (by norm_num1) (by decide) (by decide) [shape9001_0] (by decide +kernel)

private def shape9041_0 : Shape 9041 := primeShape curve311 (by
    constructor
    · change Nat.Prime 9041; norm_num1
    · decide +kernel) no311
theorem clear9041 : Cleared 9041 := clearNorm 9041 9041 (by norm_num1) (by decide) (by decide) [shape9041_0] (by decide +kernel)

private def shape9049_0 : Shape 9049 := primeShape curve312 (by
    constructor
    · change Nat.Prime 9049; norm_num1
    · decide +kernel) no312
theorem clear9049 : Cleared 9049 := clearNorm 9049 9049 (by norm_num1) (by decide) (by decide) [shape9049_0] (by decide +kernel)

private def shape9137_0 : Shape 9137 := primeShape curve313 (by
    constructor
    · change Nat.Prime 9137; norm_num1
    · decide +kernel) no313
theorem clear9137 : Cleared 9137 := clearNorm 9137 9137 (by norm_num1) (by decide) (by decide) [shape9137_0] (by decide +kernel)

private def shape9161_0 : Shape 9161 := primeShape curve314 (by
    constructor
    · change Nat.Prime 9161; norm_num1
    · decide +kernel) no314
theorem clear9161 : Cleared 9161 := clearNorm 9161 9161 (by norm_num1) (by decide) (by decide) [shape9161_0] (by decide +kernel)

private def shape9209_0 : Shape 9209 := primeShape curve315 (by
    constructor
    · change Nat.Prime 9209; norm_num1
    · decide +kernel) no315
theorem clear9209 : Cleared 9209 := clearNorm 9209 9209 (by norm_num1) (by decide) (by decide) [shape9209_0] (by decide +kernel)

private def shape9241_0 : Shape 9241 := primeShape curve316 (by
    constructor
    · change Nat.Prime 9241; norm_num1
    · decide +kernel) no316
theorem clear9241 : Cleared 9241 := clearNorm 9241 9241 (by norm_num1) (by decide) (by decide) [shape9241_0] (by decide +kernel)

private def shape9257_0 : Shape 9257 := primeShape curve317 (by
    constructor
    · change Nat.Prime 9257; norm_num1
    · decide +kernel) no317
theorem clear9257 : Cleared 9257 := clearNorm 9257 9257 (by norm_num1) (by decide) (by decide) [shape9257_0] (by decide +kernel)

private def shape9281_0 : Shape 9281 := primeShape curve318 (by
    constructor
    · change Nat.Prime 9281; norm_num1
    · decide +kernel) no318
theorem clear9281 : Cleared 9281 := clearNorm 9281 9281 (by norm_num1) (by decide) (by decide) [shape9281_0] (by decide +kernel)

private def shape9337_0 : Shape 9337 := primeShape curve319 (by
    constructor
    · change Nat.Prime 9337; norm_num1
    · decide +kernel) no319
theorem clear9337 : Cleared 9337 := clearNorm 9337 9337 (by norm_num1) (by decide) (by decide) [shape9337_0] (by decide +kernel)

private def shape9377_0 : Shape 9377 := primeShape curve320 (by
    constructor
    · change Nat.Prime 9377; norm_num1
    · decide +kernel) no320
theorem clear9377 : Cleared 9377 := clearNorm 9377 9377 (by norm_num1) (by decide) (by decide) [shape9377_0] (by decide +kernel)

private def shape9433_0 : Shape 9433 := primeShape curve321 (by
    constructor
    · change Nat.Prime 9433; norm_num1
    · decide +kernel) no321
theorem clear9433 : Cleared 9433 := clearNorm 9433 9433 (by norm_num1) (by decide) (by decide) [shape9433_0] (by decide +kernel)

private def shape9473_0 : Shape 9473 := primeShape curve322 (by
    constructor
    · change Nat.Prime 9473; norm_num1
    · decide +kernel) no322
theorem clear9473 : Cleared 9473 := clearNorm 9473 9473 (by norm_num1) (by decide) (by decide) [shape9473_0] (by decide +kernel)

private def shape9497_0 : Shape 9497 := primeShape curve323 (by
    constructor
    · change Nat.Prime 9497; norm_num1
    · decide +kernel) no323
theorem clear9497 : Cleared 9497 := clearNorm 9497 9497 (by norm_num1) (by decide) (by decide) [shape9497_0] (by decide +kernel)

private def shape9521_0 : Shape 9521 := primeShape curve324 (by
    constructor
    · change Nat.Prime 9521; norm_num1
    · decide +kernel) no324
theorem clear9521 : Cleared 9521 := clearNorm 9521 9521 (by norm_num1) (by decide) (by decide) [shape9521_0] (by decide +kernel)

private def shape9553_0 : Shape 9553 := badShape 9553 41 336996 870769 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private def shape9553_1 : Shape 9553 := doubleShape curve325 curve326 41 233 (by norm_num1) (by norm_num1)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) no325 no326
theorem clear9553 : Cleared 9553 := clearNorm 9553 41 (by norm_num1) (by decide) (by decide) [shape9553_0,shape9553_1] (by decide +kernel)

private def shape9601_0 : Shape 9601 := primeShape curve327 (by
    constructor
    · change Nat.Prime 9601; norm_num1
    · decide +kernel) no327
theorem clear9601 : Cleared 9601 := clearNorm 9601 9601 (by norm_num1) (by decide) (by decide) [shape9601_0] (by decide +kernel)

private def shape9649_0 : Shape 9649 := primeShape curve328 (by
    constructor
    · change Nat.Prime 9649; norm_num1
    · decide +kernel) no328
theorem clear9649 : Cleared 9649 := clearNorm 9649 9649 (by norm_num1) (by decide) (by decide) [shape9649_0] (by decide +kernel)

private def shape9673_0 : Shape 9673 := doubleShape curve329 curve330 17 569 (by norm_num1) (by norm_num1)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) no329 no330
private def shape9673_1 : Shape 9673 := doubleShape curve331 curve332 17 569 (by norm_num1) (by norm_num1)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) no331 no332
theorem clear9673 : Cleared 9673 := clearNorm 9673 17 (by norm_num1) (by decide) (by decide) [shape9673_0,shape9673_1] (by decide +kernel)

private def shape9689_0 : Shape 9689 := primeShape curve333 (by
    constructor
    · change Nat.Prime 9689; norm_num1
    · decide +kernel) no333
theorem clear9689 : Cleared 9689 := clearNorm 9689 9689 (by norm_num1) (by decide) (by decide) [shape9689_0] (by decide +kernel)

private def shape9697_0 : Shape 9697 := primeShape curve334 (by
    constructor
    · change Nat.Prime 9697; norm_num1
    · decide +kernel) no334
theorem clear9697 : Cleared 9697 := clearNorm 9697 9697 (by norm_num1) (by decide) (by decide) [shape9697_0] (by decide +kernel)

private def shape9721_0 : Shape 9721 := primeShape curve335 (by
    constructor
    · change Nat.Prime 9721; norm_num1
    · decide +kernel) no335
theorem clear9721 : Cleared 9721 := clearNorm 9721 9721 (by norm_num1) (by decide) (by decide) [shape9721_0] (by decide +kernel)

private def shape9769_0 : Shape 9769 := primeShape curve336 (by
    constructor
    · change Nat.Prime 9769; norm_num1
    · decide +kernel) no336
theorem clear9769 : Cleared 9769 := clearNorm 9769 9769 (by norm_num1) (by decide) (by decide) [shape9769_0] (by decide +kernel)

private def shape9809_0 : Shape 9809 := badShape 9809 17 556540 796273 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private def shape9809_1 : Shape 9809 := badShape 9809 17 736148 633935 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem clear9809 : Cleared 9809 := clearNorm 9809 17 (by norm_num1) (by decide) (by decide) [shape9809_0,shape9809_1] (by decide +kernel)

private def shape9817_0 : Shape 9817 := primeShape curve337 (by
    constructor
    · change Nat.Prime 9817; norm_num1
    · decide +kernel) no337
theorem clear9817 : Cleared 9817 := clearNorm 9817 9817 (by norm_num1) (by decide) (by decide) [shape9817_0] (by decide +kernel)

private def shape9833_0 : Shape 9833 := primeShape curve338 (by
    constructor
    · change Nat.Prime 9833; norm_num1
    · decide +kernel) no338
theorem clear9833 : Cleared 9833 := clearNorm 9833 9833 (by norm_num1) (by decide) (by decide) [shape9833_0] (by decide +kernel)

private def shape9857_0 : Shape 9857 := primeShape curve339 (by
    constructor
    · change Nat.Prime 9857; norm_num1
    · decide +kernel) no339
theorem clear9857 : Cleared 9857 := clearNorm 9857 9857 (by norm_num1) (by decide) (by decide) [shape9857_0] (by decide +kernel)

private def shape9929_0 : Shape 9929 := primeShape curve340 (by
    constructor
    · change Nat.Prime 9929; norm_num1
    · decide +kernel) no340
theorem clear9929 : Cleared 9929 := clearNorm 9929 9929 (by norm_num1) (by decide) (by decide) [shape9929_0] (by decide +kernel)
end PrimeQuartic191889.AllSmall


namespace PrimeQuartic191889.AllSmall
structure ClearedEntry where
  b : ℕ
  verified : Cleared b

def completed : List ClearedEntry := [⟨17,clear17⟩,⟨41,clear41⟩,⟨73,clear73⟩,⟨89,clear89⟩,⟨97,clear97⟩,⟨113,clear113⟩,⟨137,clear137⟩,⟨193,clear193⟩,⟨233,clear233⟩,⟨241,clear241⟩,⟨257,clear257⟩,⟨281,clear281⟩,⟨313,clear313⟩,⟨337,clear337⟩,⟨353,clear353⟩,⟨401,clear401⟩,⟨409,clear409⟩,⟨433,clear433⟩,⟨449,clear449⟩,⟨457,clear457⟩,⟨521,clear521⟩,⟨569,clear569⟩,⟨577,clear577⟩,⟨593,clear593⟩,⟨601,clear601⟩,⟨617,clear617⟩,⟨641,clear641⟩,⟨673,clear673⟩,⟨697,clear697⟩,⟨761,clear761⟩,⟨769,clear769⟩,⟨809,clear809⟩,⟨857,clear857⟩,⟨881,clear881⟩,⟨929,clear929⟩,⟨937,clear937⟩,⟨953,clear953⟩,⟨977,clear977⟩,⟨1009,clear1009⟩,⟨1033,clear1033⟩,⟨1049,clear1049⟩,⟨1097,clear1097⟩,⟨1129,clear1129⟩,⟨1153,clear1153⟩,⟨1193,clear1193⟩,⟨1201,clear1201⟩,⟨1217,clear1217⟩,⟨1241,clear1241⟩,⟨1249,clear1249⟩,⟨1289,clear1289⟩,⟨1297,clear1297⟩,⟨1321,clear1321⟩,⟨1361,clear1361⟩,⟨1409,clear1409⟩,⟨1433,clear1433⟩,⟨1481,clear1481⟩,⟨1489,clear1489⟩,⟨1513,clear1513⟩,⟨1553,clear1553⟩,⟨1601,clear1601⟩,⟨1609,clear1609⟩,⟨1649,clear1649⟩,⟨1657,clear1657⟩,⟨1697,clear1697⟩,⟨1721,clear1721⟩,⟨1753,clear1753⟩,⟨1777,clear1777⟩,⟨1801,clear1801⟩,⟨1873,clear1873⟩,⟨1889,clear1889⟩,⟨1913,clear1913⟩,⟨1921,clear1921⟩,⟨1993,clear1993⟩,⟨2017,clear2017⟩,⟨2081,clear2081⟩,⟨2089,clear2089⟩,⟨2113,clear2113⟩,⟨2129,clear2129⟩,⟨2137,clear2137⟩,⟨2153,clear2153⟩,⟨2161,clear2161⟩,⟨2273,clear2273⟩,⟨2281,clear2281⟩,⟨2297,clear2297⟩,⟨2329,clear2329⟩,⟨2377,clear2377⟩,⟨2393,clear2393⟩,⟨2417,clear2417⟩,⟨2441,clear2441⟩,⟨2473,clear2473⟩,⟨2521,clear2521⟩,⟨2593,clear2593⟩,⟨2609,clear2609⟩,⟨2617,clear2617⟩,⟨2633,clear2633⟩,⟨2657,clear2657⟩,⟨2689,clear2689⟩,⟨2713,clear2713⟩,⟨2729,clear2729⟩,⟨2753,clear2753⟩,⟨2777,clear2777⟩,⟨2801,clear2801⟩,⟨2833,clear2833⟩,⟨2857,clear2857⟩,⟨2897,clear2897⟩,⟨2953,clear2953⟩,⟨2969,clear2969⟩,⟨2993,clear2993⟩,⟨3001,clear3001⟩,⟨3041,clear3041⟩,⟨3049,clear3049⟩,⟨3089,clear3089⟩,⟨3121,clear3121⟩,⟨3137,clear3137⟩,⟨3169,clear3169⟩,⟨3209,clear3209⟩,⟨3217,clear3217⟩,⟨3257,clear3257⟩,⟨3281,clear3281⟩,⟨3313,clear3313⟩,⟨3329,clear3329⟩,⟨3361,clear3361⟩,⟨3433,clear3433⟩,⟨3449,clear3449⟩,⟨3457,clear3457⟩,⟨3529,clear3529⟩,⟨3593,clear3593⟩,⟨3617,clear3617⟩,⟨3649,clear3649⟩,⟨3673,clear3673⟩,⟨3697,clear3697⟩,⟨3761,clear3761⟩,⟨3769,clear3769⟩,⟨3793,clear3793⟩,⟨3833,clear3833⟩,⟨3881,clear3881⟩,⟨3889,clear3889⟩,⟨3929,clear3929⟩,⟨3961,clear3961⟩,⟨3977,clear3977⟩,⟨4001,clear4001⟩,⟨4049,clear4049⟩,⟨4057,clear4057⟩,⟨4073,clear4073⟩,⟨4097,clear4097⟩,⟨4129,clear4129⟩,⟨4153,clear4153⟩,⟨4177,clear4177⟩,⟨4201,clear4201⟩,⟨4217,clear4217⟩,⟨4241,clear4241⟩,⟨4273,clear4273⟩,⟨4289,clear4289⟩,⟨4297,clear4297⟩,⟨4337,clear4337⟩,⟨4369,clear4369⟩,⟨4409,clear4409⟩,⟨4441,clear4441⟩,⟨4457,clear4457⟩,⟨4481,clear4481⟩,⟨4513,clear4513⟩,⟨4561,clear4561⟩,⟨4633,clear4633⟩,⟨4649,clear4649⟩,⟨4657,clear4657⟩,⟨4673,clear4673⟩,⟨4729,clear4729⟩,⟨4793,clear4793⟩,⟨4801,clear4801⟩,⟨4817,clear4817⟩,⟨4889,clear4889⟩,⟨4937,clear4937⟩,⟨4969,clear4969⟩,⟨4993,clear4993⟩,⟨5009,clear5009⟩,⟨5081,clear5081⟩,⟨5113,clear5113⟩,⟨5153,clear5153⟩,⟨5209,clear5209⟩,⟨5233,clear5233⟩,⟨5273,clear5273⟩,⟨5281,clear5281⟩,⟨5297,clear5297⟩,⟨5321,clear5321⟩,⟨5393,clear5393⟩,⟨5417,clear5417⟩,⟨5441,clear5441⟩,⟨5449,clear5449⟩,⟨5521,clear5521⟩,⟨5569,clear5569⟩,⟨5617,clear5617⟩,⟨5641,clear5641⟩,⟨5657,clear5657⟩,⟨5689,clear5689⟩,⟨5729,clear5729⟩,⟨5737,clear5737⟩,⟨5801,clear5801⟩,⟨5849,clear5849⟩,⟨5857,clear5857⟩,⟨5881,clear5881⟩,⟨5897,clear5897⟩,⟨5953,clear5953⟩,⟨6001,clear6001⟩,⟨6073,clear6073⟩,⟨6089,clear6089⟩,⟨6113,clear6113⟩,⟨6121,clear6121⟩,⟨6217,clear6217⟩,⟨6257,clear6257⟩,⟨6329,clear6329⟩,⟨6337,clear6337⟩,⟨6353,clear6353⟩,⟨6361,clear6361⟩,⟨6449,clear6449⟩,⟨6473,clear6473⟩,⟨6481,clear6481⟩,⟨6521,clear6521⟩,⟨6529,clear6529⟩,⟨6553,clear6553⟩,⟨6569,clear6569⟩,⟨6673,clear6673⟩,⟨6689,clear6689⟩,⟨6737,clear6737⟩,⟨6761,clear6761⟩,⟨6793,clear6793⟩,⟨6817,clear6817⟩,⟨6833,clear6833⟩,⟨6841,clear6841⟩,⟨6857,clear6857⟩,⟨6953,clear6953⟩,⟨6961,clear6961⟩,⟨6977,clear6977⟩,⟨7001,clear7001⟩,⟨7057,clear7057⟩,⟨7081,clear7081⟩,⟨7121,clear7121⟩,⟨7129,clear7129⟩,⟨7177,clear7177⟩,⟨7193,clear7193⟩,⟨7297,clear7297⟩,⟨7321,clear7321⟩,⟨7361,clear7361⟩,⟨7369,clear7369⟩,⟨7393,clear7393⟩,⟨7417,clear7417⟩,⟨7433,clear7433⟩,⟨7457,clear7457⟩,⟨7481,clear7481⟩,⟨7489,clear7489⟩,⟨7529,clear7529⟩,⟨7537,clear7537⟩,⟨7561,clear7561⟩,⟨7577,clear7577⟩,⟨7633,clear7633⟩,⟨7649,clear7649⟩,⟨7673,clear7673⟩,⟨7681,clear7681⟩,⟨7753,clear7753⟩,⟨7769,clear7769⟩,⟨7793,clear7793⟩,⟨7817,clear7817⟩,⟨7841,clear7841⟩,⟨7873,clear7873⟩,⟨7913,clear7913⟩,⟨7937,clear7937⟩,⟨7993,clear7993⟩,⟨8009,clear8009⟩,⟨8017,clear8017⟩,⟨8081,clear8081⟩,⟨8089,clear8089⟩,⟨8161,clear8161⟩,⟨8209,clear8209⟩,⟨8233,clear8233⟩,⟨8249,clear8249⟩,⟨8273,clear8273⟩,⟨8297,clear8297⟩,⟨8329,clear8329⟩,⟨8353,clear8353⟩,⟨8369,clear8369⟩,⟨8377,clear8377⟩,⟨8513,clear8513⟩,⟨8521,clear8521⟩,⟨8537,clear8537⟩,⟨8609,clear8609⟩,⟨8633,clear8633⟩,⟨8641,clear8641⟩,⟨8681,clear8681⟩,⟨8689,clear8689⟩,⟨8713,clear8713⟩,⟨8737,clear8737⟩,⟨8753,clear8753⟩,⟨8761,clear8761⟩,⟨8849,clear8849⟩,⟨8857,clear8857⟩,⟨8929,clear8929⟩,⟨8969,clear8969⟩,⟨9001,clear9001⟩,⟨9041,clear9041⟩,⟨9049,clear9049⟩,⟨9137,clear9137⟩,⟨9161,clear9161⟩,⟨9209,clear9209⟩,⟨9241,clear9241⟩,⟨9257,clear9257⟩,⟨9281,clear9281⟩,⟨9337,clear9337⟩,⟨9377,clear9377⟩,⟨9433,clear9433⟩,⟨9473,clear9473⟩,⟨9497,clear9497⟩,⟨9521,clear9521⟩,⟨9553,clear9553⟩,⟨9601,clear9601⟩,⟨9649,clear9649⟩,⟨9673,clear9673⟩,⟨9689,clear9689⟩,⟨9697,clear9697⟩,⟨9721,clear9721⟩,⟨9769,clear9769⟩,⟨9809,clear9809⟩,⟨9817,clear9817⟩,⟨9833,clear9833⟩,⟨9857,clear9857⟩,⟨9929,clear9929⟩]

set_option maxRecDepth 10000 in
private theorem allListed : completed.map ClearedEntry.b=SmallQuartic191889.paramList := by rfl

theorem combine : OMA.R_mo_191889_R1.H1 := by
  apply SmallQuartic191889.of_gaussian_search
  intro b lo hi ne sf res B W norm _
  have membership:=SmallQuartic191889.small_parameter_mem lo hi ne sf res
  rw [←allListed] at membership
  obtain ⟨row,_,h⟩:=List.mem_map.mp membership
  subst b
  exact row.verified B W norm

end PrimeQuartic191889.AllSmall
theorem OMA.solution : OMA.R_mo_191889_R1.H1 := PrimeQuartic191889.AllSmall.combine

