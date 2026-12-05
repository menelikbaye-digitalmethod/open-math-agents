import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H2_R1
import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity

/-!
# A negative Pell obstruction for an exceptional supplier of 65537

Let F = 65537. When F^53 divides p^65536-1 and F divides the component of p,
the whole power F^53 already divides p^(2^j)+1, with j < 16 the two-adic
valuation of the component exponent. In odd degree p+1 is at least 4*F^53,
and each prime degree r in the exponent forces its own prime of order r for -p.

For positive j the dyadic factor is x^2+1. No solution of x^2+1=2*y^2 can
have F dividing y. The descent on negative Pell solutions preserves a sign
between the 2048th powers of x+4080*y and x-4080*y modulo F. Together with a
squareclass obstruction modulo three this yields a prime q other than 2 and F
occurring to odd multiplicity in the dyadic factor. That q is at least 2100.
If its multiplicity in n is even, then q occurs to odd multiplicity in the odd part of the component
exponent or another component supplies q to odd multiplicity. If F itself occurs to
odd multiplicity in the dyadic layer, q can be chosen congruent to 2 modulo 3
and must have even exponent in n.

The remaining problems count only large simple primes in the three cases.
Subbarao and Warren's fixed-cardinality finiteness theorem converts such counts
to the required uniform bound. The odd-degree argument adapts growth_odd and
exists_primitive_prime from the 547-137-23 reduction to odd bases. The
valuation balance and saturation arguments use the parent reduction.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H2_R1_H1_R1

namespace FermatPell

/-- A character of the two conjugates distinguishes all positive solutions
of the negative Pell equation from a solution with 65537 dividing y. -/
theorem pellCharacter (x y : ℕ) (eq : x^2+1=2*y^2) :
    ((x : ZMod 65537)+4080*y)^2048 = -((x : ZMod 65537)-4080*y)^2048 := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    by_cases small : y≤2
    · have xb : x≤2 := by nlinarith [show y^2≤4 by nlinarith [Nat.pow_le_pow_left small 2]]
      interval_cases y <;> interval_cases x <;> norm_num at eq <;> decide +kernel
    have yl : 9≤y^2 := by simpa using Nat.pow_le_pow_left (by omega : 3≤y) 2
    have xd : 4*y≤3*x := (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp (by nlinarith only [eq,yl])
    have yd : 2*x≤3*y := (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp (by nlinarith only [eq])
    have xy : y<x := (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp (by nlinarith only [eq,yl])
    let X := 3*x-4*y
    let Y := 3*y-2*x
    have xa : X+4*y=3*x := Nat.sub_add_cancel xd
    have ya : Y+2*x=3*y := Nat.sub_add_cancel yd
    have fx : x=3*X+4*Y := by omega
    have fy : y=2*X+3*Y := by omega
    have ee : X^2+1=2*Y^2 := by rw [fx,fy] at eq; nlinarith only [eq]
    have indStep := ih Y (by omega) X ee
    have vx := congrArg (Nat.cast : ℕ→ZMod 65537) fx
    have vy := congrArg (Nat.cast : ℕ→ZMod 65537) fy
    push_cast at vx vy
    have dd : (4080:ZMod 65537)^2=2 := by decide +kernel
    have left : (x:ZMod 65537)+4080*y=(3+2*4080)*((X:ZMod 65537)+4080*Y) := by
      rw [vx,vy]; linear_combination -2*(Y:ZMod 65537)*dd
    have right : (x:ZMod 65537)-4080*y=(3-2*4080)*((X:ZMod 65537)-4080*Y) := by
      rw [vx,vy]; linear_combination -2*(Y:ZMod 65537)*dd
    have same : (3+2*(4080:ZMod 65537))^2048 = (3-2*(4080:ZMod 65537))^2048 := by decide +kernel
    rw [left,right,mul_pow,mul_pow,same,indStep]
    exact mul_neg ..

theorem noPell {x y : ℕ} (eq : x^2+1=2*y^2) (div : 65537∣y) : False := by
  let _ : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  have cy := (ZMod.natCast_eq_zero_iff y 65537).mpr div
  have e := congrArg (Nat.cast : ℕ→ZMod 65537) eq
  push_cast at e
  have cx : (x:ZMod 65537)≠0 := by intro h; simp [h,cy] at e
  have ch := pellCharacter x y eq
  simp only [cy,mul_zero,add_zero,sub_zero] at ch
  have z : (2:ZMod 65537)*(x:ZMod 65537)^2048=0 := by linear_combination ch
  exact (mul_ne_zero (by decide +kernel : (2:ZMod 65537)≠0) (pow_ne_zero _ cx)) z

theorem noSecondClass (v u : ZMod 3) : v≠0 → v^2+1=2*(65537*u^2) → False := by decide +revert

/-- The odd part has an odd valuation at a prime other than the Fermat prime.
For even valuation at 65537 this follows from the negative Pell obstruction.
For odd valuation at 65537 the alternative square class is impossible mod 3. -/
theorem foreignFactor {x N : ℕ} (xo : Odd x) (xn : ¬3∣x)
    (eq : x^2+1=2*N) (ff : 65537∣N) :
    ∃q∈N.primeFactors, q≠2 ∧ q≠65537 ∧ Odd (N.factorization q) := by
  have np : N≠0 := by rintro rfl; simp at eq
  have nd : ¬2∣N := by
    obtain ⟨k,hk⟩ := xo
    rw [hk] at eq
    have m : N=2*(k^2+k)+1 := by nlinarith only [eq]
    intro d
    have nz := Nat.mod_eq_zero_of_dvd d
    simp [m] at nz
  by_contra! failure
  have hz : 65537∈N.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,ff,np⟩
  let T := N.primeFactors.erase 65537
  let y := ∏q∈T,q^(N.factorization q/2)
  let s := N.factorization 65537
  have prod : (∏q∈T,q^(N.factorization q))=y^2 := by
    rw [pow_two,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q h
    obtain ⟨nf,hq⟩ := Finset.mem_erase.mp h
    have nt : q≠2 := fun he => nd (he ▸ Nat.dvd_of_mem_primeFactors hq)
    have ev := Nat.not_odd_iff_even.mp (failure q hq nt nf)
    obtain ⟨k,hk⟩ := ev
    rw [hk,show (k+k)/2=k by omega,pow_add]
  have ny : N=65537^s*y^2 := by
    have h := Nat.prod_primeFactors_pow_factorization np
    rw [←Finset.mul_prod_erase _ _ hz] at h
    exact h.trans (congrArg (65537^s*·) prod)
  by_cases es : Even s
  · obtain ⟨k,hk⟩ := es
    let z := 65537^k*y
    have ez : N=z^2 := by rw [ny,hk,pow_add]; dsimp [z]; ring
    have dz : 65537∣z := (show Nat.Prime 65537 by norm_num).dvd_of_dvd_pow (ez ▸ ff)
    exact noPell (eq.trans (congrArg (2*·) ez)) dz
  · obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp es
    let z := 65537^k*y
    have ez : N=65537*z^2 := by rw [ny,hk,show 2*k+1=(k+k)+1 by omega,pow_succ,pow_add]; dsimp [z]; ring
    have m := congrArg (Nat.cast : ℕ→ZMod 3) (eq.trans (congrArg (2*·) ez))
    push_cast at m
    have nx : (x:ZMod 3)≠0 := fun h => xn ((ZMod.natCast_eq_zero_iff ..).mp h)
    exact noSecondClass _ _ nx m

theorem layerGrowth {x q : ℕ} (hx : 3 ≤ x) (hq : 3 ≤ q) : q * (x + 1) < x ^ q + 1 := by
  induction q, hq using Nat.le_induction with
  | base =>
    have h1 : 9 ≤ x * x := Nat.mul_le_mul hx hx
    have h2 : 9 * x ≤ (x * x) * x := Nat.mul_le_mul_right x h1
    have h3 : x ^ 3 = (x * x) * x := by ring
    nlinarith
  | succ i hi ih =>
    rw [pow_succ]
    have h1 : 1 * (x + 1) ≤ i * (x + 1) := Nat.mul_le_mul_right (x + 1) (by omega)
    have h2 : (i * (x + 1)) * x ≤ x ^ i * x := Nat.mul_le_mul_right x (by omega)
    nlinarith


/-- An odd prime degree forces a new divisor of exactly that order for -p.
The geometric-sum argument also handles an odd base. -/
theorem oddLayer {x r : ℕ} (xl : 3≤x) (xo : Odd x) (rp : r.Prime) (ro : Odd r) :
    ∃q : ℕ, q.Prime ∧ q≠2 ∧ q≠65537 ∧ q∣x^r+1 ∧ ¬q∣x+1 ∧
      orderOf (-(x:ZMod q))=r ∧ 2*r∣q-1 := by
  obtain ⟨Q,hQ⟩ := (show x+1∣x^r+1 by simpa using ro.nat_add_dvd_pow_add_pow x 1)
  have Q0 : Q≠0 := by rintro rfl; simp at hQ
  have rl : 3≤r := by have := rp.two_le; obtain ⟨k,h⟩ := ro; omega
  have geom : (Q : ℤ)=∑i∈Finset.range r, (-(x:ℤ))^i := by
    have g := geom_sum_mul (-(x:ℤ)) r
    rw [ro.neg_pow] at g
    have eq : (x:ℤ)^r+1=(x+1)*Q := by exact_mod_cast hQ
    apply mul_right_cancel₀ (show (x:ℤ)+1≠0 by positivity)
    linear_combination g-eq
  have oddQ : ¬2∣Q := by
    intro d
    have g := congrArg (Int.castRingHom (ZMod 2)) geom
    have x1 : (x:ZMod 2)=1 := by obtain ⟨k,hk⟩ := xo; rw [hk]; push_cast; rw [show (2:ZMod 2)=0 by decide,zero_mul,zero_add]
    have r1 : (r:ZMod 2)=1 := by obtain ⟨k,hk⟩ := ro; rw [hk]; push_cast; rw [show (2:ZMod 2)=0 by decide,zero_mul,zero_add]
    have q0 := (ZMod.natCast_eq_zero_iff Q 2).mpr d
    simp [x1,show -(1:ZMod 2)=1 by decide,q0,r1] at g
  have existsq : ∃q : ℕ, q.Prime ∧ q∣Q ∧ ¬q∣x+1 := by
    by_contra! all
    have div : Q∣r := by
      apply (Nat.factorization_le_iff_dvd Q0 rp.ne_zero).mp
      intro q
      by_cases qp : q.Prime
      · by_cases d : q∣Q
        · have qa := all q qp d
          have qx : ¬q∣x := fun h => qp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr qa)
          let _ : Fact q.Prime := ⟨qp⟩
          have v := padicValNat.pow_add_pow (qp.odd_of_ne_two (fun h => oddQ (h ▸ d))) qa qx ro
          simp only [one_pow] at v
          rw [←Nat.factorization_def _ qp,←Nat.factorization_def _ qp,←Nat.factorization_def _ qp,
            hQ,Nat.factorization_mul (Nat.succ_ne_zero x) Q0,Finsupp.add_apply] at v
          change (x+1).factorization q + Q.factorization q = (x+1).factorization q + r.factorization q at v
          exact (Nat.add_left_cancel v).le
        · simp [Nat.factorization_eq_zero_of_not_dvd d]
      · simp [Nat.factorization_eq_zero_of_not_prime _ qp]
    have z := Nat.mul_le_mul_left (x+1) (Nat.le_of_dvd rp.pos div)
    have gt := layerGrowth xl rl
    nlinarith only [z,gt,hQ]
  obtain ⟨q,qp,d,newq⟩ := existsq
  have q2 : q≠2 := fun h => oddQ (h ▸ d)
  let _ : Fact q.Prime := ⟨qp⟩
  have dbig : q∣x^r+1 := hQ ▸ d.mul_left (x+1)
  have zero := (ZMod.natCast_eq_zero_iff _ q).mpr dbig
  push_cast at zero
  have pow : (-(x:ZMod q))^r=1 := by rw [ro.neg_pow]; linear_combination -zero
  have ne : -(x:ZMod q)≠1 := by
    intro h
    apply newq
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    push_cast
    linear_combination -h
  have order : orderOf (-(x:ZMod q))=r := ((Nat.dvd_prime rp).mp (orderOf_dvd_of_pow_eq_one pow)).resolve_left
    (fun h => ne (orderOf_eq_one_iff.mp h))
  have nz : -(x:ZMod q)≠0 := by intro h; simp [h,zero_pow rp.ne_zero] at pow
  have rd : r∣q-1 := order ▸ ZMod.orderOf_dvd_card_sub_one nz
  have nF : q≠65537 := by
    rintro rfl
    have d2 : r∣(2:ℕ)^16 := rd
    have eq := (Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow d2)
    omega
  have td : 2∣q-1 := by obtain ⟨k,h⟩ := qp.odd_of_ne_two q2; exact ⟨k,by omega⟩
  exact ⟨q,qp,q2,nF,dbig,newq,order,(Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨k,h⟩ := ro; omega)).mul_dvd_of_dvd_of_dvd td rd⟩

/-- The full exceptional power already divides the smallest dyadic layer
of the component, independently of the odd part of its exponent. -/
theorem dyadic {p j m : ℕ} (hp : 1<p) (om : Odd m)
    (d : 65537∣p^(2^j*m)+1) (high : 65537^53∣p^65536-1) :
    j<16 ∧ 65537^53∣p^(2^j)+1 := by
  have prime : Nat.Prime 65537 := by norm_num
  let _ : Fact (Nat.Prime 65537) := ⟨prime⟩
  have mp : 0 < m := Nat.pos_of_ne_zero (fun z => by subst m; exact (by decide : ¬Odd (0:ℕ)) om)
  have ep : 0<2^j*m := by positivity
  have pl : 1<p^65536 := Nat.one_lt_pow (by decide) hp
  have v := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H2_R1.supplier_valuation prime (by decide) hp ep d
  have s : 53≤padicValNat 65537 (p^65536-1) := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt pl)).mp high
  change padicValNat 65537 (p^(2^j*m)+1)=padicValNat 65537 (p^65536-1)+_ at v
  have full : 65537^53∣p^(2^j*m)+1 := (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mpr (show 53≤padicValNat 65537 (p^(2^j*m)+1) by rw [v]; exact s.trans (Nat.le_add_right ..))
  let M : ℕ := 65537^53
  let u := (p:ZMod M)^(2^j)
  have unit : (p:ZMod M)^65536=1 := by
    have z := (ZMod.natCast_eq_zero_iff _ M).mpr high
    rw [Nat.cast_sub pl.le,Nat.cast_pow,Nat.cast_one] at z
    exact sub_eq_zero.mp z
  have um : u^m = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ M).mpr full
    push_cast at z
    simpa only [u,←pow_mul] using eq_neg_of_add_eq_zero_left z
  have u1 : (-u)^m=1 := by rw [om.neg_pow,um,neg_neg]
  have u2 : (-u)^65536=1 := by
    rw [(by decide : Even 65536).neg_pow]
    change ((p:ZMod M)^(2^j))^65536=1
    rw [←pow_mul,Nat.mul_comm,pow_mul,unit,one_pow]
  have c : Nat.Coprime m 65536 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨k,h⟩ := om; omega)).symm.pow_right 16
  have one : orderOf (-u) ∣ 1 := c ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one u1) (orderOf_dvd_of_pow_eq_one u2)
  have uh : -u=1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp one)
  have root : 65537^53∣p^(2^j)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ M).mp
    push_cast
    change u+1=0
    linear_combination -uh
  refine ⟨?_,root⟩
  by_contra! ge
  obtain ⟨k,hk⟩ := (show (2:ℕ)^16∣2^j from pow_dvd_pow 2 ge)
  have uu : u=1 := by dsimp [u]; rw [hk,pow_mul]; change ((p:ZMod M)^65536)^k=1; rw [unit,one_pow]
  have bad : (2:ZMod M)=0 := by rw [uu] at uh; linear_combination -uh
  have dd : 65537^53∣2 := (ZMod.natCast_eq_zero_iff 2 M).mp (by simpa using bad)
  exact (by decide : ¬65537∣2) ((dvd_pow_self 65537 (by decide : (53:ℕ)≠0)).trans dd)

/-- An odd valuation at 65537 forces a second minus-one class prime to odd multiplicity. -/
theorem rareCompanion {N : ℕ} (one : N%3=1) (oddF : Odd (N.factorization 65537)) :
    ∃ q∈N.primeFactors, q≠65537 ∧ q%3=2 ∧ Odd (N.factorization q) := by
  have np : N≠0 := by intro h; simp [h] at one
  have nd : ¬3∣N := by omega
  have ff : 65537∣N := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at oddF
    exact (by decide : ¬Odd (0:ℕ)) oddF
  have hF : 65537∈N.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,ff,np⟩
  let T := N.primeFactors.erase 65537
  by_contra! missing
  have all (q : ℕ) (h : q∈T) : (q:ZMod 3)^(N.factorization q)=1 := by
    obtain ⟨ne,fac⟩ := Finset.mem_erase.mp h
    have nonzero : ¬3∣q := fun dq => nd (dq.trans (Nat.dvd_of_mem_primeFactors fac))
    by_cases qr : q%3=2
    · have ev := Nat.not_odd_iff_even.mp (missing q fac ne qr)
      have minus : (q:ZMod 3)=-1 := ((ZMod.natCast_eq_natCast_iff ..).mpr (show q ≡ 2 [MOD 3] from qr)).trans (by decide)
      rw [minus,ev.neg_one_pow]
    · have pos : q ≡ 1 [MOD 3] := by change q%3=1%3; omega
      have plus : (q:ZMod 3)=1 := by simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr pos
      rw [plus,one_pow]
  have e := Nat.prod_primeFactors_pow_factorization np
  rw [←Finset.mul_prod_erase _ _ hF] at e
  have m := congrArg (Nat.cast : ℕ→ZMod 3) e
  push_cast at m
  have oneC : (N:ZMod 3)=1 := by simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr (show N ≡ 1 [MOD 3] from one)
  have product : (∏q∈T, (q:ZMod 3)^(N.factorization q))=1 := Finset.prod_eq_one all
  change (N:ZMod 3)=(65537:ZMod 3)^(N.factorization 65537)*(∏q∈T,(q:ZMod 3)^(N.factorization q)) at m
  rw [oneC,show (65537:ZMod 3)=-1 by decide,oddF.neg_one_pow,product,mul_one] at m
  exact (by decide : (1:ZMod 3)≠ -1) m
theorem halfModThree {x N : ℕ} (xn : ¬3∣x) (eq : x^2+1=2*N) : N%3=1 := by
  have x1 : x^2 ≡ 1 [MOD 3] := by
    rcases (show x%3=1 ∨ x%3=2 by omega) with h|h
    · exact ((show x ≡ 1 [MOD 3] from h).pow 2).trans (by decide)
    · exact ((show x ≡ 2 [MOD 3] from h).pow 2).trans (by decide)
  have mod := congrArg (·%3) eq
  change (x^2+1)%3=(2*N)%3 at mod
  rw [Nat.add_mod,Nat.mul_mod] at mod
  change x^2%3=1%3 at x1
  omega

theorem foreignChoice {x N : ℕ} (xo : Odd x) (xn : ¬3∣x) (eq : x^2+1=2*N) (ff : 65537∣N) :
    ∃q∈N.primeFactors, q≠2 ∧ q≠65537 ∧ Odd (N.factorization q) ∧
      (Odd (N.factorization 65537) → q%3=2) := by
  by_cases fOdd : Odd (N.factorization 65537)
  · have one := halfModThree xn eq
    obtain ⟨q,fac,nF,qr,od⟩ := rareCompanion one fOdd
    have nd : ¬2∣N := by
      obtain ⟨k,hk⟩ := xo
      rw [hk] at eq
      have y : N=2*(k^2+k)+1 := by nlinarith only [eq]
      intro d
      have z := Nat.mod_eq_zero_of_dvd d
      simp [y] at z
    exact ⟨q,fac,fun h => nd (h ▸ Nat.dvd_of_mem_primeFactors fac),nF,od,fun _ => qr⟩
  · obtain ⟨q,fac,n2,nF,od⟩ := foreignFactor xo xn eq ff
    exact ⟨q,fac,n2,nF,od,fun o => (fOdd o).elim⟩

theorem rootLevel {p k : ℕ} (pp : p.Prime) (big : 2<p) {x : ZMod p}
    (neg : x^(2^k)=-1) : 2^(k+1)∣p-1 := by
  let _ : Fact p.Prime := ⟨pp⟩
  have n1 : (-1 : ZMod p)≠1 := by
    intro h
    have zero : (2:ZMod p)=0 := by linear_combination -h
    have dv : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast zero)
    exact (Nat.not_le_of_gt big) (Nat.le_of_dvd (by decide) dv)
  have nz : x≠0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ (by decide))] at neg
    exact (neg_ne_zero.mpr one_ne_zero) neg.symm
  have full : x^(2^(k+1))=1 := by rw [pow_succ,pow_mul,neg]; norm_num
  obtain ⟨i,le,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one full)
  have hi : i=k+1 := by
    by_contra ne
    have smaller : i≤k := by omega
    have pow1 := orderOf_dvd_iff_pow_eq_one.mp (eq ▸ pow_dvd_pow 2 smaller : orderOf x ∣ 2^k)
    exact n1 (neg.symm.trans pow1)
  rw [←hi,←eq]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)

theorem evenWitness {p j : ℕ} (pp : p.Prime) (pl : 128≤p)
    (high : 65537^53∣p^(2^(j+1))+1) :
    ∃q : ℕ, q.Prime ∧ q≠2 ∧ q≠65537 ∧ q∣p^(2^(j+1))+1 ∧
      Odd ((p^(2^(j+1))+1).factorization q) ∧ 2^(j+2)∣q-1 ∧
      (Odd ((p^(2^(j+1))+1).factorization 65537) → q%3=2) := by
  let x := p^(2^j)
  let N := (x^2+1)/2
  have eq : p^(2^(j+1))=x^2 := by rw [pow_succ 2 j,pow_mul]
  have xo : Odd x := (pp.odd_of_ne_two (by omega)).pow
  have xn : ¬3∣x := by
    intro d
    have e := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pp).mp ((by decide : Nat.Prime 3).dvd_of_dvd_pow d)
    omega
  have d2 : 2∣x^2+1 := by obtain ⟨k,h⟩ := xo; exact ⟨2*k^2+2*k+1, by rw [h]; ring⟩
  have half : x^2+1=2*N := (Nat.mul_div_cancel' d2).symm
  have f : 65537∣x^2+1 := eq ▸ (dvd_pow_self 65537 (by decide : (53:ℕ)≠0)).trans high
  have fN : 65537∣N := (by decide : Nat.Coprime 65537 2).dvd_of_dvd_mul_left (half ▸ f)
  obtain ⟨q,qN,n2,nF,od,rare⟩ := foreignChoice xo xn half fN
  obtain ⟨qp,d,nz⟩ := Nat.mem_primeFactors.mp qN
  have dB : q∣p^(2^(j+1))+1 := by rw [eq,half]; exact d.mul_left 2
  have not2 : ¬q∣2 := fun d => n2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp d)
  have factor : (p^(2^(j+1))+1).factorization q=N.factorization q := by
    rw [eq,half,Nat.factorization_mul (by decide) nz,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd not2,zero_add]
  have factorF : (p^(2^(j+1))+1).factorization 65537=N.factorization 65537 := by
    rw [eq,half,Nat.factorization_mul (by decide) nz,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬65537∣2),zero_add]
  have z := (ZMod.natCast_eq_zero_iff _ q).mpr dB
  push_cast at z
  exact ⟨q,qp,n2,nF,dB,factor ▸ od,rootLevel qp (lt_of_le_of_ne qp.two_le n2.symm) (eq_neg_of_add_eq_zero_left z),fun h => rare (factorF ▸ h)⟩

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

theorem component_dvd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) : p ^ n.factorization p + 1 ∣ 2 * n := by
  rw [← prod_eq_two_mul hn, add_comm]
  exact Finset.dvd_prod_of_mem (fun t => 1 + t ^ n.factorization t) hp

theorem exponent_one {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors)
    (hsq : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have := pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have := mt (pp.pow_dvd_iff_le_factorization hn).mpr hsq
  omega

theorem three_saturated {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬ 3 ^ 2 ∣ n) (h5 : 5 ∣ n) (hs5 : ¬ 5 ^ 2 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) (hne : p ≠ 5) :
    ¬ 3 ∣ p ^ n.factorization p + 1 := by
  intro hd
  have hm : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hn.2.ne'⟩
  have hsub : ({p, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hp
    · simpa only [Finset.mem_singleton.mp ht] using hm
  have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun t => 1 + t ^ n.factorization t) hsub
  rw [Finset.prod_pair hne, exponent_one hn.2.ne' hm hs5, pow_one, prod_eq_two_mul hn] at hprod
  have both : 3 * 3 ∣ 2 * n :=
    (Nat.mul_dvd_mul (by simpa only [Nat.add_comm] using hd : 3 ∣ 1 + p ^ n.factorization p)
      (by decide : 3 ∣ 1 + 5)).trans hprod
  exact h3 ((by decide : Nat.Coprime (3 ^ 2) 2).dvd_of_dvd_mul_left both)

theorem five_saturated {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h5 : ¬ 5 ^ 2 ∣ n) (h19 : 19 ∣ n) (hs19 : ¬ 19 ^ 2 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) (hne : p ≠ 19) :
    ¬ 5 ∣ p ^ n.factorization p + 1 := by
  intro hd
  have hm : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h19, hn.2.ne'⟩
  have hsub : ({p, 19} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hp
    · simpa only [Finset.mem_singleton.mp ht] using hm
  have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun t => 1 + t ^ n.factorization t) hsub
  rw [Finset.prod_pair hne, exponent_one hn.2.ne' hm hs19, pow_one, prod_eq_two_mul hn] at hprod
  have both : 5 * 5 ∣ 2 * n :=
    (Nat.mul_dvd_mul (by simpa only [Nat.add_comm] using hd : 5 ∣ 1 + p ^ n.factorization p)
      (by decide : 5 ∣ 1 + 19)).trans hprod
  exact h5 ((by decide : Nat.Coprime (5 ^ 2) 2).dvd_of_dvd_mul_left both)

theorem valuation_sum {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : ¬ r ∣ 2) :
    ∑ p ∈ n.primeFactors, (p ^ n.factorization p + 1).factorization r = n.factorization r := by
  have bal := congrArg (fun m : ℕ => m.factorization r) (prod_eq_two_mul hn)
  simp only [Nat.factorization_prod_apply (show ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0
      by intros; positivity), Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hr, zero_add] at bal
  simpa only [Nat.add_comm 1] using bal

theorem route {n p q j m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pP : p∈n.primeFactors)
    (qp : q.Prime) (n2 : q≠2) (om : Odd m) (eu : n.factorization p=2^j*m)
    (qd : q∣p^(2^j)+1) (oddv : Odd ((p^(2^j)+1).factorization q)) :
    Odd (n.factorization q) ∨ Odd (m.factorization q) ∨
      ∃s∈n.primeFactors, s≠p ∧ Odd ((s^n.factorization s+1).factorization q) := by
  by_cases qm : Odd (m.factorization q)
  · exact Or.inr (Or.inl qm)
  by_cases another : ∃s∈n.primeFactors, s≠p ∧ Odd ((s^n.factorization s+1).factorization q)
  · exact Or.inr (Or.inr another)
  have not2 : ¬q∣2 := fun d => n2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp d)
  let b := p^(2^j)
  have qb : ¬q∣b := fun d => qp.not_dvd_one ((Nat.dvd_add_iff_right d).mpr qd)
  let _ : Fact q.Prime := ⟨qp⟩
  have lv := padicValNat.pow_add_pow (qp.odd_of_ne_two n2) qd qb om
  simp only [one_pow] at lv
  have me := Nat.not_odd_iff_even.mp qm
  rw [Nat.factorization_def _ qp] at me
  let v := fun s : ℕ => (s^n.factorization s+1).factorization q
  have vp : Odd (v p) := by
    change Odd ((p^n.factorization p+1).factorization q)
    rw [eu,pow_mul,Nat.factorization_def _ qp]
    rw [Nat.factorization_def _ qp] at oddv
    exact lv ▸ oddv.add_even me
  have rest : Even (∑s∈n.primeFactors.erase p,v s) := by
    apply Finset.even_sum
    intro s sh
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp sh
    exact Nat.not_odd_iff_even.mp (fun od => another ⟨s,mem,ne,od⟩)
  have total := valuation_sum hn not2
  change (∑s∈n.primeFactors,v s)=n.factorization q at total
  rw [←Finset.add_sum_erase _ _ pP] at total
  exact Or.inl (total ▸ vp.add_even rest)

theorem oddQuotientBound {p M : ℕ} (po : Odd p) (mo : Odd M)
    (m3 : M%3=2) (p3 : p%3=1) (div : M∣p+1) : 4*M≤p+1 := by
  obtain ⟨k,hk⟩ := div
  have k0 : k≠0 := by rintro rfl; simp at hk
  have k3 : (p+1)%3=(M%3*(k%3))%3 := by rw [hk,Nat.mul_mod]
  have k2 : 2∣k := by
    have dd : 2∣M*k := hk ▸ (show 2∣p+1 by obtain ⟨i,hi⟩ := po; exact ⟨i+1,by omega⟩)
    exact (Nat.prime_two.dvd_mul.mp dd).resolve_left (by obtain ⟨i,hi⟩ := mo; omega)
  have kmod : k%3=1 := by
    rw [show (p+1)%3=2 by omega,m3] at k3
    omega
  have lb : 4≤k := by omega
  exact hk ▸ (Nat.mul_le_mul_left M lb |> fun h => by simpa only [Nat.mul_comm 4 M] using h)

theorem oddGraph {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ph : p∈n.primeFactors)
    (pl : 128≤p) (odd : Odd (n.factorization p))
    (small : ∀q∈n.primeFactors, q<2100 → q∈({2,3,5,7,19,31,223,607}:Finset ℕ)) :
    ∀r∈(n.factorization p).primeFactors, ∃q∈n.primeFactors,
      q≠2 ∧ q≠65537 ∧ q∣p^r+1 ∧ ¬q∣p+1 ∧ orderOf (-(p:ZMod q))=r ∧ 2*r∣q-1 ∧ (r∈({3,5,37,101}:Finset ℕ) ∨ 2100≤q) := by
  intro r rh
  have pp := Nat.prime_of_mem_primeFactors ph
  obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp rh
  obtain ⟨k,hk⟩ := rd
  have os : Odd (r*k) := hk ▸ odd
  obtain ⟨ro,ko⟩ := Nat.odd_mul.mp os
  obtain ⟨q,qp,n2,nF,d,nd,ord,cong⟩ := oddLayer (by omega : 3≤p) (pp.odd_of_ne_two (by omega)) rp ro
  have big : q∣p^n.factorization p+1 := d.trans (by
    rw [hk,pow_mul]; simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (p^r) 1)
  have qn := ((Nat.coprime_primes qp Nat.prime_two).mpr n2).dvd_of_dvd_mul_left (big.trans (component_dvd hn ph))
  have qm := Nat.mem_primeFactors.mpr ⟨qp,qn,hn.2.ne'⟩
  refine ⟨q,qm,n2,nF,d,nd,ord,cong,?_⟩
  by_cases l : 2100≤q
  · exact Or.inr l
  have qc := small q qm (by omega)
  have key : ∀t∈({2,3,5,7,19,31,223,607}:Finset ℕ), (t-1).primeFactors ⊆ ({2,3,5,37,101}:Finset ℕ) := by decide +kernel
  have r1 : r∣q-1 := (dvd_mul_left r 2).trans cong
  have z := key q qc (Nat.mem_primeFactors.mpr ⟨rp,r1,by have := qp.two_le; omega⟩)
  exact Or.inl (Finset.mem_insert.mp z |>.resolve_left (by obtain ⟨i,h⟩ := ro; omega))

theorem oddDestination {n q : ℕ} (qn : q∈n.primeFactors) (big : 2100≤q)
    (od : Odd (n.factorization q)) (spent : ¬3∣q^n.factorization q+1) : q%3=1 := by
  have qp := Nat.prime_of_mem_primeFactors qn
  have nz : ¬3∣q := fun h => (by omega : (3:ℕ)≠q) ((Nat.prime_dvd_prime_iff_eq (by decide) qp).mp h)
  by_contra! no
  have r : q ≡ 2 [MOD 3] := by change q%3=2%3; omega
  have e : (q:ZMod 3)=-1 := ((ZMod.natCast_eq_natCast_iff ..).mpr r).trans (by decide)
  apply spent
  apply (ZMod.natCast_eq_zero_iff _ 3).mp
  push_cast
  rw [e,od.neg_one_pow]
  ring

theorem thinFloor {S : Finset ℕ} (sz : ∀t∈S,S.card+3≤t)
    (thin : (∏t∈S,((t:ℚ)+1)/((t:ℚ)-2-S.card))≤2101/2097) {z : ℕ} (mem : z∈S) :
    2101*S.card+6299≤4*z := by
  let f := fun t : ℕ => ((t:ℚ)+1)/((t:ℚ)-2-S.card)
  have pos (t : ℕ) (h : t∈S) : 0<(t:ℚ)-2-S.card := by
    have c : (S.card:ℚ)+3≤t := by exact_mod_cast sz t h
    linarith
  have one (t : ℕ) (h : t∈S) : 1≤f t := by
    apply (le_div_iff₀ (pos t h)).mpr
    have := Nat.cast_nonneg (α:=ℚ) S.card
    linarith
  have tail : 1≤∏t∈S.erase z,f t := Finset.one_le_prod (fun t ht => one t (Finset.mem_of_mem_erase ht))
  have single : f z≤∏t∈S,f t := by
    rw [←Finset.mul_prod_erase _ _ mem]
    exact le_mul_of_one_le_right (by linarith only [one z mem]) tail
  have upper := (div_le_iff₀ (pos z mem)).mp (single.trans thin)
  have res : 2101*(S.card:ℚ)+6299≤4*(z:ℚ) := by linarith only [upper]
  exact_mod_cast res

/-- Subbarao and Warren's fixed-cardinality finiteness theorem converts a
bound on the large simple primes into a bound on the binary exponent. -/
theorem countBound (K : ℕ) : ∃A : ℕ, ∀n : ℕ, ∀S : Finset ℕ,
    Erdos1052.IsUnitaryPerfect n →
    (∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → S.card≤44 →
    (∀q∈n.primeFactors, q<2100 → q∈({2,3,5,7,19,31,223,607}:Finset ℕ)) →
    (n.primeFactors.filter (fun q => 2100≤q ∧ n.factorization q=1)).card≤K → padicValNat 2 n≤A := by
  let U := ⋃ k∈Set.Iic (K+52), {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card=k}
  have fin : U.Finite := (Set.finite_Iic (K+52)).biUnion
    fun k _ => OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A,upper⟩ := (fin.image (padicValNat 2)).bddAbove
  refine ⟨A,?_⟩
  intro n S hn spec cs small count
  let D := n.primeFactors.filter (fun q => 2100≤q ∧ n.factorization q=1)
  have cov : n.primeFactors⊆(({2,3,5,7,19,31,223,607}:Finset ℕ)∪S)∪D := by
    intro q h
    by_cases lo : q<2100
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (small q h lo))
    by_cases sq : q^2∣n
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((spec q).mpr ⟨Nat.prime_of_mem_primeFactors h,by omega,sq⟩))
    have qp := Nat.prime_of_mem_primeFactors h
    have pos := qp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors h)
    have below := mt (qp.pow_dvd_iff_le_factorization hn.2.ne').mpr sq
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,by omega,by omega⟩)
  have cap := (Finset.card_le_card cov).trans (Finset.card_union_le ..)
  have c := Finset.card_union_le ({2,3,5,7,19,31,223,607}:Finset ℕ) S
  have c8 : ({2,3,5,7,19,31,223,607}:Finset ℕ).card=8 := by decide
  change D.card≤K at count
  apply upper
  apply Set.mem_image_of_mem
  exact Set.mem_iUnion.mpr ⟨n.primeFactors.card,Set.mem_iUnion.mpr ⟨(by change n.primeFactors.card≤K+52; omega),hn,rfl⟩⟩

end FermatPell

/-- Count large simple primes when the exceptional supplier has odd exponent. -/
def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, ∀ S : Finset ℕ, ∀ p : ℕ,
  let v := n.factorization
  let a := padicValNat 2 n
  Erdos1052.IsUnitaryPerfect n → (∀z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n) →
  3≤S.card → S.card≤44 → (∀z∈S, 2101*S.card+6299≤4*z) →
  (∏z∈S,((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097 →
  5001/5000<(∏z∈S,(1+5/(z:ℚ))) → a%32=16 → 48≤a →
  (3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧ 31∣n ∧ 223∣n ∧ 607∣n) →
  (∀q∈n.primeFactors, q<2100 → q∈({2,3,5,7,19,31,223,607}:Finset ℕ)) →
  (∀z∈S, z%3=2 → Even (v z)) → 65537∈S → 8192∣v 65537 →
  (∃t∈S, 65537<t ∧ t%16384=1 ∧ t∣65537^(v 65537)+1) →
  p∈S → p≠65537 → Odd (v p) → 65537^53∣p+1 → 4*65537^53≤p+1 →
  (∀r∈(v p).primeFactors, ∃q∈n.primeFactors,
      q≠2 ∧ q≠65537 ∧ q∣p^r+1 ∧ ¬q∣p+1 ∧ orderOf (-(p:ZMod q))=r ∧ 2*r∣q-1 ∧ (r∈({3,5,37,101}:Finset ℕ) ∨ 2100≤q)) →
  (n.primeFactors.filter (fun q => 2100≤q ∧ v q=1)).card≤K

/-- Count large simple primes when a Pell witness has odd exponent in n. -/
def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, ∀ S : Finset ℕ, ∀ p : ℕ,
  let v := n.factorization
  let a := padicValNat 2 n
  Erdos1052.IsUnitaryPerfect n → (∀z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n) →
  3≤S.card → S.card≤44 → (∀z∈S, 2101*S.card+6299≤4*z) →
  (∏z∈S,((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097 →
  5001/5000<(∏z∈S,(1+5/(z:ℚ))) → a%32=16 → 48≤a →
  (3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧ 31∣n ∧ 223∣n ∧ 607∣n) →
  (∀q∈n.primeFactors, q<2100 → q∈({2,3,5,7,19,31,223,607}:Finset ℕ)) →
  (∀z∈S, z%3=2 → Even (v z)) → 65537∈S → 8192∣v 65537 →
  (∃t∈S, 65537<t ∧ t%16384=1 ∧ t∣65537^(v 65537)+1) →
  p∈S → p≠65537 → ∀ j m q : ℕ, j+1<16 → Odd m → v p=2^(j+1)*m →
  let B := p^(2^(j+1))+1
  65537^53∣B → q∈n.primeFactors → q≠65537 → 2100≤q →
  q∣B → Odd (B.factorization q) → 2^(j+2)∣q-1 →
  Even (B.factorization 65537) → q%3=1 → Odd (v q) →
  (n.primeFactors.filter (fun q => 2100≤q ∧ v q=1)).card≤K

/-- Count large simple primes when a repeated Pell witness absorbs
its odd multiplicity through the exponent or another component. -/
def H3 : Prop := ∃ K : ℕ, ∀ n : ℕ, ∀ S : Finset ℕ, ∀ p : ℕ,
  let v := n.factorization
  let a := padicValNat 2 n
  Erdos1052.IsUnitaryPerfect n → (∀z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n) →
  3≤S.card → S.card≤44 → (∀z∈S, 2101*S.card+6299≤4*z) →
  (∏z∈S,((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097 →
  5001/5000<(∏z∈S,(1+5/(z:ℚ))) → a%32=16 → 48≤a →
  (3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧ 31∣n ∧ 223∣n ∧ 607∣n) →
  (∀q∈n.primeFactors, q<2100 → q∈({2,3,5,7,19,31,223,607}:Finset ℕ)) →
  (∀z∈S, z%3=2 → Even (v z)) → 65537∈S → 8192∣v 65537 →
  (∃t∈S, 65537<t ∧ t%16384=1 ∧ t∣65537^(v 65537)+1) →
  p∈S → p≠65537 → ∀ j m q : ℕ, j+1<16 → Odd m → v p=2^(j+1)*m →
  let B := p^(2^(j+1))+1
  65537^53∣B → q∈n.primeFactors → q≠65537 → 2100≤q →
  q∣B → Odd (B.factorization q) → 2^(j+2)∣q-1 →
  (Odd (B.factorization 65537) → q%3=2) → q∈S → Even (v q) → (Odd (m.factorization q) ∨ ∃s∈n.primeFactors, s≠p ∧ Odd ((s^(v s)+1).factorization q)) →
  (n.primeFactors.filter (fun q => 2100≤q ∧ v q=1)).card≤K

open FermatPell

theorem largeRepeater {k z : ℕ} (card : 3≤k) (floor : 2101*k+6299≤4*z) : 2100≤z := by omega

theorem evenPositive {u : ℕ} (pos : 0<u) (parity : Even u) : 2≤u := by
  obtain ⟨v,h⟩ := parity
  omega

set_option maxHeartbeats 550000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H2_R1.H1 := by
  rintro ⟨K₁,b₁⟩ ⟨K₂,b₂⟩ ⟨K₃,b₃⟩
  obtain ⟨A,upper⟩ := countBound (max K₁ (max K₂ K₃))
  refine ⟨A,?_⟩
  intro n hn hns S spec hl thin h4 h3 h5 h7 h19 hN h16 h64 h31 allowed h223 h607 ha surplus h2 h32 hF h8192 hc direct
  intro above p ps notF supply high
  have pp := ((spec p).mp ps).1
  have pn : p∣n := (dvd_pow_self p (by decide : (2:ℕ)≠0)).trans ((spec p).mp ps).2.2
  have ph := Nat.mem_primeFactors.mpr ⟨pp,pn,hn.2.ne'⟩
  have ep := pp.factorization_pos_of_dvd hn.2.ne' pn
  have cs := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H2_R1.card_bound (fun z h => (hl z h).2) thin surplus
  have floor (z : ℕ) (h : z∈S) := thinFloor (fun t ht => (hl t ht).2) thin h
  have sm (q : ℕ) (h : q∈n.primeFactors) (lo : q<2100) : q∈({2,3,5,7,19,31,223,607}:Finset ℕ) := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using allowed q
      (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h) lo
  have parity := (hN S (Finset.Subset.refl S) (fun z h => ⟨((spec z).mp h).1,hl z h⟩) thin).2
  have fS := (spec 65537).mpr ⟨by norm_num,by decide,hF⟩
  have core := And.intro h3 (And.intro h5 (And.intro h7 (And.intro h19 (And.intro h31 (And.intro h223 h607)))))
  specialize b₁ n S p hn spec hc cs floor thin surplus h32 ha core sm parity fS h8192 direct ps notF
  specialize b₂ n S p hn spec hc cs floor thin surplus h32 ha core sm parity fS h8192 direct ps notF
  specialize b₃ n S p hn spec hc cs floor thin surplus h32 ha core sm parity fS h8192 direct ps notF
  have pl : 2100≤p := largeRepeater hc (floor p ps)
  have noSmall (r : ℕ) (rp : r.Prime) (nr : r≠2) (lo : r<128) : ¬r^2∣n :=
    fun d => (not_lt_of_ge (hl r ((spec r).mpr ⟨rp,nr,d⟩)).1) lo
  have sat3 {r : ℕ} (hr : r∈n.primeFactors) (ne : r≠5) := three_saturated hn (noSmall 3 (by decide) (by decide) (by decide)) h5
    (noSmall 5 (by decide) (by decide) (by decide)) hr ne
  have sat5 {r : ℕ} (hr : r∈n.primeFactors) (ne : r≠19) := five_saturated hn (noSmall 5 (by decide) (by decide) (by decide)) h19
    (noSmall 19 (by decide) (by decide) (by decide)) hr ne
  apply above.not_ge
  apply upper n S hn spec cs sm
  obtain ⟨j,m,m2,eu⟩ := Nat.exists_eq_pow_mul_and_not_dvd ep.ne' 2 (by decide)
  have om : Odd m := Nat.not_even_iff_odd.mp (fun ev => m2 ev.two_dvd)
  obtain ⟨jh,base⟩ := dyadic pp.one_lt om (eu ▸ supply) high
  cases j with
  | zero =>
    simp only [pow_zero,one_mul] at eu
    simp only [pow_zero,pow_one] at base
    have od : Odd (n.factorization p) := eu ▸ om
    have r := oddDestination ph pl od (sat3 ph (lt_of_lt_of_le (by decide : 5<2100) pl).ne')
    have low := oddQuotientBound (pp.odd_of_ne_two ((spec p).mp ps).2.1) ((by decide : Odd 65537).pow (n:=53))
      (by decide +kernel) r base
    exact (b₁ od base low (oddGraph hn ph (hl p ps).1 od sm)).trans (le_max_left ..)
  | succ j =>
    obtain ⟨q,qp,n2,nf,d,oddv,level,rare⟩ := evenWitness pp (hl p ps).1 base
    have qd : q∣p^n.factorization p+1 := d.trans (by rw [eu,pow_mul]; simpa only [one_pow] using om.nat_add_dvd_pow_add_pow (p^(2^(j+1))) 1)
    have qn := ((Nat.coprime_primes qp Nat.prime_two).mpr n2).dvd_of_dvd_mul_left (qd.trans (component_dvd hn ph))
    have qP := Nat.mem_primeFactors.mpr ⟨qp,qn,hn.2.ne'⟩
    have big : 2100≤q := by
      by_contra! lo
      have c := sm q qP lo
      have four : 4∣q-1 := (show (2:ℕ)^2∣2^(j+2) from pow_dvd_pow 2 (Nat.le_add_left 2 j)).trans level
      have unique : ∀t∈({2,3,5,7,19,31,223,607}:Finset ℕ), 4∣t-1 → t=5 := by decide +kernel
      have eq := unique q c four
      exact sat5 ph (lt_of_lt_of_le (by decide : 19<2100) pl).ne' (eq ▸ qd)
    rcases Nat.even_or_odd (n.factorization q) with ev|od
    · have pos := qp.factorization_pos_of_dvd hn.2.ne' qn
      have qS := (spec q).mpr ⟨qp,n2,(qp.pow_dvd_iff_le_factorization hn.2.ne').mpr
        (evenPositive pos ev)⟩
      have exitCases := (route hn ph qp n2 om eu d oddv).resolve_left (Nat.not_odd_iff_even.mpr ev)
      exact (b₃ j m q jh om eu base qP nf big d oddv level rare qS ev exitCases).trans ((le_max_right ..).trans (le_max_right ..))
    · have r := oddDestination qP big od (sat3 qP (lt_of_lt_of_le (by decide : 5<2100) big).ne')
      have parityF : Even ((p^(2^(j+1))+1).factorization 65537) := Nat.not_odd_iff_even.mp
        (fun h => (by decide : (1:ℕ)≠2) (r.symm.trans (rare h)))
      exact (b₂ j m q jh om eu base qP nf big d oddv level parityF r od).trans ((le_max_left ..).trans (le_max_right ..))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H2_R1_H1_R1
