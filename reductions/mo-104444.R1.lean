import OMAStatements.S_mo_104444

/-!
# Montgomery's short modular geometric progressions

Peter Montgomery asks for five integer lifts of a geometric progression modulo N
with height O(N^(2/3)) and nonzero integer Hankel determinant. For every ε > 0
this file proves a bound O_ε(N^(2/3+ε)) for all N ≥ 1. The denominator-free
explicit bound is 4 · 64⁶ · 729^ω(N) · N^(2/3), where ω counts distinct prime
factors. It gives the requested exponent uniformly on all moduli with at most k
distinct prime factors for each fixed k, including all semiprimes. A separate
lower bound N² ≤ 6 B³ holds for every admissible progression of height B.

Here is the reason the factor count enters. The units modulo N have at most
3^ω(N) classes modulo cubes. Two sufficiently small primes from the same
class give a positive integer A that is a modular cube and a rational noncube.
If r³ = A mod N, simultaneous approximation to r and r² in a square grid
produces three small initial lifts q,t,u. The last two lifts can be taken to be
Aq and At. The determinant is the negative of a cubic norm, and an elementary
integer identity proves it is nonzero. Chebyshev's lower bound for the number
of primes and the bound D^ω(N) = O_ε(N^ε) make the estimates uniform.

Two more explicit constructions give the catalog exponent near cubes and for
products of three comparable pairwise-coprime factors. The latter combines the
ratios 0, 1 and −1 by CRT and has determinant 4 N². Two residual claims split
the remaining moduli according to whether they have a divisor in the middle
range [N^(1/3), N^(2/3)]. Both residual claims exclude all moduli with at most
two distinct prime divisors. The constant-uniform claim at exponent 2/3 on
all composite moduli remains open.

Montgomery's question is https://mathoverflow.net/questions/104444 . Koo, Jo
and Kwon discuss the base four-term construction at https://eprint.iacr.org/2011/292 .
The catalog statement is by @mradon1337. @i-kacba's desk note discusses a
different conditional construction from Coxon's paper.
-/

namespace MO104444
open OMA.S_mo_104444

/-- An arbitrary last lift works. The fourth entry has one wrap, and the
integer Hankel determinant is independent of which lift of the fifth is chosen. -/
theorem certificate (N : ℕ) (m q k : ℤ) :
    let a : Fin 5 → ℤ := ![q, q*m, q*m^2, q*(m^3-N), q*m^4-k*N]
    (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i : ℕ)) ∧
      hankelDet a = -q^3 * (N : ℤ)^2 := by
  dsimp only
  constructor
  · refine ⟨(q : ZMod N), (m : ZMod N), ?_⟩
    intro i
    fin_cases i <;> simp [Matrix.cons_val, Fin.isValue]
  · simp [hankelDet, Matrix.det_fin_three, Matrix.cons_val, Fin.isValue]
    ring

/-- Row differences at the common ratio make both of the first two rows
multiples of the modulus, so its square divides the integer determinant. -/
theorem det_divisibility (N : ℕ) (a : Fin 5 → ℤ)
    (gp : ∃ c m : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*m^(i : ℕ)) :
    (N : ℤ)^2 ∣ hankelDet a := by
  obtain ⟨c,r,h⟩ := gp
  let m : ℤ := ZMod.cast r
  have hm : (m : ZMod N) = r := ZMod.intCast_zmod_cast r
  have step (j k : Fin 5) (next : (k : ℕ) = j.val+1) :
      (N : ℤ) ∣ a k - m*a j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hm,h,h,next,pow_succ]
    ring
  obtain ⟨x0,h0⟩ := step 0 1 (by decide)
  obtain ⟨x1,h1⟩ := step 1 2 (by decide)
  obtain ⟨x2,h2⟩ := step 2 3 (by decide)
  obtain ⟨x3,h3⟩ := step 3 4 (by decide)
  use x3*x1*a 0 + x2*x0*a 2 + x1*x2*a 1 - x1*x1*a 2 - x2*x2*a 0 - x3*x0*a 1
  simp [hankelDet,Matrix.det_fin_three,Matrix.cons_val]
  rw [sub_eq_iff_eq_add.mp h3,sub_eq_iff_eq_add.mp h2,sub_eq_iff_eq_add.mp h1,
    sub_eq_iff_eq_add.mp h0]
  ring

end MO104444

namespace MO104444
open OMA.S_mo_104444

/-- Transfer the five ordinary absolute-value estimates on the explicit lifts. -/
theorem bounded_certificate {N : ℕ} (hn : 0 < N) {m q k : ℤ} (hq : q ≠ 0) {B : ℝ}
    (b0 : |(q : ℝ)| ≤ B) (b1 : |(q : ℝ)*m| ≤ B)
    (b2 : |(q : ℝ)*m^2| ≤ B) (b3 : |(q : ℝ)*(m^3-N)| ≤ B)
    (b4 : |(q : ℝ)*m^4-k*N| ≤ B) :
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i : ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ B) ∧ hankelDet a ≠ 0 := by
  let a : Fin 5 → ℤ := ![q,q*m,q*m^2,q*(m^3-N),q*m^4-k*N]
  have h := certificate N m q k
  refine ⟨a,h.1,?_,?_⟩
  · intro i
    fin_cases i <;> simp only [a] <;> push_cast <;> assumption
  · have positive : (N : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [show hankelDet a = _ from h.2]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hq)) (pow_ne_zero _ positive)

end MO104444

namespace MO104444
open OMA.S_mo_104444

/-- Every integral height bound B on a nonsingular five-term geometric
progression must satisfy N² ≤ 6 B³. This gives the lower exponent 2/3. -/
theorem necessary_height (N : ℕ) (a : Fin 5 → ℤ) {B : ℤ}
    (gp : ∃ c m : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*m^(i:ℕ))
    (bounds : ∀ i, |a i| ≤ B) (nonzero : hankelDet a ≠ 0) : (N:ℤ)^2 ≤ 6*B^3 := by
  have div := det_divisibility N a gp
  have le := Int.le_of_dvd (abs_pos.mpr nonzero) ((dvd_abs _ _).mpr div)
  have nonneg : 0 ≤ B := (abs_nonneg (a 0)).trans (bounds 0)
  have product (i j k : Fin 5) : -(B^3) ≤ a i*a j*a k ∧ a i*a j*a k ≤ B^3 := by
    apply abs_le.mp
    rw [abs_mul,abs_mul]
    calc |a i| * |a j| * |a k| ≤ B*B*B := by gcongr <;> first | apply bounds | positivity
         _ = _ := by ring
  have total : |hankelDet a| ≤ 6*B^3 := by
    simp [hankelDet, Matrix.det_fin_three,Matrix.cons_val,abs_le]
    constructor <;> linarith only [(product 4 2 0).1,(product 4 2 0).2,
      (product 4 1 1).1,(product 4 1 1).2,(product 3 3 0).1,(product 3 3 0).2,
      (product 3 1 2).1,(product 3 1 2).2,(product 2 3 1).1,(product 2 3 1).2,
      (product 2 2 2).1,(product 2 2 2).2]
  exact le.trans total

end MO104444

namespace MO104444
open OMA.S_mo_104444

/-- For every positive modulus, a multiplier supplied by Dirichlet approximation
bounds all five entries by 3 N^(5/6) while the determinant stays nonzero. -/
theorem general_upper (N : ℕ) (hn : 0 < N) :
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i : ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ 3*(N:ℝ)^((5:ℝ)/6)) ∧ hankelDet a ≠ 0 := by
  let w : ℝ := (N : ℝ)^((1:ℝ)/6)
  have npos : 0 < (N : ℝ) := by exact_mod_cast hn
  have n1 : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have w1 : 1 ≤ w := Real.one_le_rpow n1 (by norm_num)
  have w0 : 0 ≤ w := by linarith
  have power (j : ℕ) : w^j = (N:ℝ)^(((1:ℝ)/6)*j) :=
    (Real.rpow_mul_natCast npos.le _ j).symm
  have w6 : w^6 = N := by rw [power]; norm_num
  have w5 : w^5 = (N:ℝ)^((5:ℝ)/6) := by rw [power]; norm_num
  let m : ℕ := ⌊w^2⌋₊
  let Q : ℕ := ⌊w⌋₊
  have hm : (m:ℝ) ≤ w^2 := Nat.floor_le (sq_nonneg w)
  have hm1 : w^2 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have m0 : 0 ≤ (m:ℝ) := by positivity
  have Qpos : 0 < Q := Nat.floor_pos.mpr w1
  have hQ : (Q:ℝ) ≤ w := Nat.floor_le w0
  have hQ1 : w < (Q:ℝ)+1 := Nat.lt_floor_add_one _
  have m2 : (m:ℝ)^2 ≤ w^4 := by
    calc _ ≤ (w^2)^2 := by gcongr
         _ = _ := by ring
  have m3 : (m:ℝ)^3 ≤ N := by
    calc _ ≤ (w^2)^3 := by gcongr
         _ = w^6 := by ring
         _ = _ := w6
  have diff : |(m:ℝ)^3 - N| ≤ 3*w^4 := by
    rw [abs_of_nonpos (sub_nonpos.mpr m3), ← w6]
    have mid : w^2*(m:ℝ) ≤ w^4 := by
      calc _ ≤ w^2*w^2 := by gcongr
           _ = _ := by ring
    calc
      _ = (w^2-m)*(w^4+w^2*m+(m:ℝ)^2) := by ring
      _ ≤ 1*(w^4+w^4+w^4) := by gcongr <;> linarith
      _ = _ := by ring
  obtain ⟨k,q,hq,hqQ,approx⟩ := Real.exists_int_int_abs_mul_sub_le ((m:ℝ)^4 / N) Qpos
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq
  have qw : (q:ℝ) ≤ w := le_trans (by exact_mod_cast hqQ) hQ
  have last : |(q:ℝ)*m^4 - k*N| ≤ w^5 := by
    calc
      _ = |(q:ℝ)*((m:ℝ)^4/N)-k| * N := by
        calc
          _ = |((q:ℝ)*((m:ℝ)^4/N)-k)*N| := by congr 1; field_simp
          _ = _ := by rw [abs_mul,abs_of_pos npos]
      _ ≤ (1/((Q:ℝ)+1))*N := by gcongr
      _ ≤ w^5 := by
        rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
        calc (N:ℝ) = w^5*w := by rw [← w6]; ring
             _ ≤ _ := by gcongr
  rw [← w5]
  apply bounded_certificate (m := (m:ℤ)) (q := q) (k := k) hn hq.ne' <;> push_cast
  · rw [abs_of_pos qp]
    calc (q:ℝ) ≤ w^1 := by simpa using qw
         _ ≤ w^5 := pow_le_pow_right₀ w1 (by decide)
         _ ≤ _ := by nlinarith [show 0 ≤ w^5 by positivity]
  · rw [abs_of_nonneg (by positivity)]
    calc (q:ℝ)*m ≤ w*w^2 := by gcongr
         _ = w^3 := by ring
         _ ≤ w^5 := pow_le_pow_right₀ w1 (by decide)
         _ ≤ _ := by nlinarith [show 0 ≤ w^5 by positivity]
  · rw [abs_of_nonneg (by positivity)]
    calc (q:ℝ)*m^2 ≤ w*w^4 := by gcongr
         _ ≤ _ := by nlinarith [show 0 ≤ w^5 by positivity]
  · rw [abs_mul,abs_of_pos qp]
    calc (q:ℝ)*_ ≤ w*(3*w^4) := by gcongr
         _ = _ := by ring
  · exact last.trans (by nlinarith [show 0 ≤ w^5 by positivity])

end MO104444

namespace MO104444
open OMA.S_mo_104444

/-- Both sides of any perfect cube admit the sharp exponent in a window
of radius equal to its cube root. -/
theorem near_cube (N m : ℕ) (hn : 0 < N) (close : |(m:ℤ)^3-N| ≤ m) :
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i : ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ 4*(N:ℝ)^((2:ℝ)/3)) ∧ hankelDet a ≠ 0 := by
  let x : ℝ := (N:ℝ)^((1:ℝ)/3)
  have npos : 0 < (N:ℝ) := by exact_mod_cast hn
  have n1 : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have x1 : 1 ≤ x := Real.one_le_rpow n1 (by norm_num)
  have x0 : 0 ≤ x := by linarith
  have power (j : ℕ) : x^j = (N:ℝ)^(((1:ℝ)/3)*j) :=
    (Real.rpow_mul_natCast npos.le _ j).symm
  have x3 : x^3 = N := by rw [power]; norm_num
  have x2 : x^2 = (N:ℝ)^((2:ℝ)/3) := by rw [power]; norm_num
  have near : |(m:ℝ)^3-N| ≤ m := by exact_mod_cast close
  have m0 : 0 ≤ (m:ℝ) := by positivity
  have mx : (m:ℝ) ≤ 2*x := by
    by_contra! lo
    have cube := pow_lt_pow_left₀ lo (by positivity : 0≤2*x) (by decide : 3≠0)
    have bound := (abs_le.mp near).2
    have small : (m:ℝ) ≤ (m:ℝ)^3/2 := by
      nlinarith [mul_nonneg m0 (mul_nonneg (show 0 ≤ (m:ℝ)-2 by linarith) (show 0 ≤ (m:ℝ)+2 by linarith))]
    nlinarith [x3, show 0 < x^3 by positivity]
  have mx2 : (m:ℝ)^2 ≤ 4*x^2 := by
    calc _ ≤ (2*x)^2 := by gcongr
         _ = _ := by ring
  have bound : (m:ℝ) ≤ 4*x^2 := by nlinarith [sq_nonneg (x-1)]
  rw [← x2]
  apply bounded_certificate (m := (m:ℤ)) (q := 1) (k := (m:ℤ)) hn (by norm_num) <;> push_cast <;> norm_num
  · nlinarith [sq_nonneg (x-1)]
  · simpa [abs_of_nonneg m0] using bound
  · simpa using mx2
  · exact near.trans bound
  · calc
      _ = |(m:ℝ)*((m:ℝ)^3-N)| := by congr 1; ring
      _ = (m:ℝ)*|(m:ℝ)^3-N| := by rw [abs_mul,abs_of_nonneg m0]
      _ ≤ (m:ℝ)*m := by gcongr
      _ ≤ _ := by nlinarith [mx2]

end MO104444

namespace MO104444
open OMA.S_mo_104444

/-- Coprime factors with comparably sized complementary products give the
optimal exponent. The three local ratios are zero, one and negative one. -/
theorem triple (u v w : ℕ) (uv : u.Coprime v) (uw : u.Coprime w) (vw : v.Coprime w) :
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod (u*v*w), ∀ i : Fin 5, (a i : ZMod (u*v*w)) = c*r^(i:ℕ)) ∧
      (∀ i : Fin 5, |a i| ≤ (u:ℤ)*v+u*w+v*w) ∧ hankelDet a = 4*((u:ℤ)*v*w)^2 := by
  let e := ZMod.chineseRemainder (Nat.coprime_mul_iff_left.mpr ⟨uw,vw⟩)
  let f := ZMod.chineseRemainder uv
  let r : ZMod (u*v*w) := e.symm (f.symm (0,1),-1)
  let a : Fin 5 → ℤ := ![(u:ℤ)*v+u*w+v*w,(u:ℤ)*w-u*v,(u:ℤ)*w+u*v,(u:ℤ)*w-u*v,(u:ℤ)*w+u*v]
  let t0 : ZMod (u*v*w) →+* ZMod u := ((RingHom.fst _ _).comp f.toRingHom).comp ((RingHom.fst _ _).comp e.toRingHom)
  let t1 : ZMod (u*v*w) →+* ZMod v := ((RingHom.snd _ _).comp f.toRingHom).comp ((RingHom.fst _ _).comp e.toRingHom)
  let t2 : ZMod (u*v*w) →+* ZMod w := (RingHom.snd _ _).comp e.toRingHom
  have h0 : t0 r = 0 := by simp [t0,r]
  have h1 : t1 r = 1 := by simp [t1,r]
  have h2 : t2 r = -1 := by simp [t2,r]
  refine ⟨a, ⟨(a 0 : ZMod (u*v*w)),r,?_⟩,?_,?_⟩
  · intro i
    apply e.injective
    apply Prod.ext
    · apply f.injective
      apply Prod.ext
      · change t0 (a i : ZMod (u*v*w)) = t0 (_*_)
        rw [map_mul,map_pow,h0,map_intCast,map_intCast]
        fin_cases i <;> norm_num [a,Matrix.cons_val]
      · change t1 (a i : ZMod (u*v*w)) = t1 (_*_)
        rw [map_mul,map_pow,h1,map_intCast,map_intCast]
        fin_cases i <;> norm_num [a,Matrix.cons_val]
    · change t2 (a i : ZMod (u*v*w)) = t2 (_*_)
      rw [map_mul,map_pow,h2,map_intCast,map_intCast]
      fin_cases i <;> norm_num [a,Matrix.cons_val] <;> ring
  · intro i
    have huv : 0 ≤ (u:ℤ)*v := by positivity
    have huw : 0 ≤ (u:ℤ)*w := by positivity
    have hvw : 0 ≤ (v:ℤ)*w := by positivity
    fin_cases i <;> simp [a,Matrix.cons_val,abs_le] <;> omega
  · simp [a,hankelDet,Matrix.det_fin_three,Matrix.cons_val]
    ring

end MO104444

namespace MO104444
open OMA.S_mo_104444

/-- The cubic norm cannot vanish when A is not a rational cube and q is
nonzero. The two eliminations produce a putative cube root with nonzero
denominator, entirely over the integers. -/
theorem cubic_norm_ne {A q t u : ℤ} (hq : q ≠ 0)
    (noncube : ∀ x y : ℤ, y ≠ 0 → x^3 ≠ A*y^3) :
    u^3 + A*t^3 + A^2*q^3 - 3*A*q*t*u ≠ 0 := by
  intro zero
  let b := A*q^2-u*t
  let d := t^2-u*q
  by_cases dz : d = 0
  · have du : u*q=t^2 := by dsimp [d] at dz; linarith
    have vanish : (A*q^3-t^3)^2=0 := by
      calc
        _ = (u*q)^3+A*t^3*q^3+A^2*q^6 - 3*A*q^3*t*(u*q) := by rw [du]; ring
        _ = q^3*(u^3 + A*t^3 + A^2*q^3 - 3*A*q*t*u) := by ring
        _ = 0 := by rw [zero,mul_zero]
    have h := eq_zero_of_pow_eq_zero vanish
    apply noncube t q hq
    linarith
  · apply noncube b d dz
    have identity : b^3 - A*d^3 = (A*q^3-t^3)*(u^3+A*t^3+A^2*q^3-3*A*q*t*u) := by
      dsimp [b,d]; ring
    rw [zero,mul_zero] at identity
    linarith

/-- If a bounded rational noncube A has a modular cube root r, three
small initial lifts determine a nonsingular five-term progression with
height increased by a factor of at most max(1, |A|). -/
theorem cubic_lifts (N : ℕ) (A q t u : ℤ) (r : ZMod N) (root : r^3 = (A:ZMod N))
    (hq : q ≠ 0) (ht : (t:ZMod N) = q*r) (hu : (u:ZMod N) = q*r^2)
    (noncube : ∀ x y : ℤ, y ≠ 0 → x^3 ≠ A*y^3) {B : ℤ}
    (bq : |q| ≤ B) (bt : |t| ≤ B) (bu : |u| ≤ B) :
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i:ℕ)) ∧
      (∀ i : Fin 5, |a i| ≤ max 1 |A| * B) ∧ hankelDet a ≠ 0 := by
  let a : Fin 5 → ℤ := ![q,t,u,A*q,A*t]
  have four : r^4 = (A:ZMod N)*r := by rw [show 4 = (3:ℕ)+1 by decide,pow_succ,root]
  refine ⟨a,⟨q,r,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> simp [a,Matrix.cons_val,ht,hu,root,four] <;> ring
  · intro i
    have b0 : 0 ≤ B := (abs_nonneg q).trans bq
    have base : B ≤ max 1 |A| * B := by
      calc _ = 1*B := by ring
           _ ≤ _ := by gcongr; exact le_max_left _ _
    have mult (x : ℤ) (hx : |x| ≤ B) : |A*x| ≤ max 1 |A| * B := by
      rw [abs_mul]
      gcongr; exact le_max_right _ _
    fin_cases i <;> first | exact bq.trans base | exact bt.trans base | exact bu.trans base | exact mult q bq | exact mult t bt
  · have det : hankelDet a = -(u^3+A*t^3+A^2*q^3-3*A*q*t*u) := by
      simp [a,hankelDet,Matrix.det_fin_three,Matrix.cons_val]; ring
    exact det.symm ▸ neg_ne_zero.mpr (cubic_norm_ne hq noncube)

end MO104444

namespace MO104444
open OMA.S_mo_104444

/-- Two-dimensional simultaneous approximation in the residue square.
The grid has L² cells, each of side L², and N ≤ L³. -/
theorem simultaneous (N L : ℕ) (hn : 0 < N) (hL : 0 < L) (size : N ≤ L^3)
    (r : ZMod N) : ∃ q t u : ℤ, q ≠ 0 ∧ |q| ≤ (L:ℤ)^2 ∧ |t| ≤ (L:ℤ)^2 ∧
      |u| ≤ (L:ℤ)^2 ∧ (t:ZMod N)=q*r ∧ (u:ZMod N)=q*r^2 := by
  haveI : NeZero N := ⟨hn.ne'⟩
  let side := L^2
  have sidepos : 0 < side := pow_pos hL _
  let slot (z : ZMod N) : Fin L := ⟨z.val / side, (Nat.div_lt_iff_lt_mul sidepos).2 (by
    calc z.val < N := z.val_lt
         _ ≤ L^3 := size
         _ = L*side := by dsimp [side]; ring)⟩
  let box (i : Fin (side+1)) := (slot ((i:ℕ)*r), slot ((i:ℕ)*r^2))
  have collision : ¬Function.Injective box := by
    intro inj
    have h := Fintype.card_le_of_injective box inj
    simp [side, pow_two] at h
  obtain ⟨i,j,same,diff⟩ := Function.not_injective_iff.mp collision
  have close {x y : ZMod N} (h : slot x = slot y) : |(x.val:ℤ)-y.val| ≤ (side:ℤ) := by
    have hdiv : x.val / side = y.val / side := congrArg Fin.val h
    have hx := Nat.mod_add_div x.val side
    have hy := Nat.mod_add_div y.val side
    rw [hdiv] at hx
    have xm := Nat.mod_lt x.val sidepos
    have ym := Nat.mod_lt y.val sidepos
    rw [abs_le]
    omega
  let q : ℤ := (i.val:ℤ)-j.val
  let t : ℤ := (((i:ℕ)*r).val:ℤ)-((j:ℕ)*r).val
  let u : ℤ := (((i:ℕ)*r^2).val:ℤ)-((j:ℕ)*r^2).val
  refine ⟨q,t,u,?_,?_,?_,?_,?_,?_⟩
  · intro eq
    apply diff
    apply Fin.ext
    dsimp [q] at eq
    omega
  · have hi := i.isLt
    have hj := j.isLt
    have bound : |q| ≤ (side:ℤ) := by dsimp [q]; rw [abs_le]; omega
    exact_mod_cast bound
  · simpa only [t,side,Nat.cast_pow] using close (congrArg Prod.fst same)
  · simpa only [u,side,Nat.cast_pow] using close (congrArg Prod.snd same)
  · dsimp [t,q]; push_cast; simp [sub_mul]
  · dsimp [u,q]; push_cast; simp [sub_mul]

/-- A bounded cubic nonresidue over ℚ that has a cube root modulo N
suffices for the optimal exponent, with an explicit uniform constant. -/
theorem sharp_from_cubic (N : ℕ) (hn : 0 < N) (A : ℤ) (r : ZMod N)
    (root : r^3=(A:ZMod N)) (noncube : ∀ x y : ℤ, y ≠ 0 → x^3 ≠ A*y^3) :
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i:ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ (4*max 1 |(A:ℝ)|)*(N:ℝ)^((2:ℝ)/3)) ∧ hankelDet a ≠ 0 := by
  let x : ℝ := (N:ℝ)^((1:ℝ)/3)
  have npos : 0 < (N:ℝ) := by exact_mod_cast hn
  have n1 : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have x1 : 1 ≤ x := Real.one_le_rpow n1 (by norm_num)
  have x0 : 0 < x := by linarith
  have power (j : ℕ) : x^j = (N:ℝ)^(((1:ℝ)/3)*j) :=
    (Real.rpow_mul_natCast npos.le _ j).symm
  have x3 : x^3 = N := by rw [power]; norm_num
  have x2 : x^2 = (N:ℝ)^((2:ℝ)/3) := by rw [power]; norm_num
  let L : ℕ := ⌈x⌉₊
  have low : x ≤ (L:ℝ) := Nat.le_ceil _
  have up : (L:ℝ) ≤ 2*x := by
    calc (L:ℝ) ≤ x+1 := (Nat.ceil_lt_add_one x0.le).le
         _ ≤ _ := by linarith
  have size : N ≤ L^3 := by
    have real : (N:ℝ) ≤ (L:ℝ)^3 := by rw [← x3]; gcongr
    exact_mod_cast real
  have Lpos : 0 < L := Nat.ceil_pos.mpr x0
  obtain ⟨q,t,u,hq,bq,bt,bu,ht,hu⟩ := simultaneous N L hn Lpos size r
  obtain ⟨a,gp,bound,nz⟩ := cubic_lifts N A q t u r root hq ht hu noncube bq bt bu
  refine ⟨a,gp,fun i => ?_,nz⟩
  rw [← x2]
  calc (|a i|:ℝ) ≤ max 1 |(A:ℝ)| * (L:ℝ)^2 := by exact_mod_cast bound i
       _ ≤ max 1 |(A:ℝ)| * (2*x)^2 := by gcongr
       _ = _ := by ring

end MO104444

namespace MO104444

/-- The cube kernel embeds into the product of the local cube kernels. -/
theorem cube_kernel_product {G H K : Type*} [CommGroup G] [CommGroup H] [CommGroup K]
    [Finite H] [Finite K] (e : G ≃* H × K) :
    Nat.card (powMonoidHom 3 : G →* G).ker ≤
      Nat.card (powMonoidHom 3 : H →* H).ker * Nat.card (powMonoidHom 3 : K →* K).ker := by
  let toPair (x : (powMonoidHom 3 : G →* G).ker) :
      (powMonoidHom 3 : H →* H).ker × (powMonoidHom 3 : K →* K).ker := by
    have h : (x:G)^3=1 := x.property
    have mapped : (e (x:G))^3 = 1 := by rw [←map_pow,h,map_one]
    exact ⟨⟨(e x).1,congrArg Prod.fst mapped⟩,⟨(e x).2,congrArg Prod.snd mapped⟩⟩
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective toPair
  intro x y h
  apply Subtype.ext
  apply e.injective
  exact Prod.ext (congrArg (fun z => z.1.val) h) (congrArg (fun z => z.2.val) h)

/-- The quotient of the units modulo N by cubes has at most
3^(number of distinct prime factors of N) elements. -/
theorem cube_class_count (N : ℕ) (hn : 0 < N) :
    (powMonoidHom 3 : (ZMod N)ˣ →* (ZMod N)ˣ).range.index ≤ 3^N.primeFactors.card := by
  haveI : NeZero N := ⟨hn.ne'⟩
  rw [Subgroup.index_range]
  suffices general : ∀ M : ℕ, 0<M → Nat.card (powMonoidHom 3 : (ZMod M)ˣ →* (ZMod M)ˣ).ker ≤
      3^M.primeFactors.card by exact general N hn
  apply Nat.recOnPosPrimePosCoprime
  · intro p e hp he _
    rw [Nat.primeFactors_pow p he.ne',hp.primeFactors,Finset.card_singleton,pow_one]
    haveI : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
    by_cases two : p=2
    · subst p
      obtain e|e := e
      · omega
      let G := (ZMod (2^(e+1)))ˣ
      have card : Nat.card G = 2^e := by
        rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime_pow_succ Nat.prime_two]
        simp
      have cop : (Nat.card G).Coprime 3 := by rw [card]; exact (by decide : Nat.Coprime 2 3).pow_left _
      have inj : Function.Injective (powMonoidHom 3 : G →* G) := (powCoprime cop).injective
      have kk := (MonoidHom.ker_eq_bot_iff _).mpr inj
      rw [kk]
      simp
    · haveI := ZMod.isCyclic_units_of_prime_pow p hp two e
      rw [IsCyclic.card_powMonoidHom_ker]
      exact Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
  · omega
  · intro _
    simp [Nat.card_eq_fintype_card]
  · intro a b ha hb co iha ihb _
    haveI : NeZero a := ⟨by omega⟩
    haveI : NeZero b := ⟨by omega⟩
    let e := (Units.mapEquiv (ZMod.chineseRemainder co).toMulEquiv).trans .prodUnits
    rw [Nat.primeFactors_mul (by omega) (by omega), Finset.card_union_of_disjoint co.disjoint_primeFactors,pow_add]
    exact (cube_kernel_product e).trans (Nat.mul_le_mul (iha (by omega)) (ihb (by omega)))

end MO104444

namespace MO104444
open OMA.S_mo_104444

/-- Distinct primes with exponents one and two give a rational noncube:
the valuation at the first prime is one modulo three. -/
theorem two_primes_noncube {p z : ℕ} (hp : p.Prime) (hz : z.Prime) (distinct : p ≠ z)
    (x y : ℤ) (hy : y ≠ 0) : x^3 ≠ (p:ℤ)*z^2*y^3 := by
  intro eq
  have hy0 : y.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy
  have h : x.natAbs^3 = p*z^2*y.natAbs^3 := by simpa [Int.natAbs_mul] using congrArg Int.natAbs eq
  have hx0 : x.natAbs ≠ 0 := by
    intro z0
    rw [z0] at h
    have positive := mul_pos (mul_pos hp.pos (pow_pos hz.pos 2)) (pow_pos (Nat.pos_of_ne_zero hy0) 3)
    omega
  have hz0 := Nat.factorization_eq_zero_of_not_dvd (show ¬p∣z from fun d => distinct ((Nat.prime_dvd_prime_iff_eq hp hz).mp d))
  have f := congrArg (fun n : ℕ => n.factorization p) h
  simp [Nat.factorization_mul (mul_ne_zero hp.ne_zero (pow_ne_zero 2 hz.ne_zero)) (pow_ne_zero 3 hy0),
    Nat.factorization_mul hp.ne_zero (pow_ne_zero 2 hz.ne_zero), Nat.factorization_pow,
    hp.factorization_self,hz0] at f
  omega

/-- If enough primes lie below M, two coprime-to-N primes fall into the
same cubic residue class. Their product with exponents one and two supplies
both the modular cube and the rational noncube at height at most M³. -/
theorem small_cubic_witness (N M : ℕ) (hn : 0 < N)
    (enough : 3^N.primeFactors.card + N.primeFactors.card < M.primeCounting) :
    ∃ A : ℕ, 0 < A ∧ A ≤ M^3 ∧ (∃ r : ZMod N, r^3 = A) ∧
      ∀ x y : ℤ, y ≠ 0 → x^3 ≠ (A:ℤ)*y^3 := by
  classical
  haveI : NeZero N := ⟨hn.ne'⟩
  let S := (Nat.primesLE M) \ N.primeFactors
  have plenty : 3^N.primeFactors.card < S.card := by
    have h : (Nat.primesLE M).card ≤ S.card + N.primeFactors.card := by
      calc _ ≤ (S ∪ N.primeFactors).card := Finset.card_le_card (by
             intro j hj
             by_cases used : j∈N.primeFactors
             · exact Finset.mem_union_right _ used
             · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj,used⟩))
           _ ≤ _ := Finset.card_union_le _ _
    rw [Nat.primesLE_card_eq_primeCounting] at h
    omega
  have facts (p : S) : p.val.Prime ∧ p.val ≤ M ∧ p.val.Coprime N := by
    obtain ⟨inP,notP⟩ := Finset.mem_sdiff.mp p.property
    have prime := Nat.prime_of_mem_primesLE inP
    exact ⟨prime,(Nat.mem_primesLE.mp inP).1,prime.coprime_iff_not_dvd.mpr
      (fun d => notP (Nat.mem_primeFactors.mpr ⟨prime,d,hn.ne'⟩))⟩
  let G := (ZMod N)ˣ
  let H := (powMonoidHom 3 : G →* G).range
  let unit (p : S) : G := ZMod.unitOfCoprime p.val (facts p).2.2
  let cls (p : S) : G ⧸ H := QuotientGroup.mk (unit p)
  have collision : ¬ Function.Injective cls := by
    intro inj
    have bound := Nat.card_le_card_of_injective cls inj
    have cq : Nat.card (G ⧸ H) = H.index := rfl
    rw [cq,Nat.card_eq_fintype_card,Fintype.card_coe] at bound
    exact (not_le_of_gt plenty) (bound.trans (cube_class_count N hn))
  obtain ⟨x,y,same,neq⟩ := Function.not_injective_iff.mp collision
  have inH : (unit x)⁻¹ * unit y ∈ H := QuotientGroup.eq.mp same
  obtain ⟨v,hv⟩ := inH
  have root : (v*(unit x))^3 = (unit y)*(unit x)^2 := by
    rw [mul_pow,show v^3=(unit x)⁻¹*unit y from hv]
    calc
      _ = unit y*(unit x)^2*((unit x)⁻¹*unit x) := by rw [pow_succ (unit x) 2]; ac_rfl
      _ = _ := by simp
  refine ⟨y.val*x.val^2, mul_pos (facts y).1.pos (pow_pos (facts x).1.pos 2),?_,?_,?_⟩
  · calc _ ≤ M*M^2 := by gcongr <;> exact (facts _).2.1
         _ = _ := by ring
  · refine ⟨((v*unit x : G) : ZMod N),?_⟩
    let valG : G →* ZMod N := Units.coeHom _
    have rr := congrArg valG root
    change valG ((v*unit x)^3) = valG (unit y*(unit x)^2) at rr
    rw [map_pow,map_mul valG (unit y),map_pow] at rr
    change ((v*unit x : G):ZMod N)^3 = ((unit y:G):ZMod N) * ((unit x:G):ZMod N)^2 at rr
    have ev (p : S) : ((unit p:G):ZMod N) = p.val := ZMod.coe_unitOfCoprime _ _
    rw [ev,ev] at rr
    push_cast
    exact rr
  · intro q t ht
    exact_mod_cast two_primes_noncube (facts y).1 (facts x).1 (fun h => neq (Subtype.ext h.symm)) q t ht

end MO104444

namespace MO104444

/-- A convenient explicit weak form of the Chebyshev lower bound. -/
theorem enough_primes (k : ℕ) : k < ((16*(k+1))^2).primeCounting := by
  let l : ℕ := 16*(k+1)
  have l1 : 1 ≤ (l:ℝ) := by exact_mod_cast (show 1 ≤ l by dsimp [l]; omega)
  have lpos : 0 < (l:ℝ) := by linarith
  have log2 : 1/2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢; linarith
  have ln : Real.log ((l:ℝ)^2) ≤ 2*l := by
    rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]; nlinarith [Real.log_le_sub_one_of_pos lpos]
  have ln1 : Real.log ((l:ℝ)^2+1) ≤ 2*((l:ℝ)+1) := by
    calc _ ≤ Real.log (((l:ℝ)+1)^2) := Real.log_le_log (by positivity) (by nlinarith)
         _ ≤ _ := by rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]; nlinarith [Real.log_le_sub_one_of_pos (by positivity : 0<(l:ℝ)+1)]
  have positive : 0 < Real.log ((l:ℝ)^2) := Real.log_pos (by dsimp [l]; push_cast; nlinarith [show 0≤(k:ℝ) by positivity])
  have cheb := Chebyshev.pi_ge (l^2)
  push_cast at cheb
  have low := (div_le_iff₀ positive).mp cheb
  by_contra! bound
  have kr : ((l^2).primeCounting:ℝ) ≤ k := by exact_mod_cast bound
  have up : ((l^2).primeCounting:ℝ)*Real.log ((l:ℝ)^2) ≤ k*(2*l) := by gcongr
  have lower := mul_le_mul_of_nonneg_left log2 (sq_nonneg (l:ℝ))
  dsimp [l] at lower low ln1 up
  push_cast at lower low ln1 up
  nlinarith [show 0 ≤ (k:ℝ)^2 by positivity,show 0 ≤ (k:ℝ) by positivity]

/-- For every fixed D and every positive epsilon, the weight D^ω(N)
is at most a constant times N^epsilon. Split distinct prime divisors
at a fixed threshold; the product of all the larger primes divides N. -/
theorem prime_factor_weight (D ε : ℝ) (D1 : 1≤D) (e : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 0<N → D^N.primeFactors.card ≤ C*(N:ℝ)^ε := by
  classical
  have eventually := ((tendsto_rpow_atTop e).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop D
  obtain ⟨M,large⟩ := Filter.eventually_atTop.mp eventually
  have threshold : D ≤ (M:ℝ)^ε := large M le_rfl
  have d0 : 0<D := by linarith
  refine ⟨D^M,pow_pos d0 _,?_⟩
  intro N hn
  let small := N.primeFactors.filter (fun p => p<M)
  let big := N.primeFactors.filter (fun p => ¬p<M)
  have count : small.card+big.card=N.primeFactors.card := Finset.card_filter_add_card_filter_not _
  have cap : small.card ≤ M := by
    calc _ ≤ (Finset.range M).card := Finset.card_le_card (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
         _ = M := Finset.card_range _
  have prod : M^big.card ≤ N := by
    calc _ = ∏ _p ∈ big,M := by simp
         _ ≤ ∏ p ∈ big,p := Finset.prod_le_prod' (fun p hp => by simpa using (Finset.mem_filter.mp hp).2)
         _ ≤ N := Nat.le_of_dvd hn ((Finset.prod_dvd_prod_of_subset big N.primeFactors id (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd N))
  rw [← count,pow_add]
  gcongr
  calc
      _ ≤ ((M:ℝ)^ε)^big.card := by gcongr
      _ = ((M:ℝ)^big.card)^ε := by
        rw [←Real.rpow_mul_natCast (Nat.cast_nonneg M),←Real.rpow_natCast_mul (Nat.cast_nonneg M),mul_comm ε]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast prod) e.le

end MO104444

namespace MO104444
open OMA.S_mo_104444

/-- A uniform height bound with an explicit loss depending only on the
number of distinct prime divisors of the modulus. -/
theorem prime_factor_upper (N : ℕ) (hn : 0<N) :
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i:ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ (4*64^6*(729:ℝ)^N.primeFactors.card)*(N:ℝ)^((2:ℝ)/3)) ∧ hankelDet a ≠ 0 := by
  let k := N.primeFactors.card
  let Q := 3^k+k
  let M := (16*(Q+1))^2
  have enough : 3^N.primeFactors.card + N.primeFactors.card < M.primeCounting := enough_primes Q
  obtain ⟨A,posA,cap,⟨r,root⟩,noncube⟩ := small_cubic_witness N M hn enough
  obtain ⟨a,gp,height,nz⟩ := sharp_from_cubic N hn (A:ℤ) r (by exact_mod_cast root) noncube
  have kl : k ≤ (3:ℕ)^k := (Nat.lt_pow_self (by decide : 1<3)).le
  have one : (1:ℕ) ≤ 3^k := Nat.succ_le_of_lt (by positivity)
  have small : Q+1 ≤ 4*3^k := by dsimp [Q]; omega
  have lim : A ≤ 64^6*729^k := by
    calc A ≤ M^3 := cap
         _ = (16*(Q+1))^6 := by dsimp [M]; ring
         _ ≤ (16*(4*3^k))^6 := by gcongr
         _ = (64*(3^k))^6 := by congr 1; ring
         _ = 64^6*(3^k)^6 := mul_pow _ _ _
         _ = 64^6*((3^6)^k) := by rw [←pow_mul,←pow_mul,Nat.mul_comm k 6]
         _ = _ := by norm_num
  have ar : 1≤(A:ℝ) := by exact_mod_cast posA
  have al : (A:ℝ) ≤ 64^6*729^k := by exact_mod_cast lim
  refine ⟨a,gp,fun i => (height i).trans ?_,nz⟩
  push_cast
  rw [abs_of_nonneg (by positivity : (0:ℝ)≤A),max_eq_right ar]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc 4*(A:ℝ) ≤ 4*(64^6*729^k) := by gcongr
       _ = _ := by dsimp [k]; ring

/-- The catalog exponent is attained uniformly on all moduli having at
most k distinct prime factors, in particular on all semiprimes. -/
theorem bounded_factors (k : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 0<N → N.primeFactors.card ≤ k →
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i:ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ C*(N:ℝ)^((2:ℝ)/3)) ∧ hankelDet a ≠ 0 := by
  refine ⟨4*64^6*(729:ℝ)^k,by positivity,?_⟩
  intro N hn few
  obtain ⟨a,gp,height,nz⟩ := prime_factor_upper N hn
  refine ⟨a,gp,fun i => (height i).trans ?_,nz⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 729) few) (by positivity)) (by positivity)

/-- The Hankel condition and all five height bounds are unconditional
at every exponent strictly greater than 2/3, uniformly over all moduli. -/
theorem near_optimal (ε : ℝ) (e : 0<ε) : ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 0<N →
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i:ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ C*(N:ℝ)^((2:ℝ)/3+ε)) ∧ hankelDet a ≠ 0 := by
  obtain ⟨C,pos,weight⟩ := prime_factor_weight 729 ε (by norm_num) e
  refine ⟨4*64^6*C,by positivity,?_⟩
  intro N hn
  obtain ⟨a,gp,height,nz⟩ := prime_factor_upper N hn
  refine ⟨a,gp,fun i => (height i).trans ?_,nz⟩
  rw [Real.rpow_add (by exact_mod_cast hn : 0<(N:ℝ))]
  calc
    _ ≤ (4*64^6*(C*(N:ℝ)^ε)) * (N:ℝ)^((2:ℝ)/3) := by gcongr; exact weight N hn
    _ = _ := by ring

end MO104444

namespace OMA.R_mo_104444_R1
open OMA.S_mo_104444

/-- Remaining moduli with a divisor between the cube root and its square:
exclude moduli having at most two distinct prime factors, and exclude
the near-cube and three-factor certificates proved above. -/
def H1 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 < N → ¬ N.Prime → 3 ≤ N.primeFactors.card →
    (∃ d : ℕ, d ∣ N ∧ N ≤ d^3 ∧ d^3 ≤ N^2) →
    (∀ m : ℕ, (m:ℤ) < |(m:ℤ)^3-N|) →
    (∀ u v w : ℕ, N = u*v*w → u.Coprime v → u.Coprime w → v.Coprime w →
      4*(N:ℝ)^((2:ℝ)/3) < (u:ℝ)*v+u*w+v*w) →
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i:ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ C*(N:ℝ)^((2:ℝ)/3)) ∧ hankelDet a ≠ 0

/-- Remaining moduli without a divisor in that middle range. -/
def H2 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 < N → ¬ N.Prime → 3 ≤ N.primeFactors.card →
    (¬∃ d : ℕ, d ∣ N ∧ N ≤ d^3 ∧ d^3 ≤ N^2) →
    (∀ m : ℕ, (m:ℤ) < |(m:ℤ)^3-N|) →
    (∀ u v w : ℕ, N = u*v*w → u.Coprime v → u.Coprime w → v.Coprime w →
      4*(N:ℝ)^((2:ℝ)/3) < (u:ℝ)*v+u*w+v*w) →
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i:ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ C*(N:ℝ)^((2:ℝ)/3)) ∧ hankelDet a ≠ 0

/-- The original bound implies both independent residual statements. -/
theorem necessary (h : type_of% @OMA.S_mo_104444.main) : H1 ∧ H2 := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨⟨C,hC,fun N hn hp _ _ _ _ => h N hn hp⟩,⟨C,hC,fun N hn hp _ _ _ _ => h N hn hp⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_104444.main := by
  rintro ⟨C,hC,h1⟩ ⟨D,hD,h2⟩
  obtain ⟨E,hE,smallFactors⟩ := MO104444.bounded_factors 2
  let K := max (max 4 E) (max C D)
  have four : 4 ≤ K := (le_max_left 4 E).trans (le_max_left _ _)
  have hEK : E ≤ K := (le_max_right 4 E).trans (le_max_left _ _)
  have hCK : C ≤ K := (le_max_left C D).trans (le_max_right _ _)
  have hDK : D ≤ K := (le_max_right C D).trans (le_max_right _ _)
  refine ⟨K,by linarith,?_⟩
  intro N hn hp
  have increase {B : ℝ} (hB : B ≤ K) (h : ∃ a : Fin 5 → ℤ,
      (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i:ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ B*(N:ℝ)^((2:ℝ)/3)) ∧ hankelDet a ≠ 0) :
      ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i:ℕ)) ∧
        (∀ i : Fin 5, (|a i| : ℝ) ≤ K*(N:ℝ)^((2:ℝ)/3)) ∧ hankelDet a ≠ 0 := by
    obtain ⟨a,gp,bounds,nz⟩ := h
    exact ⟨a,gp,fun i => (bounds i).trans (mul_le_mul_of_nonneg_right hB (by positivity)),nz⟩
  by_cases few : N.primeFactors.card ≤ 2
  · exact increase hEK (smallFactors N (by omega) few)
  have many : 3 ≤ N.primeFactors.card := by omega
  by_cases near : ∃ m : ℕ, |(m:ℤ)^3-N| ≤ m
  · obtain ⟨m,hit⟩ := near
    exact increase four (MO104444.near_cube N m (by omega) hit)
  push_neg at near
  by_cases triple : ∃ u v w : ℕ, N = u*v*w ∧ u.Coprime v ∧ u.Coprime w ∧ v.Coprime w ∧
      (u:ℝ)*v+u*w+v*w ≤ 4*(N:ℝ)^((2:ℝ)/3)
  · obtain ⟨u,v,w,rfl,uv,uw,vw,short⟩ := triple
    obtain ⟨a,gp,bounds,det⟩ := MO104444.triple u v w uv uw vw
    apply increase four
    refine ⟨a,gp,fun i => le_trans (by exact_mod_cast bounds i) short,?_⟩
    have nonzero : 0 < (u:ℤ)*v*w := by exact_mod_cast (show 0 < u*v*w by omega)
    rw [det]
    positivity
  push_neg at triple
  by_cases balanced : ∃ d : ℕ, d ∣ N ∧ N ≤ d^3 ∧ d^3 ≤ N^2
  · exact increase hCK (h1 N hn hp many balanced near triple)
  · exact increase hDK (h2 N hn hp many balanced near triple)

end OMA.R_mo_104444_R1
