import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Two primitive quadratic representations for the binary seed

For `n = q^k` and `u = 2^(n/2)`, the two Aurifeuillean factors of `4^n+1`
are `2u²-2u+1` and `2u²+2u+1`. Here five divides the second factor.
The first step passes from a root of the third cyclotomic polynomial to
primitive representations of both factors, after removing five. The second
step asks whether the two integral equations must fail together as a system
at some height. Their unknowns have size on the order of the square root
of one factor. The reduction uses the parent module's primitive-order and
cubic-root criteria. The factorization also appears in §5.2 of
T. Maciejewski, arXiv:2605.20475. The final theorem explains why one cannot
use a bounded set of multipliers instead, even with unbounded heights.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1
  (primitive_order_of_witness witness_of_primitive_order witness_iff_no_cubic prime_residue_of_root)

/-- Transfer a cubic root to the two primitive norms, with the residues of
their second coordinates forced by the factors modulo eight. -/
def H1 : Prop := ∀ u a : ℕ, u % 80 = 16 → (4*u^4+1)/5 ∣ a^2+a+1 →
  ∃ x y z w : ℤ, IsCoprime x (4*y) ∧ IsCoprime z (4*w+2) ∧
    2*(u : ℤ)^2-2*u+1 = x^2+3*(4*y)^2 ∧
    2*(u : ℤ)^2+2*u+1 = 5*(z^2+3*(4*w+2)^2)

/-- The arithmetic obstruction: at some height the two positive definite
quadratic equations have no simultaneous primitive integral solution. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 5000 < q → q % 24 = 17 →
  (∀ k : ℕ, 0 < k → ¬(4*q^(2*k)+1).Prime) →
  ∃ k : ℕ, 0 < k ∧
    let u : ℤ := 2^(q^k/2)
    ¬∃ x y z w : ℤ, IsCoprime x (4*y) ∧ IsCoprime z (4*w+2) ∧
      2*u^2-2*u+1 = x^2+3*(4*y)^2 ∧
      2*u^2+2*u+1 = 5*(z^2+3*(4*w+2)^2)

/-- The dyadic substitution and its fixed residue modulo eighty. -/
lemma dyadic_parameters {n : ℕ} (hn : 9 ≤ n) (h8 : n%8=1) :
    let u := 2^(n/2)
    u%80=16 ∧ 2^(2*n)=4*u^4 := by
  have power (h : ℕ) : (16 : ℕ)^(h+1) ≡ 16 [MOD 80] := by
    induction h with
    | zero => decide
    | succ h ih =>
      rw [pow_succ]
      exact (ih.mul_right 16).trans (by decide : 16*16 ≡ 16 [MOD 80])
  have powshape : (2 : ℕ)^(n/2) = 16^(n/8) := by
    rw [show n/2=4*(n/8) by omega, pow_mul]
    rfl
  constructor
  · rw [powshape,show n/8=(n/8-1)+1 by omega]
    exact power _
  · rw [show 2*n=n/2*4+2 by omega,pow_add,pow_mul]
    ring

private lemma pow_mod_three {q : ℕ} (hq : q%3=2) (j : ℕ) :
    q^j%3 = if j%2=0 then 1 else 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,Nat.mul_mod,ih,hq]
    by_cases he : j%2=0
    · simp [he,show (j+1)%2≠0 by omega]
    · simp [he,show (j+1)%2=0 by omega]

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1.H2 := by
  intro norms obstruction q hq lo hc excluded
  obtain ⟨k,hk,miss⟩ := obstruction q hq lo hc excluded
  have q8 : q ≡ 1 [MOD 8] := by change q%8=1; omega
  have n8 : q^k%8=1 := by
    change q^k ≡ 1 [MOD 8]
    simpa only [one_pow] using q8.pow k
  have qle : q ≤ q^k := by simpa using Nat.pow_le_pow_right hq.pos hk
  obtain ⟨u80,eq⟩ := dyadic_parameters (by omega : 9 ≤ q^k) n8
  have noRoot : ¬∃ a : ℕ, (2^(2*q^k)+1)/5 ∣ a^2+a+1 := by
    rintro ⟨a,ra⟩
    rw [eq] at ra
    apply miss
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using norms _ a u80 ra
  obtain ⟨x,hx,xd⟩ := (witness_iff_no_cubic hq (by omega) k).mpr noRoot
  obtain ⟨r,j,hr,r5,r3,hj,_,ord,m,hm⟩ := primitive_order_of_witness hq (by omega) hx xd
  have shape : r=4*m*q^j+1 := by
    have re : 4*q^j*m=4*m*q^j := by ring
    omega
  have md : m%3=if j%2=0 then 1 else 2 := by
    rw [shape,Nat.add_mod,Nat.mul_mod,pow_mod_three (by omega : q%3=2),Nat.mul_mod] at r3
    by_cases he : j%2=0 <;> simp only [he,if_true,if_false] at * <;> omega
  have large : 1 < m := by
    by_contra! small
    by_cases he : j%2=0
    · have one : m=1 := by rw [if_pos he] at md; omega
      apply excluded (j/2) (by omega)
      rw [show 2*(j/2)=j by omega]
      simpa [shape,one] using hr
    · rw [if_neg he] at md
      omega
  refine ⟨j,m/3,hj,?_⟩
  rw [show 3*(m/3)+(if j%2=0 then 1 else 2)=m by omega]
  change 1 < m ∧ (4*m*q^j+1).Prime ∧ orderOf (2 : ZMod (4*m*q^j+1))=4*q^j
  rw [←shape]
  exact ⟨large,hr,ord⟩

private lemma primitive_norm_nonzero {r : ℕ} (hr : r.Prime) (large : 5 < r)
    (bad : r%3=2) {x y : ℤ} (p : IsCoprime x y) :
    (x : ZMod r)^2+3*(y : ZMod r)^2 ≠ 0 := by
  let : Fact r.Prime := ⟨hr⟩
  intro zero
  obtain ⟨s,t,bez⟩ := p
  have eb := congrArg (fun n : ℤ => (n : ZMod r)) bez
  push_cast at eb
  have two : (2 : ZMod r) ≠ 0 := by
    change (↑(2 : ℕ) : ZMod r) ≠ 0
    intro z
    have := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff _ _).mp z)
    omega
  have y0 : (y : ZMod r) ≠ 0 := by
    intro yy
    have xx : (x : ZMod r) = 0 := by simpa [yy] using zero
    simp [xx,yy] at eb
  let a : ZMod r := ((x : ZMod r)-y)/(2*y)
  have root : a^2+a+1=0 := by
    dsimp [a]
    field_simp [two,y0]
    linear_combination zero
  have div : r ∣ a.val^2+a.val+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    simpa using root
  have good := prime_residue_of_root hr (by omega : r≠3) div
  omega

private lemma pair_impossible {u r : ℕ} (hr : r.Prime) (large : 5 < r)
    (bad : r%3=2) (div : r ∣ 4*u^4+1) :
    ¬∃ x y z w : ℤ, IsCoprime x (4*y) ∧ IsCoprime z (4*w+2) ∧
      2*(u : ℤ)^2-2*u+1 = x^2+3*(4*y)^2 ∧
      2*(u : ℤ)^2+2*u+1 = 5*(z^2+3*(4*w+2)^2) := by
  let : Fact r.Prime := ⟨hr⟩
  rintro ⟨x,y,z,w,px,pz,lower,upper⟩
  have seed := (ZMod.natCast_eq_zero_iff _ _).mpr div
  have lo := congrArg (fun n : ℤ => (n : ZMod r)) lower
  have hi := congrArg (fun n : ℤ => (n : ZMod r)) upper
  have nx := primitive_norm_nonzero hr large bad px
  have nz := primitive_norm_nonzero hr large bad pz
  push_cast at lo hi nx nz seed
  have five : (5 : ZMod r) ≠ 0 := by
    change (↑(5 : ℕ) : ZMod r) ≠ 0
    intro h
    exact large.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp h))
  apply (mul_ne_zero nx (mul_ne_zero five nz))
  rw [←lo,←hi]
  linear_combination seed

/-- Conversely, an actual prime of the stated order obstructs these very
two equations at its own height. Thus the norm obstruction loses no bases. -/
theorem obstruction_of_target
    (target : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1.H2) : H2 := by
  intro q hp lo hc excluded
  obtain ⟨j,t,hj,big,prime,ord⟩ := target q hp lo hc excluded
  let m := 3*t+(if j%2=0 then 1 else 2)
  let r := 4*m*q^j+1
  change 1 < m at big
  change r.Prime at prime
  change orderOf (2 : ZMod r)=4*q^j at ord
  have qle : q ≤ q^j := by simpa using Nat.pow_le_pow_right hp.pos hj
  have r5 : 5 < r := by dsimp [r]; nlinarith [Nat.mul_le_mul_right (q^j) (show 2 ≤ m by omega)]
  have bad : r%3=2 := by
    dsimp [r,m]
    rw [Nat.add_mod,Nat.mul_mod,pow_mod_three (by omega : q%3=2),Nat.mul_mod]
    by_cases he : j%2=0 <;> simp [he,Nat.add_mod,Nat.mul_mod]
  have divides := witness_of_primitive_order prime r5 bad hp (by omega) ord
  have five : 5 ∣ 2^(2*q^j)+1 := by
    have h := ((hp.odd_of_ne_two (by omega : q≠2)).pow (n := j)).nat_add_dvd_pow_add_pow 4 1
    simpa [pow_mul] using h
  have d := divides.trans (Nat.div_dvd_of_dvd five)
  have q8 : q ≡ 1 [MOD 8] := by change q%8=1; omega
  have n8 : q^j%8=1 := by
    change q^j ≡ 1 [MOD 8]
    simpa only [one_pow] using q8.pow j
  rw [(dyadic_parameters (by omega : 9 ≤ q^j) n8).2] at d
  refine ⟨j,hj,?_⟩
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using pair_impossible prime r5 bad d

private lemma cast_neg_one {d q : ℕ} (h : d ∣ q+1) : (q : ZMod d) = -1 := by
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at z
  exact eq_neg_of_add_eq_zero_left z

private lemma obstruct_even {t j q : ℕ} (hq : 1 < q) (hj : 0 < j) (he : Even j)
    (h : 12*t+5 ∣ q+1) : ¬(4*(3*t+1)*q^j+1).Prime := by
  let d := 12*t+5
  have div : d ∣ 4*(3*t+1)*q^j+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [cast_neg_one (d := d) h, he.neg_one_pow, mul_one]
    have z : ((12*t+5 : ℕ) : ZMod d) = 0 := ZMod.natCast_self d
    push_cast at z
    linear_combination z
  have hpow : q ≤ q^j := by simpa using Nat.pow_le_pow_right (by omega : 0 < q) hj
  apply Nat.not_prime_of_dvd_of_lt div (by dsimp [d]; omega)
  dsimp [d]
  nlinarith [Nat.mul_le_mul_left (4*(3*t+1)) (show 2 ≤ q^j by omega)]

private lemma obstruct_odd {t j q : ℕ} (hq : 1 < q) (hj : 0 < j) (ho : Odd j)
    (h : 12*t+7 ∣ q+1) : ¬(4*(3*t+2)*q^j+1).Prime := by
  let d := 12*t+7
  have div : d ∣ 4*(3*t+2)*q^j+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [cast_neg_one (d := d) h, ho.neg_one_pow]
    have z : ((12*t+7 : ℕ) : ZMod d) = 0 := ZMod.natCast_self d
    push_cast at z
    linear_combination -z
  have hpow : q ≤ q^j := by simpa using Nat.pow_le_pow_right (by omega : 0 < q) hj
  apply Nat.not_prime_of_dvd_of_lt div (by dsimp [d]; omega)
  dsimp [d]
  nlinarith [Nat.mul_le_mul_left (4*(3*t+2)) (show 2 ≤ q^j by omega)]

private lemma prime_in_residue_classes {D : ℕ} (hD : 0 < D) (hc : Nat.Coprime 24 D)
    (B : ℕ) : ∃ q > B, q.Prime ∧ q%24=17 ∧ D ∣ q+1 := by
  obtain ⟨a, ha, hb⟩ := Nat.chineseRemainder hc 17 (D-1)
  have c24 : a.Coprime 24 := ha.gcd_eq.trans (by decide : Nat.gcd 17 24 = 1)
  have cd : a.Coprime D := hb.gcd_eq.trans
    ((Nat.coprime_self_sub_left (by omega : 1 ≤ D)).mpr (Nat.coprime_one_left _)).gcd_eq_one
  obtain ⟨q, hB, prime, eq⟩ := Nat.forall_exists_prime_gt_and_modEq B
    (by positivity : 24*D ≠ 0) (c24.mul_right cd)
  have q24 := (eq.of_dvd (dvd_mul_right 24 D)).trans ha
  have qD := ((eq.of_dvd (dvd_mul_left D 24)).trans hb).add_right 1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ D)] at qD
  exact ⟨q, hB, prime, q24, Nat.modEq_zero_iff_dvd.mp (qD.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))⟩

private lemma coprime_twenty_four {n : ℕ} (h2 : ¬2 ∣ n) (h3 : ¬3 ∣ n) : Nat.Coprime 24 n := by
  rw [show (24 : ℕ) = 2^3*3 by decide]
  exact ((Nat.prime_two.coprime_iff_not_dvd.mpr h2).pow_left 3).mul_left
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3)

/-- Given any multiplier cutoff there are arbitrarily large primes satisfying
the original Euler premise for which every candidate below the cutoff is
composite, simultaneously at all positive heights. -/
theorem unbounded_multipliers (T B : ℕ) :
    ∃ q > B, q.Prime ∧ 5000 < q ∧ q%24=17 ∧
      (∀ k : ℕ, 0 < k → ¬(4*q^(2*k)+1).Prime) ∧
      ∀ t ≤ T, ∀ j : ℕ, 0 < j →
        ¬(4*(3*t+(if j%2=0 then 1 else 2))*q^j+1).Prime := by
  let S := Finset.range (T+1)
  let D := ∏ t ∈ S, ((12*t+5)*(12*t+7))
  have pos : 0 < D := Finset.prod_pos (fun t _ => by positivity)
  have cop : Nat.Coprime 24 D := Nat.coprime_prod_right_iff.mpr fun t _ =>
    (coprime_twenty_four (by omega : ¬2 ∣ 12*t+5) (by omega : ¬3 ∣ 12*t+5)).mul_right
      (coprime_twenty_four (by omega : ¬2 ∣ 12*t+7) (by omega : ¬3 ∣ 12*t+7))
  obtain ⟨q, big, hq, res, div⟩ := prime_in_residue_classes pos cop (max B 5000)
  have pair {t : ℕ} (ht : t ≤ T) : (12*t+5)*(12*t+7) ∣ q+1 :=
    (Finset.dvd_prod_of_mem (fun t : ℕ => (12*t+5)*(12*t+7))
      (Finset.mem_range.mpr (by omega : t < T+1))).trans div
  have all (t : ℕ) (ht : t ≤ T) (j : ℕ) (hj : 0 < j) :
      ¬(4*(3*t+(if j%2=0 then 1 else 2))*q^j+1).Prime := by
    by_cases he : j%2=0
    · simp only [if_pos he]
      exact obstruct_even (by omega) hj (Nat.even_iff.mpr he)
        ((dvd_mul_right _ _).trans (pair ht))
    · simp only [if_neg he]
      exact obstruct_odd (by omega) hj (Nat.odd_iff.mpr (by omega))
        ((dvd_mul_left _ _).trans (pair ht))
  refine ⟨q,by omega,hq,by omega,res,?_,all⟩
  intro k hk
  simpa using all 0 (Nat.zero_le _) (2*k) (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R2
