import OMAStatements.S_oeis_a290883
import Mathlib

/-!
# Divisibility of the exponential generating coefficients of A290883

Andrew Slattery conjectured both divisibility statements in the OEIS entry
https://oeis.org/A290883. Paul D. Hanna introduced the generating series.

Put B = A′. The defining identities give A⁴(1−B²) = 1, A⁵B′ = 2,
and (A³)″ = 6A. The inverse series F for B has coefficient
  prod_{0 ≤ i < m}(4i+5) / (2(2m+1)4^m m!)
at degree 2m+1 and zero coefficients in even degrees.
For every power P of a prime congruent to one modulo four, the numerator
contains at least floor(m/P) multiples of P. If P divides 2m+1, it contains
one more. This proves that F, its inverse B, and A have coefficients integral
at the chosen prime. The identity for (A³)″ gives the shift by two in the
factorial. An integral polynomial differential system independently proves
that every factorial-scaled coefficient of A is an ordinary integer.
-/
-- Credit: @masmt555

namespace Lemniscate290883
open PowerSeries OMA.S_oeis_a290883

theorem trajectory {C S A : PowerSeries ℚ} (h : IsSol C S A) :
    let B := derivative ℚ A
    constantCoeff A=1 ∧ constantCoeff B=0 ∧ A^4*(1-B^2)=1 ∧
      A^5*derivative ℚ B=2 ∧ derivative ℚ (derivative ℚ (A^3))=6*A := by
  obtain ⟨c0,cs,norm,a0,asq⟩ := h
  let D := derivative ℚ
  let W := C*D S-S*D C
  let B := D A
  change constantCoeff A=1 ∧ constantCoeff B=0 ∧ A^4*(1-B^2)=1 ∧ A^5*D B=2 ∧ D (D (A^3))=6*A
  have two : (2 : PowerSeries ℚ)≠0 := by
    intro hz; have e := congrArg (constantCoeff (R:=ℚ)) hz
    rw [show (2:ℚ⟦X⟧)=1+1 by ring,map_add,map_one,map_zero] at e; norm_num at e
  have tangent := congrArg D cs
  have speed := congrArg D asq
  simp only [map_sub,map_add,Derivation.leibniz_pow,D,smul_eq_mul,nsmul_eq_mul,Nat.reduceSub,pow_one,Derivation.map_one_eq_zero] at tangent speed
  have tang : C*D C=S*D S := by apply mul_left_cancel₀ two; dsimp [D]; linear_combination tangent
  have tangentA : A*B=C*D C+S*D S := by apply mul_left_cancel₀ two; dsimp [B,D]; linear_combination speed
  have dC : D C=S*W := by dsimp [W]; linear_combination C*tang - (D C)*cs
  have dS : D S=C*W := by dsimp [W]; linear_combination S*tang - (D S)*cs
  change D C ^ 2 + D S ^ 2 = 1 at norm
  have Wnorm : A^2*W^2=1 := by rw [dC,dS] at norm; linear_combination norm + W^2*asq
  have cos : A*B=2*C*S*W := by linear_combination tangentA + C*dC+S*dS
  have sos : constantCoeff S=0 := by
    have c := congrArg (constantCoeff (R:=ℚ)) cs
    simp only [map_sub,map_pow,map_one,c0,one_pow] at c
    exact sq_eq_zero_iff.mp (by linarith)
  have b0 : constantCoeff B=0 := by
    have cc := congrArg (constantCoeff (R:=ℚ)) cos
    simpa [a0,sos] using cc
  have An : A≠0 := by intro e; simp [e] at a0
  have Cn : C≠0 := by intro e; simp [e] at c0
  have Wn : W≠0 := by intro e; simp [e] at Wnorm
  have Sn : S≠0 := by intro e; rw [e,zero_mul] at dC; rw [e,map_zero,dC] at norm; norm_num at norm
  have Bn : B≠0 := by
    intro e; rw [e,mul_zero] at cos
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero two Cn) Sn) Wn) cos.symm
  have ids : A^4 - 1=4*C^2*S^2 := by
    linear_combination (A^2+C^2+S^2)*asq + (C^2-S^2+1)*cs
  have pc : A^4*B^2=4*C^2*S^2 := by
    linear_combination A^2*(A*B+2*C*S*W)*cos+4*C^2*S^2*Wnorm
  have inv : A^4*(1-B^2)=1 := by linear_combination ids-pc
  have der := congrArg D inv
  simp only [D,map_sub,Derivation.leibniz,Derivation.leibniz_pow,Derivation.map_one_eq_zero,smul_eq_mul,nsmul_eq_mul,Nat.reduceSub,pow_one,zero_sub] at der
  have eq : A^3*B*(2*(1-B^2)-A*D B)=0 := by
    apply mul_left_cancel₀ two; dsimp [B,D] at der ⊢; linear_combination der
  have rel := (mul_eq_zero.mp eq).resolve_left (mul_ne_zero (pow_ne_zero _ An) Bn)
  refine ⟨a0,b0,inv,?_,?_⟩
  · linear_combination 2*inv-A^4*rel
  · simp [D,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
    dsimp [B,D] at rel
    have d3 : derivative ℚ (3 : ℚ⟦X⟧)=0 := (derivative ℚ).map_natCast 3
    rw [d3]; linear_combination -3 * A * rel

end Lemniscate290883

namespace Lemniscate290883
open PowerSeries Finset

noncomputable def rising (m : ℕ) : ℚ :=
  (∏ i ∈ range m, (4*i+5 : ℕ) : ℕ) / ((4:ℚ)^m*m.factorial)

noncomputable def profile : ℚ⟦X⟧ := mk fun n => if n%2=0 then rising (n/2) else 0
noncomputable def primitive : ℚ⟦X⟧ := mk fun n => if n%2=1 then rising (n/2)/(2*n) else 0

private theorem rising_rec (m : ℕ) : 4*((m:ℚ)+1)*rising (m+1)=(4*m+5)*rising m := by
  simp only [rising,prod_range_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_succ]
  field_simp

theorem primitive_data : constantCoeff primitive=0 ∧ coeff 1 primitive=1/2 ∧ constantCoeff profile=1 ∧
    2*derivative ℚ primitive=profile ∧
    2*((1-X^2)*derivative ℚ profile)=5*(X*profile) := by
  have even (m : ℕ) : coeff (2*m) profile=rising m ∧ coeff (2*m) primitive=0 := by simp [profile,primitive]
  have odd (m : ℕ) : coeff (2*m+1) profile=0 ∧ coeff (2*m+1) primitive=rising m/(2*(2*m+1)) := by
    simp only [profile,primitive,coeff_mk,show (2*m+1)%2=1 by omega,show (2*m+1)/2=m by omega,if_true,reduceCtorEq,if_false,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]; norm_num
  have htwo : (2 : ℚ⟦X⟧)=C 2 := (map_natCast (C (R:=ℚ)) 2).symm
  have hfiv : (5 : ℚ⟦X⟧)=C 5 := (map_natCast (C (R:=ℚ)) 5).symm
  refine ⟨by simp [primitive],by norm_num [primitive,rising],by simp [profile,rising],?_,?_⟩
  · ext n
    rw [htwo,coeff_C_mul,coeff_derivative]
    rcases Nat.even_or_odd n with ⟨m,hm⟩|⟨m,hm⟩
    · rw [show n=2*m by omega,(odd m).2,(even m).1]; push_cast; field_simp
    · rw [show n=2*m+1 by omega,show 2*m+1+1=2*(m+1) by omega,(even (m+1)).2,(odd m).1]; simp
  · ext n
    rw [htwo,hfiv,coeff_C_mul,coeff_C_mul,sub_mul,one_mul,map_sub]
    have shift (n : ℕ) : coeff n (X*profile)=if 1≤n then coeff (n-1) profile else 0 := by simpa using coeff_X_pow_mul' profile 1 n
    rw [coeff_X_pow_mul',shift,coeff_derivative]
    rcases Nat.even_or_odd n with ⟨m,hm⟩|⟨m,hm⟩
    · rw [show n=2*m by omega,(odd m).1]; simp only [zero_mul,zero_sub]
      cases m with
      | zero => norm_num
      | succ j =>
        rw [if_pos (by omega),if_pos (by omega),show 2*(j+1)-2=2*j by omega,show 2*(j+1)-1=2*j+1 by omega,coeff_derivative,(odd j).1]; simp
    · rw [show n=2*m+1 by omega,show 2*m+1+1=2*(m+1) by omega,(even (m+1)).1,if_pos (show 1≤2*m+1 by omega),show 2*m+1-1=2*m by omega,(even m).1]
      cases m with
      | zero => norm_num [rising]
      | succ j =>
        rw [if_pos (by omega),show 2*(j+1)+1-2=2*j+1 by omega,coeff_derivative,show 2*j+1+1=2*(j+1) by omega,(even (j+1)).1]
        push_cast
        have e := rising_rec (j+1)
        push_cast at e
        linear_combination e

end Lemniscate290883

namespace Lemniscate290883
open PowerSeries

private theorem same_primitive {P Q : ℚ⟦X⟧} (cc : constantCoeff P=constantCoeff Q)
    (der : derivative ℚ P=derivative ℚ Q) : P=Q := by
  ext n
  cases n with
  | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using cc
  | succ n =>
    have e := congrArg (coeff (R:=ℚ) n) der
    rw [coeff_derivative,coeff_derivative] at e
    exact mul_right_cancel₀ (by positivity : (n:ℚ)+1≠0) e

private theorem cc_subst {B : ℚ⟦X⟧} (b0 : constantCoeff B=0) (P : ℚ⟦X⟧) :
    constantCoeff (P.subst B)=constantCoeff P := by
  rw [←coeff_zero_eq_constantCoeff_apply,coeff_subst' (.of_constantCoeff_zero' b0),finsum_eq_single _ 0]
  · simp
  · intro i hi; simp [coeff_zero_eq_constantCoeff_apply,b0,zero_pow hi]

theorem identify {A B U F : ℚ⟦X⟧} (a0 : constantCoeff A=1) (b0 : constantCoeff B=0)
    (u0 : constantCoeff U=1) (f0 : constantCoeff F=0)
    (inv : A^4*(1-B^2)=1) (flow : A^5*derivative ℚ B=2) (b : derivative ℚ A=B)
    (ud : 2*((1-X^2)*derivative ℚ U)=5*(X*U)) (fd : 2*derivative ℚ F=U) :
    F.subst B=X ∧ A=U.subst B*(1-B^2) := by
  have An : A≠0 := by intro e; simp [e] at a0
  have relation : A*derivative ℚ B=2*(1-B^2) := by
    apply mul_left_cancel₀ (pow_ne_zero 4 An)
    linear_combination flow - 2*inv
  have hs : HasSubst B := .of_constantCoeff_zero' b0
  let phi := substAlgHom (R:=ℚ) hs
  have xs : phi (X:ℚ⟦X⟧)=B := substAlgHom_X hs
  have ue := congrArg phi ud
  simp only [map_mul,map_ofNat,map_one,map_sub,map_pow,xs] at ue
  have fe := congrArg phi fd
  simp only [map_mul,map_ofNat] at fe
  have phi_apply (P : ℚ⟦X⟧) : phi P=P.subst B := congrFun (coe_substAlgHom (R:=ℚ) hs) P
  simp only [phi_apply] at ue fe
  let W := U.subst B
  let H := A⁻¹
  have ac : A*H=1 := PowerSeries.mul_inv_cancel _ (by simp [a0])
  have hc : constantCoeff H=1 := by simp [H,a0]
  have dh : derivative ℚ H= -H^2*B := by simp [H,b]
  have w0 : constantCoeff W=1 := (cc_subst b0 U).trans u0
  have wd : A*derivative ℚ W=5*B*W := by
    rw [show derivative ℚ W=(derivative ℚ U).subst B*derivative ℚ B from derivative_subst hs]
    change 2*((1-B^2)*(derivative ℚ U).subst B)=5*(B*W) at ue
    linear_combination ue + (derivative ℚ U).subst B * relation
  have cd : W*H^5=1 := by
    apply same_primitive (by simp [hc,w0])
    simp only [Derivation.leibniz,Derivation.leibniz_pow,nsmul_eq_mul,Nat.reduceSub,smul_eq_mul,dh,derivative_one]
    linear_combination H^6*wd-H^5*(derivative ℚ W)*ac
  have power : A^5*H^5=1 := by rw [←mul_pow,ac,one_pow]
  have ws : W=A^5 := by linear_combination A^5*cd-W*power
  constructor
  · apply same_primitive (by simp [cc_subst b0,f0])
    rw [derivative_X,derivative_subst hs]
    have two : (2:ℚ⟦X⟧) ≠ 0 := by intro e; have k := congrArg (constantCoeff (R:=ℚ)) e; rw [show (2:ℚ⟦X⟧)=1+1 by ring,map_add,map_one,map_zero] at k; norm_num at k
    apply mul_left_cancel₀ two
    change 2*((derivative ℚ F).subst B)=W at fe
    linear_combination (derivative ℚ B)*fe+(derivative ℚ B)*ws+flow
  · change A=W*(1-B^2)
    rw [ws]; linear_combination -A*inv

end Lemniscate290883

namespace A290883Arithmetic

open Finset

/-- The first representative in the product is `(q-5)/4` for each modulus `q=1 mod 4`.
When `q` divides `2m+1`, the last, incomplete block contains another representative. -/
private theorem progression_count (q m : ℕ) (hq : 1 < q) (hq4 : q % 4 = 1) :
    m / q + (if q ∣ 2*m+1 then 1 else 0) ≤
      ((range m).filter fun i => q ∣ 4*i+5).card := by
  let r := (q-5)/4
  have hqr : q = 4*r+5 := by dsimp [r]; omega
  let bound := m / q + (if q ∣ 2*m+1 then 1 else 0)
  change bound ≤ _
  rw [← card_range bound]
  apply card_le_card_of_injOn (fun j : ℕ => j*q+r)
  · intro j hj
    have hj' : j < bound := mem_range.mp hj
    apply mem_filter.mpr
    constructor
    · apply mem_range.mpr
      change j*q+r < m
      have hmq := Nat.mod_add_div m q
      by_cases h : j < m/q
      · have hmul := Nat.mul_le_mul_right q (show j+1 ≤ m/q by omega)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (m/q) q] at hmul
        omega
      · have he : q ∣ 2*m+1 := by
          by_contra hn
          simp [bound, hn] at hj'
          omega
        have hej : j = m/q := by simp [bound, he] at hj'; omega
        have hd : q ∣ 2*(m%q)+1 := by
          have hs : 2*m+1 = (2*(m%q)+1) + q*(2*(m/q)) := by
            nlinarith [congrArg (fun x : ℕ => 2*x) hmq]
          rw [hs] at he
          exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right q _)).mpr he
        have hle := Nat.le_of_dvd (by omega : 0 < 2*(m%q)+1) hd
        rw [hej, Nat.mul_comm (m/q) q]
        omega
    · refine ⟨4*j+1, ?_⟩
      nlinarith [hqr]
  · intro i _ j _ hij
    dsimp at hij
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) (by omega)

/-- The prime valuation of the numerator of the inverse series dominates the entire
odd part `(2m+1)*m!` of its denominator at every prime `p=1 mod 4`. -/
theorem inverse_coeff_val (p m : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) :
    ((2*m+1)*m.factorial).factorization p ≤
      (∏ i ∈ range m, (4*i+5)).factorization p := by
  let b := Nat.log p (4*m+5) + 1
  have hb : 4*m+5 < p^b := Nat.lt_pow_of_log_lt hp.one_lt (by dsimp [b]; omega)
  have hfac : Nat.log p m < b := by
    have h := Nat.log_mono_right (b := p) (show m ≤ 4*m+5 by omega)
    dsimp [b]; omega
  have levels (n : ℕ) (hn : 0 < n) (hn' : n ≤ 4*m+5) :
      n.factorization p = ∑ j ∈ Ico 1 b, (if p^j ∣ n then 1 else 0) := by
    rw [sum_boole]
    exact Nat.factorization_eq_card_pow_dvd_of_lt hp hn (by omega)
  rw [Nat.factorization_prod_apply (fun i _ => by omega : ∀ i ∈ range m, 4*i+5 ≠ 0),
    Nat.factorization_mul (by omega : 2*m+1 ≠ 0) m.factorial_ne_zero,
    Finsupp.add_apply, Nat.factorization_factorial hp hfac, levels _ (by omega) (by omega)]
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ j ∈ Ico 1 b, ((range m).filter fun i => p^j ∣ 4*i+5).card := by
      apply sum_le_sum
      intro j hj
      have hj' := (mem_Ico.mp hj).1
      have hpow : 1 < p^j := one_lt_pow₀ hp.one_lt (by omega)
      have hmod : p^j % 4 = 1 := by rw [Nat.pow_mod, hp4]; simp
      simpa [Nat.add_comm] using progression_count (p^j) m hpow hmod
    _ = ∑ i ∈ range m, (4*i+5).factorization p := by
      calc
        _ = ∑ j ∈ Ico 1 b, ∑ i ∈ range m, (if p^j ∣ 4*i+5 then 1 else 0) := by simp only [sum_boole, Nat.cast_id]
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro i hi
          exact (levels _ (by omega) (by have h := mem_range.mp hi; omega)).symm


/-- A reduced rational with nonnegative valuation has denominator prime to `p`. -/
theorem nondvd_den_of_val (p : ℕ) (hp : p.Prime) (x : ℚ) (hx : 0 ≤ padicValRat p x) :
    ¬ p ∣ x.den := by
  let : Fact p.Prime := ⟨hp⟩
  intro hd
  have hn : ¬ p ∣ x.num.natAbs := by
    intro hnum
    have hg := Nat.dvd_gcd hnum hd
    rw [x.reduced.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  have hzero := padicValNat.eq_zero_of_not_dvd hn
  have hpos := one_le_padicValNat_of_dvd x.den_ne_zero hd
  change 0 ≤ (padicValNat p x.num.natAbs : ℤ) - padicValNat p x.den at hx
  omega

/-- The rational inverse-series coefficient in reduced form has denominator coprime to `p`. -/
theorem inverse_coeff_den (p m : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) :
    ¬ p ∣ ((↑(∏ i ∈ range m, (4*i+5 : ℕ)) : ℚ) /
      ↑(2 * (2*m+1) * 4^m * m.factorial : ℕ)).den := by
  let : Fact p.Prime := ⟨hp⟩
  let u := ∏ i ∈ range m, (4*i+5 : ℕ)
  let v := (2*m+1)*m.factorial
  let w := 2*4^m
  have hu : u ≠ 0 := prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have hv : v ≠ 0 := by dsimp [v]; positivity
  have hw : w ≠ 0 := by dsimp [w]; positivity
  have hp2 : ¬ p ∣ 2 := by intro hd; have hh := Nat.le_of_dvd (by decide : 0 < 2) hd; have := hp.two_le; omega
  have hp4' : ¬ p ∣ 4 := by intro hd; have := Nat.le_of_dvd (by decide : 0 < 4) hd; have := hp.two_le; omega
  have hnw : ¬ p ∣ w := fun hd => (hp.dvd_mul.mp hd).elim hp2 (fun hh => hp4' (hp.dvd_of_dvd_pow hh))
  have hfactor (a : ℕ) (ha : a ≠ 0) : padicValNat p a = a.factorization p :=
    (padicValNat_def' hp.ne_one ha).trans (Nat.multiplicity_eq_factorization hp ha)
  have heq : 2 * (2*m+1) * 4^m * m.factorial = w*v := by dsimp [w,v]; ring
  rw [heq]
  apply nondvd_den_of_val p hp
  change 0 ≤ padicValRat p ((u : ℚ) / ↑(w*v))
  rw [padicValRat.div (by exact_mod_cast hu) (by exact_mod_cast mul_ne_zero hw hv),
    padicValRat.of_nat, padicValRat.of_nat, padicValNat.mul hw hv,
    padicValNat.eq_zero_of_not_dvd hnw, zero_add, hfactor u hu, hfactor v hv]
  have h : v.factorization p ≤ u.factorization p := inverse_coeff_val p m hp hp4
  omega

/-- A factorial contains at least one factor `p` for each complete block of length `p`. -/
theorem pow_dvd_factorial_of_mul_le {p k N : ℕ} (hp : 0 < p) (hk : k*p ≤ N) :
    p^k ∣ N.factorial := by
  have h := Nat.prod_factorial_dvd_factorial_sum (range k) (fun _ => p)
  simp only [prod_const, sum_const, card_range, nsmul_eq_mul] at h
  exact ((pow_dvd_pow_of_dvd (Nat.dvd_factorial hp le_rfl) k).trans h).trans (Nat.factorial_dvd_factorial hk)

/-- Descend a local divisibility certificate for a known integer back to the integers. -/
theorem integer_multiple_of_local {p k : ℕ} (hp : p.Prime) (z : ℤ) (x : ℚ)
    (hx : ¬ p ∣ x.den) (he : (z : ℚ) = (p : ℚ)^k * x) :
    ∃ t : ℤ, (z : ℚ) = (p : ℚ)^k * t := by
  have hrat : (z : ℚ) * x.den = (p : ℚ)^k * x.num := by
    rw [he, mul_assoc, Rat.mul_den_eq_num]
  have hint : z * (x.den : ℤ) = (p : ℤ)^k * x.num := by exact_mod_cast hrat
  have hcop : IsCoprime ((p : ℤ)^k) (x.den : ℤ) := ((hp.coprime_iff_not_dvd.mpr hx).isCoprime).pow_left
  obtain ⟨t,ht⟩ := hcop.dvd_of_dvd_mul_right (show (p : ℤ)^k ∣ z * x.den from ⟨x.num,hint⟩)
  exact ⟨t, by exact_mod_cast ht⟩

end A290883Arithmetic

namespace A290883Arithmetic

open PowerSeries

/-- An integral polynomial vector field preserves the subring generated by its initial
series under differentiation. Evaluating all derivatives there gives integral EGF coefficients. -/
theorem integral_trajectory (A B U : PowerSeries ℚ)
    (ha : constantCoeff A = 1) (hb : constantCoeff B = 0) (hu : constantCoeff U = 1)
    (da : derivative ℚ A = B) (db : derivative ℚ B = 2 * U^5)
    (du : derivative ℚ U = -(U^2) * B) (n : ℕ) :
    ∃ z : ℤ, (n.factorial : ℚ) * coeff n A = z := by
  let g : Set (PowerSeries ℚ) := {A,B,U}
  let T := Subring.closure g
  have aT : A ∈ T := Subring.subset_closure (by simp [g])
  have bT : B ∈ T := Subring.subset_closure (by simp [g])
  have uT : U ∈ T := Subring.subset_closure (by simp [g])
  have stable {x : PowerSeries ℚ} (hx : x ∈ T) : derivative ℚ x ∈ T := by
    induction hx using Subring.closure_induction with
    | mem x h =>
      rcases (show x = A ∨ x = B ∨ x = U by simpa [g] using h) with rfl | rfl | rfl
      · simpa [da] using bT
      · rw [db]; exact T.mul_mem (by simpa only [one_add_one_eq_two] using T.add_mem T.one_mem T.one_mem) (T.pow_mem uT 5)
      · rw [du]; exact T.mul_mem (T.neg_mem (T.pow_mem uT 2)) bT
    | zero => simp
    | one => simp
    | add x y _ _ ix iy => simpa using T.add_mem ix iy
    | neg x _ ih => simpa using T.neg_mem ih
    | mul x y hx hy ix iy =>
      simpa only [Derivation.leibniz,smul_eq_mul] using T.add_mem (T.mul_mem hx iy) (T.mul_mem hy ix)
  have integral_cc : T ≤ (Int.castRingHom ℚ).range.comap (constantCoeff (R := ℚ)) := by
    apply Subring.closure_le.mpr
    intro x hx
    rcases (show x = A ∨ x = B ∨ x = U by simpa [g] using hx) with rfl | rfl | rfl
    · exact ⟨1, by simp [ha]⟩
    · exact ⟨0, by simp [hb]⟩
    · exact ⟨1, by simp [hu]⟩
  have derivatives (i : ℕ) : (derivative ℚ)^[i] A ∈ T := by
    induction i with
    | zero => exact aT
    | succ i hi => rw [Function.iterate_succ_apply']; exact stable hi
  obtain ⟨z,hz⟩ := integral_cc (derivatives n)
  exact ⟨z, (constantCoeff_iterate_derivative A n).symm.trans hz.symm⟩


/-- The inverse of `A` can be written polynomially using the first integral of the trajectory. -/
theorem integral_from_identities (A B : PowerSeries ℚ)
    (ha : constantCoeff A = 1) (hb : constantCoeff B = 0)
    (dA : derivative ℚ A = B) (inv : A^4 * (1-B^2) = 1)
    (diff : A^5 * derivative ℚ B = 2) (n : ℕ) :
    ∃ z : ℤ, (n.factorial : ℚ) * coeff n A = z := by
  let U := A^3*(1-B^2)
  have unit : A*U = 1 := by dsimp [U]; linear_combination inv
  have hu : constantCoeff U = 1 := by simp [U,ha,hb]
  have hB : derivative ℚ B = 2*U^5 := calc
    _ = (A*U)^5 * derivative ℚ B := by rw [unit]; simp
    _ = (A^5*derivative ℚ B)*U^5 := by ring
    _ = _ := by rw [diff]
  have hder := congrArg (derivative ℚ) unit
  simp only [Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero, dA] at hder
  have hU : derivative ℚ U = -(U^2)*B := by
    linear_combination U*hder - (derivative ℚ U)*(unit)
  exact integral_trajectory A B U ha hb hu dA hB hU n

end A290883Arithmetic

namespace A290883Arithmetic

open PowerSeries

/-- Transfer the factorial divisibility from the twice-integrated series to the original
exponential generating sequence. The only rational scalar introduced has denominator six. -/
theorem scaled_factorial_dvd (A : PowerSeries ℚ) (m p k : ℕ) (hp : p.Prime)
    (hp4 : p % 4 = 1) (hODE : derivative ℚ (derivative ℚ (A^3)) = 6*A)
    (hz : ∃ z : ℤ, (m.factorial : ℚ) * coeff m A = z)
    (hq : ¬ p ∣ (coeff (m+2) (A^3)).den)
    (hfac : p^k ∣ (m+2).factorial) :
    ∃ z : ℤ, (m.factorial : ℚ) * coeff m A = (p : ℚ)^k*z := by
  obtain ⟨t,ht⟩ := hfac
  obtain ⟨z,hz⟩ := hz
  have hp6 : ¬ p ∣ 6 := by
    intro h
    have hle := Nat.le_of_dvd (by decide : 0 < 6) h
    have hlo := hp.two_le
    interval_cases p <;> norm_num at *
  let q := coeff (m+2) (A^3)
  let u : ℚ := t * (6 : ℚ)⁻¹ * q
  have mul_local {x y : ℚ} (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) : ¬ p ∣ (x*y).den :=
    fun h => (hp.dvd_mul.mp (h.trans (Rat.mul_den_dvd x y))).elim hx hy
  have hu : ¬ p ∣ u.den := by
    apply mul_local _ hq
    apply mul_local
    · simpa using hp.not_dvd_one
    · rw [show ((6 : ℚ)⁻¹).den = 6 by norm_num [Rat.den_inv_of_ne_zero]]; exact hp6
  have he := congrArg (coeff (R := ℚ) m) hODE
  have hsix : (6 : PowerSeries ℚ) = C (6 : ℚ) := (map_ofNat (C (R := ℚ)) 6).symm
  rw [hsix, coeff_C_mul, coeff_derivative, coeff_derivative] at he
  change q * ((m+1 : ℕ)+1 : ℚ) * (m+1 : ℚ) = 6 * coeff m A at he
  have hval : (m.factorial : ℚ) * coeff m A = (m+2).factorial * q / 6 := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    push_cast at he
    linear_combination -(m.factorial : ℚ)/6 * he
  have heq : (z : ℚ) = (p : ℚ)^k * u := by
    rw [← hz, hval, ht]
    dsimp [u]
    push_cast
    ring
  obtain ⟨s,h⟩ := integer_multiple_of_local hp z u hu heq
  exact ⟨s,hz.trans h⟩

end A290883Arithmetic

namespace Lemniscate290883
open PowerSeries Finset

/-- The ordinary coefficients of both the primitive and its doubled derivative lie in the
localization at every prime congruent to one modulo four. -/
theorem local_explicit (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 1) (n : ℕ) :
    (¬ p ∣ (coeff n primitive).den) ∧ (¬ p ∣ (coeff n profile).den) := by
  have odd_integral (m : ℕ) : ¬ p ∣ (rising m / (2*(2*(m:ℚ)+1))).den := by
    have h := A290883Arithmetic.inverse_coeff_den p m hp h4
    have e : rising m / (2*(2*(m:ℚ)+1)) =
        (↑(∏ i ∈ range m, (4*i+5 : ℕ)) : ℚ) /
          ↑(2 * (2*m+1) * 4^m * m.factorial : ℕ) := by
      unfold rising
      rw [div_div]
      congr 1
      push_cast
      ring
    rwa [e]
  have even_integral (m : ℕ) : ¬ p ∣ (rising m).den := by
    let z : ℕ := 2*(2*m+1)
    have hz : (z : ℚ) ≠ 0 := by dsimp [z]; positivity
    have hl : ¬ p ∣ (rising m / (z : ℚ)).den := by
      dsimp [z]; push_cast; exact odd_integral m
    have eq : rising m = (rising m / z)*(z:ℚ) := by field_simp
    have hnat : ¬ p ∣ (z : ℚ).den := by simpa using hp.not_dvd_one
    intro hd
    rw [eq] at hd
    exact (hp.dvd_mul.mp (hd.trans (Rat.mul_den_dvd _ _))).elim hl hnat
  rcases Nat.even_or_odd n with ⟨m,hm⟩|⟨m,hm⟩
  · rw [show n=2*m by omega]
    simp only [profile,primitive,coeff_mk,show 2*m%2=0 by omega,show 2*m/2=m by omega,
      if_true,reduceCtorEq,if_false,Rat.den_zero]
    exact ⟨hp.not_dvd_one,even_integral m⟩
  · rw [show n=2*m+1 by omega]
    simp only [profile,primitive,coeff_mk,show (2*m+1)%2=1 by omega,show (2*m+1)/2=m by omega,
      if_true,reduceCtorEq,if_false,Rat.den_zero,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    exact ⟨odd_integral m,hp.not_dvd_one⟩

end Lemniscate290883

namespace Lemniscate290883
open PowerSeries

private theorem left_right_inverse (P F B : ℚ⟦X⟧) (f0 : constantCoeff F=0)
    (b0 : constantCoeff B=0) (left : P.subst F=X) (right : F.subst B=X) : P=B := by
  have hf := HasSubst.of_constantCoeff_zero' f0
  have hb := HasSubst.of_constantCoeff_zero' b0
  calc
    P = P.subst (X : ℚ⟦X⟧) := (X_subst P).symm
    _ = P.subst (F.subst B) := by rw [right]
    _ = PowerSeries.subst B (PowerSeries.subst F P) := (subst_comp_subst_apply (R:=ℚ) (S:=ℚ) (T:=ℚ) hf hb P).symm
    _ = (X:ℚ⟦X⟧).subst B := by rw [left]
    _ = B := subst_X hb

/-- Revert the primitive over the coefficient subring, map it to the rationals,
and identify it with the given inverse by composing on the right. -/
theorem inverse_cube_integral (G : Subring ℚ) (F B U A : ℚ⟦X⟧)
    (hF : ∀ n, coeff n F ∈ G) (f0 : constantCoeff F=0) (b0 : constantCoeff B=0)
    (f1 : coeff 1 F=1/2) (inv : F.subst B=X)
    (u : 2*derivative ℚ F=U) (a : A=U.subst B*(1-B^2)) :
    ∀ n, coeff n (A^3) ∈ G := by
  let F₀ := F.toSubring G hF
  have f₀ : constantCoeff F₀=0 := by
    apply Subtype.ext
    simpa [F₀] using f0
  have unit : IsUnit (coeff 1 F₀) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨2,?_⟩
    apply Subtype.ext
    change (↑(coeff 1 F₀) : ℚ)*2=1
    simp [F₀,f1]
  let J := F₀.substInvOfIsUnit unit
  have left : J.subst F₀=X := F₀.subst_substInvOfIsUnit_left f₀ unit
  have lift : PowerSeries.map G.subtype F₀=F := by
    ext n
    simp [F₀]
  have mapped_subst (P Q : G⟦X⟧) (hq : HasSubst Q) :
      PowerSeries.map G.subtype (P.subst Q) =
        (PowerSeries.map G.subtype P).subst (PowerSeries.map G.subtype Q) :=
    PowerSeries.map_subst (h:=G.subtype) hq P
  have jf : (PowerSeries.map G.subtype J).subst F=X := by
    have w := congrArg (PowerSeries.map G.subtype) left
    rw [mapped_subst J F₀ (HasSubst.of_constantCoeff_zero' f₀),map_X,lift] at w
    exact w
  have eq : PowerSeries.map G.subtype J=B := left_right_inverse _ F B f0 b0 jf inv
  let V : G⟦X⟧ := 2*derivative G F₀
  have v : PowerSeries.map G.subtype V=U := by
    rw [←u]
    change PowerSeries.map G.subtype (2*derivative G F₀)=2*derivative ℚ F
    rw [map_mul,map_ofNat]
    congr 1
    ext n
    simp [coeff_derivative,F₀]
  let K : G⟦X⟧ := (V.subst J*(1-J^2))^3
  have image : PowerSeries.map G.subtype K=A^3 := by
    dsimp only [K]
    rw [map_pow,map_mul,map_sub,map_one,map_pow,mapped_subst V J (HasSubst.substInvOfIsUnit F₀ unit),v,eq,a]
  intro n
  rw [←image,coeff_map]
  exact (coeff n K).property

end Lemniscate290883

open PowerSeries Lemniscate290883 A290883Arithmetic in
theorem OMA.solution : type_of% @OMA.S_oeis_a290883.main := by
  intro C S A sol p k n hp hp4 hk
  let B := derivative ℚ A
  obtain ⟨a0,b0,inv,flow,twice⟩ := trajectory sol
  obtain ⟨f0,f1,u0,df,du⟩ := primitive_data
  obtain ⟨fb,form⟩ := identify (B:=B) a0 b0 u0 f0 inv flow rfl du df
  let G : Subring ℚ := {
    carrier := {q | ¬ p ∣ q.den}
    zero_mem' := by simpa using hp.not_dvd_one
    one_mem' := by simpa using hp.not_dvd_one
    add_mem' := fun {x y} hx hy h => (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd x y))).elim hx hy
    neg_mem' := by intro x hx; simpa only [Set.mem_setOf_eq,Rat.neg_den] using hx
    mul_mem' := fun {x y} hx hy h => (hp.dvd_mul.mp (h.trans (Rat.mul_den_dvd x y))).elim hx hy }
  have fG (i : ℕ) : coeff i primitive ∈ G := (local_explicit p hp hp4 i).1
  have qG : ∀ i, coeff i (A^3) ∈ G := by
    exact inverse_cube_integral G primitive B profile A fG f0 b0 f1 fb df form
  have integer := integral_from_identities A B a0 b0 rfl inv flow (2*n)
  have conclude (hfac : p^k ∣ (2*n+2).factorial) :
      ∃ z : ℤ, OMA.S_oeis_a290883.a A n=(p:ℚ)^k*z :=
    scaled_factorial_dvd A (2*n) p k hp hp4 twice integer (qG _) hfac
  exact ⟨fun size => conclude (pow_dvd_factorial_of_mul_le hp.pos (by omega)),conclude⟩
