import OMAStatements.S_oeis_a261440

/-!
# Schulte's implicit trinomial series and its lattice paths

Successive approximations establish the unique formal solution. A formal
change of variable then gives the power and logarithmic coefficients.
The lattice paths are counted by a recurrence on their length, which agrees
term by term with the rescaled series from the implicit equation.
-/

section

open Finset PowerSeries

namespace A363990Series

variable {R : Type*} [CommRing R]

/-- Only the first n+1 coefficients contribute to the substitution X ↦ X*u. -/
theorem coeff_subst_X_mul (f u : PowerSeries R) (n : ℕ) :
    coeff n (f.subst (X*u)) =
      ∑ k ∈ range (n+1), coeff k f * coeff (n-k) (u^k) := by
  have hsubst : HasSubst (X*u) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [coeff_subst' hsubst]
  classical
  rw [finsum_eq_sum_of_support_subset (s := range (n+1))]
  · apply sum_congr rfl
    intro k hk
    have hkn : k  ≤  n := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [mul_pow, coeff_X_pow_mul', if_pos hkn, smul_eq_mul]
  · intro k hk
    by_contra hm
    have hkn : ¬ k  ≤  n := by simpa [mem_range, Nat.lt_succ_iff] using hm
    apply hk
    change coeff k f • coeff n ((X*u)^k) = 0
    rw [mul_pow, coeff_X_pow_mul', if_neg hkn, smul_zero]

/-- A prefactor can be included before extracting a substituted coefficient. -/
theorem coeff_mul_subst_X_mul (P f u : PowerSeries R) (n : ℕ) :
    coeff n (P * f.subst (X*u)) =
      ∑ k ∈ range (n+1), coeff k f * coeff (n-k) (P*u^k) := by
  let G : PowerSeries R := ∑ k ∈ range (n+1), C (coeff k f) * (X*u)^k
  have hG (m : ℕ) (hm : m  ≤  n) : coeff m (f.subst (X*u)) = coeff m G := by
    rw [coeff_subst_X_mul, show G = _ from rfl, map_sum]
    rw [← sum_subset (range_mono (Nat.succ_le_succ hm))]
    · apply sum_congr rfl
      intro k hk
      have hkm : k  ≤  m := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [coeff_C_mul, mul_pow, coeff_X_pow_mul', if_pos hkm]
    · intro k hk hkm
      have hkn : ¬ k  ≤  m := by simpa [mem_range, Nat.lt_succ_iff] using hkm
      rw [coeff_C_mul, mul_pow, coeff_X_pow_mul', if_neg hkn, mul_zero]
  have he : coeff n (P * f.subst (X*u)) = coeff n (P*G) := by
    rw [coeff_mul, coeff_mul]
    apply sum_congr rfl
    intro ij hij
    rw [hG ij.2 ((Nat.le_add_left _ _).trans_eq (Finset.HasAntidiagonal.mem_antidiagonal.mp hij))]
  rw [he, show G = _ from rfl, mul_sum, map_sum]
  apply sum_congr rfl
  intro k hk
  have hkn : k  ≤  n := Nat.le_of_lt_succ (mem_range.mp hk)
  have hterm : P * (C (coeff k f) * (X*u)^k) =
      C (coeff k f) * (X^k * (P*u^k)) := by rw [mul_pow]; ring
  rw [hterm, coeff_C_mul, coeff_X_pow_mul', if_pos hkn]

end A363990Series

end

section

namespace A333481Lagrange
open Finset PowerSeries

private theorem pow_inv_product (f : PowerSeries ℚ) (hf : f.constantCoeff ≠ 0)
    {k j : ℕ} (hj : j  ≤  k) :
    f^k*(f⁻¹)^j = f^(k-j) := by
  calc
    _ = f^(k-j)*(f^j*(f⁻¹)^j) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
    _ = _ := by rw [← mul_pow, PowerSeries.mul_inv_cancel f hf, one_pow, mul_one]

private theorem derivative_X_mul_inv (f : PowerSeries ℚ) :
    (PowerSeries.derivative ℚ) (X*f⁻¹) = f⁻¹ - X*(f⁻¹)^2*(PowerSeries.derivative ℚ) f := by
  rw [Derivation.leibniz, PowerSeries.derivative_X, PowerSeries.derivative_inv']
  simp only [smul_eq_mul, mul_one]
  ring

/-- The monomial contributions to the formal change of variable vanish below
the diagonal. The coefficient at the diagonal is one. -/
private theorem change_of_variable_term (f : PowerSeries ℚ) (hf : f.constantCoeff ≠ 0)
    (a : ℕ) :
    coeff a (f^(a+1)*(PowerSeries.derivative ℚ) (X*f⁻¹)) = if a=0 then 1 else 0 := by
  rw [derivative_X_mul_inv]
  cases a with
  | zero =>
    simp only [zero_add, pow_one, if_true]
    have he : f*(f⁻¹-X*(f⁻¹)^2*(PowerSeries.derivative ℚ) f) = 1-X*(f*(f⁻¹)^2*(PowerSeries.derivative ℚ) f) := by
      rw [mul_sub, PowerSeries.mul_inv_cancel f hf]
      ring
    rw [he, map_sub, coeff_zero_X_mul, sub_zero, coeff_zero_eq_constantCoeff, map_one]
  | succ a =>
    have h1 : f^(a+1+1)*f⁻¹=f^(a+1) := by
      simpa only [pow_one, Nat.add_sub_cancel] using
        (pow_inv_product f hf (k:=a+1+1) (j:=1) (by omega))
    have h2 : f^(a+1+1)*(f⁻¹)^2=f^a := by
      simpa only [show a+1+1-2=a by omega] using
        (pow_inv_product f hf (k:=a+1+1) (j:=2) (by omega))
    have he : f^(a+1+1)*(f⁻¹-X*(f⁻¹)^2*(PowerSeries.derivative ℚ) f) =
        f^(a+1)-X*(f^a*(PowerSeries.derivative ℚ) f) := by
      rw [mul_sub]
      calc
        _ = f^(a+1+1)*f⁻¹-X*((f^(a+1+1)*(f⁻¹)^2)*(PowerSeries.derivative ℚ) f) := by ring
        _ = _ := by rw [h1,h2]
    have hd := PowerSeries.coeff_derivative (f^(a+1)) a
    rw [PowerSeries.derivative_pow, Nat.add_sub_cancel] at hd
    have hn : ((a+1 : ℕ) : PowerSeries ℚ) = C (a+1 : ℚ) := by
      simp
    rw [hn, mul_assoc, coeff_C_mul] at hd
    push_cast at hd
    have heq : coeff (a+1) (f^(a+1)) = coeff a (f^a*(PowerSeries.derivative ℚ) f) := by
      have hne : (a:ℚ)+1 ≠ 0 := by positivity
      exact (mul_left_cancel₀ hne (by simpa only [mul_comm] using hd)).symm
    rw [he, map_sub, coeff_succ_X_mul, heq, sub_self, if_neg (Nat.succ_ne_zero a)]

/-- Coefficient form of the residue change of variable for X/f. -/
theorem coefficient_change (f g : PowerSeries ℚ) (hf : f.constantCoeff ≠ 0) (n : ℕ) :
    coeff n (f^(n+1) * (PowerSeries.derivative ℚ) (X*f⁻¹) * g.subst (X*f⁻¹)) = coeff n g := by
  classical
  rw [A363990Series.coeff_mul_subst_X_mul]
  rw [sum_eq_single n]
  · have he : f^(n+1)*(PowerSeries.derivative ℚ) (X*f⁻¹)*(f⁻¹)^n = f^(0+1)*(PowerSeries.derivative ℚ) (X*f⁻¹) := by
      calc
        _ = (f^(n+1)*(f⁻¹)^n)*(PowerSeries.derivative ℚ) (X*f⁻¹) := by ring
        _ = _ := by rw [pow_inv_product f hf (by omega), show n+1-n=0+1 by omega]
    rw [he, Nat.sub_self, change_of_variable_term f hf, if_pos rfl, mul_one]
  · intro j hj hne
    have hle : j ≤ n := by have := mem_range.mp hj; omega
    have hn : n-j≠0 := by omega
    have he : f^(n+1)*(PowerSeries.derivative ℚ) (X*f⁻¹)*(f⁻¹)^j = f^(n-j+1)*(PowerSeries.derivative ℚ) (X*f⁻¹) := by
      calc
        _ = (f^(n+1)*(f⁻¹)^j)*(PowerSeries.derivative ℚ) (X*f⁻¹) := by ring
        _ = _ := by rw [pow_inv_product f hf (by omega), show n+1-j=n-j+1 by omega]
    rw [he, change_of_variable_term f hf, if_neg hn, mul_zero]
  · simp


end A333481Lagrange

end

section

noncomputable section
namespace A261440
open Finset PowerSeries OMA.S_oeis_a261440

def Agree (n : ℕ) (P Q : PowerSeries ℚ) : Prop := ∀ k  <  n, coeff k P=coeff k Q

theorem agree_refl (n : ℕ) (P : PowerSeries ℚ) : Agree n P P := fun _ _ => rfl

theorem Agree.trans {n : ℕ} {P Q R : PowerSeries ℚ}
    (h : Agree n P Q) (hh : Agree n Q R) : Agree n P R :=
  fun k hk => (h k hk).trans (hh k hk)

theorem Agree.of_le {n m : ℕ} {P Q : PowerSeries ℚ}
    (h : Agree n P Q) (hm : m  ≤  n) : Agree m P Q :=
  fun k hk => h k (hk.trans_le hm)

theorem Agree.add {n : ℕ} {P Q R S : PowerSeries ℚ}
    (h : Agree n P Q) (hh : Agree n R S) : Agree n (P+R) (Q+S) := by
  intro k hk
  rw [map_add,map_add,h _ hk,hh _ hk]

theorem Agree.mul {n : ℕ} {P Q R S : PowerSeries ℚ}
    (h : Agree n P Q) (hh : Agree n R S) : Agree n (P*R) (Q*S) := by
  intro k hk
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro x hx
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [h x.1 (by omega),hh x.2 (by omega)]

theorem Agree.pow {n : ℕ} {P Q : PowerSeries ℚ} (h : Agree n P Q) (k : ℕ) :
    Agree n (P^k) (Q^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact agree_refl _ _
  | succ k ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem Agree.mulX {n : ℕ} {P Q : PowerSeries ℚ} (h : Agree n P Q) :
    Agree (n+1) (X*P) (X*Q) := by
  intro k hk
  cases k with
  | zero => simp only [coeff_zero_X_mul]
  | succ k => rw [coeff_succ_X_mul,coeff_succ_X_mul]; exact h k (by omega)

def nativeMap (n : ℕ) (P : PowerSeries ℚ) : PowerSeries ℚ := 1+X*P^n+X^2*P^(2*n)

theorem native_improve (n : ℕ) {k : ℕ} {P Q : PowerSeries ℚ} (h : Agree k P Q) :
    Agree (k+1) (nativeMap n P) (nativeMap n Q) := by
  have h2 := (h.pow (2*n)).mulX.mulX
  change Agree (k+1) (1+X*P^n+X^2*P^(2*n)) (1+X*Q^n+X^2*Q^(2*n))
  have h3 : Agree (k+1) (X^2*P^(2*n)) (X^2*Q^(2*n)) := by
    simpa only [pow_two, mul_assoc] using h2.of_le (m:=k+1) (by omega)
  exact ((agree_refl _ 1).add (h.pow n).mulX).add h3

def iterateSeries (n : ℕ) : ℕ → PowerSeries ℚ
  | 0 => 1
  | k+1 => nativeMap n (iterateSeries n k)

theorem iterate_agree (n k : ℕ) : Agree k (iterateSeries n k) (iterateSeries n (k+1)) := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih => exact native_improve n ih

theorem iterate_stable (n k l : ℕ) (hkl : k  ≤  l) :
    Agree k (iterateSeries n k) (iterateSeries n l) := by
  induction l with
  | zero => have h0 : k=0 := by omega
            subst k
            exact agree_refl _ _
  | succ l ih =>
    by_cases h : k  ≤  l
    · exact (ih h).trans ((iterate_agree n l).of_le h)
    · have he : k=l+1 := by omega
      subst k
      exact agree_refl _ _

def solutionSeries (n : ℕ) : PowerSeries ℚ := mk fun k => coeff k (iterateSeries n (k+1))

theorem solution_agree (n k : ℕ) : Agree k (solutionSeries n) (iterateSeries n k) := by
  intro j hj
  rw [solutionSeries,coeff_mk]
  exact iterate_stable n (j+1) k (by omega) j (by omega)

theorem native_exists_unique (n : ℕ) : ∃! P : PowerSeries ℚ, Native n P := by
  have hs : Native n (solutionSeries n) := by
    change solutionSeries n=nativeMap n (solutionSeries n)
    ext k
    exact (solution_agree n (k+1) k (by omega)).trans
      ((native_improve n (solution_agree n k)) k (by omega)).symm
  refine ⟨solutionSeries n, hs, ?_⟩
  intro P hP
  have ha (k : ℕ) : Agree k P (solutionSeries n) := by
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      change P=nativeMap n P at hP
      change solutionSeries n=nativeMap n (solutionSeries n) at hs
      conv_lhs => rw [hP]
      conv_rhs => rw [hs]
      exact native_improve n ih
  ext k
  exact ha (k+1) k (by omega)

def trinomial (P : PowerSeries ℚ) : PowerSeries ℚ := 1+P+P^2

theorem Agree.trinomial {k : ℕ} {P Q : PowerSeries ℚ} (h : Agree k P Q) :
    Agree k (trinomial P) (trinomial Q) := ((agree_refl _ 1).add h).add (h.pow 2)

theorem native_trinomial {n : ℕ} {P : PowerSeries ℚ} (hP : Native n P) :
    P=trinomial (X*P^n) := by
  rw [trinomial,mul_pow,← pow_mul,Nat.mul_comm n 2]
  exact hP

abbrev f (n : ℕ) : PowerSeries ℚ := (trinomial X)^n

theorem f_constant (n : ℕ) : (f n).constantCoeff=1 := by simp [trinomial]

theorem inverse_substitution {n : ℕ} {P : PowerSeries ℚ} (hP : Native n P) :
    (X*P^n).subst (X*(f n)⁻¹)=X := by
  let Y : PowerSeries ℚ := X*P^n
  let U : PowerSeries ℚ := X*(f n)⁻¹
  let V := Y.subst U
  have hY : Y=X*(trinomial Y)^n := by
    change X*P^n=X*(trinomial Y)^n
    exact congrArg (fun A : PowerSeries ℚ => X*A^n) (native_trinomial hP)
  have hU : HasSubst U := HasSubst.of_constantCoeff_zero' (by simp [U])
  have ho : (1 : PowerSeries ℚ).subst U=1 := by rw [← coe_substAlgHom hU,map_one]
  have hV : V=U*(trinomial V)^n := by
    dsimp only [V]
    conv_lhs => rw [hY]
    rw [subst_mul hU, subst_X hU, subst_pow hU]
    unfold trinomial
    rw [subst_add hU, subst_add hU, ho, subst_pow hU]
  have hX : (X : PowerSeries ℚ)=U*(trinomial X)^n := by
    change X=(X*(f n)⁻¹)*f n
    rw [mul_assoc,PowerSeries.inv_mul_cancel _ (by rw [f_constant]; exact one_ne_zero),mul_one]
  have ha (k : ℕ) : Agree k V X := by
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      have hh := (agree_refl k ((f n)⁻¹)).mul (ih.trinomial.pow n)
      have hz := hh.mulX
      conv_lhs => rw [hV]
      conv_rhs => rw [hX]
      simpa only [U,mul_assoc] using hz
  ext k
  exact ha (k+1) k (by omega)

theorem trinomial_substitution {n : ℕ} {P : PowerSeries ℚ} (hP : Native n P) :
    P.subst (X*(f n)⁻¹)=trinomial X := by
  let U : PowerSeries ℚ := X*(f n)⁻¹
  have hU : HasSubst U := HasSubst.of_constantCoeff_zero' (by simp [U])
  have ho : (1 : PowerSeries ℚ).subst U=1 := by rw [← coe_substAlgHom hU,map_one]
  have h := inverse_substitution hP
  change (X*P^n).subst U=X at h
  change P.subst U=trinomial X
  rw [native_trinomial hP]
  unfold trinomial
  rw [subst_add hU,subst_add hU,ho,subst_pow hU,h]

end A261440
end

end

section

noncomputable section
namespace A261440
open Finset PowerSeries OMA.S_oeis_a261440


theorem native_constant {n : ℕ} {P : PowerSeries ℚ} (hP : Native n P) :
    P.constantCoeff=1 := by
  have h := congrArg (constantCoeff (R:=ℚ)) (native_trinomial hP)
  simpa [trinomial] using h

/-- Changing variable in the coefficient of a derivative. -/
theorem derivative_transport (n : ℕ) (G : PowerSeries ℚ) (k : ℕ) :
    coeff k ((f n)^(k+1)*(PowerSeries.derivative ℚ) (G.subst (X*(f n)⁻¹))) =
      coeff k ((PowerSeries.derivative ℚ) G) := by
  have hsub : HasSubst (X*(f n)⁻¹) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [derivative_subst hsub]
  have h := A333481Lagrange.coefficient_change (f n) ((PowerSeries.derivative ℚ) G)
    (by rw [f_constant]; exact one_ne_zero) k
  convert h using 1
  congr 1
  ring

theorem coeff_power_transport {n : ℕ} {P : PowerSeries ℚ} (hP : Native n P)
    (m k : ℕ) (hm : 0 < m) :
    ((n*k+m : ℕ) : ℚ)*coeff k (P^m) = (m:ℚ)*coeff k ((trinomial (PowerSeries.X : PowerSeries ℚ))^(n*k+m)) := by
  cases k with
  | zero =>
    simp only [mul_zero,zero_add,coeff_zero_eq_constantCoeff,map_pow,native_constant hP,one_pow,
      trinomial, map_add, map_one, constantCoeff_X, pow_two, map_mul, add_zero, mul_one]
  | succ k =>
    let t := n*(k+1)+m
    let Q : PowerSeries ℚ := (trinomial (PowerSeries.X : PowerSeries ℚ))^(t-1)*(PowerSeries.derivative ℚ) (trinomial (PowerSeries.X : PowerSeries ℚ))
    have hsub : HasSubst (X*(f n)⁻¹) := HasSubst.of_constantCoeff_zero' (by simp)
    have hA := derivative_transport n (P^m) k
    rw [subst_pow hsub,trinomial_substitution hP, coeff_derivative] at hA
    have hmul : (f n)^(k+1)*(PowerSeries.derivative ℚ) ((trinomial (PowerSeries.X : PowerSeries ℚ))^m)=(m : PowerSeries ℚ)*Q := by
      rw [derivative_pow]
      dsimp only [Q,t,f]
      rw [← pow_mul]
      calc
        _ = (m : PowerSeries ℚ)*((trinomial (PowerSeries.X : PowerSeries ℚ))^(n*(k+1))*(trinomial (PowerSeries.X : PowerSeries ℚ))^(m-1)*(PowerSeries.derivative ℚ) (trinomial (PowerSeries.X : PowerSeries ℚ))) := by ring
        _ = _ := by rw [← pow_add,show n*(k+1)+(m-1)=n*(k+1)+m-1 by omega]
    rw [hmul] at hA
    have hB := PowerSeries.coeff_derivative ((trinomial (PowerSeries.X : PowerSeries ℚ))^t) k
    rw [derivative_pow,mul_assoc] at hB
    change coeff k ((t : PowerSeries ℚ)*Q) = _ at hB
    have hC (r : ℕ) : (r : PowerSeries ℚ)=C (r : ℚ) := by simp
    rw [hC,coeff_C_mul] at hA hB
    have hK : (k : ℚ)+1 ≠ 0 := by positivity
    apply mul_right_cancel₀ hK
    change ((t : ℕ) : ℚ)*coeff (k+1) (P^m)*((k:ℚ)+1) =
      (m:ℚ)*coeff (k+1) ((trinomial (PowerSeries.X : PowerSeries ℚ))^t)*((k:ℚ)+1)
    linear_combination -(t:ℚ)*hA+(m:ℚ)*hB

private theorem coeff_one_add_X (N k : ℕ) :
    coeff k ((1+X : PowerSeries ℚ)^N) = (N.choose k : ℚ) := by
  have h : (1+X : PowerSeries ℚ)^N =
      (((1 : Polynomial ℚ) + Polynomial.X)^N).toPowerSeries := by simp
  rw [h,Polynomial.coeff_coe,Polynomial.coeff_one_add_X_pow]

theorem coeff_trinomial (N k : ℕ) : coeff k ((trinomial (PowerSeries.X : PowerSeries ℚ))^N) = signedSum N k := by
  have hbase : (trinomial (PowerSeries.X : PowerSeries ℚ))=(1+(X : PowerSeries ℚ))^2 + (-X) := by unfold trinomial; ring
  rw [hbase,add_comm,add_pow,map_sum]
  unfold signedSum
  let B : PowerSeries ℚ := (1+X)^2
  let term (j : ℕ) := coeff k ((-X : PowerSeries ℚ)^j*B^(N-j)*((N.choose j : ℕ) : PowerSeries ℚ))
  change (∑ j ∈ range (N+1), term j) = _
  let s := range (max N k+1)
  have hleft (j : ℕ) (hj : j ∉ range (N+1)) : term j=0 := by
    have h : N < j := by simpa [mem_range] using hj
    simp [term,Nat.choose_eq_zero_of_lt h]
  have hright (j : ℕ) (hj : j ∉ range (k+1)) : term j=0 := by
    have h : k < j := by simpa [mem_range] using hj
    dsimp only [term]
    rw [neg_pow]
    have hp :
        (-1 : PowerSeries ℚ)^j*X^j*B^(N-j)*((N.choose j : ℕ) : PowerSeries ℚ) =
          X^j*((-1)^j*B^(N-j)*((N.choose j : ℕ) : PowerSeries ℚ)) := by ring
    rw [hp,coeff_X_pow_mul',if_neg (not_le.mpr h)]
  have hn : range (N+1) ⊆ s := range_mono (Nat.succ_le_succ (le_max_left _ _))
  have hk : range (k+1) ⊆ s := range_mono (Nat.succ_le_succ (le_max_right _ _))
  have hsum : (∑ j ∈ range (N+1), term j)=(∑ j ∈ range (k+1), term j) :=
    (sum_subset hn (fun j _ hj => hleft j hj)).trans (sum_subset hk (fun j _ hj => hright j hj)).symm
  rw [hsum]
  apply sum_congr rfl
  intro j hj
  have hjk : j ≤ k := by have := mem_range.mp hj; omega
  by_cases hjN : j ≤ N
  · dsimp only [term]
    rw [neg_pow]
    have hc : ((N.choose j : ℕ) : PowerSeries ℚ) = C (N.choose j : ℚ) := by simp
    have hs : (-1 : PowerSeries ℚ)^j = C ((-1 : ℚ)^j) := by rw [map_pow,map_neg,map_one]
    rw [hc,hs]
    have h : C ((-1 : ℚ)^j)*X^j*B^(N-j)*C (N.choose j : ℚ) =
        C ((-1 : ℚ)^j)*C (N.choose j : ℚ)*(X^j*B^(N-j)) := by ring
    rw [h,mul_assoc,coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',if_pos hjk]
    dsimp only [B]
    rw [← pow_mul,show 2*(N-j)=2*N-2*j by omega,coeff_one_add_X]
    ring
  · have hz := Nat.choose_eq_zero_of_lt (show N < j by omega)
    simp [term,hz]

theorem coeff_native {n : ℕ} {P : PowerSeries ℚ} (hP : Native n P) (m k : ℕ) (hm : 0 < m) :
    coeff k (P^m)=(m:ℚ)/((n*k+m:ℕ):ℚ)*signedSum (n*k+m) k := by
  have h := coeff_power_transport hP m k hm
  rw [coeff_trinomial] at h
  have ht : ((n*k+m:ℕ):ℚ) ≠ 0 := by exact_mod_cast (show n*k+m≠0 by omega)
  apply mul_left_cancel₀ ht
  rw [h]
  field_simp

end A261440
end

end

section

noncomputable section
namespace A261440
open Finset PowerSeries OMA.S_oeis_a261440


private theorem base_log_derivative : (1+X : PowerSeries ℚ)*(PowerSeries.derivative ℚ) (PowerSeries.log ℚ)=1 := by
  ext i
  cases i with
  | zero =>
    rw [coeff_zero_eq_constantCoeff,map_mul,map_add]
    simp only [map_one, constantCoeff_X, add_zero, one_mul]
    rw [← coeff_zero_eq_constantCoeff,deriv_log,coeff_mk]
    simp
  | succ i =>
    rw [add_mul,one_mul,map_add,coeff_succ_X_mul,deriv_log,coeff_mk,coeff_mk,pow_succ]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, mul_neg, mul_one,
      neg_add_cancel, coeff_one, Nat.succ_ne_zero, if_false]

theorem derivative_logOf {P : PowerSeries ℚ} (hP : P.constantCoeff=1) :
    (PowerSeries.derivative ℚ) (logOf P)=P⁻¹*(PowerSeries.derivative ℚ) P := by
  have hsub : HasSubst (P-1) := HasSubst.of_constantCoeff_zero' (by simp [hP])
  have hOne : (1 : PowerSeries ℚ).subst (P-1)=1 := by
    rw [← coe_substAlgHom hsub,map_one]
  have ha := congrArg (fun G : PowerSeries ℚ => G.subst (P-1)) base_log_derivative
  change (((1+X : PowerSeries ℚ)*(PowerSeries.derivative ℚ) (PowerSeries.log ℚ)).subst (P-1)) =
    (1 : PowerSeries ℚ).subst (P-1) at ha
  rw [subst_mul hsub,subst_add hsub,hOne,subst_X hsub,add_sub_cancel] at ha
  have hinv : ((PowerSeries.derivative ℚ) (PowerSeries.log ℚ)).subst (P-1)=P⁻¹ := by
    apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp [hP])).mpr
    simpa only [mul_comm] using ha
  rw [logOf_eq,derivative_subst hsub,hinv,map_sub,PowerSeries.derivative_one,sub_zero]

theorem logOf_substitute {P U : PowerSeries ℚ} (hP : P.constantCoeff=1) (hU : HasSubst U) :
    (logOf P).subst U=logOf (P.subst U) := by
  have hsub : HasSubst (P-1) := HasSubst.of_constantCoeff_zero' (by simp [hP])
  have hOne : (1 : PowerSeries ℚ).subst U=1 := by rw [← coe_substAlgHom hU,map_one]
  rw [logOf_eq,subst_comp_subst_apply hsub hU,subst_sub hU,hOne,← logOf_eq]

theorem exp_subst_logOf {P : PowerSeries ℚ} (hP : P.constantCoeff=1) :
    (exp ℚ).subst (logOf P)=P := by
  let G : PowerSeries ℚ := (exp ℚ).subst (logOf P)
  have h0 : (logOf P).constantCoeff=0 := constantCoeff_logOf hP
  have hsub : HasSubst (logOf P) := HasSubst.of_constantCoeff_zero' h0
  have hOne : (1 : PowerSeries ℚ).subst (logOf P)=1 := by rw [← coe_substAlgHom hsub,map_one]
  have hG : (G : PowerSeries ℚ).constantCoeff=1 := by
    have h := constantCoeff_subst_eq_zero h0 (exp ℚ-1) (by simp [constantCoeff_exp])
    change constantCoeff ((exp ℚ-1).subst (logOf P) : PowerSeries ℚ)=0 at h
    rw [subst_sub hsub,hOne,map_sub,map_one,sub_eq_zero] at h
    exact h
  have hdG : (PowerSeries.derivative ℚ) G=G*(P⁻¹*(PowerSeries.derivative ℚ) P) := by
    change (PowerSeries.derivative ℚ) ((exp ℚ).subst (logOf P))=_
    rw [derivative_subst hsub,derivative_exp,derivative_logOf hP]
  have he : (PowerSeries.derivative ℚ) (G*P⁻¹)=0 := by
    rw [Derivation.leibniz,hdG,derivative_inv']
    simp only [smul_eq_mul]
    ring
  have hi : G*P⁻¹=1 := by
    apply PowerSeries.derivative.ext
    · rw [he,PowerSeries.derivative_one]
    · rw [map_mul,PowerSeries.constantCoeff_inv,hP,inv_one,mul_one,map_one]
      exact hG
  have hp : P.constantCoeff≠0 := by simp [hP]
  change (G : PowerSeries ℚ)=P
  calc
    _ = (G*P⁻¹)*P := by rw [mul_assoc,PowerSeries.inv_mul_cancel P hp,mul_one]
    _ = _ := by rw [hi,one_mul]

theorem log_coefficient {n : ℕ} {P : PowerSeries ℚ} (hP : Native n P)
    (hn : 0 < n) (k : ℕ) (hk : 0 < k) :
    coeff k (logOf P)=(((n*k : ℕ):ℚ))⁻¹*signedSum (n*k) k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let t := n*(j+1)
  let Q : PowerSeries ℚ := (trinomial (PowerSeries.X : PowerSeries ℚ))^(t-1)*(PowerSeries.derivative ℚ) (trinomial (PowerSeries.X : PowerSeries ℚ))
  have ht : 0 < t := Nat.mul_pos hn (by omega)
  have hF : constantCoeff (trinomial (PowerSeries.X : PowerSeries ℚ))=1 := by simp [trinomial]
  have hsub : HasSubst (X*(f n)⁻¹) := HasSubst.of_constantCoeff_zero' (by simp)
  have hA := derivative_transport n (logOf P) j
  rw [logOf_substitute (native_constant hP) hsub,trinomial_substitution hP,derivative_logOf hF] at hA
  have hprod : (f n)^(j+1)*((trinomial (PowerSeries.X : PowerSeries ℚ))⁻¹*(PowerSeries.derivative ℚ) (trinomial (PowerSeries.X : PowerSeries ℚ)))=Q := by
    dsimp only [f,Q]
    rw [← pow_mul,← mul_assoc]
    change (trinomial (PowerSeries.X : PowerSeries ℚ))^t*(trinomial (PowerSeries.X : PowerSeries ℚ))⁻¹*(PowerSeries.derivative ℚ) (trinomial (PowerSeries.X : PowerSeries ℚ))=_
    have hpow : (trinomial (PowerSeries.X : PowerSeries ℚ))^t=(trinomial (PowerSeries.X : PowerSeries ℚ))^(t-1)*(trinomial (PowerSeries.X : PowerSeries ℚ)) := by rw [← pow_succ,Nat.sub_add_cancel ht]
    rw [hpow,mul_assoc _ (trinomial (PowerSeries.X : PowerSeries ℚ)) (trinomial (PowerSeries.X : PowerSeries ℚ))⁻¹,PowerSeries.mul_inv_cancel _ (by simp [hF]),mul_one]
  rw [hprod,coeff_derivative] at hA
  have hB := PowerSeries.coeff_derivative ((trinomial (PowerSeries.X : PowerSeries ℚ))^t) j
  rw [derivative_pow,mul_assoc] at hB
  have hC : (t : PowerSeries ℚ)=C (t:ℚ) := by simp
  rw [hC,coeff_C_mul] at hB
  change (t:ℚ)*coeff j Q = _ at hB
  have h : (t:ℚ)*coeff (j+1) (logOf P)= coeff (j+1) ((trinomial (PowerSeries.X : PowerSeries ℚ))^t) := by
    apply mul_right_cancel₀ (by positivity : (j:ℚ)+1≠0)
    linear_combination -(t:ℚ)*hA+hB
  have htq : (t:ℚ)≠0 := by exact_mod_cast ht.ne'
  apply mul_left_cancel₀ htq
  rw [h,coeff_trinomial]
  change signedSum t (j+1) = (t:ℚ)*((t:ℚ)⁻¹*signedSum t (j+1))
  rw [← mul_assoc,mul_inv_cancel₀ htq,one_mul]

theorem log_series {n : ℕ} {P : PowerSeries ℚ} (hP : Native n P) (hn : 0 < n) :
    logarithmicSeries n=logOf P := by
  ext k
  rw [logarithmicSeries,coeff_mk]
  cases k with
  | zero => rw [if_pos rfl,coeff_zero_eq_constantCoeff,constantCoeff_logOf (native_constant hP)]
  | succ k => rw [if_neg (Nat.succ_ne_zero _),log_coefficient hP hn _ (by omega)]

end A261440
end

end

section

namespace A261440Path
open OMA.S_oeis_a261440

abbrev State (n L h : ℕ) := {w : List ℕ // w.length = L ∧ IsPath n h w}

lemma balance {n h : ℕ} {w : List ℕ} (hw : IsPath n h w) : h + n*w.sum = w.length := by
  induction w generalizing h with
  | nil => simpa only [IsPath,List.sum_nil,mul_zero,add_zero,List.length_nil] using hw
  | cons r w ih =>
    obtain ⟨_,hp,ht⟩ := hw
    have hb := ih ht
    have he : h+n*r-1+1 = h+n*r := Nat.sub_add_cancel hp
    simp only [List.sum_cons,List.length_cons,Nat.mul_add]
    omega

noncomputable def stepEquiv (n L h : ℕ) : State n (L+1) h ≃
    Σ r : Fin 3, {t : State n L (h+n*r.val-1) // 0  <  h+n*r.val} where
  toFun w := by
    rcases w with ⟨w,hlen,hpath⟩
    cases w with
    | nil => simp at hlen
    | cons r t =>
      obtain ⟨hr,hp,ht⟩ := hpath
      refine ⟨⟨r,by omega⟩,⟨⟨t,?_,ht⟩,hp⟩⟩
      simpa using hlen
  invFun s := ⟨s.1.val :: s.2.val.val,by simp [s.2.val.prop.1],
    ⟨by have hh := s.1.isLt;omega,s.2.prop,s.2.val.prop.2⟩⟩
  left_inv w := by
    rcases w with ⟨w,hlen,hpath⟩
    cases w with
    | nil => simp at hlen
    | cons r t =>
      rcases hpath with ⟨hr,hp,ht⟩
      rfl
  right_inv s := by
    rcases s with ⟨⟨r,hr⟩,⟨⟨t,htlen,htpath⟩,hp⟩⟩
    rfl

instance zeroSubsingleton (n h : ℕ) : Subsingleton (State n 0 h) := by
  refine ⟨?_⟩
  intro a b
  apply Subtype.ext
  have ha : a.val = [] := List.length_eq_zero_iff.mp a.prop.1
  have hb : b.val = [] := List.length_eq_zero_iff.mp b.prop.1
  rw [ha,hb]

instance stateFinite (n L h : ℕ) : Finite (State n L h) := by
  induction L generalizing h with
  | zero => infer_instance
  | succ L ih =>
    letI (r : Fin 3) : Finite (State n L (h+n*r.val-1)) := ih _
    exact Finite.of_equiv (Σ r : Fin 3, {t : State n L (h+n*r.val-1) // 0  <  h+n*r.val})
      (stepEquiv n L h).symm

lemma pathCount_zero_of_lt (n L h : ℕ) (hh : L  <  h) : pathCount n L h = 0 := by
  change Nat.card (State n L h) = 0
  apply Nat.card_eq_zero.mpr
  left
  refine ⟨fun w => ?_⟩
  have hb := balance w.prop.2
  rw [w.prop.1] at hb
  omega

lemma pathCount_zero (n h : ℕ) : pathCount n 0 h = if h=0 then 1 else 0 := by
  by_cases hh : h=0
  · subst h
    letI : Nonempty (State n 0 0) := ⟨⟨[],by simp [IsPath]⟩⟩
    change Nat.card (State n 0 0) = 1
    exact Nat.card_unique
  · rw [if_neg hh]
    exact pathCount_zero_of_lt n 0 h (by omega)

lemma pathCount_succ_sum (n L h : ℕ) :
    pathCount n (L+1) h = ∑ r : Fin 3,
      if 0  <  h+n*r.val then pathCount n L (h+n*r.val-1) else 0 := by
  classical
  change Nat.card (State n (L+1) h) = _
  rw [Nat.card_congr (stepEquiv n L h),Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hp : 0  <  h+n*r.val
  · rw [if_pos hp]
    let e : {t : State n L (h+n*r.val-1) // 0  <  h+n*r.val} ≃ State n L (h+n*r.val-1) :=
      { toFun := Subtype.val
        invFun := fun t => ⟨t,hp⟩
        left_inv := fun t => rfl
        right_inv := fun t => rfl }
    exact Nat.card_congr e
  · rw [if_neg hp]
    apply Nat.card_eq_zero.mpr
    left
    exact ⟨fun t => hp t.prop⟩

lemma pathCount_succ (n L h : ℕ) : pathCount n (L+1) h =
    (if 0  <  h then pathCount n L (h-1) else 0) +
    (if 0  <  h+n then pathCount n L (h+n-1) else 0) +
    (if 0  <  h+2*n then pathCount n L (h+2*n-1) else 0) := by
  rw [pathCount_succ_sum]
  simp [Fin.sum_univ_succ,Nat.mul_comm,add_assoc]
  split <;> simp_all
end A261440Path

end

section

noncomputable section
namespace A261440Path
open PowerSeries OMA.S_oeis_a261440

lemma path_series (n : ℕ) (Q T : PowerSeries ℚ)
    (hQ : constantCoeff Q = 1) (hT : T = X * Q)
    (heq : T = X * (1 + T^n + T^(2*n))) (L h : ℕ) :
    (pathCount n L h : ℚ) = coeff (L+1) (T^(h+1)) := by
  induction L generalizing h with
  | zero =>
    rw [pathCount_zero]
    by_cases hh : h = 0
    · subst h
      simp [hT,hQ]
    · have hh1 : ¬ h+1  ≤  1 := by omega
      simp [hT,mul_pow,coeff_X_pow_mul',hh,hh1]
  | succ L ih =>
    have hc (a : ℕ) :
        (if 0  <  a then (pathCount n L (a-1) : ℚ) else 0) =
          coeff (L+1) (T^a) := by
      by_cases ha : 0  <  a
      · rw [if_pos ha,ih,Nat.sub_add_cancel ha]
      · have hz : a = 0 := by omega
        subst a
        simp
    have ht : T^(h+1) = X * (T^h + T^(h+n) + T^(h+2*n)) := by
      calc
        T^(h+1) = T^h * T := pow_succ T h
        _ = T^h * (X*(1+T^n+T^(2*n))) := by rw [← heq]
        _ = X * (T^h + T^(h+n) + T^(h+2*n)) := by simp only [pow_add]; ring
    rw [pathCount_succ]
    push_cast
    rw [hc h,hc (h+n),hc (h+2*n),ht]
    simpa only [pow_one,map_add] using
      (coeff_X_pow_mul (T^h + T^(h+n) + T^(h+2*n)) 1 (L+1)).symm

lemma native_paths {n : ℕ} (hn : 0  <  n) (P : PowerSeries ℚ)
    (hP : Native n P) (m k : ℕ) (hm : 0  <  m) :
    (pathCount n (n*k+m-1) (m-1) : ℚ) = coeff k (P^m) := by
  let Q : PowerSeries ℚ := P.subst (X^n)
  let T : PowerSeries ℚ := X*Q
  have hn0 : n ≠ 0 := by omega
  have hs : HasSubst (X^n : PowerSeries ℚ) := .X_pow hn0
  have hP0 : constantCoeff P = 1 := by
    have hc := congrArg constantCoeff hP
    simpa [Native] using hc
  have hQ : constantCoeff Q = 1 := by simpa [Q,hn0] using hP0
  have heqQ : Q = 1+X^n*Q^n+(X^n)^2*Q^(2*n) := by
    have hc := congrArg (fun f : PowerSeries ℚ => f.subst (X^n : PowerSeries ℚ)) hP
    have hone : (1 : PowerSeries ℚ).subst (X^n : PowerSeries ℚ) = 1 := by
      rw [← coe_substAlgHom hs,map_one]
    simpa only [subst_add hs,subst_mul hs,subst_pow hs,subst_X hs,hone] using hc
  have heqT : T = X*(1+T^n+T^(2*n)) := by
    change X*Q = X*(1+(X*Q)^n+(X*Q)^(2*n))
    calc
      X*Q = X*(1+X^n*Q^n+(X^n)^2*Q^(2*n)) := congrArg (fun z => X*z) heqQ
      _ = X*(1+(X*Q)^n+(X*Q)^(2*n)) := by
        have hpow : (X^n : PowerSeries ℚ)^2 = X^(2*n) := by
          rw [← pow_mul,Nat.mul_comm n 2]
        simp only [mul_pow,hpow]
  have hc := path_series n Q T hQ rfl heqT (n*k+m-1) (m-1)
  have hlen : n*k+m-1+1 = n*k+m := Nat.sub_add_cancel (by omega)
  rw [hlen,Nat.sub_add_cancel hm] at hc
  rw [hc]
  dsimp [T]
  rw [mul_pow,coeff_X_pow_mul]
  rw [show Q^m = (P^m).subst (X^n) by exact (subst_pow hs P m).symm]
  simp [coeff_subst_X_pow hn0,Nat.mul_div_cancel_left k hn]

lemma native_paths_zero {n : ℕ} (hn : 0  <  n) (P : PowerSeries ℚ)
    (hP : Native n P) (k : ℕ) :
    (pathCount n (n*k) 0 : ℚ) = coeff k P := by
  simpa using native_paths hn P hP 1 k (by omega)
end A261440Path

end

section

namespace A261440
open OMA.S_oeis_a261440 PowerSeries

theorem complete : type_of% @OMA.S_oeis_a261440.main := by
  refine ⟨native_exists_unique, fun n P hP => ⟨?_, ?_⟩⟩
  · intro k
    simpa only [pow_one,Nat.cast_one,one_div] using
      (coeff_native hP 1 k (by decide : 0  <  (1:ℕ)))
  · intro hn
    refine ⟨fun m k hm => coeff_native hP m k hm,
      fun k => A261440Path.native_paths_zero hn P hP k,
      fun m k hm => A261440Path.native_paths hn P hP m k hm,
      fun k hk => log_coefficient hP hn k hk, ?_⟩
    rw [log_series hP hn,exp_subst_logOf (native_constant hP)]

end A261440

end

theorem OMA.solution : type_of% @OMA.S_oeis_a261440.main := A261440.complete
