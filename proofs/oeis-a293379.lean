import OMAStatements.S_oeis_a293379

/-! For every degree cutoff, polynomial approximation in exp(x) gives an integer linear combination of power sequences for the normalized coefficients. Finite products of integral powers of 1-jX realize these moments, so uniqueness of the differential recurrence proves integrality through the cutoff. -/

namespace OMA.A293379
open PowerSeries
open OMA.S_oeis_a293379

private noncomputable def picard : ℕ → Polynomial ℤ
  | 0 => 0
  | n + 1 => Polynomial.X - 1 + picard n ^ 2

private noncomputable def evalExp (p : Polynomial ℤ) : PowerSeries ℚ :=
  p.eval₂ ((PowerSeries.C (R := ℚ)).comp (Int.castRingHom ℚ)) (exp ℚ)

private theorem eval_succ (n : ℕ) :
    evalExp (picard (n+1)) = exp ℚ - 1 + evalExp (picard n)^2 := by
  simp [evalExp, picard, Polynomial.eval₂_sub, Polynomial.eval₂_pow]

private theorem approx {F : PowerSeries ℚ} (hF : IsEgfA052886 F) (n : ℕ) :
    X^(n+1) ∣ F - evalExp (picard n) := by
  induction n with
  | zero => simpa [picard,evalExp,X_dvd_iff] using hF.1
  | succ n ih =>
    have c0 : constantCoeff (evalExp (picard n)) = 0 := by
      have h := (X_pow_dvd_iff.mp ih) 0 (Nat.zero_lt_succ n)
      simpa [coeff_zero_eq_constantCoeff,hF.1] using h
    have d : X ∣ F + evalExp (picard n) :=
      X_dvd_iff.mpr (by simp [hF.1,c0])
    rw [pow_succ, eval_succ, ← hF.2]
    convert mul_dvd_mul ih d using 1
    ring

/-- A finite integer polynomial in exp(x) supplies all exponential moments through any given degree. -/
theorem moment_window {F : PowerSeries ℚ} (hF : IsEgfA052886 F) (N : ℕ) :
    ∃ (S : Finset ℕ) (b : ℕ → ℤ), ∀ n ≤ N, (n.factorial : ℚ) * PowerSeries.coeff n F =
      ∑ j ∈ S, (b j : ℚ) * (j : ℚ)^n := by
  let p := picard N
  refine ⟨p.support,p.coeff,?_⟩
  intro n hn
  have cn := (X_pow_dvd_iff.mp (approx hF N)) n (Nat.lt_succ_of_le hn)
  have eqn : coeff n F = coeff n (evalExp p) := sub_eq_zero.mp (by simpa [p] using cn)
  rw [eqn,evalExp,Polynomial.eval₂_eq_sum,Polynomial.sum_def,map_sum,Finset.mul_sum]
  change ∑ j ∈ p.support, _ = ∑ j ∈ p.support, _
  apply Finset.sum_congr rfl
  intro j _
  simp only [RingHom.comp_apply, Int.coe_castRingHom, coeff_C_mul, exp_pow_eq_rescale_exp,
    coeff_rescale, coeff_exp, Algebra.algebraMap_self_apply]
  field_simp

end OMA.A293379

namespace OMA.A293379

open PowerSeries

private abbrev ZSeries := PowerSeries ℤ

/-- An integer series with constant term one and the prescribed logarithmic derivative. -/
private def Realizes (G : ZSeries) : Prop :=
  ∃ U : ZSeries, constantCoeff U = 1 ∧ X * derivative ℤ U = U * G

private theorem realizes_zero : Realizes 0 := ⟨1, by simp, by simp⟩

private theorem realizes_add {G H : ZSeries} (g : Realizes G) (h : Realizes H) :
    Realizes (G+H) := by
  obtain ⟨U,u,du⟩ := g
  obtain ⟨V,v,dv⟩ := h
  refine ⟨U*V,by simp [u,v],?_⟩
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  linear_combination V*du + U*dv

private theorem realizes_nat {G : ZSeries} (g : Realizes G) (a : ℕ) :
    Realizes (C (a:ℤ)*G) := by
  induction a with
  | zero => simpa using realizes_zero
  | succ n ih =>
    convert realizes_add ih g using 1
    simp only [Nat.cast_succ,map_add,map_one]
    ring

private noncomputable def geom (j : ℕ) : ZSeries := mk (fun n => (j:ℤ)^n)

private theorem geom_inv (j : ℕ) : geom j * (1-C (j:ℤ)*X) = 1 := by
  ext n
  cases n with
  | zero => simp [geom]
  | succ n =>
    rw [mul_sub,mul_one,←mul_assoc,map_sub,coeff_succ_mul_X,coeff_mul_C]
    simp [geom,pow_succ,coeff_one]

private theorem realizes_signed_geom (j : ℕ) (b : ℤ) : Realizes (C b*(geom j-1)) := by
  let T : ZSeries := 1-C (j:ℤ)*X
  have inv : geom j * T = 1 := geom_inv j
  have dT : derivative ℤ T = -C (j:ℤ) := by simp [T,Derivation.leibniz]
  have base : geom j-1 = geom j*C (j:ℤ)*X := by
    dsimp [T] at inv
    linear_combination inv
  have der := congrArg (derivative ℤ) inv
  simp only [Derivation.leibniz,smul_eq_mul,derivative_one,dT] at der
  have pos : Realizes (geom j-1) := by
    refine ⟨geom j,by simp [geom],?_⟩
    rw [base]
    linear_combination X * geom j * der - X * derivative ℤ (geom j) * inv
  have neg : Realizes (-(geom j-1)) := by
    refine ⟨T,by simp [T],?_⟩
    rw [dT,base]
    linear_combination C (j:ℤ) * X * inv
  cases b with
  | ofNat n => exact realizes_nat pos n
  | negSucc n =>
    convert realizes_nat neg (n+1) using 1
    change C (-((n+1:ℕ):ℤ))*(geom j-1) = _
    rw [map_neg]
    ring

/-- Integer linear combinations of powers are logarithmic derivatives of integer
series: each weight contributes an integral (possibly signed) power of 1-jX. -/
theorem signed_product (S : Finset ℕ) (b : ℕ → ℤ) :
    ∃ U : PowerSeries ℤ, constantCoeff U = 1 ∧ X * derivative ℤ U =
      U * mk (fun n => if n=0 then 0 else ∑ j∈S, b j*(j:ℤ)^n) := by
  have all : Realizes (∑ j∈S, C (b j)*(geom j-1)) := by
    induction S using Finset.induction_on with
    | empty => simpa using realizes_zero
    | insert j S hj ih =>
      rw [Finset.sum_insert hj]
      exact realizes_add (realizes_signed_geom j (b j)) ih
  have eq : (∑ j∈S, C (b j)*(geom j-1)) =
      mk (fun n => if n=0 then 0 else ∑ j∈S, b j*(j:ℤ)^n) := by
    ext n
    by_cases hn : n=0
    · subst n
      simp [geom]
    · simp only [map_sum,coeff_C_mul,map_sub,geom,coeff_mk,coeff_one,if_neg hn,sub_zero]
  exact eq ▸ all

end OMA.A293379

namespace OMA.A293379
open PowerSeries OMA.S_oeis_a293379

private theorem weighted_coeff {R : Type*} [CommSemiring R] (f : PowerSeries R) (n : ℕ) :
    coeff (n+1) (X * derivative R f) = coeff (n+1) f * (n+1) := by
  conv_lhs => rw [← pow_one (X : PowerSeries R), coeff_X_pow_mul']
  simp [coeff_derivative]

private theorem map_der (f : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom ℚ) (derivative ℤ f) =
      derivative ℚ (PowerSeries.map (Int.castRingHom ℚ) f) := by
  ext n
  simp [coeff_map, coeff_derivative]

private theorem coefficient_unique {A B M V : PowerSeries ℚ} (N : ℕ)
    (h0 : constantCoeff A = constantCoeff B) (hM : coeff 0 M = 0)
    (hA : X * derivative ℚ A = A*M) (hB : X * derivative ℚ B = B*V)
    (hmatch : ∀ n ≤ N, coeff n M = coeff n V) :
    coeff N A = coeff N B := by
  suffices ∀ n ≤ N, coeff n A = coeff n B from this N le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have ea := congrArg (coeff (n+1)) hA
      have eb := congrArg (coeff (n+1)) hB
      rw [weighted_coeff,coeff_mul] at ea eb
      have hs : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+1), coeff p.1 A * coeff p.2 M =
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+1), coeff p.1 B * coeff p.2 V := by
        apply Finset.sum_congr rfl
        intro p hp
        have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [← hmatch p.2 (by omega)]
        by_cases hz : p.2=0
        · simp [hz,hM]
        · rw [ih p.1 (by omega) (by omega)]
      have h := ea.trans (hs.trans eb.symm)
      exact mul_right_cancel₀ (show (n:ℚ)+1 ≠ 0 by positivity) h

theorem integral_at {F A : PowerSeries ℚ} (hf : IsEgfA052886 F) (ha : IsGf F A)
    (N : ℕ) (S : Finset ℕ) (b : ℕ → ℤ)
    (hm : ∀ n ≤ N, (n.factorial : ℚ)*coeff n F = ∑ j ∈ S,(b j : ℚ)*(j : ℚ)^n)
    (U : PowerSeries ℤ) (hu : constantCoeff U = 1)
    (hder : X * derivative ℤ U = U * PowerSeries.mk
      (fun n => if n=0 then 0 else ∑ j ∈ S, b j*(j : ℤ)^n)) :
    ∃ z : ℤ, coeff N A = z := by
  let h := Int.castRingHom ℚ
  let V : PowerSeries ℤ := PowerSeries.mk (fun n => if n=0 then 0 else ∑ j ∈ S,b j*(j:ℤ)^n)
  have e := congrArg (PowerSeries.map h) hder
  change PowerSeries.map h (X * derivative ℤ U) = PowerSeries.map h (U * V) at e
  rw [map_mul,map_X,map_mul,map_der] at e
  have hB : constantCoeff (PowerSeries.map h U) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,hu,map_one]
  refine ⟨coeff N U, ?_⟩
  change coeff N A = h (coeff N U)
  rw [← coeff_map h N U]
  refine coefficient_unique N (ha.1.trans hB.symm) ?_ ha.2 e ?_
  · rw [coeff_mk, coeff_zero_eq_constantCoeff_apply, hf.1, mul_zero]
  · intro n hn
    rw [coeff_mk,coeff_map]
    dsimp only [V]
    rw [coeff_mk]
    by_cases hz : n=0
    · subst n
      simp [hf.1,coeff_zero_eq_constantCoeff_apply]
    · rw [if_neg hz,hm n hn]
      simp [h]

end OMA.A293379

theorem OMA.solution : type_of% @OMA.S_oeis_a293379.main := by
  intro F A hf ha N
  obtain ⟨S,b,hm⟩ := OMA.A293379.moment_window hf N
  obtain ⟨U,hu,hd⟩ := OMA.A293379.signed_product S b
  exact OMA.A293379.integral_at hf ha N S b hm U hu hd
