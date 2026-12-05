import OMAStatements.S_oeis_a305757

/-!
# Divisibility of the Euler exponents of q(j + 144k)

A series congruent to one modulo 144 with constant coefficient one has an
integral 24th root. We construct it by inverting the substitution
((1 + 6X)^24 − 1)/144, whose linear coefficient is one. Removing successive
Euler factors then shows that taking a 24th power multiplies each exponent by 24.

For the general root-integrality criterion and the unshifted modular invariant,
see Heninger, Rains and Sloane, https://arxiv.org/abs/math/0509316.
-/

namespace EulerShiftProof
open PowerSeries OMA.S_oeis_a305757

/-- A series with first available coefficient c in degree n+1. -/
private def Lead (n : ℕ) (F : ℤ⟦X⟧) (c : ℤ) : Prop :=
  ∃ T : ℤ⟦X⟧, F = 1 + X^(n+1)*T ∧ constantCoeff T = c

private theorem lead_coeff {n F c} (h : Lead n F c) : coeff (n+1) F = c := by
  obtain ⟨T,rfl,h⟩ := h
  rw [map_add, coeff_one, if_neg (by omega), zero_add]
  simpa only [zero_add, coeff_zero_eq_constantCoeff_apply, h] using
    coeff_X_pow_mul T (n+1) 0

private theorem lead_one (n : ℕ) : Lead n 1 0 :=
  ⟨0, by simp, by simp⟩

private theorem lead_mul {n F G b c} (hF : Lead n F b) (hG : Lead n G c) :
    Lead n (F*G) (b+c) := by
  obtain ⟨T,rfl,rfl⟩ := hF
  obtain ⟨U,rfl,rfl⟩ := hG
  exact ⟨T+U+X^(n+1)*T*U, by ring, by simp⟩

private theorem lead_pow {n F c} (h : Lead n F c) (m : ℕ) :
    Lead n (F^m) ((m:ℤ)*c) := by
  induction m with
  | zero => simpa using lead_one n
  | succ m ih => simpa [pow_succ, add_mul] using lead_mul ih h

private theorem lead_inv {n c} {u : (ℤ⟦X⟧)ˣ} (h : Lead n (u:ℤ⟦X⟧) c) :
    Lead n ((↑u⁻¹):ℤ⟦X⟧) (-c) := by
  obtain ⟨T,hu,rfl⟩ := h
  have e := u.val_inv
  have hcc := congrArg (constantCoeff (R:=ℤ)) e
  rw [map_mul, hu] at hcc
  simp at hcc
  refine ⟨-T*(↑u⁻¹:ℤ⟦X⟧), ?_, by simp [hcc]⟩
  rw [hu] at e
  linear_combination e

private theorem lead_zpow {n c} {u : (ℤ⟦X⟧)ˣ} (h : Lead n (u:ℤ⟦X⟧) c) (z : ℤ) :
    Lead n (↑(u^z):ℤ⟦X⟧) (z*c) := by
  cases z with
  | ofNat m => simpa using lead_pow h m
  | negSucc m =>
    have hi := lead_inv (u:=u^(m+1)) (by simpa using lead_pow h (m+1))
    have hz : Int.negSucc m * c = -(((m+1:ℕ):ℤ)*c) := by
      rw [show Int.negSucc m = -((m:ℤ)+1) by omega]
      push_cast
      ring
    rw [hz, zpow_negSucc]
    exact hi

private theorem factor_lead (n : ℕ) : Lead n (↑(factor n):ℤ⟦X⟧) (-1) := by
  change Lead n (1-X^(n+1)) (-1)
  exact ⟨-1, by ring, by simp⟩

private theorem normalized (F : ℤ⟦X⟧) (hF : constantCoeff F = 1) (n : ℕ) :
    ∃ c, Lead n (remainder F n) c := by
  induction n with
  | zero =>
    obtain ⟨T,hT⟩ := X_dvd_iff.mpr (show constantCoeff (F-1)=0 by simp [hF])
    exact ⟨_,T,by simpa [remainder] using (sub_eq_iff_eq_add.mp hT).trans (add_comm ..),rfl⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    have hh := lead_mul hc (lead_zpow (factor_lead n) c)
    obtain ⟨T,hT,h0⟩ := hh
    have hz : constantCoeff T = 0 := by simpa using h0
    obtain ⟨U,hU⟩ := X_dvd_iff.mpr hz
    refine ⟨_,U,?_,rfl⟩
    change remainder F n * ↑(factor n ^ coeff (n+1) (remainder F n)) = _
    rw [lead_coeff hc, hT, hU, pow_succ (X:ℤ⟦X⟧) (n+1)]
    ring

private theorem power_remainder (F : ℤ⟦X⟧) (hF : constantCoeff F = 1) (n : ℕ) :
    remainder (F^24) n = (remainder F n)^24 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨c,hc⟩ := normalized F hF n
    change remainder (F^24) n * ↑(factor n ^ coeff (n+1) (remainder (F^24) n)) = _
    rw [ih, lead_coeff (lead_pow hc 24)]
    change _ = (remainder F n * ↑(factor n ^ coeff (n+1) (remainder F n)))^24
    rw [lead_coeff hc, mul_pow]
    norm_num only [Nat.cast_ofNat]
    rw [mul_comm (24:ℤ) c, zpow_mul]
    simp

private theorem exponent_power (F : ℤ⟦X⟧) (hF : constantCoeff F = 1) (n : ℕ) :
    24 ∣ exponent (F^24) n := by
  obtain ⟨c,hc⟩ := normalized F hF n
  exact ⟨c, by simpa only [exponent, power_remainder F hF n, Nat.cast_ofNat] using lead_coeff (lead_pow hc 24)⟩

private theorem root24 (T : ℤ⟦X⟧) (hT : constantCoeff T = 0) :
    ∃ Y : ℤ⟦X⟧, constantCoeff Y = 0 ∧ (1+6*Y)^24 = 1+144*T := by
  let x : ℤ⟦X⟧ := X
  let a := 1 + 3*x
  let b := a + 6*x*a^2
  let c := b + 12*x*b^2
  let e := c + 48*x*c^2 + 768*x^2*c^3
  let P := x*e
  have h0 : constantCoeff P = 0 := by simp [P,x]
  have h1 : IsUnit (coeff 1 P) := by
    simp [P,x,coeff_zero_eq_constantCoeff_apply,e,c,b,a]
  have identity : (1+6*x)^24 = 1+144*P := by
    dsimp [P,e,c,b,a]
    ring
  let G := P.substInvOfIsUnit h1
  have hg : HasSubst G := HasSubst.substInvOfIsUnit P h1
  let f := substAlgHom (R:=ℤ) hg
  have heq : f P = X := by
    simpa only [f, coe_substAlgHom] using P.subst_substInvOfIsUnit_right h0 h1
  have hx : f x = G := substAlgHom_X hg
  have hi := congrArg f identity
  simp only [map_add, map_mul, map_one, map_ofNat, map_pow, hx, heq] at hi
  have ht : HasSubst T := HasSubst.of_constantCoeff_zero hT
  let g := substAlgHom (R:=ℤ) ht
  refine ⟨g G, ?_, ?_⟩
  · simpa only [g, coe_substAlgHom, constantCoeff.eq_def] using
      constantCoeff_subst_eq_zero hT G (constantCoeff_substInvOfIsUnit P h1)
  · have h := congrArg g hi
    simpa only [map_add, map_mul, map_one, map_ofNat, map_pow, show g X = T from substAlgHom_X ht] using h

private theorem j_root (k : ℤ) :
    ∃ R : ℤ⟦X⟧, constantCoeff R = 1 ∧ shiftedJ k = R^24 := by
  have hp : constantCoeff partitions = 1 := rfl
  let u := (show IsUnit partitions from isUnit_iff_constantCoeff.mpr (hp ▸ isUnit_one)).unit
  let v : ℤ⟦X⟧ := ↑u⁻¹
  have huv : partitions * v = 1 := u.val_inv
  have hcan : partitions^24 * v^24 = 1 := by rw [← mul_pow, huv, one_pow]
  let s := sigmaSeries
  let E := 5*s + 1200*s^2 + 96000*s^3
  let T := E + C k*X*v^24
  have hs : constantCoeff s = 0 := by simp [s,sigmaSeries]
  have hT : constantCoeff T = 0 := by simp [T,E,hs]
  obtain ⟨Y,hY,he⟩ := root24 T hT
  refine ⟨partitions*(1+6*Y), by simp [hY,hp], ?_⟩
  rw [mul_pow, he]
  change (1+240*s)^3*partitions^24 + 144*C k*X = partitions^24*(1+144*(E+C k*X*v^24))
  dsimp [E]
  linear_combination -144*C k*X*hcan

end EulerShiftProof

theorem OMA.solution : type_of% @OMA.S_oeis_a305757.main := by
  intro k n
  obtain ⟨R,hR,he⟩ := EulerShiftProof.j_root k
  rw [he]
  exact EulerShiftProof.exponent_power R hR n
