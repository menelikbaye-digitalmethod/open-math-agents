import OMAStatements.S_oeis_a295766
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Credit: @menelikbaye-digitalmethod
namespace A295766

private theorem lift_square {R : Type*} [CommRing R] {u v : R}
    (h : ∃ w, u = v + 2*w) (e : ℕ) :
    ∃ w, u^(2^e) = v^(2^e) + 2^(e+1)*w := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w * (v^(2^e) + 2^e*w), ?_⟩
    rw [pow_succ 2 e, pow_mul, pow_mul, hw]
    simp only [pow_succ]
    ring

private theorem lift_power {R : Type*} [CommRing R] {u v : R}
    (h : ∃ w, u = v + 2*w) (e d : ℕ) :
    (2^(e+1) : R) ∣ u^(2^e*d) - v^(2^e*d) := by
  obtain ⟨w,hw⟩ := lift_square h e
  rw [pow_mul, pow_mul]
  apply dvd_trans _ (sub_dvd_pow_sub_pow _ _ d)
  exact ⟨w, by rw [hw]; ring⟩

private theorem first_difference (A V T : PowerSeries ℤ) (r m : ℕ)
    (hA : PowerSeries.constantCoeff A = 1) (hV : PowerSeries.constantCoeff V = 1)
    (h : A - V = PowerSeries.X^r*T) :
    ∃ Q : PowerSeries ℤ, A^m - V^m = PowerSeries.X^r*Q ∧
      PowerSeries.constantCoeff Q = (m : ℤ)*PowerSeries.constantCoeff T := by
  induction m with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨Q,hQ,hc⟩ := ih
    refine ⟨Q*A + V^m*T, ?_, ?_⟩
    · simp only [pow_succ]
      linear_combination A*hQ + V^m*h
    · simp [hc,hA,hV,add_mul]

private theorem split_at_degree (A C : PowerSeries ℤ) (r : ℕ) (hr : 0 < r)
    (h : ∀ j, j < r → Even (PowerSeries.coeff j A - PowerSeries.coeff j C)) :
    ∃ V W T : PowerSeries ℤ, V = C + 2*W ∧
      PowerSeries.constantCoeff V = PowerSeries.constantCoeff A ∧
      A - V = PowerSeries.X^r*T ∧ PowerSeries.coeff r V = PowerSeries.coeff r C := by
  let W : PowerSeries ℤ := PowerSeries.mk fun j =>
    if j < r then (PowerSeries.coeff j A - PowerSeries.coeff j C)/2 else 0
  let V := C + PowerSeries.C (2:ℤ)*W
  have low (j : ℕ) (hj : j < r) : PowerSeries.coeff j V = PowerSeries.coeff j A := by
    obtain ⟨v,hv⟩ := h j hj
    simp only [V, map_add, PowerSeries.coeff_C_mul, W, PowerSeries.coeff_mk, if_pos hj]
    omega
  have dvdX : (PowerSeries.X : PowerSeries ℤ)^r ∣ A - V := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro j hj
    rw [map_sub, low j hj, sub_self]
  obtain ⟨T,hT⟩ := dvdX
  refine ⟨V,W,T, ?_, ?_, hT, ?_⟩
  · simp [V]
  · simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using low 0 hr
  · simp only [V, map_add, PowerSeries.coeff_C_mul,W,PowerSeries.coeff_mk,
      lt_irrefl, if_false, mul_zero, add_zero]

private theorem coefficient_lift {V C : PowerSeries ℤ}
    (h : ∃ W, V = C + 2*W) (e d j : ℕ) :
    (2:ℤ)^(e+1) ∣ PowerSeries.coeff j (V^(2^e*d)) -
      PowerSeries.coeff j (C^(2^e*d)) := by
  obtain ⟨Q,hQ⟩ := lift_power h e d
  refine ⟨PowerSeries.coeff j Q, ?_⟩
  rw [← map_sub, hQ, ← map_ofNat (PowerSeries.C (R := ℤ)) 2,
    ← map_pow, PowerSeries.coeff_C_mul]

private theorem residual_step (A C : PowerSeries ℤ) {j e d : ℕ} (t : ℤ)
    (hA : PowerSeries.constantCoeff A = 1)
    (low : ∀ k, k < j+1 → Even (PowerSeries.coeff k A - PowerSeries.coeff k C))
    (hd : Odd d)
    (eqn : PowerSeries.coeff (j+1) (A^(2^e*d)) = t * PowerSeries.coeff j (A^(2^e*d)))
    (res : (2:ℤ)^(e+1) ∣ PowerSeries.coeff (j+1) (C^(2^e*d)) -
      t * PowerSeries.coeff j (C^(2^e*d))) :
    Even (PowerSeries.coeff (j+1) A - PowerSeries.coeff (j+1) C) := by
  obtain ⟨V,W,T,hW,hV,hT,hr⟩ := split_at_degree A C (j+1) (Nat.succ_pos _) low
  obtain ⟨Q,hQ,h0⟩ := first_difference A V T (j+1) (2^e*d) hA (hV.trans hA) hT
  have top := congrArg (PowerSeries.coeff (j+1) (R := ℤ)) hQ
  have prev := congrArg (PowerSeries.coeff j (R := ℤ)) hQ
  have one := congrArg (PowerSeries.coeff (j+1) (R := ℤ)) hT
  simp only [map_sub, PowerSeries.coeff_X_pow_mul', le_refl, if_true, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, hr] at top one
  simp only [map_sub, PowerSeries.coeff_X_pow_mul', Nat.not_succ_le_self, if_false] at prev
  obtain ⟨a,ha⟩ := coefficient_lift (C := C) ⟨W,hW⟩ e d (j+1)
  obtain ⟨b,hb⟩ := coefficient_lift (C := C) ⟨W,hW⟩ e d j
  obtain ⟨z,hz⟩ := res
  have hprod : ((2:ℤ)^e * d) * PowerSeries.constantCoeff T =
      (2:ℤ)^(e+1) * (t*b-a-z) := by
    push_cast at top
    linear_combination -top + eqn + t*prev + t*hb - ha - hz
  have hall : (2:ℤ)^e * ((d:ℤ) * PowerSeries.constantCoeff T) =
      (2:ℤ)^e * (2*(t*b-a-z)) := by
    rw [pow_succ] at hprod
    linear_combination hprod
  have he := mul_left_cancel₀ (show (2:ℤ)^e ≠ 0 by positivity) hall
  rw [one]
  obtain ⟨s,hs⟩ := hd
  have hodd : (d:ℤ) = 2*(s:ℤ)+1 := by exact_mod_cast hs
  have heven : PowerSeries.constantCoeff T =
      2*(t*b-a-z - s*PowerSeries.constantCoeff T) := by
    linear_combination he - PowerSeries.constantCoeff T * hodd
  exact ⟨t*b-a-z - s*PowerSeries.constantCoeff T, by linear_combination heven⟩



private theorem adjacent_powers (C : PowerSeries ℤ)
    (heq : C = 1 + PowerSeries.X*C^2) (m j : ℕ) :
    PowerSeries.coeff (j+1) (C^(m+1)) = PowerSeries.coeff (j+1) (C^m) +
      PowerSeries.coeff j (C^(m+2)) := by
  have h : C^(m+1) = C^m + PowerSeries.X*C^(m+2) := by
    simp only [pow_succ]
    linear_combination C^m * heq
  rw [h, map_add, PowerSeries.coeff_succ_X_mul]

private theorem ballot (C : PowerSeries ℤ) (h0 : PowerSeries.constantCoeff C = 1)
    (heq : C = 1 + PowerSeries.X*C^2) (m j : ℕ) :
    PowerSeries.coeff (j+1) (C^m) =
      (((m + 2*j + 1).choose (j+1) : ℕ) : ℤ) - ((m+2*j+1).choose j : ℤ) := by
  induction j generalizing m with
  | zero =>
    induction m with
    | zero => simp [PowerSeries.coeff_one]
    | succ m ih =>
      rw [adjacent_powers C heq m 0, ih, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [h0]
  | succ j ih =>
    induction m with
    | zero =>
      simp only [pow_zero, PowerSeries.coeff_one, Nat.succ_ne_zero, if_false, zero_add]
      rw [Nat.choose_symm_half (j+1)]
      ring
    | succ m im =>
      rw [adjacent_powers C heq m (j+1), im, ih (m+2)]
      let b := m+2*(j+1)+1
      have h₁ : m+1+2*(j+1)+1 = b+1 := by dsimp [b]; omega
      have h₂ : m+2+2*j+1 = b := by dsimp [b]; omega
      rw [h₁,h₂,Nat.choose_succ_succ' b (j+1), Nat.choose_succ_succ' b j]
      dsimp [b]
      ring

private theorem scaled_ballot (C : PowerSeries ℤ) (h0 : PowerSeries.constantCoeff C = 1)
    (heq : C = 1 + PowerSeries.X*C^2) (m j : ℕ) :
    ((m:ℤ)+1+j)*PowerSeries.coeff j (C^(m+1)) =
      ((m:ℤ)+1)*((m+2*j).choose j : ℤ) := by
  cases j with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply,h0]
  | succ k =>
    rw [ballot C h0 heq]
    let N := m + 2*(k+1)
    have hu : m+1+2*k+1 = N := by dsimp [N]; omega
    have hs : N-k = m+k+2 := by dsimp [N]; omega
    have hn := Nat.choose_succ_right_eq N k
    rw [hs] at hn
    have hi : (N.choose (k+1):ℤ)*(k+1) = (N.choose k:ℤ)*(m+k+2) := by exact_mod_cast hn
    rw [hu]
    change ((m:ℤ)+1+(k+1:ℕ))*_ = ((m:ℤ)+1)*(N.choose (k+1):ℤ)
    push_cast
    linear_combination hi

private theorem consecutive (C : PowerSeries ℤ) (h0 : PowerSeries.constantCoeff C = 1)
    (heq : C = 1 + PowerSeries.X*C^2) (m j : ℕ) :
    ((j:ℤ)+1)*(m+j+2)*PowerSeries.coeff (j+1) (C^(m+1)) =
      ((m:ℤ)+2*j+1)*(m+2*j+2)*PowerSeries.coeff j (C^(m+1)) := by
  let y := m+2*j
  have hn := Nat.add_one_mul_choose_eq (y+1) j
  have hk := Nat.choose_mul_succ_eq y j
  have hy : y+1-j = m+j+1 := by dsimp [y]; omega
  rw [hy] at hk
  have ia : ((m:ℤ)+2*j+2)*((y+1).choose j:ℤ) = ((y+2).choose (j+1):ℤ)*(j+1) := by
    have ia' : (((y+1:ℕ):ℤ)+1)*((y+1).choose j:ℤ) = ((y+2).choose (j+1):ℤ)*(j+1) := by exact_mod_cast hn
    dsimp [y] at ia' ⊢
    linear_combination ia'
  have ib : (y.choose j:ℤ)*((m:ℤ)+2*j+1) = ((y+1).choose j:ℤ)*(m+j+1) := by
    exact_mod_cast hk
  have base := scaled_ballot C h0 heq m j
  have next := scaled_ballot C h0 heq m (j+1)
  rw [show m + 2*(j+1) = y+2 by dsimp [y]; omega] at next
  change _ = _ * (y.choose j : ℤ) at base
  push_cast at next
  apply mul_left_cancel₀ (show (m:ℤ)+1+j ≠ 0 by positivity)
  linear_combination ((m:ℤ)+1+j)*(j+1)*next - ((m:ℤ)+1+j)*(m+1)*ia -
    ((m:ℤ)+1)*(m+2*j+2)*ib - ((m:ℤ)+2*j+1)*(m+2*j+2)*base



private theorem cancel_odd {s b : ℤ} (e : ℕ) (hs : Odd s)
    (h : (2:ℤ)^e ∣ s*b) : (2:ℤ)^e ∣ b := by
  obtain ⟨v,hv⟩ := hs
  have cop : IsCoprime (2:ℤ) s := ⟨-v,1, by rw [hv]; ring⟩
  exact cop.pow_left.dvd_of_dvd_mul_left h

-- The lifting and Catalan coefficient arguments extend the A295811 proof.
private theorem even_residual (n u c p : ℤ) (e : ℕ)
    (hn : n = 2^(e+1)*u) (hu : Odd u)
    (h : (n-1)*(3*n^2+n-1)*c = (3*n^2+2*n-4)*(3*n^2+2*n-3)*p)
    (hd : n^2 ∣ (n-2)*p) :
    (2:ℤ)^(2*(e+1)+1) ∣ c-n^2*p := by
  let t := (2:ℤ)^e*u
  have ht : n = 2*t := by rw [hn,pow_succ]; dsimp [t]; ring
  have h₁ : Odd (n-1) := ⟨t-1, by rw [ht]; ring⟩
  have h₂ : Odd (3*n^2+n-1) := ⟨6*t^2+t-1, by rw [ht]; ring⟩
  apply cancel_odd _ (h₁.mul h₂)
  let B := (3*n^2+2*n-4)*(3*n^2+2*n-3) - n^2*(n-1)*(3*n^2+n-1)
  have hprod : (n-1)*(3*n^2+n-1)*(c-n^2*p) = B*p := by
    dsimp [B]
    linear_combination h
  rw [hprod]
  cases e with
  | zero =>
    obtain ⟨s,hs⟩ := hu
    refine ⟨(-384*s^5-608*s^4-144*s^3+180*s^2+97*s+13)*p, ?_⟩
    dsimp [B]
    rw [hn,hs]
    ring
  | succ k =>
    let v := (2:ℤ)^k*u
    have hn4 : n = 4*v := by rw [hn]; dsimp [v]; simp only [pow_succ]; ring
    have b4 : B = 4*(-768*v^5+704*v^4+224*v^3-72*v^2-14*v+3) := by dsimp [B]; rw [hn4]; ring
    obtain ⟨w,hw⟩ := hd
    have hp : (2:ℤ)^(2*(k+1+1)+1) ∣ (2*v-1)*(4*p) := by
      refine ⟨u^2*w, ?_⟩
      calc
        (2*v-1)*(4*p) = 2*((n-2)*p) := by rw [hn4]; ring
        _ = 2*(n^2*w) := by rw [hw]
        _ = _ := by rw [hn, pow_succ 2 (2*(k+1+1)), mul_comm 2 (k+1+1), pow_mul]; ring
    have h4 := cancel_odd _ (show Odd (2*v-1) from ⟨v-1,by ring⟩) hp
    obtain ⟨w',hw'⟩ := h4
    refine ⟨(-768*v^5+704*v^4+224*v^3-72*v^2-14*v+3)*w', ?_⟩
    rw [b4]
    linear_combination (-768*v^5+704*v^4+224*v^3-72*v^2-14*v+3)*hw'


-- The square-coefficient lemma comes from the merged A294359 proof (PR #34143).
private lemma coeff_sq_zmod2 (f : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (f ^ 2) = if Even n then PowerSeries.coeff (n / 2) f else 0 := by
  have h : PowerSeries.expand 2 (by decide) f = f ^ 2 := by
    simpa only [ZMod.frobenius_zmod, MvPowerSeries.map_id, RingHom.id_apply,
      PowerSeries.expand] using
      (MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2) 2 (by decide) (f := f))
  rw [← h, PowerSeries.coeff_expand]
  simp only [even_iff_two_dvd]


private theorem choose_even_multiple {r N : ℕ} (hr : 0 < r) (hN : 0 < N)
    (h : 2*r ∣ N) : Even (N.choose r) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  obtain ⟨v,hv⟩ := h
  change m+1 = 2*(k+1)*v at hv
  refine ⟨v*m.choose k, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right hr
  calc
    (m+1).choose (k+1) * (k+1) = (m+1)*m.choose k := (Nat.add_one_mul_choose_eq m k).symm
    _ = _ := by rw [hv]; simp only [Nat.succ_eq_add_one]; ring

private theorem parity_pattern (F : PowerSeries (ZMod 2))
    (h₀ : PowerSeries.constantCoeff F = 1) (hF : F = 1 + PowerSeries.X*F^2)
    (k : ℕ) : PowerSeries.coeff k F = 1 ↔ ∃ j : ℕ, k+1 = 2^j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,h₀]
      exact ⟨fun _ => ⟨0,rfl⟩,fun _ => rfl⟩
    | succ k =>
      have hs := congrArg (PowerSeries.coeff (k+1) (R := ZMod 2)) hF
      simp only [map_add, PowerSeries.coeff_one, Nat.succ_ne_zero, if_false, zero_add,
        PowerSeries.coeff_succ_X_mul, coeff_sq_zmod2] at hs
      rw [hs]
      by_cases h : Even k
      · rw [if_pos h, ih (k/2) (by omega)]
        obtain ⟨s,hs⟩ := h
        constructor
        · rintro ⟨a,ha⟩
          exact ⟨a+1,by rw [pow_succ]; omega⟩
        · rintro ⟨a,ha⟩
          cases a with
          | zero => simp at ha
          | succ a => exact ⟨a,by rw [pow_succ] at ha; omega⟩
      · rw [if_neg h]
        constructor
        · intro hz; exact (zero_ne_one hz).elim
        · rintro ⟨a,ha⟩
          exfalso
          apply h
          cases a with
          | zero => simp at ha
          | succ a =>
            rw [pow_succ] at ha
            exact ⟨2^a-1,by omega⟩

private theorem power_dvd_index (C : PowerSeries ℤ) (m j : ℕ) :
    (m:ℤ) ∣ (j:ℤ)*PowerSeries.coeff j (C^m) := by
  cases j with
  | zero => simp
  | succ j =>
    refine ⟨PowerSeries.coeff j (C^(m-1)*PowerSeries.derivative ℤ C), ?_⟩
    rw [Nat.cast_succ, mul_comm, ← PowerSeries.coeff_derivative, PowerSeries.derivative_pow,
      mul_assoc, ← map_natCast (PowerSeries.C (R := ℤ)) m, PowerSeries.coeff_C_mul]


private theorem ballot_mod_two (C : PowerSeries ℤ) (h0 : PowerSeries.constantCoeff C = 1)
    (heq : C = 1+PowerSeries.X*C^2) (m j : ℕ) :
    ((PowerSeries.coeff j (C^m) : ℤ) : ZMod 2) = ((m+2*j).choose j : ZMod 2) := by
  cases j with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply,h0]
  | succ j =>
    rw [ballot C h0 heq, show m+2*(j+1) = m+2*j+1+1 by omega,
      Nat.choose_succ_succ' (m+2*j+1) j]
    push_cast
    exact (show ∀ a b : ZMod 2, b-a=a+b by decide) _ _

private theorem halve_choose (a b d : ℕ) (hd : d ≤ 1) :
    ((2*a+1).choose (2*b+d) : ZMod 2) = (a.choose b : ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have congr := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)
    (n := 2*a+1) (k := 2*b+d)
  apply (ZMod.natCast_eq_natCast_iff _ _ 2).mpr
  rw [show (2*a+1)%2=1 by omega, show (2*b+d)%2=d by omega,
    show (2*a+1)/2=a by omega, show (2*b+d)/2=b by omega] at congr
  have unit : Nat.choose 1 d = 1 := by interval_cases d <;> decide
  simpa only [unit,one_mul] using congr

private theorem odd_cube_residual (C : PowerSeries ℤ) (h0 : PowerSeries.constantCoeff C = 1)
    (heq : C = 1+PowerSeries.X*C^2) (k : ℕ) :
    (2:ℤ) ∣ PowerSeries.coeff (2*k+2) (C^(3*(2*k+3)^2)) -
      ((2*(k:ℤ)+3)^2)*PowerSeries.coeff (2*k+1) (C^(3*(2*k+3)^2)) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  push_cast
  rw [ballot_mod_two C h0 heq,ballot_mod_two C h0 heq]
  let y := (2*(k+1))*(3*(k+1)+4)
  have h₁ : 3*(2*k+3)^2+2*(2*k+2) = 2*(y+1)+1 := by dsimp [y]; ring
  have h₂ : 3*(2*k+3)^2+2*(2*k+1) = 2*y+1 := by dsimp [y]; ring
  have hu : (3 : ZMod 2) = 1 := by decide
  have ht : (2 : ZMod 2) = 0 := by decide
  rw [h₁,h₂,show 2*k+2=2*(k+1)+0 by omega,halve_choose (y+1) (k+1) 0 (by decide),
      halve_choose y k 1 (by decide),ht,hu,zero_mul,zero_add,one_pow,one_mul,
      Nat.choose_succ_succ',Nat.cast_add]
  have hv := choose_even_multiple (r := k+1) (N := y) (by omega) (by dsimp [y]; positivity)
    (Dvd.intro (3*(k+1)+4) rfl)
  rw [hv.natCast_zmod_two,add_zero,sub_self]

private theorem cube_pattern (F : PowerSeries (ZMod 2))
    (h0 : PowerSeries.constantCoeff F = 1) (hF : F = 1 + PowerSeries.X*F^2)
    (k : ℕ) : PowerSeries.coeff k (F^3) = 1 ↔
      (∃ j : ℕ, k+2 = 2^j) ∨ (∃ j : ℕ, k+3 = 2^j) := by
  have two : (2 : PowerSeries (ZMod 2)) = 0 := by
    rw [← map_ofNat (PowerSeries.C (R := ZMod 2)),show (2:ZMod 2) = 0 by decide,map_zero]
  have rel : PowerSeries.X^2*F^3 = F + PowerSeries.X*F - 1 :=
    by linear_combination -(PowerSeries.X*F+1)*hF - (PowerSeries.X*F)*two
  have hcoeff := congrArg (PowerSeries.coeff (k+2) (R := ZMod 2)) rel
  rw [PowerSeries.coeff_X_pow_mul, map_sub, map_add, PowerSeries.coeff_one,
      if_neg (by omega : k+2 ≠ 0), sub_zero, show k+2 = (k+1)+1 by omega,
      PowerSeries.coeff_succ_X_mul] at hcoeff
  rw [hcoeff, ← parity_pattern F h0 hF (k+1), ← parity_pattern F h0 hF (k+2)]
  let a := PowerSeries.coeff (k+1) F
  let b := PowerSeries.coeff (k+2) F
  have exclusive : ¬ (a = 1 ∧ b = 1) := by
    rintro ⟨ha,hb⟩
    obtain ⟨i,hi⟩ := (parity_pattern F h0 hF (k+1)).mp ha
    obtain ⟨j,hj⟩ := (parity_pattern F h0 hF (k+2)).mp hb
    cases i with
    | zero => simp at hi
    | succ i =>
      cases j with
      | zero => simp at hj
      | succ j => rw [pow_succ] at hi hj; omega
  exact (show ∀ x y : ZMod 2, ¬(x = 1 ∧ y = 1) → (y+x = 1 ↔ x = 1 ∨ y = 1) by decide) a b exclusive

private theorem cube_residual (C : PowerSeries ℤ) (h0 : PowerSeries.constantCoeff C = 1)
    (heq : C = 1 + PowerSeries.X*C^2) (j e u : ℕ)
    (hn : j+2 = 2^e*u) (hu : Odd u) :
    (2:ℤ)^(2*e+1) ∣ PowerSeries.coeff (j+1) ((C^3)^((j+2)^2)) -
      ((j:ℤ)+2)^2*PowerSeries.coeff j ((C^3)^((j+2)^2)) := by
  rw [← pow_mul]
  cases e with
  | zero =>
    simp only [pow_zero,one_mul] at hn
    obtain ⟨s,hs⟩ := hu
    obtain ⟨k,hk⟩ : ∃ k, j = 2*k+1 := ⟨j/2,by omega⟩
    subst j
    norm_num only [Nat.mul_zero,Nat.zero_add,pow_one]
    have h := odd_cube_residual C h0 heq k
    push_cast
    convert h using 1
    ring_nf
  | succ e =>
    let n : ℤ := j+2
    let m := 3*((j+2)^2-1)+2
    have hm : m+1 = 3*(j+2)^2 := by
      have hpos : 0 < (j+2)^2 := by positivity
      dsimp [m]; omega
    have hm' : m = 3*((j+1)*(j+3))+2 := by
      have hp : (j+2)^2 = ((j+1)*(j+3))+1 := by ring
      dsimp [m]; rw [hp]; omega
    have hc := consecutive C h0 heq m j
    rw [hm,hm'] at hc
    have hder := power_dvd_index C (3*(j+2)^2) j
    have hnz : n = 2^(e+1)*(u:ℤ) := by dsimp [n]; exact_mod_cast hn
    have huz : Odd (u:ℤ) := by exact_mod_cast hu
    apply even_residual n u _ _ e hnz huz
    · dsimp [n]; push_cast at hc
      linear_combination hc
    · obtain ⟨w,hw⟩ := hder
      refine ⟨3*w, ?_⟩
      dsimp [n]; push_cast at hw
      linear_combination hw

theorem normalized (A : PowerSeries ℤ) (hA : PowerSeries.constantCoeff A = 1)
    (_ : PowerSeries.coeff 1 A = 1)
    (rec : ∀ n : ℕ, 2 ≤ n →
      PowerSeries.coeff (n-1) (A^(n^2)) = (n:ℤ)^2*PowerSeries.coeff (n-2) (A^(n^2)))
    (k : ℕ) : Odd (PowerSeries.coeff k A) ↔
      (∃ j : ℕ, k+2 = 2^j) ∨ (∃ j : ℕ, k+3 = 2^j) := by
  let C := PowerSeries.map (Nat.castRingHom ℤ) PowerSeries.catalanSeries
  have h0 : PowerSeries.constantCoeff C = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [C,PowerSeries.coeff_map]
  have heq : C = 1 + PowerSeries.X*C^2 := by
    have h := congrArg (PowerSeries.map (Nat.castRingHom ℤ))
      PowerSeries.catalanSeries_sq_mul_X_add_one
    simpa [C,add_comm,mul_comm] using h.symm
  have equalParity (r : ℕ) : Even (PowerSeries.coeff r A - PowerSeries.coeff r (C^3)) := by
    induction r using Nat.strongRecOn with
    | ind r ih =>
      cases r with
      | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply,hA,h0]
      | succ j =>
        obtain ⟨e,u,hu,hn⟩ := Nat.exists_eq_two_pow_mul_odd (n := j+2) (by omega)
        have hexp : (j+2)^2 = 2^(2*e)*(u^2) := by
          rw [hn,mul_pow,← pow_mul,Nat.mul_comm e 2]
        have eqn := rec (j+2) (by omega)
        have res := cube_residual C h0 heq j e u hn hu
        rw [hexp] at eqn res
        apply residual_step A (C^3) (e := 2*e) (d := u^2) (((j:ℤ)+2)^2) hA ih hu.pow
        · simpa using eqn
        · exact res
  let F := PowerSeries.map (Int.castRingHom (ZMod 2)) C
  have hf0 : PowerSeries.constantCoeff F = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [F,PowerSeries.coeff_map,PowerSeries.coeff_zero_eq_constantCoeff_apply,h0,map_one]
  have hf : F = 1 + PowerSeries.X*F^2 := by
    simpa [F] using congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) heq
  have hk := (equalParity k).intCast_zmod_two
  rw [Int.cast_sub,sub_eq_zero] at hk
  rw [← ZMod.intCast_eq_one_iff_odd,hk]
  simpa [F, ← map_pow,PowerSeries.coeff_map] using cube_pattern F hf0 hf k

end A295766

theorem OMA.solution : type_of% @OMA.S_oeis_a295766.main := A295766.normalized
