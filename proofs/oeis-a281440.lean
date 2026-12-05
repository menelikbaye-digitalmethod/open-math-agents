import OMAStatements.S_oeis_a281440

-- Problem: oeis-a281440
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a281440.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A281440

open Polynomial

noncomputable def op {R : Type*} [CommRing R] (m : ℕ) (g : R[X]) : R[X] :=
  (1 + X ^ 2) ^ (m + 1) * derivative g + X * (1 + X ^ 2) ^ m * g

open PowerSeries in
theorem square_relation (m : ℕ) (C S : PowerSeries ℚ)
    (hc : constantCoeff C = 1) (hs : constantCoeff S = 0)
    (ds : derivative ℚ S = C ^ (2*m+2)) (dc : derivative ℚ C = C ^ (2*m+1) * S) :
    C ^ 2 = 1 + S ^ 2 := by
  apply derivative.ext
  · simp only [map_add, PowerSeries.derivative_one, zero_add, PowerSeries.derivative_pow, dc, ds]
    simp only [pow_succ]
    ring
  · simp [hc, hs]

noncomputable def atSeries (S : PowerSeries ℚ) (g : ℤ[X]) : PowerSeries ℚ :=
  aeval S (g.map (Int.castRingHom ℚ))

open PowerSeries in
theorem differentiate_step (m : ℕ) (C S : PowerSeries ℚ)
    (sq : C ^ 2 = 1 + S ^ 2)
    (ds : derivative ℚ S = C ^ (2*m+2)) (dc : derivative ℚ C = C ^ (2*m+1) * S)
    (g : ℤ[X]) :
    derivative ℚ (C * atSeries S g) = C * atSeries S (op m g) := by
  simp only [atSeries, Derivation.leibniz, Derivation.comp_aeval_eq, smul_eq_mul, ds, dc,
    op, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one,
    Polynomial.map_X, map_add, map_mul, map_pow, map_one, aeval_X, Polynomial.derivative_map]
  rw [← sq, ← pow_mul, ← pow_mul]
  ring_nf

open PowerSeries in
theorem iterated_series (m : ℕ) (C S : PowerSeries ℚ)
    (sq : C ^ 2 = 1 + S ^ 2)
    (ds : derivative ℚ S = C ^ (2*m+2)) (dc : derivative ℚ C = C ^ (2*m+1) * S)
    (d : ℕ) :
    (derivative ℚ)^[d] C = C * atSeries S ((op m)^[d] 1) := by
  induction d with
  | zero => simp [atSeries]
  | succ d ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      differentiate_step m C S sq ds dc]

open PowerSeries in
theorem constant_atSeries (S : PowerSeries ℚ) (hs : constantCoeff S = 0) (g : ℤ[X]) :
    constantCoeff (atSeries S g) = ((g.eval 0 : ℤ) : ℚ) := by
  induction g using Polynomial.induction_on' with
  | add a b ha hb => simpa [atSeries] using congrArg₂ (· + ·) ha hb
  | monomial n z =>
    simp [atSeries, Polynomial.aeval_monomial, hs, Polynomial.eval_monomial]

open PowerSeries in
theorem sequence_bridge (C S : PowerSeries ℚ)
    (hc : constantCoeff C = 1) (hs : constantCoeff S = 0)
    (dc : derivative ℚ C = C ^ 7 * S) (ds : derivative ℚ S = C ^ 8)
    (n : ℕ) : OMA.S_oeis_a281440.a C n = ((((op 3)^[2*n] (1 : ℤ[X])).eval 0 : ℤ) : ℚ) := by
  have h := congrArg PowerSeries.constantCoeff
    (iterated_series 3 C S (square_relation 3 C S hc hs ds dc) ds dc (2*n))
  rw [constantCoeff_iterate_derivative, map_mul, hc, one_mul, constant_atSeries S hs] at h
  exact h

section
open Finset

private noncomputable def slope {R : Type*} [CommRing R] (m : ℕ) (g : R[X]) : R[X] :=
  (1 + X ^ 2) ^ (m + 1) * derivative g

variable {R : Type*} [CommRing R]

private noncomputable def pbAdd (m : ℕ) : R[X] →+ R[X] where
  toFun := op m
  map_zero' := by simp [op]
  map_add' a b := by simp [op, mul_add]; ring

private lemma pbIterAdd (m n : ℕ) (a b : R[X]) :
    (op m)^[n] (a+b) = (op m)^[n] a + (op m)^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact (pbAdd m).map_add _ _

private lemma pbIterSub (m n : ℕ) (a b : R[X]) :
    (op m)^[n] (a-b) = (op m)^[n] a - (op m)^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact (pbAdd m).map_sub _ _

private lemma pbProduct (m : ℕ) (f g : R[X]) :
    op m (f*g) = f * op m g + slope m f * g := by
  simp [op, slope, derivative_mul]
  ring

private lemma pbMixed (m n : ℕ) (f g : R[X]) :
    (op m)^[n] (f*g) = ∑ ij ∈ antidiagonal n,
      n.choose ij.1 • ((slope m)^[ij.1] f * (op m)^[ij.2] g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => (slope m)^[i] f * (op m)^[j] g) n,
      Function.iterate_succ_apply', ih]
    change pbAdd m _ = _
    simp only [map_sum, map_nsmul, pbAdd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pbProduct,
      nsmul_add, sum_add_distrib, Function.iterate_succ_apply', add_right_inj]
    refine sum_congr rfl fun ⟨i,j⟩ hij => ?_
    rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]

private lemma pbPrimeProduct (m p : ℕ) [hp : Fact p.Prime] (f g : (ZMod p)[X]) :
    (op m)^[p] (f*g) = f * (op m)^[p] g + (slope m)^[p] f * g := by
  rw [pbMixed, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
  have h : (∑ i ∈ range p, p.choose i • ((slope m)^[i] f * (op m)^[p-i] g)) =
      f * (op m)^[p] g := by
    rw [sum_eq_single 0]
    · simp
    · intro i hi hn
      have hz := (ZMod.natCast_eq_zero_iff _ _).2 (hp.out.dvd_choose_self hn (mem_range.1 hi))
      rw [nsmul_eq_mul, ← C_eq_natCast, hz, C_0, zero_mul]
    · simp [hp.out.pos]
  simp only [h, Nat.choose_self, one_smul, Nat.sub_self, Function.iterate_zero_apply]

private lemma pbSlopeEval (m : ℕ) (g : R[X]) : (op m g).eval 0 = g.derivative.eval 0 := by
  simp [op]

private lemma pbReflect (m : ℕ) (f : R[X]) :
    (op m f).comp (-X) = - op m (f.comp (-X)) := by
  simp [op, derivative_comp, add_comp, mul_comp, pow_comp]
  ring

private lemma pbScale (m : ℕ) (a : R) (f : R[X]) :
    op m (C a * f) = C a * op m f := by simp [op, derivative_mul]; ring

private lemma pbScaleIter (m n : ℕ) (a : R) (f : R[X]) :
    (op m)^[n] (C a * f) = C a * (op m)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pbScale, Function.iterate_succ_apply']

private lemma pbSign (m n : ℕ) :
    ((op m)^[n] (1 : R[X])).comp (-X) = C ((-1 : R)^n) * (op m)^[n] 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pbReflect, ih, pbScale, pow_succ, map_mul, map_neg, map_one]
    ring

private lemma pbOddConst (m p : ℕ) [hp : Fact p.Prime] (ho : Odd p) :
    ((op m)^[p] (1 : (ZMod p)[X])).eval 0 = 0 := by
  have h := congrArg (fun f : (ZMod p)[X] => f.eval 0) (pbSign (R := ZMod p) m p)
  simp [eval_comp, ho.neg_one_pow] at h
  have ht : (2 : ZMod p) ≠ 0 := by
    change ¬ ((2 : ℕ) : ZMod p) = 0
    rw [ZMod.natCast_eq_zero_iff]
    intro hd
    have hp2 := Nat.le_of_dvd (by decide : 0 < 2) hd
    have hpp := hp.out.two_le
    have : p = 2 := by omega
    subst p
    exact (by decide : ¬ Odd 2) ho
  exact (mul_eq_zero.mp (by linear_combination h :
    (2 : ZMod p) * ((op m)^[p] (1 : (ZMod p)[X])).eval 0 = 0)).resolve_left ht

private lemma pbScalar (m p : ℕ) [hp : Fact p.Prime] (ho : Odd p) (f : (ZMod p)[X]) :
    ((op m)^[p] f).eval 0 = ((slope m)^[p] (X : (ZMod p)[X])).eval 0 * (op m f).eval 0 := by
  let a := f.coeff 0
  let g := f.divX
  have hf : X*g + C a = f := X_mul_divX_add f
  rw [← hf, pbIterAdd, pbPrimeProduct, ← mul_one (C a), pbScaleIter,
    eval_add, eval_mul, pbOddConst m p ho]
  simp [pbSlopeEval, derivative_mul]

private lemma pbNext (m j : ℕ) (g : R[X]) :
    op m (X^(j+1)*g) = X^j * (((j+1 : ℕ) : R[X]) * (1+X^2)^(m+1)*g + X*op m g) := by
  rw [op, derivative_mul, derivative_X_pow_succ, pow_succ X j, op]
  simp only [map_add, map_one, C_eq_natCast, Nat.cast_succ]
  ring

private lemma pbTip (m j : ℕ) (g : R[X]) :
    ((op m)^[j] (X^j*g)).eval 0 = (j.factorial : R) * g.eval 0 := by
  induction j generalizing g with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, pbNext, ih, Nat.factorial_succ]
    simp
    ring

private lemma pbRec (m p : ℕ) [hp : Fact p.Prime] (ho : Odd p)
    (j : ℕ) (f : (ZMod p)[X]) :
    ((op m)^[1+j*(p-1)] f).eval 0 =
      (((slope m)^[p] (X : (ZMod p)[X])).eval 0)^j * (op m f).eval 0 := by
  have hpos := hp.out.pos
  induction j with
  | zero => simp
  | succ j ih =>
    have hn : 1+(j+1)*(p-1)=p+j*(p-1) := by rw [Nat.add_mul]; omega
    rw [hn, Function.iterate_add_apply, pbScalar m p ho]
    have he : op m ((op m)^[j*(p-1)] f) = (op m)^[1+j*(p-1)] f := by
      rw [Function.iterate_add_apply]; rfl
    rw [he, ih, pow_succ]
    ring

private lemma pbOnce (m p : ℕ) [hp : Fact p.Prime] (ho : Odd p) (f : (ZMod p)[X]) :
    ((op m)^[p+(p-1)^2] f).eval 0 = ((op m)^[p] f).eval 0 := by
  have hpos := hp.out.pos
  have h : p+(p-1)^2=1+p*(p-1) := by
    cases p with
    | zero => omega
    | succ p => simp; ring
  rw [h, pbRec m p ho p, ZMod.pow_card, pbScalar m p ho]

private lemma pbTwo (m : ℕ) (f : (ZMod 2)[X]) :
    ((op m)^[2] f).eval 0 = f.eval 0 := by
  have h1 : ((op m)^[2] (1 : (ZMod 2)[X])).eval 0 = 1 := by
    simp [Function.iterate_succ_apply', op, derivative_mul, derivative_pow]
  have hx : ((slope m)^[2] (X : (ZMod 2)[X])).eval 0 = 0 := by
    simp [Function.iterate_succ_apply', slope, derivative_pow]
  let a := f.coeff 0
  let g := f.divX
  have hf : X*g + C a = f := X_mul_divX_add f
  rw [← hf, pbIterAdd, pbPrimeProduct, ← mul_one (C a), pbScaleIter]
  simp only [eval_add, eval_mul, eval_X, eval_C, hx, h1, eval_one]
  ring

private lemma pbZero (m p : ℕ) [hp : Fact p.Prime] (f : (ZMod p)[X]) :
    ((op m)^[p+2*(p-1)^2] f).eval 0 = ((op m)^[p] f).eval 0 := by
  rcases hp.out.eq_two_or_odd with h | h
  · subst p
    change ((op m)^[2+2] f).eval 0 = _
    rw [Function.iterate_add_apply, pbTwo]
  · let t := (p-1)^2
    change ((op m)^[p+2*t] f).eval 0 = _
    rw [show p+2*t = (p+t)+t by omega, Function.iterate_add_apply]
    rw [pbOnce m p (Nat.odd_iff.mpr h), ← Function.iterate_add_apply, pbOnce m p (Nat.odd_iff.mpr h)]

theorem prime_block (m p : ℕ) [hp : Fact p.Prime] (g : (ZMod p)[X]) :
    (X : (ZMod p)[X]) ^ p ∣ (op m)^[p+2*(p-1)^2] g - (op m)^[p] g := by
  let d := p+2*(p-1)^2
  let w := (op m)^[d] g - (op m)^[p] g
  have test (j : ℕ) : ((op m)^[j] w).eval 0 = 0 := by
    dsimp only [w]
    have hc (k : ℕ) : (op m)^[j] ((op m)^[k] g) = (op m)^[k] ((op m)^[j] g) := by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]
    rw [pbIterSub, eval_sub, sub_eq_zero, hc d, hc p]
    exact pbZero m p _
  have div (j : ℕ) (hj : j ≤ p) : X^j ∣ w := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨v,hv⟩ := ih (by omega)
      have hh := test j
      rw [hv, pbTip] at hh
      have hfac : (j.factorial : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]
        omega
      have hz := (mul_eq_zero.mp hh).resolve_left hfac
      obtain ⟨z,hz⟩ := X_dvd_iff.2 ((v.coeff_zero_eq_eval_zero).trans hz)
      exact ⟨z, by rw [hv, hz, pow_succ]; ring⟩
  exact div p le_rfl

end

inductive Layer (p : ℕ) : ℕ → ℤ[X] → Prop where
  | base (f) : Layer p 0 f
  | zero (i) : Layer p i 0
  | add {i f g} : Layer p i f → Layer p i g → Layer p i (f+g)
  | lower {i j f} : i ≤ j → Layer p j f → Layer p i f
  | prime {i f} : Layer p i f → Layer p (i+2) ((p : ℤ[X]) * f)
  | shift {i f} : Layer p i f → Layer p (i+1) (X^p * f)

theorem layer_mul {p i f} (h : Layer p i f) (a : ℤ[X]) : Layer p i (a*f) := by
  induction h with
  | base => exact .base _
  | zero => simpa using Layer.zero (p := p) _ 
  | add _ _ ha hb => simpa [mul_add] using ha.add hb
  | lower le _ ih => exact ih.lower le
  | prime _ ih => simpa only [mul_left_comm] using ih.prime
  | shift _ ih => simpa only [mul_left_comm] using ih.shift

theorem layer_sub {p i f g} (hf : Layer p i f) (hg : Layer p i g) : Layer p i (f-g) := by
  simpa [sub_eq_add_neg] using hf.add (layer_mul hg (-1))

theorem layer_eval {p i f} (hp : 0 < p) (h : Layer p i f) :
    (p : ℤ)^((i+1)/2) ∣ f.eval 0 := by
  induction h with
  | base => simp
  | zero => simp
  | add _ _ ha hb => simpa using dvd_add ha hb
  | lower le _ ih => exact dvd_trans (pow_dvd_pow _ (by omega)) ih
  | @prime i f _ ih =>
    obtain ⟨z,hz⟩ := ih
    use z
    have hi : (i+2+1)/2 = (i+1)/2 + 1 := by omega
    simp [hi, hz, pow_succ, mul_comm, mul_left_comm]
  | shift => simp [zero_pow hp.ne']

theorem op_add {R : Type*} [CommRing R] (m : ℕ) (f g : R[X]) :
    op m (f+g) = op m f + op m g := by simp [op, mul_add]; ring

theorem op_scalar (m p : ℕ) (f : ℤ[X]) :
    op m ((p : ℤ[X])*f) = (p : ℤ[X])*op m f := by simp [op]; ring

theorem op_shift (m p : ℕ) (f : ℤ[X]) :
    op m (X^p*f) = X^p * op m f +
      (p : ℤ[X]) * (((1+X^2)^(m+1) * X^(p-1))*f) := by
  simp [op, derivative_mul, derivative_pow]; ring

theorem layer_op {p i f} (m : ℕ) (h : Layer p i f) : Layer p i (op m f) := by
  induction h with
  | base => exact .base _
  | zero => simpa [op] using Layer.zero (p := p) _
  | add _ _ ha hb => simpa [op_add] using ha.add hb
  | lower le _ ih => exact ih.lower le
  | prime _ ih => simpa [op_scalar] using ih.prime
  | shift h ih =>
    rw [op_shift]
    exact ih.shift.add (((layer_mul h _).prime).lower (by omega))

noncomputable def it (m n : ℕ) (f : ℤ[X]) := (op m)^[n] f

theorem it_zero (m : ℕ) (f : ℤ[X]) : it m 0 f = f := rfl
theorem it_succ (m n : ℕ) (f : ℤ[X]) : it m (n+1) f = op m (it m n f) :=
  Function.iterate_succ_apply' _ _ _
theorem it_split (m a b : ℕ) (f : ℤ[X]) : it m (a+b) f = it m a (it m b f) :=
  Function.iterate_add_apply _ _ _ _

theorem it_add (m n : ℕ) (f g : ℤ[X]) : it m n (f+g) = it m n f + it m n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [it_succ, ih, op_add]

theorem it_nil (m n : ℕ) : it m n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [it_succ, ih, op]

theorem it_sub (m n : ℕ) (f g : ℤ[X]) : it m n (f-g) = it m n f - it m n g := by
  have h := it_add m n (f-g) g
  rw [sub_add_cancel] at h
  linear_combination -h

theorem it_scalar (m n p : ℕ) (f : ℤ[X]) : it m n ((p : ℤ[X])*f) = (p : ℤ[X])*it m n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [it_succ, ih, op_scalar]

theorem layer_it {p i f} (m n : ℕ) (h : Layer p i f) : Layer p i (it m n f) := by
  induction n with
  | zero => exact h
  | succ n ih => simpa only [it_succ] using layer_op m ih

theorem it_shift {p i f} (m n : ℕ) (h : Layer p i f) :
    Layer p (i+2) (it m n (X^p*f) - X^p * it m n f) := by
  induction n with
  | zero => simpa only [it_zero, sub_self] using Layer.zero (p := p) (i+2)
  | succ n ih =>
    have t := layer_op m ih
    change Layer _ _ (it m 1 (_ - _)) at t
    rw [it_sub] at t
    change Layer _ _ (op m _ - op m _) at t
    rw [op_shift] at t
    have u := t.add ((layer_mul (layer_it m n h) ((1+X^2)^(m+1)*X^(p-1))).prime)
    simpa only [it_succ, sub_add_cancel, sub_add_eq_sub_sub] using u

def Raises (m p a b w : ℕ) : Prop :=
  ∀ i f, Layer p i f → Layer p (i+w) (it m a f - it m b f)

theorem first_raise {m p a b} (h : ∀ f, Layer p 1 (it m a f - it m b f)) : Raises m p a b 1 := by
  intro i f hf
  induction hf with
  | base => exact h _
  | zero => simp only [it_nil, sub_self]; exact .zero _
  | add ha hb ia ib =>
    simp only [it_add]
    convert ia.add ib using 1
    ring
  | lower le _ ih => exact ih.lower (by omega)
  | prime _ ih =>
    rw [it_scalar, it_scalar, ← mul_sub]
    exact ih.prime
  | @shift i f hf ih =>
    have h₁ := it_shift m a hf
    have h₂ := it_shift m b hf
    have h₃ := (layer_sub h₁ h₂).add ih.shift
    convert h₃ using 1
    ring

theorem reduce_first {m p a b} (h : ∀ f : (ZMod p)[X],
    X^p ∣ (op m)^[a] f - (op m)^[b] f) : Raises m p a b 1 := by
  apply first_raise
  intro f
  let π := Int.castRingHom (ZMod p)
  have natmap (n : ℕ) : (it m n f).map π = (op m)^[n] (f.map π) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [it_succ, Function.iterate_succ_apply', op]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one,
        Polynomial.map_X, ← Polynomial.derivative_map, ih, op]
  obtain ⟨v, hv⟩ := h (f.map π)
  obtain ⟨u, rfl⟩ := Polynomial.map_surjective π ZMod.intCast_surjective v
  let w := it m a f - it m b f - X^p*u
  have hw : w.map π = 0 := by simp [w, natmap, hv]
  have hd : C (p : ℤ) ∣ w := by
    apply (C_dvd_iff_dvd_coeff _ _).2
    intro j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    simpa [π] using congrArg (fun t : (ZMod p)[X] => t.coeff j) hw
  obtain ⟨t, ht⟩ := hd
  have hx : Layer p 1 (X^p*u) := (Layer.base u).shift
  have hy : Layer p 1 ((p : ℤ[X])*t) := (Layer.base t).prime.lower (by decide)
  convert hy.add hx using 1
  simp only [w, map_natCast] at ht
  linear_combination ht

theorem first_order {m p a b w} (H : Raises m p a b w)
    {i f} (hf : Layer p i f) (n : ℕ) :
    Layer p (i+w+w) (it m (n*a+b) f - it m (n*b+b) f -
      (n : ℤ[X]) * it m (n*b) (it m a f - it m b f)) := by
  induction n with
  | zero => simp; exact .zero _
  | succ n ih =>
    have h₁ := layer_it m a ih
    have h₂ := layer_mul (H _ _ (layer_it m (n*b) (H _ _ hf))) (n : ℤ[X])
    have ht := h₁.add h₂
    simp only [it_sub, it_scalar, ← it_split, Nat.cast_succ] at ht ⊢
    convert ht using 1
    ring_nf

theorem amplify {m p a b w} (hp : 1 ≤ w) (H : Raises m p a b w) :
    Raises m p (p*a+b) (p*b+b) (w+1) := by
  intro i f hf
  have ht := first_order H hf p
  have hu := (layer_it m (p*b) (H _ _ hf)).prime
  have hv := (ht.lower (show i+(w+1) ≤ i+w+w by omega)).add
      (hu.lower (show i+(w+1) ≤ i+w+2 by omega))
  simpa only [sub_add_cancel] using hv

theorem amplified_period {m p L} (H : Raises m p (p+L) p 1) (n : ℕ) :
    ∃ h, Raises m p (h+L*p^n) h (1+n) := by
  induction n with
  | zero => exact ⟨p, by simpa using H⟩
  | succ n ih =>
    obtain ⟨h, hH⟩ := ih
    use p*h+h
    convert amplify (by omega : 1 ≤ 1+n) hH using 1 <;> ring

theorem prime_power_period (m p e : ℕ) [Fact p.Prime]
    (block : ∀ f : (ZMod p)[X], X^p ∣ (op m)^[p+2*(p-1)^2] f - (op m)^[p] f) :
    ∃ h, ∀ d ≥ h, (p : ℤ)^(e+1) ∣
      (it m (d+2*(Nat.totient (p^(e+1)))^2) 1).eval 0 - (it m d 1).eval 0 := by
  have hp := Fact.out (p := p.Prime)
  obtain ⟨h, hh⟩ := amplified_period (reduce_first (m := m) block) (2*e)
  use h
  intro d hd
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hd
  have hf := hh 0 (it m j 1) (.base _)
  have he := layer_eval hp.pos hf
  have hn : (0+(1+2*e)+1)/2 = e+1 := by omega
  have hx : h+j+2*(Nat.totient (p^(e+1)))^2 = h+2*(p-1)^2*p^(2*e)+j := by
    rw [Nat.totient_prime_pow_succ hp, show p^(2*e) = (p^e)^2 by rw [mul_comm 2 e, pow_mul]]
    ring
  simpa only [hn, Polynomial.eval_sub, ← it_split, hx] using he

theorem period_multiple (s : ℕ → ℤ) {k N t : ℕ}
    (h : ∀ n ≥ N, s (n+t) ≡ s n [ZMOD (k : ℤ)]) (d : ℕ) (ht : t ∣ d) :
    ∀ n ≥ N, s (n+d) ≡ s n [ZMOD (k : ℤ)] := by
  obtain ⟨c,rfl⟩ := ht
  intro n hn
  induction c with
  | zero => simp
  | succ c ih =>
    simpa only [Nat.mul_succ, ← Nat.add_assoc] using
      (h (n+t*c) (by omega)).trans ih

theorem combine_periods (s : ℕ → ℤ)
    (h : ∀ p e : ℕ, p.Prime → ∃ N, ∀ n ≥ N,
      s (n+(Nat.totient (p^(e+1)))^2) ≡ s n [ZMOD ((p^(e+1) : ℕ) : ℤ)]) :
    ∀ k : ℕ, 0 < k → ∃ N, ∀ n ≥ N, s (n+(Nat.totient k)^2) ≡ s n [ZMOD (k : ℤ)] := by
  apply Nat.recOnPrimeCoprime
  · omega
  · intro p e hp _
    cases e with
    | zero => exact ⟨0, fun _ _ => by simpa using (Int.modEq_one (a := s _) (b := s _))⟩
    | succ e => exact h p e hp
  · intro a b ha hb hab ia ib _
    obtain ⟨u,hu⟩ := ia (by omega)
    obtain ⟨v,hv⟩ := ib (by omega)
    refine ⟨max u v, fun n hn => ?_⟩
    rw [Nat.cast_mul, ← Int.modEq_and_modEq_iff_modEq_mul (by simpa using hab : (a : ℤ).natAbs.Coprime (b : ℤ).natAbs)]
    exact ⟨period_multiple s hu _ (pow_dvd_pow_of_dvd (Nat.totient_dvd_of_dvd (dvd_mul_right a b)) _) n (by omega),
           period_multiple s hv _ (pow_dvd_pow_of_dvd (Nat.totient_dvd_of_dvd (dvd_mul_left b a)) _) n (by omega)⟩

end A281440

theorem OMA.solution : type_of% @OMA.S_oeis_a281440.main := by
  intro C S hc hs dc ds k hk
  let s (n : ℕ) : ℤ := (A281440.it 3 (2*n) 1).eval 0
  have bridge (n : ℕ) : OMA.S_oeis_a281440.a C n = (s n : ℚ) :=
    A281440.sequence_bridge C S hc hs dc ds n
  have hprime (p e : ℕ) (hp : p.Prime) : ∃ N, ∀ n ≥ N,
      s (n+(Nat.totient (p^(e+1)))^2) ≡ s n [ZMOD ((p^(e+1) : ℕ) : ℤ)] := by
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨h, hh⟩ := A281440.prime_power_period 3 p e (A281440.prime_block 3 p)
    refine ⟨h, fun n hn => ?_⟩
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd, Nat.cast_pow]
    simpa only [s, Nat.mul_add] using hh (2*n) (by omega)
  obtain ⟨N, hN⟩ := A281440.combine_periods s hprime k hk
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp (hN n hn).symm
  refine ⟨z, ?_⟩
  rw [bridge, bridge]
  exact_mod_cast hz
