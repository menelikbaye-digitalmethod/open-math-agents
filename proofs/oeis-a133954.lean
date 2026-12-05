import OMAStatements.S_oeis_a133954

/-!
# The equality cases for the Newman sum at a prime

The binary digit expansion expresses the sum as a product of additive
characters. After a cyclotomic normalization, Parseval identifies the
equality case with an integral vector of sum zero and squared length two.
Its Fourier transform is a difference of two characters. Invariance under
doubling then forces the cyclotomic product to have constant absolute value.
Descent to the integers determines the order of 2 or of −2 modulo the prime.

V. Shevelev proved the forward implications in arXiv:0710.1354 (2007).
This file proves the two converses stated in OEIS A133954.
-/

namespace A133954

/-- Cyclotomic product over successive doublings of the residue a. -/
noncomputable def orbit (p : ℕ) [NeZero p] (a : ZMod p) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (1 - ZMod.stdAddChar (a * (2 : ZMod p)^j))

open OMA.S_oeis_a133954 Finset

private lemma pop_even (n : ℕ) : popcount (2*n) = popcount n := by
  rcases n with _ | n
  · rfl
  · simp [popcount]

private lemma pop_odd (n : ℕ) : popcount (2*n + 1) = popcount n + 1 := by
  rw [add_comm]
  unfold popcount
  rw [Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide))]
  simp

private lemma split_bit (f : ℕ → ℂ) (N : ℕ) :
    ∑ t ∈ range (2*N), f t = ∑ t ∈ range N, (f (2*t) + f (2*t+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1) = (2*N+1)+1 by omega, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

/-- The signed binary digit sum is the product over successive doublings. -/
theorem orbit_eq_digit_sum {p : ℕ} [NeZero p] (a : ZMod p) (n : ℕ) :
    orbit p a n = ∑ t ∈ range (2^n), (-1 : ℂ)^(popcount t) * ZMod.stdAddChar (a*(t : ZMod p)) := by
  induction n generalizing a with
  | zero => simp [orbit, popcount]
  | succ n ih =>
    rw [show 2^(n+1) = 2*(2^n) by ring, split_bit]
    have step : orbit p a (n+1) = orbit p (a*2) n * (1 - ZMod.stdAddChar a) := by
      simp [orbit, prod_range_succ', pow_succ', mul_assoc]
    rw [step, ih, sum_mul]
    apply sum_congr rfl
    intro t _
    rw [pop_even, pop_odd, pow_succ]
    push_cast
    rw [mul_add, mul_one, ← mul_assoc a 2, AddChar.map_add_eq_mul]
    ring

/-- Orthogonality filters the complete product onto the multiples of p. -/
theorem root_filter {p : ℕ} [NeZero p] :
    ∑ a : ZMod p, orbit p a p = (p : ℂ) * (D p : ℂ) := by
  classical
  simp_rw [orbit_eq_digit_sum]
  rw [sum_comm]
  have sumchars (t : ℕ) :
      ∑ a : ZMod p, ZMod.stdAddChar (a*(t : ZMod p)) = if p ∣ t then (p : ℂ) else 0 := by
    simpa [ZMod.natCast_eq_zero_iff, apply_ite] using
      AddChar.sum_mulShift (t : ZMod p) (ZMod.isPrimitive_stdAddChar p)
  simp_rw [← mul_sum, sumchars]
  unfold D
  push_cast
  rw [← sum_boole, ← sum_boole, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro t _
  rcases Nat.even_or_odd (popcount t) with he | ho
  · simp [he, he.neg_one_pow, mul_comm]
  · have he : ¬ Even (popcount t) := Nat.not_even_iff_odd.mpr ho
    by_cases ht : p ∣ t <;> simp [he, ht, ho.neg_one_pow]
end A133954

namespace A133954

/-! ## Orbit products and their signs -/

open scoped ComplexConjugate
variable {p : ℕ} [NeZero p]

theorem orbit_add (a : ZMod p) (m n : ℕ) :
    orbit p a (m+n) = orbit p a m * orbit p (a*2^m) n := by
  simp only [orbit, Finset.prod_range_add, pow_add, mul_assoc]

theorem orbit_blocks (a : ZMod p) {h : ℕ} (hh : (2 : ZMod p)^h = 1) (k : ℕ) :
    orbit p a (h*k) = (orbit p a h)^k := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm, orbit_add, hh, mul_one, ih, pow_succ']

theorem orbit_full_eq_pow [Fact p.Prime] (a : ZMod p) (h2 : (2 : ZMod p) ≠ 0) :
    orbit p a (p-1) = orbit p a (orderOf (2 : ZMod p)) ^ ((p-1) / orderOf (2 : ZMod p)) := by
  have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2)
  simpa only [Nat.mul_div_cancel' hd] using
    orbit_blocks a (pow_orderOf_eq_one (2 : ZMod p)) ((p-1) / orderOf (2 : ZMod p))

theorem char_neg (a : ZMod p) : ZMod.stdAddChar (-a) = conj (ZMod.stdAddChar a) := by
  simp only [ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj _

theorem orbit_neg (a : ZMod p) (n : ℕ) : orbit p (-a) n = conj (orbit p a n) := by
  simp [orbit, char_neg, neg_mul]

private lemma neg_factor (a : ZMod p) :
    1 - ZMod.stdAddChar (-a) = - ZMod.stdAddChar (-a) * (1 - ZMod.stdAddChar a) := by
  have h : ZMod.stdAddChar (-a) * ZMod.stdAddChar a = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  linear_combination -h

/-- The phase of the conjugate product telescopes using 1+2+⋯+2^(n−1)=2^n−1. -/
theorem orbit_neg_phase (a : ZMod p) (n : ℕ) :
    orbit p (-a) n = (-1 : ℂ)^n * ZMod.stdAddChar (-a*(2^n-1)) * orbit p a n := by
  induction n with
  | zero => simp [orbit, AddChar.map_zero_eq_one]
  | succ n ih =>
    simp only [orbit, Finset.prod_range_succ] at ih ⊢
    rw [ih, neg_mul a (2^n), neg_factor, pow_succ (-1 : ℂ), pow_succ (2 : ZMod p)]
    rw [show -a * (2 ^ n * 2 - 1) = -a*(2^n-1) + -(a*2^n) by ring, AddChar.map_add_eq_mul]
    ring

/-- The full orbit over twice a half-period has uniform sign and modulus equal
to the squared absolute value of the half product. -/
theorem orbit_double (a : ZMod p) (m : ℕ)
    (h : (2 : ZMod p)^m = 1 ∨ (2 : ZMod p)^m = -1) :
    orbit p a (m+m) = (if (2 : ZMod p)^m = 1 then (-1 : ℂ)^m else 1) *
      (‖orbit p a m‖ : ℂ)^2 := by
  rw [orbit_add]
  by_cases hp : (2 : ZMod p)^m=1
  · have H := (orbit_neg a m).symm.trans (orbit_neg_phase a m)
    simp only [hp, sub_self, mul_zero, AddChar.map_zero_eq_one, mul_one] at H
    rw [hp, mul_one, if_pos rfl, ←Complex.mul_conj', H]
    have hs : ((-1 : ℂ)^m)*(-1)^m=1 := by rw [← mul_pow]; simp
    linear_combination -(orbit p a m)^2 * (hs)
  · have hm := h.resolve_left hp
    rw [if_neg hp, hm, mul_neg_one, orbit_neg, Complex.mul_conj', one_mul]

theorem norm_orbit_shift (a : ZMod p) (ha : a ≠ 0) (m : ℕ)
    (h : (2 : ZMod p)^m = 1 ∨ (2 : ZMod p)^m = -1) :
    ‖orbit p (a*2) m‖ = ‖orbit p a m‖ := by
  have hfun : ‖1 - ZMod.stdAddChar (a * 2^m)‖ = ‖1 - ZMod.stdAddChar a‖ := by
    rcases h with h|h
    · rw [h, mul_one]
    · rw [h, mul_neg_one, char_neg, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj, map_one]
  have hne : ‖1 - ZMod.stdAddChar a‖ ≠ 0 := by
    rw [norm_ne_zero_iff, sub_ne_zero]
    intro heq
    apply ha
    apply ZMod.injective_stdAddChar
    simpa only [AddChar.map_zero_eq_one] using heq.symm
  have H := congrArg norm ((orbit_add a 1 m).symm.trans ((congrArg (orbit p a) (Nat.add_comm 1 m)).trans (orbit_add a m 1)))
  simp only [norm_mul, pow_one] at H
  have hone (b : ZMod p) : orbit p b 1 = 1-ZMod.stdAddChar b := by simp [orbit]
  rw [hone, hone, hfun, mul_comm (‖orbit p a m‖)] at H
  exact mul_left_cancel₀ hne H

end A133954

namespace A133954
open Finset Complex

/-- Parseval on the cyclic group, with the positive sign convention. -/
theorem parseval_int {p : ℕ} [NeZero p] (c : ZMod p → ℤ) :
    ∑ a : ZMod p, ‖∑ i, (c i : ℂ) * ZMod.stdAddChar (a*i)‖^2 =
      (p : ℝ) * ∑ i, (c i : ℝ)^2 := by
  classical
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, map_sum, map_mul]
  have term (a i j : ZMod p) :
      ((starRingEnd ℂ) (c i : ℂ) * (starRingEnd ℂ) (ZMod.stdAddChar (a*i))) *
        ((c j : ℂ) * ZMod.stdAddChar (a*j)) =
      ((c i : ℂ)*(c j : ℂ)) * ZMod.stdAddChar (a*(j-i)) := by
    rw [← char_neg, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
    simp only [map_intCast]
    ring
  simp_rw [sum_mul, mul_sum, term]
  rw [sum_comm]
  apply Eq.trans (sum_congr rfl (fun i _ => sum_comm))
  simp_rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
  simp only [sub_eq_zero, ZMod.card, apply_ite, Nat.cast_zero, mul_zero,
    sum_ite_eq', mem_univ, if_true]
  rw [mul_sum, Complex.ofReal_sum]
  push_cast
  apply sum_congr rfl
  intros
  ring

theorem norm_one_sub_char {p : ℕ} [NeZero p] (a : ZMod p) :
    ‖1 - ZMod.stdAddChar a‖ ^ 2 = 2 * (1 - (ZMod.stdAddChar a).re) := by
  have h : ‖ZMod.stdAddChar a‖ = 1 := by exact Circle.norm_coe _
  have hc := congrArg (fun x : ℝ => x^2) h
  simp only [Complex.sq_norm, Complex.normSq_apply, one_pow] at hc
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, one_re, one_im]
  nlinarith

end A133954

namespace A133954
/-! ## An integral normalization of the Fourier coefficients -/

open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- Half the product over all nonzero residues, taking representatives 1, ..., (p−1) / 2. -/
noncomputable def normalizer (p : ℕ) [NeZero p] (a : ZMod p) : ℂ :=
  ∏ j ∈ Finset.range ((p - 1) / 2), (1 - ZMod.stdAddChar (a * ((j + 1 : ℕ) : ZMod p)))

theorem char_mul_nat (a : ZMod p) (n : ℕ) :
    ZMod.stdAddChar (a * (n : ZMod p)) = (ZMod.stdAddChar a) ^ n := by
  rw [mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]

/-- Collect the integer coefficients with equal exponents modulo p. -/
private noncomputable def cyclicCoeffs (P : ℤ[X]) (i : ZMod p) : ℤ :=
  ∑ n ∈ P.support, if (n : ZMod p) = i then P.coeff n else 0

private theorem sum_cyclicCoeffs (P : ℤ[X]) :
    ∑ i : ZMod p, cyclicCoeffs P i = P.eval 1 := by
  classical
  simp only [cyclicCoeffs, Finset.sum_comm (s := Finset.univ) (t := P.support)]
  simp [Polynomial.eval_eq_sum, Polynomial.sum_def]

private theorem fourier_cyclicCoeffs (P : ℤ[X]) (a : ZMod p) :
    ∑ i : ZMod p, (cyclicCoeffs P i : ℂ) * ZMod.stdAddChar (a * i) =
      P.eval₂ (Int.castRingHom ℂ) (ZMod.stdAddChar a) := by
  classical
  simp only [cyclicCoeffs, Int.cast_sum, Finset.sum_mul, Int.cast_ite, Int.cast_zero,
    ite_mul, zero_mul, Finset.sum_comm (s := Finset.univ) (t := P.support)]
  simp [char_mul_nat, Polynomial.eval₂_eq_sum, Polynomial.sum_def]

private noncomputable def geomFactor (j : ℕ) : ℤ[X] :=
  ∑ t ∈ Finset.range (((2 : ZMod p) ^ j / (j + 1)).val), X ^ ((j + 1) * t)

private lemma geomFactor_identity (a : ZMod p) {j : ℕ} (hj : j + 1 < p) :
    (geomFactor (p := p) j).eval₂ (Int.castRingHom ℂ) (ZMod.stdAddChar a) *
      (1 - ZMod.stdAddChar (a * ((j + 1 : ℕ) : ZMod p))) =
      1 - ZMod.stdAddChar (a * (2 : ZMod p) ^ j) := by
  classical
  let b := ((j + 1 : ℕ) : ZMod p)
  let q := ((2 : ZMod p) ^ j / b).val
  have hb : b ≠ 0 := by
    intro hb
    exact (not_le.mpr hj) (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hb))
  have hbq : b * (q : ZMod p) = (2 : ZMod p) ^ j := by
    simp [q, field]
  let z := ZMod.stdAddChar (a * b)
  have hgeom : (geomFactor (p := p) j).eval₂ (Int.castRingHom ℂ) (ZMod.stdAddChar a) =
      ∑ t ∈ Finset.range q, z ^ t := by
    simp [geomFactor, z, b, q, char_mul_nat, pow_mul, eval₂_pow, eval₂_finsetSum]
  change _ * (1 - z) = _
  rw [hgeom, geom_sum_mul_neg, ← char_mul_nat, mul_assoc, hbq]

/-- An integer vector of total zero realizes the normalized orbit by its Fourier transform. -/
theorem integral_coefficients (hp : 2 < p) :
    ∃ c : ZMod p → ℤ, (∑ i, c i) = 0 ∧ ∀ a : ZMod p,
      (∑ i, (c i : ℂ) * ZMod.stdAddChar (a * i)) * normalizer p a =
        (1 - ZMod.stdAddChar a) * orbit p a ((p - 1) / 2) := by
  classical
  let P : ℤ[X] := (1 - X) * ∏ j ∈ Finset.range ((p - 1) / 2), geomFactor (p := p) j
  refine ⟨cyclicCoeffs P, ?_, ?_⟩
  · simp [sum_cyclicCoeffs, P]
  · intro a
    rw [fourier_cyclicCoeffs]
    simp only [P, eval₂_mul, eval₂_sub, eval₂_one, eval₂_X, eval₂_finsetProd, normalizer,
      orbit, mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    exact geomFactor_identity a (by have := Finset.mem_range.mp hj; omega)

private theorem char_isPrimitiveRoot {a : ZMod p} (ha : a ≠ 0) :
    IsPrimitiveRoot (ZMod.stdAddChar a) p := by
  constructor
  · rw [← char_mul_nat, ZMod.natCast_self, mul_zero, AddChar.map_zero_eq_one]
  · intro n hn
    rw [← char_mul_nat, ← (ZMod.stdAddChar (N := p)).map_zero_eq_one,
      ZMod.injective_stdAddChar.eq_iff] at hn
    exact (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp hn).resolve_left ha)

/-- Pair the residues j and -j in the full cyclotomic product. -/
theorem normalizer_norm_sq (hp : 2 < p) {a : ZMod p} (ha : a ≠ 0) :
    ‖normalizer p a‖ ^ 2 = (p : ℝ) := by
  let m := (p - 1) / 2
  have hpm : p = m + m + 1 := by
    obtain ⟨k, hk⟩ := (Fact.out : Nat.Prime p).eq_two_or_odd'.resolve_left (by omega)
    dsimp [m]
    omega
  let F (j : ℕ) := 1 - ZMod.stdAddChar (a * ((j + 1 : ℕ) : ZMod p))
  have hfull : (∏ j ∈ Finset.range (m + m), F j) = (p : ℂ) := by
    have hr : IsPrimitiveRoot (ZMod.stdAddChar a) ((m + m) + 1) := hpm ▸ char_isPrimitiveRoot ha
    simp only [F, char_mul_nat]
    convert hr.prod_one_sub_pow_eq_order using 1
    exact_mod_cast hpm
  have hrefl (j : ℕ) (hj : j < m) : F (m + j) = starRingEnd ℂ (F (m - 1 - j)) := by
    dsimp [F]
    rw [map_sub, map_one, ← char_neg, ← mul_neg]
    congr 2
    apply congrArg (a * ·)
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add, show m + j + 1 + (m - 1 - j + 1) = p by omega, ZMod.natCast_self]
  have hsplit : (∏ j ∈ Finset.range m, F (m + j)) = starRingEnd ℂ (normalizer p a) := by
    change _ = starRingEnd ℂ (∏ j ∈ Finset.range m, F j)
    rw [map_prod, ← Finset.prod_range_reflect (fun j => starRingEnd ℂ (F j)) m]
    apply Finset.prod_congr rfl
    exact fun j hj => hrefl j (Finset.mem_range.mp hj)
  rw [Finset.prod_range_add, hsplit] at hfull
  change normalizer p a * starRingEnd ℂ (normalizer p a) = (p : ℂ) at hfull
  rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] at hfull
  exact_mod_cast hfull

/-- Subtract the common value from the constant coefficient. The resulting
coefficient vector has Fourier transform supported at zero, hence is constant. -/
private theorem integer_if_constant (P : ℤ[X]) (v : ℂ)
    (h : ∀ a : ZMod p, a ≠ 0 → P.eval₂ (Int.castRingHom ℂ) (ZMod.stdAddChar a) = v) :
    ∃ z : ℤ, (z : ℂ) = v := by
  classical
  let c := cyclicCoeffs (p := p) P
  let f (i : ZMod p) : ℂ := (c i : ℂ) - if i = 0 then v else 0
  have hf (a : ZMod p) (ha : a ≠ 0) : ZMod.dft f a = 0 := by
    have heval := (fourier_cyclicCoeffs P (-a)).trans (h (-a) (neg_ne_zero.mpr ha))
    simp only [ZMod.dft_apply, f, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_mul, neg_zero,
      AddChar.map_zero_eq_one, one_mul, sub_eq_zero]
    simpa [c, mul_comm, neg_mul] using heval
  have hc (t : ZMod p) : (p : ℂ) * f (-t) = ZMod.dft f 0 := by
    rw [← show ZMod.dft (ZMod.dft f) t = (p : ℂ) * f (-t) from congrFun (ZMod.dft_dft f) t,
      ZMod.dft_apply]
    rw [Finset.sum_eq_single 0 (fun a _ ha => by simp [hf a ha]) (by simp)]
    simp
  have heq := mul_left_cancel₀ (NeZero.ne (p : ℂ)) ((hc 0).trans (hc (-1)).symm)
  refine ⟨c 0 - c 1, ?_⟩
  simp [f] at heq
  push_cast
  linear_combination heq

theorem integer_if_orbit_pow_constant (n e : ℕ) (v : ℂ)
    (h : ∀ a : ZMod p, a ≠ 0 → (orbit p a n) ^ e = v) : ∃ z : ℤ, (z : ℂ) = v := by
  let P : ℤ[X] := (∏ j ∈ Finset.range n, (1 - X ^ (2 ^ j))) ^ e
  apply integer_if_constant (p := p) P v
  intro a ha
  rw [← h a ha]
  simp [P, eval₂_pow, eval₂_finsetProd, eval₂_sub, orbit, ← char_mul_nat]

end A133954

namespace A133954

open Finset

/-! ## Rigidity of the equality case -/

private theorem signed_indices {ι : Type*} [Fintype ι] (c : ι → ℤ)
    (hz : ∑ t, c t = 0) (hnz : ¬ ∀ t, c t = 0) :
    (∃ i, 0 < c i) ∧ (∃ j, c j < 0) := by
  constructor
  · by_contra! h
    exact hnz fun i => (sum_eq_zero_iff_of_nonpos (fun a _ => h a)).mp hz i (mem_univ i)
  · by_contra! h
    exact hnz fun i => (sum_eq_zero_iff_of_nonneg (fun a _ => h a)).mp hz i (mem_univ i)

/-- An integral vector of norm squared two and sum zero is a signed pair of point masses. -/
theorem norm_two_vector {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℤ)
    (hz : ∑ a, c a = 0) (h2 : ∑ a, (c a)^2 = 2) :
    ∃ i j, i ≠ j ∧ ∀ t, c t = (if t = i then 1 else 0) - (if t = j then 1 else 0) := by
  classical
  have bound (t : ι) : (c t)^2 ≤ 2 := h2 ▸ single_le_sum (fun a _ => sq_nonneg (c a)) (mem_univ t)
  have hnz : ¬ ∀ t, c t = 0 := by
    intro h
    simp [h] at h2
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := signed_indices c hz hnz
  have hi' : c i = 1 := by nlinarith [bound i]
  have hj' : c j = -1 := by nlinarith [bound j]
  have hij : i ≠ j := by rintro rfl; omega
  refine ⟨i, j, hij, fun t => ?_⟩
  by_cases hti : t = i
  · simp [hti, hij, hi']
  by_cases htj : t = j
  · simp [htj, hij.symm, hj']
  simp only [if_neg hti, if_neg htj, sub_zero]
  have hsub : ({i,j,t} : Finset ι) ⊆ univ := subset_univ _
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun a => (c a)^2) hsub
    (fun a _ _ => sq_nonneg (c a))
  simp [hij, Ne.symm hti, Ne.symm htj, hi', hj', h2] at hle
  nlinarith

theorem norm_two_fourier {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℤ)
    (hz : ∑ a, c a = 0) (h2 : ∑ a, (c a)^2 = 2) :
    ∃ i j, i ≠ j ∧ ∀ f : ι → ℂ, ∑ a, (c a : ℂ)*f a = f i - f j := by
  classical
  obtain ⟨i,j,hij,h⟩ := norm_two_vector c hz h2
  refine ⟨i,j,hij,fun f => ?_⟩
  simp_rw [h, Int.cast_sub, sub_mul]
  simp only [Int.cast_ite, Int.cast_zero, Int.cast_one, ite_mul, one_mul, zero_mul, sum_sub_distrib]
  simp

/-- Doubling preserves a nontrivial ratio of chord lengths only if that ratio is one. -/
theorem chord_ratio_rigid {x y : ℂ} {v : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (h : ‖1-x‖*v = ‖1-y‖) (hh : ‖1-x^2‖*v = ‖1-y^2‖) : v = 1 := by
  have hdx : ‖1-x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx1.symm)
  have hdy : ‖1-y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy1.symm)
  rw [show 1-x^2 = (1-x)*(1+x) by ring, show 1-y^2 = (1-y)*(1+y) by ring,
    norm_mul, norm_mul, mul_right_comm, h] at hh
  have he := mul_left_cancel₀ hdy hh
  have hx' := parallelogram_law_with_norm ℝ (1 : ℂ) x
  have hy' := parallelogram_law_with_norm ℝ (1 : ℂ) y
  rw [he, hx] at hx'
  rw [hy] at hy'
  have hm : ‖1-x‖ = ‖1-y‖ := by nlinarith [norm_nonneg (1-x), norm_nonneg (1-y)]
  rw [← hm] at h
  exact (mul_left_cancel₀ hdx) (h.trans (mul_one _).symm)

theorem fourier_rigidity {p : ℕ} [Fact p.Prime] (hp : (2 : ZMod p) ≠ 0)
    (c : ZMod p → ℤ) (u : ZMod p → ℂ)
    (hz : ∑ t, c t = 0) (h2 : ∑ t, (c t)^2 = 2)
    (hf : ∀ a, a ≠ 0 → ∑ t, (c t : ℂ)*ZMod.stdAddChar (a*t) =
      (1-ZMod.stdAddChar a)*u a)
    (hd : ∀ a, a ≠ 0 → ‖u (2*a)‖ = ‖u a‖) :
    ∀ a, a ≠ 0 → ‖u a‖ = 1 := by
  obtain ⟨i,j,hij,h⟩ := norm_two_fourier c hz h2
  have unit (a : ZMod p) : ‖ZMod.stdAddChar a‖ = 1 := Circle.norm_coe _
  have faith (a : ZMod p) (ha : a ≠ 0) : ZMod.stdAddChar a ≠ 1 := by
    rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one]
    exact ZMod.injective_stdAddChar.ne ha
  have ratio (a : ZMod p) (ha : a ≠ 0) :
      ‖1-ZMod.stdAddChar a‖*‖u a‖ = ‖1-ZMod.stdAddChar (a*(j-i))‖ := by
    have he := (hf a ha).symm.trans (h fun t => ZMod.stdAddChar (a*t))
    have hmul : ZMod.stdAddChar (a*j) = ZMod.stdAddChar (a*i)*ZMod.stdAddChar (a*(j-i)) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    rw [hmul, ← mul_one_sub] at he
    simpa only [norm_mul, unit, one_mul] using congrArg norm he
  have twice (a : ZMod p) : ZMod.stdAddChar (2*a) = (ZMod.stdAddChar a)^2 := by
    rw [two_mul, AddChar.map_add_eq_mul, pow_two]
  intro a ha
  apply chord_ratio_rigid (unit a) (unit (a*(j-i))) (faith a ha)
    (faith _ (mul_ne_zero ha (sub_ne_zero.mpr hij.symm))) (ratio a ha)
  have hh := ratio (2*a) (mul_ne_zero hp ha)
  rwa [mul_assoc, twice, twice, hd a ha] at hh

end A133954

namespace A133954

open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

theorem half_power_cases (hp : 2 < p) :
    (2 : ZMod p)^((p-1)/2) = 1 ∨ (2 : ZMod p)^((p-1)/2) = -1 := by
  obtain ⟨t, ht⟩ := (Fact.out : Nat.Prime p).eq_two_or_odd'.resolve_left (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) hp ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  apply sq_eq_one_iff.mp
  rw [←pow_mul, show (p-1)/2*2 = p-1 by omega, ZMod.pow_card_sub_one_eq_one h2]

/-- A prime cannot be a proper power of the absolute value of an integer. -/
private lemma exponent_eq_one {v : ℂ} {e : ℕ} (integer : ∃ z : ℤ, (z : ℂ) = v)
    (power : ‖v‖^e = p) : e = 1 := by
  obtain ⟨z, rfl⟩ := integer
  rw [Complex.norm_intCast, ←Int.cast_abs, ←Int.natCast_natAbs] at power
  have h : z.natAbs^e = p := by exact_mod_cast power
  exact ((Fact.out : Nat.Prime p).pow_eq_iff.mp h).2

private lemma pos_orbit_half (a : ZMod p) {r : ℕ} (h : (2 : ZMod p)^r = -1)
    (hn : (2 : ZMod p)^r ≠ 1) :
    orbit p a (r+r) = (‖orbit p a (r+r)‖ : ℂ) := by
  rw [orbit_double a r (Or.inr h), if_neg hn, one_mul, ←Complex.ofReal_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

private lemma odd_orbit_square (a : ZMod p) {h : ℕ} (hh : (2 : ZMod p)^h = 1)
    (ho : Odd h) : orbit p a h ^ 2 = -(‖orbit p a h‖ : ℂ)^2 := by
  have H := (orbit_neg a h).symm.trans (orbit_neg_phase a h)
  rw [hh, sub_self, mul_zero, AddChar.map_zero_eq_one, mul_one, ho.neg_one_pow, neg_one_mul] at H
  rw [←Complex.mul_conj', H]
  ring

/-- Once the orbit norms have common k-th power p, integral descent leaves
only the primitive and semiprimitive cases, with opposite half-period signs. -/
theorem classify_norm (hp : 2 < p) {h k : ℕ} (hor : orderOf (2 : ZMod p) = h)
    (hdiv : h*k = p-1) (hval : ∀ a : ZMod p, a ≠ 0 → ‖orbit p a h‖^k = p)
    (desc : ∀ (e : ℕ) (v : ℂ), (∀ a : ZMod p, a ≠ 0 → orbit p a h ^ e = v) →
      ∃ z : ℤ, (z : ℂ) = v) :
    (orderOf (2 : ZMod p) = p-1 ∧ (2 : ZMod p)^((p-1)/2) ≠ 1) ∨
    (p%4 = 3 ∧ orderOf (-2 : ZMod p) = p-1 ∧ (2 : ZMod p)^((p-1)/2) = 1 ∧
      Odd ((p-1)/2)) := by
  have ⟨hh, hk⟩ := Nat.mul_ne_zero_iff.mp (show h*k ≠ 0 by omega)
  have hx := hval 1 one_ne_zero
  have hpow : (2 : ZMod p)^h = 1 := hor ▸ pow_orderOf_eq_one _
  have eqn (a : ZMod p) (ha : a ≠ 0) : ‖orbit p a h‖ = ‖orbit p 1 h‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hk).mp ((hval a ha).trans hx.symm)
  rcases Nat.even_or_odd h with ⟨r,hr⟩ | ho
  · have hn : (2 : ZMod p)^r ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by omega)
    have hm : (2 : ZMod p)^r = -1 := by
      apply (sq_eq_one_iff.mp ?_).resolve_left hn
      rw [←pow_mul, show r*2=h by omega, hpow]
    -- For even h the orbit products are positive real and have the same norm.
    have integer := desc 1 (‖orbit p 1 h‖ : ℂ) (by
      intro a ha
      rw [pow_one, ←eqn a ha, hr]
      exact pos_orbit_half a hm hn)
    have hk1 : k = 1 := exponent_eq_one integer (by simpa using hx)
    left
    simp [hk1] at hdiv
    exact ⟨hor.trans hdiv, (show (p-1)/2=r by omega) ▸ hn⟩
  · -- For odd h the squares of all orbit products are the same negative real.
    have integer := desc 2 (-(‖orbit p 1 h‖ : ℂ)^2) (by
      intro a ha
      rw [odd_orbit_square a hpow ho, eqn a ha])
    obtain ⟨t, ht⟩ := (Fact.out : Nat.Prime p).eq_two_or_odd'.resolve_left (by omega)
    obtain ⟨s, hs⟩ := (Nat.even_mul.mp (show Even (h*k) from ⟨t, by omega⟩)).resolve_left
      (by simpa using ho)
    have hs1 : s = 1 := exponent_eq_one integer (by
      rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        ←pow_mul, show 2*s=k by omega, hx])
    have hk2 : k=2 := by omega
    have hm : (p-1)/2=h := by rw [hk2] at hdiv; omega
    have hon : orderOf (-1 : ZMod p) = 2 := by
      rw [orderOf_neg_one, ringChar.eq (ZMod p) p, if_neg (by omega)]
    right
    refine ⟨?_, ?_, hm ▸ hpow, hm ▸ ho⟩
    · obtain ⟨t,ht⟩ := ho
      rw [hk2] at hdiv
      omega
    · rw [neg_eq_neg_one_mul, (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime]
      · rw [hon, hor, ←hdiv, hk2, Nat.mul_comm]
      · rw [hon,hor]
        exact Nat.coprime_two_left.mpr ho

end A133954

namespace A133954

variable {p : ℕ} [Fact p.Prime]

/-- An integral normalized spectrum of energy two forces the square norm of each
nonzero half orbit to equal p. Here G is the geometric product normalizer. -/
theorem orbit_norm_eq_of_equality (hp : 2 < p) (c : ZMod p → ℤ) (G : ZMod p → ℂ)
    (hz : ∑ i, c i = 0) (h2 : ∑ i, (c i)^2 = 2)
    (hf : ∀ a, (∑ i, (c i:ℂ)*ZMod.stdAddChar (a*i))*G a =
      (1-ZMod.stdAddChar a)*orbit p a ((p-1)/2))
    (hG : ∀ a, a ≠ 0 → ‖G a‖^2 = p)
    (hpow : (2 : ZMod p)^((p-1)/2) = 1 ∨ (2 : ZMod p)^((p-1)/2) = -1) :
    ∀ a, a ≠ 0 → ‖orbit p a ((p-1)/2)‖^2 = p := by
  let m := (p-1)/2
  let u := fun a => orbit p a m / G a
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hp) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have hGp (a : ZMod p) (ha : a ≠ 0) : ‖G a‖ ≠ 0 := by
    have h := hG a ha
    have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
    intro hzero
    rw [hzero] at h
    linarith
  have he (a : ZMod p) (ha : a ≠ 0) :
      ∑ i, (c i:ℂ)*ZMod.stdAddChar (a*i) = (1-ZMod.stdAddChar a)*u a := by
    change _ = _*(_ / _)
    rw [← mul_div_assoc]
    exact (eq_div_iff (norm_ne_zero_iff.mp (hGp a ha))).mpr (hf a)
  have hd (a : ZMod p) (ha : a ≠ 0) : ‖u (2*a)‖ = ‖u a‖ := by
    have hmag : ‖G (2*a)‖ = ‖G a‖ :=
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
        ((hG _ (mul_ne_zero htwo ha)).trans (hG _ ha).symm)
    simp only [u, norm_div, hmag]
    rw [mul_comm 2 a, norm_orbit_shift a ha m hpow]
  have H := fourier_rigidity htwo c u hz h2 he hd
  intro a ha
  have H1 := H a ha
  simp only [u, norm_div] at H1
  have H2 := (div_eq_one_iff_eq (hGp a ha)).mp H1
  exact (congrArg (·^2) H2).trans (hG a ha)

/-- A half-orbit norm square equals the k-th power of the norm of one full
period, where k is the index of the subgroup generated by 2. -/
theorem orbit_period_norm_of_half (hp : 2 < p)
    (hpow : (2 : ZMod p)^((p-1)/2) = 1 ∨ (2 : ZMod p)^((p-1)/2) = -1)
    (hnorm : ∀ a : ZMod p, a ≠ 0 → ‖orbit p a ((p-1)/2)‖^2 = p) :
    ∀ a : ZMod p, a ≠ 0 →
      ‖orbit p a (orderOf (2 : ZMod p))‖^((p-1)/orderOf (2 : ZMod p)) = p := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hp) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  obtain ⟨k,hk⟩ := (Fact.out : Nat.Prime p).eq_two_or_odd'.resolve_left (by omega)
  intro a ha
  have he := congrArg norm (orbit_double a ((p-1)/2) hpow)
  rw [show (p-1)/2+(p-1)/2=p-1 by omega, orbit_full_eq_pow a htwo] at he
  split_ifs at he <;>
    simpa [norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hnorm a ha] using he

end A133954

namespace A133954
open Finset Complex OMA.S_oeis_a133954

/-! ## Recovering the sign of the Newman sum -/

noncomputable def halfSign (p : ℕ) [NeZero p] : ℝ :=
  if (2 : ZMod p)^((p-1)/2) = 1 then (-1 : ℝ)^((p-1)/2) else 1

theorem halfSign_sq (p : ℕ) [NeZero p] : halfSign p ^ 2 = 1 := by
  unfold halfSign
  split
  · rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  · norm_num

theorem sum_chord_energy {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (hh : (2 : ZMod p)^((p-1)/2) = 1 ∨ (2 : ZMod p)^((p-1)/2) = -1) :
    ∑ a : ZMod p, ‖1-ZMod.stdAddChar a‖^2 * ‖orbit p a ((p-1)/2)‖^2 =
      2 * (p : ℝ) * halfSign p * (D p : ℝ) := by
  let m := (p-1)/2
  have hodd := (Fact.out : p.Prime).eq_two_or_odd'.resolve_left (by omega)
  have hm : m+m+1 = p := by obtain ⟨k,hk⟩ := hodd; dsimp [m]; omega
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  have factor (a : ZMod p) : orbit p a p = (1-ZMod.stdAddChar a) *
      (halfSign p * ‖orbit p a m‖^2 : ℝ) := by
    calc
      orbit p a p = orbit p a (m+m) * (1-ZMod.stdAddChar a) := by
        conv_lhs => arg 3; rw [← hm]
        unfold orbit
        rw [prod_range_succ]
        have he : (2 : ZMod p)^(m+m) = 1 := by
          rw [show m+m=p-1 by omega, ZMod.pow_card_sub_one_eq_one htwo]
        rw [he, mul_one]
      _ = _ := by
        rw [orbit_double _ _ hh]
        by_cases he : (2 : ZMod p)^((p-1)/2) = 1 <;> simp [halfSign, m, he, mul_comm, mul_assoc]
  have hf := congrArg Complex.re (root_filter (p:=p))
  simp only [factor, Complex.re_sum, mul_re, ofReal_re, ofReal_im, mul_zero,
    sub_zero, sub_re, one_re, natCast_re, intCast_re, natCast_im, intCast_im] at hf
  have eq : (∑ a : ZMod p, ‖1-ZMod.stdAddChar a‖^2 * ‖orbit p a m‖^2) =
      (2 * halfSign p) * ∑ a : ZMod p, (1-(ZMod.stdAddChar a).re) *
        (halfSign p * ‖orbit p a m‖^2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    rw [norm_one_sub_char]
    linear_combination -2*(1-(ZMod.stdAddChar a).re)*‖orbit p a m‖^2 * halfSign_sq p
  rw [eq, hf]
  ring

end A133954

namespace A133954
open Finset OMA.S_oeis_a133954

theorem equality_data {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (hD : D p = (p:ℤ) ∨ D p = -(p:ℤ)) :
    (∀ a : ZMod p, a≠0 → ‖orbit p a (orderOf (2:ZMod p))‖^((p-1)/orderOf (2:ZMod p)) = (p:ℝ)) ∧
      halfSign p * (D p : ℝ) = (p:ℝ) := by
  classical
  obtain ⟨c, hzero, hcoef⟩ := integral_coefficients (p:=p) hp
  let w (a : ZMod p) := ∑ i, (c i:ℂ)*ZMod.stdAddChar (a*i)
  have point (a : ZMod p) : ‖w a‖^2 * p = ‖1-ZMod.stdAddChar a‖^2 * ‖orbit p a ((p-1)/2)‖^2 := by
    rcases eq_or_ne a 0 with rfl | ha
    · have hw : w 0 = 0 := by simpa [w] using congrArg (fun z : ℤ => (z:ℂ)) hzero
      simp [hw]
    · have h := congrArg (fun z : ℂ => ‖z‖^2) (hcoef a)
      change ‖w a * normalizer p a‖^2 = ‖(1-ZMod.stdAddChar a)*orbit p a ((p-1)/2)‖^2 at h
      rwa [norm_mul, norm_mul, mul_pow, mul_pow, normalizer_norm_sq hp ha] at h
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hpow := half_power_cases (p:=p) hp
  have hexpr := sum_chord_energy hp hpow
  rw [← sum_congr rfl (fun a _ => point a), ← sum_mul] at hexpr
  change (∑ a, ‖∑ i, (c i:ℂ)*ZMod.stdAddChar (a*i)‖^2) * p = _ at hexpr
  rw [parseval_int] at hexpr
  have hsum : 0 ≤ ∑ i, (c i:ℝ)^2 := sum_nonneg (fun i _ => sq_nonneg _)
  have hscaled : (p:ℝ) * (∑ i, (c i:ℝ)^2) = 2 * (halfSign p * (D p : ℝ)) := by
    apply mul_right_cancel₀ hpR.ne'
    linear_combination hexpr
  have hsign : halfSign p * (D p : ℝ) = p ∨ halfSign p * (D p : ℝ) = -(p : ℝ) := by
    rcases sq_eq_one_iff.mp (halfSign_sq p) with hs | hs <;>
      rcases hD with hd | hd <;> simp [hs, hd]
  have hpositive : halfSign p * (D p : ℝ) = p := hsign.resolve_right (by
    intro hneg
    rw [hneg] at hscaled
    linarith [mul_nonneg hpR.le hsum])
  rw [hpositive] at hscaled
  have hmass : ∑ i, (c i:ℝ)^2 = 2 := by
    apply mul_left_cancel₀ hpR.ne'
    linarith
  have hmassZ : ∑ i, (c i)^2 = 2 := by exact_mod_cast hmass
  exact ⟨orbit_period_norm_of_half hp hpow (orbit_norm_eq_of_equality hp c
    (normalizer p) hzero hmassZ hcoef (fun _ ha => normalizer_norm_sq hp ha) hpow), hpositive⟩
end A133954

namespace A133954

theorem classify_orbits {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (hv : ∀ a : ZMod p, a ≠ 0 → ‖orbit p a (orderOf (2 : ZMod p))‖^
       ((p-1)/orderOf (2 : ZMod p)) = p) :
    (orderOf (2 : ZMod p) = p-1 ∧ (2 : ZMod p)^((p-1)/2) ≠ 1) ∨
    (p%4=3 ∧ orderOf (-2 : ZMod p) = p-1 ∧ (2 : ZMod p)^((p-1)/2) = 1 ∧
      Odd ((p-1)/2)) := by
  have h2 : (2 : ZMod p) ≠ 0 := fun he =>
    Nat.not_dvd_of_pos_of_lt (by decide) hp ((ZMod.natCast_eq_zero_iff 2 p).mp he)
  exact classify_norm hp rfl
    (Nat.mul_div_cancel' (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2)))
    hv (integer_if_orbit_pow_constant _)


end A133954

open OMA.S_oeis_a133954

open A133954 in
theorem OMA.solution : type_of% @OMA.S_oeis_a133954.main := by
  intro p hprime
  by_cases htwo : p = 2
  · subst p
    have h : D 2 = 0 := by decide
    simp [h]
  have hp : 2 < p := by have := hprime.two_le; omega
  let : Fact p.Prime := ⟨hprime⟩
  have hpos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  constructor
  · intro hd
    obtain ⟨hv, hs⟩ := equality_data hp (Or.inl hd)
    rcases classify_orbits hp hv with h | ⟨_, _, hm, ho⟩
    · exact h.1
    · simp [halfSign, hm, ho.neg_one_pow, hd] at hs
      linarith
  · intro hd
    obtain ⟨hv, hs⟩ := equality_data hp (Or.inr hd)
    rcases classify_orbits hp hv with ⟨_, hm⟩ | ⟨h4, hord, _⟩
    · simp [halfSign, hm, hd] at hs
      linarith
    · exact ⟨h4,hord⟩
