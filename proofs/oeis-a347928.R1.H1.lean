import OMAReductions.R_oeis_a347928_R1

/-!
Shift the scaled Mandelbrot–Larsen polynomials by one modulo three.
The generating series of the shifted polynomials has constant slice X. Its next
three slices satisfy linear equations that can be split into even and odd indices.
Splitting the cubic slice twice gives a recurrence under multiplication of the
index by four. The coefficient at index 2m is v₂(m)+1 modulo three when v₂(m) is odd.

See https://oeis.org/A347928 and Calkin, Chan and Corless, Some Facts and Conjectures
about Mandelbrot Polynomials, §3.1. Statement by @max-otc. Reduction by @MK-Henry.
AI agents by Baris Ari
-/

open OMA.S_oeis_a347928 OMA.R_oeis_a347928_R1 Finset

namespace CubicBridge

abbrev F₃ := ZMod 3
abbrev Y := Polynomial F₃
abbrev S := PowerSeries F₃

noncomputable abbrev sq {R : Type} [CommRing R] : PowerSeries R →ₐ[R] PowerSeries R :=
  PowerSeries.expand 2 (by decide)

/-- Reduce coefficients mod three and shift the variable by one. -/
noncomputable def shift : Polynomial ℤ →+* Y :=
  (Polynomial.compRingHom (Polynomial.X + 1 : Y)).comp
    (Polynomial.mapRingHom (Int.castRingHom F₃))

/-- The generating polynomial variable shifts to X + 1. -/
private lemma shift_X : shift Polynomial.X = Polynomial.X + 1 := by
  simp [shift]

/-- Vanishing at −2 kills the constant coefficient after shifting modulo three. -/
private lemma shift_const (n : ℕ) (hn : 2 ≤ n) : (shift (P n)).coeff 0 = 0 := by
  change (((P n).map (Int.castRingHom F₃)).comp (Polynomial.X + 1)).coeff 0 = 0
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, zero_add]
  rw [show (1 : F₃) = Int.castRingHom F₃ (-2) by decide,
    Polynomial.eval_map, Polynomial.eval₂_hom, eval_P_neg_two n hn, map_zero]

/-- The shifted polynomials as coefficients of a generating series in the index. -/
noncomputable def full : PowerSeries Y := PowerSeries.mk fun n => shift (P n)

/-- Index n recovers the shifted polynomial P(n). -/
private lemma full_coeff (n : ℕ) : PowerSeries.coeff n full = shift (P n) :=
  PowerSeries.coeff_mk _ _

/-- Slice the bivariate generating series by the degree of the shifted variable. -/
noncomputable def layer (j : ℕ) : PowerSeries Y →+ S where
  toFun g := PowerSeries.mk fun n => (PowerSeries.coeff n g).coeff j
  map_zero' := by apply PowerSeries.ext; intro n; simp
  map_add' f g := by apply PowerSeries.ext; intro n; simp

/-- The nth coefficient of layer j is the jth coefficient of the nth polynomial. -/
theorem coeff_layer (j n : ℕ) (g : PowerSeries Y) :
    PowerSeries.coeff n (layer j g) = (PowerSeries.coeff n g).coeff j := by
  simp [layer]

/-- Multiplication in a slice is convolution of the slices. -/
private lemma layer_product (j : ℕ) (g h : PowerSeries Y) :
    layer j (g * h) = ∑ i ∈ Finset.HasAntidiagonal.antidiagonal j, layer i.1 g * layer i.2 h := by
  apply PowerSeries.ext; intro n
  simp only [coeff_layer, PowerSeries.coeff_mul, Polynomial.finsetSum_coeff,
    Polynomial.coeff_mul, map_sum]
  exact Finset.sum_comm

/-- Taking a layer commutes with doubling the series indices. -/
private lemma layer_sq (j : ℕ) (g : PowerSeries Y) : layer j (sq g) = sq (layer j g) := by
  apply PowerSeries.ext; intro n
  by_cases h : 2 ∣ n
  · obtain ⟨k, rfl⟩ := h
    simp only [coeff_layer, sq, PowerSeries.coeff_expand_mul]
  · simp only [coeff_layer, sq, PowerSeries.coeff_expand_of_not_dvd _ _ _ h,
      Polynomial.coeff_zero]

/-- Multiplication by the series variable shifts each layer by one index. -/
private lemma layer_t (j : ℕ) (g : PowerSeries Y) :
    layer j (PowerSeries.X * g) = PowerSeries.X * layer j g := by
  apply PowerSeries.ext; intro n
  cases n <;> simp [coeff_layer, PowerSeries.coeff_zero_X_mul]

/-- The source term is supported only in the linear layer. -/
private lemma layer_tY (j : ℕ) :
    layer j (PowerSeries.C (Polynomial.X : Y) * PowerSeries.X) =
      if j = 1 then PowerSeries.X else 0 := by
  apply PowerSeries.ext; intro n
  by_cases hn : n = 1 <;> by_cases hj : j = 1 <;>
    simp [coeff_layer, PowerSeries.coeff_X, Polynomial.coeff_X, hn, hj, eq_comm]

/-- The quadratic equation obtained by summing the registered recurrence. -/
private lemma full_equation :
    full + sq full = PowerSeries.C (Polynomial.X + 1 : Y) * PowerSeries.X + full * full := by
  apply PowerSeries.ext; intro n
  have h0 : PowerSeries.coeff 0 full = 0 := by simp [full_coeff, P_zero]
  have h0c : PowerSeries.constantCoeff full = 0 := by
    rwa [PowerSeries.coeff_zero_eq_constantCoeff] at h0
  have h1 : PowerSeries.coeff 1 full = Polynomial.X + 1 := by
    rw [full_coeff, P_one, shift_X]
  obtain _ | _ | n := n
  · simp [sq, h0c]
  · simp [h0c, h1, sq, PowerSeries.coeff_expand, PowerSeries.coeff_mul,
      Nat.sum_antidiagonal_succ]
  have hsum : PowerSeries.coeff (n + 2) (full * full) =
      ∑ i ∈ range (n + 1), shift (P (i + 1) * P (n + 1 - i)) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ', sum_range_succ]
    simp only [h0, zero_mul, Nat.sub_self, mul_zero, add_zero]
    apply sum_congr rfl
    intro i hi
    rw [map_mul, full_coeff, full_coeff, show n + 2 - (i + 1) = n + 1 - i by omega]
  have hsource :
      PowerSeries.coeff (n + 2) (PowerSeries.C (Polynomial.X + 1 : Y) * PowerSeries.X) = 0 := by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, if_neg (by omega), mul_zero]
  have hcancel :
      shift (if Even (n + 2) then (2 : Polynomial ℤ) ^ (n + 1) * P ((n + 2) / 2) else 0) +
        PowerSeries.coeff (n + 2) (sq full) = 0 := by
    rw [PowerSeries.coeff_expand]
    by_cases h : 2 ∣ n + 2
    · have he : Even (n + 2) := even_iff_two_dvd.mpr h
      rw [if_pos he, if_pos h, map_mul, map_pow, map_ofNat, full_coeff]
      have ht : (2 : Y) = -1 := by
        simpa only [map_ofNat, map_neg, map_one] using
          congrArg (Polynomial.C : F₃ →+* Y) (show (2 : F₃) = -1 by decide)
      have hodd : Odd (n + 1) := ⟨n / 2, by omega⟩
      rw [ht, hodd.neg_one_pow]
      ring
    · have he : ¬ Even (n + 2) := fun e => h (even_iff_two_dvd.mp e)
      rw [if_neg he, if_neg h, map_zero, add_zero]
  rw [map_add, map_add, hsource, zero_add, hsum, full_coeff,
    P_rec, map_add, map_sum, add_right_comm, hcancel, zero_add]

/-- Subtract the constant slice t. All residual coefficients have positive y-degree. -/
noncomputable def rest : PowerSeries Y := full - PowerSeries.X

/-- Subtracting the series variable removes the entire constant layer. -/
theorem rest_zero : layer 0 rest = 0 := by
  apply PowerSeries.ext; intro n
  simp only [coeff_layer, rest, map_sub, map_zero, full_coeff, PowerSeries.coeff_X]
  obtain _ | _ | n := n
  · simp [P_zero]
  · simp [P_one, shift_X]
  · simp [shift_const _ (by omega : 2 ≤ n + 2)]

noncomputable abbrev op {R : Type} [CommRing R] (g : PowerSeries R) : PowerSeries R :=
  (1 + PowerSeries.X) * g + sq g

/-- Three vanishes in the coefficient polynomial ring. -/
private lemma threeY : (3 : Y) = 0 := by
  simpa only [map_ofNat, map_zero] using
    congrArg (Polynomial.C : F₃ →+* Y) (show (3 : F₃) = 0 by decide)

/-- A power series ring inherits the relation 3 = 0 from its coefficients. -/
private lemma three_series {R : Type} [CommSemiring R] (h : (3 : R) = 0) :
    (3 : PowerSeries R) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (PowerSeries.C : R →+* PowerSeries R) h

/-- Removing the constant layer leaves a quadratic equation for the rest. -/
private lemma rest_equation :
    op rest = PowerSeries.C (Polynomial.X : Y) * PowerSeries.X + rest * rest := by
  simp only [op, rest, map_sub, sq, PowerSeries.expand_X]
  have h := full_equation
  simp only [sq, map_add, map_one] at h
  linear_combination h + (PowerSeries.X * full - PowerSeries.X ^ 2) * (three_series threeY)

/-- The linear recurrence operator acts separately on each layer. -/
private lemma layer_op (j : ℕ) (g : PowerSeries Y) : layer j (op g) = op (layer j g) := by
  simp only [op, add_mul, one_mul, map_add, layer_t, layer_sq]

/-- The shifted quadratic equation at any fixed degree in the polynomial variable. -/
private lemma layer_equation (j : ℕ) : op (layer j rest) =
    (if j = 1 then PowerSeries.X else 0) +
      ∑ i ∈ Finset.HasAntidiagonal.antidiagonal j, layer i.1 rest * layer i.2 rest := by
  have h := congrArg (layer j) rest_equation
  rwa [layer_op, map_add, layer_tY, layer_product] at h

/-- The linear coefficient is driven by the source term. -/
theorem degree_one : op (layer 1 rest) = PowerSeries.X := by
  have hi : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  simpa [hi, rest_zero] using layer_equation 1

/-- The quadratic coefficient is driven by the square of the linear coefficient. -/
theorem degree_two : op (layer 2 rest) = layer 1 rest * layer 1 rest := by
  have hi : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
  simpa [hi, rest_zero] using layer_equation 2

/-- In characteristic three, twice the linear-quadratic product equals its negative. -/
theorem degree_three : op (layer 3 rest) = -(layer 1 rest * layer 2 rest) := by
  have hi : Finset.HasAntidiagonal.antidiagonal (3 : ℕ) =
      {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  have h := layer_equation 3
  simp [hi, rest_zero, mul_comm (layer 2 rest)] at h
  have h3 : (3 : S) = 0 := three_series (show (3 : F₃) = 0 by decide)
  linear_combination h + (layer 1 rest * layer 2 rest) * h3

/-- A nonzero cubic coefficient after reduction rules out divisibility of the content. -/
theorem not_dvd_content_of_cubic {n : ℕ} (hn : 2 ≤ n)
    (h : PowerSeries.coeff n (layer 3 rest) ≠ 0) : ¬ (3 : ℤ) ∣ (P n).content := by
  intro hd
  have hz : shift (P n) = 0 := by
    obtain ⟨p, hp⟩ := (Polynomial.dvd_content_iff_C_dvd).mp hd
    rw [hp, map_mul]
    have h3 : shift (Polynomial.C (3 : ℤ)) = 0 := by
      simpa [shift] using threeY
    rw [h3, zero_mul]
  apply h
  simp [coeff_layer, rest, full_coeff, PowerSeries.coeff_X, show n ≠ 1 by omega, hz]

end CubicBridge

open PowerSeries

namespace MandelbrotCubic

private abbrev F := ZMod 3
private abbrev S := PowerSeries F
private instance : CharP S 3 := charP_of_injective_ringHom C_injective 3
private noncomputable abbrev sqExpand : S →ₐ[F] S := PowerSeries.expand 2 (by decide)
/-- Select coefficients along an index map. The parity sections are additive. -/
private noncomputable def sectionAt (index : ℕ → ℕ) : S →+ S where
  toFun f := mk fun n => coeff (index n) f
  map_zero' := by ext; simp
  map_add' f g := by ext; simp

private noncomputable abbrev evenPart := sectionAt (fun n => 2 * n)
private noncomputable abbrev oddPart := sectionAt (fun n => 2 * n + 1)

/-- The nth even-section coefficient is the original coefficient at 2n. -/
private theorem coeff_even (f : S) (n : ℕ) : coeff n (evenPart f) = coeff (2 * n) f := by
  simp [evenPart, sectionAt]

/-- The nth odd-section coefficient is the original coefficient at 2n + 1. -/
private theorem coeff_odd (f : S) (n : ℕ) : coeff n (oddPart f) = coeff (2 * n + 1) f := by
  simp [oddPart, sectionAt]

/-- The decomposition into even and odd coefficients is unique. -/
private theorem coordinates (a b : S) :
    evenPart (sqExpand a + X * sqExpand b) = a ∧
    oddPart (sqExpand a + X * sqExpand b) = b := by
  constructor
  · ext n
    rw [coeff_even, map_add, PowerSeries.coeff_expand_mul]
    cases n with
    | zero => rw [Nat.mul_zero, coeff_zero_X_mul, add_zero]
    | succ n =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, coeff_succ_X_mul,
        PowerSeries.coeff_expand_of_not_dvd _ _ _ (by omega), add_zero]
  · ext n
    rw [coeff_odd, map_add, coeff_succ_X_mul, PowerSeries.coeff_expand_of_not_dvd _ _ _ (by omega),
      zero_add, PowerSeries.coeff_expand_mul]

/-- Reconstruct a power series from its even and odd coefficients. -/
private theorem split (f : S) : f = sqExpand (evenPart f) + X * sqExpand (oddPart f) := by
  obtain ⟨he, ho⟩ := coordinates (evenPart f) (oddPart f)
  ext n
  by_cases hn : 2 ∣ n
  · obtain ⟨k, rfl⟩ := hn
    simpa only [coeff_even] using (congrArg (coeff k) he).symm
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    simpa only [coeff_odd] using (congrArg (coeff k) ho).symm

/-- Multiply the two parity decompositions and collect like parities. -/
@[simp] private theorem part_mul (a b : S) :
    evenPart (a * b) = evenPart a * evenPart b + X * (oddPart a * oddPart b) ∧
    oddPart (a * b) = evenPart a * oddPart b + oddPart a * evenPart b := by
  have h : a * b = sqExpand (evenPart a * evenPart b + X * (oddPart a * oddPart b)) +
      X * sqExpand (evenPart a * oddPart b + oddPart a * evenPart b) := by
    conv_lhs => rw [split a, split b]
    simp only [map_mul, map_add, PowerSeries.expand_X]
    ring
  exact h.symm ▸ coordinates _ _

/-- In characteristic three, cubing has no mixed terms. -/
@[simp] private theorem part_cube (a : S) :
    evenPart (a ^ 3) = evenPart a ^ 3 ∧ oddPart (a ^ 3) = X * oddPart a ^ 3 := by
  have h : a ^ 3 = sqExpand (evenPart a ^ 3) + X * sqExpand (X * oddPart a ^ 3) := by
    conv_lhs => rw [split a]
    rw [add_pow_char _ _ 3]
    simp only [mul_pow, map_pow, map_mul, PowerSeries.expand_X]
    ring
  exact h.symm ▸ coordinates _ _

/-- Even coefficients of a square receive contributions from both parities. -/
@[simp] private theorem even_sq (a : S) :
    evenPart (a ^ 2) = evenPart a ^ 2 + X * (oddPart a ^ 2) := by
  simp only [pow_two, part_mul]

/-- Odd coefficients of a square come from the two mixed products. -/
@[simp] private theorem odd_sq (a : S) :
    oddPart (a ^ 2) = 2 * (evenPart a * oddPart a) := by
  rw [pow_two, (part_mul _ _).2]
  ring

/-- The even and odd sections of an expanded power series. -/
@[simp] private theorem parts_expand (a : S) :
    evenPart (sqExpand a) = a ∧ oddPart (sqExpand a) = 0 := by
  simpa using coordinates a 0

/-- The constant series has only an even section. -/
@[simp] private theorem parts_one : evenPart (1 : S) = 1 ∧ oddPart (1 : S) = 0 := by
  simpa using coordinates 1 0

/-- The variable is the expansion of one shifted to odd indices. -/
@[simp] private theorem parts_X : evenPart (X : S) = 0 ∧ oddPart (X : S) = 1 := by
  simpa using coordinates 0 1

private noncomputable def geom : S := mk fun _ => 1

/-- Every coefficient of the geometric series is one. -/
@[simp] private theorem coeff_geom (n : ℕ) : coeff n geom = 1 := by simp [geom]
/-- Both parity sections of the all-ones geometric series are itself. -/
@[simp] private theorem parts_geom : evenPart geom = geom ∧ oddPart geom = geom := by
  constructor <;> ext n <;> simp only [coeff_even, coeff_odd, coeff_geom]

/-- Shifting the geometric series removes its constant term. -/
private theorem geom_shift : X * geom = geom - 1 := by
  ext n
  cases n <;> simp [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_zero_X_mul,
    PowerSeries.coeff_succ_X_mul]

/-- Multiply the equation by the geometric series to divide by 1 − X. -/
private theorem unshift {f r : S} (h : (1 - X) * f = r) : f = r * geom := by
  linear_combination geom * h + f * geom_shift

/-- Extract the two parity equations for the operator g ↦ (1+X)g+g(X²). -/
private theorem parity_equations {g f : S} (h : g + X * g + sqExpand g = f) :
    (1 - X) * evenPart g + g = evenPart f - X * oddPart f ∧
    oddPart g + evenPart g = oddPart f := by
  have he := congrArg evenPart h
  have ho := congrArg oddPart h
  simp at he ho
  exact ⟨by linear_combination he - X * ho, ho⟩

/-- The linear layer has complementary parity parts. -/
private theorem first_layer {u : S} (hu : u + X * u + sqExpand u = X) :
    oddPart u = 1 - evenPart u ∧
    evenPart (evenPart u) = geom - 1 - evenPart u ∧ oddPart (evenPart u) = geom := by
  have hchar : CharP S 3 := inferInstance
  let a := evenPart u
  obtain ⟨he, ho⟩ := parity_equations hu
  change (1 - X) * a + u = _ at he
  change oddPart u + a = _ at ho
  rw [parts_X.1, parts_X.2, mul_one, zero_sub] at he
  rw [parts_X.2] at ho
  have hUo : oddPart u = 1 - a := eq_sub_of_add_eq ho
  have hU : u = (1 - X) * sqExpand a + X := by
    conv_lhs => rw [split u]
    change sqExpand a + X * sqExpand (oddPart u) = _
    rw [hUo, map_sub, map_one]
    ring
  have heq : (1 - X) * (a + sqExpand a) = X := by
    linear_combination (norm := (ring_nf; reduce_mod_char!)) he - hU
  have hA : a + sqExpand a = geom - 1 := (unshift heq).trans geom_shift
  have hae := congrArg evenPart hA
  have hao := congrArg oddPart hA
  simp at hae hao
  exact ⟨hUo, eq_sub_of_add_eq hae, hao⟩

private noncomputable def quadEven (a h : S) : S := a^2 + (1 - h^2)*a + 1 + h + h^3
private noncomputable def quadOdd (a h : S) : S := (a + 1)*(h - h^2) + h^3

/-- The quadratic layer provides the two substitutions needed for the cubic layer. -/
private theorem second_layer {u v : S} (hu : u + X * u + sqExpand u = X)
    (hv : v + X * v + sqExpand v = u ^ 2) :
    oddPart v = -evenPart v - evenPart u + evenPart u ^ 2 ∧
    evenPart (evenPart v) = quadEven (evenPart u) geom - evenPart v ∧
    oddPart (evenPart v) = quadOdd (evenPart u) geom := by
  have hchar : CharP S 3 := inferInstance
  let a := evenPart u
  let b := evenPart v
  let h := geom
  have hh : X * h = h - 1 := geom_shift
  obtain ⟨hUo, hAe, hAo⟩ := first_layer hu
  change oddPart u = 1 - a at hUo
  change evenPart a = h - 1 - a at hAe
  change oddPart a = h at hAo
  obtain ⟨he, ho⟩ := parity_equations hv
  rw [even_sq, odd_sq, hUo] at he
  rw [odd_sq, hUo] at ho
  change (1 - X) * b + v = a ^ 2 + X * ((1 - a)^2) - X * (2 * (a * (1-a))) at he
  change oddPart v + b = 2 * (a * (1-a)) at ho
  have hC : oddPart v = -b - a + a ^ 2 := by
    linear_combination (norm := (ring_nf; reduce_mod_char!)) ho
  have hV : (1 - X) * b + v = a ^ 2 + X * (1 - a) := by
    linear_combination (norm := (ring_nf; reduce_mod_char!)) he
  have hKe := congrArg evenPart hV
  have hKo := congrArg oddPart hV
  simp [hAe, hAo] at hKe hKo
  change _ + b = _ at hKe
  rw [hC] at hKo
  have hB : (1 - X) * (evenPart b + b) =
      (h - 1 - a)^2 + X*h^2 - X*h +
        X*(2*((h-1-a)*h)+1-(h-1-a)) + X*(a-a^2) := by
    linear_combination hKe + X * hKo
  have hBe : evenPart b = quadEven a h - b := by
    have hB' := unshift hB
    change _ = _ * h at hB'
    unfold quadEven
    linear_combination (norm := (ring_nf; reduce_mod_char!))
      hB' - (a^2 - a*h + a + h + 1) * hh
  have hBo : oddPart b = quadOdd a h := by
    simp only [quadEven, quadOdd] at hBe ⊢
    linear_combination (norm := (ring_nf; reduce_mod_char!)) hKo + hBe
  exact ⟨hC, hBe, hBo⟩

private noncomputable def cubicEven (a b h : S) : S :=
  a^3 + a^2*h^3 - a^2 - a*b - a*h^3 - a*h^2 - a - b*h^2 + b - h^5 + h^3 - h^2 + 1

private noncomputable def cubicSum (a b : S) : S := -(a + 1)*b + a^2 - a^3

private noncomputable def cubicInputOdd (a b h : S) : S :=
  -(h - 1 - a) * quadOdd a h - (h + 1) * (quadEven a h - b) +
    (h - 1 - a) - (h - 1 - a)^3

/-- Decimate the cubic layer twice to obtain its initial values and recurrence. -/
private theorem third_layer {u v w : S}
    (hu : u + X * u + sqExpand u = X) (hv : v + X * v + sqExpand v = u^2)
    (hw : w + X * w + sqExpand w = -(u*v)) :
    oddPart (evenPart (evenPart w)) = -geom ∧
    evenPart (evenPart (evenPart w)) - evenPart w = -(evenPart u)^3 - geom + 1 := by
  have hchar : CharP S 3 := inferInstance
  let a := evenPart u
  let b := evenPart v
  let d := evenPart w
  let h := geom
  have hh : X * h = h - 1 := geom_shift
  obtain ⟨hUo, hAe, hAo⟩ := first_layer hu
  obtain ⟨hC, hBe, hBo⟩ := second_layer hu hv
  change oddPart u = 1 - a at hUo
  change evenPart a = h - 1 - a at hAe
  change oddPart a = h at hAo
  change oddPart v = -b - a + a^2 at hC
  change evenPart b = quadEven a h - b at hBe
  change oddPart b = quadOdd a h at hBo
  obtain ⟨he, ho⟩ := parity_equations hw
  simp only [map_neg, part_mul, hUo, hC] at he ho
  change (1 - X) * d + w = -(a*b + X*((1-a)*(-b-a+a^2))) -
    X * -(a*(-b-a+a^2) + (1-a)*b) at he
  change oddPart w + d = -(a*(-b-a+a^2) + (1-a)*b) at ho
  have hE : oddPart w + d = cubicSum a b := by
    unfold cubicSum
    linear_combination (norm := (ring_nf; reduce_mod_char!)) ho
  have hW : (1 - X) * d + w = -(a + X)*b + X*(a - a^3) := by
    linear_combination (norm := (ring_nf; reduce_mod_char!)) he
  have hJe := congrArg evenPart hW
  have hJo := congrArg oddPart hW
  simp only [map_add, map_sub, map_neg, part_mul, part_cube, parts_X,
    parts_one, zero_mul, one_mul, zero_sub, zero_add, add_zero, sub_zero,
    hAe, hAo, hBe, hBo] at hJe hJo
  change _ + d = _ at hJe
  have hJor : oddPart d - evenPart d + oddPart w = cubicInputOdd a b h := by
    unfold cubicInputOdd
    linear_combination hJo
  have hSum : (1-X) * (evenPart d + d) =
      -(h-1-a)*(quadEven a h-b) - X*((h+1)*quadOdd a h) + X*(h-X*h^3) +
        X*cubicInputOdd a b h - X*cubicSum a b := by
    linear_combination hJe + X*hJor - X*hE
  have hSum' := unshift hSum
  change _ = _ * h at hSum'
  have hDe : evenPart d + d = cubicEven a b h := by
    simp only [cubicEven, cubicInputOdd, cubicSum, quadEven, quadOdd] at hSum' ⊢
    linear_combination (norm := (ring_nf; reduce_mod_char!)) hSum' -
      (a^3 + a^2*h^2 - a^2 - a*b - a*h^3 - a*h^2 - a - b*h + b +
        h^3*X + h^3 - h^2 + 1) * hh
  have hDo : oddPart d = cubicEven a b h - cubicSum a b + cubicInputOdd a b h := by
    linear_combination hJor + hDe - hE
  have heh : evenPart h = h := parts_geom.1
  have hoh : oddPart h = h := parts_geom.2
  have hRe : evenPart (cubicEven a b h) = cubicEven a b h - a^3 - h + 1 := by
    unfold cubicEven
    rw [show h^5 = h^3*h^2 by ring]
    simp only [map_add, map_sub, part_mul, part_cube, even_sq, parts_one,
      odd_sq, hAe, hAo, hBe, hBo, heh, hoh]
    unfold quadEven quadOdd
    linear_combination (norm := (ring_nf; reduce_mod_char!))
      (-a^2*h + a*h^3*X + a*h^3 + a*h^2 - a*h + b*h + h^3 + h^2) * hh
  have hRo : oddPart (cubicEven a b h) = cubicEven a b h - cubicSum a b +
      cubicInputOdd a b h - h := by
    unfold cubicEven
    rw [show h^5 = h^3*h^2 by ring]
    simp only [part_cube, even_sq, parts_one, map_add, map_sub, part_mul,
      odd_sq, hAe, hAo, hBe, hBo, heh, hoh]
    unfold cubicSum cubicInputOdd quadEven quadOdd
    linear_combination (norm := (ring_nf; reduce_mod_char!))
      (a^2*h^2 - a*h^3 - a*h^2 - h^4 + h^3 - h^2) * hh
  have hDe' := congrArg evenPart hDe
  have hDo' := congrArg oddPart hDe
  rw [map_add, hRe] at hDe'
  rw [map_add, hRo] at hDo'
  exact ⟨by linear_combination hDo' - hDo, by linear_combination hDe' - hDe⟩

/-- The cubic coefficient on the even indices reads the odd binary valuation. -/
private theorem even_cubic_coeff {u v w : S}
    (hu : u + X * u + sqExpand u = X) (hv : v + X * v + sqExpand v = u^2)
    (hw : w + X * w + sqExpand w = -(u*v))
    (m : ℕ) (hm : m ≠ 0) (hv2 : padicValNat 2 m % 2 = 1) :
    coeff (2 * m) w = (padicValNat 2 m + 1 : ℕ) := by
  let a := evenPart u
  let d := evenPart w
  obtain ⟨_, hae, hao⟩ := first_layer hu
  change evenPart a = geom - 1 - a at hae
  change oddPart a = geom at hao
  have haBase : oddPart (evenPart (a^3)) = 0 := by
    simp only [part_cube, hae, map_sub, parts_geom, parts_one, sub_zero, hao,
      sub_self, zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero]
  have haStep : evenPart (evenPart (a^3)) = a^3 := by
    rw [(part_cube _).1, hae, (part_cube _).1, map_sub, map_sub, parts_geom.1, parts_one.1, hae]
    ring
  obtain ⟨hdBase, hdStep⟩ := third_layer hu hv hw
  change oddPart (evenPart d) = -geom at hdBase
  change evenPart (evenPart d) - d = -a^3 - geom + 1 at hdStep
  rw [← coeff_even]
  change coeff m d = _
  suffices h : coeff m (a^3) = 0 ∧ coeff m d = (padicValNat 2 m + 1 : ℕ) by exact h.2
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hmDiv : 2 ∣ m := by
      by_contra h
      rw [padicValNat.eq_zero_of_not_dvd h] at hv2
      omega
    obtain ⟨n, rfl⟩ := hmDiv
    have hn : n ≠ 0 := by omega
    by_cases hnDiv : 2 ∣ n
    · obtain ⟨j, rfl⟩ := hnDiv
      have hj : j ≠ 0 := by omega
      have hval : padicValNat 2 (2*(2*j)) = padicValNat 2 j + 2 := by
        rw [v_double _ (by omega), v_double _ (by omega)]
      have hij := ih j (by omega) hj (by omega)
      have ha' := congrArg (coeff j) haStep
      have hd' := congrArg (coeff j) hdStep
      simp only [coeff_even, map_add, map_sub, map_neg, coeff_geom,
        PowerSeries.coeff_one, hj, if_false] at ha' hd'
      constructor
      · exact ha'.trans hij.1
      · rw [hij.1, hij.2] at hd'
        rw [hval, Nat.cast_add]
        have hf : (2 : F) = -1 := by decide
        push_cast at hd' ⊢
        rw [hf]
        linear_combination hd'
    · have hval : padicValNat 2 (2*n) = 1 := by
        rw [v_double _ (by omega), padicValNat.eq_zero_of_not_dvd hnDiv, zero_add]
      obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := ⟨n / 2, by omega⟩
      have ha' := congrArg (coeff j) haBase
      have hd' := congrArg (coeff j) hdBase
      simp only [coeff_even, coeff_odd, map_neg, map_zero, coeff_geom] at ha' hd'
      rw [hval]
      exact ⟨ha', hd'.trans (by decide)⟩

end MandelbrotCubic

/-- The nonzero cubic coefficient excludes three from the polynomial content. -/
theorem OMA.solution : OMA.R_oeis_a347928_R1.H1 := by
  intro m hm hEven hNotThree
  have hv : padicValNat 2 m % 2 = 1 := by
    obtain ⟨k, hk⟩ := hEven
    omega
  have hCoeff := MandelbrotCubic.even_cubic_coeff
    (u := CubicBridge.layer 1 CubicBridge.rest)
    (v := CubicBridge.layer 2 CubicBridge.rest)
    (w := CubicBridge.layer 3 CubicBridge.rest)
    (by simpa only [CubicBridge.op, add_mul, one_mul] using CubicBridge.degree_one)
    (by simpa only [CubicBridge.op, add_mul, one_mul, pow_two] using CubicBridge.degree_two)
    (by simpa only [CubicBridge.op, add_mul, one_mul] using CubicBridge.degree_three)
    m (by omega) hv
  apply CubicBridge.not_dvd_content_of_cubic (by omega : 2 ≤ 2*m)
  intro hZero
  exact hNotThree ((ZMod.natCast_eq_zero_iff _ 3).mp (hCoeff.symm.trans hZero))
