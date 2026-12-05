import OMAStatements.S_mo_495403

/-!
# Sun's harmonic companion to Ramanujan's level 15 series

The factor `1/(2k+1)` in Sun's sum is the integral of an even power series.
It supplies exactly the second derivative needed to evaluate the harmonic
part by modular inversion at `p₀ = (1+i√15)/4`.
[Original question, identity (2)](https://mathoverflow.net/questions/495403)

## The three inputs

Write `Cₖ = binom(2k,k)³/64ᵏ`. For `y > 1/4` set `z = 2iy`,
`p = 1/4 + iy`, `t = λ(4iy)`, `X = 4t(1-t)`, `U = √X`, and
`A = Σ Cₖ Xᵏ`. The theta quotient in the Lean definitions is
`1-t = θ₄(4iy)⁴/θ₃(4iy)⁴`. Here `0 < t < 1/2`, and `t → 0` at the cusp.

* **H1.** At `v = √15/4`, the Weber class invariant gives
  `U(v) = G₁₅⁻¹² = (7-3√5)/16 = 8/(12+4√5)²`.
  With `a = 6(7√5+5)` and `b = 5√5-1`, Ramanujan's equation (30) is
  `Σ (ak+b) Cₖ X(v)ᵏ = 32/π`.
  [Ramanujan, §13](https://ramanujan.sirinudi.org/Volumes/published/ram06.html),
  [N. Saikia, Theorem 4.1(ix)](https://doi.org/10.1007/s13373-011-0015-2).

* **H2.** Set `F(w) = Σ σ₋₃(n) exp(2πinw)` for `n ≥ 1`,
  `D = (2πi)⁻¹ d/dw` and `L = DF`. In the two normalized harmonic
  averages of Sun and Zhou, let `Q₁` denote the one with
  `H₂ₖ⁽²⁾ - Hₖ⁽²⁾/4` and `Q₂` the one with `Hₖ⁽²⁾`.
  Writing `q = exp(2πiw)` gives `L(w) = Σ qᵐ/[m²(1-qᵐ)²]` for `m ≥ 1`.
  Separating even and odd indices in their (2.30) and (2.31) gives
  `Q₁ = -8L(z+1/2)+2L(2z)` and `Q₂ = 8L(z)-4L(2z)+8L(4z)`.
  Differentiating their (2.50) gives `L(w)+L(w+1/2) = (9/2)L(2w)-L(4w)`.
  Apply this at `z` and at `p`, using `2p = z+1/2` and the real
  Fourier coefficients of `L`. Then
  `Q₂-136Q₁ = 120[9L(z+1/2)-2L(2z)] = 480 Re L(p) = (240/π) Im F'(p)`.
  Its numerator is the required harmonic generating function.
  [Z.-W. Sun and Y. Zhou, §2.2](https://arxiv.org/html/2602.12091v2#S2.SS2).

* **H3.** Clausen's square formula gives `A = θ₃(4iy)⁴`. The derivative
  `λ′ = πi λ(1-λ) θ₃⁴` gives `X′ = -4π(1-2t) A X`, where
  `1-2t = √(1-X)`. To compute the imaginary part of the normalized
  Eisenstein series, start with `E₄(w) = (θ₂⁸+θ₃⁸+θ₄⁸)/2`.
  Two Jacobi duplications give `E₄(w) = l⁴+60l³m+134l²m²+60lm³+m⁴`
  with `l = θ₃(4w)²` and `m = θ₂(4w)²`. At `w=p` the shift by one
  gives `l = θ₄(4iy)²` and `m = i θ₂(4iy)²`. Taking imaginary parts
  gives `Im E₄(p) = 30 U (1-2t) A²`. These identities and the cusp
  limit supply H3.
  [Sun and Zhou, (2.33) and (3.23)](https://arxiv.org/html/2602.12091v2),
  [Jacobi identities and transformations](https://dlmf.nist.gov/20.7).

## From the inputs to the sum

Write `Q = (240/π) Im F′(p)`. H2 identifies the harmonic generating
function with `A Q`. At the singular point `a = 128v√(1-X(v))`.
Differentiating the generating function and using H1 and H3 gives the
weighted harmonic sum `(32/π)(Q-vQ′)`.

For the other term put `J(U) = Σ Cₖ U^(2k+1)/(2k+1)`. Then `J′(U)=A`.
The Fourier expansion of the Eisenstein series gives
`F‴ = -(iπ³/30)(E₄-1)`. H3 therefore gives
`A U′(y) = -(2/π²) Re F‴(p)`. Integration from the cusp gives
`J(U) = -(2/π²) Im F″(p)`. Since `60(7-3√5) = 960 U(v)`,
the total is `(7680/π²) Im K(p₀)`, where `K(w)=F′(w)-wF″(w)`.

To evaluate the period, put `c=iπ³/180` and `G(w)=F(w)-cw³`.
Modularity of `G‴ = -6c E₄` implies that `G(w)-w²G(-1/w)` has third
derivative zero. Inversion applied twice and the translation `F(w+1)=F(w)`
fix two coefficients of that quadratic, giving
`F(w)-w²F(-1/w)=c(w³-5w+1/w)+d(w²-1)` for some constant `d`.
Differentiation eliminates `d` and gives
`K(w)+K(-1/w)=c(-3w²-5-3/w²)`. At `p₀` we have `|p₀|=1`,
`p₀²+p₀⁻²=-7/4` and `K(-conj p₀)=-conj K(p₀)`. Thus
`2i Im K(p₀)=c/4`, which gives Sun's value `16π/3`.

Lean proves the implication from H1–H3, including the Fourier expansion for
the third derivative, the inversion up to its irrelevant quadratic coefficient,
the cusp limit of the second derivative, and convergence of the original sum.
-/

namespace OMA.R_mo_495403_R1

open Complex Real Filter
open scoped Topology ComplexConjugate

/-- The level 15 singular value and Ramanujan's unweighted series
(1914, §13, equation (30)). The variable is one quarter
of the imaginary part of the argument of the modular lambda function. -/
def H1 : Prop :=
  let X := fun y : ℝ =>
    let τ : ℂ := 4 * y * I
    let b := ((jacobiTheta (τ + 1)).re / (jacobiTheta τ).re) ^ 4
    4 * b * (1 - b)
  let C := fun k : ℕ => ((2*k).choose k : ℝ) ^ 3 / 64 ^ k
  let v := Real.sqrt 15 / 4
  let a := 6 * (7 * Real.sqrt 5 + 5)
  let b := 5 * Real.sqrt 5 - 1
  X v = (8 / (12 + 4 * Real.sqrt 5) ^ 2) ^ 2 ∧
    HasSum (fun k : ℕ => (a * k + b) * (C k * X v ^ k)) (32 / π)

/-- The harmonic generating function on the imaginary axis. This is the
linear combination of Sun and Zhou (2.30) and (2.31) obtained by separating
the even and odd indices twice in their Lambert series. -/
def H2 : Prop :=
  let h := fun n : ℕ => ∑ j ∈ Finset.Icc 1 n, 1 / (j : ℝ)^2
  let C := fun k : ℕ => ((2*k).choose k : ℝ) ^ 3 / 64 ^ k
  let F := fun z : ℂ => ∑' n : ℕ, ((∑ d ∈ n.divisors, 1 / (d : ℝ)^3 : ℝ) : ℂ) *
    Complex.exp (2 * π * I * z) ^ n
  ∀ y : ℝ, 1/4 < y →
    let τ : ℂ := 4 * y * I
    let b := ((jacobiTheta (τ + 1)).re / (jacobiTheta τ).re) ^ 4
    let X := 4 * b * (1 - b)
    (∑' k : ℕ, (C k * (35 * h k - 136 * h (2*k))) * X ^ k) =
      (∑' k : ℕ, C k * X ^ k) * (240 / π) * (deriv F (1/4 + y * I)).im

/-- The derivative of the elliptic parameter and the imaginary part of the
weight-four Eisenstein series on the line of real part 1/4. These theta
identities follow from Clausen's square formula and Jacobi duplication. -/
def H3 : Prop :=
  let X := fun y : ℝ =>
    let τ : ℂ := 4 * y * I
    let b := ((jacobiTheta (τ + 1)).re / (jacobiTheta τ).re) ^ 4
    4 * b * (1 - b)
  let U := fun y => Real.sqrt (X y)
  let C := fun k : ℕ => ((2*k).choose k : ℝ) ^ 3 / 64 ^ k
  (∀ (y : ℝ) (hy : 1/4 < y),
    let p : UpperHalfPlane := ⟨1/4 + (y : ℂ) * I, by norm_num [mul_im]; linarith⟩
    let A := ∑' k : ℕ, C k * X y ^ k
    let s := Real.sqrt (1 - X y)
    0 < X y ∧ X y < 1 ∧ HasDerivAt X (-(4 * π * s * A * X y)) y ∧
      (ModularForm.E₄ p).im = 30 * U y * s * A ^ 2) ∧
    Tendsto U atTop (𝓝 0)

section

private lemma divisor_bound (n : ℕ) :
    |∑ d ∈ n.divisors, 1 / (d : ℝ) ^ 3| ≤ (n : ℝ) := by
  rw [abs_of_nonneg (Finset.sum_nonneg fun d _ => by positivity)]
  calc
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      have h : (1 : ℝ) ≤ d := by
        exact_mod_cast Nat.pos_of_mem_divisors hd
      exact div_le_self (by norm_num) (one_le_pow₀ h)
    _ ≤ (n : ℝ) := by simpa using (show (n.divisors.card : ℝ) ≤ n by exact_mod_cast n.card_divisors_le_self)

private lemma fourier_regular (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ n)
    (F : ℂ → ℂ) (hF : ∀ z, F z = ∑' n : ℕ, (b n : ℂ) * (Complex.exp (2 * π * I * z)) ^ n) :
    DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧ ∀ z, F (-conj z) = conj (F z) := by
  constructor
  · intro z hz
    let U := {w : ℂ | z.im / 2 < w.im}
    have hU : IsOpen U := isOpen_lt continuous_const continuous_im
    have hzU : z ∈ U := by change z.im / 2 < z.im; change 0 < z.im at hz; linarith
    let r : ℝ := Real.exp (-π * z.im)
    have hr : ‖r‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hz
    have hs : Summable fun n : ℕ => (n : ℝ) * r ^ n := by
      simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 hr)
    have ha : ∀ n w, w ∈ U → ‖(b n : ℂ) * (Complex.exp (2 * π * I * w)) ^ n‖ ≤
        (n : ℝ) * r ^ n := by
      intro n w hw
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      apply mul_le_mul (hb _) _ (by positivity) (by positivity)
      apply pow_le_pow_left₀ (Real.exp_pos _).le
      apply Real.exp_le_exp.mpr
      change z.im / 2 < w.im at hw
      simp [mul_re, mul_im]
      nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hw)]
    have hreg := Complex.differentiableOn_tsum_of_summable_norm hs
      (F := fun n w => (b n : ℂ) * (Complex.exp (2 * π * I * w)) ^ n)
      (fun n => by fun_prop) hU ha
    rw [show F = _ from funext hF]
    exact (hreg.differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt
  · intro z
    rw [hF, hF, Complex.conj_tsum]
    apply tsum_congr
    intro n
    simp only [map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
      map_ofNat, mul_neg, neg_mul]

/-- A twice differentiated Fourier series still has zero constant at the
cusp. This also follows by differentiating its power series in the nome. -/
private lemma fourier_cusp (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ (n : ℝ))
    (F : ℂ → ℂ) (hF : ∀ z, F z = ∑' n : ℕ, (b n : ℂ) * Complex.exp (2 * π * I * z) ^ n) :
    Tendsto (fun y : ℝ => (deriv (deriv F) (1 / 4 + y * I)).im) atTop (𝓝 0) := by
  let a : ℂ := 2 * π * I
  let q := fun z : ℂ => Complex.exp (a * z)
  let p := fun y : ℝ => (1/4 : ℂ) + y * I
  let g := fun z : ℂ => ∑' n : ℕ, (b n : ℂ) * z ^ n
  let V := {z : ℂ | ‖z‖ < 1/2}
  have hV : IsOpen V := isOpen_lt continuous_norm continuous_const
  have h0 : (0 : ℂ) ∈ V := by norm_num [V]
  have hm : Summable fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1/2 : ℝ)) (by norm_num)
  have hg : DifferentiableOn ℂ g V := by
    apply Complex.differentiableOn_tsum_of_summable_norm hm (fun n => by fun_prop) hV
    intro n z hz
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact mul_le_mul (hb n) (pow_le_pow_left₀ (norm_nonneg _) hz.le _) (by positivity) (by positivity)
  have hg' := hg.deriv hV
  have hg'' := hg'.deriv hV
  have hq (z : ℂ) : HasDerivAt q (q z * a) z := by
    simpa [q] using! ((hasDerivAt_id z).const_mul a).cexp
  have h₁ (z : ℂ) (hz : q z ∈ V) : deriv F z = deriv g (q z) * (q z * a) := by
    rw [show F = g ∘ q from funext hF]
    exact ((hg.differentiableAt (hV.mem_nhds hz)).hasDerivAt.comp z (hq z)).deriv
  have h₂ (z : ℂ) (hz : q z ∈ V) : deriv (deriv F) z =
      deriv (deriv g) (q z) * (q z * a) * (q z * a) + deriv g (q z) * (q z * a * a) := by
    have he : deriv F =ᶠ[𝓝 z] (fun t => deriv g (q t) * (q t * a)) :=
      (show ∀ᶠ t in 𝓝 z, q t ∈ V from (hq z).continuousAt (hV.mem_nhds hz)).mono fun t ht => h₁ t ht
    rw [he.deriv_eq]
    exact ((((hg'.differentiableAt (hV.mem_nhds hz)).hasDerivAt.comp z (hq z)).mul
      ((hq z).mul_const a)).deriv)
  have ht : Tendsto (fun y : ℝ => q (p y)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht' : Tendsto (fun y : ℝ => -(2 * π) * y) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (by linarith [Real.pi_pos])).mpr tendsto_id
    have he (y : ℝ) : ‖q (p y)‖ = Real.exp (-(2 * π) * y) := by
      simp [q, p, a, Complex.norm_exp, mul_re, mul_im]
    simp_rw [he]
    exact Real.tendsto_exp_atBot.comp ht' 
  have h₁t := (hg'.differentiableAt (hV.mem_nhds h0)).continuousAt.tendsto.comp ht
  have h₂t := (hg''.differentiableAt (hV.mem_nhds h0)).continuousAt.tendsto.comp ht
  have hqa := ht.mul_const a
  have htotal := (((h₂t.mul hqa).mul hqa).add (h₁t.mul (hqa.mul_const a)))
  have hlim : Tendsto (fun y : ℝ => deriv (deriv F) (p y)) atTop (𝓝 0) := by
    apply (show Tendsto (fun y : ℝ =>
        deriv (deriv g) (q (p y)) * (q (p y) * a) * (q (p y) * a) +
        deriv g (q (p y)) * (q (p y) * a * a)) atTop (𝓝 0) by
      simpa [Function.comp_def] using htotal).congr'
    exact (show ∀ᶠ y : ℝ in atTop, q (p y) ∈ V from ht (hV.mem_nhds h0)).mono fun t ht' => (h₂ (p t) ht').symm
  simpa [p, Function.comp_def] using (Complex.continuous_im.tendsto 0).comp hlim

/-- Differentiate a Fourier series with polynomially bounded coefficients
inside the upper half-plane. -/
private lemma fourier_moment (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ (n : ℝ)) (j : ℕ)
    (z : ℂ) (hz : 0 < z.im) :
    let a : ℂ := 2 * π * I
    let M := fun (j : ℕ) (z : ℂ) => ∑' n : ℕ, (b n : ℂ) * (n : ℂ)^j * Complex.exp (a*z)^n
    HasDerivAt (M j) (a * M (j+1) z) z := by
  let a : ℂ := 2 * π * I
  let g := fun (n : ℕ) (w : ℂ) => (b n : ℂ) * (n : ℂ)^j * Complex.exp (a*w)^n
  let r : ℝ := Real.exp (-π * z.im)
  let U := {w : ℂ | z.im/2 < w.im}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_im
  have hzU : z ∈ U := by change z.im/2 < z.im; linarith
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hz
  have hm := summable_pow_mul_geometric_of_norm_lt_one (j+1) hr
  have hg (n : ℕ) : DifferentiableOn ℂ (g n) U := by dsimp [g]; fun_prop
  have hbnd (n : ℕ) (w : ℂ) (hw : w ∈ U) : ‖g n w‖ ≤ (n : ℝ)^(j+1) * r^n := by
    simp only [g, norm_mul, norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
    rw [pow_succ']
    apply mul_le_mul (mul_le_mul_of_nonneg_right (hb n) (by positivity)) _ (by positivity) (by positivity)
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    change z.im/2 < w.im at hw
    simp [a, mul_re, mul_im]
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hw)]
  have hd := (Complex.differentiableOn_tsum_of_summable_norm hm hg hU hbnd).differentiableAt
    (hU.mem_nhds hzU)
  have hs := Complex.hasSum_deriv_of_summable_norm hm hg hU hbnd hzU
  have term (n : ℕ) : deriv (g n) z =
      a * ((b n : ℂ) * (n : ℂ)^(j+1) * Complex.exp (a*z)^n) := by
    have he (w : ℂ) : Complex.exp (a*w)^n = Complex.exp ((a*n)*w) := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have hdexp : deriv (fun w : ℂ => Complex.exp ((a*n)*w)) z =
        Complex.exp ((a*n)*z) * (a*n) := by
      simpa using! (((hasDerivAt_id z).const_mul (a*n)).cexp).deriv
    simp only [g, he, deriv_const_mul_field, hdexp, pow_succ]
    ring
  simp_rw [term] at hs
  simpa [a, tsum_mul_left, ← hs.tsum_eq] using! hd.hasDerivAt

private lemma fourier_third (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ (n : ℝ))
    (F : ℂ → ℂ) (hF : ∀ z, F z = ∑' n : ℕ, (b n : ℂ) * Complex.exp (2 * π * I * z)^n)
    (z : ℂ) (hz : 0 < z.im) :
    deriv (deriv (deriv F)) z = (2 * π * I)^3 *
      ∑' n : ℕ, (b n : ℂ) * (n : ℂ)^3 * Complex.exp (2 * π * I * z)^n := by
  let a : ℂ := 2 * π * I
  let M := fun (j : ℕ) (w : ℂ) => ∑' n : ℕ, (b n : ℂ) * (n : ℂ)^j * Complex.exp (a*w)^n
  have hm (j : ℕ) (w : ℂ) (hw : 0 < w.im) : HasDerivAt (M j) (a * M (j+1) w) w :=
    fourier_moment b hb j w hw
  have nearby (w : ℂ) (hw : 0 < w.im) : ∀ᶠ t : ℂ in 𝓝 w, 0 < t.im :=
    (isOpen_lt continuous_const continuous_im).mem_nhds hw
  have he : F = M 0 := by funext w; simp [M, a, hF]
  have h₁ (w : ℂ) (hw : 0 < w.im) : deriv F w = a * M 1 w := he ▸ (hm 0 w hw).deriv
  have h₂ (w : ℂ) (hw : 0 < w.im) : deriv (deriv F) w = a^2 * M 2 w := by
    have heq := (nearby w hw).mono fun t ht => h₁ t ht
    rw [show deriv (deriv F) w = deriv (fun t => a * M 1 t) w from Filter.EventuallyEq.deriv_eq heq,
      deriv_const_mul_field, (hm 1 w hw).deriv]; ring
  have heq := (nearby z hz).mono fun t ht => h₂ t ht
  rw [show deriv (deriv (deriv F)) z = deriv (fun t => a^2 * M 2 t) z from Filter.EventuallyEq.deriv_eq heq,
    deriv_const_mul_field, (hm 2 z hz).deriv]
  change a^2 * (a * M 3 z) = a^3 * M 3 z
  ring

private lemma sigma_three (n : ℕ) :
    ((∑ d ∈ n.divisors, 1 / (d : ℝ)^3 : ℝ) : ℂ) * (n : ℂ)^3 =
      (ArithmeticFunction.sigma 3 n : ℕ) := by
  rw [ArithmeticFunction.sigma_eq_sum_div]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have he : ((n/d : ℕ) : ℂ) * d = n := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  have hd₀ : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  field_simp [hd₀]
  linear_combination (norm := ring) -((n : ℂ)^2 + (n : ℂ)*((n/d : ℕ) : ℂ)*d +
    (((n/d : ℕ) : ℂ)*d)^2) * he

private lemma fourier_E₄ (F : ℂ → ℂ)
    (hb : ∀ n : ℕ, |∑ d ∈ n.divisors, 1 / (d : ℝ)^3| ≤ (n : ℝ))
    (hF : ∀ z, F z = ∑' n : ℕ, ((∑ d ∈ n.divisors, 1/(d : ℝ)^3 : ℝ) : ℂ) *
      Complex.exp (2*π*I*z)^n) (z : UpperHalfPlane) :
    deriv (deriv (deriv F)) (z : ℂ) =
      -(I * (π : ℂ)^3 / 30) * (ModularForm.E₄ z - 1) := by
  rw [fourier_third _ hb F hF z z.im_pos]
  simp_rw [sigma_three]
  have hs := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) ⟨2, rfl⟩ z
  change ModularForm.E₄ z = _ at hs
  rw [show bernoulli 4 = -1/30 from by decide +kernel] at hs
  norm_num at hs
  have hq := EisensteinSeries.summable_sigma_mul_cexp_pow (k := 4) (by norm_num) z
  rw [← tsum_zero_pnat_eq_tsum_nat hq]
  rw [hs]
  norm_num [Complex.I_sq, ← pow_mul]
  ring_nf
  simp [mul_comm]


/-- The third derivative of z² G(-1/z) is z⁻⁴ G'''(-1/z).
Consequently the period of a triple primitive of a weight-four modular
form is a quadratic polynomial. -/
private lemma quadratic_period (g g₁ g₂ g₃ : ℂ → ℂ)
    (hg : ∀ z : ℂ, 0 < z.im → HasDerivAt g (g₁ z) z)
    (hg₁ : ∀ z : ℂ, 0 < z.im → HasDerivAt g₁ (g₂ z) z)
    (hg₂ : ∀ z : ℂ, 0 < z.im → HasDerivAt g₂ (g₃ z) z)
    (hS : ∀ z : ℂ, 0 < z.im → g₃ (-z⁻¹) = z^4 * g₃ z) :
    ∃ A B C : ℂ, ∀ z : ℂ, 0 < z.im →
      g z - z^2 * g (-z⁻¹) = A * z^2 + B*z + C := by
  let s := fun z : ℂ => -z⁻¹
  let P := fun z : ℂ => g z - z^2 * g (s z)
  let P₁ := fun z : ℂ => g₁ z - 2*z*g (s z) - g₁ (s z)
  let P₂ := fun z : ℂ => g₂ z - 2*g (s z) - (2*z⁻¹)*g₁ (s z) - z⁻¹^2*g₂ (s z)
  have nz (z : ℂ) (hz : 0 < z.im) : z ≠ 0 := by rintro rfl; simp at hz
  have hs (z : ℂ) (hz : 0 < z.im) : 0 < (s z).im := by
    simp only [s, neg_im, inv_im, neg_div, neg_neg]
    exact div_pos hz (normSq_pos.mpr (nz z hz))
  have hsd (z : ℂ) (hz : 0 < z.im) : HasDerivAt s (z⁻¹ ^ 2) z := by
    simpa only [s, neg_neg, inv_pow] using! (hasDerivAt_inv (nz z hz)).fun_neg
  have d₀ (z : ℂ) (hz : 0 < z.im) : HasDerivAt P (P₁ z) z := by
    have he := (hg z hz).sub (((hasDerivAt_id z).pow 2).mul ((hg _ (hs z hz)).comp z (hsd z hz)))
    convert! he using 1
    dsimp [P₁]; field_simp [nz z hz]; ring
  have d₁ (z : ℂ) (hz : 0 < z.im) : HasDerivAt P₁ (P₂ z) z := by
    have he := ((hg₁ z hz).sub (((hasDerivAt_id z).const_mul 2).mul
      ((hg _ (hs z hz)).comp z (hsd z hz)))).sub ((hg₁ _ (hs z hz)).comp z (hsd z hz))
    convert! he using 1
    dsimp [P₂]; field_simp [nz z hz]; ring
  have d₂ (z : ℂ) (hz : 0 < z.im) : HasDerivAt P₂ 0 z := by
    have he := (((hg₂ z hz).sub (((hg _ (hs z hz)).comp z (hsd z hz)).const_mul 2)).sub
      (((hasDerivAt_inv (nz z hz)).const_mul 2).mul ((hg₁ _ (hs z hz)).comp z (hsd z hz)))).sub
      (((hasDerivAt_inv (nz z hz)).pow 2).mul ((hg₂ _ (hs z hz)).comp z (hsd z hz)))
    convert! he using 1
    dsimp [s]
    rw [hS z hz]
    field_simp [nz z hz]
    ring
  have konst (f : ℂ → ℂ) (h : ∀ z : ℂ, 0 < z.im → HasDerivAt f 0 z) :
      ∃ k, ∀ z : ℂ, 0 < z.im → f z = k :=
    (isOpen_lt continuous_const continuous_im).exists_is_const_of_deriv_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected
      (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (h z hz).deriv)
  obtain ⟨k, hk⟩ := konst P₂ d₂
  obtain ⟨b, hb⟩ := konst (fun z => P₁ z - k*z) (by
    intro z hz
    simpa [hk z hz] using! (d₁ z hz).sub ((hasDerivAt_id z).const_mul k))
  obtain ⟨c, hc⟩ := konst (fun z => P z - k/2*z^2 - b*z) (by
    intro z hz
    have he := ((d₀ z hz).sub (((hasDerivAt_id z).pow 2).const_mul (k/2))).sub
      ((hasDerivAt_id z).const_mul b)
    convert! he using 1
    dsimp; linear_combination -(hb z hz))
  refine ⟨k/2, b, c, fun z hz => ?_⟩
  change P z = _
  linear_combination hc z hz


/-- Translation and inversion fix the linear part of the Eisenstein
period polynomial. The remaining multiple of z²-1 can be arbitrary. -/
private lemma period_relations (F : ℂ → ℂ) (c A B C : ℂ)
    (hT : ∀ z, F (z+1) = F z)
    (hpoly : ∀ z : ℂ, 0 < z.im →
      F z - z^2 * F (-z⁻¹) = c * (z^3 + z⁻¹) + A*z^2 + B*z + C) :
    ∀ z : ℂ, 0 < z.im →
      F z - z^2 * F (-z⁻¹) = c * (z^3 - 5*z + z⁻¹) + A * (z^2-1) := by
  let P := fun z : ℂ => c * (z^3 + z⁻¹) + A*z^2 + B*z + C
  have nz (z : ℂ) (hz : 0 < z.im) : z ≠ 0 := by rintro rfl; simp at hz
  have up (z : ℂ) (hz : 0 < z.im) : 0 < (-z⁻¹).im := by
    rw [neg_im, inv_im, neg_div, neg_neg]
    exact div_pos hz (normSq_pos.mpr (nz z hz))
  have even_term (z : ℂ) (hz : 0 < z.im) : (A+C)*(z^2+1) = 0 := by
    calc
      _ = P z + z^2 * P (-z⁻¹) := by dsimp [P]; field_simp [nz z hz]; ring
      _ = 0 := by
        rw [show P z = _ from (hpoly z hz).symm,
          show P (-z⁻¹) = _ from (hpoly _ (up z hz)).symm]
        simp only [inv_neg, inv_inv, neg_neg, neg_sq]
        field_simp [nz z hz]; ring
  have hC : C = -A := by
    have he := even_term (2*I) (by norm_num [mul_im])
    have hn : (2*I)^2 + 1 ≠ 0 := by norm_num [mul_pow]
    linear_combination (mul_eq_zero.mp he).resolve_right hn
  have odd_term (z : ℂ) (hz : 0 < z.im) : (5*c+B)*(z^2+z+1) = 0 := by
    have hz' : 0 < (z+1).im := by simpa using hz
    let w := z / (z+1)
    have hw : w = -(z+1)⁻¹ + 1 := by dsimp [w]; field_simp [nz _ hz']; ring
    have hw' : 0 < w.im := by rw [hw]; simpa using up _ hz'
    have hwinv : -w⁻¹ + 1 = -z⁻¹ := by dsimp [w]; field_simp [nz _ hz, nz _ hz']; ring
    have hf₁ : F w = F (-(z+1)⁻¹) := by rw [hw, hT]
    have hf₂ : F (-w⁻¹) = F (-z⁻¹) := by rw [← hwinv, hT]
    calc
      _ = P (z+1) + (z+1)^2 * P w - P z := by
        dsimp [P, w]; rw [hC]; field_simp [nz _ hz, nz _ hz']; ring
      _ = 0 := by
        rw [show P (z+1) = _ from (hpoly _ hz').symm,
          show P w = _ from (hpoly _ hw').symm,
          show P z = _ from (hpoly _ hz).symm, hf₁, hf₂, hT]
        dsimp [w]; field_simp [nz _ hz']; ring
  have hB : B = -5*c := by
    have he := odd_term I (by simp)
    have hn : Complex.I ^ 2 + I + 1 ≠ 0 := by rw [I_sq]; simp [add_comm, add_left_comm]
    linear_combination (mul_eq_zero.mp he).resolve_right hn
  intro z hz
  rw [hpoly z hz, hB, hC]
  ring

open ModularForm CongruenceSubgroup UpperHalfPlane ModularGroup in
open scoped MatrixGroups in
private lemma weight_four_S (z : UpperHalfPlane) :
    E₄ (S • z) = (z : ℂ)^4 * E₄ z := by
  have : SlashInvariantFormClass (ModularForm 𝒮ℒ 4) Γ(1) (4 : ℤ) := Gamma_one_coe_eq_SL ▸ inferInstance
  simpa [denom_S] using SlashInvariantForm.slash_action_eqn_SL'' E₄ (mem_Gamma_one S) z

private lemma eisenstein_inversion (F : ℂ → ℂ)
    (hd : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hb : ∀ n : ℕ, |∑ d ∈ n.divisors, 1 / (d : ℝ)^3| ≤ (n : ℝ))
    (hF : ∀ z, F z = ∑' n : ℕ, ((∑ d ∈ n.divisors, 1/(d : ℝ)^3 : ℝ) : ℂ) *
      Complex.exp (2*π*I*z)^n) :
    ∃ d : ℂ, ∀ z : ℂ, 0 < z.im →
      F z - z^2 * F (-z⁻¹) = (I * (π : ℂ)^3 / 180) *
        (z^3 - 5*z + z⁻¹) + d * (z^2-1) := by
  let c := I * (π : ℂ)^3 / 180
  let G := fun z => F z - c*z^3
  let G₁ := fun z => deriv F z - 3*c*z^2
  let G₂ := fun z => deriv (deriv F) z - 6*c*z
  let G₃ := fun z => deriv (deriv (deriv F)) z - 6*c
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hg (z : ℂ) (hz : 0 < z.im) : HasDerivAt G (G₁ z) z := by
    have he := (hd.differentiableAt (hU.mem_nhds hz)).hasDerivAt.sub
      (((hasDerivAt_id z).pow 3).const_mul c)
    convert! he using 1; dsimp [G₁]; ring
  have hg₁ (z : ℂ) (hz : 0 < z.im) : HasDerivAt G₁ (G₂ z) z := by
    have he := ((hd.deriv hU).differentiableAt (hU.mem_nhds hz)).hasDerivAt.sub
      (((hasDerivAt_id z).pow 2).const_mul (3*c))
    convert! he using 1; dsimp [G₂]; ring
  have hg₂ (z : ℂ) (hz : 0 < z.im) : HasDerivAt G₂ (G₃ z) z := by
    have he := (((hd.deriv hU).deriv hU).differentiableAt (hU.mem_nhds hz)).hasDerivAt.sub
      ((hasDerivAt_id z).const_mul (6*c))
    convert! he using 1; dsimp [G₃]; ring
  have hG (w : UpperHalfPlane) : G₃ (w : ℂ) = -(6*c) * ModularForm.E₄ w := by
    dsimp [G₃, c]
    rw [fourier_E₄ F hb hF w]
    ring
  have hS (z : ℂ) (hz : 0 < z.im) : G₃ (-z⁻¹) = z^4 * G₃ z := by
    let w : UpperHalfPlane := ⟨z, hz⟩
    have hs : ((ModularGroup.S • w : UpperHalfPlane) : ℂ) = -z⁻¹ := by
      rw [UpperHalfPlane.modular_S_smul]
      exact inv_neg
    rw [← hs, hG, weight_four_S, show G₃ z = _ from hG w]
    ring
  obtain ⟨A, B, C, hpoly⟩ := quadratic_period G G₁ G₂ G₃ hg hg₁ hg₂ hS
  have hT (z : ℂ) : F (z+1) = F z := by
    rw [hF, hF]
    simp [mul_add, Complex.exp_add, Complex.exp_two_pi_mul_I]
  refine ⟨A, period_relations F c A B C hT ?_⟩
  intro z hz
  have he := hpoly z hz
  dsimp only [G] at he
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  field_simp [hn] at he ⊢
  linear_combination he

/-- Differentiate the weight minus two transformation twice. The operator
  f' - z f'' removes the undifferentiated reflected function. -/
private lemma reflect_derivatives (F : ℂ → ℂ) (c d : ℂ)
    (hF : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z)
    (hF' : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ (deriv F) z)
    (h : ∀ z : ℂ, 0 < z.im →
      F z - z ^ 2 * F (-z⁻¹) =
        c * (z ^ 3 - 5 * z + z⁻¹) + d * (z ^ 2 - 1))
    (z : ℂ) (hz : 0 < z.im) :
    (deriv F z - z * deriv (deriv F) z) +
      (deriv F (-z⁻¹) - (-z⁻¹) * deriv (deriv F) (-z⁻¹)) =
      c * (-3 * z ^ 2 - 5 - 3 * (z⁻¹) ^ 2) := by
  have nonzero (w : ℂ) (hw : 0 < w.im) : w ≠ 0 := by
    rintro rfl
    simp at hw
  have up (w : ℂ) (hw : 0 < w.im) : 0 < (-w⁻¹).im := by
    rw [neg_im, inv_im, neg_div, neg_neg]
    exact div_pos hw (normSq_pos.mpr (nonzero w hw))
  have nearby (w : ℂ) (hw : 0 < w.im) : ∀ᶠ t : ℂ in 𝓝 w, 0 < t.im :=
    (isOpen_lt continuous_const continuous_im).mem_nhds hw
  have inversion (w : ℂ) (hw : 0 < w.im) :
      HasDerivAt (fun t : ℂ => -t⁻¹) (w⁻¹ ^ 2) w := by
    simpa only [neg_neg, inv_pow] using! (hasDerivAt_inv (nonzero w hw)).fun_neg
  have first (w : ℂ) (hw : 0 < w.im) :
      deriv F w - 2 * w * F (-w⁻¹) - deriv F (-w⁻¹) =
        c * (3 * w ^ 2 - 5 - w⁻¹ ^ 2) + 2 * d * w := by
    have hL := (hF w hw).hasDerivAt.sub (((hasDerivAt_id w).pow 2).mul
      (((hF _ (up w hw)).hasDerivAt).comp w (inversion w hw)))
    have hR := ((((hasDerivAt_id w).pow 3).sub ((hasDerivAt_id w).const_mul 5)).add
      ((hasDerivAt_id w).inv (nonzero w hw))).const_mul c
    have hR' := hR.add ((((hasDerivAt_id w).pow 2).sub_const 1).const_mul d)
    have heq : (fun t : ℂ => F t - t ^ 2 * F (-t⁻¹)) =ᶠ[𝓝 w]
        (fun t => c * (t ^ 3 - 5 * t + t⁻¹) + d * (t ^ 2 - 1)) :=
      (nearby w hw).mono fun t ht => h t ht
    have he := hL.unique (hR'.congr_of_eventuallyEq heq)
    dsimp at he
    field_simp [nonzero w hw] at he ⊢
    linear_combination he
  have hL := ((hF' z hz).hasDerivAt.sub (((hasDerivAt_id z).const_mul 2).mul
    ((hF _ (up z hz)).hasDerivAt.comp z (inversion z hz)))).sub
    ((hF' _ (up z hz)).hasDerivAt.comp z (inversion z hz))
  have hR := (((((hasDerivAt_id z).pow 2).const_mul 3).sub_const 5).sub
    (((hasDerivAt_id z).inv (nonzero z hz)).pow 2)).const_mul c
  have hR' := hR.add ((hasDerivAt_id z).const_mul (2 * d))
  have heq : (fun w : ℂ => deriv F w - 2 * w * F (-w⁻¹) - deriv F (-w⁻¹)) =ᶠ[𝓝 z]
      (fun w => c * (3 * w ^ 2 - 5 - w⁻¹ ^ 2) + 2 * d * w) :=
    (nearby z hz).mono fun w hw => first w hw
  have he := hL.unique (hR'.congr_of_eventuallyEq heq)
  have h₁ := first z hz
  dsimp at he
  field_simp [nonzero z hz] at he h₁ ⊢
  linear_combination h₁ - he

private lemma deriv_neg_conj (F : ℂ → ℂ) (e : ℂ)
    (h : ∀ w, F (-conj w) = e * conj (F w))
    (w : ℂ) : deriv F (-conj w) = -e * conj (deriv F w) := by
  have heq : F = fun z : ℂ => e * (conj ∘ F ∘ conj) (-z) := by
    funext z
    simpa [Function.comp_def] using h (-conj z)
  calc
    deriv F (-conj w) = deriv (fun z : ℂ => e * (conj ∘ F ∘ conj) (-z)) (-conj w) :=
      congrArg (fun f : ℂ → ℂ => deriv f (-conj w)) heq
    _ = -e * conj (deriv F w) := by
      rw [deriv_const_mul_field, deriv_comp_neg, deriv_conj_conj]
      simp [Function.comp_def]

/-- On the unit circle the inversion exchanges a point with its negative
conjugate. The quadratic term in the period polynomial drops out. -/
private lemma cm_period (F : ℂ → ℂ) (d : ℂ)
    (hsym : ∀ w, F (-conj w) = conj (F w))
    (hd : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (h : ∀ z : ℂ, 0 < z.im →
      F z - z ^ 2 * F (-z⁻¹) =
        (I * (π : ℂ) ^ 3 / 180) * (z ^ 3 - 5 * z + z⁻¹) + d * (z ^ 2 - 1))
    (v : ℝ) (hv : 0 < v) (hv2 : v ^ 2 = 15 / 16) :
    let p : ℂ := 1 / 4 + v * I
    (deriv F p - p * deriv (deriv F) p).im = π ^ 3 / 1440 := by
  let p : ℂ := 1 / 4 + v * I
  change (deriv F p - p * deriv (deriv F) p).im = _
  have hpr : p.re = 1 / 4 := by norm_num [p, mul_re]
  have hpi : p.im = v := by norm_num [p, mul_im]
  have hn : normSq p = 1 := by rw [normSq_apply, hpr, hpi]; nlinarith
  have hi : p⁻¹ = conj p := by simp [inv_def, hn]
  have hp : -3 * p ^ 2 - 5 - 3 * (p⁻¹) ^ 2 = (1 / 4 : ℂ) := by
    rw [hi]; apply Complex.ext <;>
      norm_num [pow_two, sub_re, sub_im, mul_re, mul_im, hpr, hpi] <;> nlinarith
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hs₁ (w : ℂ) : deriv F (-conj w) = -conj (deriv F w) := by
    simpa using deriv_neg_conj F 1 (by simpa using hsym) w
  have hs₂ (w : ℂ) : deriv (deriv F) (-conj w) = conj (deriv (deriv F) w) := by
    simpa using deriv_neg_conj (deriv F) (-1) (by simpa using hs₁) w
  have he := reflect_derivatives F _ d (fun z hz => hd.differentiableAt (hU.mem_nhds hz))
    (fun z hz => (hd.deriv hU).differentiableAt (hU.mem_nhds hz)) h p (hpi.symm ▸ hv)
  rw [hp, hi, hs₁, hs₂] at he
  have him := congrArg Complex.im he
  norm_num [sub_im, add_im, mul_im, mul_re, ← Complex.ofReal_pow] at him ⊢
  linarith

/-- Local uniform convergence gives the first moment of a power series
whose coefficients grow at most linearly. -/
private lemma power_moment (c : ℕ → ℝ) (L : ℝ) (hc : ∀ n : ℕ, |c n| ≤ L * (n + 1))
    (s : ℝ) (hs : |s| < 1) :
    let A := fun t : ℝ => ∑' n : ℕ, c n * t ^ n
    HasSum (fun n : ℕ => c n * s ^ n) (A s) ∧ DifferentiableAt ℝ A s ∧
      HasSum (fun n : ℕ => n * (c n * s ^ n)) (s * deriv A s) := by
  let A := fun t : ℝ => ∑' n : ℕ, c n * t ^ n
  let g := fun (n : ℕ) (z : ℂ) => (c n : ℂ) * z ^ n
  let B := fun z : ℂ => ∑' n : ℕ, g n z
  obtain ⟨r, hsr, hr⟩ := exists_between hs
  have hr0 : 0 < r := lt_of_le_of_lt (abs_nonneg _) hsr
  let U := {z : ℂ | ‖z‖ < r}
  have hU : IsOpen U := isOpen_lt continuous_norm continuous_const
  have hsU : (s : ℂ) ∈ U := by simpa [U, Real.norm_eq_abs] using hsr
  have hnorm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hr0] using hr
  have hs₁ : Summable fun n : ℕ => (n : ℝ) * r ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hmajor : Summable fun n : ℕ => L * (n + 1) * r ^ n := by
    apply ((hs₁.add (summable_geometric_of_norm_lt_one hnorm)).mul_left L).congr
    intro n; ring
  have hb (n : ℕ) (z : ℂ) (hz : z ∈ U) : ‖g n z‖ ≤ L * (n + 1) * r ^ n := by
    simp only [g, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hc _) (pow_le_pow_left₀ (norm_nonneg _) hz.le _) (by positivity)
      ((abs_nonneg _).trans (hc n))
  have hg (n : ℕ) : DifferentiableOn ℂ (g n) U := by dsimp [g]; fun_prop
  have hB := (Complex.differentiableOn_tsum_of_summable_norm hmajor hg hU hb).differentiableAt
    (hU.mem_nhds hsU)
  have hB' : HasSum (fun n : ℕ => deriv (g n) (s : ℂ)) (deriv B (s : ℂ)) :=
    Complex.hasSum_deriv_of_summable_norm hmajor hg hU hb hsU
  have hreal (t : ℝ) : B t = (A t : ℂ) := by
    simp [B, A, g, Complex.ofReal_tsum]
  have hA : HasDerivAt A (deriv B (s : ℂ)).re s := by
    convert! hB.hasDerivAt.real_of_complex using 1
    funext t
    change A t = (B t).re
    rw [hreal, Complex.ofReal_re]
  have hsum : Summable fun n : ℕ => c n * s ^ n := by
    apply Summable.of_norm_bounded hmajor
    intro n
    simpa only [g, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.norm_real] using hb n s hsU
  refine ⟨hsum.hasSum, hA.differentiableAt, ?_⟩
  rw [hA.deriv]
  have ht := Complex.hasSum_re (hB'.mul_left (s : ℂ))
  convert! ht using 1
  · ext n
    rw [show deriv (g n) (s : ℂ) = c n * (n * (s : ℂ) ^ (n-1)) by
      simp [g]]
    cases n <;> simp [Complex.mul_re, pow_succ, ← Complex.ofReal_pow]
    ring
  · simp [Complex.mul_re]

private lemma vertical_derivative (f : ℂ → ℂ) (v : ℝ)
    (hf : DifferentiableAt ℂ f (1 / 4 + v * I)) :
    HasDerivAt (fun t : ℝ => (f (1 / 4 + t * I)).im)
      (deriv f (1 / 4 + v * I)).re v := by
  have hp : HasDerivAt (fun t : ℂ => 1 / 4 + t * I) I (v : ℂ) := by
    simpa using! (((hasDerivAt_id (v : ℂ)).mul_const I).const_add (1 / 4))
  have h := ((hf.hasDerivAt.comp (v : ℂ) hp).const_mul (-I)).real_of_complex
  simpa [Function.comp_def, Complex.mul_re, Complex.mul_im] using h

private lemma normalized_binom_bound (n : ℕ) :
    |(((2*n).choose n : ℝ) ^ 3 / 64 ^ n)| ≤ 1 := by
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity), one_mul]
  have hc : ((2*n).choose n : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast (show (2*n).choose n ≤ 4 ^ n from Nat.centralBinom_le_four_pow n)
  calc
    _ ≤ ((4 : ℝ) ^ n) ^ 3 := pow_le_pow_left₀ (by positivity) hc 3
    _ = 64 ^ n := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num

private lemma harmonic_bound (n : ℕ) :
    |35 * OMA.S_mo_495403.H2 n - 136 * OMA.S_mo_495403.H2 (2*n)| ≤
      307 * ((n : ℝ) + 1) := by
  have h (k : ℕ) : 0 ≤ OMA.S_mo_495403.H2 k ∧ OMA.S_mo_495403.H2 k ≤ k := by
    unfold OMA.S_mo_495403.H2
    refine ⟨Finset.sum_nonneg fun j _ => by positivity, ?_⟩
    calc
      _ ≤ ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have h1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        exact div_le_self (by norm_num) (one_le_pow₀ h1)
      _ = k := by simp
  have h₂ := h (2*n)
  push_cast at h₂
  rw [abs_le]
  constructor <;> linarith [(h n).1, (h n).2, h₂.1, h₂.2]

/-- Integrate the weight-four identity along the imaginary axis. Dividing
the kth coefficient by 2k+1 is the primitive of the even power series. -/
private lemma reciprocal_sum (C : ℕ → ℝ) (hC : ∀ n, |C n| ≤ 1) (X : ℝ → ℝ) (F : ℂ → ℂ)
    (hd : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (base : ∀ y : ℝ, 1/4 < y → 0 < X y ∧ X y < 1 ∧
      DifferentiableAt ℝ (fun t => Real.sqrt (X t)) y ∧
      (∑' k : ℕ, C k * X y ^ k) * deriv (fun t => Real.sqrt (X t)) y =
        -(2/π^2) * (deriv (deriv (deriv F)) (1/4 + y * I)).re)
    (hzero : Tendsto (fun y => Real.sqrt (X y)) atTop (𝓝 0))
    (hcusp : Tendsto (fun y : ℝ => (deriv (deriv F) (1/4 + y * I)).im) atTop (𝓝 0))
    (v : ℝ) (hv : 1/4 < v) :
    HasSum (fun n : ℕ => Real.sqrt (X v) * (C n / (2*n+1) * X v ^ n))
      (-(2 / π^2) * (deriv (deriv F) (1/4 + v * I)).im) := by
  let U := fun y => Real.sqrt (X y)
  let d := fun n : ℕ => C n / (2*n+1)
  let G := fun s : ℝ => ∑' n : ℕ, d n * s ^ n
  let A := fun s : ℝ => ∑' n : ℕ, C n * s ^ n
  let W := fun y : ℝ => U y * G (U y ^ 2) + (2/π^2) * (deriv (deriv F) (1/4 + y * I)).im
  have hcb (n : ℕ) : |C n| ≤ 1 * ((n : ℝ) + 1) := by linarith [hC n, Nat.cast_nonneg (α := ℝ) n]
  have hdb (n : ℕ) : |d n| ≤ 1 * ((n : ℝ) + 1) := by
    rw [show |d n| = |C n| / (2*n+1) by simp [d, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2*n+1 by positivity)]]
    exact (div_le_self (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans (hcb n)
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hF₂ := (hd.deriv hU).deriv hU
  have hder (y : ℝ) (hy : 1/4 < y) : HasDerivAt W 0 y := by
    obtain ⟨hpos, hlt, hud, he⟩ := base y hy
    have hx : U y ^ 2 = X y := Real.sq_sqrt hpos.le
    have hr : |X y| < 1 := by simpa [abs_of_pos hpos]
    obtain ⟨hG, hg, hM⟩ := power_moment d 1 hdb (X y) hr
    have hA := (power_moment C 1 hcb (X y) hr).1
    have ha : G (X y) + 2 * (X y * deriv G (X y)) = A (X y) := by
      apply (hG.add (hM.mul_left 2)).unique
      apply hA.congr_fun
      intro n
      dsimp [d]
      field_simp
      ring
    have hgg : HasDerivAt (fun t => G (U t ^ 2))
        (deriv G (X y) * (2 * U y * deriv U y)) y := by
      have hdG : HasDerivAt G (deriv G (X y)) (U y ^ 2) := hx.symm ▸ hg.hasDerivAt
      convert! hdG.comp y (hud.hasDerivAt.pow 2) using 1
      simp [U]
    have hpy : 0 < ((1/4 : ℂ) + y * I).im := by norm_num [mul_im]; linarith
    have hf := vertical_derivative (deriv (deriv F)) y (hF₂.differentiableAt (hU.mem_nhds hpy))
    have hh := (hud.hasDerivAt.mul hgg).add (hf.const_mul (2/π^2))
    change HasDerivAt W _ y at hh
    convert! hh using 1
    change 0 = deriv U y * G (U y ^ 2) + U y * (deriv G (X y) * (2 * U y * deriv U y)) + _
    rw [hx]
    change A (X y) * deriv U y = _ at he
    linear_combination -(deriv U y) * ha - he + (2 * deriv G (X y) * deriv U y) * (hx.symm)
  obtain ⟨K, hK⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun y hy => (hder y hy).differentiableAt.differentiableWithinAt)
    (fun _ hy => (hder _ hy).deriv)
  have hG₀ := (power_moment d 1 hdb 0 (by norm_num)).2.1.continuousAt
  have hU₂ : Tendsto (fun y => U y ^ 2) atTop (𝓝 0) := by simpa [U] using hzero.pow 2
  have hW : Tendsto W atTop (𝓝 0) := by
    simpa [W, U, Function.comp_def] using
      (hzero.mul (hG₀.tendsto.comp hU₂)).add (hcusp.const_mul (2/π^2))
  have hK₀ : K = 0 := tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hW
    ((eventually_gt_atTop (1/4 : ℝ)).mono fun y hy => (hK y hy).symm)
  have hw := (hK v hv).trans hK₀
  obtain ⟨hp, hlt, _, _⟩ := base v hv
  have hr : |X v| < 1 := by rwa [abs_of_pos hp]
  have hsum := ((power_moment d 1 hdb (X v) hr).1).mul_left (U v)
  change W v = 0 at hw
  dsimp only [W] at hw
  rw [show U v ^ 2 = X v from Real.sq_sqrt hp.le] at hw
  convert! hsum using 1
  change _ = U v * G (X v)
  linarith

/-- Differentiate the harmonic generating function, then eliminate the
unweighted moment with Ramanujan's series. -/
private lemma harmonic_sum (C H : ℕ → ℝ) (X : ℝ → ℝ) (F : ℂ → ℂ) (v a b : ℝ)
    (hC : ∀ n, |C n| ≤ 1) (hH : ∀ n : ℕ, |H n| ≤ 307 * ((n : ℝ) + 1))
    (hc₀ : C 0 = 1) (hcpos : ∀ n, 0 ≤ C n) (hv : 1/4 < v)
    (hx : 0 < X v) (hx₁ : X v < 1)
    (hd : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hX : HasDerivAt X (-(π * a * (∑' k : ℕ, C k * X v ^ k) * X v) / (32*v)) v)
    (hprior : HasSum (fun k : ℕ => (a*k+b) * (C k * X v ^ k)) (32/π))
    (hid : ∀ y : ℝ, 1/4 < y →
      (∑' k : ℕ, (C k * H k) * X y ^ k) =
        (∑' k : ℕ, C k * X y ^ k) * (240/π) * (deriv F (1/4 + y * I)).im) :
    HasSum (fun k : ℕ => (a*k+b) * ((C k * H k) * X v ^ k))
      ((7680/π^2) * ((deriv F (1/4 + v * I)).im - v * (deriv (deriv F) (1/4 + v * I)).re)) := by
  let A := fun s : ℝ => ∑' k : ℕ, C k * s ^ k
  let B := fun s : ℝ => ∑' k : ℕ, (C k * H k) * s ^ k
  let Q := fun y : ℝ => (240/π) * (deriv F (1/4 + y * I)).im
  let q' := (240/π) * (deriv (deriv F) (1/4 + v * I)).re
  let x := X v
  have hcb (n : ℕ) : |C n| ≤ 1 * ((n : ℝ) + 1) := by linarith [hC n, Nat.cast_nonneg (α := ℝ) n]
  have hdb (n : ℕ) : |C n * H n| ≤ 307 * ((n : ℝ) + 1) := by
    calc
      _ = |C n| * |H n| := abs_mul _ _
      _ ≤ 1 * |H n| := mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _)
      _ ≤ _ := by simpa using hH n
  have hr : |x| < 1 := by simpa [x, abs_of_pos hx]
  obtain ⟨hsA, hdA, hmA⟩ := power_moment C 1 hcb x hr
  obtain ⟨hsB, hdB, hmB⟩ := power_moment (fun k => C k * H k) 307 hdb x hr
  have hApos : 0 < A x := by
    apply hsA.summable.tsum_pos (fun n => mul_nonneg (hcpos n) (pow_nonneg hx.le _)) 0
    simp [hc₀]
  have prior : a * (x * deriv A x) + b * A x = 32 / π := by
    apply ((hmA.mul_left a).add (hsA.mul_left b)).unique
    apply hprior.congr_fun
    intro n
    ring
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hpy : 0 < ((1/4 : ℂ) + v * I).im := by norm_num [mul_im]; linarith
  have hQ : HasDerivAt Q q' v :=
    (vertical_derivative (deriv F) v ((hd.deriv hU).differentiableAt (hU.mem_nhds hpy))).const_mul _
  have heq : (fun y => B (X y)) =ᶠ[𝓝 v] (fun y => A (X y) * Q y) :=
    (lt_mem_nhds hv).mono fun y hy => by simpa [B, A, Q, mul_assoc] using hid y hy
  have hval : B x = A x * Q v := heq.eq_of_nhds
  have hc := (hdB.hasDerivAt.comp v hX).unique
    (((hdA.hasDerivAt.comp v hX).mul hQ).congr_of_eventuallyEq heq)
  change deriv B x * (-(π * a * A x * x) / (32*v)) =
    (deriv A x * (-(π * a * A x * x) / (32*v))) * Q v + A x * q' at hc
  have hv₀ : v ≠ 0 := by linarith
  field_simp [hv₀] at hc
  have hrel : π * a * (x * deriv B x) - π * a * (x * deriv A x) * Q v + 32*v*q' = 0 := by
    linear_combination -hc
  have hvalue : a * (x * deriv B x) + b * B x = (32/π)*Q v - (32*v/π)*q' := by
    rw [hval]
    field_simp [Real.pi_ne_zero] at prior ⊢
    linear_combination hrel + (Q v) * prior
  have hsum := (hmB.mul_left a).add (hsB.mul_left b)
  have hfinish : (32/π)*Q v - (32*v/π)*q' =
      (7680/π^2) * ((deriv F (1/4 + v * I)).im - v * (deriv (deriv F) (1/4 + v * I)).re) := by
    dsimp [Q, q']
    ring
  rw [← hfinish, ← hvalue]
  apply hsum.congr_fun
  intro k
  ring

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_495403.main := by
  intro h₁ h₂ h₃
  let X := fun y : ℝ =>
    let τ : ℂ := 4 * y * I
    let b := ((jacobiTheta (τ + 1)).re / (jacobiTheta τ).re) ^ 4
    4 * b * (1 - b)
  let C := fun k : ℕ => ((2*k).choose k : ℝ) ^ 3 / 64 ^ k
  let H := fun k : ℕ => 35 * OMA.S_mo_495403.H2 k - 136 * OMA.S_mo_495403.H2 (2*k)
  let f := fun n : ℕ => ∑ d ∈ n.divisors, 1 / (d : ℝ)^3
  let F := fun z : ℂ => ∑' n : ℕ, (f n : ℂ) * Complex.exp (2 * π * I * z) ^ n
  let v := Real.sqrt 15 / 4
  let p : ℂ := 1/4 + v * I
  let a := 6 * (7 * Real.sqrt 5 + 5)
  let b := 5 * Real.sqrt 5 - 1
  let D := 12 + 4 * Real.sqrt 5
  have hv₂ : v ^ 2 = 15/16 := by dsimp [v]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hvpos : 0 < v := by dsimp [v]; positivity
  have hv : 1/4 < v := by nlinarith
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨hspecial, hsum⟩ := h₁
  obtain ⟨htheta, hlim⟩ := h₃
  have ⟨hhol, hconj⟩ := fourier_regular f divisor_bound F (fun _ => rfl)
  obtain ⟨d, hreflect⟩ := eisenstein_inversion F hhol divisor_bound (fun _ => rfl)
  have hcusp := fourier_cusp f divisor_bound F (fun _ => rfl)
  have hcm := cm_period F d hconj hhol hreflect v hvpos hv₂
  change (deriv F p - p * deriv (deriv F) p).im = π^3 / 1440 at hcm
  have hx := (htheta v hv).1
  have hx₁ := (htheta v hv).2.1
  change X v = (8 / D ^ 2) ^ 2 at hspecial
  have hu : Real.sqrt (X v) = 8 / D^2 := by rw [hspecial, Real.sqrt_sq (by positivity)]
  have hcoef : 60 * (7 - 3 * Real.sqrt 5) = 960 * Real.sqrt (X v) := by
    rw [hu]
    dsimp [D]
    have hs : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
    have ht : (Real.sqrt 5)^3 = 5 * Real.sqrt 5 := by rw [pow_succ, hs]
    field_simp
    ring_nf
    rw [ht, hs]
    ring
  have hxrad : X v = ((7 - 3 * Real.sqrt 5) / 16)^2 := by
    have hu' : Real.sqrt (X v) = (7 - 3 * Real.sqrt 5) / 16 := by linarith
    rw [← hu', Real.sq_sqrt hx.le]
  have hscale : 128 * v * Real.sqrt (1-X v) = a := by
    have he : (128 * v * Real.sqrt (1-X v))^2 = a^2 := by
      rw [mul_pow, mul_pow, hv₂, Real.sq_sqrt (by linarith), hxrad]
      dsimp [a]
      ring_nf
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
      ring
    rw [← Real.sqrt_sq (show 0 ≤ 128 * v * Real.sqrt (1-X v) by positivity), he,
      Real.sqrt_sq (show 0 ≤ a by dsimp [a]; positivity)]
  have hdiff : HasDerivAt X (-(π * a * (∑' k : ℕ, C k * X v ^ k) * X v) / (32*v)) v := by
    let A := ∑' k : ℕ, C k * X v ^ k
    convert! (htheta v hv).2.2.1 using 1
    change -(π * a * A * X v) / (32*v) = -(4 * π * Real.sqrt (1-X v) * A * X v)
    rw [← hscale]
    field_simp [hvpos.ne']
    ring
  have hh := harmonic_sum C H X F v a b normalized_binom_bound harmonic_bound
    (by norm_num [C]) (fun n => by dsimp [C]; positivity) hv hx hx₁ hhol hdiff hsum h₂
  have hbridge (y : ℝ) (hy : 1/4 < y) :
      0 < X y ∧ X y < 1 ∧ DifferentiableAt ℝ (fun t => Real.sqrt (X t)) y ∧
      (∑' k : ℕ, C k * X y ^ k) * deriv (fun t => Real.sqrt (X t)) y =
        -(2/π^2) * (deriv (deriv (deriv F)) (1/4 + y * I)).re := by
    let w : UpperHalfPlane := ⟨1/4 + (y : ℂ) * I, by norm_num [mul_im]; linarith⟩
    obtain ⟨hpos, hlt, hd, he⟩ := htheta y hy
    let A := ∑' k : ℕ, C k * X y ^ k
    have hud := hd.sqrt hpos.ne'
    refine ⟨hpos, hlt, hud.differentiableAt, ?_⟩
    trans -(π/15) * (ModularForm.E₄ w).im
    · rw [hud.deriv, he]
      change A * (-(4 * π * Real.sqrt (1-X y) * A * X y) / (2 * Real.sqrt (X y))) =
        -(π/15) * (30 * Real.sqrt (X y) * Real.sqrt (1-X y) * A^2)
      have halg (x u t b : ℝ) (hu : u ≠ 0) (heq : u^2=x) :
          b * (-(4*π*t*b*x)/(2*u)) = -(π/15)*(30*u*t*b^2) := by
        rw [← heq]
        field_simp [hu]
        ring
      exact halg _ _ _ _ (Real.sqrt_pos.2 hpos).ne' (Real.sq_sqrt hpos.le)
    change -(π/15) * (ModularForm.E₄ w).im =
      -(2/π^2) * (deriv (deriv (deriv F)) (w : ℂ)).re
    rw [fourier_E₄ F divisor_bound (fun _ => rfl)]
    norm_num [mul_re, mul_im, ← Complex.ofReal_pow]
    field_simp [Real.pi_ne_zero]
    ring
  have hj := reciprocal_sum C normalized_binom_bound X F hhol hbridge hlim hcusp v hv
  have hxval : X v = 64 / D^4 := by rw [hspecial]; ring
  have hc (k : ℕ) : C k * X v ^ k = ((2*k).choose k : ℝ)^3 / D^(4*k) := by
    rw [hxval, div_pow, ← pow_mul]
    dsimp [C]
    field_simp
  have hval : 7680/π^2 * ((deriv F p).im - v*(deriv (deriv F) p).re) +
      960 * (-(2/π^2) * (deriv (deriv F) p).im) = 16/3 * π := by
    have hr : p.re = 1/4 := by norm_num [p, mul_re]
    have hi : p.im = v := by norm_num [p, mul_im]
    rw [sub_im, mul_im, hr, hi] at hcm
    field_simp [Real.pi_ne_zero] at hcm ⊢
    linear_combination 4 * hcm
  rw [← hval]
  apply (hh.add (hj.mul_left 960)).congr_fun
  intro k
  have pterm : (a * k + b) * ((C k * H k) * X v ^ k) +
      960 * (Real.sqrt (X v) * (C k / (2*k+1) * X v ^ k)) =
      ((a*k+b)*H k + 60*(7-3*Real.sqrt 5)/(2*k+1)) * (C k * X v ^ k) := by
    rw [hcoef]
    ring
  rw [pterm, hc]
  dsimp [a, b, D, H]
  ring

end OMA.R_mo_495403_R1
