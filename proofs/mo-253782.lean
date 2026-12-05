import OMAStatements.S_mo_253782

/-!
# A uniform lower bound for signed generalized derangements

Write `K a b k` for the coefficient of `X^k` in `(1-X)^a (1+X)^b`.
The four row polynomials of the signed word count factor into two binary
forms. Their coefficients give the count as a weighted sum of squares
of products of Krawtchouk coefficients.

To bound this sum, form the polynomial with these products as coefficients.
Parseval turns the sum of squares into its mean square on the unit circle.
On the upper semicircle the integrand is a squared coefficient of a rotation
of binary forms. Its uniform mean in the squared cosine of the half-angle
can be computed exactly from elementary beta integrals. The angular measure
dominates this uniform measure, giving the bound `4^N / (2π(N+1))`.

Original problem: https://mathoverflow.net/questions/253782
-/
open Finset MvPolynomial
open OMA.S_mo_253782

namespace SignedRearrangements

private noncomputable def exponent (n : Fin 4 → ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm n

private noncomputable def row (i : Fin 4) : MvPolynomial (Fin 4) ℤ :=
  ∑ j : Fin 4, monomial (Finsupp.single j 1) (if j = i then -1 else 1)

/-- A word contributes one monomial. Its exponent records the four multiplicities. -/
private theorem signedCoeff (n : Fin 4 → ℕ) :
    B n = coeff (exponent n) (∏ p : Fin (n 0 + n 1 + n 2 + n 3), row (box n p)) := by
  classical
  unfold B row
  rw [Fintype.prod_sum, MvPolynomial.coeff_sum]
  apply sum_congr rfl
  intro w _
  rw [← MvPolynomial.monomial_sum_prod, coeff_monomial]
  have counts : (∑ i, Finsupp.single (w i) 1) = exponent n ↔
      ∀ t, (univ.filter fun p => w p = t).card = n t := by
    rw [Finsupp.ext_iff]
    simp [exponent, Finsupp.finsetSum_apply, Finsupp.single_apply]
  simp only [counts]
  split_ifs
  · rw [← Finset.prod_filter]
    simp
  · rfl

private theorem boxProd {M : Type*} [CommMonoid M] (n : Fin 4 → ℕ) (f : Fin 4 → M) :
    (∏ p : Fin (n 0 + n 1 + n 2 + n 3), f (box n p)) =
      f 0 ^ n 0 * f 1 ^ n 1 * f 2 ^ n 2 * f 3 ^ n 3 := by
  have block {m : ℕ} (g : Fin m → Fin 4) (q : Fin 4) (h : ∀ i, g i = q) :
      (∏ i, f (g i)) = f q ^ m := by simp [h]
  rw [Fin.prod_univ_add, Fin.prod_univ_add, Fin.prod_univ_add]
  repeat' apply congrArg₂ (· * ·)
  all_goals
    apply block
    intro i
    simp only [OMA.S_mo_253782.box, Fin.val_castAdd, Fin.val_natAdd]
    split_ifs <;> first | rfl | omega

/-- Coefficient of x^k y^(a+b-k) in (ux+vy)^a (wx+zy)^b. -/
private def entry {R : Type*} [CommRing R] (a b k : ℕ) (u v w z : R) : R :=
  ∑ i ∈ range (a+1), ∑ j ∈ range (b+1), if i+j = k then
    (a.choose i : R) * u^i * v^(a-i) * (b.choose j : R) * w^j * z^(b-j) else 0

private theorem expandEntry {R : Type*} [CommRing R] (a b : ℕ) (u v w z x y : R) :
    (u*x+v*y)^a * (w*x+z*y)^b =
      ∑ k ∈ range (a+b+1), entry a b k u v w z * x^k * y^(a+b-k) := by
  classical
  rw [add_pow, add_pow, Finset.sum_mul_sum]
  unfold entry
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have hr : i+j ∈ range (a+b+1) := by simp_all only [mem_range]; omega
  simp [hr]
  have h : a+b-(i+j) = (a-i)+(b-j) := by simp_all only [mem_range]; omega
  rw [h, pow_add, pow_add]
  ring


private def K (a b k : ℕ) : ℤ := entry a b k (-1) 1 1 1

private theorem mapEntry {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a b k : ℕ) (u v w z : R) :
    f (entry a b k u v w z) = entry a b k (f u) (f v) (f w) (f z) := by
  classical
  simp [entry, apply_ite f]

private theorem expandK {R : Type*} [CommRing R] (a b : ℕ) (x y : R) :
    (y-x)^a * (y+x)^b =
      ∑ k ∈ range (a+b+1), (K a b k : R) * x^k * y^(a+b-k) := by
  have h := expandEntry a b (-1 : R) 1 1 1 x y
  have castK (k : ℕ) : (K a b k : R) = entry a b k (-1) 1 1 1 := by
    simpa [K] using mapEntry (Int.castRingHom R) a b k (-1) 1 1 1
  simpa [castK, sub_eq_add_neg, add_comm] using h

private theorem expandPair (k m : ℕ) (x y : MvPolynomial (Fin 4) ℤ) :
    (x-y)^k * (x+y)^m = ∑ a ∈ range (k+m+1),
      (((-1 : ℤ)^k * K k m a : ℤ) : MvPolynomial (Fin 4) ℤ) * x^a * y^(k+m-a) := by
  have hs : x-y = -(y-x) := by ring
  rw [hs, neg_eq_neg_one_mul, mul_pow, mul_assoc, add_comm x y, expandK, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  push_cast
  ring

private abbrev P := MvPolynomial (Fin 4) ℤ

private theorem rowForms :
    row 0 = - (X 0-X 1) + (X 2+X 3) ∧
    row 1 = (X 0-X 1) + (X 2+X 3) ∧
    row 2 = - (X 2-X 3) + (X 0+X 1) ∧
    row 3 = (X 2-X 3) + (X 0+X 1) := by
  have hx (i : Fin 4) : (monomial (Finsupp.single i 1) (-1) : P) = -X i := by
    simp [MvPolynomial.X]
  have hy (i : Fin 4) : (monomial (Finsupp.single i 1) 1 : P) = X i := rfl
  simp [row, Fin.sum_univ_four, hx, hy]
  exact ⟨by ring, by ring, by ring, by ring⟩

private theorem fourCoeff (n : Fin 4 → ℕ) (i j p q : ℕ) (z : ℤ) :
    coeff (exponent n) ((z : P)*X 0^i*X 1^j*X 2^p*X 3^q) =
      if i = n 0 ∧ j = n 1 ∧ p = n 2 ∧ q = n 3 then z else 0 := by
  classical
  have he : (Finsupp.single (0 : Fin 4) i + Finsupp.single 1 j +
      Finsupp.single 2 p + Finsupp.single 3 q) = exponent n ↔
      i = n 0 ∧ j = n 1 ∧ p = n 2 ∧ q = n 3 := by
    rw [Finsupp.ext_iff]
    simp only [Fin.forall_fin_succ]
    simp [exponent, Finsupp.single_apply]
  rw [show (z : P) = C z by simp]
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul, mul_one, coeff_monomial, he]


private theorem pairCoeff (n : Fin 4 → ℕ) (k m l q : ℕ) :
    coeff (exponent n) (((X 0-X 1)^k*(X 0+X 1)^m)*((X 2-X 3)^l*(X 2+X 3)^q)) =
      if k+m = n 0+n 1 ∧ l+q = n 2+n 3 then
        ((-1:ℤ)^k*K k m (n 0))*((-1:ℤ)^l*K l q (n 2)) else 0 := by
  classical
  rw [expandPair, expandPair, sum_mul_sum, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum]
  have term (i j : ℕ) (z w : ℤ) : coeff (exponent n)
      (((z : P)*X 0^i*X 1^(k+m-i))*((w:P)*X 2^j*X 3^(l+q-j))) =
      if i = n 0 ∧ k+m-i = n 1 ∧ j = n 2 ∧ l+q-j = n 3 then z*w else 0 := by
    rw [← fourCoeff, Int.cast_mul]
    congr 1
    ring
  simp_rw [term]
  by_cases h : k+m = n 0+n 1 ∧ l+q = n 2+n 3
  · rw [if_pos h]
    rw [sum_eq_single_of_mem (n 0) (by simp; omega),
        sum_eq_single_of_mem (n 2) (by simp; omega)]
    · rw [if_pos (by omega)]
    · intro j _ hj
      rw [if_neg (by omega)]
    · intro i _ hi
      apply sum_eq_zero
      intro j _
      rw [if_neg (by omega)]
  · rw [if_neg h]
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    simp only [mem_range] at hi hj
    rw [if_neg (by omega)]


/-- The first two and last two variables have separate degree constraints. Only equal intermediate indices survive. -/
private theorem countSum (N : ℕ) (n : Fin 4 → ℕ)
    (h₁ : n 0 + n 1 = N) (h₂ : n 2 + n 3 = N) :
    B n = ∑ k ∈ range (N+1), K (n 0) (n 1) k * K (n 2) (n 3) k *
      K k (N-k) (n 0) * K k (N-k) (n 2) := by
  classical
  obtain ⟨r0,r1,r2,r3⟩ := rowForms
  rw [signedCoeff, boxProd, r0, r1, r2, r3, mul_assoc (_ * _)]
  let u : P := X 0+X 1
  let v : P := X 2+X 3
  let x : P := X 0-X 1
  let y : P := X 2-X 3
  change coeff _ (((-x+v)^(n 0)*(x+v)^(n 1))*((-y+u)^(n 2)*(y+u)^(n 3))) = _
  rw [show -x+v = v-x by ring, add_comm x v, show -y+u = u-y by ring, add_comm y u,
      expandK, expandK, h₁, h₂, sum_mul_sum, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum]
  apply sum_congr rfl
  intro k hk
  have sumTerm (l : ℕ) :
      coeff (exponent n)
        (((K (n 0) (n 1) k : P)*x^k*v^(N-k))*((K (n 2) (n 3) l : P)*y^l*u^(N-l))) =
        (K (n 0) (n 1) k * K (n 2) (n 3) l) *
        (if k+(N-l) = n 0+n 1 ∧ l+(N-k) = n 2+n 3 then
          ((-1:ℤ)^k*K k (N-l) (n 0))*((-1:ℤ)^l*K l (N-k) (n 2)) else 0) := by
    rw [← pairCoeff]
    have hf : ((K (n 0) (n 1) k : P)*x^k*v^(N-k))*((K (n 2) (n 3) l : P)*y^l*u^(N-l)) =
        C (K (n 0) (n 1) k * K (n 2) (n 3) l) *
        ((x^k*u^(N-l))*(y^l*v^(N-k))) := by
      simp
      ring
    rw [hf, MvPolynomial.coeff_C_mul]
  rw [sum_eq_single_of_mem k hk]
  · rw [sumTerm, if_pos (by simp only [mem_range] at hk; omega)]
    have hs : (-1:ℤ)^k * (-1)^k = 1 := by rw [← mul_pow]; norm_num
    linear_combination (K (n 0) (n 1) k * K (n 2) (n 3) k *
      K k (N-k) (n 0) * K k (N-k) (n 2)) * hs
  · intro j hj hjk
    rw [sumTerm, if_neg (by simp only [mem_range] at hk hj; omega), mul_zero]


/-- The bivariate generating function is symmetric in its two variables. -/
private theorem generatingK (N : ℕ) (x y : P) :
    (1+x+y-x*y)^N = ∑ i ∈ range (N+1), ∑ j ∈ range (N+1),
      ((N.choose i * K i (N-i) j : ℤ) : P)*x^i*y^j := by
  rw [show 1+x+y-x*y = (x*(1-y))+(1+y) by ring, add_pow]
  apply sum_congr rfl
  intro i hi
  rw [mul_pow, show x^i*(1-y)^i*(1+y)^(N-i)*↑(N.choose i) =
      (x^i*((1-y)^i*(1+y)^(N-i)))*↑(N.choose i) by ring, expandK]
  have hn : i+(N-i)=N := by simp only [mem_range] at hi; omega
  rw [hn, mul_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  push_cast
  ring

private theorem duality (N a k : ℕ) (ha : a ≤ N) (hk : k ≤ N) :
    (N.choose a : ℤ) * K a (N-a) k = (N.choose k : ℤ) * K k (N-k) a := by
  classical
  let n : Fin 4 → ℕ := ![a, k, 0, 0]
  have extract (i j : ℕ) (c : ℤ) : coeff (exponent n) ((c:P)*X 0^i*X 1^j) =
      if i = a ∧ j = k then c else 0 := by
    simpa [n] using fourCoeff n i j 0 0 c
  have e : (1+(X 0:P)+X 1-X 0*X 1)^N = (1+X 1+X 0-X 1*X 0)^N := by ring
  rw [generatingK, generatingK] at e
  apply_fun coeff (exponent n) at e
  simp only [MvPolynomial.coeff_sum, extract] at e
  have commute (i j : ℕ) (z : ℤ) : (z:P)*X 1^i*X 0^j = (z:P)*X 0^j*X 1^i := by ring
  simp_rw [commute, extract] at e
  simpa [ite_and, ha, hk, Nat.lt_succ_iff] using e


open Real ComplexConjugate

private noncomputable def phase (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

private theorem phaseNorm (t : ℝ) : Complex.normSq (phase t) = 1 := by
  rw [Complex.normSq_eq_norm_sq]
  simp [phase, Complex.norm_exp]

private theorem orthogonal (i j : ℕ) :
    (∫ t in (0:ℝ)..(2*π), phase t ^ i * conj (phase t ^ j)) =
    if i=j then ((2*π:ℝ):ℂ) else 0 := by
  let z : ℂ := ((i:ℂ)-j)*Complex.I
  have e (t : ℝ) : phase t ^ i * conj (phase t ^ j) = Complex.exp (z*t) := by
    simp only [phase, ← Complex.exp_nat_mul, ← Complex.exp_conj, map_mul, map_natCast,
      Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    congr 1
    dsimp [z]
    ring
  simp_rw [e]
  by_cases h : i=j
  · subst j
    simp [z]
  · rw [if_neg h, integral_exp_mul_complex (c := z) (by simp [z, sub_ne_zero, h])]
    have hz : z*(↑(2*π:ℝ):ℂ) = ((i:ℤ)-j : ℤ) * (2*(π:ℂ)*Complex.I) := by
      dsimp [z]
      push_cast
      ring
    rw [hz, Complex.exp_int_mul_two_pi_mul_I]
    simp

private theorem parseval (s : Finset ℕ) (w : ℕ → ℂ) :
    (∫ t in (0:ℝ)..(2*π), Complex.normSq (∑ i ∈ s, w i * phase t ^ i)) =
      (2*π) * ∑ i ∈ s, Complex.normSq (w i) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  push_cast
  simp_rw [Complex.normSq_eq_conj_mul_self, map_sum, map_mul, sum_mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply Eq.trans _ (Finset.mul_sum ..).symm
    apply sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_finsetSum]
    · have term (j : ℕ) :
        (∫ t in (0:ℝ)..(2*π), conj (w i) * conj (phase t ^ i) * (w j * phase t ^ j)) =
          conj (w i)*w j*(if j=i then ((2*π:ℝ):ℂ) else 0) := by
        rw [← orthogonal, ← intervalIntegral.integral_const_mul]
        congr 1
        funext t
        ring
      simp_rw [term]
      simp [mul_ite, hi, mul_comm, mul_left_comm]
    · intro j _
      apply Continuous.intervalIntegrable
      unfold phase
      fun_prop
  · intro i _
    apply Continuous.intervalIntegrable
    unfold phase
    fun_prop


/-- The beta integral at nonnegative integer exponents, in denominator-free form. -/
private theorem betaMoment (a b : ℕ) :
    (∫ t in (0:ℝ)..1, t^a*(1-t)^b) * ((a+b).choose a) * (a+b+1) = 1 := by
  have hg := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := (a:ℂ)+1) (t := (b:ℂ)+1) (by simp; positivity) (by simp; positivity)
  rw [show (a:ℂ)+1+(b+1)=((a+b+1:ℕ):ℂ)+1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
      Complex.Gamma_nat_eq_factorial, Complex.betaIntegral] at hg
  simp only [add_sub_cancel_right, Complex.cpow_natCast] at hg
  have hc : ((a+b).choose a : ℂ) * (a.factorial:ℂ) * (b.factorial:ℂ) =
      ((a+b).factorial:ℂ) := by
    exact_mod_cast (by simpa using (Nat.choose_mul_factorial_mul_factorial
      (n := a+b) (k := a) (by omega)) : (a+b).choose a * a.factorial * b.factorial = (a+b).factorial)
  apply Complex.ofReal_injective
  push_cast
  rw [← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hg
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a+b)) : ((a+b).factorial:ℂ) ≠ 0)
  push_cast at hg
  linear_combination ((a+b).choose a : ℂ) * (-hg) + hc

private noncomputable def A (t x θ : ℝ) : ℂ :=
  (√t:ℂ) * ((x:ℂ)*phase θ) + (√(1-t):ℂ)

private noncomputable def D (t x θ : ℝ) : ℂ :=
  -(√(1-t):ℂ) * ((x:ℂ)*phase θ) + (√t:ℂ)

private theorem unitaryRow (t x θ : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Complex.normSq (A t x θ) + Complex.normSq (D t x θ) = 1+x^2 := by
  have ht₀ := Real.sq_sqrt ht.1
  have ht₁ := Real.sq_sqrt (sub_nonneg.mpr ht.2)
  have h := phaseNorm θ
  simp only [Complex.normSq_apply] at h
  simp only [A, D, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, zero_mul, add_zero, sub_zero, neg_zero]
  linear_combination (x^2 * (t+(1-t))) * h +
    (1+x^2*((phase θ).re^2+(phase θ).im^2))*ht₀ +
    (1+x^2*((phase θ).re^2+(phase θ).im^2))*ht₁

private theorem phaseMoment (t x : ℝ) (r : ℕ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∫ θ in (0:ℝ)..(2*π), Complex.normSq (A t x θ)^r) =
      (2*π) * ∑ j ∈ range (r+1),
        (r.choose j : ℝ)^2 * (x^2)^j * (t^j*(1-t)^(r-j)) := by
  let w (j : ℕ) : ℂ := ((r.choose j : ℕ):ℂ)*((√t:ℂ)*x)^j*(√(1-t):ℂ)^(r-j)
  have e (θ : ℝ) : (A t x θ)^r = ∑ j ∈ range (r+1), w j*phase θ^j := by
    rw [A, add_pow]
    apply sum_congr rfl
    intro j _
    simp only [w, mul_pow]
    ring
  simp_rw [← map_pow, e, parseval]
  congr 1
  apply sum_congr rfl
  intro j _
  have h1 : Complex.normSq (√t:ℂ) = t := by
    simpa [Complex.normSq_ofReal, sq] using Real.sq_sqrt ht.1
  have h2 : Complex.normSq (√(1-t):ℂ) = 1-t := by
    simpa [Complex.normSq_ofReal, sq] using Real.sq_sqrt (sub_nonneg.mpr ht.2)
  simp [w, map_mul, map_pow, h1, h2, Complex.normSq_natCast, Complex.normSq_ofReal, mul_pow]
  ring


private theorem momentIntegral (x : ℝ) (r : ℕ) :
    (∫ t in (0:ℝ)..1, ∫ θ in (0:ℝ)..(2*π), Complex.normSq (A t x θ)^r) =
      (2*π) * ∫ t in (0:ℝ)..1, ((1+x^2)*t)^r := by
  rw [intervalIntegral.integral_congr (fun t ht => phaseMoment t x r (by simpa using ht)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · congr 1
    simp_rw [mul_pow (1+x^2), intervalIntegral.integral_const_mul]
    rw [integral_pow, add_comm 1 (x^2), add_pow, Finset.sum_mul]
    apply sum_congr rfl
    intro j hj
    have hb := betaMoment j (r-j)
    have hr : j+(r-j)=r := by simp only [mem_range] at hj; omega
    rw [hr, ← Nat.cast_add, hr] at hb
    simp [field]
    linear_combination ((r.choose j:ℝ)*(x^2)^j) * hb
  · intro i _
    apply Continuous.intervalIntegrable
    fun_prop

/-- Averaging over height and phase gives the same polynomial moments as a uniform variable on [0,1+x²]. -/
private theorem momentLaw (x : ℝ) (Q : Polynomial ℝ) :
    (∫ t in (0:ℝ)..1, ∫ θ in (0:ℝ)..(2*π), Q.eval (Complex.normSq (A t x θ))) =
      (2*π) * ∫ t in (0:ℝ)..1, Q.eval ((1+x^2)*t) := by
  have cont (q : Polynomial ℝ) :
      Continuous (fun t : ℝ × ℝ => q.eval (Complex.normSq (A t.1 x t.2))) := by
    unfold A phase
    fun_prop
  have outer (q : Polynomial ℝ) := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) (f := fun t θ => q.eval (Complex.normSq (A t x θ))) (cont q) (0:ℝ) (2*π)
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    have inn (t : ℝ) (q : Polynomial ℝ) :
        IntervalIntegrable (fun θ => q.eval (Complex.normSq (A t x θ))) MeasureTheory.volume 0 (2*π) :=
      ((cont q).comp (continuous_const.prodMk continuous_id)).intervalIntegrable ..
    simp only [Polynomial.eval_add]
    simp_rw [intervalIntegral.integral_add (inn _ p) (inn _ q)]
    rw [intervalIntegral.integral_add ((outer p).intervalIntegrable ..) ((outer q).intervalIntegrable ..),
      hp, hq, intervalIntegral.integral_add, mul_add]
    all_goals apply Continuous.intervalIntegrable; fun_prop
  | monomial r c =>
    simp only [Polynomial.eval_monomial, intervalIntegral.integral_const_mul, momentIntegral]
    ring

private noncomputable def rotation (c d a : ℕ) (t : ℝ) : ℝ :=
  entry c d a (√t) (√(1-t)) (-√(1-t)) (√t)

private theorem continuousRotation (c d a : ℕ) : Continuous (rotation c d a) := by
  unfold rotation entry
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  by_cases h : i+j=a <;> simp only [h, if_true, if_false] <;> fun_prop

private theorem rowAverage (c d : ℕ) (t x : ℝ) :
    (∫ θ in (0:ℝ)..(2*π), Complex.normSq (A t x θ)^c * Complex.normSq (D t x θ)^d) =
      (2*π) * ∑ a ∈ range (c+d+1), rotation c d a t ^2 * (x^2)^a := by
  have hc (a : ℕ) : (rotation c d a t : ℂ) =
      entry c d a (√t:ℂ) (√(1-t):ℂ) (-(√(1-t):ℂ)) (√t:ℂ) := by
    simpa [rotation] using mapEntry Complex.ofRealHom c d a (√t) (√(1-t)) (-√(1-t)) (√t)
  have he (θ : ℝ) : (A t x θ)^c*(D t x θ)^d =
      ∑ a ∈ range (c+d+1), ((rotation c d a t : ℂ)*(x:ℂ)^a)*phase θ^a := by
    simpa [A, D, hc, mul_pow, mul_assoc] using
      expandEntry c d (√t:ℂ) (√(1-t):ℂ) (-(√(1-t):ℂ)) (√t:ℂ) ((x:ℂ)*phase θ) 1
  simp_rw [← map_pow, ← map_mul, he, parseval]
  congr 1
  apply sum_congr rfl
  intro a _
  simp [map_mul, map_pow, Complex.normSq_ofReal, sq]


/-- The uniform squared rotation coefficient is a ratio of binomial coefficients divided by the dimension. -/
private theorem rotationLaw (c d a : ℕ) (ha : a ≤ c+d) :
    (∫ t in (0:ℝ)..1, rotation c d a t ^2) * ((c+d).choose c) * (c+d+1) =
      (c+d).choose a := by
  let v (i : ℕ) := ∫ t in (0:ℝ)..1, rotation c d i t ^2
  let b := ∫ t in (0:ℝ)..1, t^c*(1-t)^d
  have generating (x : ℝ) :
      ∑ i ∈ range (c+d+1), v i * (x^2)^i = b*(1+x^2)^(c+d) := by
    let Q : Polynomial ℝ := Polynomial.X^c*(Polynomial.C (1+x^2)-Polynomial.X)^d
    have h := momentLaw x Q
    have hl (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
        (∫ θ in (0:ℝ)..(2*π), Q.eval (Complex.normSq (A t x θ))) =
          (2*π)*∑ i ∈ range (c+d+1), rotation c d i t ^2*(x^2)^i := by
      rw [← rowAverage]
      apply intervalIntegral.integral_congr
      intro θ _
      have hs := unitaryRow t x θ (by simpa using ht)
      simp [Q, show 1+x^2-Complex.normSq (A t x θ) = Complex.normSq (D t x θ) by linarith]
    have hr (t : ℝ) : Q.eval ((1+x^2)*t) = (1+x^2)^(c+d)*(t^c*(1-t)^d) := by
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_sub, Polynomial.eval_C]
      rw [show 1+x^2-(1+x^2)*t = (1+x^2)*(1-t) by ring, mul_pow, mul_pow, pow_add]
      ring
    simp_rw [hr] at h
    rw [intervalIntegral.integral_congr hl, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum] at h
    · simp_rw [intervalIntegral.integral_mul_const] at h
      exact (mul_left_cancel₀ (by positivity : (2*π:ℝ) ≠ 0) h).trans (mul_comm ..)
    · intro i _
      exact ((continuousRotation c d i).pow 2 |>.mul continuous_const).intervalIntegrable ..
  have poly : (∑ i ∈ range (c+d+1), Polynomial.monomial i (v i)) =
      Polynomial.C b*(1+Polynomial.X)^(c+d) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ici_infinite (0:ℝ)).mono
    intro y hy
    change (∑ i ∈ range (c+d+1), Polynomial.monomial i (v i)).eval y =
        (Polynomial.C b * (1+Polynomial.X)^(c+d)).eval y
    simpa [Polynomial.eval_finsetSum, Real.sq_sqrt hy] using generating (√y)
  apply_fun (fun f : Polynomial ℝ => f.coeff a) at poly
  simp [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Polynomial.coeff_one_add_X_pow, ha] at poly
  change v a * _ * _ = _
  rw [poly]
  have hb := betaMoment c d
  change b * _ * _ = _ at hb
  linear_combination (((c+d).choose a : ℝ)) * hb


private theorem entryCoeff (c d a : ℕ) (ha : a ≤ c+d) (u v w z : ℂ) :
    ((Polynomial.C u*Polynomial.X+Polynomial.C v)^c*
     (Polynomial.C w*Polynomial.X+Polynomial.C z)^d).coeff a = entry c d a u v w z := by
  have h := expandEntry c d (Polynomial.C u) (Polynomial.C v) (Polynomial.C w) (Polynomial.C z)
    Polynomial.X 1
  simp only [mul_one, one_pow] at h
  have hc (j : ℕ) := mapEntry Polynomial.C c d j u v w z
  simp_rw [← hc] at h
  rw [h, Polynomial.finsetSum_coeff]
  simp [ha]

/-- Composition of two binary substitutions, with a phase inserted between them. -/
private theorem phaseCoeff (c d a : ℕ) (ha : a ≤ c+d) (z : ℂ) :
    ∑ k ∈ range (c+d+1), ((K c d k * K k (c+d-k) a : ℤ):ℂ)*z^k =
      entry c d a (1+z) (1-z) (1-z) (1+z) := by
  rw [← entryCoeff _ _ _ ha]
  let X := Polynomial.X (R := ℂ)
  have hf : (Polynomial.C (1+z)*X+Polynomial.C (1-z)) =
      1+X-Polynomial.C z*(1-X) := by simp; ring
  have hg : (Polynomial.C (1-z)*X+Polynomial.C (1+z)) =
      1+X+Polynomial.C z*(1-X) := by simp; ring
  change _ = ((Polynomial.C (1+z)*X+Polynomial.C (1-z))^c*
      (Polynomial.C (1-z)*X+Polynomial.C (1+z))^d).coeff a
  rw [hf, hg, expandK, Polynomial.finsetSum_coeff]
  apply sum_congr rfl
  intro k hk
  have hh : ((K c d k : Polynomial ℂ)*(Polynomial.C z*(1-X))^k*(1+X)^(c+d-k)) =
      Polynomial.C ((K c d k:ℂ)*z^k)*((1-X)^k*(1+X)^(c+d-k)) := by
    simp only [map_mul, map_pow, map_intCast, mul_pow]
    ring
  have hkN : k+(c+d-k)=c+d := by simp only [mem_range] at hk; omega
  have hh' := entryCoeff k (c+d-k) a (by omega) (-1) 1 1 1
  have hc := mapEntry (Int.castRingHom ℂ) k (c+d-k) a (-1) 1 1 1
  rw [hh, Polynomial.coeff_C_mul]
  simp only [Polynomial.C_neg, Polynomial.C_1, neg_one_mul, one_mul] at hh'
  rw [show 1-X = -X+1 by ring, show 1+X=X+1 by ring, hh']
  simp at hc
  rw [← hc]
  push_cast
  unfold K
  ring

private theorem scaleEntry {R : Type*} [CommRing R] (c d a : ℕ) (u v w z r s p q : R) :
    entry c d a (r*u*p) (r*v*q) (s*w*p) (s*z*q) =
    (r^c*s^d*p^a*q^(c+d-a))*entry c d a u v w z := by
  classical
  unfold entry
  simp_rw [mul_sum, mul_ite, mul_zero]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  split_ifs with h
  · have h₁ : i+(c-i)=c := by simp only [mem_range] at hi; omega
    have h₂ : j+(d-j)=d := by simp only [mem_range] at hj; omega
    have h₃ : (c-i)+(d-j)=c+d-a := by omega
    simp only [mul_pow]
    have er : r^c = r^i*r^(c-i) := by rw [← pow_add, h₁]
    have es : s^d = s^j*s^(d-j) := by rw [← pow_add, h₂]
    have ep : p^a = p^i*p^j := by rw [← pow_add, h]
    have eq : q^(c+d-a) = q^(c-i)*q^(d-j) := by rw [← pow_add, h₃]
    rw [er, es, ep, eq]
    ring
  · rfl


private theorem halfAngle (θ : ℝ) :
    1+phase (2*θ) = 2*phase θ*(Real.cos θ:ℂ) ∧
    1-phase (2*θ) = -(2*phase θ)*Complex.I*(Real.sin θ:ℂ) := by
  have h := Real.sin_sq_add_cos_sq θ
  have ex (t : ℝ) : phase t = (Real.cos t:ℂ)+(Real.sin t:ℂ)*Complex.I := by
    simp only [phase, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [ex, ex]
  constructor <;> apply Complex.ext <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_pow, -Complex.ofReal_mul,
      -Complex.ofReal_sub, -Complex.ofReal_add, Real.cos_two_mul, Real.sin_two_mul, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] <;> nlinarith

/-- Row and column phase factors turn the complex substitution into a real rotation. -/
private theorem phaseRotation (c d a : ℕ) (ha : a ≤ c+d) (θ : ℝ)
    (h₀ : 0 ≤ θ) (h₁ : θ ≤ π/2) :
    Complex.normSq (∑ k ∈ range (c+d+1),
      ((K c d k*K k (c+d-k) a : ℤ):ℂ)*phase (2*θ)^k) =
      4^(c+d)*rotation c d a (Real.cos θ ^2)^2 := by
  rw [phaseCoeff _ _ _ ha]
  let u : ℂ := Real.cos θ
  let v : ℂ := Real.sin θ
  let s := 2*phase θ
  let r := -s*Complex.I
  have e := scaleEntry c d a u v (-v) u r s Complex.I 1
  obtain ⟨hplus,hminus⟩ := halfAngle θ
  have e1 : r*u*Complex.I = 1+phase (2*θ) := by rw [hplus]; dsimp [r,s,u]; linear_combination (-2*phase θ*(Real.cos θ:ℂ)) * Complex.I_mul_I
  have e2 : r*v*1 = 1-phase (2*θ) := by rw [hminus]; simp [r,s,v]
  have e3 : s*(-v)*Complex.I = 1-phase (2*θ) := by rw [hminus]; dsimp [s,v]; ring
  have e4 : s*u*1 = 1+phase (2*θ) := by rw [hplus]; simp [s,u]
  rw [e1,e2,e3,e4] at e
  have hcos := Real.cos_nonneg_of_mem_Icc (show θ ∈ Set.Icc (-(π/2)) (π/2) by constructor <;> linarith [Real.pi_pos])
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi h₀ (by linarith [Real.pi_pos])
  have he : entry c d a u v (-v) u = (rotation c d a (Real.cos θ^2):ℂ) := by
    have hh : 1-Real.cos θ^2 = Real.sin θ^2 := by linarith [Real.sin_sq_add_cos_sq θ]
    simp only [rotation, hh, Real.sqrt_sq hcos, Real.sqrt_sq hsin]
    simpa [u,v] using (mapEntry Complex.ofRealHom c d a (Real.cos θ) (Real.sin θ)
      (-Real.sin θ) (Real.cos θ)).symm
  have hs : Complex.normSq s = 4 := by simp [s, map_mul, phaseNorm]; norm_num
  have hr : Complex.normSq r = 4 := by simp [r, map_mul, hs]
  rw [e, he]
  simp [map_mul, map_pow, hr, hs, pow_add, Complex.normSq_ofReal, sq, mul_assoc]

private theorem rotationSub (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0:ℝ)..π, f (Real.cos (t/2)^2)*(Real.cos (t/2)*Real.sin (t/2))) =
      ∫ t in (0:ℝ)..1, f t := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => Real.cos (t/2)^2)
      (-(Real.cos (x/2)*Real.sin (x/2))) x := by
    convert! ((((hasDerivAt_id x).div_const 2).cos).pow 2) using 1
    simp
    ring
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π)
    (fun x _ => hd x) (by fun_prop) hf
  simp only [Function.comp_apply, mul_neg, intervalIntegral.integral_neg,
    zero_div, Real.cos_zero, one_pow, Real.cos_pi_div_two, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at h
  rw [intervalIntegral.integral_symm (a := (0:ℝ)) (b := 1)] at h
  linarith

/-- On the upper semicircle the absolute Jacobian of the squared half-angle cosine is at most one. -/
private theorem lowerMoment (c d a : ℕ) (ha : a ≤ c+d) :
    (4:ℝ)^(c+d)*(∫ t in (0:ℝ)..1, rotation c d a t^2) ≤
      (2*π)*∑ k ∈ range (c+d+1), ((K c d k*K k (c+d-k) a : ℤ):ℝ)^2 := by
  let f (t : ℝ) := rotation c d a t^2
  let w (k : ℕ) := ((K c d k*K k (c+d-k) a : ℤ):ℂ)
  let g (t : ℝ) := Complex.normSq (∑ k ∈ range (c+d+1), w k*phase t^k)
  have hf : Continuous f := (continuousRotation ..).pow 2
  have hg : Continuous g := by unfold g phase; fun_prop
  have h : (∫ t in (0:ℝ)..π, g t) ≤ ∫ t in (0:ℝ)..(2*π), g t := by
    apply intervalIntegral.integral_mono_interval (by rfl) Real.pi_pos.le (by linarith [Real.pi_pos])
    · exact Filter.Eventually.of_forall fun t => Complex.normSq_nonneg _
    · exact hg.intervalIntegrable ..
  calc
    _ = ∫ t in (0:ℝ)..π, (4:ℝ)^(c+d)*(f (Real.cos (t/2)^2)*(Real.cos (t/2)*Real.sin (t/2))) := by
      rw [intervalIntegral.integral_const_mul, rotationSub f hf]
    _ ≤ ∫ t in (0:ℝ)..π, g t := by
      apply intervalIntegral.integral_mono_on Real.pi_pos.le _ (hg.intervalIntegrable ..)
      · intro t ht
        have hh := phaseRotation c d a ha (t/2) (by linarith [ht.1]) (by linarith [ht.2])
        rw [show 2*(t/2)=t by ring] at hh
        change _ ≤ Complex.normSq _
        rw [hh]
        have hcs : Real.cos (t/2)*Real.sin (t/2) ≤ 1 := by
          nlinarith [Real.sin_sq_add_cos_sq (t/2), sq_nonneg (Real.sin (t/2)-Real.cos (t/2))]
        dsimp [f]
        grw [hcs]
        simp
      · apply Continuous.intervalIntegrable
        fun_prop
    _ ≤ _ := h.trans_eq (by
      unfold g
      rw [parseval]
      congr 1
      apply sum_congr rfl
      intro k _
      simp [w, Complex.normSq_intCast, sq]
      ring)


private theorem weightIdentity (N : ℕ) (n : Fin 4 → ℕ)
    (hab : n 0+n 1=N) (hcd : n 2+n 3=N) :
    (B n : ℝ)*N.choose (n 0) =
      (∑ k ∈ range (N+1), ((K (n 2) (n 3) k*K k (N-k) (n 0) : ℤ):ℝ)^2)*N.choose (n 2) := by
  have integralIdentity : B n*N.choose (n 0) =
      (∑ k ∈ range (N+1), (K (n 2) (n 3) k*K k (N-k) (n 0))^2)*N.choose (n 2) := by
    rw [countSum N n hab hcd, sum_mul, sum_mul]
    apply sum_congr rfl
    intro k hk
    have h₁ := duality N (n 0) k (by omega) (by simp only [mem_range] at hk; omega)
    have h₂ := duality N (n 2) k (by omega) (by simp only [mem_range] at hk; omega)
    rw [show N-n 0=n 1 by omega] at h₁
    rw [show N-n 2=n 3 by omega] at h₂
    linear_combination (K (n 2) (n 3) k*K k (N-k) (n 0)*K k (N-k) (n 2)) * h₁ -
      (K (n 2) (n 3) k*K k (N-k) (n 0)^2) * h₂
  exact_mod_cast integralIdentity

theorem signedBound (N : ℕ) (n : Fin 4 → ℕ) (hab : n 0+n 1=N) (hcd : n 2+n 3=N) :
    (4:ℝ)^N ≤ (2*π) * B n * (N+1) := by
  have h := lowerMoment (n 2) (n 3) (n 0) (by omega)
  have v := rotationLaw (n 2) (n 3) (n 0) (by omega)
  rw [hcd] at h v
  have hc : 0 < (N.choose (n 2):ℝ) := by exact_mod_cast Nat.choose_pos (by omega : n 2 ≤ N)
  have ha : 0 < (N.choose (n 0):ℝ) := by exact_mod_cast Nat.choose_pos (by omega : n 0 ≤ N)
  have hs := weightIdentity N n hab hcd
  apply le_of_mul_le_mul_right (a := (N.choose (n 0):ℝ)) _ ha
  have hm := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (N.choose (n 2):ℝ)*((N:ℝ)+1))
  rw [← Nat.cast_add, hcd] at v
  linear_combination hm - (4:ℝ)^N * v - (2*π)*((N:ℝ)+1) * hs

end SignedRearrangements

/-- The signed count is at least 4^N / (2π(N+1)). -/
theorem OMA.solution : type_of% @OMA.S_mo_253782.main := by
  refine ⟨1/(4*Real.pi), by positivity, ?_⟩
  intro N n hN hab hcd
  have h := SignedRearrangements.signedBound N n hab hcd
  have hp := Real.pi_pos
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0:ℝ) < N := by linarith
  have hb : (0:ℝ) ≤ B n := by
    by_contra! hn
    have := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity : 0 < 2*Real.pi) hn)
      (by positivity : (0:ℝ)<N+1)
    linarith [pow_nonneg (by norm_num : (0:ℝ)≤4) N]
  rw [div_le_iff₀ hpos]
  field_simp
  nlinarith [mul_nonneg (mul_nonneg hp.le hb) (sub_nonneg.mpr h₁)]
