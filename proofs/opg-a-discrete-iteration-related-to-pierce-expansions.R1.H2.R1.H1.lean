import OMAReductions.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1_H2_R1

/-!
# Logarithmic bounds for Pierce quotients following polynomials or square roots of quadratics

Let x[j+1] be the remainder of a divided by x[j], and let q[j] be the
quotient. For each fixed positive degree d, a contiguous block of N quotients
that agrees with a real polynomial of degree d satisfies
N ≤ C(d) (log₂(x[0]) + 1), where x[0] is the starting remainder of the block.
This applies across quotient bands.

We take finite differences in q[j] x[j] + x[j+1] = a. Lagrange interpolation
at d+1 earlier indices bounds the higher differences of the increasing
quotients in terms of the current quotient. The differentiated recurrence then
contracts the higher differences of the remainders until integrality makes
them vanish. The leading term in the discrete product rule rules out such a
long polynomial segment in the remainders. The degree-one case gives the affine bound.
The uniform estimate below makes the coefficient explicit as 2048 d²+d+10.
Its proof samples at the d+1 earlier indices u−Mi². Lagrange interpolation
on the negative square grid has total absolute coefficient mass at most 20.
The d² sampling scale is classical in discrete polynomial approximation;
see D. Coppersmith and T. J. Rivlin, SIAM J. Math. Anal. 23 (1992), 970–983,
https://doi.org/10.1137/0523054 . Here the uniform difference estimate feeds
the Pierce division equation and gives the stated cost of each actual piece.

For polynomial remainders, future square-grid samples bound differences in
terms of the current remainder. Differentiating the same division equation
contracts quotient differences; two sequences with sufficiently many
vanishing differences would force an impossible leading term in the product.
With Q the larger of two and the final quotient, the resulting bound is
(2048 d²+3d+8)(1+⌊log₂ Q⌋). The global partition may choose the two models
independently in each interval, with the common coefficient 2059 d² for d>0.
Erdős and Shallit, “New bounds on the length of finite Pierce and Engel series”,
Theorems 2 and 6, study repeated remainder drops and the family of unit drops:
https://www.numdam.org/item/JTNB_1991__3_1_43_0/ .
For H1, suppose the squares of the quotients follow a quadratic. Four
times the quadratic has integral coefficients determined by the first three
quotients. At every prime from five to the length of the block it assumes
only square values, forcing its discriminant to vanish modulo that prime.
For nonzero discriminant, its size in terms of the quotient height and
Chebyshev's primorial bound give the logarithmic length. If the
discriminant vanishes, the increasing positive quotients are affine from
the second term onward.

The modular obstruction for quadratic square values is classical. See
P. Sáez, X. Vidaux and M. Vsemirnov, “Büchi’s Problem in Modular Arithmetic
for Arbitrary Quadratic Polynomials”, https://doi.org/10.4153/S0008439519000225 .
Binghamton University's Problem 4 and solution also give discriminant
divisibility for primes up to twice the block length minus five:
https://www2.math.binghamton.edu/lib/exe/fetch.php/pow/2023fproblem4.pdf .
Here a finite-field argument and Chebyshev's lower bound connect it to the
length of a Pierce orbit. The general dyadic-band bound remains open.

A separate Fibonacci estimate gives an explicit constant for the affine case.
-/

namespace OMA.PierceAffineBand

/-- Signed forward difference, with the convention `D x j = x j - x (j+1)`. -/
def diff (x : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, j => x j
  | k + 1, j => diff x k j - diff x k (j + 1)

end OMA.PierceAffineBand

namespace OMA

namespace PierceSmooth

def diff (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, j => f j
  | k+1, j => diff f k (j+1) - diff f k j

private theorem diff_add (f g : ℕ → ℤ) (k j : ℕ) :
    diff (f+g) k j = diff f k j + diff g k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp only [diff, ih]; ring

private theorem diff_shift (f : ℕ → ℤ) (k j : ℕ) :
    diff (fun j => f (j+1)) k j = diff f k (j+1) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp only [diff, ih]

private theorem diff_delta (f : ℕ → ℤ) (k j : ℕ) :
    diff (fun j => f (j+1)-f j) k j = diff f (k+1) j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp only [diff, ih]

private theorem pascal_sum (F : ℕ → ℤ) (k : ℕ) :
    (∑ r ∈ Finset.range (k+1), (k.choose r : ℤ) * F r) +
      (∑ r ∈ Finset.range (k+1), (k.choose r : ℤ) * F (r+1)) =
      ∑ r ∈ Finset.range (k+2), ((k+1).choose r : ℤ) * F r := by
  calc
    _ = F 0 + (∑ r ∈ Finset.range k, (k.choose (r+1) : ℤ) * F (r+1)) +
        ((∑ r ∈ Finset.range k, (k.choose r : ℤ)*F (r+1)) + F (k+1)) := by
          rw [Finset.sum_range_succ' (fun r => (k.choose r : ℤ)*F r),
            Finset.sum_range_succ (fun r => (k.choose r : ℤ)*F (r+1))]
          simp; ring
    _ = F 0 + (∑ r ∈ Finset.range k, (((k+1).choose (r+1)) : ℤ)*F (r+1)) +
        F (k+1) := by
          simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib]
          ring
    _ = _ := by
      rw [Finset.sum_range_succ (fun r => ((k+1).choose r : ℤ)*F r),
        Finset.sum_range_succ' (fun r => ((k+1).choose r : ℤ)*F r)]
      simp; ring

/-- Discrete Leibniz rule with the shifts on the second factor. -/
theorem product_difference (f g : ℕ → ℤ) (k j : ℕ) :
    diff (f*g) k j =
      ∑ r ∈ Finset.range (k+1), (k.choose r : ℤ)*diff f r j*diff g (k-r) (j+r) := by
  induction k generalizing f g j with
  | zero => simp [diff]
  | succ k ih =>
    let F (r : ℕ) := diff f r j * diff g (k+1-r) (j+r)
    have identity : (fun i => (f*g) (i+1) - (f*g) i) =
        f*(fun i => g (i+1)-g i) + (fun i => f (i+1)-f i)*(fun i => g (i+1)) := by
      funext i; simp only [Pi.mul_apply, Pi.add_apply]; ring
    rw [← diff_delta, identity, diff_add, ih, ih]
    calc
      _ = (∑ r ∈ Finset.range (k+1), (k.choose r : ℤ) * F r) +
          ∑ r ∈ Finset.range (k+1), (k.choose r : ℤ) * F (r+1) := by
            congr 1
            · apply Finset.sum_congr rfl
              intro r hr
              have lt := Finset.mem_range.mp hr
              rw [diff_delta, show k-r+1=k+1-r by omega]; dsimp [F]; ring
            · apply Finset.sum_congr rfl
              intro r hr
              rw [diff_delta, diff_shift]
              dsimp [F]; simp only [Nat.add_sub_add_right, Nat.add_assoc]; ring
      _ = _ := by
        rw [pascal_sum]
        apply Finset.sum_congr rfl
        intro r hr
        dsimp [F]; ring

private theorem diff_constant (a : ℤ) (k j : ℕ) :
    diff (fun _ => a) (k+1) j = 0 := by
  induction k generalizing j with
  | zero => simp [diff]
  | succ k ih => change diff _ (k+1) (j+1) - diff _ (k+1) j = 0; simp [ih]

private theorem diff_congr {f g : ℕ → ℤ} (k j : ℕ)
    (h : ∀ i, j ≤ i → i ≤ j+k → f i = g i) : diff f k j = diff g k j := by
  induction k generalizing j with
  | zero => exact h j le_rfl (by omega)
  | succ k ih =>
    change diff f k (j+1)-diff f k j = _
    rw [ih (j+1) (fun i h₁ h₂ => h i (by omega) (by omega)),
      ih j (fun i h₁ h₂ => h i h₁ (by omega))]
    rfl

/-- The differentiated division equations isolate the weighted sum of
quotient differences of positive order. -/
theorem orbit_difference (x q : ℕ → ℤ) (a : ℤ) (N k j : ℕ)
    (rec : ∀ i < N, q i*x i + x (i+1) = a) (inside : j+k+1 < N) :
    q j*diff x (k+1) j + diff x (k+1) (j+1) +
      (∑ r ∈ Finset.range (k+1), ((k+1).choose (r+1) : ℤ)*
        diff q (r+1) j * diff x (k-r) (j+r+1)) = 0 := by
  have h := diff_congr (f := q*x+(fun i => x (i+1))) (g := fun _ => a) (k+1) j
    (fun i _ hi => rec i (by omega))
  rw [diff_constant, diff_add, diff_shift, product_difference, Finset.sum_range_succ'] at h
  simpa only [Nat.choose_zero_right, Nat.cast_one, one_mul, diff, Nat.sub_zero,
    Nat.add_zero, Nat.add_sub_add_right, Nat.add_assoc, add_comm, add_left_comm, add_assoc] using h

/-- The local change in a quotient, with binomial weights corresponding to
differentiating the division equation to order k+1. -/
def variation (q : ℕ → ℤ) (k j : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (k+1), (2 : ℤ)^(r+1)*((k+1).choose (r+1) : ℤ)*|diff q (r+1) j|

/-- On any window where quotient differences are small at the indicated orders,
the k-th remainder difference contracts geometrically. -/
theorem smooth_contraction (x q : ℕ → ℤ) (a B : ℤ) (L N K : ℕ)
    (rec : ∀ i < N, q i*x i + x (i+1) = a)
    (bound : ∀ i, L ≤ i → i < N → |x i| ≤ B)
    (smooth : ∀ k < K, ∀ j, L ≤ j → j+2*(k+1) < N → 4 + variation q k j ≤ q j) :
    ∀ k ≤ K, ∀ j, L ≤ j → j+2*k < N → (2 : ℤ)^k * |diff x k j| ≤ B := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro cap j left inside
    cases k with
    | zero => simpa [diff] using bound j left (by omega)
    | succ k =>
      let w (r : ℕ) := (2 : ℤ)^(r+1)*((k+1).choose (r+1) : ℤ)*|diff q (r+1) j|
      let u (r : ℕ) := ( ((k+1).choose (r+1) : ℤ)*diff q (r+1) j*diff x (k-r) (j+r+1))
      have wt (r : ℕ) : 0 ≤ w r := by dsimp [w]; positivity
      have qs := smooth k (by omega) j left inside
      have qpos : 0 < q j := by
        have ww : 0 ≤ variation q k j := Finset.sum_nonneg (fun r _ => wt r)
        omega
      have b0 : 0 ≤ B := (abs_nonneg (x j)).trans (bound j left (by omega))
      have e := orbit_difference x q a N k j rec (by omega)
      have formula : q j * diff x (k+1) j =
          diff x k (j+1) - diff x k (j+2) - ∑ r ∈ Finset.range (k+1), u r := by
        change q j * diff x (k+1) j + (diff x k (j+2)-diff x k (j+1)) +
          (∑ r ∈ Finset.range (k+1), u r) = 0 at e
        linarith
      have triangle : q j*|diff x (k+1) j| ≤ |diff x k (j+1)| + |diff x k (j+2)| +
          ∑ r ∈ Finset.range (k+1), |u r| := by
        calc
          _ = |q j * diff x (k+1) j| := by rw [abs_mul, abs_of_pos qpos]
          _ = _ := congrArg abs formula
          _ ≤ |diff x k (j+1)-diff x k (j+2)| + |∑ r ∈ Finset.range (k+1), u r| := abs_sub _ _
          _ ≤ _ := add_le_add (abs_sub _ _) (Finset.abs_sum_le_sum_abs _ _)
      have single (r : ℕ) (h : r ∈ Finset.range (k+1)) :
          (2 : ℤ)^(k+1)*|u r| ≤ w r * B := by
        have hr := Finset.mem_range.mp h
        have smaller := ih (k-r) (by omega) (by omega) (j+r+1) (by omega) (by omega)
        apply le_trans _ (mul_le_mul_of_nonneg_left smaller (wt r))
        rw [show k+1=(r+1)+(k-r) by omega, pow_add]
        dsimp [u,w]
        rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        exact le_of_eq (by ring)
      have A := ih k (by omega) (by omega) (j+1) (by omega) (by omega)
      have B' := ih k (by omega) (by omega) (j+2) (by omega) (by omega)
      have S : (2 : ℤ)^(k+1) * (∑ r ∈ Finset.range (k+1), |u r|) ≤ variation q k j*B := by
        rw [Finset.mul_sum, variation, Finset.sum_mul]
        exact Finset.sum_le_sum single
      apply le_of_mul_le_mul_left (a := q j) _ qpos
      calc
        q j*(2^(k+1)*|diff x (k+1) j|) = 2^(k+1)*(q j*|diff x (k+1) j|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left triangle (by positivity : (0:ℤ) ≤ 2^(k+1))
        _ ≤ (4+variation q k j)*B := by
          rw [mul_add, mul_add]
          rw [pow_succ] at S ⊢
          linear_combination 2*A + 2*B' + S
        _ ≤ _ := mul_le_mul_of_nonneg_right qs b0

/-- Order-k differences vanish throughout the interval [L,R]. -/
def Flat (f : ℕ → ℤ) (k L R : ℕ) : Prop :=
  ∀ i, L ≤ i → i+k ≤ R → diff f k i = 0

private theorem flat_higher {f : ℕ → ℤ} {k L R : ℕ} (zero : Flat f k L R) :
    ∀ s ≥ k, Flat f s L R := by
  intro s hsk
  induction s, hsk using Nat.le_induction with
  | base => exact zero
  | succ s _ ih =>
    intro i lo hi
    change diff f s (i+1)-diff f s i=0
    rw [ih (i+1) (by omega) (by omega), ih i lo (by omega), sub_self]

private theorem flat_step (x q : ℕ → ℤ) (a : ℤ) (d k L R : ℕ) (hd : 0 < d)
    (rec : ∀ i ≤ R, q i*x i + x (i+1) = a)
    (qflat : Flat q (d+1) 0 R) (qtop : ∀ i, i+d ≤ R → diff q d i ≠ 0)
    (xflat : Flat x (k+1) L R) : Flat x k (L+d) (R-1) := by
  intro i left right
  let j := i-d
  have ij : j+d=i := Nat.sub_add_cancel (by omega)
  have inside : j+(k+d) < R := by omega
  have chain := diff_congr (f := q*x+(fun i => x (i+1))) (g := fun _ => a) (k+d) j
    (fun t _ ht => rec t (by omega))
  have dc : diff (fun _ => a) (k+d) j = 0 := by
    obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k+d≠0)
    rw [he]; apply diff_constant
  have dx := flat_higher xflat (k+d) (by omega) (j+1) (by omega) (by omega)
  rw [dc, diff_add, diff_shift, dx, add_zero, product_difference] at chain
  rw [Finset.sum_eq_single d] at chain
  · have hcoef : (0 : ℤ) < (k+d).choose d := by exact_mod_cast Nat.choose_pos (by omega : d≤k+d)
    have hq := qtop j (by omega)
    rw [ij, Nat.add_sub_cancel] at chain
    exact (mul_eq_zero.mp chain).resolve_left (mul_ne_zero (ne_of_gt hcoef) hq)
  · intro r hr hne
    have hr' := Finset.mem_range.mp hr
    by_cases low : r < d
    · have h := flat_higher xflat (k+d-r) (by omega) (j+r) (by omega) (by omega)
      rw [h, mul_zero]
    · have h := flat_higher qflat r (by omega) j (by omega) (by omega)
      rw [h, mul_zero, zero_mul]
  · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))

/-- A positive-degree quotient polynomial and a remainder polynomial cannot satisfy
a constant division equation on this many consecutive indices. -/
theorem flat_descent (x q : ℕ → ℤ) (a : ℤ) (d : ℕ) (hd : 0 < d) :
    ∀ K L R : ℕ, L + (d+1)*K ≤ R →
      (∀ i ≤ R, q i*x i + x (i+1) = a) → Flat q (d+1) 0 R →
      (∀ i, i+d ≤ R → diff q d i ≠ 0) → Flat x K L R →
      x (L+d*K) = 0 := by
  intro K
  induction K with
  | zero =>
    intro L R inside _ _ _ zero
    simpa [diff] using zero L (by omega) (by simpa using inside)
  | succ K ih =>
    intro L R inside rec qflat qtop xflat
    have xnext := flat_step x q a d K L R hd rec qflat qtop xflat
    have val := ih (L+d) (R-1) (by rw [Nat.mul_succ] at inside; omega)
      (fun i hi => rec i (by omega)) (fun i lo hi => qflat i lo (by omega))
      (fun i hi => qtop i (by omega)) xnext
    rw [Nat.mul_succ]
    convert val using 1; congr 1; omega

/-- A finite-degree quotient and the local weighted smoothness criterion force
an exponential lower bound on the remainder envelope. -/
theorem smooth_polynomial_exponential (x q : ℕ → ℤ) (a B : ℤ) (d L N K : ℕ) (hd : 0 < d)
    (rec : ∀ i < N, q i*x i + x (i+1) = a)
    (positive : ∀ i < N, 0 < x i) (bound : ∀ i < N, x i ≤ B)
    (qflat : Flat q (d+1) 0 (N-1)) (qtop : ∀ i, i+d < N → diff q d i ≠ 0)
    (smooth : ∀ k < K, ∀ j, L ≤ j → j+2*(k+1) < N → 4+variation q k j ≤ q j)
    (length : L + (d+2)*K < N) : (2 : ℤ)^K ≤ B := by
  by_contra! small
  let R := L + (d+1)*K
  have long : R < N := by dsimp [R]; simp only [Nat.add_mul, Nat.one_mul] at length ⊢; omega
  have zero : Flat x K L R := by
    intro j lo hi
    have lim := smooth_contraction x q a B L N K rec
      (fun i _ hin => by rw [abs_of_pos (positive i hin)]; exact bound i hin) smooth
      K le_rfl j lo (by dsimp [R] at hi; rw [Nat.add_mul] at hi length; omega)
    by_contra h
    have one : 1 ≤ |diff x K j| := by have := abs_pos.mpr h; omega
    have bottom := mul_le_mul_of_nonneg_left one (show 0 ≤ (2:ℤ)^K by positivity)
    rw [mul_one] at bottom
    omega
  have impossible := flat_descent x q a d hd K L R (by rfl)
    (fun i hi => rec i (by omega)) (fun i lo hi => qflat i lo (by omega))
    (fun i hi => qtop i (by omega)) zero
  have xp := positive (L+d*K) (by rw [Nat.add_mul] at length; omega)
  omega

end PierceSmooth

namespace PierceInterpolation

open Finset Polynomial
open scoped fwdDiff

/-- Forward difference of a monomial at zero. -/
private noncomputable def monomialDifference (m r : ℕ) : ℝ :=
  ((fwdDiff (1 : ℝ))^[r] (fun x : ℝ => x ^ m)) 0

private noncomputable def scaleBound (P : ℝ[X]) (d : ℕ) : ℝ :=
  ∑ m ∈ range (P.natDegree+1), |P.coeff m| *
    ∑ r ∈ range (d+1), |monomialDifference m r|

private theorem scale_difference (P : ℝ[X]) (d r : ℕ) (hr : r ≤ d) (M : ℝ) (hM : 1 ≤ |M|) :
    |M| ^ r * |((fwdDiff (1 : ℝ))^[r] (fun x : ℝ => P.eval (x/M))) 0| ≤ scaleBound P d := by
  have Mpos : 0 < |M| := by linarith
  have expan : (fun x : ℝ => P.eval (x/M)) =
      ∑ m ∈ range (P.natDegree+1), (P.coeff m / M^m) • (fun x : ℝ => x^m) := by
    funext x
    rw [P.eval_eq_sum_range' (Nat.lt_succ_self _)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply sum_congr rfl
    intro m hm; rw [div_pow]; ring
  rw [expan, fwdDiff_iter_finsetSum]
  simp only [Finset.sum_apply, fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg Mpos.le r))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro m hm
  change |M|^r * |P.coeff m / M^m * monomialDifference m r| ≤ _
  have mu : 0 ≤ |P.coeff m| := abs_nonneg _
  apply le_trans _ (mul_le_mul_of_nonneg_left (single_le_sum
    (fun i (_ : i ∈ range (d+1)) => abs_nonneg (monomialDifference m i))
    (mem_range.mpr (by omega : r < d+1))) mu)
  by_cases le : r ≤ m
  · calc
      _ = (|M|^r/|M|^m) * (|P.coeff m| * |monomialDifference m r|) := by
        rw [abs_mul, abs_div, abs_pow]; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (pow_pos Mpos m)).mpr
        (pow_le_pow_right₀ hM le))
  · have zero : monomialDifference m r = 0 := congrFun
      (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) (by omega : m < r)) 0
    simp [zero]

private noncomputable def basis (d i : ℕ) : ℝ[X] :=
  Lagrange.basis (Finset.range (d+1)) (fun t : ℕ => (t : ℝ)) i

noncomputable def discreteMarkovConstant (d : ℕ) : ℝ :=
  ∑ i ∈ range (d+1), scaleBound (basis d i) d

private theorem interpolation_formula (P : ℝ[X]) (d : ℕ) (hd : P.natDegree ≤ d)
    (u M : ℝ) (hM : M ≠ 0) :
    (fun x : ℝ => P.eval (u+x)) = ∑ i ∈ range (d+1),
      (P.eval (u + M*(i:ℝ))) • (fun x : ℝ => (basis d i).eval (x/M)) := by
  let nodes := Finset.range (d+1)
  let Q := P.comp (C u + C M * X)
  have nodes_inj : Set.InjOn (fun i : ℕ => (i : ℝ)) (nodes : Set ℕ) := by
    intro i _ j _ e
    change (i : ℝ) = (j : ℝ) at e
    exact_mod_cast e
  have deg1 : (C u + C M * X).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    exact max_le (by simp) (by simpa using natDegree_C_mul_le M (X : ℝ[X]))
  have small : Q.natDegree ≤ d := by
    exact (natDegree_comp_le).trans <| (Nat.mul_le_mul_left P.natDegree deg1).trans (by simpa using hd)
  have low : Q.degree < (nodes.card : WithBot ℕ) := by
    have h := Q.degree_le_natDegree
    apply h.trans_lt
    dsimp [nodes]; rw [Finset.card_range]
    exact_mod_cast Nat.lt_succ_of_le small
  have polynomial := Lagrange.eq_interpolate (f := Q) nodes_inj low
  rw [Lagrange.interpolate_apply] at polynomial
  funext x
  have res := congrArg (fun f : ℝ[X] => f.eval (x/M)) polynomial
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] at res
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have eq : u + M*(x/M) = u+x := by field_simp
  rw [eq] at res
  exact res

/-- Uniform finite-difference estimate from d+1 values of a degree-d
polynomial at evenly spaced real points. -/
theorem discrete_markov_signed (P : ℝ[X]) (d r : ℕ) (hd : P.natDegree ≤ d) (hr : r ≤ d)
    (u M B : ℝ) (hM : 1 ≤ |M|) (nonneg : 0 ≤ B)
    (values : ∀ i ≤ d, |P.eval (u+M*(i:ℝ))| ≤ B) :
    |M|^r * |((fwdDiff (1 : ℝ))^[r] (fun x : ℝ => P.eval (u+x))) 0| ≤
      discreteMarkovConstant d * B := by
  have Mpos : 0 < |M| := by linarith
  rw [interpolation_formula P d hd u M (abs_pos.mp Mpos), fwdDiff_iter_finsetSum]
  simp only [Finset.sum_apply, fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pow_nonneg (by linarith) _))
  rw [Finset.mul_sum, discreteMarkovConstant, Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  rw [abs_mul, ← mul_assoc, mul_comm (|M|^r), mul_assoc, mul_comm (scaleBound _ _) B]
  exact mul_le_mul (values i (by have := mem_range.mp hi; omega))
    (scale_difference (basis d i) d r hr M hM) (by positivity) nonneg

end PierceInterpolation

namespace PiercePolynomialBlocks

open Finset Polynomial PierceSmooth
open scoped fwdDiff

/-- Relate integer differences on an orbit to polynomial differences over the reals. -/
private theorem diff_eval {P : ℝ[X]} {q : ℕ → ℤ} {N : ℕ}
    (digits : ∀ i < N, (q i : ℝ) = P.eval (i:ℝ)) (k j : ℕ) (inside : j+k < N) :
    (diff q k j : ℝ) = ((fwdDiff (1 : ℝ))^[k] P.eval) j := by
  induction k generalizing j with
  | zero => exact digits j (by omega)
  | succ k ih =>
    rw [diff, Int.cast_sub, ih (j+1) (by omega), ih j (by omega)]
    simp only [Function.iterate_succ_apply', fwdDiff, Nat.cast_add, Nat.cast_one]

private theorem window_order {P : ℝ[X]} {q : ℕ → ℤ} {N : ℕ}
    (digits : ∀ i < N, (q i : ℝ) = P.eval (i:ℝ)) {k j : ℕ}
    (large : P.natDegree < k) (inside : j+k < N) : diff q k j = 0 := by
  have eq := diff_eval digits k j inside
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt large] at eq
  change (diff q k j : ℝ) = (0:ℝ) at eq
  exact_mod_cast eq

private theorem top_order {P : ℝ[X]} {q : ℕ → ℤ} {N : ℕ}
    (digits : ∀ i < N, (q i : ℝ) = P.eval (i:ℝ)) (hd : 0 < P.natDegree) {j : ℕ}
    (inside : j+P.natDegree < N) : diff q P.natDegree j ≠ 0 := by
  have eq := diff_eval digits P.natDegree j inside
  rw [Polynomial.fwdDiff_iter_degree_eq_factorial] at eq
  have hn : P ≠ 0 := by rintro rfl; simp at hd
  have nz := (Polynomial.leadingCoeff_ne_zero.mpr hn)
  intro h
  simp only [h, Int.cast_zero, Pi.smul_apply, smul_eq_mul] at eq
  have : (0 : ℝ) < (P.natDegree.factorial : ℕ) := by positivity
  have z : (0 : ℝ) = P.leadingCoeff*(P.natDegree.factorial : ℕ) := eq
  exact (mul_ne_zero nz this.ne') z.symm

private theorem weight_total (q : ℕ → ℤ) (d K k j M : ℕ) (A : ℤ)
    (cap : k < K) (scale : 2*K ≤ M) (Apos : 0 ≤ A)
    (small : ∀ r, r < d → r ≤ k → (M:ℤ)^(r+1)*|diff q (r+1) j| ≤ A)
    (zero : ∀ r, d ≤ r → r ≤ k → diff q (r+1) j = 0) :
    (M:ℤ)*variation q k j ≤ (d:ℤ)*(2*K)*A := by
  let w (r : ℕ) := (2 : ℤ)^(r+1)*((k+1).choose (r+1):ℤ)*|diff q (r+1) j|
  have subset : range (min (k+1) d) ⊆ range (k+1) := range_mono (min_le_left _ _)
  have restrict : ∑ r ∈ range (min (k+1) d), w r = variation q k j := by
    apply sum_subset subset
    intro r hr hout
    have a := mem_range.mp hr
    have b : ¬r < min (k+1) d := fun h => hout (mem_range.mpr h)
    simp [w,zero r (by omega) (by omega)]
  rw [← restrict, Finset.mul_sum]
  have factor (r : ℕ) (hr : r ∈ range (min (k+1) d)) :
      (M:ℤ)*w r ≤ (2*K : ℤ)*A := by
    have inRange := mem_range.mp hr
    have h₁ : ((k+1).choose (r+1) : ℤ) ≤ (K:ℤ)^(r+1) := by
      exact_mod_cast (Nat.choose_le_pow (k+1) (r+1)).trans
        (Nat.pow_le_pow_left (by omega : k+1≤K) (r+1))
    have h₂ : (2*(K:ℤ))^r ≤ (M:ℤ)^r := pow_le_pow_left₀ (by positivity) (by exact_mod_cast scale) r
    calc
      _ ≤ (M:ℤ)*((2:ℤ)^(r+1)*(K:ℤ)^(r+1)*|diff q (r+1) j|) := by
        dsimp [w]; gcongr
      _ = ((2*(K:ℤ))^r) * ((M:ℤ)*(2*K)*|diff q (r+1) j|) := by rw [← mul_pow, pow_succ]; ring
      _ ≤ ((M:ℤ)^r) * ((M:ℤ)*(2*K)*|diff q (r+1) j|) := by gcongr
      _ = (2*(K:ℤ))*((M:ℤ)^(r+1)*|diff q (r+1) j|) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (small r (by omega) (by omega)) (by positivity)
  calc
    _ ≤ ∑ _r ∈ range (min (k+1) d), (2*(K:ℤ))*A := sum_le_sum factor
    _ = ((min (k+1) d:ℕ):ℤ)*((2*K:ℤ)*A) := by simp
    _ ≤ (d:ℤ)*((2*K:ℤ)*A) := mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right (k+1) d) (by positivity)
    _ = _ := by ring

/-- Use previous quotients as interpolation nodes. Monotonicity bounds every
one of their values by the quotient at the current position. -/
private theorem past_change (P : ℝ[X]) (q : ℕ → ℤ) (d j r M N : ℕ)
    (degree : P.natDegree ≤ d) (order : r ≤ d) (step : 0 < M)
    (room : M*d ≤ j) (inside : j+r < N)
    (digits : ∀ i < N, (q i : ℝ) = P.eval (i:ℝ))
    (positive : ∀ i < N, 0 ≤ q i)
    (mono : ∀ i j, i ≤ j → j < N → q i ≤ q j) :
    (M:ℤ)^r * |diff q r j| ≤ (⌈PierceInterpolation.discreteMarkovConstant d⌉₊:ℤ)*q j := by
  have ja : j < N := by omega
  have e (i : ℕ) (hi : i ≤ d) : |P.eval ((j:ℝ) + (-(M:ℝ))*(i:ℝ))| ≤ (q j:ℝ) := by
    have le : M*i ≤ j := (Nat.mul_le_mul_left M hi).trans room
    have idx : j-M*i < N := by omega
    have D := digits (j-M*i) idx
    rw [Nat.cast_sub le, Nat.cast_mul] at D
    rw [neg_mul, ← sub_eq_add_neg, ← D, abs_of_nonneg (by exact_mod_cast positive _ idx)]
    exact_mod_cast mono _ _ (Nat.sub_le ..) ja
  have h := PierceInterpolation.discrete_markov_signed P d r degree order (j:ℝ) (-(M:ℝ)) (q j:ℝ)
    (by rw [abs_neg, abs_of_nonneg (by positivity : 0≤(M:ℝ))]; exact_mod_cast step)
    (by exact_mod_cast positive j ja) e
  have commute := fwdDiff_iter_comp_add (1:ℝ) P.eval (j:ℝ) r 0
  have eq : ((fwdDiff (1:ℝ))^[r] (fun x : ℝ => P.eval ((j:ℝ)+x))) 0 = (diff q r j : ℝ) := by
    rw [diff_eval digits r j inside]
    simpa [add_comm] using commute
  rw [eq, abs_neg, abs_of_nonneg (by positivity : 0≤(M:ℝ))] at h
  have bigger := mul_le_mul_of_nonneg_right (Nat.le_ceil (PierceInterpolation.discreteMarkovConstant d))
    (show (0:ℝ) ≤ q j by exact_mod_cast positive j ja)
  exact_mod_cast h.trans bigger

/-- A whole increasing polynomial quotient block has logarithmic length.
The constant depends only on its degree. -/
theorem polynomial_block_log_length (d : ℕ) (degree_pos : 0 < d) :
    ∃ C : ℕ, ∀ (P : ℝ[X]) (q x : ℕ → ℤ) (a : ℤ) (B N : ℕ),
      P.natDegree = d →
      (∀ i < N, (q i : ℝ) = P.eval (i:ℝ)) →
      (∀ i < N, 0 ≤ q i) →
      (∀ i j, i < j → j < N → q i < q j) →
      (∀ i < N, 0 < x i ∧ x i ≤ B) →
      (∀ i < N, q i*x i + x (i+1) = a) →
      N ≤ C * (Nat.log 2 B + 1) := by
  let c := ⌈PierceInterpolation.discreteMarkovConstant d⌉₊
  let S := 16*(c+1)*(d+1)
  refine ⟨d*S+d+10, ?_⟩
  intro P q x a B N deg digits positive strict height rec
  let K := Nat.log 2 B+1
  let M := S*K
  let L := d*M+8
  have Kpos : 0 < K := Nat.zero_lt_succ _
  have Stwo : 2 ≤ S := by dsimp [S]; nlinarith
  have scale : 2*K ≤ M := Nat.mul_le_mul_right _ Stwo
  have Mpos : 0 < M := by omega
  have monotone' (i j : ℕ) (ij : i ≤ j) (jN : j < N) : q i ≤ q j := by
    rcases ij.eq_or_lt with rfl | h
    · rfl
    · exact (strict i j h jN).le
  have lower (j : ℕ) (hj : j < N) : (j:ℤ) ≤ q j := by
    induction j with
    | zero => exact positive _ hj
    | succ j ih =>
      have h := strict j (j+1) (by omega) hj
      have prev := ih (by omega)
      push_cast
      omega
  by_contra! long
  change (d*S+d+10)*K < N at long
  have room : L+(d+2)*K < N := by
    have eq : (d*S+d+10)*K = d*M+(d+2)*K+8*K := by dsimp [M]; ring
    dsimp [L]; omega
  have smooth (k : ℕ) (cap : k < K) (j : ℕ) (lo : L ≤ j) (win : j+2*(k+1)<N) :
      4+variation q k j ≤ q j := by
    have ja : j < N := by omega
    have past : M*d ≤ j := by rw [Nat.mul_comm]; dsimp [L] at lo; omega
    have large : (8:ℤ) ≤ q j := (show (8:ℤ) ≤ j by dsimp [L] at lo; exact_mod_cast (show 8≤j by omega)).trans (lower j ja)
    have controlled (r : ℕ) (hr : r < d) (rk : r ≤ k) :
        (M:ℤ)^(r+1)*|diff q (r+1) j| ≤ (c:ℤ)*q j :=
      past_change P q d j (r+1) M N deg.le (by omega) Mpos past (by omega) digits positive monotone'
    have vanish (r : ℕ) (hr : d ≤ r) (rk : r ≤ k) : diff q (r+1) j = 0 :=
      window_order digits (by omega) (by omega)
    have W := weight_total q d K k j M ((c:ℤ)*q j) cap scale
      (mul_nonneg (Int.natCast_nonneg c) (positive j ja)) controlled vanish
    have factor : 4*(K:ℤ)*c*d ≤ M := by
      dsimp [M,S]; nlinarith [mul_nonneg (Int.natCast_nonneg K) (Int.natCast_nonneg d),
        mul_nonneg (Int.natCast_nonneg K) (Int.natCast_nonneg c),
        mul_nonneg (mul_nonneg (Int.natCast_nonneg K) (Int.natCast_nonneg c)) (Int.natCast_nonneg d)]
    have F := mul_le_mul_of_nonneg_right factor (positive j ja)
    have twice : 2*((M:ℤ)*variation q k j) ≤ (M:ℤ)*q j := by nlinarith [W,F]
    have V : 2*variation q k j ≤ q j := by
      apply le_of_mul_le_mul_left (a := (M:ℤ)) _ (by exact_mod_cast Mpos)
      nlinarith only [twice]
    omega
  have zero := smooth_polynomial_exponential x q a (B:ℤ) d L N K degree_pos rec
    (fun i hi => (height i hi).1) (fun i hi => (height i hi).2)
    (fun i _ hi => window_order digits (by omega) (by omega))
    (fun i hi => by rw [← deg]; exact top_order digits (by omega) (by omega)) smooth room
  have low : 2^K ≤ B := by exact_mod_cast zero
  exact (Nat.lt_pow_succ_log_self (b := 2) (by decide) B).not_ge low

end PiercePolynomialBlocks

end OMA

namespace OMA.PiercePolynomialOrbit

open Polynomial
open OMA.S_opg_a_discrete_iteration_related_to_pierce_expansions
open OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1_H2_R1

/-- In Shallit's actual remainder iteration, every contiguous quotient block
described by a degree-d polynomial has length at most a degree-dependent constant
times one plus the binary logarithm of its starting remainder. -/
theorem polynomial_quotient_block_length (d : ℕ) (hd : 0 < d) :
    ∃ C : ℕ, ∀ (a b u N : ℕ) (P : ℝ[X]),
      u + N ≤ pierceLength a b →
      P.natDegree = d →
      (∀ i < N, ((a / (((a % ·)^[u+i]) b) : ℕ) : ℝ) = P.eval (i:ℝ)) →
      N ≤ C * (Nat.log 2 (((a % ·)^[u]) b) + 1) := by
  obtain ⟨C, polynomial⟩ := OMA.PiercePolynomialBlocks.polynomial_block_log_length d hd
  refine ⟨C, ?_⟩
  intro a b u N P fits deg values
  let x (j : ℕ) := ((a % ·)^[u+j]) b
  let q (j : ℕ) := a / x j
  have pos (j : ℕ) (hj : j < N) : 0 < x j := remainder_pos a b (u+j) (by omega)
  have succ (j : ℕ) : x (j+1) = a % x j := by
    change ((a % ·)^[u+(j+1)]) b = a % (((a % ·)^[u+j]) b)
    rw [← Nat.add_assoc]; exact remainder_succ a b (u+j)
  have division (j : ℕ) : q j * x j + x (j+1) = a := by
    rw [succ]
    simpa [q, Nat.mul_comm] using Nat.div_add_mod a (x j)
  have bounded (j : ℕ) (hj : j < N) : x j ≤ x 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [succ]; exact (Nat.mod_lt _ (pos j (by omega))).le.trans (ih (by omega))
  have increasing (j : ℕ) (hj : j+1 < N) : q j < q (j+1) := by
    apply (Nat.le_div_iff_mul_le (pos _ hj)).2
    have dec : x (j+1) ≤ x j := by rw [succ]; exact (Nat.mod_lt _ (pos _ (by omega))).le
    calc (q j+1)*x (j+1) = q j*x (j+1) + x (j+1) := by ring
         _ ≤ q j*x j + x (j+1) := Nat.add_le_add_right (Nat.mul_le_mul_left _ dec) _
         _ = a := division j
  have all_pairs (i j : ℕ) (ij : i<j) (jN : j<N) : q i < q j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases eq : i = j
      · subst i; exact increasing j jN
      · exact (ih (by omega) (by omega)).trans (increasing j jN)
  have result := polynomial P (fun i => (q i:ℤ)) (fun i => (x i:ℤ)) a (x 0) N deg
    (fun i hi => by rw [Int.cast_natCast]; exact values i hi)
    (fun i _ => Int.natCast_nonneg _)
    (fun i j ij jN => by exact_mod_cast all_pairs i j ij jN)
    (fun i hi => ⟨by exact_mod_cast pos i hi, by exact_mod_cast bounded i hi⟩)
    (fun i _ => by exact_mod_cast division i)
  simpa [x] using result

end OMA.PiercePolynomialOrbit

open OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1_H2_R1
open OMA.S_opg_a_discrete_iteration_related_to_pierce_expansions

namespace PierceSquareBlocks
open Finset

/-- The sum of a finite set is invariant under an injective affine self-map. -/
private theorem affine_sum {F : Type} [Field F] [DecidableEq F] (s : Finset F)
    (u v : F) (hu : u ≠ 0) (into : ∀ x ∈ s, u*x+v ∈ s) :
    (∑ x ∈ s, x) = u*(∑ x ∈ s,x)+(s.card:F)*v := by
  have inj : Function.Injective (fun x : F => u*x+v) := by
    intro x y e
    exact mul_left_cancel₀ hu (add_right_cancel e)
  have eq : s.image (fun x => u*x+v) = s :=
    eq_of_subset_of_card_le (by simpa only [image_subset_iff] using into)
      (by rw [card_image_of_injective _ inj])
  calc ∑ x ∈ s, x = ∑ x ∈ s.image (fun x => u*x+v), x := by rw [eq]
       _ = ∑ x ∈ s, (u*x+v) := sum_image (fun x _ y _ e => inj e)
       _ = _ := by simp [sum_add_distrib,mul_sum]

/-- A quadratic taking only square values across an entire prime field of
characteristic at least five has zero discriminant. -/
theorem quadratic_square_discriminant {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (A B C : ZMod p) (squares : ∀ x : ZMod p, ∃ y : ZMod p, y^2=A*x^2+B*x+C) :
    B^2-4*A*C=0 := by
  let S : Finset (ZMod p) := univ.image (fun x : ZMod p => x^2)
  have inS (z : ZMod p) : z ∈ S ↔ ∃ x : ZMod p, x^2 = z := by simp [S]
  have nonempty : S.Nonempty := ⟨0,(inS 0).mpr ⟨0,by ring⟩⟩
  have unit (k : ℕ) (lo : 0 < k) (hi : k < p) : (k:ZMod p) ≠ 0 := by
    intro e
    exact hi.not_ge (Nat.le_of_dvd lo ((ZMod.natCast_eq_zero_iff _ _).mp e))
  have two : (2:ZMod p) ≠ 0 := by exact_mod_cast unit 2 (by decide) (by omega)
  have three : (3:ZMod p) ≠ 0 := by exact_mod_cast unit 3 (by decide) (by omega)
  have four : (4:ZMod p) ≠ 0 := by exact_mod_cast unit 4 (by decide) (by omega)
  have small : S.card < p := by
    have bound : S.card ≤ (univ : Finset (ZMod p)).card := card_image_le
    rw [card_univ, ZMod.card] at bound
    apply lt_of_le_of_ne bound
    intro eq
    have inj : Set.InjOn (fun x : ZMod p => x^2) (univ:Finset (ZMod p)) :=
      card_image_iff.mp (by simpa [S] using eq)
    have impossible : (1:ZMod p) = -1 := inj (by simp) (by simp) (by ring)
    exact two (by linear_combination impossible)
  have HC := unit S.card (card_pos.mpr nonempty) small
  have scaled : ∀ x ∈ S, (4:ZMod p)*x+0 ∈ S := by
    intro x hx
    obtain ⟨y,rfl⟩ := (inS x).mp hx
    exact (inS _).mpr ⟨2*y,by ring⟩
  have SV := affine_sum S 4 0 four scaled
  have sum0 : (∑ x ∈ S,x) = 0 := by
    have h : (3:ZMod p)*(∑ x ∈ S,x)=0 := by linear_combination -SV
    exact (mul_eq_zero.mp h).resolve_left three
  by_cases za : A=0
  · subst A
    by_cases zb : B=0
    · simp [zb]
    · have all : S=univ := eq_univ_of_forall (fun z => by
        apply (inS z).mpr
        obtain ⟨y,hy⟩ := squares ((z-C)/B)
        refine ⟨y, ?_⟩
        rw [hy]
        field_simp
        ring)
      rw [all, card_univ, ZMod.card] at small
      omega
  · let D := C - B^2/(4*A)
    have stable : ∀ x ∈ S, A*x+D ∈ S := by
      intro x hx
      obtain ⟨t,rfl⟩ := (inS x).mp hx
      obtain ⟨y,hy⟩ := squares (t-B/(2*A))
      apply (inS _).mpr
      refine ⟨y, ?_⟩
      rw [hy]
      dsimp [D]
      field_simp [za,two,four]
      ring
    have h := affine_sum S A D za stable
    rw [sum0,mul_zero,zero_add] at h
    have dz := (mul_eq_zero.mp h.symm).resolve_left HC
    dsimp [D] at dz
    field_simp [za,two,four] at dz
    linear_combination -dz

end PierceSquareBlocks

namespace PierceSquareBlocks
open Finset Filter Real

/-- A full interval of integer square values forces every prime from 5 up to
the interval length into the discriminant. -/
theorem prime_dvd_discriminant (q : ℕ → ℤ) (N : ℕ) (A B C : ℤ)
    (values : ∀ i < N, q i ^ 2 = A*(i:ℤ)^2+B*i+C) (p : ℕ) (prime : p.Prime)
    (small : 5 ≤ p) (fit : p ≤ N) : (p:ℤ) ∣ B^2-4*A*C := by
  let : Fact p.Prime := ⟨prime⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  apply quadratic_square_discriminant small
  intro x
  refine ⟨(q x.val : ZMod p), ?_⟩
  have e := congrArg (fun z : ℤ => (z:ZMod p)) (values x.val (x.val_lt.trans_le fit))
  simpa using e

theorem primorial_dvd_discriminant (q : ℕ → ℤ) (N : ℕ) (A B C : ℤ)
    (values : ∀ i < N, q i ^ 2 = A*(i:ℤ)^2+B*i+C) (nz : B^2-4*A*C ≠ 0) :
    primorial N ∣ 6 * (B^2-4*A*C).natAbs := by
  let D := (B^2-4*A*C).natAbs
  have dpos : D ≠ 0 := by simpa [D] using nz
  change primorial N ∣ 6*D
  rw [primorial_eq_prod_primesLE]
  apply dvd_trans _ (Nat.prod_primeFactors_dvd (6*D))
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨fit,pr⟩ := Nat.mem_primesLE.mp hp
  apply Nat.mem_primeFactors.mpr
  refine ⟨pr, ?_,mul_ne_zero (by decide) dpos⟩
  by_cases small : 5 ≤ p
  · apply dvd_mul_of_dvd_right
    have e := prime_dvd_discriminant q N A B C values p pr small fit
    exact Int.natCast_dvd.mp e
  · have ne4 : p ≠ 4 := by rintro rfl; norm_num at pr
    have : p=2 ∨ p=3 := by have := pr.two_le; omega
    rcases this with rfl|rfl <;> exact dvd_mul_of_dvd_left (by decide) _

end PierceSquareBlocks

namespace PierceSquareBlocks
open Filter Real

private theorem eventual_primorial_lower :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)*log 2/2 ≤ log (primorial n) := by
  have lc : 0 < log 2 := log_pos (by norm_num)
  have little := (isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).bound
    (show 0 < Real.log 2/8 by positivity)
  have along := tendsto_natCast_atTop_atTop.eventually little
  filter_upwards [along,eventually_ge_atTop 8] with n hn height
  have realN : (8:ℝ) ≤ n := by exact_mod_cast height
  have positive : 0 < (n:ℝ) := by linarith
  have logs : 0 ≤ log (n:ℝ) := log_nonneg (by linarith)
  have bound : log (n:ℝ) ≤ log 2/8 * √(n:ℝ) := by
    simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg logs,←Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.sqrt_nonneg _)] using hn
  have sq := Real.sq_sqrt positive.le
  have sqN : √(n:ℝ) ≤ n := by nlinarith [Real.sqrt_nonneg (n:ℝ),sq]
  have h1 : log ((n:ℝ)+1) ≤ log 2 + log (n:ℝ) := by
    rw [← Real.log_mul (by norm_num) positive.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have h2 := Chebyshev.theta_ge n
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at h2
  nlinarith [mul_le_mul_of_nonneg_left bound (Real.sqrt_nonneg (n:ℝ)),
      mul_le_mul_of_nonneg_left sqN lc.le, mul_le_mul_of_nonneg_right realN lc.le,

      congrArg (fun t:ℝ => t*log 2) sq]

/-- A polynomial-size upper bound on the primorial forces a logarithmic
interval length, uniformly in the height. -/
theorem length_from_primorial : ∃ C : ℕ, ∀ N H : ℕ,
    primorial N ≤ 4096 * H^4 → N ≤ C*(Nat.log 2 H+1) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp eventual_primorial_lower
  refine ⟨max T 32,?_⟩
  intro N H bound
  by_cases small : N < T
  · calc N ≤ max T 32 := small.le.trans (le_max_left ..)
         _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have low := hT N (by omega)
  have hi := Nat.lt_pow_succ_log_self (b:=2) (by decide) H
  let L := Nat.log 2 H+1
  have upper : primorial N ≤ 2^(12+4*L) := by
    calc _ ≤ _ := bound
         _ ≤ 4096*(2^L)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi.le _)
         _ = _ := by rw [pow_add (2:ℕ) 12 (4*L), Nat.mul_comm 4 L, pow_mul (2:ℕ) L 4]; rfl
  have upperR : (primorial N : ℝ) ≤ 2^(12+4*L) := by exact_mod_cast upper
  have logbound := Real.log_le_log (show 0 < (primorial N : ℝ) by exact_mod_cast primorial_pos _) upperR
  rw [Real.log_pow] at logbound
  have lc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : (N:ℝ) ≤ 2*(12+4*L) := by
    apply le_of_mul_le_mul_right (a:=Real.log 2) _ lc
    push_cast at logbound
    linarith
  have nat : N ≤ 2*(12+4*L) := by exact_mod_cast h
  calc N ≤ 32*L := by dsimp [L] at *; omega
       _ ≤ _ := Nat.mul_le_mul_right L (le_max_right ..)

end PierceSquareBlocks

namespace PierceSquareBlocks

/-- The first three integer square values fix an integral presentation for
four times the quadratic. All coefficients are bounded in terms of the
maximum of the square roots on the interval. -/
theorem integral_model (q : ℕ → ℤ) (N H : ℕ) (three : 2 < N)
    (height : ∀ i < N, 0 ≤ q i ∧ q i ≤ H) (a b c : ℝ)
    (fits : ∀ i < N, (q i:ℝ)^2=a*(i:ℝ)^2+b*i+c) :
    ∃ A B C : ℤ, C = 4*(q 0)^2 ∧
      (∀ i < N, (2*q i)^2=A*(i:ℤ)^2+B*i+C) ∧
      (B^2-4*A*C).natAbs ≤ 128*H^4 := by
  let s (i : ℕ) := (q i)^2
  let A := 2*(s 2-2*s 1+s 0)
  let B := 4*(s 1-s 0)-A
  let C := 4*s 0
  have z := fits 0 (by omega)
  have o := fits 1 (by omega)
  have t := fits 2 (by omega)
  norm_num at z o t
  have eA : (A:ℝ) = 4*a := by dsimp [A,s]; push_cast; linear_combination 2*(t-2*o+z)
  have eB : (B:ℝ) = 4*b := by dsimp [B,s]; push_cast; rw [eA]; linear_combination 4*(o-z)
  have eC : (C:ℝ) = 4*c := by dsimp [C,s]; push_cast; linear_combination 4*z
  refine ⟨A,B,C,rfl,?_,?_⟩
  · intro i hi
    apply Int.cast_injective (α:=ℝ)
    push_cast
    rw [eA,eB,eC]
    linear_combination 4*fits i hi
  · let h := (H:ℤ)^2
    have ss (i : ℕ) (hi : i<N) : 0 ≤ s i ∧ s i ≤ h := by
      refine ⟨sq_nonneg _,?_⟩
      exact pow_le_pow_left₀ (height i hi).1 (height i hi).2 _
    obtain ⟨s0,S0⟩ := ss 0 (by omega)
    obtain ⟨s1,S1⟩ := ss 1 (by omega)
    obtain ⟨s2,S2⟩ := ss 2 (by omega)
    have aB : |A| ≤ 4*h := abs_le.mpr (by dsimp [A]; omega)
    have bB : |B| ≤ 8*h := abs_le.mpr (by dsimp [B,A]; omega)
    have cB : |C| ≤ 4*h := abs_le.mpr (by dsimp [C]; omega)
    have hh : 0≤h := sq_nonneg _
    have bound : |B^2-4*A*C| ≤ 128*h^2 := calc
      _ ≤ |B^2|+|4*A*C| := abs_sub _ _
      _ = |B|^2+4 * |A| * |C| := by rw [abs_pow,abs_mul,abs_mul]; norm_num
      _ ≤ (8*h)^2+4*(4*h)*(4*h) := by gcongr
      _ = _ := by ring
    dsimp [h] at bound
    rw [← Nat.cast_le (α:=ℤ),Int.natCast_natAbs]
    push_cast
    exact bound.trans (le_of_eq (by ring))

end PierceSquareBlocks

namespace PierceSquareBlocks

/-- If a quadratic describing four times the squares has zero discriminant,
an increasing positive square-root sequence is affine after its first term.
This includes the possible sign change at the initial step. -/
theorem affine_of_discriminant_zero (q : ℕ → ℤ) (N : ℕ) (A B : ℤ)
    (three : 2 < N) (pos : ∀ i < N, 0 < q i)
    (inc : q 0 < q 1)
    (values : ∀ i < N, (2*q i)^2=A*(i:ℤ)^2+B*i+4*(q 0)^2)
    (disc : B^2-4*A*(4*(q 0)^2)=0) :
    ∀ j : ℕ, 1+j < N → q (1+j) = q 1 + (j:ℤ)*(q 2-q 1) := by
  let L (i : ℕ) : ℤ := 8*(q 0)^2+B*i
  have hp := pos 0 (by omega)
  have sq (i : ℕ) (hi : i<N) : L i ^ 2 = (8*q 0*q i)^2 := by
    dsimp [L]
    linear_combination -16*(q 0)^2*values i hi + (i:ℤ)^2*disc
  have eqabs (i : ℕ) (hi : i<N) : |L i|=8*q 0*q i := by
    simpa only [abs_of_nonneg (show 0≤8*q 0*q i by have := pos i hi; positivity)] using
      ((sq_eq_sq_iff_abs_eq_abs _ _).mp (sq i hi))
  have same : ∃ t : ℤ, ∀ i : ℕ, 1 ≤ i → i < N → 8*q 0*q i=t*(L i) := by
    by_cases hB : 0≤B
    · refine ⟨1,?_⟩
      intro i _ hi
      have nonneg : 0≤L i := by dsimp [L]; positivity
      simpa [abs_of_nonneg nonneg] using (eqabs i hi).symm
    · have l1 : L 1 < 0 := by
        by_contra! contrary
        have hh := eqabs 1 (by omega)
        rw [abs_of_nonneg contrary] at hh
        dsimp [L] at hh
        norm_num at hh
        nlinarith [mul_pos hp (sub_pos.mpr inc)]
      refine ⟨-1,?_⟩
      intro i one hi
      have castI : (1:ℤ) ≤ (i:ℤ) := by exact_mod_cast one
      have le : L i ≤ L 1 := by
        dsimp [L]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (by omega : B ≤ 0) (sub_nonneg.mpr castI)]
      simpa [abs_of_neg (le.trans_lt l1)] using (eqabs i hi).symm
  obtain ⟨t, ht⟩ := same
  intro j hj
  have base := ht 1 (by decide) (by omega)
  have next := ht 2 (by decide) three
  have curr := ht (1+j) (by omega) hj
  apply mul_left_cancel₀ (a:=8*q 0) (by positivity)
  dsimp [L] at base next curr
  linear_combination curr-(1-(j:ℤ))*base-(j:ℤ)*next

end PierceSquareBlocks

namespace PierceSquareBlocks

/-- For an increasing interval of integer square roots of a quadratic, either
the interval length is logarithmic in the height, or its tail is affine. -/
theorem quadratic_square_rigidity : ∃ K : ℕ, ∀ (q : ℕ → ℤ) (N H : ℕ) (a b c : ℝ),
    2 < N → (∀ i < N, 0 < q i ∧ q i ≤ H) → q 0 < q 1 →
    (∀ i < N, (q i:ℝ)^2=a*(i:ℝ)^2+b*i+c) →
    N ≤ K*(Nat.log 2 H+1) ∨
      ∀ j : ℕ, 1+j < N → q (1+j)=q 1+(j:ℤ)*(q 2-q 1) := by
  obtain ⟨K,growth⟩ := length_from_primorial
  refine ⟨K,?_⟩
  intro q N H a b c three height inc fit
  obtain ⟨A,B,C,hC,vals,discBound⟩ := integral_model q N H three
    (fun i hi => ⟨(height i hi).1.le,(height i hi).2⟩) a b c fit
  by_cases disc : B^2-4*A*C=0
  · right
    subst C
    exact affine_of_discriminant_zero q N A B three (fun i hi => (height i hi).1) inc vals disc
  · left
    have dvd := primorial_dvd_discriminant (fun i => 2*q i) N A B C vals disc
    have upper := Nat.le_of_dvd (mul_pos (by decide : 0<6) (Int.natAbs_pos.mpr disc)) dvd
    apply growth N H
    calc _ ≤ _ := upper
         _ ≤ 6*(128*H^4) := Nat.mul_le_mul_left 6 discBound
         _ ≤ _ := by omega

open Polynomial OMA.S_opg_a_discrete_iteration_related_to_pierce_expansions
open OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1_H2_R1

/-- A uniform logarithmic upper bound for actual contiguous Pierce quotient
blocks whose squares are values of a quadratic polynomial at consecutive
indices. Its three real coefficients may vary freely with the segment. -/
theorem quadratic_square_quotient_block_length :
    ∃ C : ℕ, ∀ (a b u N : ℕ) (A B D : ℝ),
    0 < b → b < a → u+N ≤ pierceLength a b →
    (∀ i < N, ((a / (((a % ·)^[u+i]) b) : ℕ) : ℝ)^2=A*(i:ℝ)^2+B*i+D) →
    N ≤ C*(Nat.log 2 a+1) := by
  obtain ⟨K,rigid⟩ := quadratic_square_rigidity
  obtain ⟨J,affine⟩ := OMA.PiercePolynomialOrbit.polynomial_quotient_block_length 1 (by decide)
  refine ⟨K+J+3,?_⟩
  intro a b u N A B D hb hba fit digits
  let x (i : ℕ) := ((a % ·)^[u+i]) b
  let q (i : ℕ) : ℤ := (a/x i : ℕ)
  let L := Nat.log 2 a+1
  have positive : 0 < L := by dsimp [L]; omega
  change N ≤ (K+J+3)*L
  by_cases short : N ≤ 2
  · exact short.trans ((show 2≤K+J+3 by omega).trans (Nat.le_mul_of_pos_right _ positive))
  have xpos (i : ℕ) (hi : i < N) : 0 < x i := remainder_pos a b (u+i) (by omega)
  have xle (k : ℕ) (hk : k < pierceLength a b) : ((a % ·)^[k]) b ≤ b := by
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [remainder_succ]
        exact (Nat.mod_lt _ (remainder_pos a b k (by omega))).le.trans (ih (by omega))
  have height (i : ℕ) (hi : i<N) : 0 < q i ∧ q i ≤ a := by
    have bound : x i ≤ a := (xle (u+i) (by omega)).trans hba.le
    dsimp only [q]
    exact ⟨Int.ofNat_lt.mpr (Nat.div_pos bound (xpos i hi)),Int.ofNat_le.mpr (Nat.div_le_self a (x i))⟩
  have strict (i : ℕ) (hi : i+1<N) : q i < q (i+1) := by
    have xp := xpos (i+1) hi
    have st : x (i+1)=a%x i := by
      change ((a % ·)^[u+(i+1)]) b = _
      rw [← Nat.add_assoc]; exact remainder_succ a b (u+i)
    change (((a/x i:ℕ):ℤ)) < (a/x (i+1):ℕ)
    apply Int.ofNat_lt.mpr
    apply (Nat.le_div_iff_mul_le xp).mpr
    have dec : x (i+1) ≤ x i := by rw [st]; exact (Nat.mod_lt _ (xpos i (by omega))).le
    calc (a/x i+1)*x (i+1) = (a/x i)*x (i+1)+x (i+1) := by ring
         _ ≤ (a/x i)*x i+x (i+1) := Nat.add_le_add_right (Nat.mul_le_mul_left _ dec) _
         _ = a := by rw [st,Nat.mul_comm]; exact Nat.div_add_mod _ _
  have di (i : ℕ) (hi : i<N) : (q i:ℝ)^2=A*(i:ℝ)^2+B*i+D := by
    simpa only [q,x,Int.cast_natCast] using digits i hi
  rcases rigid q N a A B D (by omega) height (strict 0 (by omega)) di with small|linear
  · exact small.trans (Nat.mul_le_mul_right L (by omega))
  · let P : ℝ[X] := C ((q 2-q 1:ℤ):ℝ)*X+C (q 1:ℝ)
    have deg : P.natDegree=1 := Polynomial.natDegree_linear
      (by exact_mod_cast (sub_ne_zero.mpr (strict 1 (by omega)).ne'))
    have eq (j : ℕ) (hj : j<N-1) :
        ((a / (((a % ·)^[(u+1)+j]) b) : ℕ) : ℝ) = P.eval (j:ℝ) := by
      rw [Nat.add_assoc]
      change ((a/x (1+j):ℕ):ℝ) = _
      have e := congrArg (fun z:ℤ => (z:ℝ)) (linear j (by omega))
      simp only [P,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      calc _ = (q 1:ℝ)+(j:ℝ)*((q 2-q 1:ℤ):ℝ) := by
                simpa only [q,Int.cast_add,Int.cast_mul,Int.cast_natCast] using e
           _ = _ := by ring
    have res := affine a b (u+1) (N-1) P (by omega) deg eq
    have rel := Nat.log_mono_right (b:=2) ((xle (u+1) (by omega)).trans hba.le)
    have bound : N-1 ≤ J*L := res.trans (Nat.mul_le_mul_left J (Nat.add_le_add_right rel 1))
    have : (K+J+3)*L = K*L+J*L+3*L := by ring
    omega

end PierceSquareBlocks

theorem OMA.PiercePolynomialOrbit.square_band_bound : ∃ C : ℕ, ∀ a b length k : ℕ, 0 < b → b < a → length ≤ pierceLength a b →
    let q (i : ℕ) := a / (((a % ·)^[i]) b)
    (∀ i < length, Nat.log 2 (q i) = k) →
    (∃ A B D : ℝ, ∀ i < length, (q i : ℝ)^2 = A*(i:ℝ)^2+B*i+D) →
    length ≤ C * Nat.log 2 a := by
  obtain ⟨C, bound⟩ := PierceSquareBlocks.quadratic_square_quotient_block_length
  refine ⟨2*C, ?_⟩
  intro a b length k hb hba fits q band squareValues
  obtain ⟨A, B, D, digits⟩ := squareValues
  have hlen := bound a b 0 length A B D hb hba (by simpa using fits)
    (by simpa only [Nat.zero_add] using digits)
  have logPos : 0 < Nat.log 2 a := Nat.log_pos (by decide) (by omega)
  have small : Nat.log 2 a + 1 ≤ 2 * Nat.log 2 a := by omega
  exact hlen.trans <| (Nat.mul_le_mul_left C small).trans_eq (by ring)

namespace PierceDegree
open Finset Polynomial
open scoped fwdDiff

private theorem pow_diff_bound (m r : ℕ) :
    |((fwdDiff (1:ℝ))^[r] (fun t : ℝ => t^m)) 0| ≤ 2^r*(r:ℝ)^m := by
  rw [fwdDiff_iter_eq_sum_shift]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ k ∈ range (r+1), (r.choose k:ℝ)*(r:ℝ)^m := by
            apply sum_le_sum
            intro k hk
            simp only [zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
              Int.cast_natCast,zero_add,nsmul_eq_mul,mul_one,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
              one_mul]
            rw [abs_of_nonneg (Nat.cast_nonneg (r.choose k) : 0 ≤ ((r.choose k):ℝ)),
                abs_of_nonneg (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (mem_range_succ_iff.mp hk)) m
       _ = _ := by
         rw [← sum_mul]
         congr 1
         exact_mod_cast Nat.sum_range_choose r

/-- A grid finite difference of any order is controlled by the coefficient
one-norm on the scaled variable. -/
theorem scaled_difference_signed (P : ℝ[X]) (M : ℝ) (r : ℕ) (hM : M ≠ 0) (small : (r:ℝ) ≤ |M|) :
    |((fwdDiff (1:ℝ))^[r] (fun t : ℝ => P.eval (t/M))) 0| ≤
      (∑ m ∈ range (P.natDegree+1), |P.coeff m|) * (2^r*(r/|M|)^r) := by
  have hp : 0 < |M| := abs_pos.mpr hM
  have expansion : (fun t : ℝ => P.eval (t/M)) =
      ∑ m ∈ range (P.natDegree+1), (P.coeff m/M^m) • (fun t : ℝ => t^m) := by
    funext t
    rw [P.eval_eq_sum_range' (Nat.lt_succ_self _)]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply sum_congr rfl
    intro m hm
    rw [div_pow]
    ring
  rw [expansion,fwdDiff_iter_finsetSum]
  simp only [Finset.sum_apply,fwdDiff_iter_const_smul,Pi.smul_apply,smul_eq_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro m hm
  by_cases short : m < r
  · rw [fwdDiff_iter_pow_eq_zero_of_lt short]
    simp
    positivity
  · rw [abs_mul,abs_div,abs_pow]
    calc _ ≤ |P.coeff m|/|M|^m*(2^r*(r:ℝ)^m) := by
              gcongr
              exact pow_diff_bound m r
         _ = |P.coeff m| * (2^r*(r/|M|)^m) := by rw [div_pow]; ring
         _ ≤ _ := by
              have hpow : ((r:ℝ)/|M|)^m ≤ ((r:ℝ)/|M|)^r :=
                pow_le_pow_of_le_one (by positivity) ((div_le_one hp).mpr small) (by omega)
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (abs_nonneg _)

end PierceDegree

namespace PierceDegree
open Finset
open scoped Nat

noncomputable def gridWeight (n i : ℕ) : ℝ :=
  ∏ k ∈ range n, if k+1=i then 1 else ((k+1:ℕ):ℝ)^2 / |((k+1:ℕ):ℝ)^2-(i:ℝ)^2|

private theorem weight_step (n i : ℕ) : gridWeight (n+1) i =
    gridWeight n i*(if n+1=i then 1 else ((n+1:ℕ):ℝ)^2/|((n+1:ℕ):ℝ)^2-(i:ℝ)^2|) := by
  simp [gridWeight, Finset.prod_range_succ]

private theorem weight_before (n i : ℕ) (lt : n < i) :
    gridWeight n i * ((i+n)!:ℝ) = (i:ℝ)*(n.factorial:ℝ)^2*((i-n-1)!:ℝ) := by
  induction n with
  | zero =>
    simp only [gridWeight,prod_range_zero,one_mul,Nat.add_zero,Nat.factorial_zero,Nat.cast_one,one_pow,mul_one,Nat.sub_zero]
    have eq : i = (i-1)+1 := by omega
    nth_rw 1 [eq]
    rw [Nat.factorial_succ]
    push_cast
    congr 1
    exact_mod_cast eq.symm
  | succ n ih =>
    have old := ih (by omega)
    have ds : i-n-1=(i-(n+1)-1)+1 := by omega
    have dv : ((i-n-1:ℕ):ℝ)=(i:ℝ)-(n+1) := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      push_cast
      ring
    have dv' : (0:ℝ) < i-(n+1) := by exact sub_pos.mpr (by exact_mod_cast lt)
    have sv : (0:ℝ) < i+n+1 := by positivity
    have ab : |((n+1:ℕ):ℝ)^2-(i:ℝ)^2| = ((i:ℝ)-(n+1))*(i+n+1) := by
      rw [abs_of_nonpos (by push_cast; nlinarith [mul_pos dv' sv])]
      push_cast
      ring
    rw [weight_step,if_neg (by omega),ab,show i+(n+1)=(i+n)+1 by omega,Nat.factorial_succ,
      Nat.factorial_succ]
    nth_rw 1 [ds] at old
    rw [Nat.factorial_succ] at old
    push_cast at old ⊢
    have st : ((i-(n+1)-1:ℕ):ℝ)+1=(i:ℝ)-(n+1) := by
      exact (by exact_mod_cast ds.symm : ((i-(n+1)-1:ℕ):ℝ)+1 = (i-n-1:ℕ)).trans dv
    rw [st] at old
    field_simp [ne_of_gt dv', ne_of_gt sv]
    linear_combination old

private theorem weight_after (n i : ℕ) (pos : 0 < i) (le : i ≤ n) :
    gridWeight n i * ((n-i)!:ℝ) * ((n+i)!:ℝ) = 2*(n.factorial:ℝ)^2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases current : n+1=i
    · subst i
      have old := weight_before n (n+1) (by omega)
      rw [weight_step,if_pos rfl,mul_one,Nat.sub_self,Nat.factorial_zero,Nat.cast_one,mul_one,
        show n+1+(n+1)=(n+1+n)+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
      simp only [show n+1-n-1=0 by omega, Nat.factorial_zero,Nat.cast_one,mul_one] at old
      push_cast at old ⊢
      linear_combination 2*(n+1:ℝ)*old
    · have hi : i ≤ n := by omega
      have old := ih hi
      have diff : 0 < (n:ℝ)+1-i := by exact sub_pos.mpr (by exact_mod_cast (show i<n+1 by omega))
      have plus : 0 < (n:ℝ)+1+i := by positivity
      have ab : |((n+1:ℕ):ℝ)^2-(i:ℝ)^2| = ((n:ℝ)+1-i)*(n+1+i) := by
        rw [abs_of_nonneg (by push_cast; nlinarith [mul_pos diff plus])]
        push_cast
        ring
      rw [weight_step,if_neg current,ab, show n+1-i=(n-i)+1 by omega,
        show n+1+i=(n+i)+1 by omega,Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ]
      push_cast
      rw [Nat.cast_sub hi]
      field_simp [diff.ne',plus.ne']
      linear_combination ((n:ℝ)+1-i)*((n:ℝ)+1+i)*old

private theorem factorial_midpoint (n i : ℕ) (hi : i ≤ n) :
    n.factorial^2 ≤ (n-i)!*(n+i)! := by
  have lo := Nat.choose_mul_factorial_mul_factorial hi
  have up := Nat.choose_mul_factorial_mul_factorial (show i ≤ n+i by omega)
  have up' : (n+i).choose i*i.factorial*n.factorial = (n+i)! := by simpa using up
  calc n.factorial^2 = (n.choose i*i.factorial*(n-i)!)*n.factorial := by rw [lo]; ring
       _ ≤ ((n+i).choose i*i.factorial*(n-i)!)*n.factorial := by
         gcongr
         omega
       _ = (n-i)!*(n+i)! := by rw [←up']; ring

theorem gridWeight_le_two (n i : ℕ) (pos : 0 < i) (hi : i ≤ n) : gridWeight n i ≤ 2 := by
  have w := weight_after n i pos hi
  have mid : (n.factorial:ℝ)^2 ≤ ((n-i)!:ℝ)*((n+i)!:ℝ) := by exact_mod_cast factorial_midpoint n i hi
  have po : 0 < ((n-i)!:ℝ)*((n+i)!:ℝ) := by positivity
  apply le_of_mul_le_mul_right (a:=((n-i)!:ℝ)*((n+i)!:ℝ)) _ po
  rw [← mul_assoc,w]
  linarith

end PierceDegree

namespace PierceDegree
open Finset Polynomial

noncomputable def gridNode (i : ℕ) : ℝ := -(i:ℝ)^2
noncomputable def gridBasis (d i : ℕ) : ℝ[X] := Lagrange.basis (range (d+1)) gridNode i

private theorem positive_numerator (s : Finset ℕ) (m : ℕ) :
    0 ≤ ((∏ j ∈ s, (X+C ((j:ℝ)^2)) : ℝ[X]).coeff m) := by
  induction s using Finset.induction_on generalizing m with
  | empty => simp only [prod_empty,coeff_one]; split <;> norm_num
  | insert a s ha ih =>
    rw [prod_insert ha, coeff_mul]
    apply sum_nonneg
    intro k hk
    apply mul_nonneg _ (ih _)
    rw [coeff_add,coeff_X,coeff_C]
    positivity

/-- Every basis numerator has nonnegative coefficients on the negative square grid. -/
theorem basis_mass (d i : ℕ) :
    (∑ m ∈ range ((gridBasis d i).natDegree+1), |(gridBasis d i).coeff m|) =
      |(gridBasis d i).eval 1| := by
  let s := (range (d+1)).erase i
  let N : ℝ[X] := ∏ j ∈ s, (X+C ((j:ℝ)^2))
  let c : ℝ := ∏ j ∈ s, (gridNode i-gridNode j)⁻¹
  have fac : gridBasis d i = C c * N := by
    rw [show C c = ∏ j ∈ s, (C ((gridNode i-gridNode j)⁻¹) : ℝ[X]) by unfold c; rw [map_prod]]
    simp [gridBasis,Lagrange.basis,Lagrange.basisDivisor,N,s,Finset.prod_mul_distrib,gridNode]
  rw [(gridBasis d i).eval_eq_sum_range' (Nat.lt_succ_self _) 1]
  simp only [one_pow,mul_one]
  conv_lhs => arg 2; intro m; rw [fac,coeff_C_mul,abs_mul,abs_of_nonneg (positive_numerator s m)]
  conv_rhs => arg 1; arg 2; intro m; rw [fac,coeff_C_mul]
  rw [← Finset.mul_sum,← Finset.mul_sum,abs_mul,abs_of_nonneg (sum_nonneg (fun m _ => positive_numerator s m))]

private noncomputable def inflation (n : ℕ) : ℝ :=
  ∏ k ∈ range n, (1 + 1 / ((k+1:ℕ):ℝ)^2)

private theorem inflation_bound_aux (n : ℕ) :
    inflation (n+1) ≤ 4*((n:ℝ)+1)/((n:ℝ)+2) := by
  induction n with
  | zero => norm_num [inflation,Finset.prod_range_succ]
  | succ n ih =>
    rw [show inflation (n+1+1)=inflation (n+1) * (1+1/((n+1+1:ℕ):ℝ)^2) by simp only [inflation, Finset.prod_range_succ]]
    push_cast
    have po : 0 < (n:ℝ)+1+1 := by positivity
    apply (mul_le_mul_of_nonneg_right ih (by positivity)).trans
    field_simp
    nlinarith

private theorem inflation_bound (n : ℕ) : inflation n ≤ 4 := by
  cases n with
  | zero => norm_num [inflation]
  | succ n =>
    apply (inflation_bound_aux n).trans
    rw [div_le_iff₀ (by positivity)]
    linarith

private noncomputable def kernelTerm (i k : ℕ) : ℝ :=
  if k=i then 1 else (1+(k:ℝ)^2)/|(k:ℝ)^2-(i:ℝ)^2|

private theorem eval_basis_prod (d i : ℕ) (hi : i ≤ d) :
    |(gridBasis d i).eval 1|=∏ k ∈ range (d+1), kernelTerm i k := by
  unfold gridBasis Lagrange.basis
  rw [Polynomial.eval_prod, Finset.abs_prod]
  unfold kernelTerm
  rw [← Finset.prod_erase_mul _ _ (show i ∈ range (d+1) from mem_range_succ_iff.mpr hi)]
  simp only [if_true,mul_one]
  apply prod_congr rfl
  intro k hk
  have ne := ne_of_mem_erase hk
  rw [if_neg ne]
  simp [Lagrange.basisDivisor,gridNode,abs_mul,abs_inv,abs_of_nonneg (show 0≤1+(k:ℝ)^2 by positivity),div_eq_inv_mul]
  left
  congr 1
  ring

private theorem pos_kernel (d i : ℕ) :
    (∏ k ∈ range d, kernelTerm i (k+1)) ≤ inflation d*gridWeight d i := by
  rw [inflation,gridWeight,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun _ _ => by unfold kernelTerm; split <;> positivity)
  intro k hk
  unfold kernelTerm
  obtain hit|miss := eq_or_ne (k+1) i
  · rw [if_pos hit,if_pos hit,mul_one]
    exact le_add_of_nonneg_right (by positivity)
  · rw [if_neg miss,if_neg miss]
    have po : (0:ℝ)<(k+1:ℕ) := by positivity
    have eq : (1+(k+1:ℕ)^2:ℝ)/|((k+1:ℕ):ℝ)^2-(i:ℝ)^2| =
        (1+1/((k+1:ℕ):ℝ)^2)*(((k+1:ℕ):ℝ)^2/|((k+1:ℕ):ℝ)^2-(i:ℝ)^2|) := by
      rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
      field_simp [ne_of_gt po]
      rw [add_comm]
    exact eq.le

private theorem gridWeight_zero (n : ℕ) : gridWeight n 0 = 1 := by
  unfold gridWeight
  apply Finset.prod_eq_one
  intro k hk
  have kp : (0:ℝ) < (k+1:ℕ) := by positivity
  simp
  positivity

private theorem eval_zero_le (d : ℕ) : |(gridBasis d 0).eval 1| ≤ 4 := by
  rw [eval_basis_prod d 0 (by omega), Finset.prod_range_succ']
  rw [show kernelTerm 0 0 = 1 by simp [kernelTerm],mul_one]
  exact (pos_kernel d 0).trans (by simpa [gridWeight_zero] using inflation_bound d)

private theorem eval_nonzero_le (d i : ℕ) (hi : i ≤ d) (pos : 0 < i) :
    |(gridBasis d i).eval 1| ≤ 8/(i:ℝ)^2 := by
  rw [eval_basis_prod d i hi, Finset.prod_range_succ']
  have k0 : kernelTerm i 0 = 1/(i:ℝ)^2 := by simp [kernelTerm, Nat.ne_of_lt pos,abs_of_nonneg (sq_nonneg (i:ℝ))]
  rw [k0,div_eq_mul_inv,one_mul,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (pos_kernel d i).trans
  have infl : 0 ≤ inflation d := by unfold inflation; exact prod_nonneg (fun _ _ => by positivity)
  calc _ ≤ inflation d*2 := mul_le_mul_of_nonneg_left (gridWeight_le_two d i pos hi) infl
       _ ≤ _ := by linarith [inflation_bound d]

private theorem inv_square_sum_aux (d : ℕ) :
    (∑ k ∈ range (d+1), 1/((k+1:ℕ):ℝ)^2) ≤ 2-1/((d+1:ℕ):ℝ) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Finset.sum_range_succ]
    apply (add_le_add ih (le_refl _)).trans
    push_cast
    field_simp
    nlinarith

/-- The total absolute coefficient mass of the negative-square Lagrange
basis is bounded independently of the degree. -/
theorem grid_mass_universal (d : ℕ) :
    (∑ i ∈ range (d+1), ∑ m ∈ range ((gridBasis d i).natDegree+1), |(gridBasis d i).coeff m|) ≤ 20 := by
  simp_rw [basis_mass]
  rw [Finset.sum_range_succ']
  have es : (∑ k ∈ range d, |(gridBasis d (k+1)).eval 1|) ≤ 8*∑ k ∈ range d, 1/((k+1:ℕ):ℝ)^2 := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro k hk
    simpa [div_eq_mul_inv] using eval_nonzero_le d (k+1) (mem_range.mp hk) (by omega)
  have isq : (∑ k ∈ range d, 1/((k+1:ℕ):ℝ)^2) ≤ 2 := by
    cases d with
    | zero => norm_num
    | succ d => exact (inv_square_sum_aux d).trans (sub_le_self _ (by positivity))
  linarith [eval_zero_le d]

end PierceDegree

namespace PierceDegree
open Finset Polynomial
open scoped fwdDiff

private theorem square_interpolation (P : ℝ[X]) (d : ℕ) (hd : P.natDegree ≤ d)
    (u M : ℝ) (hM : M ≠ 0) :
    (fun x : ℝ => P.eval (u+x)) = ∑ i ∈ range (d+1),
      (P.eval (u+M*gridNode i)) • (fun x : ℝ => (gridBasis d i).eval (x/M)) := by
  let nodes := Finset.range (d+1)
  let Q := P.comp (C u + C M * X)
  have nodes_inj : Set.InjOn gridNode (nodes : Set ℕ) := by
    intro i _ j _ e
    change -(i:ℝ)^2=-(j:ℝ)^2 at e
    have : (i:ℝ) = j := (sq_eq_sq₀ (by positivity) (by positivity)).mp (by linarith)
    exact_mod_cast this
  have deg1 : (C u + C M * X).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    exact max_le (by simp) (by simpa using natDegree_C_mul_le M (X : ℝ[X]))
  have small : Q.natDegree ≤ d :=
    (natDegree_comp_le).trans <| (Nat.mul_le_mul_left P.natDegree deg1).trans (by simpa using hd)
  have low : Q.degree < (nodes.card : WithBot ℕ) := by
    apply Q.degree_le_natDegree.trans_lt
    dsimp [nodes]
    rw [Finset.card_range]
    exact_mod_cast Nat.lt_succ_of_le small
  have polynomial := Lagrange.eq_interpolate (f := Q) nodes_inj low
  rw [Lagrange.interpolate_apply] at polynomial
  funext x
  have res := congrArg (fun f : ℝ[X] => f.eval (x/M)) polynomial
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Q,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X] at res
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have eq : u+M*(x/M)=u+x := by field_simp
  rw [eq] at res
  exact res

/-- A constant independent of the degree, from sampling at the d+1 points
u, u−M, u−4M, …, u−d²M. -/
theorem square_grid_difference_signed (P : ℝ[X]) (d r : ℕ) (hd : P.natDegree ≤ d)
    (u M B : ℝ) (hM : M ≠ 0) (hr : (r:ℝ) ≤ |M|) (hB : 0 ≤ B)
    (sample : ∀ i ≤ d, |P.eval (u+M*gridNode i)| ≤ B) :
    |((fwdDiff (1:ℝ))^[r] (fun x : ℝ => P.eval (u+x))) 0| ≤
      20*B*(2^r*(r/|M|)^r) := by
  let W := (2:ℝ)^r*(r/|M|)^r
  have wPos : 0 ≤ W := by dsimp [W]; positivity
  rw [square_interpolation P d hd u M hM,fwdDiff_iter_finsetSum]
  simp only [Finset.sum_apply,fwdDiff_iter_const_smul,Pi.smul_apply,smul_eq_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ i ∈ range (d+1), ((∑ m ∈ range ((gridBasis d i).natDegree+1), |(gridBasis d i).coeff m|)*B)*W := by
            apply sum_le_sum
            intro i hi
            rw [abs_mul]
            have small := scaled_difference_signed (gridBasis d i) M r hM hr
            calc _ ≤ B*((∑ m ∈ range ((gridBasis d i).natDegree+1), |(gridBasis d i).coeff m|)*W) :=
                    mul_le_mul (sample i (mem_range_succ_iff.mp hi)) small (abs_nonneg _) hB
                 _ = _ := by ring
       _ = (∑ i ∈ range (d+1), ∑ m ∈ range ((gridBasis d i).natDegree+1), |(gridBasis d i).coeff m|)*B*W := by
            rw [← Finset.sum_mul,← Finset.sum_mul]
       _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (grid_mass_universal d) hB) wPos

theorem square_grid_difference (P : ℝ[X]) (d r : ℕ) (hd : P.natDegree ≤ d)
    (u M B : ℝ) (hM : 0 < M) (hr : (r:ℝ) ≤ M) (hB : 0 ≤ B)
    (sample : ∀ i ≤ d, |P.eval (u+M*gridNode i)| ≤ B) :
    |((fwdDiff (1:ℝ))^[r] (fun x : ℝ => P.eval (u+x))) 0| ≤
      20*B*(2^r*(r/M)^r) := by
  simpa only [abs_of_pos hM] using square_grid_difference_signed P d r hd u M B hM.ne'
    (by rwa [abs_of_pos hM]) hB sample

end PierceDegree

namespace PierceDegree
open Finset

private theorem choose_order (s r : ℕ) :
    (s.choose r:ℝ)*(r:ℝ)^r ≤ (3*(s:ℝ))^r := by
  have fact : (r:ℝ)^r ≤ (3:ℝ)^r*(r.factorial:ℝ) := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < (r.factorial:ℝ))).mp
    apply (Real.pow_div_factorial_le_exp (r:ℝ) (Nat.cast_nonneg r) r).trans
    rw [← mul_one (r:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have caps : (r.factorial:ℝ)*(s.choose r:ℝ) ≤ (s:ℝ)^r := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose s r) ▸ Nat.descFactorial_le_pow s r
  calc _ ≤ (s.choose r:ℝ)*((3:ℝ)^r*(r.factorial:ℝ)) := mul_le_mul_of_nonneg_left fact (by positivity)
       _ = 3^r*((r.factorial:ℝ)*(s.choose r:ℝ)) := by ring
       _ ≤ 3^r*(s:ℝ)^r := mul_le_mul_of_nonneg_left caps (by positivity)
       _ = _ := (mul_pow _ _ _).symm

private theorem product_order (s r : ℕ) (M B : ℝ) (hB : 0 ≤ B) (hM : 0 < M) :
    (2:ℝ)^r*(s.choose r:ℝ)*(20*B*(2^r*(r/M)^r)) ≤ 20*B*(12*s/M)^r := by
  have eq : (4:ℝ)^r = 2^r*2^r := by rw [←mul_pow]; norm_num
  have tr : (3*(s:ℝ))^r*(4:ℝ)^r=(12*(s:ℝ))^r := by rw [←mul_pow]; ring
  calc _ = ((s.choose r:ℝ)*(r:ℝ)^r)*((4:ℝ)^r/M^r)*(20*B) := by rw [div_pow,eq]; ring
       _ ≤ (3*(s:ℝ))^r*((4:ℝ)^r/M^r)*(20*B) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_right (choose_order s r) (by positivity)
       _ = _ := by rw [div_pow,←tr]; ring

/-- The binomially weighted sum of quotient differences consumes at most half
the current quotient when the grid scale exceeds the derivative order by 2048. -/
theorem weight_sum_le (D : ℕ → ℝ) (s K : ℕ) (M B : ℝ) (sK : s ≤ K) (hK : 0 < K)
    (scale : (2048:ℝ)*K ≤ M) (hB : 0 ≤ B)
    (change : ∀ r < s, |D (r+1)| ≤ 20*B*(2^(r+1)*(((r+1:ℕ):ℝ)/M)^(r+1))) :
    (∑ r ∈ range s, (2:ℝ)^(r+1)*(s.choose (r+1):ℝ)*|D (r+1)|) ≤ B/2 := by
  have kpos : (0:ℝ)<K := by exact_mod_cast hK
  have Mpos : 0 < M := by linarith
  let t := 12*(s:ℝ)/M
  have tp : 0 ≤ t := by dsimp [t]; positivity
  have tiny : t ≤ 1/128 := by
    dsimp [t]
    rw [div_le_iff₀ Mpos]
    have : (s:ℝ) ≤ K := by exact_mod_cast sK
    linarith
  have half : t ≤ 1/2 := by linarith
  have small (r : ℕ) : t^(r+1) ≤ (1/2:ℝ)^r*(1/128) := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ tp half r) tiny tp (by positivity)
  calc _ ≤ ∑ r ∈ range s, (20*B*(1/128))*(1/2:ℝ)^r := by
            apply sum_le_sum
            intro r hr
            have prod := product_order s (r+1) M B hB Mpos
            calc _ ≤ _ := mul_le_mul_of_nonneg_left (change r (mem_range.mp hr)) (by positivity)
                 _ ≤ 20*B*t^(r+1) := prod
                 _ ≤ 20*B*((1/2:ℝ)^r*(1/128)) := mul_le_mul_of_nonneg_left (small r) (by positivity)
                 _ = _ := by ring
       _ = (20*B*(1/128))*∑ r ∈ range s, (1/2:ℝ)^r := by rw [Finset.mul_sum]
       _ ≤ (20*B*(1/128))*2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le s) (by positivity)
       _ ≤ _ := by linarith

end PierceDegree

namespace PierceDegree
open Finset Polynomial OMA.PierceSmooth
open scoped fwdDiff

/-- Relate integer differences on an orbit to polynomial differences over the reals. -/
private theorem diff_eval {P : ℝ[X]} {q : ℕ → ℤ} {N : ℕ}
    (digits : ∀ i < N, (q i : ℝ) = P.eval (i:ℝ)) (k j : ℕ) (inside : j+k < N) :
    (diff q k j : ℝ) = ((fwdDiff (1 : ℝ))^[k] P.eval) j := by
  induction k generalizing j with
  | zero => exact digits j (by omega)
  | succ k ih =>
    rw [diff, Int.cast_sub, ih (j+1) (by omega), ih j (by omega)]
    simp only [Function.iterate_succ_apply', fwdDiff, Nat.cast_add, Nat.cast_one]

private theorem window_order {P : ℝ[X]} {q : ℕ → ℤ} {N : ℕ}
    (digits : ∀ i < N, (q i : ℝ) = P.eval (i:ℝ)) {k j : ℕ}
    (large : P.natDegree < k) (inside : j+k < N) : diff q k j = 0 := by
  have eq := diff_eval digits k j inside
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt large] at eq
  change (diff q k j : ℝ) = (0:ℝ) at eq
  exact_mod_cast eq

private theorem top_order {P : ℝ[X]} {q : ℕ → ℤ} {N : ℕ}
    (digits : ∀ i < N, (q i : ℝ) = P.eval (i:ℝ)) (hd : 0 < P.natDegree) {j : ℕ}
    (inside : j+P.natDegree < N) : diff q P.natDegree j ≠ 0 := by
  have eq := diff_eval digits P.natDegree j inside
  rw [Polynomial.fwdDiff_iter_degree_eq_factorial] at eq
  have hn : P ≠ 0 := by rintro rfl; simp at hd
  have nz := (Polynomial.leadingCoeff_ne_zero.mpr hn)
  intro h
  simp only [h, Int.cast_zero, Pi.smul_apply, smul_eq_mul] at eq
  have : (0 : ℝ) < (P.natDegree.factorial : ℕ) := by positivity
  have z : (0 : ℝ) = P.leadingCoeff*(P.natDegree.factorial : ℕ) := eq
  exact (mul_ne_zero nz this.ne') z.symm

private theorem past_grid_change (P : ℝ[X]) (q : ℕ → ℤ) (d j r M N : ℕ)
    (degree : P.natDegree ≤ d) (step : 0 < M) (order : r ≤ M)
    (past : M*d^2 ≤ j) (inside : j+r < N)
    (digits : ∀ i < N, (q i : ℝ) = P.eval (i:ℝ))
    (positive : ∀ i < N, 0 ≤ q i)
    (mono : ∀ i k, i ≤ k → k < N → q i ≤ q k) :
    |(diff q r j:ℝ)| ≤ 20*(q j:ℝ)*(2^r*((r:ℝ)/M)^r) := by
  have ja : j < N := by omega
  have samples (i : ℕ) (hi : i ≤ d) : |P.eval ((j:ℝ)+M*gridNode i)| ≤ q j := by
    have sub : M*i^2 ≤ j := (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hi 2)).trans past
    have idx : j-M*i^2 < N := (Nat.sub_le _ _).trans_lt ja
    have D := digits (j-M*i^2) idx
    rw [Nat.cast_sub sub] at D
    push_cast at D
    rw [show (j:ℝ)+M*gridNode i=(j:ℝ)-M*(i:ℝ)^2 by unfold gridNode; ring,←D,
      abs_of_nonneg (by exact_mod_cast positive _ idx)]
    exact_mod_cast mono _ _ (Nat.sub_le ..) ja
  have h := square_grid_difference P d r degree (j:ℝ) M (q j) (by exact_mod_cast step)
    (by exact_mod_cast order) (by exact_mod_cast positive j ja) samples
  have commute := fwdDiff_iter_comp_add (1:ℝ) P.eval (j:ℝ) r 0
  have eq : ((fwdDiff (1:ℝ))^[r] (fun x : ℝ => P.eval ((j:ℝ)+x))) 0 = (diff q r j : ℝ) := by
    rw [diff_eval digits r j inside]
    simpa [add_comm] using commute
  rwa [eq] at h

theorem uniform_polynomial_block (d : ℕ) (degree_pos : 0 < d)
    (P : ℝ[X]) (q x : ℕ → ℤ) (a : ℤ) (B N : ℕ)
    (deg : P.natDegree = d) (digits : ∀ i < N, (q i : ℝ) = P.eval (i:ℝ))
    (positive : ∀ i < N, 0 ≤ q i) (strict : ∀ i j, i < j → j < N → q i < q j)
    (height : ∀ i < N, 0 < x i ∧ x i ≤ B)
    (rec : ∀ i < N, q i*x i + x (i+1) = a) :
    N ≤ (2048*d^2+d+10)*(Nat.log 2 B+1) := by
  let K := Nat.log 2 B+1
  let M := 2048*K
  let L := M*d^2+8
  have Kpos : 0 < K := Nat.zero_lt_succ _
  have Mpos : 0 < M := by dsimp [M]; positivity
  have monotone' (i j : ℕ) (ij : i ≤ j) (jN : j < N) : q i ≤ q j := by
    rcases ij.eq_or_lt with rfl | h
    · rfl
    · exact (strict i j h jN).le
  have lower (j : ℕ) (hj : j < N) : (j:ℤ) ≤ q j := by
    induction j with
    | zero => exact positive _ hj
    | succ j ih =>
      have h := strict j (j+1) (by omega) hj
      have prev := ih (by omega)
      push_cast
      omega
  by_contra! long
  change (2048*d^2+d+10)*K < N at long
  have room : L+(d+2)*K < N := by
    have eq : (2048*d^2+d+10)*K = M*d^2+(d+2)*K+8*K := by dsimp [M]; ring
    dsimp [L]
    omega
  have smooth (k : ℕ) (cap : k < K) (j : ℕ) (lo : L ≤ j) (win : j+2*(k+1)<N) :
      4+variation q k j ≤ q j := by
    have ja : j < N := by omega
    have past : M*d^2 ≤ j := by dsimp [L] at lo; omega
    have large : (8:ℤ) ≤ q j := (show (8:ℤ) ≤ j by dsimp [L] at lo; exact_mod_cast (show 8≤j by omega)).trans (lower j ja)
    have small (r : ℕ) (rr : r < k+1) := past_grid_change P q d j (r+1) M N deg.le Mpos
      (by dsimp [M]; omega) past (by omega) digits positive monotone'
    have bound := weight_sum_le (fun t => (diff q t j:ℝ)) (k+1) K M (q j)
      (by omega) Kpos (by dsimp [M]; push_cast; rfl) (by exact_mod_cast positive j ja) small
    have twice : 2*variation q k j ≤ q j := by
      unfold variation
      have current : 2*((∑ r ∈ range (k+1), (2:ℝ)^(r+1)*((k+1).choose (r+1):ℝ)*|(diff q (r+1) j:ℝ)|)) ≤ (q j:ℝ) := by linarith
      exact_mod_cast current
    omega
  have zero := smooth_polynomial_exponential x q a (B:ℤ) d L N K degree_pos rec
    (fun i hi => (height i hi).1) (fun i hi => (height i hi).2)
    (fun i _ hi => window_order digits (by omega) (by omega))
    (fun i hi => by rw [←deg]; exact top_order digits (by omega) (by omega)) smooth room
  have low : 2^K ≤ B := by exact_mod_cast zero
  exact (Nat.lt_pow_succ_log_self (b := 2) (by decide) B).not_ge low

open OMA.S_opg_a_discrete_iteration_related_to_pierce_expansions
open OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1_H2_R1

/-- Uniform in the degree of the polynomial, the dividend, the offset and all coefficients. -/
theorem uniform_quotient_block (d : ℕ) (hd : 0 < d) (a b u N : ℕ) (P : ℝ[X])
    (fits : u+N ≤ pierceLength a b) (deg : P.natDegree = d)
    (values : ∀ i < N, ((a / (((a % ·)^[u+i]) b) : ℕ) : ℝ) = P.eval (i:ℝ)) :
    N ≤ (2048*d^2+d+10)*(Nat.log 2 (((a % ·)^[u]) b) + 1) := by
  let x (j : ℕ) := ((a % ·)^[u+j]) b
  let q (j : ℕ) := a / x j
  have pos (j : ℕ) (hj : j < N) : 0 < x j := remainder_pos a b (u+j) (by omega)
  have succ (j : ℕ) : x (j+1) = a % x j := by
    change ((a % ·)^[u+(j+1)]) b = a % (((a % ·)^[u+j]) b)
    rw [← Nat.add_assoc]; exact remainder_succ a b (u+j)
  have division (j : ℕ) : q j * x j + x (j+1) = a := by
    rw [succ]
    simpa [q, Nat.mul_comm] using Nat.div_add_mod a (x j)
  have bounded (j : ℕ) (hj : j < N) : x j ≤ x 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [succ]; exact (Nat.mod_lt _ (pos j (by omega))).le.trans (ih (by omega))
  have increasing (j : ℕ) (hj : j+1 < N) : q j < q (j+1) := by
    apply (Nat.le_div_iff_mul_le (pos _ hj)).2
    have dec : x (j+1) ≤ x j := by rw [succ]; exact (Nat.mod_lt _ (pos _ (by omega))).le
    calc (q j+1)*x (j+1) = q j*x (j+1) + x (j+1) := by ring
         _ ≤ q j*x j + x (j+1) := Nat.add_le_add_right (Nat.mul_le_mul_left _ dec) _
         _ = a := division j
  have all_pairs (i j : ℕ) (ij : i<j) (jN : j<N) : q i < q j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases eq : i = j
      · subst i; exact increasing j jN
      · exact (ih (by omega) (by omega)).trans (increasing j jN)
  have result := uniform_polynomial_block d hd P (fun i => (q i:ℤ)) (fun i => (x i:ℤ)) a (x 0) N deg
    (fun i hi => by rw [Int.cast_natCast]; exact values i hi)
    (fun i _ => Int.natCast_nonneg _)
    (fun i j ij jN => by exact_mod_cast all_pairs i j ij jN)
    (fun i hi => ⟨by exact_mod_cast pos i hi, by exact_mod_cast bounded i hi⟩)
    (fun i _ => by exact_mod_cast division i)
  simpa [x] using result

end PierceDegree

namespace PierceDegree

open Polynomial Finset
open OMA.S_opg_a_discrete_iteration_related_to_pierce_expansions
open OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1_H2_R1

end PierceDegree

namespace OMA.PierceSmooth
open Finset

private theorem top_exists (f : ℕ → ℤ) (K R : ℕ) (h : Flat f K 0 R) (start : f 0 ≠ 0) :
    ∃ d < K, Flat f (d+1) 0 R ∧ ∀ i, i+d ≤ R → diff f d i ≠ 0 := by
  classical
  let e : ∃ k, Flat f k 0 R := ⟨K,h⟩
  let m := Nat.find e
  have vanish : Flat f m 0 R := Nat.find_spec e
  have small : m ≤ K := Nat.find_min' e h
  have nz : m ≠ 0 := by
    intro z
    rw [z] at vanish
    exact start (vanish 0 (by omega) (by omega))
  obtain ⟨d,eq⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have fzero : Flat f (d+1) 0 R := by change Flat f d.succ 0 R; rwa [←eq]
  have nonzero : ¬Flat f d 0 R := Nat.find_min e (show d < m by omega)
  have same (i : ℕ) (hi : i+d ≤ R) : diff f d i = diff f d 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have eqv := fzero i (by omega) (by omega)
      change diff f d (i+1) - diff f d i = 0 at eqv
      exact (sub_eq_zero.mp eqv).trans (ih (by omega))
  refine ⟨d,by omega,fzero,?_⟩
  intro i hi z
  apply nonzero
  intro j _ hj
  exact (same j hj).trans ((same i hi).symm.trans z)

/-- A division equation with increasing quotients rules out simultaneous
finite-difference vanishing of the two integer sequences on one long window. -/
theorem no_double_flat (x q : ℕ → ℤ) (a : ℤ) (K R : ℕ)
    (room : 2*K+1 ≤ R) (rec : ∀ i ≤ R, q i*x i+x (i+1)=a)
    (xp : x 0 ≠ 0) (qp : q 0 ≠ 0) (rise : q 0 < q 1)
    (xf : Flat x K 0 R) (qf : Flat q K 0 R) : False := by
  obtain ⟨d,dk,qvan,qtop⟩ := top_exists q K R qf qp
  obtain ⟨e,ek,xvan,xtop⟩ := top_exists x K R xf xp
  have dpos : 0 < d := by
    by_contra! bad
    have dz : d=0 := by omega
    subst d
    have z := qvan 0 (by omega) (by omega)
    change q 1-q 0=0 at z
    omega
  obtain ⟨b,db⟩ := Nat.exists_eq_succ_of_ne_zero dpos.ne'
  subst d
  let k := b+e
  have eorder : k+1 ≥ e+1 := by dsimp [k]; omega
  have eqn := orbit_difference x q a (R+1) k 0 (fun i hi => rec i (by omega)) (by dsimp [k]; omega)
  rw [flat_higher xvan (k+1) eorder 0 (by omega) (by dsimp [k]; omega),
      flat_higher xvan (k+1) eorder (0+1) (by omega) (by dsimp [k]; omega),
      mul_zero,zero_add,zero_add] at eqn
  rw [Finset.sum_eq_single b] at eqn
  · have nz1 := qtop 0 (by omega)
    have nz2 := xtop (0+b+1) (by omega)
    have bin : (0:ℤ) < (k+1).choose (b+1) := by exact_mod_cast Nat.choose_pos (by dsimp [k]; omega : b+1≤k+1)
    rw [show k-b=e by dsimp [k]; omega] at eqn
    exact (mul_ne_zero (mul_ne_zero bin.ne' nz1) nz2) eqn
  · intro r hr ne
    have lim := mem_range.mp hr
    by_cases low : r < b
    · have z := flat_higher xvan (k-r) (by dsimp [k]; omega) (0+r+1) (by omega) (by dsimp [k] at *; omega)
      rw [z,mul_zero]
    · have z := flat_higher qvan (r+1) (by omega) 0 (by omega) (by dsimp [k] at *; omega)
      rw [z,mul_zero,zero_mul]
  · exact fun h => False.elim (h (mem_range.mpr (by dsimp [k]; omega)))

theorem reversed_difference (x q : ℕ → ℤ) (a : ℤ) (N k j : ℕ)
    (rec : ∀ i < N, q i*x i + x (i+1) = a) (inside : j+k+1 < N) :
    x j*diff q (k+1) j + diff x (k+1) (j+1) +
      (∑ r ∈ Finset.range (k+1), ((k+1).choose (r+1) : ℤ)*
        diff x (r+1) j * diff q (k-r) (j+r+1)) = 0 := by
  have h := diff_congr (f := x*q+(fun i => x (i+1))) (g := fun _ => a) (k+1) j
    (fun i _ hi => by change x i*q i+x (i+1)=a; rw [mul_comm]; exact rec i (by omega))
  rw [diff_constant, diff_add, diff_shift, product_difference, Finset.sum_range_succ'] at h
  simpa only [Nat.choose_zero_right, Nat.cast_one, one_mul, diff, Nat.sub_zero,
    Nat.add_zero, Nat.add_sub_add_right, Nat.add_assoc, add_comm, add_left_comm, add_assoc] using h

/-- Smoothness of the remainders contracts differences of the quotients.
Here the shifted term in the division equation is also a remainder. -/
theorem quotient_contraction (x q : ℕ → ℤ) (a B : ℤ) (N K : ℕ) (Btwo : 2 ≤ B)
    (rec : ∀ i < N, q i*x i+x (i+1)=a)
    (bound : ∀ i < N, |q i| ≤ B) (xp : ∀ i < N, 0 < x i)
    (decr : ∀ i, i+1 < N → x (i+1) ≤ x i)
    (smooth : ∀ k < K, ∀ j, j+2*(k+1) < N → 2*variation x k j ≤ x j) :
    ∀ k ≤ K, ∀ j, j+2*k+1 < N → (2:ℤ)^k*|diff q k j| ≤ B := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro cap j inside
    cases k with
    | zero => simpa [diff] using bound j (by omega)
    | succ k =>
      let w (r : ℕ) := (2:ℤ)^(r+1)*((k+1).choose (r+1):ℤ)*|diff x (r+1) j|
      let t (r : ℕ) := ((k+1).choose (r+1):ℤ)*diff x (r+1) j*diff q (k-r) (j+r+1)
      have positive (r : ℕ) : 0 ≤ w r := by dsimp [w]; positivity
      have support (r : ℕ) (hr : r ∈ range (k+1)) : (2:ℤ)^(k+1)*|t r| ≤ w r*B := by
        have small := mem_range.mp hr
        have step := ih (k-r) (by omega) (by omega) (j+r+1) (by omega)
        apply le_trans _ (mul_le_mul_of_nonneg_left step (positive r))
        rw [show k+1=(r+1)+(k-r) by omega,pow_add]
        dsimp [t,w]
        rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
        exact le_of_eq (by ring)
      have S : (2:ℤ)^(k+1)*∑ r ∈ range (k+1), |t r| ≤ variation x k j*B := by
        rw [Finset.mul_sum,variation,Finset.sum_mul]
        exact sum_le_sum support
      have tail : (2:ℤ)^(k+1)*|diff x (k+1) (j+1)| ≤ x j := by
        let ws (r : ℕ) := (2:ℤ)^(r+1)*((k+1).choose (r+1):ℤ)*|diff x (r+1) (j+1)|
        have term := Finset.single_le_sum (f:=ws) (fun r (_ : r ∈ range (k+1)) => by dsimp [ws]; positivity)
          (show k ∈ range (k+1) from self_mem_range_succ _)
        change ws k ≤ variation x k (j+1) at term
        simp only [ws,Nat.choose_self,Nat.cast_one,mul_one] at term
        have top := smooth k (by omega) (j+1) (by omega)
        have dec := decr j (by omega)
        have nonneg : 0 ≤ variation x k (j+1) := by unfold variation; exact sum_nonneg (fun _ _ => by positivity)
        omega
      have original := reversed_difference x q a N k j rec (by omega)
      have eq : x j*diff q (k+1) j = -diff x (k+1) (j+1)-∑ r ∈ range (k+1),t r := by
        change x j*diff q (k+1) j+diff x (k+1) (j+1)+(∑ r ∈ range (k+1),t r)=0 at original
        linarith
      have tri : x j*|diff q (k+1) j| ≤ |diff x (k+1) (j+1)| + ∑ r ∈ range (k+1),|t r| := by
        rw [←abs_of_pos (xp j (by omega)),←abs_mul,eq]
        exact (abs_sub ..).trans (add_le_add (by simp) (Finset.abs_sum_le_sum_abs _ _))
      have absx : 0 ≤ x j := (xp j (by omega)).le
      have svar := smooth k (by omega) j (by omega)
      have sub : (2:ℤ)*(variation x k j*B) ≤ x j*B := by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right svar (by omega)
      have hxb := mul_le_mul_of_nonneg_left Btwo absx
      apply le_of_mul_le_mul_left (a:=x j) _ (xp j (by omega))
      calc _ = (2:ℤ)^(k+1)*(x j*|diff q (k+1) j|) := by ring
           _ ≤ (2:ℤ)^(k+1)*(|diff x (k+1) (j+1)| + ∑ r ∈ range (k+1),|t r|) :=
              mul_le_mul_of_nonneg_left tri (by positivity)
           _ ≤ _ := by rw [mul_add]; nlinarith only [S,tail,sub,hxb]

end OMA.PierceSmooth

namespace PierceDegree
open Finset Polynomial OMA.PierceSmooth
open scoped fwdDiff

private theorem future_change (P : ℝ[X]) (x : ℕ → ℤ) (d j r M N : ℕ)
    (degree : P.natDegree ≤ d) (step : 0 < M) (order : r ≤ M)
    (future : j+M*d^2 < N) (inside : j+r < N)
    (values : ∀ i < N, (x i : ℝ) = P.eval (i:ℝ))
    (positive : ∀ i < N, 0 < x i)
    (mono : ∀ i k, i ≤ k → k < N → x k ≤ x i) :
    |(diff x r j:ℝ)| ≤ 20*(x j:ℝ)*(2^r*((r:ℝ)/M)^r) := by
  have ja : j < N := by omega
  have samples (i : ℕ) (hi : i ≤ d) : |P.eval ((j:ℝ)+(-(M:ℝ))*PierceDegree.gridNode i)| ≤ x j := by
    have lim : j+M*i^2 < N := (Nat.add_le_add_left (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hi 2)) j).trans_lt future
    have D := values (j+M*i^2) lim
    push_cast at D
    rw [show (j:ℝ)+(-(M:ℝ))*PierceDegree.gridNode i=(j:ℝ)+M*(i:ℝ)^2 by unfold PierceDegree.gridNode; ring,←D,
      abs_of_pos (by exact_mod_cast positive _ lim)]
    exact_mod_cast mono j (j+M*i^2) (by omega) lim
  have sz : |(-(M:ℝ))|=(M:ℝ) := by rw [abs_neg,abs_of_nonneg (by positivity)]
  have h := square_grid_difference_signed P d r degree (j:ℝ) (-(M:ℝ)) (x j) (by exact neg_ne_zero.mpr (by exact_mod_cast step.ne'))
    (by rw [sz]; exact_mod_cast order) (by exact_mod_cast (positive j ja).le) samples
  rw [sz] at h
  have commute := fwdDiff_iter_comp_add (1:ℝ) P.eval (j:ℝ) r 0
  have eq : ((fwdDiff (1:ℝ))^[r] (fun t : ℝ => P.eval ((j:ℝ)+t))) 0 = (diff x r j : ℝ) := by
    rw [diff_eval values r j inside]
    simpa [add_comm] using commute
  rwa [eq] at h

/-- A block in which the remainders form a polynomial is bounded by the
squared degree times the logarithm of the largest quotient. -/
theorem remainder_polynomial_block (d : ℕ) (P : ℝ[X]) (x q : ℕ → ℤ) (a : ℤ) (B N : ℕ)
    (degree : P.natDegree ≤ d) (values : ∀ i < N, (x i:ℝ)=P.eval (i:ℝ))
    (Btwo : 2 ≤ B) (qb : ∀ i < N, |q i| ≤ B) (qp : q 0 ≠ 0) (rise : q 0 < q 1)
    (xp : ∀ i < N, 0<x i) (decr : ∀ i k, i ≤ k → k < N → x k ≤ x i)
    (rec : ∀ i < N, q i*x i+x (i+1)=a) :
    N ≤ (2048*d^2+3*d+8)*(Nat.log 2 B+1) := by
  let K := Nat.log 2 B+1
  let M := 2048*K
  let R := K+d+1
  let T := 3*R+5
  have kp : 0 < K := Nat.zero_lt_succ _
  have mp : 0 < M := by dsimp [M]; positivity
  by_contra! long
  change (2048*d^2+3*d+8)*K < N at long
  have Ktwo : 2 ≤ K := by
    have h := Nat.log_pos (b:=2) (by decide) Btwo
    dsimp [K]
    omega
  have room : T+M*d^2 < N := by
    dsimp [T,R,M]
    nlinarith [Nat.mul_le_mul_left (3*d+5) Ktwo]
  have tn : T ≤ N := by omega
  have smooth (k : ℕ) (kk : k < K) (j : ℕ) (win : j+2*(k+1) < T) :
      2*variation x k j ≤ x j := by
    have inside : j < N := by omega
    have h (r : ℕ) (rr : r<k+1) := future_change P x d j (r+1) M N degree mp
        (by dsimp [M]; omega) (by omega) (by omega) values xp decr
    have b := PierceDegree.weight_sum_le (fun t => (diff x t j:ℝ)) (k+1) K M (x j)
      (by omega) kp (by dsimp [M]; push_cast; rfl) (by exact_mod_cast (xp j inside).le) h
    have c : 2*((∑ r ∈ range (k+1), (2:ℝ)^(r+1)*((k+1).choose (r+1):ℝ)*|(diff x (r+1) j:ℝ)|)) ≤ (x j:ℝ) := by linarith
    unfold variation
    exact_mod_cast c
  have fl : Flat q K 0 (2*R+1) := by
    intro j _ lim
    have c := OMA.PierceSmooth.quotient_contraction x q a B T K (by exact_mod_cast Btwo)
      (fun i hi => rec i (by omega)) (fun i hi => qb i (by omega)) (fun i hi => xp i (by omega))
      (fun i hi => decr i (i+1) (by omega) (by omega)) smooth K le_rfl j
      (by dsimp [T,R] at *; omega)
    by_contra nz
    have p : 1 ≤ |diff q K j| := by have := abs_pos.mpr nz; omega
    have bound := mul_le_mul_of_nonneg_left p (show 0 ≤ (2:ℤ)^K by positivity)
    rw [mul_one] at bound
    have large : (B:ℤ) < (2:ℤ)^K := by exact_mod_cast Nat.lt_pow_succ_log_self (b:=2) (by decide) B
    omega
  apply OMA.PierceSmooth.no_double_flat x q a R (2*R+1) le_rfl
    (fun i hi => rec i (by dsimp [T,R] at *; omega)) (xp 0 (by dsimp [T,R] at *; omega)).ne' qp rise
  · intro i _ hi
    exact window_order values (by dsimp [R]; omega) (by dsimp [T,R] at *; omega)
  · exact OMA.PierceSmooth.flat_higher fl R (by dsimp [R]; omega)

open OMA.S_opg_a_discrete_iteration_related_to_pierce_expansions
open OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1_H2_R1

/-- Uniform in the coefficients and degree, using only the largest actual
quotient on the block (or 2 when it is smaller). -/
theorem actual_remainder_polynomial_bound (a b u N d : ℕ) (P : ℝ[X]) (hba : b ≤ a)
    (fits : u+N ≤ pierceLength a b) (degree : P.natDegree ≤ d)
    (values : ∀ i < N, (((((a % ·)^[u+i]) b) : ℕ) : ℝ)=P.eval (i:ℝ)) :
    N ≤ (2048*d^2+3*d+8)*(Nat.log 2 (max 2 (a / (((a % ·)^[u+(N-1)]) b)))+1) := by
  let x (j : ℕ) := ((a % ·)^[u+j]) b
  let q (j : ℕ) := a/x j
  let B := max 2 (q (N-1))
  change N ≤ (2048*d^2+3*d+8)*(Nat.log 2 B+1)
  by_cases short : N ≤ 1
  · nlinarith [Nat.zero_le (Nat.log 2 B),Nat.zero_le d]
  have pos (i : ℕ) (hi : i < N) : 0 < x i := remainder_pos a b (u+i) (by omega)
  have succ (i : ℕ) : x (i+1) = a%x i := by
    change ((a % ·)^[u+(i+1)]) b = a % (((a % ·)^[u+i]) b)
    rw [←Nat.add_assoc]
    exact remainder_succ a b (u+i)
  have dec (i k : ℕ) (le : i ≤ k) (hk : k < N) : x k ≤ x i := by
    induction k, le using Nat.le_induction with
    | base => rfl
    | succ k _ ih =>
      rw [succ]
      exact (Nat.mod_lt _ (pos k (by omega))).le.trans (ih (by omega))
  have leA (j : ℕ) : x j ≤ a := by
    dsimp [x]
    cases h : u+j with
    | zero => simpa using hba
    | succ e => rw [remainder_succ]; exact Nat.mod_le _ _
  have div (i : ℕ) : q i*x i+x (i+1)=a := by
    rw [succ]
    simpa [q,Nat.mul_comm] using Nat.div_add_mod a (x i)
  have qpos : 0 < q 0 := Nat.div_pos (leA 0) (pos 0 (by omega))
  have qrise : q 0 < q 1 := by
    apply (Nat.le_div_iff_mul_le (pos 1 (by omega))).mpr
    calc (q 0+1)*x 1 = q 0*x 1+x 1 := by ring
         _ ≤ q 0*x 0+x 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ (dec 0 1 (by omega) (by omega))) _
         _ = a := div 0
  have bound (i : ℕ) (hi : i<N) : q i ≤ B := by
    apply le_trans _ (le_max_right _ _)
    exact Nat.div_le_div_left (dec i (N-1) (by omega) (by omega)) (pos (N-1) (by omega))
  apply remainder_polynomial_block d P (fun i => (x i:ℤ)) (fun i => (q i:ℤ)) a B N degree
    (fun i hi => by rw [Int.cast_natCast]; exact values i hi) (le_max_left _ _)
    (fun i hi => by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast bound i hi)
    (by exact_mod_cast qpos.ne') (by exact_mod_cast qrise) (fun i hi => by exact_mod_cast pos i hi)
    (fun i k le hk => by exact_mod_cast dec i k le hk) (fun i _ => by exact_mod_cast div i)

end PierceDegree

namespace PierceDegree
open Finset Polynomial
open OMA.S_opg_a_discrete_iteration_related_to_pierce_expansions
open OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1_H2_R1

/-- The two kinds of polynomial model use complementary heights. -/
def HasMixedPolynomialPartition (a b : ℕ) : Prop :=
  ∃ (pieces : ℕ) (cut : ℕ → ℕ) (P : ℕ → Polynomial ℝ) (useRemainder : ℕ → Bool),
    cut 0 = 0 ∧ cut pieces = pierceLength a b ∧ Monotone cut ∧
    (∀ j < pieces, 0 < (P j).natDegree ∧ ∀ i < cut (j+1)-cut j,
      ((if useRemainder j then (((a % ·)^[cut j+i]) b)
        else a / (((a % ·)^[cut j+i]) b) : ℕ) : ℝ) = (P j).eval (i:ℝ)) ∧
    (∑ j ∈ Finset.range pieces, (P j).natDegree^2 *
      (Nat.log 2 (if useRemainder j then max 2 (a / (((a % ·)^[cut j+(cut (j+1)-cut j-1)]) b))
        else (((a % ·)^[cut j]) b))+1)) ≤ (Nat.log 2 a+1)^2

theorem mixed_partition_length (a b : ℕ) (hba : b ≤ a) (partition : HasMixedPolynomialPartition a b) :
    pierceLength a b ≤ 2059*(Nat.log 2 a+1)^2 := by
  obtain ⟨s,cut,P,useRemainder,first,last,mono,pieces,budget⟩ := partition
  let len (j : ℕ) := cut (j+1)-cut j
  let startX (j : ℕ) := ((a % ·)^[cut j]) b
  let finalQ (j : ℕ) := max 2 (a / (((a % ·)^[cut j+(len j-1)]) b))
  let cost (j : ℕ) := (P j).natDegree^2*
    (Nat.log 2 (if useRemainder j then finalQ j else startX j)+1)
  have telescopes (m : ℕ) : cut m = ∑ j ∈ range m, len j := by
    induction m with
    | zero => simpa using first
    | succ m ih =>
      rw [sum_range_succ,←ih]
      change cut (m+1) = cut m + (cut (m+1)-cut m)
      have h : cut m ≤ cut (m+1) := mono (by omega)
      omega
  have bound (j : ℕ) (hj : j ∈ range s) : len j ≤ 2059*cost j := by
    have lim : j < s := mem_range.mp hj
    obtain ⟨pos,values⟩ := pieces j lim
    have endLe := mono (show j+1 ≤ s by omega)
    rw [last] at endLe
    have adj : cut j ≤ cut (j+1) := mono (by omega)
    have fit : cut j+len j ≤ pierceLength a b := by dsimp [len]; omega
    by_cases tag : useRemainder j = true
    · have h := actual_remainder_polynomial_bound a b (cut j) (len j) (P j).natDegree (P j) hba fit
        le_rfl (by simpa only [tag,if_true] using values)
      have c : 2048*(P j).natDegree^2+3*(P j).natDegree+8 ≤ 2059*(P j).natDegree^2 := by
        nlinarith [Nat.le_mul_self (P j).natDegree]
      change len j ≤ (2048*(P j).natDegree^2+3*(P j).natDegree+8)*(Nat.log 2 (finalQ j)+1) at h
      exact h.trans <| (Nat.mul_le_mul_right _ c).trans_eq (by simp only [cost,tag,if_true]; ring)
    · have h := uniform_quotient_block (P j).natDegree pos a b (cut j) (len j) (P j) fit
        rfl (by simpa only [if_neg tag] using values)
      have c : 2048*(P j).natDegree^2+(P j).natDegree+10 ≤ 2059*(P j).natDegree^2 := by
        nlinarith [Nat.le_mul_self (P j).natDegree]
      change len j ≤ (2048*(P j).natDegree^2+(P j).natDegree+10)*(Nat.log 2 (startX j)+1) at h
      exact h.trans <| (Nat.mul_le_mul_right _ c).trans_eq (by simp only [cost,if_neg tag]; ring)
  calc pierceLength a b = ∑ j ∈ range s, len j := last.symm.trans (telescopes s)
       _ ≤ ∑ j ∈ range s, 2059*cost j := sum_le_sum bound
       _ = 2059 * ∑ j ∈ range s, cost j := (Finset.mul_sum ..).symm
       _ ≤ _ := Nat.mul_le_mul_left _ budget

end PierceDegree

theorem OMA.solution : OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1_H2_R1.H1 :=
  ⟨OMA.PiercePolynomialOrbit.square_band_bound,
   fun a b _ hba => PierceDegree.mixed_partition_length a b hba.le⟩
