import FormalConjectures.Wikipedia.CongruentNumber
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# The odd case of Tunnell's theorem

For odd n, the coefficient a(n) of Tunnell's eta product times theta_2 satisfies
2 a(n) = 2 |A(n)| - |B(n)|. We prove this counting formula from Euler's pentagonal
theorem below. When n is 5 or 7 modulo 8, both representation sets are empty.

The four remaining statements are the odd counterparts of steps of the merged reductions of the
even case (CongruentNumber.Tunnell_even.R1 and its step H2.R1), whose files this one adapts:
a weight-two modular form for the congruent-number curve (H1), the two inputs of the
Coates-Wiles auxiliary-prime argument, namely the rationality of the period-normalized central
value (H2) and the divisibility supplied by elliptic units and division fields (H3), and the
vanishing implication of the central-value formula for a(n) (H4).

Proved here: the entire L-function from the Fourier coefficients of the modular form (the good
Euler factors use the number of affine points, the bad primes dividing 2n have factor one); a
rational point of infinite order from a rational right triangle, by 2-adic descent (for odd n,
doubling any point with nonzero ordinate gives an abscissa of negative 2-adic valuation);
ordinary, non-anomalous reduction at split good primes, with Dirichlet's theorem supplying
arbitrarily large primes of this type; the scaling of the real period by the inverse square root
of the twist; and the exclusion of n = 1 by Fermat's right triangle theorem.

See J. B. Tunnell, A classical Diophantine problem and modular forms of weight 3/2,
Invent. Math. 72 (1983), 323-334, Theorems 1, 3 and 4, and J. Coates and A. Wiles, On the
conjecture of Birch and Swinnerton-Dyer, Invent. Math. 39 (1977), 223-251.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3

open CongruentNumber

open MatrixGroups UpperHalfPlane Finset

-- Modularity and the Hecke relations for quadratic twists of the curve y² = x³ − x.
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → (n % 8 = 1 ∨ n % 8 = 3) →
  ∃ Γ : Subgroup (GL (Fin 2) ℝ), Γ.IsArithmetic ∧ Γ.strictWidthInfty = 1 ∧
    ∃ F : CuspForm Γ 2,
    let a := fun m : ℕ => (qExpansion 1 F).coeff m
    a 1 = 1 ∧
    (∀ i j : ℕ, i.Coprime j → a (i*j) = a i * a j) ∧
    (∀ p : Nat.Primes, p.val ∣ 2*n → ∀ r : ℕ, a (p.val^(r+1)) = 0) ∧
    (∀ p : Nat.Primes, ¬ p.val ∣ 2*n →
      letI : Fact p.val.Prime := ⟨p.property⟩
      let baseTrace : ℤ := (p.val : ℤ) - (Finset.univ.filter
        (fun xy : ZMod p.val × ZMod p.val => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card
      a p.val = ((quadraticChar (ZMod p.val) (n : ZMod p.val) * baseTrace : ℤ) : ℂ)) ∧
    (∀ p : Nat.Primes, ¬ p.val ∣ 2*n → ∀ r : ℕ,
      a (p.val^(r+2)) = a p.val * a (p.val^(r+1)) - (p.val : ℂ)*a (p.val^r))

-- Rationality of the central value divided by the real period of the twist.
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → (n%8=1 ∨ n%8=3) →
    n≠1 → ∀ L : ℂ → ℂ, (AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s →
    HasProd (fun p : Nat.Primes =>
      if p.val ∣ 2*n then (1 : ℂ) else
        letI : NeZero p.val := ⟨p.property.ne_zero⟩
        let a : ℤ := (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
          xy.2^2=xy.1^3-(n : ZMod p.val)^2*xy.1)).card
        let T : ℂ := (p.val : ℂ)^(-(s : ℂ))
        (1-(a:ℂ)*T+(p.val:ℂ)*T^2)⁻¹) (L s)) →
    ∃ r : ℚ, L 1 = (r:ℂ) * (((∫ x in Set.Ioi (1:ℝ), (Real.sqrt (x^3-(1:ℝ)^2*x))⁻¹) : ℝ) : ℂ) / (Real.sqrt n : ℂ)

-- The special-value divisibility supplied by the arithmetic of elliptic units and division
-- fields: at every sufficiently large split non-anomalous ordinary prime, the algebraic critical
-- value vanishes in the residue field.
def H3 : Prop :=
  ∀ n : ℕ, Squarefree n → (n%8=1 ∨ n%8=3) →
    n≠1 → ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬ IsOfFinAddOrder P →
    ∀ L : ℂ → ℂ, (AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s →
    HasProd (fun p : Nat.Primes =>
      if p.val ∣ 2*n then (1 : ℂ) else
        letI : NeZero p.val := ⟨p.property.ne_zero⟩
        let a : ℤ := (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
          xy.2^2=xy.1^3-(n : ZMod p.val)^2*xy.1)).card
        let T : ℂ := (p.val : ℂ)^(-(s : ℂ))
        (1-(a:ℂ)*T+(p.val:ℂ)*T^2)⁻¹) (L s)) → ∀ r : ℚ, L 1 = (r:ℂ)*(((∫ x in Set.Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹) : ℝ) : ℂ) →
      ∃ B : ℕ, ∀ p : ℕ, ∀ hp : p.Prime, B<p → p%4=1 → ¬ p ∣ 2*n →
        (letI : Fact p.Prime := ⟨hp⟩
         let N := (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
           xy.2^2=xy.1^3-(n : ZMod p)^2*xy.1)).card
         (¬ p ∣ N+1) ∧ ¬ (p : ℤ) ∣ (p : ℤ)-(N : ℤ)) → p ∣ r.num.natAbs

open scoped PowerSeries.WithPiTopology

-- The vanishing implication in Tunnell's central-value formula (Theorem 3).
-- The coefficient is taken in the formal series of the eta product times theta_2.
def H4 : Prop :=
  ∀ n : ℕ, Squarefree n → (n % 8 = 1 ∨ n % 8 = 3) → ∀ L : ℂ → ℂ,
    (AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s →
      HasProd (fun p : Nat.Primes =>
        if p.val ∣ 2 * n then (1 : ℂ) else
          letI : NeZero p.val := ⟨p.property.ne_zero⟩
          let a : ℤ := (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
            xy.2 ^ 2 = xy.1 ^ 3 - (n : ZMod p.val) ^ 2 * xy.1)).card
          let T : ℂ := (p.val : ℂ) ^ (-(s : ℂ))
          (1 - (a : ℂ) * T + (p.val : ℂ) * T ^ 2)⁻¹) (L s)) → L 1 = 0 →
    let X : PowerSeries ℤ := PowerSeries.X
    PowerSeries.coeff n (X *
      (∏' k : ℕ, (1 - X ^ (8 * (k + 1)))) *
      (∏' k : ℕ, (1 - X ^ (16 * (k + 1)))) *
      (1 + 2 * ∑' k : ℕ, X ^ (2 * (k + 1) ^ 2))) = 0

lemma trace_eq_neg_sum (n : ℕ) (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val ≠ 2) :
    ((p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2 = xy.1^3 - (n : ZMod p.val)^2 * xy.1)).card) =
      - ∑ x : ZMod p.val, quadraticChar (ZMod p.val) (x^3 - (n : ZMod p.val)^2*x) := by
  let f (x : ZMod p.val) := x^3 - (n : ZMod p.val)^2*x
  have hc : ringChar (ZMod p.val) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  have hf (x : ZMod p.val) : ((univ.filter fun y : ZMod p.val => y^2=f x).card : ℤ) =
      quadraticChar (ZMod p.val) (f x) + 1 := by
    simpa using quadraticChar_card_sqrts hc (f x)
  change (p.val : ℤ) - ((univ.filter fun xy : ZMod p.val × ZMod p.val =>
    xy.2^2 = f xy.1).card : ℤ) = - ∑ x : ZMod p.val, quadraticChar (ZMod p.val) (f x)
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [← Finset.card_filter, Nat.cast_sum, hf, Finset.sum_add_distrib]
  simp [ZMod.card]

theorem traceOfFrobenius_twist (n : ℕ) (p : Nat.Primes) [Fact p.val.Prime]
    (hp : p.val ≠ 2) (hn : ¬ p.val ∣ n) :
    ((p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2 = xy.1^3 - (n : ZMod p.val)^2 * xy.1)).card) = quadraticChar (ZMod p.val) (n : ZMod p.val) * ((p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2 = xy.1^3 - ((1 : ℕ) : ZMod p.val)^2 * xy.1)).card) := by
  have hn0 : (n : ZMod p.val) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hn
  rw [trace_eq_neg_sum n p hp, trace_eq_neg_sum 1 p hp, mul_neg, neg_inj, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ (n : ZMod p.val) hn0)
    (fun x : ZMod p.val => quadraticChar (ZMod p.val) (x^3 - (n : ZMod p.val)^2*x))]
  apply Finset.sum_congr rfl
  intro x _
  change quadraticChar (ZMod p.val) (((n : ZMod p.val)*x)^3 - (n : ZMod p.val)^2*((n : ZMod p.val)*x)) = _
  rw [show ((n : ZMod p.val)*x)^3 - (n : ZMod p.val)^2*((n : ZMod p.val)*x) =
    (n : ZMod p.val)^2 * ((n : ZMod p.val)*(x^3-x)) by ring, map_mul, quadraticChar_sq_one' hn0]
  simp [map_mul]

theorem entire_of_cuspform (localFactor : ℝ → Nat.Primes → ℂ) {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.IsArithmetic] (hwidth : Γ.strictWidthInfty = 1) (F : CuspForm Γ 2)
    (hfirst : (qExpansion 1 F).coeff 1 = 1)
    (hmul : ∀ {i j : ℕ}, i.Coprime j → (qExpansion 1 F).coeff (i*j) =
      (qExpansion 1 F).coeff i * (qExpansion 1 F).coeff j)
    (hlocal : ∀ (p : Nat.Primes) (s : ℝ), 2 < s →
      HasSum (fun e : ℕ => (qExpansion 1 F).coeff (p.val ^ e) /
        ((p.val ^ e : ℕ) : ℂ) ^ (s : ℂ)) (localFactor s p)) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s → HasProd (localFactor s) (L s) := by
  let L := ModularForm.L (by decide : (0:ℤ) < 2) F
  have hL : AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s → HasProd (localFactor s) (L s) := by
    refine ⟨fun z _ => (CuspForm.differentiable_L (by decide : (0:ℤ) < 2) F).analyticAt z, ?_⟩
    intro s hs
    let term (m : ℕ) := (qExpansion 1 F).coeff m / (m : ℂ) ^ (s : ℂ)
    have hsum : HasSum term (L s) := by
      have h := CuspForm.hasSum_L (by decide : (0:ℤ) < 2) F (s := (s:ℂ))
        (by norm_num; linarith)
      simpa only [hwidth, Complex.ofReal_one, Complex.one_cpow, one_mul, term, L] using h
    have h1 : term 1 = 1 := by simp [term, hfirst]
    have h0 : term 0 = 0 := by
      have hne : (s : ℂ) ≠ 0 := by exact_mod_cast (by linarith : s ≠ 0)
      simp [term, Complex.zero_cpow hne]
    have hcop {i j : ℕ} (h : i.Coprime j) : term (i * j) = term i * term j := by
      simp only [term, hmul h, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, div_mul_div_comm]
    have hprod := EulerProduct.eulerProduct_hasProd h1 (fun {_ _} h => hcop h)
      hsum.summable.norm h0
    have hloc (p : Nat.Primes) : (∑' e : ℕ, term (p.val ^ e)) = localFactor s p :=
      (hlocal p s hs).tsum_eq
    simpa only [hloc, hsum.tsum_eq] using hprod
  exact ⟨L, hL⟩

lemma weight_prime_power (p : Nat.Primes) (s : ℝ) (k : ℕ) (a : ℂ) :
    a / ((p.val ^ k : ℕ) : ℂ) ^ (s : ℂ) = a * ((p.val : ℂ) ^ (-(s : ℂ))) ^ k := by
  rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul,
      Complex.cpow_neg, inv_pow, div_eq_mul_inv]

theorem tsum_of_euler_recurrence (c : ℕ → ℂ) (A B : ℂ) (hs : Summable c)
    (h0 : c 0 = 1) (h1 : c 1 = A)
    (hr : ∀ r, c (r + 2) = A * c (r + 1) - B * c r) :
    HasSum c ((1 - A + B)⁻¹) := by
  let S := ∑' k, c k
  let S1 := ∑' k : ℕ, c (k + 1)
  let S2 := ∑' k : ℕ, c (k + 2)
  have hs1 : Summable (fun k : ℕ => c (k + 1)) := (summable_nat_add_iff 1).mpr hs
  have hS0 : S = 1 + S1 := by simpa only [S, S1, h0] using hs.tsum_eq_zero_add
  have hS1 : S1 = A + S2 := by simpa only [S1, S2, h1] using hs1.tsum_eq_zero_add
  have hS2 : S2 = A * S1 - B * S := by
    dsimp only [S2, S1, S]
    simp_rw [hr]
    rw [Summable.tsum_sub (hs1.mul_left A) (hs.mul_left B), tsum_mul_left, tsum_mul_left]
  have heq : (1 - A + B) * S = 1 := by
    linear_combination (1 - A) * hS0 + hS1 + hS2
  have hne : 1 - A + B ≠ 0 := by
    intro hz
    simp [hz] at heq
  have hS : S = (1 - A + B)⁻¹ := by
    field_simp [hne]
    simpa [mul_comm] using heq
  exact hS ▸ hs.hasSum

theorem entire_of_hecke_recurrences
    (n : ℕ) (trace : Nat.Primes → ℤ) {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.IsArithmetic] (hwidth : Γ.strictWidthInfty = 1) (F : CuspForm Γ 2)
    (hfirst : (qExpansion 1 F).coeff 1 = 1)
    (hmul : ∀ {i j : ℕ}, i.Coprime j → (qExpansion 1 F).coeff (i*j) =
      (qExpansion 1 F).coeff i * (qExpansion 1 F).coeff j)
    (hbad : ∀ p : Nat.Primes, p.val ∣ 2*n → ∀ r : ℕ,
       (qExpansion 1 F).coeff (p.val ^ (r+1)) = 0)
    (htrace : ∀ p : Nat.Primes, ¬ p.val ∣ 2*n →
       (qExpansion 1 F).coeff p.val = (trace p : ℂ))
    (hgood : ∀ p : Nat.Primes, ¬ p.val ∣ 2*n → ∀ r : ℕ,
       (qExpansion 1 F).coeff (p.val ^ (r+2)) =
         (trace p : ℂ) * (qExpansion 1 F).coeff (p.val ^ (r+1)) -
         (p.val : ℂ) * (qExpansion 1 F).coeff (p.val ^ r)) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s → HasProd (fun p : Nat.Primes =>
        if p.val ∣ 2 * n then (1 : ℂ) else
          let T : ℂ := (p.val : ℂ) ^ (-(s : ℂ))
          (1 - ((trace p : ℤ) : ℂ) * T + (p.val : ℂ) * T ^ 2)⁻¹) (L s) := by
  apply entire_of_cuspform _ hwidth F hfirst (fun h => hmul h)
  intro p s hs
  let a (m : ℕ) := (qExpansion 1 F).coeff m
  let T : ℂ := (p.val : ℂ) ^ (-(s : ℂ))
  let c (k : ℕ) := a (p.val^k) * T^k
  have h0 : c 0 = 1 := by simp [c, a, hfirst]
  have hw (e : ℕ) := weight_prime_power p s e (a (p.val^e))
  change HasSum (fun e : ℕ => a (p.val^e) / ((p.val ^ e : ℕ) : ℂ) ^ (s : ℂ)) _
  simp_rw [hw]
  change HasSum c _
  by_cases hp : p.val ∣ 2*n
  · simp only [if_pos hp]
    have hcz : ∀ i ≠ 0, c i = 0 := by
      rintro (_ | k) hk
      · exact (hk rfl).elim
      · simp [c, a, hbad p hp k]
    simpa only [h0] using hasSum_single (0 : ℕ) hcz
  · simp only [if_neg hp]
    change HasSum c ((1 - (trace p : ℂ) * T + (p.val : ℂ)*T^2)⁻¹)
    have hsall := CuspForm.hasSum_L (by decide : (0:ℤ) < 2) F (s := (s:ℂ))
      (by norm_num; linarith)
    rw [hwidth] at hsall
    have hsub := hsall.summable.norm.comp_injective (Nat.pow_right_injective p.property.one_lt)
    have hsum : Summable c := by
      apply Summable.of_norm
      change Summable (fun k : ℕ => ‖a (p.val^k) / ((p.val^k : ℕ) : ℂ) ^ (s : ℂ)‖) at hsub
      simpa only [hw] using hsub
    apply tsum_of_euler_recurrence c ((trace p : ℂ)*T) ((p.val : ℂ)*T^2) hsum h0
    · simp [c,a,htrace p hp]
    · intro r
      dsimp only [c, a]
      rw [hgood p hp r, pow_add T r 2, pow_add T r 1, pow_one]
      ring

theorem entire_of_modularity (h : H1) (n : ℕ) (hsq : Squarefree n) (hmod : n % 8 = 1 ∨ n % 8 = 3) :
    ∃ L : ℂ → ℂ, (AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s →
      HasProd (fun p : Nat.Primes =>
        if p.val ∣ 2 * n then (1 : ℂ) else
          letI : NeZero p.val := ⟨p.property.ne_zero⟩
          let a : ℤ := (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
            xy.2 ^ 2 = xy.1 ^ 3 - (n : ZMod p.val) ^ 2 * xy.1)).card
          let T : ℂ := (p.val : ℂ) ^ (-(s : ℂ))
          (1 - (a : ℂ) * T + (p.val : ℂ) * T ^ 2)⁻¹) (L s)) := by
  obtain ⟨Γ, hΓ, hwidth, F, hfirst, hmul, hbad, htrace, hgood⟩ := h n hsq hmod
  letI : Γ.IsArithmetic := hΓ
  let trace (p : Nat.Primes) : ℤ := (letI : NeZero p.val := ⟨p.property.ne_zero⟩
      (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2 = xy.1^3 - (n : ZMod p.val)^2 * xy.1)).card)
  have ha (p : Nat.Primes) (hp : ¬ p.val ∣ 2*n) :
      (qExpansion 1 F).coeff p.val = (trace p : ℂ) := by
    letI : Fact p.val.Prime := ⟨p.property⟩
    have hp2 : p.val ≠ 2 := by
      intro e
      exact hp (e ▸ dvd_mul_right 2 n)
    have hpn : ¬ p.val ∣ n := fun hd => hp (dvd_mul_of_dvd_right hd 2)
    have ht := traceOfFrobenius_twist n p hp2 hpn
    apply (htrace p hp).trans
    exact congrArg (fun z : ℤ => (z : ℂ)) (by simpa [trace] using ht.symm)
  apply entire_of_hecke_recurrences n trace hwidth F hfirst (fun {i j} hij => hmul i j hij) hbad ha
  intro p hp r
  simpa only [← ha p hp] using hgood p hp r

theorem exists_point_of_congruent (n : ℕ) (hn : n ≠ 0) (h : congruentNumber n) :
    ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  obtain ⟨a, b, c, htri, harea⟩ := h
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have ha : a ≠ 0 := by
    intro hz
    apply hnq
    simpa [hz] using harea
  let x := a * (a + c) / 2
  have hx : x ^ 2 - a ^ 2 * x = (n : ℚ) ^ 2 := by
    dsimp [x]
    rw [harea]
    linear_combination -(a ^ 2 / 4) * htri
  have hx0 : x ≠ 0 := by
    intro hz
    have : (n : ℚ) ^ 2 = 0 := by simpa [hz] using hx.symm
    exact (pow_ne_zero 2 hnq) this
  refine ⟨x, a * x, mul_ne_zero ha hx0, ?_⟩
  linear_combination -x * hx

-- Doubling produces a second rational point with a square x-coordinate.
theorem double_point {n x y : ℚ} (hn : n ≠ 0) (hy : y ≠ 0)
    (h : y ^ 2 = x ^ 3 - n ^ 2 * x) :
    ∃ y' : ℚ, y' ^ 2 = (((x ^ 2 + n ^ 2) / (2 * y)) ^ 2) ^ 3 -
      n ^ 2 * ((x ^ 2 + n ^ 2) / (2 * y)) ^ 2 := by
  let s := (3 * x ^ 2 - n ^ 2) / (2 * y)
  let z := ((x ^ 2 + n ^ 2) / (2 * y)) ^ 2
  have hs : 2 * s * y = 3 * x ^ 2 - n ^ 2 := by
    dsimp [s]
    field_simp
  have hz : s ^ 2 - 2 * x = z := by
    dsimp [s, z]
    field_simp
    linear_combination -(8 * x) * h
  refine ⟨s * (x - z) - y, ?_⟩
  change (s * (x - z) - y) ^ 2 = z ^ 3 - n ^ 2 * z
  linear_combination (z - x) ^ 2 * hz + (z - x) * hs + h

theorem infinite_of_descent (n : ℚ)
    (hstart : ∃ x y : ℚ, y^2 = x^3 - n^2*x ∧ padicValRat 2 x < 0)
    (hstep : ∀ x y : ℚ, y^2 = x^3 - n^2*x → padicValRat 2 x < 0 →
      ∃ x' y' : ℚ, y'^2 = x'^3 - n^2*x' ∧ padicValRat 2 x' < padicValRat 2 x) :
    {p : ℚ × ℚ | p.2^2 = p.1^3 - n^2*p.1}.Infinite := by
  intro hfin
  obtain ⟨x, y, hxy, hneg⟩ := hstart
  obtain ⟨⟨u, v⟩, huv, hmin⟩ := Set.exists_min_image _ (fun p : ℚ × ℚ => padicValRat 2 p.1)
    hfin ⟨(x, y), hxy⟩
  have hu : padicValRat 2 u < 0 := lt_of_le_of_lt (hmin (x, y) hxy) hneg
  obtain ⟨u', v', heq, hlt⟩ := hstep u v huv hu
  exact (not_lt_of_ge (hmin (u', v') heq)) hlt

lemma parameter_val {n : ℕ} (hn : n % 2 = 1) : padicValRat 2 (n : ℚ) = 0 := by
  rw [padicValRat.of_nat]
  exact_mod_cast padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ n)

-- For odd n, the abscissa of the double of any point with nonzero ordinate has negative
-- 2-adic valuation, and doubling strictly decreases an already negative valuation.
lemma double_val {n x y : ℚ} (hn : padicValRat 2 n = 0) (hn0 : n ≠ 0)
    (hy : y ≠ 0) (h : y^2 = x^3 - n^2*x) :
    padicValRat 2 (((x^2+n^2)/(2*y))^2) < 0 ∧
      (padicValRat 2 x < 0 →
        padicValRat 2 (((x^2+n^2)/(2*y))^2) < padicValRat 2 x) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at h
    contradiction
  have hsum : x^2+n^2 ≠ 0 := by positivity
  have hy2 : y^2 = x*(x^2-n^2) := by linear_combination h
  have hsub : x^2-n^2 ≠ 0 := by
    intro he
    rw [he, mul_zero] at hy2
    exact pow_ne_zero 2 hy hy2
  have htwo : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide : 1 < 2)
  have hx2 : padicValRat 2 (x^2) = 2 * padicValRat 2 x := by
    rw [padicValRat.pow]; norm_num
  have hn2 : padicValRat 2 (n^2) = 0 := by
    rw [padicValRat.pow, hn]; norm_num
  have hnn2 : padicValRat 2 (-n^2) = 0 := by rw [padicValRat.neg, hn2]
  have h2n2 : padicValRat 2 (2*n^2) = 1 := by
    rw [padicValRat.mul (by norm_num) (pow_ne_zero 2 hn0), htwo, hn2]; norm_num
  have hyval := congrArg (padicValRat 2) hy2
  rw [padicValRat.pow, padicValRat.mul hx0 hsub] at hyval
  have hyv : 2 * padicValRat 2 y = padicValRat 2 x + padicValRat 2 (x^2-n^2) := by
    norm_num at hyval ⊢
    exact hyval
  have hval : padicValRat 2 (((x^2+n^2)/(2*y))^2) =
      2 * padicValRat 2 (x^2+n^2) - 2 - 2 * padicValRat 2 y := by
    rw [padicValRat.pow, padicValRat.div hsum (mul_ne_zero (by norm_num) hy),
      padicValRat.mul (by norm_num) hy, htwo]
    norm_num
    ring
  have hsum' : x^2+n^2 = (x^2-n^2) + 2*n^2 := by ring
  have hsub' : x^2-n^2 = x^2 + -n^2 := by ring
  by_cases hx : padicValRat 2 x = 0
  · -- units: the valuation of x²−n² is even, hence different from that of 2n²
    have hne : padicValRat 2 (x^2-n^2) ≠ padicValRat 2 (2*n^2) := by
      rw [h2n2]; omega
    have hw : padicValRat 2 (x^2+n^2) = min (padicValRat 2 (x^2-n^2)) 1 := by
      have hsum2 : (x^2-n^2) + 2*n^2 ≠ 0 := by rw [← hsum']; exact hsum
      rw [hsum', padicValRat.add_eq_min hsum2 hsub
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hn0)) hne, h2n2]
    refine ⟨?_, fun hneg => by omega⟩
    rw [hval, hw]
    rcases le_or_gt (padicValRat 2 (x^2-n^2)) 1 with hle | hgt
    · rw [min_eq_left hle]; omega
    · rw [min_eq_right hgt.le]; omega
  · have hne : padicValRat 2 (x^2) ≠ padicValRat 2 (n^2) := by
      rw [hx2, hn2]; omega
    have hne' : padicValRat 2 (x^2) ≠ padicValRat 2 (-n^2) := by
      rw [hx2, hnn2]; omega
    have hu : padicValRat 2 (x^2-n^2) = min (2 * padicValRat 2 x) 0 := by
      have hsub2 : x^2 + -n^2 ≠ 0 := by rw [← hsub']; exact hsub
      rw [hsub', padicValRat.add_eq_min hsub2 (pow_ne_zero 2 hx0)
        (neg_ne_zero.mpr (pow_ne_zero 2 hn0)) hne', hx2, hnn2]
    have hw : padicValRat 2 (x^2+n^2) = min (2 * padicValRat 2 x) 0 := by
      rw [padicValRat.add_eq_min hsum (pow_ne_zero 2 hx0) (pow_ne_zero 2 hn0) hne, hx2, hn2]
    rw [hval, hw]
    rw [hu] at hyv
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [min_eq_left (by omega)] at hyv ⊢
      exact ⟨by omega, fun _ => by omega⟩
    · rw [min_eq_right (by omega)] at hyv ⊢
      exact ⟨by omega, fun hneg => by omega⟩

lemma y_ne_zero {n x y : ℚ} (hn : padicValRat 2 n = 0) (hx : padicValRat 2 x < 0)
    (h : y^2 = x^3 - n^2*x) : y ≠ 0 := by
  intro he
  have hx0 : x ≠ 0 := by intro hz; simp [hz] at hx
  have hprod : (x^2 - n^2)*x = 0 := by rw [he] at h; nlinarith only [h]
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hx0)
  have hval := congrArg (padicValRat 2) heq
  simp only [padicValRat.pow, Nat.cast_ofNat, hn] at hval
  omega

-- Doubling any point with nonzero ordinate starts a strictly decreasing 2-adic descent.
theorem infinite_of_point {n : ℕ} (hn : n % 2 = 1)
    (hpoint : ∃ x y : ℚ, y ≠ 0 ∧ y^2 = x^3 - (n : ℚ)^2*x) :
    {p : ℚ × ℚ | p.2^2 = p.1^3 - (n : ℚ)^2*p.1}.Infinite := by
  have hvn := parameter_val hn
  have hn0 : (n : ℚ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  apply infinite_of_descent
  · obtain ⟨x, y, hy, h⟩ := hpoint
    obtain ⟨v, hv⟩ := double_point hn0 hy h
    exact ⟨_, v, hv, (double_val hvn hn0 hy h).1⟩
  · intro x y h hv
    have hy := y_ne_zero hvn hv h
    obtain ⟨v, hv'⟩ := double_point hn0 hy h
    exact ⟨_, v, hv', (double_val hvn hn0 hy h).2 hv⟩

lemma residues_of_odd {n : ℕ} (hodd : Odd n) :
    (n % 8 = 1 ∨ n % 8 = 3) ∨ (n % 8 = 5 ∨ n % 8 = 7) := by
  obtain ⟨k, hk⟩ := hodd
  omega

lemma sq_mod_eight (u : ℤ) : u ^ 2 % 8 = 0 ∨ u ^ 2 % 8 = 1 ∨ u ^ 2 % 8 = 4 := by
  have hmod : u % 8 = 0 ∨ u % 8 = 1 ∨ u % 8 = 2 ∨ u % 8 = 3 ∨
      u % 8 = 4 ∨ u % 8 = 5 ∨ u % 8 = 6 ∨ u % 8 = 7 := by omega
  have hsq_mod : (u ^ 2) % 8 = ((u % 8) ^ 2) % 8 := by
    rw [sq, sq, Int.mul_emod]
  rw [hsq_mod]
  rcases hmod with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

lemma no_representation {n : ℕ} (hn : n % 8 = 5 ∨ n % 8 = 7) (x y t : ℤ) :
    (n : ℤ) ≠ 2 * x ^ 2 + y ^ 2 + 8 * t := by
  intro h
  have hx := sq_mod_eight x
  have hy := sq_mod_eight y
  omega

lemma counts_vanish {n : ℕ} (hn : n % 8 = 5 ∨ n % 8 = 7) : A n = ∅ ∧ B n = ∅ := by
  constructor
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x, y, z⟩ h
    change (n : ℤ) = 2 * x ^ 2 + y ^ 2 + 32 * z ^ 2 at h
    apply no_representation hn x y (4 * z ^ 2)
    linarith
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x, y, z⟩ h
    change (n : ℤ) = 2 * x ^ 2 + y ^ 2 + 8 * z ^ 2 at h
    exact no_representation hn x y (z ^ 2) h

theorem balance_of_five_or_seven_mod_eight {n : ℕ} (hn : n % 8 = 5 ∨ n % 8 = 7) :
    2 * (A n).ncard = (B n).ncard := by
  obtain ⟨hA, hB⟩ := counts_vanish hn
  simp [hA, hB]

lemma finite_B (n : ℕ) : (B n).Finite := by
  let box := Set.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1)
  have hbox : box.Finite := Set.finite_Icc _ _
  apply (hbox.prod (hbox.prod hbox)).subset
  rintro ⟨x, y, z⟩ h
  change (n : ℤ) = 2 * x ^ 2 + y ^ 2 + 8 * z ^ 2 at h
  have hbound (v : ℤ) (hv : v ^ 2 ≤ (n : ℤ)) : v ∈ box := by
    constructor <;> nlinarith [sq_nonneg (v - 1), sq_nonneg (v + 1), sq_nonneg v]
  apply And.intro (hbound x ?_) (And.intro (hbound y ?_) (hbound z ?_)) <;>
    nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]

theorem ncard_A_eq_even (n : ℕ) :
    (A n).ncard = {p ∈ B n | Even p.2.2}.ncard := by
  apply Set.ncard_congr (fun p _ => (p.1, p.2.1, p.2.2 + p.2.2))
  · rintro ⟨x, y, z⟩ hp
    change (n : ℤ) = 2 * x ^ 2 + y ^ 2 + 32 * z ^ 2 at hp
    constructor
    · change (n : ℤ) = 2 * x ^ 2 + y ^ 2 + 8 * (z + z) ^ 2
      linear_combination hp
    · exact ⟨z, rfl⟩
  · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ _ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.1, by omega⟩
  · rintro ⟨x, y, z⟩ ⟨hp, w, hw⟩
    change z = w + w at hw
    subst z
    refine ⟨(x, y, w), ?_, rfl⟩
    change (n : ℤ) = 2 * x ^ 2 + y ^ 2 + 8 * (w + w) ^ 2 at hp
    change (n : ℤ) = 2 * x ^ 2 + y ^ 2 + 32 * w ^ 2
    linear_combination hp

theorem parity_difference (n : ℕ) (hf : (B n).Finite) :
    2 * ((A n).ncard : ℤ) - (B n).ncard =
      ({p ∈ B n | Even p.2.2}.ncard : ℤ) - {p ∈ B n | Odd p.2.2}.ncard := by
  let e := {p ∈ B n | Even p.2.2}
  let o := {p ∈ B n | Odd p.2.2}
  have he : e ⊆ B n := fun _ h => h.1
  have ho : o ⊆ B n := fun _ h => h.1
  have hdis : Disjoint e o := Set.disjoint_left.mpr fun _ h g =>
    (Int.not_even_iff_odd.mpr g.2) h.2
  have hun : e ∪ o = B n := by
    apply Set.Subset.antisymm (Set.union_subset he ho)
    intro p hp
    rcases Int.even_or_odd p.2.2 with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  have h := Set.ncard_union_eq hdis (hf.subset he) (hf.subset ho)
  rw [hun] at h
  change 2 * ((A n).ncard : ℤ) - (B n).ncard = (e.ncard : ℤ) - o.ncard
  have hc : (A n).ncard = e.ncard := ncard_A_eq_even n
  omega

lemma y_residues {n : ℕ} (hn : n % 2 = 1) {x y z : ℤ} (h : (x, y, z) ∈ B n) :
    y % 4 = 1 ∨ y % 4 = 3 := by
  change (n : ℤ) = 2 * x ^ 2 + y ^ 2 + 8 * z ^ 2 at h
  have hn' : (n : ℤ) % 2 = 1 := by exact_mod_cast hn
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := Int.even_or_odd y
  · ring_nf at h
    omega
  · omega

lemma sign_pairing {n : ℕ} (hn : n % 2 = 1) (hfin : (B n).Finite) (P : ℤ → Prop) :
    {u ∈ B n | P u.2.2}.ncard =
      2 * {u ∈ B n | P u.2.2 ∧ u.2.1 % 4 = 1}.ncard := by
  let S (r : ℤ) := {u ∈ B n | P u.2.2 ∧ u.2.1 % 4 = r}
  have hunion : {u ∈ B n | P u.2.2} = S 1 ∪ S 3 := by
    ext ⟨x, y, z⟩
    constructor
    · rintro ⟨hd, hp⟩
      rcases y_residues hn hd with h | h
      · exact Or.inl ⟨hd, hp, h⟩
      · exact Or.inr ⟨hd, hp, h⟩
    · rintro (⟨hd, hp, -⟩ | ⟨hd, hp, -⟩) <;> exact ⟨hd, hp⟩
  have hdisj : Disjoint (S 1) (S 3) := by
    apply Set.disjoint_left.mpr
    rintro u ⟨-, -, h⟩ ⟨-, -, h'⟩
    omega
  have hcard : (S 3).ncard = (S 1).ncard := by
    refine Set.ncard_congr (fun u _ ↦ (u.1, -u.2.1, u.2.2)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ⟨hd, hp, hr⟩
      exact ⟨by simpa [B] using hd, hp, by dsimp at hr ⊢; omega⟩
    · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ _ _ heq
      simpa using heq
    · rintro ⟨x, y, z⟩ ⟨hd, hp, hr⟩
      refine ⟨(x, -y, z), ⟨by simpa [B] using hd, hp, ?_⟩, by simp⟩
      dsimp at hr ⊢
      omega
  change _ = 2 * (S 1).ncard
  rw [hunion, Set.ncard_union_eq hdisj (hfin.subset (Set.sep_subset _ _))
    (hfin.subset (Set.sep_subset _ _)), hcard, two_mul]

-- Pair the residue-zero terms via the norm-preserving rational reflection.
lemma reflect_zero {a z : ℤ} (ha : a % 2 = 1) (hr : (a + 2*z) % 3 = 0) :
    let b := (-a - 8*z) / 3
    let w := (z - a) / 3
    b^2 + 8*w^2 = a^2 + 8*z^2 ∧
    (b + 2*w) % 3 = 0 ∧ w % 2 = 1 - z % 2 ∧
    (-b - 8*w) / 3 = a ∧ (w - b) / 3 = z := by
  dsimp only
  have h₁ : 3 * ((-a-8*z)/3) = -a-8*z := by omega
  have h₂ : 3 * ((z-a)/3) = z-a := by omega
  refine ⟨?_, by omega, by omega, by omega, by omega⟩
  generalize (-a-8*z)/3 = b at h₁ ⊢
  generalize (z-a)/3 = w at h₂ ⊢
  nlinarith only [congrArg (fun a : ℤ => a^2) h₁, congrArg (fun a : ℤ => a^2) h₂]

lemma reflection_card {n : ℕ} (hn : n % 2 = 1) :
    {u ∈ B n | Even u.2.2 ∧ (u.2.1 + 2 * u.2.2) % 3 = 0}.ncard = {u ∈ B n | Odd u.2.2 ∧ (u.2.1 + 2 * u.2.2) % 3 = 0}.ncard := by
  let f (u : ℤ × ℤ × ℤ) := (u.1, (-u.2.1 - 8*u.2.2) / 3, (u.2.2 - u.2.1) / 3)
  have works {x y z : ℤ} (hD : (x,y,z) ∈ B n) (hr : (y+2*z)%3=0) :
      f (x,y,z) ∈ B n ∧ ((f (x,y,z)).2.1 + 2*(f (x,y,z)).2.2) % 3 = 0 ∧
      (f (x,y,z)).2.2 % 2 = 1 - z%2 ∧ f (f (x,y,z)) = (x,y,z) := by
    have hyo := y_residues hn hD
    obtain ⟨hq,hres,hpar,hi,hj⟩ := reflect_zero (a := y) (z := z) (by omega) hr
    refine ⟨?_,hres,hpar,?_⟩
    · change (n:ℤ) = 2*x^2 + y^2 + 8*z^2 at hD
      change (n:ℤ) = 2*x^2 + ((-y-8*z)/3)^2 + 8*((z-y)/3)^2
      linarith
    · simp [f, hi, hj]
  refine Set.ncard_congr (fun u _ => f u) ?_ ?_ ?_
  · rintro ⟨x,y,z⟩ ⟨hd, hp, hr⟩
    obtain ⟨hd', hr', hp', -⟩ := works hd hr
    refine ⟨hd', ?_, hr'⟩
    rw [Int.odd_iff]
    change Even z at hp
    rw [Int.even_iff] at hp
    omega
  · rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ ⟨hd,-,hr⟩ ⟨hd',-,hr'⟩ h
    simpa only [(works hd hr).2.2.2,(works hd' hr').2.2.2] using congrArg f h
  · rintro ⟨x,y,z⟩ ⟨hd,hp,hr⟩
    obtain ⟨hd',hr',hp',hi⟩ := works hd hr
    refine ⟨f (x,y,z), ⟨hd',?_,hr'⟩,hi⟩
    rw [Int.even_iff]
    change Odd z at hp
    rw [Int.odd_iff] at hp
    omega

lemma residue_partition (n : ℕ) (P : ℤ → Prop) (hP : ∀ z, P (-z) ↔ P z) :
    {u ∈ B n | P u.2.2}.ncard =
      {u ∈ B n | P u.2.2 ∧ (u.2.1 + 2 * u.2.2) % 3 = 0}.ncard + 2 * {u ∈ B n | P u.2.2 ∧ (u.2.1 + 2 * u.2.2) % 3 = 2}.ncard := by
  let S (r : ℤ) := {u ∈ B n | P u.2.2 ∧ (u.2.1 + 2 * u.2.2) % 3 = r}
  have hun : {u ∈ B n | P u.2.2} = S 0 ∪ S 1 ∪ S 2 := by
    ext u
    constructor
    · rintro ⟨hD,hp⟩
      have hr : (u.2.1+2*u.2.2)%3 = 0 ∨ (u.2.1+2*u.2.2)%3 = 1 ∨
          (u.2.1+2*u.2.2)%3 = 2 := by omega
      rcases hr with h | h | h
      · exact Or.inl (Or.inl ⟨hD,hp,h⟩)
      · exact Or.inl (Or.inr ⟨hD,hp,h⟩)
      · exact Or.inr ⟨hD,hp,h⟩
    · rintro ((⟨hD,hp,-⟩ | ⟨hD,hp,-⟩) | ⟨hD,hp,-⟩) <;> exact ⟨hD,hp⟩
  have hdis {i j : ℤ} (h : i ≠ j) : Disjoint (S i) (S j) := by
    apply Set.disjoint_left.mpr
    rintro u ⟨-,-,hi⟩ ⟨-,-,hj⟩
    exact h (hi.symm.trans hj)
  have hcard : (S 1).ncard = (S 2).ncard := by
    refine Set.ncard_congr (fun u _ => (u.1,-u.2.1,-u.2.2)) ?_ ?_ ?_
    · rintro ⟨x,y,z⟩ ⟨hd,hp,hr⟩
      exact ⟨by simpa [B] using hd, (hP _).mpr hp, by dsimp at hr ⊢; omega⟩
    · rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ _ _ h
      simpa using h
    · rintro ⟨x,y,z⟩ ⟨hd,hp,hr⟩
      exact ⟨(x,-y,-z), ⟨by simpa [B] using hd, (hP _).mpr hp, by dsimp at hr ⊢; omega⟩, by simp⟩
  have hf (r : ℤ) : (S r).Finite := (finite_B n).subset (Set.sep_subset _ _)
  change _ = (S 0).ncard + 2*(S 2).ncard
  have hu2 : Disjoint (S 0 ∪ S 1) (S 2) :=
    (hdis (by decide : (0:ℤ) ≠ 2)).sup_left (hdis (by decide : (1:ℤ) ≠ 2))
  rw [hun, Set.ncard_union_eq hu2 ((hf 0).union (hf 1)) (hf 2),
      Set.ncard_union_eq (hdis (by decide : (0:ℤ) ≠ 1)) (hf 0) (hf 1), hcard]
  omega

theorem signed_mod_four_eq_mod_three {n : ℕ} (hn : n % 2 = 1) :
    ({u ∈ B n | Even u.2.2 ∧ u.2.1 % 4 = 1}.ncard : ℤ) -
      {u ∈ B n | Odd u.2.2 ∧ u.2.1 % 4 = 1}.ncard =
    ({u ∈ B n | Even u.2.2 ∧ (u.2.1 + 2 * u.2.2) % 3 = 2}.ncard : ℤ) - {u ∈ B n | Odd u.2.2 ∧ (u.2.1 + 2 * u.2.2) % 3 = 2}.ncard := by
  have h4e := sign_pairing hn (finite_B n) Even
  have h4o := sign_pairing hn (finite_B n) Odd
  have h3e := residue_partition n Even (by simp)
  have h3o := residue_partition n Odd (by simp)
  have h0 := reflection_card hn
  omega

-- Identify the formal q-series coefficient with its finite truncation.
namespace FourierSeries


open PowerSeries PowerSeries.WithPiTopology Filter Finset
open scoped Topology

lemma order_tendsto (f : ℕ → ℕ) (hf : ∀ k, k < f k) :
    Tendsto (fun k => ((X : ℤ⟦X⟧) ^ f k).order) atTop (𝓝 ⊤) := by
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro n
  filter_upwards [eventually_ge_atTop n] with k hk
  rw [order_X_pow]
  exact_mod_cast lt_of_le_of_lt hk (hf k)

lemma coeff_tprod_high (f : ℕ → ℕ) (hf : ∀ k, k < f k) {m d : ℕ} (hm : m ≤ d) :
    coeff m (∏ k ∈ range d, (1 - (X : ℤ⟦X⟧) ^ f k)) =
      coeff m (∏' k, (1 - (X : ℤ⟦X⟧) ^ f k)) := by
  have hmul : Multipliable (fun k => 1 - (X : ℤ⟦X⟧) ^ f k) := by
    simp only [sub_eq_add_neg]
    apply multipliable_one_add_of_tendsto_order_atTop_nhds_top
    simpa only [order_neg] using order_tendsto f hf
  have ht := (continuous_coeff ℤ m).continuousAt.tendsto.comp hmul.hasProd
  rw [nhds_discrete] at ht
  obtain ⟨s, hs⟩ := eventually_atTop.mp (tendsto_pure.mp ht)
  specialize hs (range d ∪ s) subset_union_right
  refine Eq.trans ?_ hs
  clear hs
  change _ = coeff m (∏ k ∈ range d ∪ s, (1 - (X : ℤ⟦X⟧) ^ f k))
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [union_insert]
    by_cases h : k ∈ range d ∪ s
    · rw [insert_eq_of_mem h]
      apply ih
    · have hkd : d ≤ k := Nat.le_of_not_gt (fun h' => h (mem_union_left _ (mem_range.mpr h')))
      have hkm : ¬ f k ≤ m := by have := hf k; omega
      rw [prod_insert h, mul_comm, mul_sub, mul_one, map_sub, coeff_mul_X_pow', if_neg hkm,
        sub_zero]
      apply ih

lemma coeff_tsum_high (f : ℕ → ℕ) (hf : ∀ k, k < f k) {m d : ℕ} (hm : m ≤ d) :
    coeff m (∑ k ∈ range d, (X : ℤ⟦X⟧) ^ f k) =
      coeff m (∑' k, (X : ℤ⟦X⟧) ^ f k) := by
  have hsum := summable_of_tendsto_order_atTop_nhds_top ℤ (order_tendsto f hf)
  have ht := (continuous_coeff ℤ m).continuousAt.tendsto.comp hsum.hasSum
  rw [nhds_discrete] at ht
  obtain ⟨s, hs⟩ := eventually_atTop.mp (tendsto_pure.mp ht)
  specialize hs (range d ∪ s) subset_union_right
  refine Eq.trans ?_ hs
  clear hs
  change _ = coeff m (∑ k ∈ range d ∪ s, (X : ℤ⟦X⟧) ^ f k)
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [union_insert]
    by_cases h : k ∈ range d ∪ s
    · rw [insert_eq_of_mem h]
      apply ih
    · have hkd : d ≤ k := Nat.le_of_not_gt (fun h' => h (mem_union_left _ (mem_range.mpr h')))
      have hkm : m ≠ f k := by have := hf k; omega
      rw [sum_insert h, map_add, coeff_X_pow, if_neg hkm, zero_add]
      apply ih

lemma mul_coeff_congr {p q p' q' : ℤ⟦X⟧} {d : ℕ}
    (hp : ∀ m ≤ d, coeff m p = coeff m p') (hq : ∀ m ≤ d, coeff m q = coeff m q') :
    ∀ m ≤ d, coeff m (p * q) = coeff m (p' * q') := by
  intro m hm
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t.1 + t.2 = m := mem_antidiagonal.mp ht
  rw [hp t.1 (by omega), hq t.2 (by omega)]

theorem finite_eq_infinite (d : ℕ) :
    let X : Polynomial ℤ := Polynomial.X
    let eta := X * ∏ k ∈ Icc 1 d, ((1 - X ^ (8 * k)) * (1 - X ^ (16 * k)))
    let theta := 1 + 2 * ∑ k ∈ Icc 1 d, X ^ (2 * k ^ 2)
    (eta * theta).coeff d =
      coeff d ((PowerSeries.X : ℤ⟦X⟧) *
        (∏' k : ℕ, (1 - PowerSeries.X ^ (8 * (k + 1)))) *
        (∏' k : ℕ, (1 - PowerSeries.X ^ (16 * (k + 1)))) *
        (1 + 2 * ∑' k : ℕ, PowerSeries.X ^ (2 * (k + 1) ^ 2))) := by
  dsimp only
  have hI : Icc 1 d = Ico 1 (d + 1) := by ext k; simp
  rw [hI, Finset.prod_mul_distrib, Finset.prod_Ico_eq_prod_range, Finset.prod_Ico_eq_prod_range,
    Finset.sum_Ico_eq_sum_range, ← mul_assoc, ← Polynomial.coeff_coe]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [map_mul, map_prod, map_sub, map_one, map_pow, map_add, map_sum, map_ofNat,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Nat.add_one_sub_one, add_comm 1]
  apply mul_coeff_congr _ _ d le_rfl
  · apply mul_coeff_congr
    · apply mul_coeff_congr
      · exact fun _ _ => rfl
      · exact fun m hm => coeff_tprod_high (fun k => 8 * (k+1)) (by intro k; omega) hm
    · exact fun m hm => coeff_tprod_high (fun k => 16 * (k+1)) (by intro k; omega) hm
  · intro m hm
    rw [map_add, map_add]
    congr 1
    apply mul_coeff_congr (fun _ _ => rfl) _ m hm
    exact fun k hk => coeff_tsum_high (fun j => 2 * (j+1)^2)
      (by intro j; nlinarith [Nat.zero_le (j*j)]) hk

end FourierSeries

-- Expand each finite Euler product through the coefficient under consideration.
open Finset Polynomial

lemma coeff_union_range {m d : ℕ} (hmd : m ≤ d) (s : Finset ℕ) :
    (∏ k ∈ range d ∪ s, (1 - (X : ℤ[X]) ^ (k + 1))).coeff m =
      (∏ k ∈ range d, (1 - (X : ℤ[X]) ^ (k + 1))).coeff m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.union_insert]
    by_cases h : k ∈ range d ∪ s
    · simpa [Finset.insert_eq_of_mem h] using ih
    · have hkm : ¬ k + 1 ≤ m := by
        have hkd : k ∉ range d := fun h' => h (Finset.mem_union_left _ h')
        simp only [mem_range, not_lt] at hkd
        omega
      rw [Finset.prod_insert h, mul_comm, mul_sub, mul_one, Polynomial.coeff_sub,
        Polynomial.coeff_mul_X_pow', if_neg hkm, sub_zero, ih]

lemma euler_coeff {m d : ℕ} (hmd : m ≤ d) :
    (∏ k ∈ range d, (1 - (X : ℤ[X]) ^ (k + 1))).coeff m =
      (PowerSeries.pentagonalSeries ℤ).coeff m := by
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.1
    (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ m)
  specialize ht (range d ∪ t) (Finset.subset_union_right)
  rw [← coeff_union_range hmd t, ← Polynomial.coeff_coe]
  convert ht using 2
  change Polynomial.coeToPowerSeries.ringHom (∏ k ∈ range d ∪ t, (1 - (X : ℤ[X]) ^ (k + 1))) = _
  rw [map_prod]
  simp

lemma mem_box_of_pentagonal_le {i : ℤ} {d : ℕ} (hi : pentagonal i ≤ d) :
    i ∈ Icc (-(d : ℤ)) (d : ℤ) := by
  have hp := two_mul_natCast_pentagonal i
  have h : (pentagonal i : ℤ) ≤ d := by exact_mod_cast hi
  rw [mem_Icc]
  rcases le_or_gt 1 i with hpos | hneg
  · have hmul : 0 ≤ i * (i - 1) := mul_nonneg (by omega) (by omega)
    constructor <;> nlinarith
  · have hmul : 0 ≤ i * (i + 1) := by
      by_cases hi : i = 0
      · simp [hi]
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    constructor <;> nlinarith [sq_nonneg i]

lemma base_coeff {d m : ℕ} (hm : m ≤ d) :
    (∏ k ∈ Icc 1 d, (1 - (X : ℤ[X]) ^ k)).coeff m =
    (∑ i ∈ Icc (-(d : ℤ)) (d : ℤ), monomial (pentagonal i) (Int.negOnePow i : ℤ)).coeff m := by
  have hI : Icc 1 d = Ico 1 (d + 1) := by ext k; simp
  rw [hI, Finset.prod_Ico_eq_prod_range]
  simp only [Nat.add_one_sub_one, add_comm 1]
  rw [euler_coeff hm, Polynomial.finsetSum_coeff]
  by_cases h : ∃ i, pentagonal i = m
  · obtain ⟨i, rfl⟩ := h
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Finset.sum_eq_single i]
    · simp only [coeff_monomial, if_true, Int.cast_id]
    · intro j hj hji
      simp [coeff_monomial, hji]
    · exact fun hi => False.elim (hi (mem_box_of_pentagonal_le hm))
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ h]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have he : pentagonal i ≠ m := fun he => h ⟨i, he⟩
    simp [coeff_monomial, he]

theorem dilated_coeff {a d m : ℕ} (ha : 0 < a) (hm : m ≤ d) :
    (∏ k ∈ Icc 1 d, (1 - (X : ℤ[X]) ^ (a * k))).coeff m =
    (∑ i ∈ Icc (-(d : ℤ)) (d : ℤ), monomial (a * pentagonal i) (Int.negOnePow i : ℤ)).coeff m := by
  have h := base_coeff (le_trans (Nat.div_le_self m a) hm)
  have eqn : (expand ℤ a (∏ k ∈ Icc 1 d, (1 - (X : ℤ[X]) ^ k))).coeff m =
      (expand ℤ a (∑ i ∈ Icc (-(d : ℤ)) (d : ℤ),
        monomial (pentagonal i) (Int.negOnePow i : ℤ))).coeff m := by
    simp only [coeff_expand ha, h]
  simpa only [map_prod, map_sub, map_one, map_pow, expand_X, ← pow_mul, map_sum,
    expand_monomial, Nat.mul_comm] using eqn

lemma theta_as_sum (d : ℕ) :
    (1 + 2 * ∑ k ∈ Icc 1 d, (X : ℤ[X]) ^ (2 * k ^ 2)) =
      ∑ x ∈ Icc (-(d : ℤ)) d, monomial (2 * x.natAbs ^ 2) (1 : ℤ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ d + 1), Nat.cast_succ,
      sum_Icc_succ_eq_add_endpoints, mul_add, ← add_assoc, ih]
    have hpos : ((d : ℤ) + 1).natAbs = d + 1 := rfl
    have hneg : (-((d : ℤ) + 1)).natAbs = d + 1 := by rw [Int.natAbs_neg, hpos]
    rw [hpos, hneg]
    simp only [X_pow_eq_monomial, two_mul]
    abel

lemma coeff_mul_agree {d : ℕ} {p q r s : ℤ[X]}
    (hp : ∀ m ≤ d, p.coeff m = r.coeff m)
    (hq : ∀ m ≤ d, q.coeff m = s.coeff m) (m : ℕ) (hm : m ≤ d) :
    (p*q).coeff m = (r*s).coeff m := by
  simp only [coeff_mul]
  apply sum_congr rfl
  rintro ⟨i,j⟩ hij
  have h : i + j = m := mem_antidiagonal.mp hij
  rw [hp i (by omega), hq j (by omega)]

lemma sum_sign_eq_ncard {α : Type*} (B : Finset α) (P : α → Prop) [DecidablePred P]
    (e : α → ℤ) (hB : ∀ a, P a → a ∈ B) :
    (∑ a ∈ B, if P a then ((e a).negOnePow : ℤ) else 0) =
      ({a | P a ∧ Even (e a)}.ncard : ℤ) - {a | P a ∧ Odd (e a)}.ncard := by
  classical
  have heq (a : α) :
      (if P a then ((e a).negOnePow : ℤ) else 0) =
      (if P a ∧ Even (e a) then 1 else 0) - (if P a ∧ Odd (e a) then 1 else 0) := by
    by_cases h : P a
    · rcases Int.even_or_odd (e a) with hp | hp
      · simp [h, hp, Int.not_odd_iff_even.mpr hp, Int.negOnePow_even _ hp]
      · simp [h, hp, Int.not_even_iff_odd.mpr hp, Int.negOnePow_odd _ hp]
    · simp [h]
  have hc (Q : ℤ → Prop) [DecidablePred Q] :
      {a | P a ∧ Q (e a)} = (↑(B.filter (fun a => P a ∧ Q (e a))) : Set α) := by
    ext a
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun h => ⟨hB a h.1, h⟩, And.right⟩
  simp_rw [heq]
  rw [sum_sub_distrib, hc Even, hc Odd]
  simp only [sum_boole, Set.ncard_coe_finset]

theorem coefficient_count (d : ℕ) :
    (((X : ℤ[X]) * ∏ k ∈ Icc 1 d, ((1 - X ^ (8*k)) * (1 - X ^ (16*k)))) *
      (1 + 2 * ∑ k ∈ Icc 1 d, X ^ (2*k^2))).coeff d =
      ({t : ℤ × ℤ × ℤ | 1 + 8 * pentagonal t.1 + 16 * pentagonal t.2.1 +
        2 * t.2.2.natAbs ^ 2 = d ∧ Even (t.1 + t.2.1)}.ncard : ℤ) -
      {t : ℤ × ℤ × ℤ | 1 + 8 * pentagonal t.1 + 16 * pentagonal t.2.1 +
        2 * t.2.2.natAbs ^ 2 = d ∧ Odd (t.1 + t.2.1)}.ncard := by
  classical
  let I := Icc (-(d : ℤ)) (d : ℤ)
  let S (a : ℕ) := ∑ i ∈ I, monomial (a * pentagonal i) (i.negOnePow : ℤ)
  let B := I ×ˢ (I ×ˢ I)
  let P (t : ℤ × ℤ × ℤ) := 1 + 8 * pentagonal t.1 + 16 * pentagonal t.2.1 +
      2 * t.2.2.natAbs ^ 2 = d
  have hB (t : ℤ × ℤ × ℤ) (ht : P t) : t ∈ B := by
    obtain ⟨i,j,x⟩ := t
    change 1 + 8 * pentagonal i + 16 * pentagonal j + 2 * x.natAbs ^ 2 = d at ht
    have hx : x.natAbs ≤ d := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) x.natAbs]
    have hx' : x ∈ I := by
      change x ∈ Icc (-(d : ℤ)) (d : ℤ)
      exact mem_Icc.mpr (by rw [← abs_le, ← Int.natCast_natAbs]; exact_mod_cast hx)
    exact mem_product.mpr ⟨mem_box_of_pentagonal_le (by dsimp; omega),
      mem_product.mpr ⟨mem_box_of_pentagonal_le (by dsimp; omega), hx'⟩⟩
  rw [prod_mul_distrib, ← mul_assoc, theta_as_sum]
  have hreplace := coeff_mul_agree
    (coeff_mul_agree (coeff_mul_agree (fun m _ => Eq.refl ((X : ℤ[X]).coeff m))
      (fun m hm => dilated_coeff (a := 8) (by decide) hm))
      (fun m hm => dilated_coeff (a := 16) (by decide) hm))
    (r := ((X : ℤ[X]) * S 8 * S 16))
    (fun m _ => Eq.refl ((∑ x ∈ I, monomial (2 * x.natAbs ^ 2) (1 : ℤ)).coeff m))
    d (le_refl d)
  rw [hreplace, ← sum_sign_eq_ncard B P (fun t => t.1+t.2.1) hB]
  simp only [S, B, P, sum_product, mul_sum, sum_mul, ← monomial_one_one_eq_X,
    monomial_mul_monomial, finsetSum_coeff, coeff_monomial, Int.negOnePow_add, Units.val_mul,
    one_mul, mul_one]
  conv_lhs =>
    arg 2; ext x
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  exact sum_comm

-- Convert pentagonal indices to ternary representations in one residue class.
lemma quadratic_exponent (i j x : ℤ) :
    ((1 + 8 * pentagonal i + 16 * pentagonal j + 2 * x.natAbs ^ 2 : ℕ) : ℤ) =
      2 * x ^ 2 + (2 * i + 4 * j - 1) ^ 2 + 8 * (j - i) ^ 2 := by
  push_cast
  rw [sq_abs]
  linear_combination 4 * two_mul_natCast_pentagonal i + 8 * two_mul_natCast_pentagonal j

lemma reindex (d : ℕ) (P : ℤ → Prop)
    (hP : ∀ a b : ℤ, a % 2 = b % 2 → (P a ↔ P b)) :
    {u : ℤ × ℤ × ℤ |
      1 + 8 * pentagonal u.1 + 16 * pentagonal u.2.1 + 2 * u.2.2.natAbs ^ 2 = d ∧
      P (u.1 + u.2.1)}.ncard =
    {v : ℤ × ℤ × ℤ |
      2 * v.1 ^ 2 + v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (d : ℤ) ∧
      v.2.1 % 2 = 1 ∧ (v.2.1 + 2 * v.2.2) % 3 = 2 ∧ P v.2.2}.ncard := by
  refine Set.ncard_congr (fun ⟨i, j, x⟩ _ ↦ (x, 2*i + 4*j - 1, j-i)) ?_ ?_ ?_
  · rintro ⟨i, j, x⟩ ⟨heq, hp⟩
    refine ⟨?_, by dsimp; omega, by dsimp; omega, ?_⟩
    · rw [← quadratic_exponent]
      exact_mod_cast heq
    · exact (hP (i+j) (j-i) (by omega)).mp hp
  · rintro ⟨i, j, x⟩ ⟨i', j', x'⟩ _ _ heq
    simp only [Prod.mk.injEq] at heq ⊢
    exact ⟨by omega, by omega, heq.1⟩
  · rintro ⟨x, a, z⟩ ⟨heq, hodd, h3, hp⟩
    dsimp at heq hodd h3 hp
    let j := (a + 2*z + 1) / 6
    let i := j - z
    have hA : 2*i + 4*j - 1 = a := by dsimp [i,j]; omega
    have hZ : j-i = z := by dsimp [i]; omega
    refine ⟨(i, j, x), ⟨?_, (hP (i+j) z (by dsimp [i]; omega)).mpr hp⟩, ?_⟩
    · change 1 + 8 * pentagonal i + 16 * pentagonal j + 2 * x.natAbs ^ 2 = d
      apply Int.ofNat_inj.mp
      rw [quadratic_exponent, hA, hZ]
      exact heq
    · exact congrArg (Prod.mk x) (Prod.ext hA hZ)

lemma signed_reindex (d : ℕ) :
    ({u : ℤ × ℤ × ℤ |
      1 + 8 * pentagonal u.1 + 16 * pentagonal u.2.1 + 2 * u.2.2.natAbs ^ 2 = d ∧
      Even (u.1 + u.2.1)}.ncard : ℤ) -
    {u : ℤ × ℤ × ℤ |
      1 + 8 * pentagonal u.1 + 16 * pentagonal u.2.1 + 2 * u.2.2.natAbs ^ 2 = d ∧
      Odd (u.1 + u.2.1)}.ncard =
    ({v : ℤ × ℤ × ℤ |
      2 * v.1 ^ 2 + v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (d : ℤ) ∧
      v.2.1 % 2 = 1 ∧ (v.2.1 + 2*v.2.2) % 3 = 2 ∧ Even v.2.2}.ncard : ℤ) -
    {v : ℤ × ℤ × ℤ |
      2 * v.1 ^ 2 + v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (d : ℤ) ∧
      v.2.1 % 2 = 1 ∧ (v.2.1 + 2*v.2.2) % 3 = 2 ∧ Odd v.2.2}.ncard := by
  rw [reindex d Even (by simp only [Int.even_iff]; omega),
    reindex d Odd (by simp only [Int.odd_iff]; omega)]

lemma lattice_set_eq {n : ℕ} (hn : n % 2 = 1) (P : ℤ → Prop) :
    {v : ℤ × ℤ × ℤ |
      2 * v.1 ^ 2 + v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (n : ℤ) ∧
      v.2.1 % 2 = 1 ∧ (v.2.1 + 2*v.2.2) % 3 = 2 ∧ P v.2.2} =
    {v ∈ CongruentNumber.B n | P v.2.2 ∧ (v.2.1 + 2*v.2.2) % 3 = 2} := by
  ext ⟨x, a, z⟩
  constructor
  · rintro ⟨heq, -, hr, hp⟩
    refine ⟨?_, hp, hr⟩
    change (n : ℤ) = 2*x^2 + a^2 + 8*z^2
    change 2*x^2 + a^2 + 8*z^2 = (n : ℤ) at heq
    linarith
  · rintro ⟨hd, hp, hr⟩
    refine ⟨?_, ?_, hr, hp⟩
    · change 2*x^2 + a^2 + 8*z^2 = (n : ℤ)
      change (n : ℤ) = 2*x^2 + a^2 + 8*z^2 at hd
      linarith
    · change a % 2 = 1
      have := y_residues hn hd
      omega

-- Reindex Euler's two pentagonal sums and cancel the residue-zero terms in pairs.
theorem signed_theta_expansion (n : ℕ) (hn : n % 2 = 1) :
    let X : Polynomial ℤ := Polynomial.X
    let eta := X * ∏ k ∈ Finset.Icc 1 n, ((1 - X ^ (8 * k)) * (1 - X ^ (16 * k)))
    let theta := 1 + 2 * ∑ k ∈ Finset.Icc 1 n, X ^ (2 * k ^ 2)
    (eta * theta).coeff n =
      ({u ∈ B n | Even u.2.2 ∧ u.2.1 % 4 = 1}.ncard : ℤ) -
       {u ∈ B n | Odd u.2.2 ∧ u.2.1 % 4 = 1}.ncard := by
  dsimp only
  rw [coefficient_count, signed_reindex, lattice_set_eq hn Even, lattice_set_eq hn Odd]
  exact (signed_mod_four_eq_mod_three hn).symm

-- Direct formula for the two representation counts in the original statement.
theorem counts_from_coefficient (n : ℕ) (hn : n % 2 = 1) :
    let X : Polynomial ℤ := Polynomial.X
    let eta := X * ∏ k ∈ Finset.Icc 1 n, ((1 - X ^ (8 * k)) * (1 - X ^ (16 * k)))
    let theta := 1 + 2 * ∑ k ∈ Finset.Icc 1 n, X ^ (2 * k ^ 2)
    2 * (eta * theta).coeff n = 2 * ((CongruentNumber.A n).ncard : ℤ) - (B n).ncard := by
  dsimp only
  rw [signed_theta_expansion n hn]
  have hfin := finite_B n
  have hcount := parity_difference n hfin
  have heven := sign_pairing hn hfin Even
  have hodd := sign_pairing hn hfin Odd
  omega

end OMA.R_CongruentNumber_Tunnell_odd_R3

/-
# Local properties of the congruent-number curves
-/

namespace TunnellCoates

open WeierstrassCurve WeierstrassCurve.Affine


lemma E_discriminant {K : Type*} [CommRing K] (n : K) : (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).Δ = 64*n^6 := by
  simp [Δ, b₂,b₄,b₆,b₈]
  ring

lemma E_equation {K : Type*} [CommRing K] (n x y : K) :
    (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).toAffine.Equation x y ↔ y^2 = x^3-n^2*x := by
  simp [Affine.equation_iff,sub_eq_add_neg]

lemma E_elliptic {K : Type*} [Field K] {n : K} (h2 : (2:K) ≠ 0) (hn : n ≠ 0) :
    (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).IsElliptic := by
  constructor
  rw [E_discriminant, show (64:K)=(2:K)^6 by norm_num, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hn)

lemma card_points {K : Type*} [Field K] [Fintype K] [DecidableEq K] (n : K)
    [(⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).IsElliptic] : Nat.card (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).toAffine.Point =
    (Finset.univ.filter (fun xy : K × K => xy.2^2 = xy.1^3-n^2*xy.1)).card + 1 := by
  classical
  have eqv := (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).toAffine.pointEquiv.trans
    ((Equiv.subtypeEquivRight (fun xy : K×K => E_equation n xy.1 xy.2)).optionCongr)
  calc
    _ = Nat.card (Option {xy : K×K // xy.2^2 = xy.1^3-n^2*xy.1}) := Nat.card_congr eqv
    _ = _ := by simp [Nat.card_eq_fintype_card, Fintype.card_subtype]


end TunnellCoates

/- # Good reduction and auxiliary primes for the congruent-number curve -/

namespace TunnellCoates

open WeierstrassCurve WeierstrassCurve.Affine

lemma card_sq_fiber_le_two {K : Type*} [Field K] [Fintype K] [DecidableEq K] (c : K) :
    (Finset.univ.filter (fun y : K => y^2 = c)).card ≤ 2 := by
  by_cases h : ∃ a : K, a^2 = c
  · obtain ⟨a, rfl⟩ := h
    apply (Finset.card_le_card (t := {a, -a}) ?_).trans Finset.card_le_two
    intro y hy
    simpa [sq_eq_sq_iff_eq_or_eq_neg] using hy
  · simp [Finset.filter_eq_empty_iff.mpr (fun y _ hy => h ⟨y,hy⟩)]

lemma card_points_lt_twice {p : ℕ} [Fact p.Prime] (n : ZMod p) (hn : n ≠ 0) :
    (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2^2 = xy.1^3-n^2*xy.1)).card + 1
      < 2*p := by
  classical
  let C := fun x : ZMod p => (Finset.univ.filter (fun y : ZMod p => y^2=x^3-n^2*x)).card
  have hc : (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2^2=xy.1^3-n^2*xy.1)).card =
      ∑ x : ZMod p, C x := by
    simp only [C, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have hcard : (Finset.univ.filter (fun y : ZMod p => y=0)).card=1 := by
    rw [show Finset.univ.filter (fun y : ZMod p => y=0) = {0} by ext; simp]; simp
  have hzero : C 0 = 1 := by simpa [C] using hcard
  have hroot : C n = 1 := by simpa [C, pow_succ n 2] using hcard
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod p))) (f := fun x =>
      C x + (if x = 0 then 1 else 0) + (if x = n then 1 else 0)) (g := fun _ => 2)
    (fun x _ => by
      by_cases hx : x = 0
      · subst x; simp [hzero, hn.symm]
      by_cases hx' : x = n
      · subst x; simp [hroot, hn]
      simpa [hx, hx'] using card_sq_fiber_le_two (x^3-n^2*x))
  simp [Finset.sum_add_distrib] at hsum
  rw [hc]
  omega

lemma non_anomalous_good_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n : ZMod p) (hn : n ≠ 0) :
    ¬ p ∣ (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2^2=xy.1^3-n^2*xy.1)).card + 1 := by
  have h2 : (2:ZMod p) ≠ 0 := by
    change ((2:ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
  let W : WeierstrassCurve (ZMod p) := ⟨0,0,0,-n^2,0⟩
  have : W.IsElliptic := E_elliptic h2 hn
  have H0 : W.toAffine.Equation 0 0 := by simp [W]
  let R := Affine.Point.mk H0
  have hR : R ≠ 0 := Affine.Point.some_ne_zero _
  have r2 : (2:ℕ) • R=0 := by
    rw [two_nsmul]; apply Affine.Point.add_self_of_Y_eq; simp [W,Affine.negY]
  have hd := addOrderOf_dvd_natCard R
  rw [addOrderOf_eq_prime r2 hR, card_points] at hd
  let k := (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2^2=xy.1^3-n^2*xy.1)).card + 1
  have hpos : 0 < k := Nat.zero_lt_succ _
  have hbound : k < 2*p := card_points_lt_twice _ hn
  change 2 ∣ k at hd
  rintro ⟨m,hm⟩
  change k = p*m at hm
  have hmpos : 0 < m := by by_contra! hh; simp [show m=0 by omega] at hm
  have hmlt : m < 2 := by
    by_contra! ht
    have hh := Nat.mul_le_mul_left p ht
    omega
  have hm1 : m = 1 := by omega
  have hk : k = p := by simpa [hm1] using hm
  rw [hk] at hd
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).mp hd).symm

lemma four_dvd_points {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n : ZMod p) (hn : n ≠ 0) :
    4 ∣ (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2^2=xy.1^3-n^2*xy.1)).card + 1 := by
  have h2 : (2:ZMod p) ≠ 0 := by
    change ((2:ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
  let W : WeierstrassCurve (ZMod p) := ⟨0,0,0,-n^2,0⟩
  have : W.IsElliptic := E_elliptic h2 hn
  have H0 : W.toAffine.Equation 0 0 := by simp [W]
  have Hn : W.toAffine.Equation n 0 := by simp [W,E_equation, pow_succ n 2]
  let R := Affine.Point.mk H0
  let S := Affine.Point.mk Hn
  have hR : R ≠ 0 := Affine.Point.some_ne_zero _
  have hS : S ≠ 0 := Affine.Point.some_ne_zero _
  have hSR : S ≠ R := by
    change Affine.Point.some _ _ _ ≠ Affine.Point.some _ _ _
    simp [hn]
  have r2 : (2:ℕ) • R=0 := by
    rw [two_nsmul]; apply Affine.Point.add_self_of_Y_eq; simp [W,Affine.negY]
  have s2 : (2:ℕ) • S=0 := by
    rw [two_nsmul]; apply Affine.Point.add_self_of_Y_eq; simp [W,Affine.negY]
  have hord := addOrderOf_eq_prime r2 hR
  let H := AddSubgroup.zmultiples R
  have hnon : S ∉ H := by
    rintro ⟨m,hm⟩
    have hred : (m % 2) • R = S := by
      simpa [hord, hm] using (mod_addOrderOf_zsmul R m)
    have hlo := Int.emod_nonneg m (by decide : (2:ℤ) ≠ 0)
    have hhi := Int.emod_lt_of_pos m (by decide : 0 < (2:ℤ))
    generalize hr : m % 2 = a at hred hlo hhi
    interval_cases a
    · exact hS (by simpa using hred.symm)
    · exact hSR (by simpa using hred.symm)
  have hco : addOrderOf (S : W.toAffine.Point ⧸ H) = 2 :=
    addOrderOf_eq_prime (by simp only [← QuotientAddGroup.mk_nsmul, s2, QuotientAddGroup.mk_zero])
      (fun h => hnon ((QuotientAddGroup.eq_zero_iff _).mp h))
  have hdiv := addOrderOf_dvd_natCard (S : W.toAffine.Point ⧸ H)
  rw [hco] at hdiv
  rw [← card_points n, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H,
    Nat.card_zmultiples, hord]
  omega

lemma ordinary_split_good_prime {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    (n : ZMod p) (hn : n ≠ 0) :
    ¬ (p : ℤ) ∣ ((p : ℤ) - (Finset.univ.filter
      (fun xy : ZMod p × ZMod p => xy.2^2=xy.1^3-n^2*xy.1)).card) := by
  let N := (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2^2=xy.1^3-n^2*xy.1)).card
  have h4 : 4 ∣ N+1 := four_dvd_points (by omega) n hn
  have hb : N+1 < 2*p := card_points_lt_twice n hn
  have hpos : 0 < N := by omega
  have hneq : N ≠ p := by omega
  change ¬ (p : ℤ) ∣ (p : ℤ) - (N : ℤ)
  intro h
  have h' : (p : ℤ) ∣ (N : ℤ) := by exact dvd_sub_self_left.mp h
  have hd : p ∣ N := by exact_mod_cast h'
  obtain ⟨m,hm⟩ := hd
  by_cases hm2 : 2 ≤ m
  · have hh := Nat.mul_le_mul_left p hm2
    omega
  have h1 : m=1 := by by_contra! hh; simp [show m=0 by omega] at hm; omega
  exact hneq (by simpa [h1] using hm)

/-- Arbitrarily large split, ordinary, non-anomalous good primes for the CM curve. -/
theorem exists_aux_prime {n : ℕ} (hn : 0<n) (B : ℕ) :
    ∃ p : ℕ, ∃ hp : p.Prime, B < p ∧ p % 4 = 1 ∧ ¬ p ∣ 2*n ∧
      (letI : Fact p.Prime := ⟨hp⟩
       let N := (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
         xy.2^2=xy.1^3-(n : ZMod p)^2*xy.1)).card
       (¬ p ∣ N+1) ∧ ¬ (p : ℤ) ∣ (p : ℤ)-(N : ℤ)) := by
  obtain ⟨p,hp,hgt,hcong⟩ := Nat.exists_prime_gt_modEq_one (max (2*n) B) (by decide : 4 ≠ 0)
  haveI : Fact p.Prime := ⟨hp⟩
  have hk : p % 4 = 1 := hcong
  have hp2 : p ≠ 2 := by omega
  have hnd : ¬ p ∣ 2*n := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hnz : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hnd (dvd_mul_of_dvd_right h 2)
  exact ⟨p,hp, by omega,hk,hnd,non_anomalous_good_prime hp2 _ hnz,
    ordinary_split_good_prime hk _ hnz⟩


end TunnellCoates

/- # Rational points of infinite order on the congruent-number elliptic curve. -/

namespace TunnellCoates

open WeierstrassCurve WeierstrassCurve.Affine
open OMA.R_CongruentNumber_Tunnell_odd_R3


lemma xCoord_double {n x y : ℚ} (H : (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    (((2:ℕ) • (Affine.Point.some x y H)).xRep 0) = ((x^2+n^2)/(2*y))^2 := by
  have h := (E_equation n x y).mp H.1
  have hn : y ≠ (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).toAffine.negY x y := by
    simp only [Affine.negY,zero_mul,sub_zero]
    exact fun e => hy (by linarith)
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hn]
  change (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).toAffine.addX _ _ _ = _
  rw [Affine.slope_of_Y_ne rfl hn]
  simp only [Affine.addX, Affine.negY,zero_mul,mul_zero,add_zero,sub_zero]
  field_simp
  linear_combination -(32 * x) * h

lemma negative_coord_non_torsion {n : ℚ} (hn : padicValRat 2 n = 0) (hn0 : n ≠ 0)
    (P : (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).toAffine.Point) (hp : padicValRat 2 (P.xRep 0) < 0) : ¬ IsOfFinAddOrder P := by
  intro hfin
  let M := AddSubmonoid.multiples P
  obtain ⟨Q,hQ,hmin⟩ := Set.exists_min_image (M : Set (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).toAffine.Point)
    (fun R => padicValRat 2 (R.xRep 0)) hfin.finite_multiples ⟨P,AddSubmonoid.mem_multiples P⟩
  have hneg := (hmin P (AddSubmonoid.mem_multiples P)).trans_lt hp
  have hmin' := hmin (2 • Q) (M.nsmul_mem hQ 2)
  cases Q with
  | zero => change padicValRat 2 1 < 0 at hneg; norm_num at hneg
  | some x y H =>
    change padicValRat 2 x < 0 at hneg
    have heq := (E_equation n x y).mp H.1
    have hy := y_ne_zero hn hneg heq
    rw [xCoord_double H hy] at hmin'
    change padicValRat 2 x ≤ _ at hmin'
    have hlt := (double_val hn hn0 hy heq).2 hneg
    omega

lemma infinite_order_of_infinite_coordinates (n : ℕ) (hn : n%2=1)
    (h : {p : ℚ × ℚ | p.2^2=p.1^3-(n : ℚ)^2*p.1}.Infinite) :
    ∃ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬ IsOfFinAddOrder P := by
  have hn' := parameter_val hn
  have hn0 : (n : ℚ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).IsElliptic := E_elliptic (by norm_num) hn0
  have hex : ∃ x y : ℚ, y ≠ 0 ∧ y^2=x^3-(n:ℚ)^2*x := by
    by_contra! hall
    have hsmall : {p : ℚ × ℚ | p.2^2=p.1^3-(n : ℚ)^2*p.1} ⊆
        {(0,0),((n:ℚ),0),(-(n:ℚ),0)} := by
      rintro ⟨x,y⟩ heq
      change y^2=x^3-(n : ℚ)^2*x at heq
      have hy : y=0 := by by_contra hy; exact hall x y hy heq
      subst y
      have hprod : x * (x-n)*(x+n) = 0 := by linear_combination -heq
      rcases (mul_eq_zero.mp hprod) with hnz|hnz
      · rcases (mul_eq_zero.mp hnz) with u|u
        · simp [u]
        · simp [sub_eq_zero.mp u]
      · simp [eq_neg_of_add_eq_zero_left hnz]
    exact h ((Set.toFinite _).subset hsmall)
  obtain ⟨x,y,hy,heq⟩ := hex
  let t := (x^2 + (n : ℚ)^2) / (2*y)
  obtain ⟨v, hv⟩ := double_point hn0 hy heq
  change v^2 = (t^2)^3 - (n : ℚ)^2 * (t^2) at hv
  let P := Affine.Point.mk ((E_equation _ _ _).mpr hv)
  refine ⟨P, negative_coord_non_torsion hn' hn0 P ?_⟩
  change padicValRat 2 (t^2) < 0
  exact (double_val hn' hn0 hy heq).1


end TunnellCoates

/- # The real-period integral for the congruent-number family -/

namespace TunnellCoates

open MeasureTheory Set Filter
open scoped Topology


theorem realPeriod_eq {n : ℝ} (hn : 0 < n) :
    (∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹) = (∫ x in Ioi (1:ℝ), (Real.sqrt (x^3-(1:ℝ)^2*x))⁻¹) / Real.sqrt n := by
  let f := fun a x : ℝ => (Real.sqrt (x^3-a^2*x))⁻¹
  have hs : ∀ x : ℝ, f n (n*x) = (n * Real.sqrt n)⁻¹ * f 1 x := by
    intro x
    dsimp [f]
    rw [show (n*x)^3-n^2*(n*x) = (n^2 * n)*(x^3-1^2*x) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq hn.le]
    ring
  have ht := integral_comp_mul_left_Ioi' (f n) 1 hn
  simp only [mul_one, smul_eq_mul, hs, integral_const_mul] at ht
  change ∫ x in Ioi n, f n x = (∫ x in Ioi 1, f 1 x) / Real.sqrt n
  rw [← ht]
  field_simp

lemma realPeriod_one_pos : 0 < (∫ x in Ioi (1:ℝ), (Real.sqrt (x^3-(1:ℝ)^2*x))⁻¹) := by
  let f := fun x : ℝ => (Real.sqrt (x^3-x))⁻¹
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hnear : IntegrableOn f (Ioc 1 2) := by
    have H := (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1)
      (by norm_num : (-1:ℝ) < -(1/2:ℝ))).comp_sub_right 1
    have HH : IntegrableOn (fun x : ℝ => (x-1)^(-(1/2):ℝ)) (Ioc 1 2) := by
      norm_num only [zero_add, one_add_one_eq_two] at H
      exact H.1
    apply Integrable.mono HH hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx1 : 0 < x-1 := sub_pos.mpr hx.1
    have hs : x-1 ≤ x^3-x := by
      nlinarith [mul_nonneg hx1.le (sq_nonneg x), sq_nonneg (x-1)]
    dsimp [f]
    rw [abs_of_nonneg (by positivity),
      abs_of_nonneg (Real.rpow_nonneg hx1.le _), Real.rpow_neg hx1.le, ← Real.sqrt_eq_rpow]
    exact inv_anti₀ (Real.sqrt_pos.mpr hx1) (Real.sqrt_le_sqrt hs)
  have hfar : IntegrableOn f (Ioi 2) := by
    have H := (integrableOn_Ioi_rpow_of_lt (c:=2) (by norm_num : -(3/2:ℝ) < -1)
      (by norm_num)).const_mul 2
    apply Integrable.mono H hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx2 : 2 < x := hx
    have hx0 : 0 < x := by linarith
    have hsq : x^3 ≤ 4*(x^3-x) := by nlinarith [mul_nonneg hx0.le (sq_nonneg (x-2))]
    have hroot := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)] at hroot
    norm_num at hroot
    have hpos : 0 < x^3-x := by nlinarith [pow_pos hx0 3]
    have he : x^(3/2:ℝ) = Real.sqrt (x^3) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hx0.le]
      norm_num
    dsimp [f]
    rw [abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), Real.rpow_neg hx0.le, he]
    rw [← div_eq_mul_inv, ← one_div]
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_pos.mpr (pow_pos hx0 3))).mpr
    simpa using hroot
  have hint : IntegrableOn f (Ioi 1) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (1:ℝ) ≤ 2)]
    exact hnear.union hfar
  change 0 < ∫ x in Ioi 1, (Real.sqrt (x^3-1^2*x))⁻¹
  simp only [one_pow, one_mul]
  change 0 < ∫ x in Ioi 1, f x
  rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun x => by dsimp [f]; positivity) hint]
  apply lt_of_lt_of_le (a := 0) (b := volume (Ioo (2:ℝ) 3)) (by simp <;> norm_num) (measure_mono ?_)
  intro x hx
  have hpos : 0 < x^3-x := by
    obtain ⟨ha,hb⟩ := hx
    nlinarith [mul_pos (by linarith : 0<x) (by nlinarith : 0 < x^2-1)]
  exact ⟨(inv_pos.mpr (Real.sqrt_pos.mpr hpos)).ne', by change 1 < x; have := hx.1; linarith⟩

theorem realPeriod_pos {n : ℝ} (hn : 0<n) : 0 < (∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹) := by
  rw [realPeriod_eq hn]
  exact div_pos realPeriod_one_pos (Real.sqrt_pos.mpr hn)


end TunnellCoates


/- # The congruent-number obstruction for a rational square (Fermat's right triangle theorem) -/

/- The proof in this section (Fermat's right triangle theorem by descent, and its consequence that 1 is not a
congruent number) is adapted from FcProofs/CongruentNumberOne.lean in formal-conjectures-proofs,
Copyright (c) 2026 Daniel Veljjanoski, released under the MIT license. -/

namespace TunnellOne

/-- Descent step. From `y ≠ 0`, `x ^ 2 = m ^ 2 + n ^ 2` and `y ^ 2 = 2 * m * n` with `m` even,
`n` odd and `m`, `n` coprime, we get a solution of `R ^ 4 - S ^ 4 = v ^ 2` in nonzero integers
with `R ^ 2 < x ^ 2`. -/
theorem descent_step {x y m n : ℤ} (hy : y ≠ 0)
    (h1 : x ^ 2 = m ^ 2 + n ^ 2) (h2 : y ^ 2 = 2 * m * n) (hg : Int.gcd m n = 1)
    (hm : m % 2 = 0) (hn : n % 2 = 1) :
    ∃ R S v : ℤ, R ≠ 0 ∧ S ≠ 0 ∧ v ≠ 0 ∧ R ^ 4 - S ^ 4 = v ^ 2 ∧ R ^ 2 < x ^ 2 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = 2 * m' := ⟨m / 2, by omega⟩
  have hye : Even y := (Int.even_pow' two_ne_zero).mp ⟨2 * m' * n, by rw [h2]; ring⟩
  obtain ⟨y', rfl⟩ := hye
  have hy' : y' ≠ 0 := by
    rintro rfl
    exact hy (by simp)
  -- `m' * n` is a square and `m'`, `n` are coprime, so both are squares up to sign
  have h3 : m' * n = y' ^ 2 := by
    have : 4 * (m' * n) = 4 * y' ^ 2 := by linear_combination (-1 : ℤ) * h2
    linarith
  have hc : IsCoprime m' n := (Int.isCoprime_iff_gcd_eq_one.mpr hg).of_mul_left_right
  obtain ⟨u, hu⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc) h3
  obtain ⟨v, hv⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc.symm)
    (by rw [mul_comm]; exact h3)
  have hm2 : m' ^ 2 = u ^ 4 := by rcases hu with h | h <;> rw [h] <;> ring
  have hn2 : n ^ 2 = v ^ 4 := by rcases hv with h | h <;> rw [h] <;> ring
  have hy2 : y' ^ 2 ≠ 0 := pow_ne_zero 2 hy'
  have hm'0 : m' ≠ 0 := by
    rintro rfl
    exact hy2 (by rw [← h3]; ring)
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hy2 (by rw [← h3]; ring)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rcases hu with h | h <;> exact hm'0 (by rw [h]; ring)
  have hv0 : v ≠ 0 := by
    rintro rfl
    rcases hv with h | h <;> exact hn0 (by rw [h]; ring)
  have hv2odd : v ^ 2 % 2 = 1 := by rcases hv with h | h <;> omega
  -- `x ^ 2 = (2 * u ^ 2) ^ 2 + (v ^ 2) ^ 2` is a second primitive Pythagorean triple
  have hpt : PythagoreanTriple (2 * u ^ 2) (v ^ 2) x := by
    show 2 * u ^ 2 * (2 * u ^ 2) + v ^ 2 * v ^ 2 = x * x
    linear_combination (-1 : ℤ) * h1 - 4 * hm2 - hn2
  have hgcd2 : Int.gcd (2 * u ^ 2) (v ^ 2) = 1 := by
    have e1 : (2 * u ^ 2) ^ 2 = (2 * m') ^ 2 := by linear_combination (-4 : ℤ) * hm2
    have e2 : (v ^ 2) ^ 2 = n ^ 2 := by linear_combination (-1 : ℤ) * hn2
    have hc2 : IsCoprime ((2 * u ^ 2) ^ 2) ((v ^ 2) ^ 2) := by
      rw [e1, e2]
      exact (Int.isCoprime_iff_gcd_eq_one.mpr hg).pow
    exact Int.isCoprime_iff_gcd_eq_one.mp
      ((IsCoprime.pow_iff (by norm_num) (by norm_num)).mp hc2)
  obtain ⟨M, N, hcase, hxMN, hMN, -⟩ :=
    PythagoreanTriple.coprime_classification.mp ⟨hpt, hgcd2⟩
  rcases hcase with ⟨-, h⟩ | ⟨h21, h22⟩
  · exfalso
    have : v ^ 2 = 2 * (M * N) := by rw [h]; ring
    omega
  -- `M * N = u ^ 2` with `M`, `N` coprime, so both are squares up to sign
  have h4 : M * N = u ^ 2 := by linarith
  obtain ⟨R, hR⟩ := Int.sq_of_gcd_eq_one hMN h4
  obtain ⟨S, hS⟩ := Int.sq_of_gcd_eq_one (by rwa [Int.gcd_comm]) (by rw [mul_comm]; exact h4)
  have hM2 : M ^ 2 = R ^ 4 := by rcases hR with h | h <;> rw [h] <;> ring
  have hN2 : N ^ 2 = S ^ 4 := by rcases hS with h | h <;> rw [h] <;> ring
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  have hM0 : M ≠ 0 := by
    rintro rfl
    exact hu2 (by rw [← h4]; ring)
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact hu2 (by rw [← h4]; ring)
  have hR0 : R ≠ 0 := by
    rintro rfl
    rcases hR with h | h <;> exact hM0 (by rw [h]; ring)
  have hS0 : S ≠ 0 := by
    rintro rfl
    rcases hS with h | h <;> exact hN0 (by rw [h]; ring)
  refine ⟨R, S, v, hR0, hS0, hv0, by linear_combination (-1 : ℤ) * hM2 + hN2 - h22, ?_⟩
  -- size: `R ^ 2 ≤ R ^ 4 = M ^ 2 < M ^ 2 + N ^ 2 ≤ (M ^ 2 + N ^ 2) ^ 2 = x ^ 2`
  have hx2 : x ^ 2 = (M ^ 2 + N ^ 2) ^ 2 := by
    rcases hxMN with h | h
    · rw [h]
    · rw [h]
      ring
  have hR1 : 1 ≤ R ^ 2 := by
    have : 0 < R ^ 2 := by positivity
    omega
  have hN1 : 1 ≤ N ^ 2 := by
    have : 0 < N ^ 2 := by positivity
    omega
  have hR4 : R ^ 2 ≤ R ^ 4 := by nlinarith
  have ht : R ^ 2 + 1 ≤ M ^ 2 + N ^ 2 := by linarith
  have ht2 : M ^ 2 + N ^ 2 ≤ (M ^ 2 + N ^ 2) ^ 2 := by nlinarith
  linarith

/-- Strong induction on `|x|` for Fermat's right triangle theorem. -/
theorem fermat_right_triangle_aux : ∀ N : ℕ, ∀ x y z : ℤ, x.natAbs = N → x ≠ 0 → y ≠ 0 → z ≠ 0 →
    x ^ 4 - y ^ 4 ≠ z ^ 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro x y z hxN hx hy hz heq
    by_cases hg : Int.gcd x y = 1
    · -- Coprime case: `(z, y ^ 2, x ^ 2)` is a primitive Pythagorean triple.
      have hpt : PythagoreanTriple z (y ^ 2) (x ^ 2) := by
        show z * z + y ^ 2 * y ^ 2 = x ^ 2 * x ^ 2
        linear_combination (-1 : ℤ) * heq
      have hgz : Int.gcd z (y ^ 2) = 1 := by
        have hc : IsCoprime (x ^ 4) (y ^ 2) := (Int.isCoprime_iff_gcd_eq_one.mpr hg).pow
        have hc' : IsCoprime (x ^ 4 + y ^ 2 * (-(y ^ 2))) (y ^ 2) := hc.add_mul_left_left _
        have e : x ^ 4 + y ^ 2 * (-(y ^ 2)) = z ^ 2 := by linear_combination heq
        rw [e] at hc'
        exact Int.isCoprime_iff_gcd_eq_one.mp ((IsCoprime.pow_left_iff (by norm_num)).mp hc')
      obtain ⟨m, n, hcase, hx2, hmn, hpar⟩ :=
        PythagoreanTriple.coprime_classification.mp ⟨hpt, hgz⟩
      have hxpos : 0 < x ^ 2 := by positivity
      have hx2' : x ^ 2 = m ^ 2 + n ^ 2 := by
        rcases hx2 with h | h
        · exact h
        · exfalso
          linarith [sq_nonneg m, sq_nonneg n]
      rcases hcase with ⟨-, hy2⟩ | ⟨hz', hy2⟩
      · -- `y ^ 2 = 2 * m * n`: the descent step gives a smaller solution.
        have key : ∃ R S v : ℤ, R ≠ 0 ∧ S ≠ 0 ∧ v ≠ 0 ∧ R ^ 4 - S ^ 4 = v ^ 2 ∧
            R ^ 2 < x ^ 2 := by
          rcases hpar with ⟨hm, hn⟩ | ⟨hm, hn⟩
          · exact descent_step hy hx2' hy2 hmn hm hn
          · exact descent_step hy (by rw [hx2']; ring) (by rw [hy2]; ring)
              (by rwa [Int.gcd_comm]) hn hm
        obtain ⟨R, S, v, hR, hS, hv, hRS, hlt⟩ := key
        exact ih R.natAbs (by rw [← hxN]; exact Int.natAbs_lt_iff_sq_lt.mpr hlt) R S v rfl
          hR hS hv hRS
      · -- `z = 2 * m * n` and `y ^ 2 = m ^ 2 - n ^ 2`: then `m ^ 4 - n ^ 4 = (x * y) ^ 2`.
        have hm0 : m ≠ 0 := by
          rintro rfl
          exact hz (by rw [hz']; ring)
        have hn0 : n ≠ 0 := by
          rintro rfl
          exact hz (by rw [hz']; ring)
        have hn1 : 0 < n ^ 2 := by positivity
        refine ih m.natAbs (by rw [← hxN]; exact Int.natAbs_lt_iff_sq_lt.mpr (by linarith))
          m n (x * y) rfl hm0 hn0 (mul_ne_zero hx hy) ?_
        linear_combination (-(y ^ 2)) * hx2' - (m ^ 2 + n ^ 2) * hy2
    · -- Common factor `g`: divide it out.
      have hg0 : Int.gcd x y ≠ 0 := fun h => hx (Int.gcd_eq_zero_iff.mp h).1
      obtain ⟨g, hgdef⟩ : ∃ g : ℤ, g = (Int.gcd x y : ℤ) := ⟨_, rfl⟩
      obtain ⟨x', hx'⟩ : g ∣ x := hgdef ▸ Int.gcd_dvd_left ..
      obtain ⟨y', hy'⟩ : g ∣ y := hgdef ▸ Int.gcd_dvd_right ..
      have hgne : g ≠ 0 := by
        rw [hgdef]
        exact_mod_cast hg0
      have hdvd : g ^ 2 ∣ z := by
        have h : (g ^ 2) ^ 2 ∣ z ^ 2 := ⟨x' ^ 4 - y' ^ 4, by rw [← heq, hx', hy']; ring⟩
        exact (Int.pow_dvd_pow_iff (by norm_num)).mp h
      obtain ⟨z', hz'⟩ := hdvd
      have hx'0 : x' ≠ 0 := by
        rintro rfl
        exact hx (by rw [hx']; ring)
      have hy'0 : y' ≠ 0 := by
        rintro rfl
        exact hy (by rw [hy']; ring)
      have hz'0 : z' ≠ 0 := by
        rintro rfl
        exact hz (by rw [hz']; ring)
      have heq' : x' ^ 4 - y' ^ 4 = z' ^ 2 := by
        have h : g ^ 4 * (x' ^ 4 - y' ^ 4) = g ^ 4 * z' ^ 2 := by
          have h0 := heq
          rw [hx', hy', hz'] at h0
          linear_combination h0
        exact mul_left_cancel₀ (pow_ne_zero 4 hgne) h
      have hlt : x'.natAbs < N := by
        have h1 : x.natAbs = Int.gcd x y * x'.natAbs := by
          conv_lhs => rw [hx']
          rw [Int.natAbs_mul, hgdef, Int.natAbs_natCast]
        have h2 : 0 < x'.natAbs := Int.natAbs_pos.mpr hx'0
        have h3 : 2 ≤ Int.gcd x y := by omega
        rw [← hxN, h1]
        nlinarith
      exact ih x'.natAbs hlt x' y' z' rfl hx'0 hy'0 hz'0 heq'

/-- **Fermat's right triangle theorem**, in the form: `x ^ 4 - y ^ 4 = z ^ 2` has no solution in
nonzero integers. -/
theorem fermat_right_triangle (x y z : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 4 - y ^ 4 ≠ z ^ 2 :=
  fermat_right_triangle_aux x.natAbs x y z rfl hx hy hz

/-- `2` is not the square of a rational number. -/
theorem not_exists_sq_eq_two_rat : ¬ ∃ q : ℚ, q ^ 2 = 2 := by
  rintro ⟨q, hq⟩
  have h : IsSquare ((2 : ℕ) : ℚ) := ⟨q, by push_cast; rw [← hq]; ring⟩
  rw [Rat.isSquare_natCast_iff] at h
  exact absurd h (by norm_num)

/-- **1 is not a congruent number**: no right triangle with rational sides has area `1`. -/
theorem not_congruentNumber_one : ¬ CongruentNumber.congruentNumber 1 := by
  rintro ⟨a, b, c, habc, hab⟩
  have hab2 : a * b = 2 := by
    have h : (1 : ℚ) = 2⁻¹ * a * b := by exact_mod_cast hab
    linarith
  -- `a ^ 2 ≠ b ^ 2`: `a = b` gives `a ^ 2 = 2`, and `a = -b` gives `a * b ≤ 0`
  have hne : a ^ 2 ≠ b ^ 2 := by
    intro h
    have h' : (a - b) * (a + b) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h1 | h1
    · exact not_exists_sq_eq_two_rat ⟨a, by linear_combination a * h1 + hab2⟩
    · nlinarith [sq_nonneg b]
  -- clear denominators
  set D : ℤ := ((a.den * b.den * c.den : ℕ) : ℤ) with hD
  have hDpos : 0 < D := by positivity
  have hDq : (D : ℚ) = (a.den : ℚ) * b.den * c.den := by simp [hD]
  have ha := Rat.mul_den_eq_num a
  have hb := Rat.mul_den_eq_num b
  have hc := Rat.mul_den_eq_num c
  set A : ℤ := a.num * (b.den * c.den) with hA
  set B : ℤ := b.num * (a.den * c.den) with hB
  set C : ℤ := c.num * (a.den * b.den) with hC
  have hAq : (A : ℚ) = a * D := by rw [hDq, hA]; push_cast; rw [← ha]; ring
  have hBq : (B : ℚ) = b * D := by rw [hDq, hB]; push_cast; rw [← hb]; ring
  have hCq : (C : ℚ) = c * D := by rw [hDq, hC]; push_cast; rw [← hc]; ring
  have e1 : A ^ 2 + B ^ 2 = C ^ 2 := by
    have : (A : ℚ) ^ 2 + (B : ℚ) ^ 2 = (C : ℚ) ^ 2 := by
      rw [hAq, hBq, hCq]; linear_combination (D : ℚ) ^ 2 * habc
    exact_mod_cast this
  have e2 : A * B = 2 * D ^ 2 := by
    have : (A : ℚ) * (B : ℚ) = 2 * (D : ℚ) ^ 2 := by
      rw [hAq, hBq]; linear_combination (D : ℚ) ^ 2 * hab2
    exact_mod_cast this
  have hC0 : C ≠ 0 := by
    rintro h
    rw [h] at e1
    have hA0 : A = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    rw [hA0] at e2
    nlinarith
  have hZ : A ^ 2 - B ^ 2 ≠ 0 := by
    intro h
    apply hne
    have h' : ((A ^ 2 - B ^ 2 : ℤ) : ℚ) = 0 := by rw [h]; simp
    push_cast at h'
    rw [hAq, hBq] at h'
    have hD0 : (D : ℚ) ^ 2 ≠ 0 := by positivity
    have : (a ^ 2 - b ^ 2) * (D : ℚ) ^ 2 = 0 := by linear_combination h'
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · exact absurd h1 hD0
  exact fermat_right_triangle C (2 * D) (A ^ 2 - B ^ 2) hC0 (by omega) hZ
    (by linear_combination (-(C ^ 2 + A ^ 2 + B ^ 2)) * e1 + 4 * (A * B + 2 * D ^ 2) * e2)

end TunnellOne

/- # Excluding the elementary non-congruent families from the global rank implication -/

namespace TunnellCoates

open WeierstrassCurve WeierstrassCurve.Affine CongruentNumber

lemma exists_positive_triangle_of_nontorsion {n : ℕ} (hn : 0<n)
    (P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point) (hP : ¬IsOfFinAddOrder P) :
    ∃ a b c : ℚ, 0<a ∧ 0<b ∧ 0<c ∧ a^2+b^2=c^2 ∧ (n:ℚ)=(2:ℚ)⁻¹*a*b := by
  cases P with
  | zero => exact False.elim (hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1,by decide,rfl⟩))
  | some x y H =>
    have heq := (E_equation (n:ℚ) x y).mp H.1
    have hy : y ≠ 0 := by
      rintro rfl
      apply hP
      apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2,by decide,?_⟩
      rw [two_nsmul]
      apply Affine.Point.add_self_of_Y_eq
      simp [Affine.negY]
    let a := (x^2-(n:ℚ)^2)/y
    let b := 2*n*x/y
    let c := (x^2+(n:ℚ)^2)/y
    have ht : a^2+b^2=c^2 := by dsimp [a,b,c]; field_simp; ring
    have harea : a*b=2*n := by
      dsimp [a,b]
      field_simp
      linear_combination -heq
    have hab : 0 < a*b := by rw [harea]; positivity
    have ha : a≠0 := (mul_ne_zero_iff.mp hab.ne').1
    have hb : b≠0 := (mul_ne_zero_iff.mp hab.ne').2
    have hc : c≠0 := by intro h; rw [h,zero_pow (by decide),add_eq_zero_iff_of_nonneg (sq_nonneg a) (sq_nonneg b)] at ht; exact (pow_ne_zero 2 ha) ht.1
    refine ⟨|a|,|b|,|c|,abs_pos.mpr ha,abs_pos.mpr hb,abs_pos.mpr hc,by simpa,?_⟩
    rw [mul_assoc,← abs_mul,abs_of_pos hab,harea]
    ring

lemma congruent_of_nontorsion {n : ℕ} (hn : 0<n)
    (P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point) (hP : ¬IsOfFinAddOrder P) :
    congruentNumber n := by
  obtain ⟨a,b,c,_,_,_,ht,ha⟩ := exists_positive_triangle_of_nontorsion hn P hP
  exact ⟨a,b,c,ht,ha⟩


theorem finite_coordinates_elementary (n : ℕ) (he : n=1) :
    {p : ℚ × ℚ | p.2^2=p.1^3-(n:ℚ)^2*p.1}.Finite := by
  by_contra h
  obtain ⟨P,hP⟩ := infinite_order_of_infinite_coordinates n (by omega) h
  have hc := congruent_of_nontorsion (by omega : 0<n) P hP
  subst he
  exact TunnellOne.not_congruentNumber_one hc

end TunnellCoates

namespace OMA.R_CongruentNumber_Tunnell_odd_R3

open CongruentNumber TunnellCoates

-- Coates–Wiles for odd n, from the rationality and divisibility statements.
theorem main : H1 → H2 → H3 → H4 → type_of% @CongruentNumber.Tunnell_odd := by
  intro modularity hr hd central_value
  have point_vanishing : (∀ n : ℕ, Squarefree n → (n % 8 = 1 ∨ n % 8 = 3) →
        {p : ℚ × ℚ | p.2 ^ 2 = p.1 ^ 3 - (n : ℚ) ^ 2 * p.1}.Infinite →
        ∀ L : ℂ → ℂ,
        (AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s →
          HasProd (fun p : Nat.Primes =>
            if p.val ∣ 2 * n then (1 : ℂ) else
              letI : NeZero p.val := ⟨p.property.ne_zero⟩
              let a : ℤ := (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
                xy.2 ^ 2 = xy.1 ^ 3 - (n : ZMod p.val) ^ 2 * xy.1)).card
              let T : ℂ := (p.val : ℂ) ^ (-(s : ℂ))
              (1 - (a : ℂ) * T + (p.val : ℂ) * T ^ 2)⁻¹) (L s)) → L 1 = 0) := by
    intro n hsq hn hcoords L hL
    have hremaining : n≠1 :=
      fun he => hcoords (finite_coordinates_elementary n he)
    obtain ⟨P,hP⟩ := infinite_order_of_infinite_coordinates n (by omega) hcoords
    obtain ⟨r,hrat⟩ := hr n hsq hn hremaining L hL
    have hrn : L 1 = (r:ℂ)*(((∫ x in Set.Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹) : ℝ):ℂ) := by
      have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
      rw [realPeriod_eq hpos, hrat]
      push_cast
      ring
    obtain ⟨B,hB⟩ := hd n hsq hn hremaining P hP L hL r hrn
    obtain ⟨p,hp,hgt,hmod,hgood,haux⟩ := exists_aux_prime (n := n) (by omega) (max B r.num.natAbs)
    have hdiv := hB p hp (by omega) hmod hgood haux
    have hz : r.num.natAbs = 0 := by
      by_contra! h
      exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h) (by omega)) hdiv
    have hrz : r=0 := by simpa using hz
    simp [hrz] at hrat
    exact hrat
  intro n hsq hodd htriangle
  rcases residues_of_odd hodd with hlow | hhigh
  · have hpar : n % 2 = 1 := by omega
    have hpoint := exists_point_of_congruent n hsq.ne_zero htriangle
    have hinfinite := infinite_of_point hpar hpoint
    obtain ⟨L, hL⟩ := entire_of_modularity modularity n hsq hlow
    have hcentral := point_vanishing n hsq hlow hinfinite L hL
    have hzero := central_value n hsq hlow L hL hcentral
    have hcoeff := counts_from_coefficient n hpar
    dsimp only at hzero hcoeff
    rw [FourierSeries.finite_eq_infinite, hzero] at hcoeff
    omega
  · exact balance_of_five_or_seven_mod_eight hhigh

end OMA.R_CongruentNumber_Tunnell_odd_R3
