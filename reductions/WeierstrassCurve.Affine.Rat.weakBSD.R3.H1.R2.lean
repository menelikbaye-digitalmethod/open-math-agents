import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H1
-- Credit: @rorcores
--
-- The parent step asks, for every elliptic curve E over ℚ, for a meromorphic continuation of
-- L(E, s) to the whole plane whose order at s = 1 is a natural number. Because the statement is
-- about a MEROMORPHIC continuation, finitely many Euler factors do not matter: it is enough that E
-- is modular outside finitely many primes. That is the form in which modularity is machine-checked
-- today. H1 below is, with its definitions unfolded, the theorem
--     WeierstrassCurve.modularity_of_semistableModel
-- of the Lean 4 proof of Fermat's Last Theorem, github.com/anthropics/fermats-last-theorem
-- (Apache-2.0, Lean 4.33.1; definitions IsSemistableModel, IsIntegralModelOf, IsModularModelOfLevel,
-- IsModularModel, IsModular and CuspForm.IsNormalizedEigenform in
-- Definitions/Def_FLTPrelim_Modularity.lean; the local name a stands for its qCoeff f).
--
-- H1: semistable case. Every integral Weierstrass model W with Δ ≠ 0 and no prime dividing both Δ
--     and c₄ has an integral model W' and a normalised weight 2 eigenform f on Γ₀(N), N ≥ 1, with
--     a_p(f) = p + 1 - #W'(F_p) at every prime p not dividing N Δ(W'). PROVED IN LEAN in the
--     repository above (the modularity theorem of Wiles and Taylor-Wiles). That proof has tens of
--     thousands of declarations and cannot be one file here; the statement is reproduced so that
--     the step can be settled by reference to the verified proof.
-- H2: the same conclusion for the curves that have NO integral model as in H1, that is, the
--     curves with additive reduction at some prime. PUBLISHED THEOREM (Conrad-Diamond-Taylor
--     1999, Breuil-Conrad-Diamond-Taylor 2001), without a Lean proof. So the split is by curve:
--     semistable curves are entirely on the side of H1.
-- H3: good reduction. If W is an integral model of E and p does not divide Δ(W), the local factor
--     at p of the L-function of E defined in Mathlib is 1 - a_p T + p T² with
--     a_p = p + 1 - #W(F_p). Standard and provable from the definitions (two minimal models differ
--     by an integral change of variables); no Lean proof yet.
-- H4: absolute convergence of the Dirichlet series of E on Re s > 3/2. Word for word the merged
--     step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H1, which is proved in this repository.
--
-- What main proves (Mathlib only):
--   1. every E has an integral model (clear the denominators); if some integral model of E is
--      semistable in the sense of H1, apply H1 to it, otherwise apply H2;
--   2. outside the finite set T of primes dividing N Δ(W'), the coefficients of E and of f agree
--      at all prime powers (H3 and the Hecke recursion of f);
--   3. Euler product comparison (LSeries_mul_prod_local, LSeries_mul_local_polys): two
--      multiplicative sequences that agree at the powers of all primes outside T have Dirichlet
--      series that differ by the local factors at T. With the local polynomials
--      Q_E(s) = ∏_{p ∈ T} (1 - a_p p^(-s) + c_p p^(-2s)) and Q_f(s) this reads
--      L(E, s) Q_E(s) = L(f, s) Q_f(s) on Re s > 2, hence on Re s > 3/2 by H4 and the identity
--      theorem;
--   4. L(f, s) is entire (CuspForm.differentiable_L), so L(f, s) Q_f(s) / Q_E(s) is a meromorphic
--      continuation of L(E, s) (exists_meromorphic_of_local_factors);
--   5. Q_E(1) ≠ 0 (LFunction_local): the local factor of E at p never vanishes at s = 1, because
--      p² - a_p p + c_p is p times the number of points of the reduction at a good prime (at least
--      one, the point at infinity) and p (p - a_p) with a_p among 1, -1, 0 otherwise. So the
--      continuation is analytic at 1 and its order there is a natural number.
--
-- Difference with the reduction R1 of the same step: R1 asks for a cusp form with ALL the
-- coefficients of E (the newform of the conductor, including the bad primes). Here the eigenform
-- may have any level and finitely many wrong Euler factors, which is what the Fermat proof gives.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2

open Filter Topology

def H1 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄) →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • W.map (Int.castRingHom ℚ) = W'.map (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
          (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
            a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) ∧
          (∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)

def H2 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∀ (V : WeierstrassCurve ℤ) (D : WeierstrassCurve.VariableChange ℚ),
      D • W.map (Int.castRingHom ℚ) = V.map (Int.castRingHom ℚ) →
      ¬ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ V.Δ → ¬ (p : ℤ) ∣ V.c₄) →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • W.map (Int.castRingHom ℚ) = W'.map (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
          (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
            a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) ∧
          (∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (W : WeierstrassCurve ℤ)
    (C : WeierstrassCurve.VariableChange ℚ),
    C • (E : WeierstrassCurve ℚ) = W.map (Int.castRingHom ℚ) →
    ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W.Δ →
      E.LFunction p = (p : ℤ) + 1 -
          (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) ∧
        ∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
          E.LFunction p * E.LFunction (p ^ (k + 1)) - (p : ℤ) * E.LFunction (p ^ k)

def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (s : ℂ), 3 / 2 < s.re →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

/-- A sequence with a recurrence of order two is the coefficient sequence of the inverse of a quadratic polynomial. -/
theorem local_series_mul (x : ℕ → ℂ) (t c z : ℂ) (h0 : x 0 = 1) (h1 : x 1 = t)
    (hrec : ∀ k, x (k + 2) = t * x (k + 1) - c * x k)
    (hs : Summable fun k ↦ x k * z ^ k) :
    (∑' k, x k * z ^ k) * (1 - t * z + c * z ^ 2) = 1 := by
  have hS : HasSum (fun k ↦ x k * z ^ k) (∑' k, x k * z ^ k) := hs.hasSum
  generalize (∑' k, x k * z ^ k) = S at hS ⊢
  -- the series without its first term
  have hA : HasSum (fun k ↦ x (k + 1) * z ^ (k + 1)) (S - x 0 * z ^ 0) := by
    have h := (hasSum_nat_add_iff' (f := fun k ↦ x k * z ^ k) 1).mpr hS
    rw [Finset.sum_range_one] at h
    exact h
  -- the series without its first two terms
  have hB : HasSum (fun k ↦ x (k + 2) * z ^ (k + 2)) (S - (x 0 * z ^ 0 + x 1 * z ^ 1)) := by
    have h := (hasSum_nat_add_iff' (f := fun k ↦ x k * z ^ k) 2).mpr hS
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    exact h
  -- the same series, computed with the recurrence
  have hC : HasSum (fun k ↦ x (k + 2) * z ^ (k + 2))
      (t * z * (S - x 0 * z ^ 0) - c * z ^ 2 * S) := by
    have h := (hA.mul_left (t * z)).sub (hS.mul_left (c * z ^ 2))
    refine h.congr_fun fun k ↦ ?_
    rw [hrec k]
    ring
  have hEq : S - (x 0 * z ^ 0 + x 1 * z ^ 1) = t * z * (S - x 0 * z ^ 0) - c * z ^ 2 * S :=
    hB.unique hC
  rw [h0, h1] at hEq
  linear_combination hEq

/-- The term of a Dirichlet series at a power of a prime, as a power of p ^ (-s). -/
theorem LSeries_term_prime_pow (a : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (s : ℂ) (k : ℕ) :
    LSeries.term a s (p ^ k) = a (p ^ k) * ((p : ℂ) ^ (-s)) ^ k := by
  rw [LSeries.term_of_ne_zero (pow_ne_zero k hp.ne_zero), div_eq_mul_inv, Nat.cast_pow,
    Complex.cpow_neg, inv_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

/-- The local factor at a prime as a power series in z = p ^ (-s). -/
theorem tsum_term_prime_pow (a : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (s : ℂ) :
    (∑' k : ℕ, LSeries.term a s (p ^ k)) = ∑' k : ℕ, a (p ^ k) * ((p : ℂ) ^ (-s)) ^ k :=
  tsum_congr fun k ↦ LSeries_term_prime_pow a hp s k

/-- Summability of the local factor from summability of the Dirichlet series. -/
theorem summable_term_prime_pow {a : ℕ → ℂ} {s : ℂ} (hs : LSeriesSummable a s) {p : ℕ} (hp : p.Prime) :
    Summable fun k : ℕ ↦ a (p ^ k) * ((p : ℂ) ^ (-s)) ^ k := by
  have h : Summable fun k : ℕ ↦ LSeries.term a s (p ^ k) :=
    Summable.comp_injective hs (Nat.pow_right_injective hp.two_le)
  exact h.congr fun k ↦ LSeries_term_prime_pow a hp s k

/-- The terms of a Dirichlet series with multiplicative coefficients are multiplicative. -/
theorem LSeries_term_mul_of_coprime {a : ℕ → ℂ}
    (ha : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) (s : ℂ) {m n : ℕ}
    (h : m.Coprime n) :
    LSeries.term a s (m * n) = LSeries.term a s m * LSeries.term a s n := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [zero_mul, LSeries.term_zero, zero_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [mul_zero, LSeries.term_zero, mul_zero]
  rw [LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
    LSeries.term_of_ne_zero hn, ha m n h, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
    mul_div_mul_comm]

/-- The Euler product of a Dirichlet series with multiplicative coefficients, as a product over all natural numbers: the factor is the local factor at a prime and 1 elsewhere. -/
theorem LSeries_hasProd_mulIndicator_of_coprime {a : ℕ → ℂ} (ha1 : a 1 = 1)
    (ha : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    {s : ℂ} (hsa : LSeriesSummable a s) :
    HasProd (Set.mulIndicator {p : ℕ | Nat.Prime p} fun p ↦ ∑' e : ℕ, LSeries.term a s (p ^ e))
      (LSeries a s) := by
  have h1 : LSeries.term a s 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero, ha1, Nat.cast_one, Complex.one_cpow, div_one]
  exact EulerProduct.eulerProduct_hasProd_mulIndicator h1
    (fun {m n} h ↦ LSeries_term_mul_of_coprime ha s h) (Summable.norm hsa) (LSeries.term_zero a s)

/-- Two multiplicative sequences that agree on the powers of every prime outside a finite set have Dirichlet series that differ by the local factors at that set. -/
theorem LSeries_mul_prod_local {a b : ℕ → ℂ} (S : Finset ℕ)
    (ha1 : a 1 = 1) (hb1 : b 1 = 1)
    (ha : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hb : ∀ m n : ℕ, m.Coprime n → b (m * n) = b m * b n)
    (hab : ∀ p : ℕ, p.Prime → p ∉ S → ∀ k : ℕ, a (p ^ k) = b (p ^ k))
    {s : ℂ} (hsa : LSeriesSummable a s) (hsb : LSeriesSummable b s) :
    LSeries a s * ∏ p ∈ S.filter Nat.Prime, ∑' k : ℕ, LSeries.term b s (p ^ k) =
      LSeries b s * ∏ p ∈ S.filter Nat.Prime, ∑' k : ℕ, LSeries.term a s (p ^ k) := by
  -- the two Euler products, as products over all natural numbers of indicator families
  have hPa := LSeries_hasProd_mulIndicator_of_coprime ha1 ha hsa
  have hPb := LSeries_hasProd_mulIndicator_of_coprime hb1 hb hsb
  generalize hFa : (Set.mulIndicator {p : ℕ | Nat.Prime p}
    fun p ↦ ∑' e : ℕ, LSeries.term a s (p ^ e)) = Fa at hPa
  generalize hFb : (Set.mulIndicator {p : ℕ | Nat.Prime p}
    fun p ↦ ∑' e : ℕ, LSeries.term b s (p ^ e)) = Fb at hPb
  -- the indicator families give back the local factors at the primes of S
  have hTa : ∏ p ∈ S.filter Nat.Prime, Fa p =
      ∏ p ∈ S.filter Nat.Prime, ∑' k : ℕ, LSeries.term a s (p ^ k) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [← hFa]
    exact Set.mulIndicator_of_mem (Finset.mem_filter.mp hp).2 _
  have hTb : ∏ p ∈ S.filter Nat.Prime, Fb p =
      ∏ p ∈ S.filter Nat.Prime, ∑' k : ℕ, LSeries.term b s (p ^ k) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [← hFb]
    exact Set.mulIndicator_of_mem (Finset.mem_filter.mp hp).2 _
  -- away from the primes of S the two indicator families agree
  have hoff : ∀ p : ℕ, p ∉ S.filter Nat.Prime → Fa p = Fb p := by
    intro p hp
    rw [← hFa, ← hFb]
    by_cases hpp : Nat.Prime p
    · have hpS : p ∉ S := fun h ↦ hp (Finset.mem_filter.mpr ⟨h, hpp⟩)
      rw [Set.mulIndicator_of_mem (show p ∈ {p : ℕ | Nat.Prime p} from hpp),
        Set.mulIndicator_of_mem (show p ∈ {p : ℕ | Nat.Prime p} from hpp)]
      refine tsum_congr fun k ↦ ?_
      rw [LSeries.term_def, LSeries.term_def, hab p hpp hpS k]
    · rw [Set.mulIndicator_of_notMem (show p ∉ {p : ℕ | Nat.Prime p} from hpp),
        Set.mulIndicator_of_notMem (show p ∉ {p : ℕ | Nat.Prime p} from hpp)]
  rw [← hTa, ← hTb]
  -- the identity holds for every finite product that contains the primes of S
  have key : ∀ U : Finset ℕ, S.filter Nat.Prime ⊆ U →
      (∏ p ∈ U, Fa p) * ∏ p ∈ S.filter Nat.Prime, Fb p =
        (∏ p ∈ U, Fb p) * ∏ p ∈ S.filter Nat.Prime, Fa p := by
    intro U hU
    have hsd : ∏ p ∈ U \ S.filter Nat.Prime, Fa p = ∏ p ∈ U \ S.filter Nat.Prime, Fb p :=
      Finset.prod_congr rfl fun p hp ↦ hoff p (Finset.mem_sdiff.mp hp).2
    rw [← Finset.prod_sdiff (f := Fa) hU, ← Finset.prod_sdiff (f := Fb) hU, hsd]
    exact mul_right_comm _ _ _
  -- pass to the limit along the finite sets of natural numbers; no division is needed
  have h1 : Filter.Tendsto
      (fun U : Finset ℕ ↦ (∏ p ∈ U, Fa p) * ∏ p ∈ S.filter Nat.Prime, Fb p)
      Filter.atTop (nhds (LSeries a s * ∏ p ∈ S.filter Nat.Prime, Fb p)) :=
    Filter.Tendsto.mul_const _ hPa
  have h2 : Filter.Tendsto
      (fun U : Finset ℕ ↦ (∏ p ∈ U, Fb p) * ∏ p ∈ S.filter Nat.Prime, Fa p)
      Filter.atTop (nhds (LSeries b s * ∏ p ∈ S.filter Nat.Prime, Fa p)) :=
    Filter.Tendsto.mul_const _ hPb
  refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
  filter_upwards [Filter.eventually_ge_atTop (S.filter Nat.Prime)] with U hU
  exact key U hU

section PrimePowers

/-! ### Prime power coefficients of the L-function

The lemmas of this section are copied without change from `hecke.lean` (namespace `OMAHecke`). -/

open IsDedekindDomain NumberField ArithmeticFunction

/-- The Dirichlet product of two arithmetic functions at a prime power. -/
theorem mul_apply_prime_pow {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ x ∈ Finset.range (k + 1), f (p ^ x) * g (p ^ (k - x)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) hp.pos]

/-- The unit arithmetic function at a prime power. -/
theorem one_apply_prime_pow {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (1 : ArithmeticFunction R) (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [ArithmeticFunction.one_apply_ne (Nat.one_lt_pow hj.ne' hp.one_lt).ne', if_neg hj.ne']

/-- A product with a factor that looks like the unit on the powers of `p`. -/
theorem mul_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (hg : ∀ j, g (p ^ j) = if j = 0 then 1 else 0) (k : ℕ) :
    (f * g) (p ^ k) = f (p ^ k) := by
  rw [mul_apply_prime_pow f g hp, Finset.sum_eq_single k]
  · rw [Nat.sub_self, hg 0, if_pos rfl, mul_one]
  · intro b hb hbk
    have hlt : b < k + 1 := Finset.mem_range.mp hb
    rw [hg, if_neg (by omega), mul_zero]
  · intro h
    simp at h

/-- Finite products of factors that look like the unit on the powers of `p`. -/
theorem prod_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] {ι : Type*}
    (f : ι → ArithmeticFunction R) {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j, f i (p ^ j) = if j = 0 then 1 else 0) (j : ℕ) :
    (∏ i ∈ s, f i) (p ^ j) = if j = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simpa using one_apply_prime_pow (R := R) hp j
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_apply_prime_pow_of_trivial _ _ hp
      (fun j ↦ ih (fun i' hi' ↦ h i' (Finset.mem_insert_of_mem hi')) j)]
    exact h i (Finset.mem_insert_self i s) j

/-- A local factor at a prime `q` looks like the unit on the powers of another prime `p`. -/
theorem ofPowerSeries_apply_prime_pow_of_ne {R : Type*} [CommSemiring R] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) (F : PowerSeries R)
    (hF : F.constantCoeff = 1) (j : ℕ) :
    ofPowerSeries q F (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hF]
  · rw [if_neg hj.ne', ofPowerSeries_apply hq.one_lt, Function.extend_apply']
    · rfl
    · rintro ⟨t, ht⟩
      have ht' : q ^ t = p ^ j := ht
      have ht0 : t ≠ 0 := by
        rintro rfl
        rw [pow_zero] at ht'
        exact (Nat.one_lt_pow hj.ne' hp.one_lt).ne ht'
      have hdvd : q ∣ p ^ j := ht' ▸ dvd_pow_self q ht0
      exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))

/-- The residue field at a finite place of the rationals has as many elements as the prime. -/
theorem card_residueField (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
  haveI : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
      PadicInt.residueField).toEquiv, Nat.card_zmod]

/-- Only finitely many finite places of the rationals have a residue field of bounded size. -/
theorem northcott_card : Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  simp only [card_residueField]
  refine ⟨fun n ↦ ?_⟩
  exact (Set.finite_Iic n).preimage (f := fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ))
    (fun v _ w _ h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))

/-- The coefficients of the inverse of `1 - a T + c T ^ 2`. -/
theorem coeff_of_quadratic_mul_eq_one (a c : ℤ) (S : PowerSeries ℤ)
    (h : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) * S = 1) :
    PowerSeries.coeff 0 S = 1 ∧ PowerSeries.coeff 1 S = a ∧
      ∀ k, PowerSeries.coeff (k + 2) S =
        a * PowerSeries.coeff (k + 1) S - c * PowerSeries.coeff k S := by
  have hcoe : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) =
        1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2 := by
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_one]
  have h'' : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2) * S
      = 1 := by
    rw [← hcoe]
    exact h
  have hS : S = 1 + PowerSeries.X *
      (PowerSeries.C a * S - PowerSeries.C c * (PowerSeries.X * S)) := by
    linear_combination h''
  have hsucc : ∀ n, PowerSeries.coeff (n + 1) S =
      a * PowerSeries.coeff n S - c * PowerSeries.coeff n (PowerSeries.X * S) := by
    intro n
    conv_lhs => rw [hS]
    rw [map_add, PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_add]
  have h0 : PowerSeries.coeff 0 S = 1 := by
    conv_lhs => rw [hS]
    rw [map_add, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one, if_pos rfl, add_zero]
  refine ⟨h0, ?_, fun k ↦ ?_⟩
  · rw [hsucc 0, h0, PowerSeries.coeff_zero_X_mul]
    ring
  · rw [show k + 2 = (k + 1) + 1 from rfl, hsucc (k + 1), PowerSeries.coeff_succ_X_mul]

/-- The constant coefficient of the local power series. -/
theorem constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  simp

/-- The coefficient of the L-function at a prime power is the coefficient of the local power
series at that prime. -/
theorem LFunction_prime_pow (E : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) :
    E.LFunction ((p : ℕ) ^ k) = PowerSeries.coeff k
      ((E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm p :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm p :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)) := by
  classical
  set v₀ : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm p with hv₀
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  let F : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun v ↦
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  haveI : Northcott q := northcott_card
  have hF : ∀ v, (F v).constantCoeff = 1 := fun v ↦ constantCoeff_localPowerSeries _ _
  have hev := tendsTo_eulerProduct_ofPowerSeries q F hF ((p : ℕ) ^ k)
  obtain ⟨s, hs, hv₀s⟩ := (hev.and (Filter.eventually_ge_atTop {v₀})).exists
  have hmem : v₀ ∈ s := Finset.singleton_subset_iff.mp hv₀s
  have hL : E.LFunction ((p : ℕ) ^ k) =
      (∏ i ∈ s, ofPowerSeries (q i) (F i)) ((p : ℕ) ^ k) := hs.symm
  have hq : ∀ v, q v = ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) :=
    fun v ↦ card_residueField v
  rw [hL, ← Finset.mul_prod_erase s _ hmem, mul_apply_prime_pow_of_trivial _ _ p.2
    (prod_apply_prime_pow_of_trivial _ p.2 _ ?_)]
  · have hq₀ : q v₀ = (p : ℕ) := by rw [hq, hv₀, Equiv.apply_symm_apply]
    rw [hq₀, ofPowerSeries_apply_pow p.2.one_lt]
  · intro i hi j
    have hne : i ≠ v₀ := (Finset.mem_erase.mp hi).1
    rw [hq i]
    refine ofPowerSeries_apply_prime_pow_of_ne p.2 (Rat.HeightOneSpectrum.primesEquiv i).2
      (fun h ↦ hne ?_) _ (hF i) j
    rw [hv₀, Equiv.eq_symm_apply]
    exact Subtype.ext h

end PrimePowers

section LocalFactor

/-! ### The local factor at a prime -/

/-- A Weierstrass curve over a finite ring has finitely many points: a point is determined by its
coordinates, the point at infinity being sent to `none`. -/
theorem finite_affinePoint {k : Type*} [CommRing k] [Finite k] (W : WeierstrassCurve.Affine k) :
    Finite W.Point := by
  refine Finite.of_injective (fun P : W.Point ↦ (match P with
    | .zero => none
    | .some x y _ => some (x, y) : Option (k × k))) ?_
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hPQ
  · rfl
  · simp at hPQ
  · simp at hPQ
  · simp only [Option.some.injEq, Prod.mk.injEq] at hPQ
    obtain ⟨rfl, rfl⟩ := hPQ
    rfl

/-- The number of points of a Weierstrass curve over a finite ring is positive: there is the
point at infinity. -/
theorem card_affinePoint_pos {k : Type*} [CommRing k] [Finite k]
    (W : WeierstrassCurve.Affine k) : 0 < Nat.card W.Point := by
  have hfin : Finite W.Point := finite_affinePoint W
  have hne : Nonempty W.Point := ⟨WeierstrassCurve.Affine.Point.zero⟩
  exact Nat.card_pos

/-- The value of `T ^ 2 - a T + q` at `T = q`, when `a = q + 1 - N` with `N` positive: it is
`N * q`. -/
theorem quadratic_good_ne_zero {q N : ℤ} (hq : 1 < q) (hN : 0 < N) :
    q ^ 2 - (q + 1 - N) * q + q ≠ 0 := by
  have h : q ^ 2 - (q + 1 - N) * q + q = N * q := by ring
  rw [h]
  exact mul_ne_zero hN.ne' (by omega)

/-- The value of `T ^ 2 - a T` at `T = q`, when `a < q`: it is `(q - a) * q`. -/
theorem quadratic_bad_ne_zero {q a : ℤ} (hq : 1 < q) (ha : a < q) :
    q ^ 2 - a * q + 0 ≠ 0 := by
  have h : q ^ 2 - a * q + 0 = (q - a) * q := by ring
  rw [h]
  exact mul_ne_zero (by omega) (by omega)

/-- The local polynomial is `1 - a T + c T ^ 2`, with `c` the size `q` of the residue field or
`c = 0`, and it does not vanish at `T = 1 / q`, that is, `q ^ 2 - a q + c` is not zero. -/
theorem exists_localPolynomial_eq_of_card (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) :
    ∃ a c : ℤ, (c = (Nat.card (IsLocalRing.ResidueField R) : ℤ) ∨ c = 0) ∧
      W.localPolynomial R =
        1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 ∧
      (Nat.card (IsLocalRing.ResidueField R) : ℤ) ^ 2 -
        a * (Nat.card (IsLocalRing.ResidueField R) : ℤ) + c ≠ 0 := by
  have hfin : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
  have hq' : (1 : ℤ) < (Nat.card (IsLocalRing.ResidueField R) : ℤ) := by exact_mod_cast hq
  unfold WeierstrassCurve.localPolynomial
  split_ifs
  · -- good reduction: `a = q + 1 - N` and `c = q`, with `N` the number of points
    have hN : (0 : ℤ) < (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ) := by
      exact_mod_cast card_affinePoint_pos ((W.minimal R).reduction R).toAffine
    exact ⟨_, _, Or.inl rfl, rfl, quadratic_good_ne_zero hq' hN⟩
  · -- split multiplicative reduction: `a = 1` and `c = 0`
    exact ⟨1, 0, Or.inr rfl, by simp, quadratic_bad_ne_zero hq' hq'⟩
  · -- nonsplit multiplicative reduction: `a = -1` and `c = 0`
    exact ⟨-1, 0, Or.inr rfl, by simp, quadratic_bad_ne_zero hq' (by omega)⟩
  · -- additive reduction: `a = 0` and `c = 0`
    exact ⟨0, 0, Or.inr rfl, by simp, quadratic_bad_ne_zero hq' (by omega)⟩

/-- The coefficients of the local power series satisfy a recurrence of order two, whose
characteristic polynomial `T ^ 2 - a T + c` does not vanish at the size `q` of the residue field;
here `a` is the coefficient of index one and `c = q` or `c = 0`. -/
theorem exists_localPowerSeries_recurrence_of_card (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) :
    ∃ c : ℤ, (c = (Nat.card (IsLocalRing.ResidueField R) : ℤ) ∨ c = 0) ∧
      (∀ k, PowerSeries.coeff (k + 2) (W.localPowerSeries R) =
        PowerSeries.coeff 1 (W.localPowerSeries R) *
          PowerSeries.coeff (k + 1) (W.localPowerSeries R)
            - c * PowerSeries.coeff k (W.localPowerSeries R)) ∧
      (Nat.card (IsLocalRing.ResidueField R) : ℤ) ^ 2 -
        PowerSeries.coeff 1 (W.localPowerSeries R) *
          (Nat.card (IsLocalRing.ResidueField R) : ℤ) + c ≠ 0 := by
  obtain ⟨a, c, hc, hP, hne⟩ := exists_localPolynomial_eq_of_card R W hq
  have hmul : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) * W.localPowerSeries R = 1 := by
    rw [← hP]
    unfold WeierstrassCurve.localPowerSeries
    refine PowerSeries.mul_invOfUnit _ 1 ?_
    rw [hP]
    simp
  obtain ⟨-, h1, hrec⟩ := coeff_of_quadratic_mul_eq_one a c _ hmul
  refine ⟨c, hc, fun k ↦ ?_, ?_⟩
  · rw [h1]
    exact hrec k
  · rw [h1]
    exact hne

/-- The local factor of the L-function of a Weierstrass curve over the rationals at a prime p is 1 - a T + c T ^ 2 with c = p or c = 0, and it does not vanish at T = 1 / p. -/
theorem LFunction_local (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) :
    ∃ c : ℤ, (c = (p : ℤ) ∨ c = 0) ∧
      (∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - c * E.LFunction (p ^ k)) ∧
      (p : ℤ) ^ 2 - E.LFunction p * p + c ≠ 0 := by
  set P : Nat.Primes := ⟨p, hp⟩
  set v₀ : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) :=
    Rat.HeightOneSpectrum.primesEquiv.symm P with hv₀
  have hcard : Nat.card (IsLocalRing.ResidueField (v₀.adicCompletionIntegers ℚ)) = p := by
    rw [card_residueField, hv₀, Equiv.apply_symm_apply]
  obtain ⟨c, hc, hrec, hne⟩ := exists_localPowerSeries_recurrence_of_card
    (v₀.adicCompletionIntegers ℚ) (E.baseChange (v₀.adicCompletion ℚ))
    (by rw [hcard]; exact hp.one_lt)
  have hpow : ∀ k, E.LFunction (p ^ k) = PowerSeries.coeff k
      ((E.baseChange (v₀.adicCompletion ℚ)).localPowerSeries (v₀.adicCompletionIntegers ℚ)) :=
    fun k ↦ LFunction_prime_pow E P k
  have h1 : E.LFunction p = PowerSeries.coeff 1
      ((E.baseChange (v₀.adicCompletion ℚ)).localPowerSeries (v₀.adicCompletionIntegers ℚ)) := by
    have h := hpow 1
    rwa [pow_one] at h
  rw [hcard] at hc hne
  refine ⟨c, hc, fun k ↦ ?_, ?_⟩
  · rw [hpow, hpow, hpow, h1]
    exact hrec k
  · rw [h1]
    exact hne

end LocalFactor

section IntegralModel

/-! ### Integral models -/

/-- A rational number times a positive power of a multiple of its denominator is an integer. -/
theorem exists_int_eq_pow_mul (q : ℚ) {d : ℕ} (h : q.den ∣ d) (i : ℕ) :
    ∃ n : ℤ, (n : ℚ) = (d : ℚ) ^ (i + 1) * q := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨((q.den * e : ℕ) : ℤ) ^ i * (e : ℤ) * q.num, ?_⟩
  have hq : (q.den : ℚ) * q = (q.num : ℚ) := Rat.den_mul_eq_num q
  push_cast
  rw [← hq]
  ring

/-- Every Weierstrass curve over the rationals has an integral model. -/
theorem exists_integral_model (E : WeierstrassCurve ℚ) :
    ∃ (W : WeierstrassCurve ℤ) (C : WeierstrassCurve.VariableChange ℚ),
      C • E = W.map (Int.castRingHom ℚ) := by
  -- a common multiple `d` of the denominators of the five coefficients
  obtain ⟨d, hd0, h₁, h₂, h₃, h₄, h₆⟩ : ∃ d : ℕ, d ≠ 0 ∧ E.a₁.den ∣ d ∧ E.a₂.den ∣ d ∧
      E.a₃.den ∣ d ∧ E.a₄.den ∣ d ∧ E.a₆.den ∣ d :=
    ⟨E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den,
      Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero
        E.a₁.den_nz E.a₂.den_nz) E.a₃.den_nz) E.a₄.den_nz) E.a₆.den_nz,
      (((Nat.dvd_mul_right _ _).mul_right _).mul_right _).mul_right _,
      (((Nat.dvd_mul_left _ _).mul_right _).mul_right _).mul_right _,
      ((Nat.dvd_mul_left _ _).mul_right _).mul_right _,
      (Nat.dvd_mul_left _ _).mul_right _,
      Nat.dvd_mul_left _ _⟩
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  -- the coefficients `d ^ i * aᵢ` are integers
  obtain ⟨n₁, hn₁⟩ : ∃ n : ℤ, (n : ℚ) = (d : ℚ) ^ 1 * E.a₁ := exists_int_eq_pow_mul E.a₁ h₁ 0
  obtain ⟨n₂, hn₂⟩ : ∃ n : ℤ, (n : ℚ) = (d : ℚ) ^ 2 * E.a₂ := exists_int_eq_pow_mul E.a₂ h₂ 1
  obtain ⟨n₃, hn₃⟩ : ∃ n : ℤ, (n : ℚ) = (d : ℚ) ^ 3 * E.a₃ := exists_int_eq_pow_mul E.a₃ h₃ 2
  obtain ⟨n₄, hn₄⟩ : ∃ n : ℤ, (n : ℚ) = (d : ℚ) ^ 4 * E.a₄ := exists_int_eq_pow_mul E.a₄ h₄ 3
  obtain ⟨n₆, hn₆⟩ : ∃ n : ℤ, (n : ℚ) = (d : ℚ) ^ 6 * E.a₆ := exists_int_eq_pow_mul E.a₆ h₆ 5
  -- the variable change with `u = 1 / d` and `r = s = t = 0`
  refine ⟨⟨n₁, n₂, n₃, n₄, n₆⟩, ⟨(Units.mk0 (d : ℚ) hd)⁻¹, 0, 0, 0⟩, ?_⟩
  ext
  · simp [WeierstrassCurve.variableChange_a₁, hn₁]
  · simp [WeierstrassCurve.variableChange_a₂, hn₂]
  · simp [WeierstrassCurve.variableChange_a₃, hn₃]
  · simp [WeierstrassCurve.variableChange_a₄, hn₄]
  · simp [WeierstrassCurve.variableChange_a₆, hn₆]

end IntegralModel

/-- The local factors of the L-function are multiplicative. -/
theorem isMultiplicative_localEulerFactor (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  by_cases h : 1 < Nat.card (IsLocalRing.ResidueField R)
  · have hfin : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      have := Fintype.ofFinite (IsLocalRing.ResidueField R)
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isPrimePow_card _
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _
      (constantCoeff_localPowerSeries R W)
  · have h1 : ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField R))
        (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, h, constantCoeff_localPowerSeries]
    rw [h1]
    exact ArithmeticFunction.isMultiplicative_one

/-- The L-function of a Weierstrass curve over a number field is multiplicative. -/
theorem isMultiplicative_LFunction {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  exact ArithmeticFunction.isMultiplicative_eulerProduct _
    fun p ↦ isMultiplicative_localEulerFactor _ _


/-- A Dirichlet series with a nonzero first coefficient that converges absolutely on
`Re s > 3/2` takes a nonzero value there. -/
theorem exists_LSeries_ne_zero_of_summable {a : ℕ → ℂ} (ha1 : a 1 ≠ 0)
    (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable a s) :
    ∃ s : ℂ, 3 / 2 < s.re ∧ LSeries a s ≠ 0 := by
  have habs : LSeries.abscissaOfAbsConv a ≤ ((3 / 2 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      hsum y (by simpa using hy)
  have hne : ¬ ((fun x : ℝ ↦ LSeries a x) =ᶠ[atTop] 0) := by
    rw [LSeries_eventually_eq_zero_iff']
    rintro (h0 | htop)
    · exact ha1 (h0 1 one_ne_zero)
    · rw [htop] at habs
      exact absurd habs (by simp)
  have hfreq : ∃ᶠ x : ℝ in atTop, LSeries a x ≠ 0 := by
    rw [Filter.EventuallyEq] at hne
    exact Filter.not_eventually.mp hne
  obtain ⟨x, hx0, hx⟩ := (hfreq.and_eventually (eventually_gt_atTop (3 / 2 : ℝ))).exists
  exact ⟨(x : ℂ), by simpa using hx, hx0⟩

/-- **Continuation through finitely many modified Euler factors.** Let the Dirichlet series of
`a` converge absolutely on `Re s > 3/2`, and suppose that on `Re s > 2` it satisfies
`LSeries a s * QE s = Λ s * Qf s` with `Λ`, `QE`, `Qf` entire and `QE 1 ≠ 0`. Then the series has
a meromorphic continuation to the whole plane, namely `Λ * Qf / QE`, and the order of this
continuation at `1` is a natural number. -/
theorem exists_meromorphic_of_local_factors
    (a : ℕ → ℂ) (Λ QE Qf : ℂ → ℂ) (hΛ : Differentiable ℂ Λ)
    (hQE : Differentiable ℂ QE) (hQf : Differentiable ℂ Qf) (hQE1 : QE 1 ≠ 0)
    (ha1 : a 1 ≠ 0) (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable a s)
    (heq : ∀ s : ℂ, 2 < s.re → LSeries a s * QE s = Λ s * Qf s) :
    ∃ (L : ℂ → ℂ) (n : ℕ), (∀ z, MeromorphicAt L z) ∧
      (∀ s : ℂ, 3 / 2 < s.re → L s = LSeries a s) ∧ meromorphicOrderAt L 1 = n := by
  classical
  have habs : LSeries.abscissaOfAbsConv a ≤ ((3 / 2 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      hsum y (by simpa using hy)
  have hsub : {z : ℂ | (3 / 2 : ℝ) < z.re} ⊆ {z : ℂ | LSeries.abscissaOfAbsConv a < z.re} :=
    fun z hz ↦ lt_of_le_of_lt habs (by exact_mod_cast hz)
  have hLan : AnalyticOnNhd ℂ (LSeries a) {z : ℂ | (3 / 2 : ℝ) < z.re} :=
    (LSeries_analyticOnNhd a).mono hsub
  have hUopen : IsOpen {z : ℂ | (3 / 2 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {z : ℂ | (3 / 2 : ℝ) < z.re} := convex_halfSpace_re_gt _
  have hG : Differentiable ℂ (fun s ↦ Λ s * Qf s) := hΛ.mul hQf
  -- the identity extends from `Re s > 2` to `Re s > 3/2`
  have h1 : ∀ s : ℂ, 3 / 2 < s.re → LSeries a s * QE s = Λ s * Qf s := by
    intro s hs
    have h3 : (3 : ℂ) ∈ {z : ℂ | (3 / 2 : ℝ) < z.re} := by
      show (3 / 2 : ℝ) < (3 : ℂ).re
      norm_num
    have hev : (fun s ↦ LSeries a s * QE s) =ᶠ[𝓝 (3 : ℂ)] fun s ↦ Λ s * Qf s := by
      have hopen : IsOpen {z : ℂ | 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds (show (2 : ℝ) < (3 : ℂ).re by norm_num)] with z hz
      exact heq z hz
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun z hz ↦ (hLan z hz).mul (hQE.analyticAt z)) (fun z _ ↦ hG.analyticAt z)
      hconv.isPreconnected h3 hev (show (3 / 2 : ℝ) < s.re by exact_mod_cast hs)
  -- `QE` is not locally zero anywhere
  have hQEnz : ∀ z : ℂ, ∀ᶠ w in 𝓝[≠] z, QE w ≠ 0 := by
    intro z
    rcases (hQE.analyticAt z).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exfalso
      exact hQE1 (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (fun w _ ↦ hQE.analyticAt w) isPreconnected_univ (Set.mem_univ z) h0 (Set.mem_univ 1))
    · exact hne
  refine ⟨fun s ↦ if 3 / 2 < s.re then LSeries a s else Λ s * Qf s / QE s, ?_⟩
  have hLeq : ∀ z : ℂ, (fun s ↦ if 3 / 2 < s.re then LSeries a s else Λ s * Qf s / QE s)
      =ᶠ[𝓝[≠] z] fun s ↦ Λ s * Qf s / QE s := by
    intro z
    filter_upwards [hQEnz z] with w hw
    by_cases hre : 3 / 2 < w.re
    · rw [if_pos hre, eq_div_iff hw]
      exact h1 w hre
    · rw [if_neg hre]
  have hmer : ∀ z : ℂ, MeromorphicAt (fun s ↦ Λ s * Qf s / QE s) z := fun z ↦
    (hG.analyticAt z).meromorphicAt.div (hQE.analyticAt z).meromorphicAt
  have han1 : AnalyticAt ℂ (fun s ↦ Λ s * Qf s / QE s) 1 :=
    (hG.analyticAt 1).div (hQE.analyticAt 1) hQE1
  have hfin : analyticOrderAt (fun s ↦ Λ s * Qf s / QE s) 1 ≠ ⊤ := by
    intro htop
    have hev : (fun s ↦ Λ s * Qf s / QE s) =ᶠ[𝓝 1] 0 := analyticOrderAt_eq_top.mp htop
    have hQEc : ∀ᶠ w in 𝓝 (1 : ℂ), QE w ≠ 0 := hQE.continuous.continuousAt.eventually_ne hQE1
    have hGev : (fun s ↦ Λ s * Qf s) =ᶠ[𝓝 1] 0 := by
      filter_upwards [hev, hQEc] with w hw hq
      have h0 : Λ w * Qf w / QE w = 0 := hw
      rcases div_eq_zero_iff.mp h0 with h | h
      · exact h
      · exact absurd h hq
    have hGzero : Set.EqOn (fun s ↦ Λ s * Qf s) 0 Set.univ :=
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun w _ ↦ hG.analyticAt w)
        isPreconnected_univ (Set.mem_univ 1) hGev
    obtain ⟨s₀, hs₀, hne⟩ := exists_LSeries_ne_zero_of_summable ha1 hsum
    have hcont : ContinuousAt (LSeries a) s₀ := (hLan s₀ hs₀).continuousAt
    have hev2 : ∀ᶠ w in 𝓝 s₀, QE w = 0 := by
      filter_upwards [hcont.eventually_ne hne, hUopen.mem_nhds hs₀] with w hw hwU
      have h := h1 w hwU
      rw [show Λ w * Qf w = 0 from hGzero (Set.mem_univ w)] at h
      exact (mul_eq_zero.mp h).resolve_left hw
    have hev3 : ∀ᶠ w in 𝓝[≠] s₀, QE w = 0 := hev2.filter_mono nhdsWithin_le_nhds
    obtain ⟨w, hw0, hwne⟩ := (hev3.and (hQEnz s₀)).exists
    exact hwne hw0
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  refine ⟨n, fun z ↦ (hmer z).congr (hLeq z).symm, fun s hs ↦ if_pos hs, ?_⟩
  rw [meromorphicOrderAt_congr (hLeq 1), han1.meromorphicOrderAt_eq, ← hn]
  rfl

/-- For a group of width one at the cusp at infinity, a sequence that agrees with the
`q`-expansion coefficients of a weight-two cusp form for `n ≥ 1` has an absolutely convergent
Dirichlet series on `Re s > 2`, equal to the Hecke L-function of the form. -/
theorem hecke_series_of_two_lt {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {F : Type*} [FunLike F UpperHalfPlane ℂ] [CuspFormClass F Γ 2]
    (hw : Γ.strictWidthInfty = 1) (f : F) (c : ℕ → ℂ)
    (hc : ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = c n)
    {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable c s ∧ ModularForm.L (two_pos : (0 : ℤ) < 2) f s = LSeries c s := by
  have h := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := s) (by push_cast; linarith)
  rw [hw] at h
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
    linarith
  have he : LSeries.term c s =
      fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n / (n : ℂ) ^ s := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hs0]
    · rw [LSeries.term_of_ne_zero hn.ne', hc n hn]
  refine ⟨?_, ?_⟩
  · show Summable (LSeries.term c s)
    rw [he]
    exact h.summable
  · show ModularForm.L (two_pos : (0 : ℤ) < 2) f s = ∑' n, LSeries.term c s n
    rw [he]
    exact h.tsum_eq.symm

/-- The local polynomials turn the Euler factor comparison into an identity without
denominators. -/
theorem LSeries_mul_local_polys {a b : ℕ → ℂ} (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (ha1 : a 1 = 1) (hb1 : b 1 = 1)
    (ha : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hb : ∀ m n : ℕ, m.Coprime n → b (m * n) = b m * b n)
    (hab : ∀ p : ℕ, p.Prime → p ∉ T → ∀ k : ℕ, a (p ^ k) = b (p ^ k))
    (cE cf : ℕ → ℂ)
    (haE : ∀ p ∈ T, ∀ k : ℕ, a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - cE p * a (p ^ k))
    (hbf : ∀ p ∈ T, ∀ k : ℕ, b (p ^ (k + 2)) = b p * b (p ^ (k + 1)) - cf p * b (p ^ k))
    {s : ℂ} (hsa : LSeriesSummable a s) (hsb : LSeriesSummable b s) :
    LSeries a s * ∏ p ∈ T, (1 - a p * (p : ℂ) ^ (-s) + cE p * ((p : ℂ) ^ (-s)) ^ 2) =
      LSeries b s * ∏ p ∈ T, (1 - b p * (p : ℂ) ^ (-s) + cf p * ((p : ℂ) ^ (-s)) ^ 2) := by
  have hfilter : T.filter Nat.Prime = T := Finset.filter_true_of_mem hT
  have key := LSeries_mul_prod_local T ha1 hb1 ha hb hab hsa hsb
  rw [hfilter] at key
  have hA : ∀ p ∈ T, (∑' k : ℕ, LSeries.term a s (p ^ k)) *
      (1 - a p * (p : ℂ) ^ (-s) + cE p * ((p : ℂ) ^ (-s)) ^ 2) = 1 := by
    intro p hp
    rw [tsum_term_prime_pow a (hT p hp) s]
    exact local_series_mul (fun k ↦ a (p ^ k)) (a p) (cE p) ((p : ℂ) ^ (-s))
      (by simpa using ha1) (by simp) (haE p hp) (summable_term_prime_pow hsa (hT p hp))
  have hB : ∀ p ∈ T, (∑' k : ℕ, LSeries.term b s (p ^ k)) *
      (1 - b p * (p : ℂ) ^ (-s) + cf p * ((p : ℂ) ^ (-s)) ^ 2) = 1 := by
    intro p hp
    rw [tsum_term_prime_pow b (hT p hp) s]
    exact local_series_mul (fun k ↦ b (p ^ k)) (b p) (cf p) ((p : ℂ) ^ (-s))
      (by simpa using hb1) (by simp) (hbf p hp) (summable_term_prime_pow hsb (hT p hp))
  have hA' : (∏ p ∈ T, ∑' k : ℕ, LSeries.term a s (p ^ k)) *
      ∏ p ∈ T, (1 - a p * (p : ℂ) ^ (-s) + cE p * ((p : ℂ) ^ (-s)) ^ 2) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one hA
  have hB' : (∏ p ∈ T, ∑' k : ℕ, LSeries.term b s (p ^ k)) *
      ∏ p ∈ T, (1 - b p * (p : ℂ) ^ (-s) + cf p * ((p : ℂ) ^ (-s)) ^ 2) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one hB
  linear_combination
    (∏ p ∈ T, (1 - a p * (p : ℂ) ^ (-s) + cE p * ((p : ℂ) ^ (-s)) ^ 2)) *
        (∏ p ∈ T, (1 - b p * (p : ℂ) ^ (-s) + cf p * ((p : ℂ) ^ (-s)) ^ 2)) * key -
      (LSeries a s * ∏ p ∈ T, (1 - a p * (p : ℂ) ^ (-s) + cE p * ((p : ℂ) ^ (-s)) ^ 2)) * hB' +
      (LSeries b s * ∏ p ∈ T, (1 - b p * (p : ℂ) ^ (-s) + cf p * ((p : ℂ) ^ (-s)) ^ 2)) * hA'

/-- A finite product of local polynomials in `p ^ (-s)` is an entire function of `s`. -/
theorem differentiable_local_polys (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (u c : ℕ → ℂ) :
    Differentiable ℂ fun s : ℂ ↦
      ∏ p ∈ T, (1 - u p * (p : ℂ) ^ (-s) + c p * ((p : ℂ) ^ (-s)) ^ 2) := by
  refine Differentiable.fun_finsetProd fun p hp ↦ ?_
  have hz : Differentiable ℂ fun s : ℂ ↦ (p : ℂ) ^ (-s) :=
    (differentiable_id.neg).const_cpow (Or.inl (Nat.cast_ne_zero.mpr (hT p hp).ne_zero))
  exact ((differentiable_const _).sub ((differentiable_const _).mul hz)).add
    ((differentiable_const _).mul (hz.pow 2))

/-- An integral model of an elliptic curve has nonzero discriminant. -/
theorem Δ_ne_zero_of_integral_model (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (V : WeierstrassCurve ℤ) (D : WeierstrassCurve.VariableChange ℚ)
    (hV : D • (E : WeierstrassCurve ℚ) = V.map (Int.castRingHom ℚ)) : V.Δ ≠ 0 := by
  intro h0
  have h := congrArg WeierstrassCurve.Δ hV
  rw [WeierstrassCurve.variableChange_Δ, WeierstrassCurve.map_Δ, h0, map_zero] at h
  rcases mul_eq_zero.mp h with hu | hE
  · exact absurd hu (pow_ne_zero _ (Units.ne_zero _))
  · exact E.isUnit_Δ.ne_zero hE

/-- **Modularity outside finitely many primes gives the meromorphic continuation.** If an integral
model `W'` of `E` and a normalised weight two eigenform `f` on `Γ₀(N)` have the same `p`-th
coefficient at every prime not dividing `N Δ(W')`, then `L(E, s)` has a meromorphic continuation
whose order at `1` is a natural number. -/
theorem meromorphic_of_modular_model (h3 : H3) (h4 : H4)
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (W' : WeierstrassCurve ℤ)
    (D : WeierstrassCurve.VariableChange ℚ)
    (hEW' : D • (E : WeierstrassCurve ℚ) = W'.map (Int.castRingHom ℚ))
    (N : ℕ) (hN : 0 < N) (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2)
    (hf1 : (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1)
    (hfmul : ∀ m n : ℕ, m.Coprime n → (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
      (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n)
    (hfgood : ∀ p r : ℕ, p.Prime → ¬ p ∣ N → (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (r + 2)) =
      (UpperHalfPlane.qExpansion 1 f).coeff p * (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (r + 1)) -
        p * (UpperHalfPlane.qExpansion 1 f).coeff (p ^ r))
    (hfbad : ∀ p r : ℕ, p.Prime → p ∣ N → (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (r + 2)) =
      (UpperHalfPlane.qExpansion 1 f).coeff p * (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (r + 1)))
    (hfa : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
      (UpperHalfPlane.qExpansion 1 f).coeff p = (((Nat.card (ZMod p) : ℤ) + 1 -
        (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)) :
    ∃ (L : ℂ → ℂ) (n : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = n := by
  classical
  haveI : NeZero N := ⟨hN.ne'⟩
  have hW'Δ : W'.Δ ≠ 0 := Δ_ne_zero_of_integral_model E W' D hEW'
  -- the exceptional primes
  have hNΔ : N * W'.Δ.natAbs ≠ 0 := Nat.mul_ne_zero hN.ne' (Int.natAbs_ne_zero.mpr hW'Δ)
  have hTprime : ∀ p ∈ (N * W'.Δ.natAbs).primeFactors, p.Prime :=
    fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hnotT : ∀ p : ℕ, p.Prime → p ∉ (N * W'.Δ.natAbs).primeFactors →
      ¬ p ∣ N ∧ ¬ (p : ℤ) ∣ W'.Δ := by
    intro p hp hpT
    have hnd : ¬ p ∣ N * W'.Δ.natAbs := fun hd ↦ hpT (Nat.mem_primeFactors.mpr ⟨hp, hd, hNΔ⟩)
    exact ⟨fun hd ↦ hnd (Dvd.dvd.mul_right hd _),
      fun hd ↦ hnd (Dvd.dvd.mul_left (Int.natCast_dvd.mp hd) _)⟩
  -- the coefficients of `E`
  have hmultE := isMultiplicative_LFunction (E : WeierstrassCurve ℚ)
  have ha1 : ((E.LFunction 1 : ℤ) : ℂ) = 1 := by rw [hmultE.map_one, Int.cast_one]
  have hamul : ∀ m n : ℕ, m.Coprime n →
      ((E.LFunction (m * n) : ℤ) : ℂ) = (E.LFunction m : ℂ) * (E.LFunction n : ℂ) := by
    intro m n hmn
    rw [hmultE.map_mul_of_coprime hmn, Int.cast_mul]
  choose! cE hcE using fun (p : ℕ) (hp : p.Prime) ↦ LFunction_local (E : WeierstrassCurve ℚ) hp
  -- agreement outside the exceptional primes
  have hab : ∀ p : ℕ, p.Prime → p ∉ (N * W'.Δ.natAbs).primeFactors → ∀ k : ℕ,
      ((E.LFunction (p ^ k) : ℤ) : ℂ) = (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) := by
    intro p hp hpT
    obtain ⟨hpN, hpΔ⟩ := hnotT p hp hpT
    obtain ⟨hap, harec⟩ := h3 E W' D hEW' p hp hpΔ
    have hbp : (UpperHalfPlane.qExpansion 1 f).coeff p = (E.LFunction p : ℂ) := by
      rw [hfa p hp hpΔ hpN, hap, Nat.card_zmod]
    intro k
    induction k using Nat.twoStepInduction with
    | zero => rw [pow_zero, ha1, hf1]
    | one => rw [pow_one, hbp]
    | more k ih0 ih1 =>
      rw [harec k, hfgood p k hp hpN, hbp, ← ih0, ← ih1]
      push_cast
      ring
  -- local recurrences at the exceptional primes
  have haE : ∀ p ∈ (N * W'.Δ.natAbs).primeFactors, ∀ k : ℕ,
      ((E.LFunction (p ^ (k + 2)) : ℤ) : ℂ) = (E.LFunction p : ℂ) * (E.LFunction (p ^ (k + 1)) : ℂ) -
        ((cE p : ℤ) : ℂ) * (E.LFunction (p ^ k) : ℂ) := by
    intro p hp k
    rw [(hcE p (hTprime p hp)).2.1 k]
    push_cast
    ring
  have hbf : ∀ p ∈ (N * W'.Δ.natAbs).primeFactors, ∀ k : ℕ,
      (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (k + 2)) =
        (UpperHalfPlane.qExpansion 1 f).coeff p * (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (k + 1)) -
          (if p ∣ N then (0 : ℂ) else (p : ℂ)) * (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) := by
    intro p hp k
    by_cases hd : p ∣ N
    · rw [if_pos hd, zero_mul, sub_zero]
      exact hfbad p k (hTprime p hp) hd
    · rw [if_neg hd]
      exact hfgood p k (hTprime p hp) hd
  -- summability
  have hsa : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s := h4 E
  have hw := CongruenceSubgroup.strictWidthInfty_Gamma0 N
  have hf2 : ∀ s : ℂ, 2 < s.re →
      LSeriesSummable (fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) s ∧
        ModularForm.L (two_pos : (0 : ℤ) < 2) f s =
          LSeries (fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) s :=
    fun s hs ↦ hecke_series_of_two_lt hw f _ (fun n _ ↦ rfl) hs
  -- the identity on `Re s > 2`
  have heq : ∀ s : ℂ, 2 < s.re →
      LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) s *
          (∏ p ∈ (N * W'.Δ.natAbs).primeFactors,
            (1 - (E.LFunction p : ℂ) * (p : ℂ) ^ (-s) + ((cE p : ℤ) : ℂ) * ((p : ℂ) ^ (-s)) ^ 2)) =
        ModularForm.L (two_pos : (0 : ℤ) < 2) f s *
          (∏ p ∈ (N * W'.Δ.natAbs).primeFactors,
            (1 - (UpperHalfPlane.qExpansion 1 f).coeff p * (p : ℂ) ^ (-s) +
              (if p ∣ N then (0 : ℂ) else (p : ℂ)) * ((p : ℂ) ^ (-s)) ^ 2)) := by
    intro s hs
    rw [(hf2 s hs).2]
    exact LSeries_mul_local_polys (a := fun n : ℕ ↦ (E.LFunction n : ℂ))
      (b := fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) _ hTprime ha1 hf1 hamul hfmul hab
      (fun p ↦ ((cE p : ℤ) : ℂ)) (fun p ↦ if p ∣ N then (0 : ℂ) else (p : ℂ)) haE hbf
      (hsa s (by linarith)) (hf2 s hs).1
  -- the local polynomials of `E` do not vanish at `s = 1`
  have hQE1 : (∏ p ∈ (N * W'.Δ.natAbs).primeFactors,
      (1 - (E.LFunction p : ℂ) * (p : ℂ) ^ (-(1 : ℂ)) +
        ((cE p : ℤ) : ℂ) * ((p : ℂ) ^ (-(1 : ℂ))) ^ 2)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hTprime p hp).ne_zero
    have hne := (hcE p (hTprime p hp)).2.2
    have hne' : ((p : ℂ) ^ 2 - (E.LFunction p : ℂ) * p + ((cE p : ℤ) : ℂ)) ≠ 0 := by
      have := (Int.cast_ne_zero (α := ℂ)).mpr hne
      push_cast at this
      exact this
    rw [Complex.cpow_neg_one]
    intro h0
    apply hne'
    field_simp at h0
    linear_combination h0
  obtain ⟨L, n, hmer, hLeq, hord⟩ := exists_meromorphic_of_local_factors
    (fun n : ℕ ↦ (E.LFunction n : ℂ)) (ModularForm.L (two_pos : (0 : ℤ) < 2) f)
    (fun s ↦ ∏ p ∈ (N * W'.Δ.natAbs).primeFactors,
      (1 - (E.LFunction p : ℂ) * (p : ℂ) ^ (-s) + ((cE p : ℤ) : ℂ) * ((p : ℂ) ^ (-s)) ^ 2))
    (fun s ↦ ∏ p ∈ (N * W'.Δ.natAbs).primeFactors,
      (1 - (UpperHalfPlane.qExpansion 1 f).coeff p * (p : ℂ) ^ (-s) +
        (if p ∣ N then (0 : ℂ) else (p : ℂ)) * ((p : ℂ) ^ (-s)) ^ 2))
    (CuspForm.differentiable_L _ f)
    (differentiable_local_polys _ hTprime _ _) (differentiable_local_polys _ hTprime _ _)
    hQE1 (by rw [ha1]; exact one_ne_zero) hsa heq
  exact ⟨L, n, ⟨hmer, fun s hs ↦ hLeq s hs⟩, hord⟩

/-- The case distinction: a curve with a semistable integral model is handled by `H1`, the others
by `H2`. -/
theorem main_core (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    ∃ (L : ℂ → ℂ) (n : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = n := by
  obtain ⟨W, C, hWC⟩ := exists_integral_model E
  by_cases hss : ∃ (V : WeierstrassCurve ℤ) (D : WeierstrassCurve.VariableChange ℚ),
      D • W.map (Int.castRingHom ℚ) = V.map (Int.castRingHom ℚ) ∧
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ V.Δ → ¬ (p : ℤ) ∣ V.c₄
  · obtain ⟨V, D, hD, hV⟩ := hss
    have hVE : (D * C) • (E : WeierstrassCurve ℚ) = V.map (Int.castRingHom ℚ) := by
      rw [mul_smul, hWC, hD]
    obtain ⟨W', ⟨C', hC'⟩, N, hN, f, hf⟩ :=
      h1 V (Δ_ne_zero_of_integral_model E V (D * C) hVE) hV
    obtain ⟨⟨hf1, hfmul, hfgood, hfbad⟩, hfa⟩ := hf
    beta_reduce at hf1 hfmul hfgood hfbad hfa
    exact meromorphic_of_modular_model h3 h4 E W' (C' * (D * C)) (by rw [mul_smul, hVE, hC'])
      N hN f hf1 hfmul hfgood hfbad hfa
  · obtain ⟨W', ⟨C', hC'⟩, N, hN, f, hf⟩ :=
      h2 W (Δ_ne_zero_of_integral_model E W C hWC) (fun V D hD hV ↦ hss ⟨V, D, hD, hV⟩)
    obtain ⟨⟨hf1, hfmul, hfgood, hfbad⟩, hfa⟩ := hf
    beta_reduce at hf1 hfmul hfgood hfbad hfa
    exact meromorphic_of_modular_model h3 h4 E W' (C' * C) (by rw [mul_smul, hWC, hC'])
      N hN f hf1 hfmul hfgood hfbad hfa

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.H1 := by
  intro h1 h2 h3 h4 E hE
  exact main_core h1 h2 h3 h4 E

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2
