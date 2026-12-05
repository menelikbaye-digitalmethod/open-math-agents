import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R2.H1.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R2.H1.R1.H1
-- Credit: @theopavlove

/-! Clearing the finitely many exceptional Euler factors in the comparison
between classical modularity and the registered elliptic coefficients. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1

open ArithmeticFunction Filter Polynomial
open scoped BigOperators

/-- Classical modularity for an integral Weierstrass equation: the newform has
an Euler product whose unramified factors are given by point counts. This step
uses no identification with the registered elliptic L-function. -/
def H1 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    ∃ (N : ℕ) (_ : NeZero N)
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
      (P : Nat.Primes → ℂ[X]),
      (∀ p, (P p).coeff 0 = 1) ∧
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n =
        eulerProduct (fun p : Nat.Primes => ofPowerSeries (p : ℕ)
          (PowerSeries.invOfUnit (P p : PowerSeries ℂ) 1)) n) ∧
      ∀ᶠ p : Nat.Primes in cofinite,
        P p = 1 - C (((p : ℕ) : ℂ) + 1 -
          (Nat.card ((W.map (Int.castRingHom (ZMod (p : ℕ)))).toAffine.Point) : ℂ)) * X
          + C (((p : ℕ) : ℂ)) * X ^ 2

/-- Arithmetic comparison, with no modular forms: reindex the registered
product by rational primes and compare the good local polynomial with point
counts for a fixed integral model. The exceptional primes need not be listed. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (W : WeierstrassCurve ℤ) (Q : Nat.Primes → ℂ[X]), W.Δ ≠ 0 ∧
      (∀ p, (Q p).coeff 0 = 1) ∧
      ((E.LFunction : ArithmeticFunction ℂ) =
        eulerProduct (fun p : Nat.Primes => ofPowerSeries (p : ℕ)
          (PowerSeries.invOfUnit (Q p : PowerSeries ℂ) 1))) ∧
      ∀ᶠ p : Nat.Primes in cofinite,
        Q p = 1 - C (((p : ℕ) : ℂ) + 1 -
          (Nat.card ((W.map (Int.castRingHom (ZMod (p : ℕ)))).toAffine.Point) : ℂ)) * X
          + C (((p : ℕ) : ℂ)) * X ^ 2

section

private theorem clear_finite {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f c : ι → ArithmeticFunction ℂ)
    (hf : ∀ n, ∀ᶠ i in cofinite, f i n = (1 : ArithmeticFunction ℂ) n)
    (hc : ∀ i ∈ S, c i * f i = 1) :
    (∏ i ∈ S, c i) * eulerProduct f =
      eulerProduct (fun i => if i ∈ S then 1 else f i) := by
  let g (i : ι) : ArithmeticFunction ℂ := if i ∈ S then 1 else f i
  change _ = eulerProduct g
  have hg (n : ℕ) : ∀ᶠ i in cofinite, g i n = (1 : ArithmeticFunction ℂ) n := by
    filter_upwards [S.eventually_cofinite_notMem, hf n] with i hi h
    simpa only [g, if_neg hi] using h
  ext n
  have hfn : ∀ᶠ U : Finset ι in atTop, ∀ m ∈ Finset.range (n + 1),
      (∏ i ∈ U, f i) m = eulerProduct f m :=
    (eventually_all_finset _).2 fun m _ => tendsTo_eulerProduct_of_tendsTo f hf m
  obtain ⟨T, hST, hT, hG⟩ := ((eventually_ge_atTop S).and
    (hfn.and (tendsTo_eulerProduct_of_tendsTo g hg n))).exists
  have cancel : (∏ i ∈ S, c i) * (∏ i ∈ T, f i) = ∏ i ∈ T, g i := by
    have hS : (∏ i ∈ S, c i) * (∏ i ∈ S, f i) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one hc
    have hgS : (∏ i ∈ S, g i) = 1 := Finset.prod_eq_one fun i hi => if_pos hi
    have hgT : (∏ i ∈ T \ S, g i) = ∏ i ∈ T \ S, f i :=
      Finset.prod_congr rfl fun i hi => if_neg (Finset.mem_sdiff.mp hi).2
    rw [← Finset.prod_sdiff hST (f := f), ← Finset.prod_sdiff hST (f := g), hgS, hgT,
      mul_one, mul_left_comm, hS, mul_one]
  rw [← hG, ← cancel]
  simp only [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro d hd
  rw [hT d.2 (Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.divisor_le (Nat.snd_mem_divisors_of_mem_antidiagonal hd))))]

private theorem support_mul_finite {a b : ArithmeticFunction ℂ}
    (ha : (Function.support a).Finite) (hb : (Function.support b).Finite) :
    (Function.support (a * b)).Finite := by
  apply ((ha.prod hb).image (fun d : ℕ × ℕ => d.1 * d.2)).subset
  intro n hn
  by_contra hout
  apply (Function.mem_support.mp hn)
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro d hd
  by_contra hne
  exact hout ⟨d, ⟨fun hz => hne (by rw [hz, zero_mul]),
    fun hz => hne (by rw [hz, mul_zero])⟩, (Nat.mem_divisorsAntidiagonal.mp hd).1⟩

private theorem finite_polynomial {q : ℕ} (hq : 1 < q) (P : ℂ[X]) :
    (Function.support (ofPowerSeries q (P : PowerSeries ℂ))).Finite := by
  apply (P.support.finite_toSet.image (q ^ ·)).subset
  intro n hn
  by_cases h : ∃ k : ℕ, q ^ k = n
  · obtain ⟨k, rfl⟩ := h
    refine ⟨k, Polynomial.mem_support_iff.mpr ?_, rfl⟩
    simpa only [Function.mem_support, ofPowerSeries_apply_pow hq, Polynomial.coeff_coe] using hn
  · exfalso
    apply Function.mem_support.mp hn
    rw [ofPowerSeries_apply hq, Function.extend_apply' _ _ _ h]
    rfl

private theorem correction_properties (S : Finset Nat.Primes) (P : Nat.Primes → ℂ[X])
    (hP : ∀ p, (P p).coeff 0 = 1) :
    let A := ∏ p ∈ S, ofPowerSeries (p : ℕ) (P p : PowerSeries ℂ)
    (Function.support A).Finite ∧ A 1 = 1 := by
  classical
  dsimp only
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, one_one, and_true]
    apply (Set.finite_singleton (1 : ℕ)).subset
    intro n hn
    by_contra hout
    exact (Function.mem_support.mp hn) (one_apply_ne hout)
  | insert p S hp ih =>
    rw [Finset.prod_insert hp]
    refine ⟨support_mul_finite (finite_polynomial p.2.one_lt _) ih.1, ?_⟩
    simp [ih.2, hP]

private theorem polynomial_clears (S : Finset Nat.Primes) (P : Nat.Primes → ℂ[X])
    (hP : ∀ p, (P p).coeff 0 = 1) :
    let f (p : Nat.Primes) := ofPowerSeries (p : ℕ) (PowerSeries.invOfUnit (P p : PowerSeries ℂ) 1)
    (∏ p ∈ S, ofPowerSeries (p : ℕ) (P p : PowerSeries ℂ)) * eulerProduct f =
      eulerProduct (fun p => if p ∈ S then 1 else f p) := by
  classical
  dsimp only
  apply clear_finite
  · let q : Nat.Primes → ℕ := (↑)
    have : Northcott q := ⟨fun b => (Set.finite_Iic b).preimage Nat.Primes.coe_nat_injective.injOn⟩
    intro n
    refine (tendsto_atTop.mp ((northcott_iff_tendsto q).mp inferInstance) (n + 1)).mono ?_
    intro p hp
    let F := PowerSeries.invOfUnit (P p : PowerSeries ℂ) 1
    change ofPowerSeries (p : ℕ) F n = _
    rcases n with rfl | rfl | n
    · simp
    · simp [F, PowerSeries.constantCoeff_invOfUnit]
    · rw [ofPowerSeries_apply p.2.one_lt, Function.extend_apply', Pi.zero_apply,
        one_apply_ne (by omega)]
      rintro ⟨k, hk⟩
      have hk' : k ≠ 0 := by intro hz; simp [hz] at hk
      have hle := Nat.le_pow (a := (p : ℕ)) (Nat.pos_of_ne_zero hk')
      change n + 1 + 1 + 1 ≤ (p : ℕ) at hp
      omega
  · intro p _
    rw [← map_mul, PowerSeries.mul_invOfUnit, map_one]
    simp [hP]

end

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1.H1 := by
  classical
  intro modular elliptic E hE
  obtain ⟨W, Q, hW, hQ, hL, hgoodQ⟩ := elliptic E
  obtain ⟨N, hN, f, P, hP, hcoeff, hgoodP⟩ := modular W hW
  have hgood : ∀ᶠ p : Nat.Primes in cofinite, Q p = P p :=
    (hgoodQ.and hgoodP).mono fun _ h => h.1.trans h.2.symm
  let S := (eventually_cofinite.mp hgood).toFinset
  have hS (p : Nat.Primes) (hp : p ∉ S) : Q p = P p := by
    by_contra h
    exact hp ((Set.Finite.mem_toFinset _).2 h)
  let A := ∏ p ∈ S, ofPowerSeries (p : ℕ) (Q p : PowerSeries ℂ)
  let B := ∏ p ∈ S, ofPowerSeries (p : ℕ) (P p : PowerSeries ℂ)
  let g := eulerProduct (fun p : Nat.Primes => ofPowerSeries (p : ℕ)
    (PowerSeries.invOfUnit (P p : PowerSeries ℂ) 1))
  obtain ⟨ha, ha₁⟩ := correction_properties S Q hQ
  obtain ⟨hb, _⟩ := correction_properties S P hP
  refine ⟨N, hN, f, g, A, B, hcoeff, ha, hb, ha₁, ?_⟩
  rw [mul_comm _ A, mul_comm g B, hL, polynomial_clears S Q hQ]
  change _ = (∏ p ∈ S, ofPowerSeries (p : ℕ) (P p : PowerSeries ℂ)) * g
  unfold g
  rw [polynomial_clears S P hP]
  congr 1
  funext p
  split_ifs with hp
  · rfl
  · exact congrArg (fun R : ℂ[X] => ofPowerSeries (p : ℕ)
      (PowerSeries.invOfUnit (R : PowerSeries ℂ) 1)) (hS p hp)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1
