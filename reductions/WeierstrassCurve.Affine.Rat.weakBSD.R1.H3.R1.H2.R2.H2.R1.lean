import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2
import Mathlib

/-!
# Recovering the coefficients at additive primes

At a place with Euler polynomial 1 the elliptic curve has zero Dirichlet
coefficient at every index divisible by the corresponding prime. A modular
witness known away from those primes can have arbitrary coefficients there.
The average of the p translates by j/p selects precisely the terms with p
dividing the index. Subtracting these averages successively therefore gives
a modular witness with every coefficient correct, provided the projections
are cusp forms at the raised levels.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R1

open UpperHalfPlane Complex ArithmeticFunction IsDedekindDomain NumberField Filter
open scoped MatrixGroups

private lemma period_one (N : ℕ) : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 N).map
    (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
  change (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
  simp

private lemma shifted_power (p : ℕ) [NeZero p] (j : ZMod p) (z : ℍ) (n : ℕ) :
    Function.Periodic.qParam 1 ((j.val / (p : ℝ)) +ᵥ z) ^ n =
      ZMod.stdAddChar (j * (n : ZMod p)) * Function.Periodic.qParam 1 z ^ n := by
  have hj : j * (n : ZMod p) = (((j.val : ℤ) * n : ℤ) : ZMod p) := by simp
  rw [hj, ZMod.stdAddChar_coe]
  simp only [Function.Periodic.qParam, UpperHalfPlane.coe_vadd,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma projected_coeff {N M p : ℕ} [NeZero N] [NeZero M] [NeZero p]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) (g : CuspForm (CongruenceSubgroup.Gamma0 M) 2)
    (hg : ∀ z : ℍ, g z = f z - (p : ℂ)⁻¹ * ∑ j : ZMod p, f ((j.val / (p : ℝ)) +ᵥ z)) :
    ∀ n : ℕ, (qExpansion 1 g).coeff n = if p ∣ n then 0 else (qExpansion 1 f).coeff n := by
  intro n
  symm
  refine ModularFormClass.qExpansion_coeff_unique (f := g)
    (c := fun m => if p ∣ m then 0 else (qExpansion 1 f).coeff m) one_pos (period_one M) ?_ n
  intro z
  have ht (j : ZMod p) := ModularForm.hasSum_qExpansion f one_pos (period_one N)
    ((j.val / (p : ℝ)) +ᵥ z)
  have hav := (hasSum_sum (s := Finset.univ) fun j _ => ht j).mul_left (p : ℂ)⁻¹
  rw [hg]
  apply ((ModularForm.hasSum_qExpansion f one_pos (period_one N) z).sub hav).congr_fun
  intro m
  simp only [shifted_power, smul_eq_mul]
  have ho := AddChar.sum_mulShift (m : ZMod p) (ZMod.isPrimitive_stdAddChar p)
  simp only [ZMod.natCast_eq_zero_iff, ZMod.card] at ho
  symm
  simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum, ho]
  by_cases hm : p ∣ m <;> simp [hm, NeZero.ne p, mul_left_comm, mul_comm]

/-- Multiplication of Dirichlet series preserves support on integers prime to p. -/
private lemma mul_away {p : ℕ} (hp : p.Prime) (a b : ArithmeticFunction ℤ)
    (ha : ∀ n, p ∣ n → a n = 0) (hb : ∀ n, p ∣ n → b n = 0) :
    ∀ n, p ∣ n → (a * b) n = 0 := by
  intro n hn
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro x hx
  rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1] at hn
  rcases hp.dvd_mul.mp hn with h | h
  · simp [ha _ h]
  · simp [hb _ h]

private lemma residue_card_eq (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v).val := by
  let p := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact p.val.Prime := ⟨p.property⟩
  let e := Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  let f := (IsLocalRing.ResidueField.mapEquiv e.toRingEquiv).trans (PadicInt.residueField (p := p.val))
  rw [Nat.card_congr f.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

/-- A trivial local Euler polynomial kills all coefficients with index divisible by
the corresponding rational prime, including indices divisible by other primes. -/
lemma vanishing_at_trivial_factor (E : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : (E.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) = 1)
    (n : ℕ) (hn : (Rat.HeightOneSpectrum.primesEquiv v).val ∣ n) : E.LFunction n = 0 := by
  classical
  let P := fun w : HeightOneSpectrum (𝓞 ℚ) => (Rat.HeightOneSpectrum.primesEquiv w).val
  let A := fun w : HeightOneSpectrum (𝓞 ℚ) => (E.baseChange (w.adicCompletion ℚ)).localPowerSeries
    (w.adicCompletionIntegers ℚ)
  have hP : Function.Injective P := Subtype.val_injective.comp Rat.HeightOneSpectrum.primesEquiv.injective
  let : Northcott P := ⟨fun m => (Set.finite_Iic m).preimage hP.injOn⟩
  have hprime (w) : (P w).Prime := (Rat.HeightOneSpectrum.primesEquiv w).property
  have hc (w) : (A w).constantCoeff = 1 := by simp [A, WeierstrassCurve.localPowerSeries]
  have he : E.LFunction = eulerProduct (fun w => ofPowerSeries (P w) (A w)) := by
    unfold WeierstrassCurve.LFunction WeierstrassCurve.localEulerFactor
    simp only [residue_card_eq, P, A]
  have hav : A v = 1 := by
    simpa only [A, WeierstrassCurve.localPowerSeries, hv, Polynomial.coe_one, one_mul]
      using (PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp))
  have hone (m) (hm : P v ∣ m) : (1 : ArithmeticFunction ℤ) m = 0 :=
    one_apply_ne (fun h => (hprime v).not_dvd_one (h ▸ hm))
  have hloc (w) (m) (hm : P v ∣ m) : ofPowerSeries (P w) (A w) m = 0 := by
    rw [ofPowerSeries_apply (hprime w).one_lt]
    by_cases hh : m ∈ Set.range (fun j : ℕ => P w ^ j)
    · obtain ⟨j, rfl⟩ := hh
      rw [(Nat.pow_right_injective (hprime w).one_lt).extend_apply]
      have hw : w = v := hP (Nat.prime_eq_prime_of_dvd_pow (hprime v) (hprime w) hm).symm
      subst w
      have hj : j ≠ 0 := fun h => (hprime v).not_dvd_one (by simpa [h] using hm)
      simp [hav, hj]
    · rw [Function.extend_apply' _ _ _ hh, Pi.zero_apply]
  obtain ⟨s, hs⟩ := (tendsTo_eulerProduct_ofPowerSeries P A hc n).exists
  rw [he, ← hs]
  suffices h : ∀ t : Finset (HeightOneSpectrum (𝓞 ℚ)), ∀ m, P v ∣ m →
      (∏ w ∈ t, ofPowerSeries (P w) (A w)) m = 0 from h s n hn
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using hone
  | @insert w t hw ih => rw [Finset.prod_insert hw]; exact mul_away (hprime v) _ _ (hloc w) ih

/-- Modularity away from a finite set of additive places. At the excluded places
the modular witness can have arbitrary Fourier coefficients at multiples of the excluded primes. -/
def H1 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, A, B⟩
    ∃ (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (N : ℕ), 0 < N ∧
      (∀ v ∈ S, (E.baseChange (v.adicCompletion ℚ)).localPolynomial
        (v.adicCompletionIntegers ℚ) = 1) ∧
      ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2, ∀ n : ℕ, 0 < n →
        (∀ v ∈ S, ¬(Rat.HeightOneSpectrum.primesEquiv v).val ∣ n) →
          (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- The trace over the p rational shifts defines the complementary projector
on cusp forms at a raised level. This statement only concerns modular forms. -/
def H2 : Prop :=
  ∀ (N p : ℕ) [NeZero p], 0 < N → p.Prime → ∀ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
    ∃ g : CuspForm (CongruenceSubgroup.Gamma0 (N * p ^ 2)) 2, ∀ z : ℍ,
      g z = f z - (p : ℂ)⁻¹ * ∑ j : ZMod p, f ((j.val / (p : ℝ)) +ᵥ z)

open scoped Classical in
lemma deplete (h : H2) (S : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (N : ℕ) (hN : 0 < N) (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) :
    ∃ (M : ℕ), 0 < M ∧ ∃ g : CuspForm (CongruenceSubgroup.Gamma0 M) 2, ∀ n,
      (qExpansion 1 g).coeff n = if ∀ v ∈ S, ¬(Rat.HeightOneSpectrum.primesEquiv v).val ∣ n then (qExpansion 1 f).coeff n else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨N, hN, f, by simp⟩
  | @insert v s hv ih =>
    obtain ⟨M, hM, g, hg⟩ := ih
    let p := (Rat.HeightOneSpectrum.primesEquiv v).val
    have hp : Nat.Prime p := (Rat.HeightOneSpectrum.primesEquiv v).property
    have hp0 := hp.pos
    have hM' : 0 < M * p ^ 2 := by positivity
    let : NeZero p := ⟨hp.ne_zero⟩
    let : NeZero M := ⟨hM.ne'⟩
    let : NeZero (M * p ^ 2) := ⟨hM'.ne'⟩
    obtain ⟨G, hG⟩ := h M p hM hp g
    refine ⟨_, hM', G, fun n => ?_⟩
    rw [projected_coeff g G hG, hg]
    simp only [Finset.forall_mem_insert]
    by_cases hd : p ∣ n <;> simp [p] at hd ⊢ <;> simp [hd]

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2.H2 := by
  classical
  intro h1 h2 A B hAB
  let E := (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve.Affine ℚ)
  obtain ⟨S, N, hN, hadd, f, hf⟩ := h1 A B hAB
  obtain ⟨M, hM, g, hg⟩ := deplete h2 S N hN f
  let : NeZero M := ⟨hM.ne'⟩
  have heq (n : ℕ) : (qExpansion 1 g).coeff n = (E.LFunction n : ℂ) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simpa only [ArithmeticFunction.map_zero, Int.cast_zero] using
        CuspFormClass.qExpansion_coeff_zero g one_pos (period_one M)
    rw [hg]
    split_ifs with h
    · exact hf n (Nat.pos_of_ne_zero hn) h
    · push Not at h
      obtain ⟨v, hv, hd⟩ := h
      rw [vanishing_at_trivial_factor E v (hadd v hv) n hd, Int.cast_zero]
  have hmul := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2.isMultiplicative_LFunction E
  refine ⟨M, hM, g, ?_, ?_, fun p _ k _ => heq (p ^ k)⟩
  · rw [heq, hmul.map_one, Int.cast_one]
  · intro m n hmn
    simp only [heq, hmul.map_mul_of_coprime hmn, Int.cast_mul]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R1
