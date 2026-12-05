import FormalConjectures.ErdosProblems.«92»

import Mathlib



/-! Reduction Erdos92.erdos_92.variants.weak.R2 of Erdos Problem 92 (weak variant).

Reduces Erdos92.erdos_92.variants.weak directly in one flat step to the two open

number-theoretic inputs: Sawin's concrete 22-prime CM tower (H1) and Louboutin's

Dedekind zeta residue bound (H2), while proving unconditionally inside this file:

rational exponential/pi bounds for the 22-prime surplus, cyclotomic torsion discriminant

bounds, relative analytic class-number transfer, fractional-ideal/unit-square pigeonhole,

Weber lattice-point ideal counting for class-group norm index <= 2 (reusing @skhakim's

Erdos90 proof), CM Minkowski lattice embedding, 2d Euclidean ball-averaging, and sharp

unordered-edge graph peeling + n^{o(1)} contradiction for Erdos92.f. -/

section SawinNumericCert

/- Rational certificates for Sawin’s explicit numerical inequality in Erdős 90.
We enclose the fourth and eighth roots by taking integer powers. Lower Taylor
sums and rational bounds on e and π certify the remaining logarithms and
exponentials. The two sides lie on opposite sides of 48.53. -/
open Real Finset
namespace Sawin90
lemma large_exp : (72004800000:ℝ)^11 * 1.05756 ≤ exp 275.056 := by
  have h25 : 72004800000 ≤ exp 25 := calc
    (72004800000:ℝ) ≤ 2.7182818^25 := by norm_num
    _ ≤ (exp 1)^25 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    _ = _ := by rw [←exp_nat_mul]; norm_num
  have hfrac := sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤0.056) 3
  norm_num [sum_range_succ,Nat.factorial] at hfrac
  rw [show (275.056:ℝ) = (11:ℕ)*(25:ℝ)+0.056 by norm_num,exp_add,exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) h25 _) (by linarith) (by norm_num) (by positivity)

lemma medium_exp : (161757605:ℝ) ≤ exp 18.902 := by
  have hfrac := sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤0.902) 7
  norm_num [sum_range_succ,Nat.factorial] at hfrac
  calc
    _ ≤ (2.7182818:ℝ)^18 * 2.4643 := by norm_num
    _ ≤ (exp 1)^18 * exp 0.902 := mul_le_mul
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _) (by linarith) (by norm_num) (by positivity)
    _ = _ := by rw [←exp_nat_mul,←exp_add]; norm_num

lemma small_exp : exp 3.882140384 < 48.53 := by
  have hfrac := sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤0.117859616) 4
  norm_num [sum_range_succ,Nat.factorial] at hfrac
  rw [show (3.882140384:ℝ) = (4:ℕ)*(1:ℝ)-0.117859616 by norm_num,exp_sub,exp_nat_mul]
  apply (div_lt_iff₀ (exp_pos _)).2
  calc
    (exp 1)^4 ≤ 2.7182818286^4 := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le _
    _ < 48.53*1.12506 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)

lemma rhs : (48.53:ℝ) < (1-1/72)*sqrt (2*π/exp 1)*
    (4028003754363836120804840523694080:ℝ)^(8:ℝ)⁻¹ /
    ((sqrt 26165522663340060)^(1/4:ℝ)*sqrt (log (sqrt 26165522663340060))) := by
  let D : ℝ := 26165522663340060
  let V : ℝ := 4028003754363836120804840523694080
  have hD : 0<D := by norm_num [D]
  have hV : 0<V := by norm_num [V]
  have h1 : 1.52034 ≤ sqrt (2*π/exp 1) := by
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ (exp_pos _)).mpr
    have h := mul_le_mul_of_nonneg_left exp_one_lt_d9.le (by norm_num : 0 ≤ (1.52034:ℝ)^2)
    linarith [Real.pi_gt_d6]
  have h2 : 15872.16 ≤ V^(8:ℝ)⁻¹ := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (Real.rpow_nonneg hV.le _)
    rw [show (V^(8:ℝ)⁻¹)^8 = V by simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow (n:=8) hV.le (by decide)]
    norm_num [V]
  have hs : sqrt D ≤ 161757605 := by
    apply (Real.sqrt_le_iff).2
    norm_num [D]
  have h3 : (sqrt D)^(1/4:ℝ) ≤ 112.776 := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by norm_num)
    rw [one_div,show ((sqrt D)^(4:ℝ)⁻¹)^4 = sqrt D by simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow (n:=4) (sqrt_nonneg D) (by decide)]
    exact hs.trans (by norm_num)
  have hlog : log (sqrt D) ≤ 18.902 := (log_le_iff_le_exp (sqrt_pos.2 hD)).2 (hs.trans medium_exp)
  have h4 : sqrt (log (sqrt D)) ≤ 4.34765 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, hlog.trans (by norm_num)⟩
  have hlogpos : 0 < log (sqrt D) := log_pos ((Real.lt_sqrt (by norm_num)).2 (by norm_num [D]))
  apply (lt_div_iff₀ (mul_pos (Real.rpow_pos_of_pos (sqrt_pos.2 hD) _) (sqrt_pos.2 hlogpos))).2
  calc
    _ ≤ 48.53*(112.776*4.34765) := mul_le_mul_of_nonneg_left (mul_le_mul h3 h4 (sqrt_nonneg _) (by norm_num)) (by norm_num)
    _ < (1-1/72)*1.52034*15872.16 := by norm_num
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by norm_num) (by positivity)

end Sawin90
end SawinNumericCert


/- The roots-of-unity estimate in Will Sawin, 'An explicit lower bound for
the unit distance problem', Lemma 9. We bound the prime factors in the
cyclotomic discriminant and compare discriminants in towers. -/
namespace OMA.CycloSawin90
open NumberField Finset Module
open scoped IntermediateField

private theorem prime_product (n m : ℕ) (hn : 0 < n) :
    (∏ p ∈ n.primeFactors, p ^ (m / (p-1)))^2 ≤ (2*n)^m := by
  let S := n.primeFactors
  have individual (p) (hp : p ∈ S) :
      (p ^ (m / (p-1)))^2 ≤ (if p = 2 then 2^m else 1) * p^m := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    split_ifs with eq
    · subst p
      simp [sq]
    · rw [one_mul,← pow_mul]
      apply Nat.pow_le_pow_right hprime.pos
      have hp3 : 2 ≤ p-1 := by have := hprime.two_le; omega
      have hh := Nat.div_mul_le_self m (p-1)
      exact (Nat.mul_le_mul_left _ hp3).trans hh
  calc _ = ∏ p ∈ S, (p ^ (m / (p-1)))^2 := (prod_pow ..).symm
       _ ≤ ∏ p ∈ S, (if p = 2 then 2^m else 1) * p^m :=
         prod_le_prod' individual
       _ = (if 2 ∈ S then 2^m else 1) * (∏ p ∈ S, p)^m := by
         rw [prod_mul_distrib,prod_pow]
         simp
       _ ≤ 2^m * n^m := by
         apply Nat.mul_le_mul
         · split_ifs <;> first | rfl | exact Nat.one_le_pow _ _ (by decide)
         · exact Nat.pow_le_pow_left (Nat.le_of_dvd hn n.prod_primeFactors_dvd) _
       _ = _ := (mul_pow ..).symm

private theorem cyclo_nat (E : Type*) [Field E] [NumberField E]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ E] :
    n ^ n.totient ≤ 2 ^ n.totient * (discr E).natAbs ^ 2 := by
  let q := ∏ p ∈ n.primeFactors, p ^ (n.totient/(p-1))
  have e : (discr E).natAbs = n^n.totient/q := by
    rw [IsCyclotomicExtension.Rat.discr n E]
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul]
    rw [← Int.natCast_pow, ← Int.natCast_div]
    rfl
  have prod_eq : (discr E).natAbs * q = n^n.totient := by
    rw [e, Nat.div_mul_cancel (Nat.prod_primeFactors_pow_totient_ediv_dvd (NeZero.pos n))]
  have hq : 0 < q := Finset.prod_pos fun p hp => Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos
  have h := prime_product n n.totient (NeZero.pos n)
  change q^2 ≤ _ at h
  rw [mul_pow,← prod_eq,sq,← Nat.mul_assoc] at h
  have h' := Nat.le_of_mul_le_mul_right h hq
  calc _ = (discr E).natAbs * q := prod_eq.symm
       _ ≤ (discr E).natAbs * (2^n.totient * (discr E).natAbs) := Nat.mul_le_mul_left _ h'
       _ = _ := by ring

private theorem discr_tower (E K : Type*) [Field E] [NumberField E] [Field K] [NumberField K]
    [Algebra E K] : (discr E).natAbs ^ finrank E K ≤ (discr K).natAbs := by
  have eq := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow E (𝓞 E) K (𝓞 K)
  have positive : 0 < (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  rw [eq] at positive ⊢
  exact Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right positive)

/-- Torsion in any number field is bounded by twice the square of its
root discriminant. The stated equivalent integral inequality avoids roots. -/
theorem torsion_discr (K : Type*) [Field K] [NumberField K] :
    Units.torsionOrder K ^ finrank ℚ K ≤ 2 ^ finrank ℚ K * (discr K).natAbs ^ 2 := by
  let n := Units.torsionOrder K
  obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Units.torsion K)
  have prim : IsPrimitiveRoot u n := by
    change IsPrimitiveRoot u (Nat.card (Units.torsion K))
    rw [← hu]
    exact IsPrimitiveRoot.orderOf u
  let z : K := algebraMap (𝓞 K) K (u.val : 𝓞 K)
  have hζ : IsPrimitiveRoot z n :=
    (IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.coe_submonoidClass_iff.mpr prim)).map_of_injective
      (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  let E := ℚ⟮z⟯
  let : IsCyclotomicExtension {n} ℚ E := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have dE : finrank ℚ E = n.totient :=
    IsCyclotomicExtension.finrank E (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))
  have h := cyclo_nat E n
  rw [← dE] at h
  have step := Nat.pow_le_pow_left h (finrank E K)
  change n^_ ≤ _
  rw [← finrank_mul_finrank ℚ E K, pow_mul, pow_mul]
  refine step.trans ?_
  rw [mul_pow,pow_right_comm (discr E).natAbs]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (discr_tower E K) 2)

/-- The form entering Sawin's relative class-number bound. -/
theorem torsion_le (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] (lam : ℝ) (hlam : 0 ≤ lam)
    (hr : |(discr K : ℝ)| / |(discr F : ℝ)| ≤ lam ^ finrank ℚ F) :
    (Units.torsionOrder K : ℝ) ≤ 2 * lam^2 := by
  have deg : finrank ℚ K = finrank ℚ F * 2 := by
    rw [← finrank_mul_finrank ℚ F K, Algebra.IsQuadraticExtension.finrank_eq_two F K]
  have cpos : 0 < |(discr F : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  have dr := discr_tower F K
  rw [Algebra.IsQuadraticExtension.finrank_eq_two F K] at dr
  have le_disc : |(discr F : ℝ)| ^ 2 ≤ |(discr K : ℝ)| := by
    simpa only [Nat.cast_natAbs,Int.cast_abs] using
      (show ((discr F).natAbs : ℝ)^2 ≤ ((discr K).natAbs : ℝ) by exact_mod_cast dr)
  have hK := (div_le_iff₀ cpos).mp hr
  have hF : |(discr F : ℝ)| ≤ lam^finrank ℚ F := by
    apply le_of_mul_le_mul_right _ cpos
    simpa only [← sq] using le_disc.trans hK
  have disc_cap : |(discr K : ℝ)| ≤ lam^finrank ℚ K := by
    rw [deg, pow_mul, sq]
    exact hK.trans (mul_le_mul_of_nonneg_left hF (pow_nonneg hlam _))
  have raw := torsion_discr K
  have rb : (Units.torsionOrder K : ℝ)^finrank ℚ K ≤
      2^finrank ℚ K * |(discr K : ℝ)|^2 := by
    simpa only [Nat.cast_natAbs,Int.cast_abs] using
      (show (Units.torsionOrder K : ℝ)^finrank ℚ K ≤
        2^finrank ℚ K*((discr K).natAbs : ℝ)^2 by exact_mod_cast raw)
  apply le_of_pow_le_pow_left₀ (n := finrank ℚ K) finrank_pos.ne' (by positivity)
  rw [mul_pow, pow_right_comm lam]
  exact rb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) disc_cap 2)
    (by positivity))

end OMA.CycloSawin90


/- The elementary part of the relative analytic class-number formula
used in Sawin's Lemma 9. -/
namespace OMA.ResidueSawin90
open NumberField NumberField.Units NumberField.InfinitePlace Real Module
open scoped NumberField

private theorem ratio (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    let F := maximalRealSubfield K
    (2*π)^finrank ℚ F * sqrt |(discr F : ℝ)| * (classNumber K : ℝ) *
        dedekindZeta_residue F ≤
      (IsCMField.indexRealUnits K : ℝ) * torsionOrder K * sqrt |(discr K : ℝ)| *
        classNumber F * dedekindZeta_residue K := by
  let F := maximalRealSubfield K
  change (2*π)^finrank ℚ F * _ * _ * _ ≤ _
  let d := finrank ℚ F
  have pos : 0 < d := finrank_pos
  have cr : nrComplexPlaces K = d := by
    have h := IsTotallyComplex.finrank K
    rw [← finrank_mul_finrank ℚ F K, Algebra.IsQuadraticExtension.finrank_eq_two F K] at h
    omega
  have rk : Units.rank K + 1 = d := by
    rw [Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,IsTotallyComplex.nrRealPlaces_eq_zero,
      zero_add,cr]
    omega
  have powrel : (2:ℝ)^d = 2^Units.rank K*2 := by rw [←rk,pow_succ]
  have ri := IsCMField.regulator_div_regulator_eq_two_pow_mul_indexRealUnits_inv K
  have qp : 0 < (IsCMField.indexRealUnits K : ℝ) := by
    rcases IsCMField.indexRealUnits_eq_one_or_two K with h|h <;> rw [h] <;> norm_num
  have rr : regulator K * (IsCMField.indexRealUnits K : ℝ) = 2^Units.rank K * regulator F := by
    change regulator K / regulator F = _ at ri
    field_simp [regulator_ne_zero F,qp.ne'] at ri
    linarith
  have wp : 2 ≤ torsionOrder F := by
    have h := even_iff_two_dvd.mp (even_torsionOrder F)
    exact Nat.le_of_dvd (torsionOrder_pos F) h
  have low : (2:ℝ) ≤ torsionOrder F := by exact_mod_cast wp
  have sF : 0 < sqrt |(discr F : ℝ)| := Real.sqrt_pos.mpr
    (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F)))
  have sK : 0 < sqrt |(discr K : ℝ)| := Real.sqrt_pos.mpr
    (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  have wF : 0 < (torsionOrder F : ℝ) := Nat.cast_pos.mpr (torsionOrder_pos F)
  have wK : 0 < (torsionOrder K : ℝ) := Nat.cast_pos.mpr (torsionOrder_pos K)
  have realP : nrRealPlaces F = d := (IsTotallyReal.finrank F).symm
  change (2*π)^d * sqrt _ * _ * dedekindZeta_residue F ≤ _ * _ * sqrt _ * _ * dedekindZeta_residue K
  rw [dedekindZeta_residue_def F,dedekindZeta_residue_def K,realP,
    IsTotallyReal.nrComplexPlaces_eq_zero,IsTotallyComplex.nrRealPlaces_eq_zero,cr]
  simp only [pow_zero, mul_one, one_mul]
  field_simp [wF.ne',wK.ne',sK.ne',sF.ne']
  rw [powrel]
  let C := sqrt |(discr F : ℝ)| * (classNumber K : ℝ) * (classNumber F : ℝ)
  have nonneg : 0 ≤ C * (2^Units.rank K * regulator F) := by
    dsimp [C]
    have := regulator_pos F
    positivity
  calc _ = (C * (2^Units.rank K * regulator F))*2 := by dsimp [C,F]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left low nonneg
       _ = _ := by rw [← rr]; dsimp [C,F]; ring

private theorem from_residue (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (lam : ℝ) (hl : 1 < lam)
    (hr : |(discr K : ℝ)| / |(discr (maximalRealSubfield K) : ℝ)| ≤
      lam ^ finrank ℚ (maximalRealSubfield K))
    (roots : (torsionOrder K : ℝ) ≤ 2*lam^2)
    (zeta : dedekindZeta_residue K ≤ dedekindZeta_residue (maximalRealSubfield K) *
      (2 * (exp 1 * log lam / 2) ^ finrank ℚ (maximalRealSubfield K))) :
    (classNumber K : ℝ) ≤ (classNumber (maximalRealSubfield K) : ℝ) *
      (8 * lam^2 * (sqrt lam * log lam * (exp 1 / (4 * π)))^finrank ℚ (maximalRealSubfield K)) := by
  let F := maximalRealSubfield K
  let d := finrank ℚ F
  change _ / |(discr F : ℝ)| ≤ lam^d at hr
  change _ ≤ dedekindZeta_residue F * (2 * (exp 1 * log lam / 2)^d) at zeta
  change _ ≤ (classNumber F : ℝ) * (8 * lam^2 * _^d)
  have posF : 0 < |(discr F : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  have sqrtpos : 0 < sqrt |(discr F : ℝ)| := Real.sqrt_pos.mpr posF
  have dcap := (div_le_iff₀ posF).mp hr
  have sp (m : ℕ) : sqrt (lam^m) = (sqrt lam)^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,Real.sqrt_mul (pow_nonneg (by linarith) _),ih,pow_succ]
  have sc : sqrt |(discr K : ℝ)| ≤ sqrt |(discr F : ℝ)| * (sqrt lam)^d := by
    calc _ ≤ sqrt (lam^d * |(discr F : ℝ)|) := Real.sqrt_le_sqrt dcap
         _ = _ := by rw [mul_comm,Real.sqrt_mul posF.le,sp]
  have qi : (IsCMField.indexRealUnits K : ℝ) ≤ 2 := by
    rcases IsCMField.indexRealUnits_eq_one_or_two K with h|h <;> rw [h] <;> norm_num
  have lc : 0 < log lam := Real.log_pos hl
  have rf := dedekindZeta_residue_pos F
  have rk := dedekindZeta_residue_pos K
  have hK := ratio K
  change (2*π)^d * sqrt |(discr F : ℝ)| * (classNumber K:ℝ) * dedekindZeta_residue F ≤
    (IsCMField.indexRealUnits K:ℝ) * torsionOrder K * sqrt |(discr K : ℝ)| *
    classNumber F * dedekindZeta_residue K at hK
  have powers : (2*π)^d * (sqrt lam * log lam * (exp 1 / (4*π)))^d =
      (sqrt lam)^d * (exp 1 * log lam/2)^d := by
    rw [←mul_pow,←mul_pow]
    congr 1
    field_simp
    ring
  let A := (2*π)^d * sqrt |(discr F : ℝ)| * dedekindZeta_residue F
  have Ap : 0 < A := by dsimp [A]; positivity
  apply le_of_mul_le_mul_left (a := A) _ Ap
  calc _ = (2*π)^d * sqrt |(discr F : ℝ)| * (classNumber K:ℝ) * dedekindZeta_residue F := by
         dsimp [A]; ring
       _ ≤ _ := hK
       _ ≤ (2:ℝ) * (2*lam^2) * (sqrt |(discr F : ℝ)| * (sqrt lam)^d) * classNumber F *
             (dedekindZeta_residue F * (2 * (exp 1 * log lam / 2)^d)) := by gcongr
       _ = (sqrt |(discr F : ℝ)| * dedekindZeta_residue F) *
           ((classNumber F : ℝ) * (8*lam^2)) * ((sqrt lam)^d * (exp 1 * log lam/2)^d) := by ring
       _ = _ := by rw [←powers]; dsimp [A]; ring

theorem transfer (F K : Type*) [Field F] [NumberField F] [IsTotallyReal F]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra F K]
    [Algebra.IsQuadraticExtension F K] (lam : ℝ) (hl : 1 < lam)
    (hr : |(discr K : ℝ)| / |(discr F : ℝ)| ≤ lam^finrank ℚ F)
    (roots : (torsionOrder K : ℝ) ≤ 2*lam^2)
    (analytic : dedekindZeta_residue K ≤ dedekindZeta_residue (maximalRealSubfield K) *
      (2 * (exp 1 * log lam / 2)^finrank ℚ F)) :
    (classNumber K : ℝ) ≤ (classNumber F : ℝ) *
      (8*lam^2*(sqrt lam*log lam*(exp 1/(4*π)))^finrank ℚ F) := by
  let : IsCMField K := IsCMField.ofCMExtension F K
  let e := CMExtension.equivMaximalRealSubfield F K
  have dim := e.toRatAlgEquiv.toLinearEquiv.finrank_eq
  have hd := discr_eq_discr_of_algEquiv F e.toRatAlgEquiv
  have hc : classNumber F = classNumber (maximalRealSubfield K) :=
    Fintype.card_congr (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv e)).toEquiv
  rw [dim,hd] at hr
  rw [dim] at analytic
  rw [hc,dim]
  exact from_residue K lam hl hr roots analytic

/-- Monotonicity in the supplied root-discriminant bound, starting from the
actual log-conductor expression in Louboutin's Theorem 2. -/
theorem analytic_cap (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (lam : ℝ)
    (hr : |(discr K : ℝ)| / |(discr F : ℝ)| ≤ lam^finrank ℚ F)
    (bound : dedekindZeta_residue K ≤ dedekindZeta_residue F *
      (2 * (exp 1 * log (|(discr K : ℝ)| / |(discr F : ℝ)|) /
        (2 * (finrank ℚ F : ℝ)))^finrank ℚ F)) :
    dedekindZeta_residue K ≤ dedekindZeta_residue F * (2*(exp 1*log lam/2)^finrank ℚ F) := by
  let D := |(discr K : ℝ)| / |(discr F : ℝ)|
  have d : 0 < (finrank ℚ F : ℝ) := Nat.cast_pos.mpr finrank_pos
  have dp : 0 < D := div_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
    (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F)))
  have hdiv := discr_dvd_discr F K
  have hsize := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) (Int.natAbs_dvd_natAbs.mpr hdiv)
  have hD : 1 ≤ D := by
    apply (one_le_div (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F)))).mpr
    simpa only [Nat.cast_natAbs, Int.cast_abs] using
      (show ((discr F).natAbs : ℝ) ≤ ((discr K).natAbs : ℝ) by exact_mod_cast hsize)
  have logs := Real.log_le_log dp hr
  rw [Real.log_pow] at logs
  change _ ≤ dedekindZeta_residue F * (2*(exp 1*log D/(2 * (finrank ℚ F:ℝ)))^_) at bound
  have h : exp 1 * log D / (2*(finrank ℚ F : ℝ)) ≤ exp 1 * log lam / 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc _ ≤ exp 1 * ((finrank ℚ F : ℝ)*log lam) := mul_le_mul_of_nonneg_left logs (exp_pos _).le
         _ = _ := by ring
  have p : 0 ≤ exp 1*log D/(2*(finrank ℚ F:ℝ)) :=
    div_nonneg (mul_nonneg (exp_pos _).le (Real.log_nonneg hD)) (by positivity)
  exact bound.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ p h _) (by norm_num)) (dedekindZeta_residue_pos F).le)

end OMA.ResidueSawin90

section SawinNormFibersSec

/- The relative ideal class norm and Dirichlet unit theorem give the two fiber bounds in Sawin Lemma 6. Both signs of each generator have norm one. -/

namespace SawinNormFibers
open scoped nonZeroDivisors NumberField
open NumberField

theorem sawin_class_norm (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] :
    ∃ T : ClassGroup (𝓞 K) →* ClassGroup (𝓞 F),
      ∀ I : (Ideal (𝓞 K))⁰, ∃ J : (Ideal (𝓞 F))⁰,
        J.val = Ideal.relNorm (𝓞 F) I.val ∧ T (ClassGroup.mk0 I)=ClassGroup.mk0 J := by
  classical
  let N (I : (Ideal (𝓞 K))⁰) : (Ideal (𝓞 F))⁰ :=
    ⟨Ideal.relNorm (𝓞 F) I.val, mem_nonZeroDivisors_iff_ne_zero.mpr
      (fun eq => (mem_nonZeroDivisors_iff_ne_zero.mp I.property) (Ideal.relNorm_eq_bot_iff.mp eq))⟩
  have respect {I J : (Ideal (𝓞 K))⁰} (h : ClassGroup.mk0 I=ClassGroup.mk0 J) :
      ClassGroup.mk0 (N I)=ClassGroup.mk0 (N J) := by
    obtain ⟨x,y,hx,hy,eq⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
    apply ClassGroup.mk0_eq_mk0_iff.mpr
    refine ⟨Algebra.intNorm (𝓞 F) (𝓞 K) x,Algebra.intNorm (𝓞 F) (𝓞 K) y,
      fun h => hx (Algebra.intNorm_eq_zero.mp h),fun h => hy (Algebra.intNorm_eq_zero.mp h),?_⟩
    simpa [N] using congrArg (Ideal.relNorm (𝓞 F)) eq
  choose rep hr using (ClassGroup.mk0_surjective : Function.Surjective (ClassGroup.mk0 : (Ideal (𝓞 K))⁰ →* _))
  let f (c : ClassGroup (𝓞 K)) := ClassGroup.mk0 (N (rep c))
  have on (I : (Ideal (𝓞 K))⁰) : f (ClassGroup.mk0 I) = ClassGroup.mk0 (N I) := respect (hr _)
  have n1 : N 1=1 := Subtype.ext (map_one (Ideal.relNorm (𝓞 F)))
  have nm (I J : (Ideal (𝓞 K))⁰) : N (I*J)=N I*N J := Subtype.ext (map_mul (Ideal.relNorm (𝓞 F)) _ _)
  let T : ClassGroup (𝓞 K) →* ClassGroup (𝓞 F) :=
    { toFun := f
      map_one' := by simpa [n1] using on 1
      map_mul' := by
        intro a b
        obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective a
        obtain ⟨J,rfl⟩ := ClassGroup.mk0_surjective b
        rw [←map_mul,on,nm,map_mul,on,on] }
  exact ⟨T, fun I => ⟨N I,rfl,on I⟩⟩


open scoped NumberField BigOperators
open NumberField NumberField.Units

theorem sawin_unit_squares (F : Type) [Field F] [NumberField F] :
    ∃ S : Finset (𝓞 F)ˣ, S.card ≤ 2^(Module.finrank ℚ F) ∧
      ∀ x : (𝓞 F)ˣ, ∃ a ∈ S, ∃ y : (𝓞 F)ˣ, x=a*y^2 := by
  classical
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := torsion F)
  let parity (k : ℤ) : Fin 2 := if k%2=0 then 0 else 1
  have split (u : (𝓞 F)ˣ) (k : ℤ) :
      u^k = u^(parity k).val*(u^(k/2))^2 := by
    rw [← zpow_natCast u (parity k).val,←zpow_natCast (u^(k/2)) 2, ←zpow_mul, ←zpow_add]
    congr 1
    dsimp [parity]; split <;> simp_all <;> omega
  let rep (p : Fin 2 × (Fin (rank F) → Fin 2)) : (𝓞 F)ˣ :=
    (g.val)^p.1.val * ∏ i, (fundSystem F i)^(p.2 i).val
  refine ⟨Finset.univ.image rep,Finset.card_image_le.trans ?_,?_⟩
  · have r : rank F + 1 ≤ Module.finrank ℚ F := by
      unfold rank
      have h := InfinitePlace.card_add_two_mul_card_eq_rank F
      have c := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces F
      have pos := Module.finrank_pos (R := ℚ) (M := F)
      omega
    simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun]
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) r
  · intro x
    obtain ⟨⟨z,e⟩,hx,_⟩ := exist_unique_eq_mul_prod F x
    obtain ⟨j,hj⟩ := hg z
    let p : Fin 2 × (Fin (rank F) → Fin 2) := (parity j,fun i => parity (e i))
    refine ⟨rep p,Finset.mem_image_of_mem _ (Finset.mem_univ _),
        g.val^(j/2) * ∏ i, (fundSystem F i)^(e i / 2),?_⟩
    have zz : z.val = g.val^j := congrArg Subtype.val hj.symm
    rw [hx]; change z.val * (∏ i, fundSystem F i ^ e i) = _
    rw [zz,split _ j]; simp_rw [split (fundSystem F _) (e _)]
    rw [Finset.prod_mul_distrib,Finset.prod_pow,mul_pow]
    dsimp [rep,p]
    exact mul_mul_mul_comm _ _ _ _


open scoped nonZeroDivisors NumberField
open NumberField FractionalIdeal

theorem sawin_principal (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (I J : (Ideal (𝓞 K))⁰) (hc : ClassGroup.mk0 I = ClassGroup.mk0 J)
    (hn : Ideal.relNorm (𝓞 F) I.val = Ideal.relNorm (𝓞 F) J.val) :
    ∃ b : K, b ≠ 0 ∧ spanSingleton (𝓞 K)⁰ b * I.val = (J.val : FractionalIdeal (𝓞 K)⁰ K) ∧
      ∃ u : (𝓞 F)ˣ, Algebra.norm F b = algebraMap (𝓞 F) F (u : 𝓞 F) := by
  obtain ⟨x,y,hx,hy,h⟩ := ClassGroup.mk0_eq_mk0_iff.mp hc
  have hy' : y ∈ (𝓞 K)⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr hy
  let b := IsLocalization.mk' K x ⟨y,hy'⟩
  have byx : b=algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y := IsFractionRing.mk'_eq_div _
  have xi : Function.Injective (algebraMap (𝓞 K) K) := RingOfIntegers.coe_injective
  have nz (t : 𝓞 K) (ht : t ≠ 0) : algebraMap (𝓞 K) K t ≠ 0 := fun eq => ht (xi (eq.trans (map_zero _).symm))
  refine ⟨b,by rw [byx]; exact div_ne_zero (nz x hx) (nz y hy),
    (FractionalIdeal.mk'_mul_coeIdeal_eq_coeIdeal K hy').mpr h,?_⟩
  let N := Algebra.intNorm (𝓞 F) (𝓞 K)
  have jnz : Ideal.relNorm (𝓞 F) J.val ≠ 0 :=
    fun eq => mem_nonZeroDivisors_iff_ne_zero.mp J.property (Ideal.relNorm_eq_bot_iff.mp eq)
  have eq : Ideal.span {N x} * Ideal.relNorm (𝓞 F) J.val = Ideal.span {N y} * Ideal.relNorm (𝓞 F) J.val := by
    simpa [N,hn] using congrArg (Ideal.relNorm (𝓞 F)) h
  have assoc := Ideal.span_singleton_eq_span_singleton.mp (mul_right_cancel₀ jnz eq)
  obtain ⟨u,hu⟩ := assoc.symm
  refine ⟨u,?_⟩
  have bridge (z : 𝓞 K) : Algebra.norm F (algebraMap (𝓞 K) K z) = algebraMap (𝓞 F) F (N z) := by
    exact (Algebra.algebraMap_intNorm (L := K) ..).symm
  rw [byx,div_eq_mul_inv,map_mul,Algebra.norm_inv,bridge,bridge,←hu,map_mul]
  have fnz : algebraMap (𝓞 F) F (N y) ≠ 0 := by
    rw [←bridge]; exact fun h => hy ((Algebra.norm_eq_zero_iff.mp h) |> fun h => xi (h.trans (map_zero _).symm))
  field_simp


open scoped Classical NumberField nonZeroDivisors
open NumberField FractionalIdeal Finset

theorem sawin_heavy {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    (f : A → B) : ∃ a : A, Fintype.card A ≤ Fintype.card B * Fintype.card {i // f i = f a} := by
  classical
  let size (b : B) := (Finset.univ.filter (fun i : A => f i=b)).card
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image (Finset.univ : Finset A) (fun i => size (f i)) Finset.univ_nonempty
  have bound (b : B) : size b ≤ size (f a) := by
    by_cases h : ∃ i, f i=b
    · obtain ⟨i,rfl⟩ := h; exact ha i (Finset.mem_univ _)
    · have : ∀ i, f i ≠ b := fun i hi => h ⟨i,hi⟩
      simp [size,this]
  refine ⟨a,?_⟩
  have eq : Fintype.card A = ∑ b : B, size b := Finset.card_eq_sum_card_fiberwise (by simp)
  rw [eq,Fintype.card_subtype]
  simpa [size] using Finset.sum_le_sum (s := (Finset.univ : Finset B)) (fun i _ => bound i)

theorem sawin_span_unit (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (u : (𝓞 F)ˣ) : spanSingleton (𝓞 K)⁰ (algebraMap F K (algebraMap (𝓞 F) F (u:𝓞 F)))=1 := by
  let v : (𝓞 K)ˣ := Units.map (algebraMap (𝓞 F) (𝓞 K)) u
  have eq : algebraMap F K (algebraMap (𝓞 F) F (u:𝓞 F)) = algebraMap (𝓞 K) K (v : 𝓞 K) := by
    change _ = algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) (u:𝓞 F))
    rw [←IsScalarTower.algebraMap_apply, ←IsScalarTower.algebraMap_apply]
  rw [eq,← coeIdeal_span_singleton,Ideal.span_singleton_eq_top.mpr v.isUnit]
  rfl

theorem sawin_factor_units (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] {I J : Ideal (𝓞 K)} (b : K)
    (nz : b ≠ 0) (eq : spanSingleton (𝓞 K)⁰ b * I = (J : FractionalIdeal (𝓞 K)⁰ K))
    (a y : (𝓞 F)ˣ) (hn : Algebra.norm F b = algebraMap (𝓞 F) F (a*y^2 : (𝓞 F)ˣ)) :
    ∃ t : K, t ≠ 0 ∧ spanSingleton (𝓞 K)⁰ t * I = (J : FractionalIdeal (𝓞 K)⁰ K) ∧
      Algebra.norm F t = algebraMap (𝓞 F) F (a : 𝓞 F) := by
  let v := algebraMap (𝓞 F) F ((y⁻¹ : (𝓞 F)ˣ) : 𝓞 F)
  have vu : IsUnit v := (y⁻¹).isUnit.map _
  refine ⟨algebraMap F K v * b,mul_ne_zero (vu.map (algebraMap F K)).ne_zero nz,?_,?_⟩
  · rw [←spanSingleton_mul_spanSingleton, sawin_span_unit F K y⁻¹,one_mul,eq]
  · rw [map_mul,Algebra.norm_algebraMap,Algebra.IsQuadraticExtension.finrank_eq_two F K,hn]
    dsimp [v]
    let φ := (algebraMap (𝓞 F) F).toMonoidHom.comp (Units.coeHom (𝓞 F))
    change (φ y⁻¹)^2 * φ (a*y^2)=φ a
    rw [←map_pow,←map_mul]; apply congrArg φ; simp [mul_comm, mul_assoc]


open scoped NumberField nonZeroDivisors
open NumberField FractionalIdeal

theorem sawin_signs (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] {D : Type*} [Fintype D] (s : D)
    (I : Ideal (𝓞 K)) (J : D → Ideal (𝓞 K)) (inj : Function.Injective J)
    (t : D → K) (nz : ∀ j, t j ≠ 0)
    (moves : ∀ j, spanSingleton (𝓞 K)⁰ (t j) * I = (J j : FractionalIdeal (𝓞 K)⁰ K))
    (norm : ∀ j, Algebra.norm F (t j) = Algebra.norm F (t s)) :
    ∃ B : Finset K, 2*Fintype.card D = B.card ∧
      ∀ β ∈ B, (∀ a ∈ J s, ∃ b : 𝓞 K, algebraMap (𝓞 K) K b = β * algebraMap (𝓞 K) K a) ∧
        Algebra.norm F β=1 := by
  classical
  let q (p : D × Bool) := (if p.2 then -1 else 1 : K) * (t p.1 / t s)
  have signspan (b : Bool) : spanSingleton (𝓞 K)⁰ (if b then -1 else 1 : K)=1 := by
    cases b
    · simp [spanSingleton_one]
    · change spanSingleton (𝓞 K)⁰ (-1 : K) = 1
      rw [show (-1 : K)=algebraMap (𝓞 K) K (-1) by simp,←coeIdeal_span_singleton,
          Ideal.span_singleton_eq_top.mpr (by simp)]
      rfl
  have scale (p : D × Bool) : spanSingleton (𝓞 K)⁰ (q p) * (J s : FractionalIdeal (𝓞 K)⁰ K) = J p.1 := by
    dsimp [q]
    rw [←spanSingleton_mul_spanSingleton, signspan,one_mul, ←moves s,←mul_assoc,
      spanSingleton_mul_spanSingleton,div_mul_cancel₀ _ (nz s),moves]
  have qi : Function.Injective q := by
    intro u v eq
    have eq' := (scale u).symm.trans ((congrArg (fun b => spanSingleton (𝓞 K)⁰ b * (J s : FractionalIdeal (𝓞 K)⁰ K)) eq).trans (scale v))
    have same := inj (FractionalIdeal.coeIdeal_inj.mp eq')
    apply Prod.ext same
    obtain ⟨i,b⟩ := u; obtain ⟨j,c⟩ := v
    change i=j at same; subst j
    have ne := div_ne_zero (nz i) (nz s)
    cases b <;> cases c <;> simp_all [q,neg_eq_self]
    exact (div_ne_zero (nz i) (nz s)) (neg_eq_self.mp eq.symm)
  refine ⟨Finset.univ.image q,by rw [Finset.card_image_of_injective _ qi]; simp [mul_comm],?_⟩
  intro β hβ
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hβ
  constructor
  · intro a ha
    have mem : q p * algebraMap (𝓞 K) K a ∈ (J p.1 : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [←scale p]
      exact mem_singleton_mul.mpr ⟨_,mem_coeIdeal_of_mem _ ha,rfl⟩
    obtain ⟨b,_,hb⟩ := (mem_coeIdeal _).mp mem
    exact ⟨b,hb⟩
  · have nn : Algebra.norm F (t s) ≠ 0 := Algebra.norm_ne_zero_iff.mpr (nz s)
    have signnorm (b : Bool) : Algebra.norm F (if b then -1 else 1 : K)=1 := by
      cases b
      · simp
      · change Algebra.norm F (-1:K)=1
        rw [show (-1:K)=algebraMap F K (-1) by simp, Algebra.norm_algebraMap,
          Algebra.IsQuadraticExtension.finrank_eq_two F K]; norm_num
    dsimp only [q]; rw [map_mul,signnorm,one_mul,div_eq_mul_inv,map_mul,Algebra.norm_inv,norm p.1,mul_inv_cancel₀ nn]


end SawinNormFibers
open SawinNormFibers
open scoped Classical nonZeroDivisors NumberField
open NumberField FractionalIdeal

lemma sawin_h3_r1_h1 :
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K],
    ∃ T : ClassGroup (NumberField.RingOfIntegers K) →* ClassGroup (NumberField.RingOfIntegers F),
      (∀ I : (Ideal (NumberField.RingOfIntegers K))⁰, ∃ J : (Ideal (NumberField.RingOfIntegers F))⁰,
        J.val = Ideal.relNorm (NumberField.RingOfIntegers F) I.val ∧ T (ClassGroup.mk0 I) = ClassGroup.mk0 J) ∧
      ∀ L : Finset (Ideal (NumberField.RingOfIntegers K)), L.Nonempty → (∀ I ∈ L, I ≠ ⊥) →
        (∀ I ∈ L, ∀ J ∈ L, Ideal.relNorm (NumberField.RingOfIntegers F) I = Ideal.relNorm (NumberField.RingOfIntegers F) J) →
        ∃ J₀ ∈ L, ∃ B : Finset K,
          (∀ β ∈ B, (∀ a ∈ J₀, ∃ b : NumberField.RingOfIntegers K,
            algebraMap (NumberField.RingOfIntegers K) K b = β * algebraMap (NumberField.RingOfIntegers K) K a) ∧ Algebra.norm F β = 1) ∧
          2 * L.card * NumberField.classNumber F ≤
            B.card * 2 ^ (Module.finrank ℚ F) * NumberField.classNumber K * T.range.index := by
  classical
  intro F K _ _ _ _ _ _
  obtain ⟨T,spec⟩ := sawin_class_norm F K
  refine ⟨T,spec,?_⟩
  intro L nonempty nz hn
  let A := {j // j ∈ L}
  let : Nonempty A := nonempty.to_subtype
  let ideal (j : A) : (Ideal (𝓞 K))⁰ := ⟨j.val,mem_nonZeroDivisors_iff_ne_zero.mpr (nz _ j.property)⟩
  let c (j : A) := ClassGroup.mk0 (ideal j)
  let base : A := Classical.arbitrary A
  have norm_eq (i j : A) : T (c i) = T (c j) := by
    obtain ⟨I,hI,hi⟩ := spec (ideal i); obtain ⟨J,hJ,hj⟩ := spec (ideal j)
    have eq : I=J := Subtype.ext ((hI.trans (hn _ i.property _ j.property)).trans hJ.symm)
    exact hi.trans ((congrArg ClassGroup.mk0 eq).trans hj.symm)
  let color (j : A) : T.ker := ⟨c j / c base,by
    change T (c j / c base) = 1; rw [map_div,norm_eq j base, div_self']⟩
  obtain ⟨j₀,hclass⟩ := sawin_heavy color
  let E := {j : A // color j = color j₀}
  let e₀ : E := ⟨j₀,rfl⟩
  let : Nonempty E := ⟨e₀⟩
  have cls (i : E) : c j₀ = c i.val := by
    have h := congrArg Subtype.val i.property
    change c i.val / c base = c j₀ / c base at h
    simpa using h.symm
  obtain ⟨S,size,cover⟩ := sawin_unit_squares F
  have witness (i : E) : ∃ a : S, ∃ t : K, t ≠ 0 ∧
      spanSingleton (𝓞 K)⁰ t * (ideal j₀).val = ((ideal i.val).val : FractionalIdeal (𝓞 K)⁰ K) ∧
      Algebra.norm F t = algebraMap (𝓞 F) F (a.val : 𝓞 F) := by
    obtain ⟨b,hb,move,u,nu⟩ := sawin_principal F K (ideal j₀) (ideal i.val) (cls i) (hn _ j₀.property _ i.val.property)
    obtain ⟨a,ha,y,hu⟩ := cover u
    rw [hu] at nu
    exact ⟨⟨a,ha⟩,sawin_factor_units F K b hb move a y nu⟩
  choose label t ht mt nt using witness
  obtain ⟨e,hsquare⟩ := sawin_heavy label
  let D := {j : E // label j = label e}
  let root : D := ⟨e,rfl⟩
  let J (j : D) : Ideal (𝓞 K) := j.val.val.val
  have ji : Function.Injective J := fun i j h => Subtype.ext (Subtype.ext (Subtype.ext h))
  obtain ⟨B,count,good⟩ := sawin_signs F K root (ideal j₀).val J ji (fun j => t j.val)
    (fun j => ht j.val) (fun j => mt j.val) (fun j => by rw [nt,nt,j.property])
  refine ⟨J root,root.val.val.property,B,good,?_⟩
  have mass : L.card ≤ Fintype.card T.ker * (S.card * Fintype.card D) := by
    have first : L.card ≤ Fintype.card T.ker * Fintype.card E := by
      have ca : Nat.card A = L.card := by simp [Nat.card_eq_fintype_card,A]
      simpa only [←Nat.card_eq_fintype_card,ca,E] using hclass
    have second : Fintype.card E ≤ S.card * Fintype.card D := by
      have cb : Nat.card S = S.card := by simp [Nat.card_eq_fintype_card]
      simpa only [←Nat.card_eq_fintype_card,cb,D] using hsquare
    exact first.trans (Nat.mul_le_mul_left _ second)
  have kr := T.ker.card_mul_index
  rw [Subgroup.index_ker] at kr
  have rr := T.range.card_mul_index
  have iden : Fintype.card T.ker * classNumber F = classNumber K * T.range.index := by
    change Fintype.card T.ker * Fintype.card (ClassGroup (𝓞 F)) = Fintype.card (ClassGroup (𝓞 K)) * T.range.index
    simp only [Nat.card_eq_fintype_card] at kr rr
    rw [←rr,←kr,mul_assoc]
  calc
    2*L.card*classNumber F ≤ 2*(Fintype.card T.ker*(S.card*Fintype.card D))*classNumber F := by gcongr
    _ = (2*Fintype.card D)*S.card*(Fintype.card T.ker*classNumber F) := by ring
    _ ≤ B.card*2^(Module.finrank ℚ F)*(classNumber K*T.range.index) := by rw [count,iden]; gcongr
    _ = _ := by ring
end SawinNormFibersSec



section SawinH4Sec

/-
# Proof of Sawin `H4` (`Erdos90.erdos_90.variants.sawin_explicit.R1.H4`)

Ideal family construction, CM norm-1 identity on complex embeddings, and Euclidean lattice embedding.
-/

open NumberField EuclideanGeometry
open scoped EuclideanGeometry

namespace H4Proof

private lemma cm_norm_one_embedding_norm
    (F K : Type) [Field F] [CharZero F] [NumberField F] [IsTotallyReal F]
    [Field K] [CharZero K] [NumberField K] [IsTotallyComplex K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K]
    {β : K} (hβ : Algebra.norm F β = 1) (φ : K →+* ℂ) : ‖φ β‖ = 1 := by
  classical
  have : IsCMField K := IsCMField.ofCMExtension F K
  let τ : K ≃ₐ[F] K :=
    { toRingEquiv := (IsCMField.complexConj K).toRingEquiv
      commutes' := fun r => by
        change IsCMField.complexConj K
            (algebraMap (maximalRealSubfield K) K (CMExtension.equivMaximalRealSubfield F K r)) =
          algebraMap (maximalRealSubfield K) K (CMExtension.equivMaximalRealSubfield F K r)
        exact (IsCMField.complexConj K).commutes _ }
  have hτ_ne : τ ≠ 1 := by
    intro h
    apply IsCMField.complexConj_ne_one K
    ext x
    exact congr_arg (fun σ : K ≃ₐ[F] K => σ x) h
  have : IsGalois F K := Algebra.IsQuadraticExtension.isGalois F K
  have hcard : Nat.card (K ≃ₐ[F] K) = 2 := by
    rw [IsGalois.card_aut_eq_finrank F K, Algebra.IsQuadraticExtension.finrank_eq_two F K]
  have huniv : (Finset.univ : Finset (K ≃ₐ[F] K)) = {1, τ} := by
    refine (Finset.eq_univ_of_card {1, τ} ?_).symm
    rw [Finset.card_pair hτ_ne.symm, ← Nat.card_eq_fintype_card, hcard]
  have hprod : algebraMap F K (Algebra.norm F β) = β * IsCMField.complexConj K β := by
    rw [Algebra.norm_eq_prod_automorphisms F β, huniv, Finset.prod_pair hτ_ne.symm]
    rfl
  rw [hβ, map_one] at hprod
  have hφ : φ β * starRingEnd ℂ (φ β) = 1 := by
    have h0 := congr_arg φ hprod.symm
    rwa [map_mul, map_one, IsCMField.complexEmbedding_complexConj] at h0
  have hnorm : ‖φ β‖ * ‖φ β‖ = 1 := by
    have h0 := congr_arg (fun z : ℂ => ‖z‖) hφ
    simpa [norm_mul, Complex.norm_conj] using h0
  by_contra! hne
  rcases lt_or_gt_of_ne hne with h | h <;> nlinarith [norm_nonneg (φ β)]

private lemma inv_ideal_norm_lower
    (K : Type) [Field K] [NumberField K]
    (J₀ : Ideal (𝓞 K)) (hJ₀ : J₀ ≠ ⊥) (habs_pos : 0 < Ideal.absNorm J₀)
    {x : K} (hx0 : x ≠ 0)
    (hxJ : ∀ a ∈ J₀, ∃ b : 𝓞 K, algebraMap (𝓞 K) K b = x * algebraMap (𝓞 K) K a) :
    (Ideal.absNorm J₀ : ℝ)⁻¹ ≤ |(Algebra.norm ℚ x : ℝ)| := by
  rcases IsFractionRing.div_surjective (𝓞 K) x with ⟨n, m, hm_nzd, rfl⟩
  have hm0 : m ≠ 0 := nonZeroDivisors.ne_zero hm_nzd
  have hmK : algebraMap (𝓞 K) K m ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hm0
  have hn0 : n ≠ 0 := by
    intro h
    apply hx0
    simp [h]
  have hle : Ideal.span {n} * J₀ ≤ Ideal.span {m} := by
    rw [Ideal.mul_le]
    intro r hr a ha
    rw [Ideal.mem_span_singleton] at hr
    rcases hr with ⟨c, rfl⟩
    rcases hxJ a ha with ⟨b, hb⟩
    have hmul : algebraMap (𝓞 K) K (n * a) = algebraMap (𝓞 K) K (m * b) := by
      calc algebraMap (𝓞 K) K (n * a)
          = (algebraMap (𝓞 K) K n / algebraMap (𝓞 K) K m * algebraMap (𝓞 K) K m) *
              algebraMap (𝓞 K) K a := by rw [map_mul, div_mul_cancel₀ _ hmK]
        _ = algebraMap (𝓞 K) K m *
              (algebraMap (𝓞 K) K n / algebraMap (𝓞 K) K m * algebraMap (𝓞 K) K a) := by
            ring
        _ = algebraMap (𝓞 K) K (m * b) := by rw [← hb, map_mul]
    have hna : n * a = m * b := (IsFractionRing.injective (𝓞 K) K) hmul
    rw [Ideal.mem_span_singleton]
    refine ⟨c * b, ?_⟩
    calc (n * c) * a = c * (n * a) := by ring
      _ = c * (m * b) := by rw [hna]
      _ = m * (c * b) := by ring
  have hdvd : Ideal.absNorm (Ideal.span {m}) ∣
      Ideal.absNorm (Ideal.span {n}) * Ideal.absNorm J₀ := by
    rw [← map_mul]
    exact Ideal.absNorm_dvd_absNorm_of_le hle
  have hnorm_n0 : Algebra.norm ℤ n ≠ 0 := by
    intro h0
    have hq0 : Algebra.norm ℚ (algebraMap (𝓞 K) K n) = 0 := by
      rw [← Algebra.coe_norm_int, h0, Int.cast_zero]
    rw [Algebra.norm_eq_zero_iff] at hq0
    exact hn0 ((IsFractionRing.injective (𝓞 K) K) (by simpa using hq0))
  have hrhs_pos : 0 < Ideal.absNorm (Ideal.span {n}) * Ideal.absNorm J₀ := by
    rw [Ideal.absNorm_span_singleton]
    exact Nat.mul_pos (Int.natAbs_pos.mpr hnorm_n0) habs_pos
  have hnat_le : Ideal.absNorm (Ideal.span {m}) ≤
      Ideal.absNorm (Ideal.span {n}) * Ideal.absNorm J₀ :=
    Nat.le_of_dvd hrhs_pos hdvd
  rw [Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton] at hnat_le
  have hreal_le : |(Algebra.norm ℤ m : ℝ)| ≤ |(Algebra.norm ℤ n : ℝ)| * (Ideal.absNorm J₀ : ℝ) := by
    have hcast : ((Algebra.norm ℤ m).natAbs : ℝ) ≤
        ((Algebra.norm ℤ n).natAbs : ℝ) * (Ideal.absNorm J₀ : ℝ) := by
      exact_mod_cast hnat_le
    simpa [Nat.cast_natAbs] using hcast
  have hm_norm_ne : Algebra.norm ℚ (algebraMap (𝓞 K) K m) ≠ 0 := by
    rw [Ne, Algebra.norm_eq_zero_iff]
    exact hmK
  have hq_rel : Algebra.norm ℚ (algebraMap (𝓞 K) K n / algebraMap (𝓞 K) K m) =
      Algebra.norm ℚ (algebraMap (𝓞 K) K n) / Algebra.norm ℚ (algebraMap (𝓞 K) K m) := by
    rw [eq_div_iff hm_norm_ne, ← map_mul, div_mul_cancel₀ _ hmK]
  have hr_eq : (Algebra.norm ℤ m : ℝ) = (Algebra.norm ℚ (algebraMap (𝓞 K) K m) : ℝ) := by
    have h := congr_arg ((↑) : ℚ → ℝ) (Algebra.coe_norm_int m)
    simpa using h
  have hr_eq_n : (Algebra.norm ℤ n : ℝ) = (Algebra.norm ℚ (algebraMap (𝓞 K) K n) : ℝ) := by
    have h := congr_arg ((↑) : ℚ → ℝ) (Algebra.coe_norm_int n)
    simpa using h
  have hxm_abs : |(Algebra.norm ℚ (algebraMap (𝓞 K) K n / algebraMap (𝓞 K) K m) : ℝ)| =
      |(Algebra.norm ℚ (algebraMap (𝓞 K) K n) : ℝ)| /
        |(Algebra.norm ℚ (algebraMap (𝓞 K) K m) : ℝ)| := by
    rw [hq_rel, Rat.cast_div, abs_div]
  have hm_abs_pos : 0 < |(Algebra.norm ℚ (algebraMap (𝓞 K) K m) : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast hm_norm_ne
  have hJ_pos : (0 : ℝ) < (Ideal.absNorm J₀ : ℝ) := by exact_mod_cast habs_pos
  rw [hr_eq, hr_eq_n] at hreal_le
  rw [hxm_abs, le_div_iff₀ hm_abs_pos]
  calc (Ideal.absNorm J₀ : ℝ)⁻¹ * |(Algebra.norm ℚ (algebraMap (𝓞 K) K m) : ℝ)|
      ≤ (Ideal.absNorm J₀ : ℝ)⁻¹ * (|(Algebra.norm ℚ (algebraMap (𝓞 K) K n) : ℝ)| *
          (Ideal.absNorm J₀ : ℝ)) := by gcongr
    _ = |(Algebra.norm ℚ (algebraMap (𝓞 K) K n) : ℝ)| := by
          rw [mul_left_comm, inv_mul_cancel₀ hJ_pos.ne', mul_one]

lemma h4_aux
    (F K : Type) [Field F] [CharZero F] [NumberField F] [IsTotallyReal F]
    [Field K] [CharZero K] [NumberField K] [IsTotallyComplex K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K]
    (hd_pos : 1 ≤ Module.finrank ℚ F)
    (S_Q : Finset ℕ) (e f k : ℕ → ℕ) (C_loss : ℝ)
    (_hC_pos : 0 < C_loss)
    (hSQ : ∀ p ∈ S_Q, p.Prime ∧ 1 ≤ e p ∧ 1 ≤ f p ∧ 1 ≤ k p)
    (hP_hyp : ∀ p ∈ S_Q, ∀ 𝔭 ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
      𝔭.ramificationIdx ℤ = e p ∧ 𝔭.inertiaDeg ℤ ≤ f p ∧ Nat.card (𝔭.primesOver (𝓞 K)) = 2)
    (hH3 : ∀ (L : Finset (Ideal (𝓞 K))),
      L.Nonempty → (∀ J ∈ L, J ≠ ⊥) →
      (∀ J₁ ∈ L, ∀ J₂ ∈ L, Ideal.relNorm (𝓞 F) J₁ = Ideal.relNorm (𝓞 F) J₂) →
      ∃ J₀ ∈ L, ∃ B : Finset K,
        (∀ β ∈ B, (∀ a ∈ J₀, ∃ b : 𝓞 K, algebraMap (𝓞 K) K b = β * algebraMap (𝓞 K) K a) ∧
          Algebra.norm F β = 1) ∧
        (L.card : ℝ) ≤ (B.card : ℝ) * C_loss) :
    ∃ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * Module.finrank ℚ F))))
      (ρ : ℝ) (π : Λ →+ ℝ²) (S : Finset Λ),
      0 < ρ ∧
      (∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * Module.finrank ℚ F)))‖) ∧
      Function.Injective π ∧
      (∀ v ∈ S, ‖(v : EuclideanSpace ℝ (Fin (2 * Module.finrank ℚ F)))‖ ≤ 1) ∧
      (∀ v ∈ S, ‖π v‖ = 1) ∧
      ρ⁻¹ ≤ ∏ p ∈ S_Q, (p : ℝ) ^ ((k p : ℝ) / (2 * (e p : ℝ))) ∧
      ∏ p ∈ S_Q, ((k p : ℝ) + 1) ^ ((Module.finrank ℚ F : ℝ) / ((e p : ℝ) * (f p : ℝ))) ≤
        (S.card : ℝ) * C_loss := by
  classical
  let d : ℕ := Module.finrank ℚ F
  let idxEquiv : Fin d × Fin 2 ≃ Fin (2 * d) :=
    { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
      invFun := fun q => (⟨q.1 / 2, by omega⟩, ⟨q.1 % 2, by omega⟩)
      left_inv := fun p => by rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; ext <;> dsimp <;> omega
      right_inv := fun q => by rcases q with ⟨q, hq⟩; ext; dsimp; omega }
  have hfin_OF_OK : Module.finrank (𝓞 F) (𝓞 K) = 2 := by
    rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K,
      Algebra.IsQuadraticExtension.finrank_eq_two F K]
  have hfin_Z_OF : Module.finrank ℤ (𝓞 F) = d := by
    exact NumberField.RingOfIntegers.rank F
  have hIp_max : ∀ p : {p // p ∈ S_Q}, (Ideal.span {(p.1 : ℤ)} : Ideal ℤ).IsMaximal := fun p =>
    have hp : p.1.Prime := (hSQ p.1 p.2).1
    have hne : (Ideal.span {(p.1 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Int.natCast_ne_zero.mpr hp.ne_zero
    ((Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)).isMaximal hne
  let Idx := Σ p : {p // p ∈ S_Q}, ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F))
  have h_pair : ∀ x : Idx,
      ∃ (q₁ q₂ : (x.2.1).primesOver (𝓞 K)),
        q₁ ≠ q₂ ∧ (q₁.1.inertiaDeg (𝓞 F) = 1 ∧ q₂.1.inertiaDeg (𝓞 F) = 1) := by
    intro x
    have hp_prime : x.1.1.Prime := (hSQ x.1.1 x.1.2).1
    have hIp_ne : (Ideal.span {(x.1.1 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Int.natCast_ne_zero.mpr hp_prime.ne_zero
    have h𝔭_prime : x.2.1.IsPrime := x.2.2.1
    have h𝔭_ne : x.2.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hIp_ne x.2.2
    have h𝔭_max : x.2.1.IsMaximal := h𝔭_prime.isMaximal h𝔭_ne
    have hcard2 : Nat.card ((x.2.1).primesOver (𝓞 K)) = 2 :=
      (hP_hyp x.1.1 x.1.2 x.2.1 x.2.2).2.2
    rcases Nat.card_eq_two_iff.mp hcard2 with ⟨q₁, q₂, hq_ne, hq_univ⟩
    have hsum := Ideal.sum_ramification_inertia_eq_finrank x.2.1 (𝓞 K)
    rw [hfin_OF_OK] at hsum
    have huniv : (Finset.univ : Finset ((x.2.1).primesOver (𝓞 K))) = {q₁, q₂} := by
      ext q
      have hmem : q ∈ ({q₁, q₂} : Set ((x.2.1).primesOver (𝓞 K))) := by
        rw [hq_univ]; trivial
      simpa using hmem
    rw [huniv, Finset.sum_pair hq_ne] at hsum
    have : q₁.1.IsPrime := q₁.2.1
    have : q₂.1.IsPrime := q₂.2.1
    have hpos_e1 : 0 < q₁.1.ramificationIdx (𝓞 F) := Ideal.ramificationIdx_pos q₁.1 (𝓞 F)
    have hpos_f1 : 0 < q₁.1.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos q₁.1 (𝓞 F)
    have hpos_e2 : 0 < q₂.1.ramificationIdx (𝓞 F) := Ideal.ramificationIdx_pos q₂.1 (𝓞 F)
    have hpos_f2 : 0 < q₂.1.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos q₂.1 (𝓞 F)
    have hmul1 : 1 ≤ q₁.1.ramificationIdx (𝓞 F) * q₁.1.inertiaDeg (𝓞 F) :=
      Nat.succ_le_of_lt (Nat.mul_pos hpos_e1 hpos_f1)
    have hmul2 : 1 ≤ q₂.1.ramificationIdx (𝓞 F) * q₂.1.inertiaDeg (𝓞 F) :=
      Nat.succ_le_of_lt (Nat.mul_pos hpos_e2 hpos_f2)
    have heq1 : q₁.1.ramificationIdx (𝓞 F) * q₁.1.inertiaDeg (𝓞 F) = 1 := by omega
    have heq2 : q₂.1.ramificationIdx (𝓞 F) * q₂.1.inertiaDeg (𝓞 F) = 1 := by omega
    have hf1 : q₁.1.inertiaDeg (𝓞 F) = 1 := by
      by_contra h
      have : 2 ≤ q₁.1.inertiaDeg (𝓞 F) := by omega
      nlinarith
    have hf2 : q₂.1.inertiaDeg (𝓞 F) = 1 := by
      by_contra h
      have : 2 ≤ q₂.1.inertiaDeg (𝓞 F) := by omega
      nlinarith
    exact ⟨q₁, q₂, hq_ne, hf1, hf2⟩
  choose q₁ q₂ hq_ne hq_inert using h_pair
  have hrelNorm_q1 : ∀ x : Idx, Ideal.relNorm (𝓞 F) (q₁ x).1 = x.2.1 := by
    intro x
    have hp_prime : x.1.1.Prime := (hSQ x.1.1 x.1.2).1
    have hIp_ne : (Ideal.span {(x.1.1 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Int.natCast_ne_zero.mpr hp_prime.ne_zero
    have h𝔭_ne : x.2.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hIp_ne x.2.2
    have h𝔭_max : x.2.1.IsMaximal := x.2.2.1.isMaximal h𝔭_ne
    have hq1_ne : (q₁ x).1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver h𝔭_ne (q₁ x).2
    have hq1_max : (q₁ x).1.IsMaximal := (q₁ x).2.1.isMaximal hq1_ne
    have hlo : (q₁ x).1.LiesOver x.2.1 := (q₁ x).2.2
    rw [Ideal.relNorm_eq_pow_of_isMaximal (R := 𝓞 F) (q₁ x).1 x.2.1,
      (hq_inert x).1, pow_one]
  have hrelNorm_q2 : ∀ x : Idx, Ideal.relNorm (𝓞 F) (q₂ x).1 = x.2.1 := by
    intro x
    have hp_prime : x.1.1.Prime := (hSQ x.1.1 x.1.2).1
    have hIp_ne : (Ideal.span {(x.1.1 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Int.natCast_ne_zero.mpr hp_prime.ne_zero
    have h𝔭_ne : x.2.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hIp_ne x.2.2
    have h𝔭_max : x.2.1.IsMaximal := x.2.2.1.isMaximal h𝔭_ne
    have hq2_ne : (q₂ x).1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver h𝔭_ne (q₂ x).2
    have hq2_max : (q₂ x).1.IsMaximal := (q₂ x).2.1.isMaximal hq2_ne
    have hlo : (q₂ x).1.LiesOver x.2.1 := (q₂ x).2.2
    rw [Ideal.relNorm_eq_pow_of_isMaximal (R := 𝓞 F) (q₂ x).1 x.2.1,
      (hq_inert x).2, pow_one]
  let G := ∀ x : Idx, Fin (k x.1.1 + 1)
  let Jfun : G → Ideal (𝓞 K) := fun g =>
    ∏ x : Idx, (q₁ x).1 ^ (g x : ℕ) * (q₂ x).1 ^ (k x.1.1 - (g x : ℕ))
  let L : Finset (Ideal (𝓞 K)) := Finset.univ.image Jfun
  have hL_ne : L.Nonempty := Finset.Nonempty.image Finset.univ_nonempty Jfun
  have hq1_ne_bot : ∀ x : Idx, (q₁ x).1 ≠ ⊥ := fun x => by
    have hp_prime : x.1.1.Prime := (hSQ x.1.1 x.1.2).1
    have hIp_ne : (Ideal.span {(x.1.1 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Int.natCast_ne_zero.mpr hp_prime.ne_zero
    exact Ideal.ne_bot_of_mem_primesOver
      (Ideal.ne_bot_of_mem_primesOver hIp_ne x.2.2) (q₁ x).2
  have hq2_ne_bot : ∀ x : Idx, (q₂ x).1 ≠ ⊥ := fun x => by
    have hp_prime : x.1.1.Prime := (hSQ x.1.1 x.1.2).1
    have hIp_ne : (Ideal.span {(x.1.1 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Int.natCast_ne_zero.mpr hp_prime.ne_zero
    exact Ideal.ne_bot_of_mem_primesOver
      (Ideal.ne_bot_of_mem_primesOver hIp_ne x.2.2) (q₂ x).2
  have hJ_ne_bot : ∀ g : G, Jfun g ≠ ⊥ := fun g => by
    change (∏ x : Idx, (q₁ x).1 ^ (g x : ℕ) * (q₂ x).1 ^ (k x.1.1 - (g x : ℕ))) ≠ 0
    rw [Finset.prod_ne_zero_iff]
    intro x _
    exact mul_ne_zero (pow_ne_zero _ (hq1_ne_bot x)) (pow_ne_zero _ (hq2_ne_bot x))
  have hL_ne_bot : ∀ J ∈ L, J ≠ ⊥ := by
    intro J hJ
    rcases Finset.mem_image.mp hJ with ⟨g, _, rfl⟩
    exact hJ_ne_bot g
  have hrelNorm_J : ∀ g : G, Ideal.relNorm (𝓞 F) (Jfun g) = ∏ x : Idx, x.2.1 ^ (k x.1.1) := by
    intro g
    simp only [Jfun, map_prod, map_mul, map_pow, hrelNorm_q1, hrelNorm_q2]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← pow_add]
    congr 1
    have hle : (g x : ℕ) ≤ k x.1.1 := Nat.le_of_lt_succ (g x).isLt
    omega
  have hL_rel : ∀ J₁ ∈ L, ∀ J₂ ∈ L, Ideal.relNorm (𝓞 F) J₁ = Ideal.relNorm (𝓞 F) J₂ := by
    intro J₁ hJ₁ J₂ hJ₂
    rcases Finset.mem_image.mp hJ₁ with ⟨g₁, _, rfl⟩
    rcases Finset.mem_image.mp hJ₂ with ⟨g₂, _, rfl⟩
    rw [hrelNorm_J g₁, hrelNorm_J g₂]
  have hidx_eq : ∀ {x y : Idx}, x.2.1 = y.2.1 → x = y := by
    intro x y hxy
    rcases x with ⟨⟨p, hp⟩, ⟨𝔭, h𝔭⟩⟩
    rcases y with ⟨⟨q, hq⟩, ⟨𝔮, h𝔮⟩⟩
    dsimp at hxy
    have hcomap : Ideal.span {(p : ℤ)} = Ideal.span {(q : ℤ)} := by
      have h1 : Ideal.comap (algebraMap ℤ (𝓞 F)) 𝔭 = Ideal.span {(p : ℤ)} :=
        (Ideal.liesOver_iff _ _).mp h𝔭.2 |>.symm
      have h2 : Ideal.comap (algebraMap ℤ (𝓞 F)) 𝔮 = Ideal.span {(q : ℤ)} :=
        (Ideal.liesOver_iff _ _).mp h𝔮.2 |>.symm
      rw [← h1, ← h2, hxy]
    have hpq : p = q := by
      have hnorm := congr_arg Ideal.absNorm hcomap
      simpa [Ideal.absNorm_span_natCast] using hnorm
    subst hpq
    have h𝔭𝔮 : (⟨𝔭, h𝔭⟩ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F)) = ⟨𝔮, h𝔮⟩ :=
      Subtype.ext hxy
    rw [h𝔭𝔮]
  have hq1_q1 : ∀ {x y : Idx}, (q₁ x).1 = (q₁ y).1 → x = y := by
    intro x y h
    apply hidx_eq
    have h1 : x.2.1 = Ideal.comap (algebraMap (𝓞 F) (𝓞 K)) (q₁ x).1 :=
      (Ideal.liesOver_iff _ _).mp (q₁ x).2.2
    have h2 : y.2.1 = Ideal.comap (algebraMap (𝓞 F) (𝓞 K)) (q₁ y).1 :=
      (Ideal.liesOver_iff _ _).mp (q₁ y).2.2
    rw [h1, h2, h]
  have hq1_q2 : ∀ x y : Idx, (q₁ x).1 ≠ (q₂ y).1 := by
    intro x y h
    have hxy : x = y := by
      apply hidx_eq
      have h1 : x.2.1 = Ideal.comap (algebraMap (𝓞 F) (𝓞 K)) (q₁ x).1 :=
        (Ideal.liesOver_iff _ _).mp (q₁ x).2.2
      have h2 : y.2.1 = Ideal.comap (algebraMap (𝓞 F) (𝓞 K)) (q₂ y).1 :=
        (Ideal.liesOver_iff _ _).mp (q₂ y).2.2
      rw [h1, h2, h]
    subst hxy
    exact hq_ne x (Subtype.ext h)
  have hJ_inj : Function.Injective Jfun := by
    intro g₁ g₂ heq
    ext x
    have hcount : ∀ g : G,
        (UniqueFactorizationMonoid.normalizedFactors (Jfun g)).count (q₁ x).1 = (g x : ℕ) := by
      intro g
      have hnorm_prod : ∀ s : Finset Idx, ∀ u : Idx → Ideal (𝓞 K),
          (∀ y ∈ s, u y ≠ ⊥) →
          UniqueFactorizationMonoid.normalizedFactors (∏ y ∈ s, u y) =
            ∑ y ∈ s, UniqueFactorizationMonoid.normalizedFactors (u y) := by
        intro s u hu
        induction s using Finset.induction_on with
        | empty =>
          rw [Finset.prod_empty, Finset.sum_empty]
          exact UniqueFactorizationMonoid.normalizedFactors_one
        | @insert a s has ih =>
          rw [Finset.prod_insert has, Finset.sum_insert has]
          have ha : u a ≠ 0 := hu a (Finset.mem_insert_self a s)
          have hs : ∏ y ∈ s, u y ≠ 0 := by
            rw [Finset.prod_ne_zero_iff]
            intro y hy
            exact hu y (Finset.mem_insert_of_mem hy)
          rw [UniqueFactorizationMonoid.normalizedFactors_mul ha hs, ih]
          intro y hy
          exact hu y (Finset.mem_insert_of_mem hy)
      have hfac := hnorm_prod Finset.univ
        (fun y => (q₁ y).1 ^ (g y : ℕ) * (q₂ y).1 ^ (k y.1.1 - (g y : ℕ)))
        (fun y _ => mul_ne_zero (pow_ne_zero _ (hq1_ne_bot y)) (pow_ne_zero _ (hq2_ne_bot y)))
      have hcount_sum : ∀ (s : Finset Idx) (m : Idx → Multiset (Ideal (𝓞 K))),
          Multiset.count (q₁ x).1 (∑ y ∈ s, m y) = ∑ y ∈ s, Multiset.count (q₁ x).1 (m y) := by
        intro s m
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          rw [Finset.sum_insert has, Finset.sum_insert has, Multiset.count_add, ih]
      change (UniqueFactorizationMonoid.normalizedFactors
        (∏ y : Idx, (q₁ y).1 ^ (g y : ℕ) * (q₂ y).1 ^ (k y.1.1 - (g y : ℕ)))).count (q₁ x).1 = _
      rw [hfac, hcount_sum]
      have hterm : ∀ y : Idx,
          (UniqueFactorizationMonoid.normalizedFactors
            ((q₁ y).1 ^ (g y : ℕ) * (q₂ y).1 ^ (k y.1.1 - (g y : ℕ)))).count (q₁ x).1 =
            if y = x then (g x : ℕ) else 0 := by
        intro y
        rw [UniqueFactorizationMonoid.normalizedFactors_mul
            (pow_ne_zero _ (hq1_ne_bot y)) (pow_ne_zero _ (hq2_ne_bot y)),
          Multiset.count_add,
          UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_pow]
        have hp1 : Prime (q₁ y).1 := Ideal.prime_of_isPrime (hq1_ne_bot y) (q₁ y).2.1
        have hp2 : Prime (q₂ y).1 := Ideal.prime_of_isPrime (hq2_ne_bot y) (q₂ y).2.1
        rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hp1.irreducible,
          UniqueFactorizationMonoid.normalizedFactors_irreducible hp2.irreducible,
          normalize_eq, normalize_eq]
        simp only [Multiset.count_nsmul, Multiset.count_singleton]
        have hne2 : (q₁ x).1 ≠ (q₂ y).1 := hq1_q2 x y
        rw [if_neg hne2, mul_zero, add_zero]
        by_cases hyx : y = x
        · subst hyx
          simp
        · have hne1 : (q₁ x).1 ≠ (q₁ y).1 := fun h => hyx (hq1_q1 h).symm
          rw [if_neg hne1, if_neg hyx]
          simp
      simp_rw [hterm]
      rw [Finset.sum_eq_single x (fun y _ hy => if_neg hy)
        (fun hx => absurd (Finset.mem_univ x) hx), if_pos rfl]
    have hc1 := hcount g₁
    have hc2 := hcount g₂
    rw [heq] at hc1
    omega
  obtain ⟨J₀, hJ₀_mem, B, hB_prop, hL_card⟩ := hH3 L hL_ne hL_ne_bot hL_rel
  have hJ₀_bot : J₀ ≠ ⊥ := hL_ne_bot J₀ hJ₀_mem
  have hrelNorm_J₀ : Ideal.relNorm (𝓞 F) J₀ = ∏ x : Idx, x.2.1 ^ (k x.1.1) := by
    rcases Finset.mem_image.mp hJ₀_mem with ⟨g₀, _, rfl⟩
    exact hrelNorm_J g₀
  have habsNorm_J₀ : Ideal.absNorm J₀ =
      ∏ p : {p // p ∈ S_Q},
        p.1 ^ (k p.1 * ∑ 𝔭 : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F), 𝔭.1.inertiaDeg ℤ) := by
    rw [← Ideal.absNorm_relNorm (R := 𝓞 F) (I := J₀), hrelNorm_J₀, map_prod]
    simp only [map_pow]
    have hx_norm : ∀ x : Idx, Ideal.absNorm x.2.1 = x.1.1 ^ (x.2.1.inertiaDeg ℤ) := by
      intro x
      have hp_prime : x.1.1.Prime := (hSQ x.1.1 x.1.2).1
      have hIp_ne : (Ideal.span {(x.1.1 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]
        exact Int.natCast_ne_zero.mpr hp_prime.ne_zero
      have hIp_max : (Ideal.span {(x.1.1 : ℤ)} : Ideal ℤ).IsMaximal :=
        ((Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp_prime.ne_zero)).mpr
          (Nat.prime_iff_prime_int.mp hp_prime)).isMaximal hIp_ne
      have h𝔭_ne : x.2.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hIp_ne x.2.2
      have h𝔭_max : x.2.1.IsMaximal := x.2.2.1.isMaximal h𝔭_ne
      have hlo : x.2.1.LiesOver (Ideal.span {(x.1.1 : ℤ)}) := x.2.2.2
      rw [← Ideal.absNorm_relNorm (R := ℤ) (I := x.2.1),
        Ideal.relNorm_eq_pow_of_isMaximal (R := ℤ) x.2.1 (Ideal.span {(x.1.1 : ℤ)}),
        map_pow, Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]
    simp_rw [hx_norm, ← pow_mul]
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun p _ => ?_
    dsimp only
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul, mul_comm]
  have hfsum_eq : ∀ p : {p // p ∈ S_Q},
      e p.1 * (∑ 𝔭 : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F), 𝔭.1.inertiaDeg ℤ) = d := by
    intro p
    have hp_prime : p.1.Prime := (hSQ p.1 p.2).1
    have hIp_prime : (Ideal.span {(p.1 : ℤ)} : Ideal ℤ).IsPrime :=
      (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp_prime.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp_prime)
    have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p.1 : ℤ)}) (𝓞 F)
    rw [hfin_Z_OF] at hsum
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun 𝔭 _ => ?_
    rw [(hP_hyp p.1 p.2 𝔭.1 𝔭.2).1]
  have habs_pos : 0 < Ideal.absNorm J₀ := by
    rw [habsNorm_J₀]
    refine Finset.prod_pos fun p _ => pow_pos (hSQ p.1 p.2).1.pos _
  have hL_card_eq : L.card = ∏ p : {p // p ∈ S_Q},
      (k p.1 + 1) ^ Fintype.card ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F)) := by
    rw [Finset.card_image_of_injective Finset.univ hJ_inj, Finset.card_univ,
      Fintype.card_pi, Fintype.prod_sigma]
    simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  have hprod_lb :
      ∏ p ∈ S_Q, ((k p : ℝ) + 1) ^ ((d : ℝ) / ((e p : ℝ) * (f p : ℝ))) ≤ (L.card : ℝ) := by
    rw [hL_card_eq, Nat.cast_prod, ← Finset.prod_coe_sort S_Q]
    refine Finset.prod_le_prod (fun p _ => by positivity) fun p _ => ?_
    have he_pos : (0 : ℝ) < e p.1 := by exact_mod_cast (hSQ p.1 p.2).2.1
    have hf_pos : (0 : ℝ) < f p.1 := by exact_mod_cast (hSQ p.1 p.2).2.2.1
    have hk_ge : (1 : ℝ) ≤ (k p.1 : ℝ) + 1 := by
      have : (0 : ℝ) ≤ k p.1 := Nat.cast_nonneg _
      linarith
    have hp_prime : p.1.Prime := (hSQ p.1 p.2).1
    have hIp_prime : (Ideal.span {(p.1 : ℤ)} : Ideal ℤ).IsPrime :=
      (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp_prime.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp_prime)
    have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p.1 : ℤ)}) (𝓞 F)
    rw [hfin_Z_OF] at hsum
    have hd_le_nat :
        d ≤ Fintype.card ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F)) * (e p.1 * f p.1) := by
      calc d = ∑ 𝔭 : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F),
              𝔭.1.ramificationIdx ℤ * 𝔭.1.inertiaDeg ℤ := hsum.symm
        _ ≤ ∑ _ : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F), e p.1 * f p.1 := by
          refine Finset.sum_le_sum fun 𝔭 _ => ?_
          rw [(hP_hyp p.1 p.2 𝔭.1 𝔭.2).1]
          exact Nat.mul_le_mul_left _ (hP_hyp p.1 p.2 𝔭.1 𝔭.2).2.1
        _ = Fintype.card ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F)) * (e p.1 * f p.1) := by
          simp [Finset.sum_const, smul_eq_mul]
    have hd_le_real : (d : ℝ) / ((e p.1 : ℝ) * (f p.1 : ℝ)) ≤
        (Fintype.card ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F)) : ℝ) := by
      rw [div_le_iff₀ (mul_pos he_pos hf_pos)]
      exact_mod_cast hd_le_nat
    calc ((k p.1 : ℝ) + 1) ^ ((d : ℝ) / ((e p.1 : ℝ) * (f p.1 : ℝ)))
        ≤ ((k p.1 : ℝ) + 1) ^
            (Fintype.card ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F)) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hk_ge hd_le_real
      _ = ((k p.1 + 1) ^ Fintype.card ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F)) : ℕ) := by
          rw [Real.rpow_natCast]
          push_cast
          rfl
  have hd_real_pos : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hcardW : Fintype.card (InfinitePlace K) = d := by
    have h1 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
    rw [IsTotallyComplex.nrRealPlaces_eq_zero K, zero_add] at h1
    have h2 : Module.finrank ℚ K = 2 * InfinitePlace.nrComplexPlaces K :=
      IsTotallyComplex.finrank K
    have h3 : Module.finrank ℚ K = d * 2 := by
      rw [← Algebra.IsQuadraticExtension.finrank_eq_two F K]
      exact (Module.finrank_mul_finrank ℚ F K).symm
    omega
  let eW : InfinitePlace K ≃ Fin d := Fintype.equivFinOfCardEq hcardW
  let φ : Fin d → (K →+* ℂ) := fun i => (eW.symm i).embedding
  have hprod_inf : ∀ x : K, ∏ i : Fin d, ‖φ i x‖ ^ 2 = |(Algebra.norm ℚ x : ℝ)| := by
    intro x
    have hterm : ∀ i : Fin d, ‖φ i x‖ ^ 2 = (eW.symm i) x ^ (eW.symm i).mult := by
      intro i
      rw [InfinitePlace.norm_embedding_eq, IsTotallyComplex.mult_eq]
    simp_rw [hterm]
    rw [Equiv.prod_comp eW.symm (fun w : InfinitePlace K => w x ^ w.mult)]
    have hinf := InfinitePlace.prod_eq_abs_norm x
    simpa [Rat.cast_abs] using hinf
  let embedFun : K → (Fin (2 * d) → ℝ) := fun x q =>
    let p := idxEquiv |>.symm q
    if p.2 = 0 then (φ p.1 x).re / √(d : ℝ) else (φ p.1 x).im / √(d : ℝ)
  let embed : K →+ EuclideanSpace ℝ (Fin (2 * d)) :=
    { toFun := fun x => (EuclideanSpace.equiv (Fin (2 * d)) ℝ).symm (embedFun x)
      map_zero' := by
        apply (EuclideanSpace.equiv (Fin (2 * d)) ℝ).injective
        ext q
        simp [embedFun]
      map_add' := fun x y => by
        apply (EuclideanSpace.equiv (Fin (2 * d)) ℝ).injective
        ext q
        simp only [map_add, ContinuousLinearEquiv.apply_symm_apply, Pi.add_apply, embedFun]
        split_ifs <;> simp [add_div] }
  have hsqrt_ne : √(d : ℝ) ≠ 0 := by positivity
  have hnorm_sq : ∀ x : K, ‖embed x‖ ^ 2 = (d : ℝ)⁻¹ * ∑ i : Fin d, ‖φ i x‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.real_norm_sq_eq]
    have hcomp : ∀ q : Fin (2 * d), (embed x) q = embedFun x q := fun q => rfl
    simp_rw [hcomp]
    rw [← Equiv.sum_comp (idxEquiv)]
    have hsplit : ∀ i : Fin d,
        (∑ j : Fin 2, (embedFun x (idxEquiv (i, j))) ^ 2) = ‖φ i x‖ ^ 2 / (d : ℝ) := by
      intro i
      rw [Fin.sum_univ_two]
      have h0 : embedFun x (idxEquiv (i, 0)) = (φ i x).re / √(d : ℝ) := by
        simp [embedFun, Equiv.symm_apply_apply]
      have h1 : embedFun x (idxEquiv (i, 1)) = (φ i x).im / √(d : ℝ) := by
        simp [embedFun, Equiv.symm_apply_apply]
      rw [h0, h1, div_pow, div_pow, ← add_div, Real.sq_sqrt hd_real_pos.le]
      have hz : ‖φ i x‖ ^ 2 = (φ i x).re ^ 2 + (φ i x).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [hz]
    simp_rw [Fintype.sum_prod_type, hsplit, ← Finset.sum_div, div_eq_inv_mul]
  let i₀ : Fin d := ⟨0, hd_pos⟩
  have hembed_inj : Function.Injective embed := by
    intro x y hxy
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin (2 * d)) => v (idxEquiv (i₀, 0))) hxy
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin (2 * d)) => v (idxEquiv (i₀, 1))) hxy
    have h0' : (φ i₀ x).re / √(d : ℝ) = (φ i₀ y).re / √(d : ℝ) := by
      simpa [embed, embedFun, Equiv.symm_apply_apply] using h0
    have h1' : (φ i₀ x).im / √(d : ℝ) = (φ i₀ y).im / √(d : ℝ) := by
      simpa [embed, embedFun, Equiv.symm_apply_apply] using h1
    have hre : (φ i₀ x).re = (φ i₀ y).re := by
      have h := congr_arg (· * √(d : ℝ)) h0'
      simpa [div_mul_cancel₀ _ hsqrt_ne] using h
    have him : (φ i₀ x).im = (φ i₀ y).im := by
      have h := congr_arg (· * √(d : ℝ)) h1'
      simpa [div_mul_cancel₀ _ hsqrt_ne] using h
    exact (φ i₀).injective (Complex.ext hre him)
  let Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d))) :=
    { carrier := {v | ∃ x : K,
        (∀ a ∈ J₀, ∃ b : 𝓞 K, algebraMap (𝓞 K) K b = x * algebraMap (𝓞 K) K a) ∧
        embed x = v}
      zero_mem' := ⟨0, fun a _ => ⟨0, by simp⟩, by simp⟩
      add_mem' := by
        rintro u v ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        refine ⟨x + y, fun a ha => ?_, map_add embed x y⟩
        rcases hx a ha with ⟨bx, hbx⟩
        rcases hy a ha with ⟨byy, hby⟩
        refine ⟨bx + byy, ?_⟩
        rw [map_add, hbx, hby, add_mul]
      smul_mem' := by
        rintro c v ⟨x, hx, rfl⟩
        refine ⟨(c : ℤ) • x, fun a ha => ?_, map_zsmul embed c x⟩
        rcases hx a ha with ⟨bx, hbx⟩
        refine ⟨c • bx, ?_⟩
        rw [zsmul_eq_mul, map_mul, map_intCast, hbx, zsmul_eq_mul, mul_assoc] }
  let πFun : EuclideanSpace ℝ (Fin (2 * d)) →+ ℝ² :=
    { toFun := fun v => (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![√(d : ℝ) * v (idxEquiv (i₀, 0)), √(d : ℝ) * v (idxEquiv (i₀, 1))]
      map_zero' := by
        apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
        ext j
        fin_cases j <;> simp
      map_add' := fun u v => by
        apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
        ext j
        fin_cases j <;> simp [mul_add] }
  let π : Λ →+ ℝ² := πFun.comp Λ.subtype.toAddMonoidHom
  have hπ_embed : ∀ (x : K) (hx : embed x ∈ Λ),
      π ⟨embed x, hx⟩ = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(φ i₀ x).re, (φ i₀ x).im] := by
    intro x hx
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    ext j
    fin_cases j
    · simp [π, πFun, embed, embedFun, Equiv.symm_apply_apply, mul_div_cancel₀ _ hsqrt_ne]
    · simp [π, πFun, embed, embedFun, Equiv.symm_apply_apply, mul_div_cancel₀ _ hsqrt_ne]
  have hπ_norm : ∀ (x : K) (hx : embed x ∈ Λ), ‖π ⟨embed x, hx⟩‖ = ‖φ i₀ x‖ := by
    intro x hx
    rw [hπ_embed x hx]
    have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![(φ i₀ x).re, (φ i₀ x).im]‖ ^ 2 =
        ‖φ i₀ x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have h0 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(φ i₀ x).re, (φ i₀ x).im]) 0 =
          (φ i₀ x).re := rfl
      have h1 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(φ i₀ x).re, (φ i₀ x).im]) 1 =
          (φ i₀ x).im := rfl
      rw [h0, h1, Complex.sq_norm, Complex.normSq_apply]
      ring
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(φ i₀ x).re, (φ i₀ x).im]),
      norm_nonneg (φ i₀ x)]
  have hπ_inj : Function.Injective π := by
    intro u v huv
    rcases u with ⟨u, x, hx, rfl⟩
    rcases v with ⟨v, y, hy, rfl⟩
    rw [hπ_embed x ⟨x, hx, rfl⟩, hπ_embed y ⟨y, hy, rfl⟩] at huv
    have hc := congr_arg (EuclideanSpace.equiv (Fin 2) ℝ) huv
    simp only [ContinuousLinearEquiv.apply_symm_apply] at hc
    have hre : (φ i₀ x).re = (φ i₀ y).re := congr_fun hc 0
    have him : (φ i₀ x).im = (φ i₀ y).im := congr_fun hc 1
    have hxy : x = y := (φ i₀).injective (Complex.ext hre him)
    exact Subtype.ext (congr_arg embed hxy)
  let ρ : ℝ := (Ideal.absNorm J₀ : ℝ) ^ (-(1 : ℝ) / (2 * (d : ℝ)))
  have habs_real_pos : (0 : ℝ) < Ideal.absNorm J₀ := by exact_mod_cast habs_pos
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos habs_real_pos _
  have hρ_lb : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖ := by
    intro v hv_ne
    rcases v with ⟨v, x, hxJ, rfl⟩
    have hx0 : x ≠ 0 := by
      intro h0
      apply hv_ne
      exact Subtype.ext (by simp [h0])
    have hlow : (Ideal.absNorm J₀ : ℝ)⁻¹ ≤ |(Algebra.norm ℚ x : ℝ)| :=
      inv_ideal_norm_lower K J₀ hJ₀_bot habs_pos hx0 hxJ
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin d => (d : ℝ)⁻¹) (fun i : Fin d => ‖φ i x‖ ^ 2)
      (fun _ _ => by positivity)
      (by simp [Finset.sum_const, mul_inv_cancel₀ hd_real_pos.ne'])
      (fun _ _ => by positivity)
    have hlhs : ∏ i : Fin d, (‖φ i x‖ ^ 2) ^ (d : ℝ)⁻¹ =
        |(Algebra.norm ℚ x : ℝ)| ^ (d : ℝ)⁻¹ := by
      rw [Real.finsetProd_rpow Finset.univ (fun i : Fin d => ‖φ i x‖ ^ 2)
        (fun _ _ => by positivity), hprod_inf x]
    have hrhs : ∑ i : Fin d, (d : ℝ)⁻¹ * ‖φ i x‖ ^ 2 = ‖embed x‖ ^ 2 := by
      rw [← Finset.mul_sum, hnorm_sq x]
    have hrpow : ((Ideal.absNorm J₀ : ℝ)⁻¹) ^ (d : ℝ)⁻¹ ≤ ‖embed x‖ ^ 2 := by
      calc ((Ideal.absNorm J₀ : ℝ)⁻¹) ^ (d : ℝ)⁻¹
          ≤ |(Algebra.norm ℚ x : ℝ)| ^ (d : ℝ)⁻¹ :=
            Real.rpow_le_rpow (by positivity) hlow (by positivity)
        _ = ∏ i : Fin d, (‖φ i x‖ ^ 2) ^ (d : ℝ)⁻¹ := hlhs.symm
        _ ≤ ∑ i : Fin d, (d : ℝ)⁻¹ * ‖φ i x‖ ^ 2 := hamgm
        _ = ‖embed x‖ ^ 2 := hrhs
    have hρsq : ρ ^ 2 = ((Ideal.absNorm J₀ : ℝ)⁻¹) ^ (d : ℝ)⁻¹ := by
      dsimp [ρ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul habs_real_pos.le, Real.inv_rpow habs_real_pos.le,
        ← Real.rpow_neg habs_real_pos.le]
      congr 1
      push_cast
      field_simp [hd_real_pos.ne']
    rw [← hρsq] at hrpow
    by_contra! hlt
    nlinarith [norm_nonneg (embed x), hρ_pos]
  have hρ_inv : ρ⁻¹ = ∏ p ∈ S_Q, (p : ℝ) ^ ((k p : ℝ) / (2 * (e p : ℝ))) := by
    dsimp [ρ]
    rw [neg_div, Real.rpow_neg habs_real_pos.le, inv_inv]
    rw [habsNorm_J₀, Nat.cast_prod]
    have hprod_rpow :
        (∏ p : {p // p ∈ S_Q},
          ((p.1 ^ (k p.1 * ∑ 𝔭 : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F),
            𝔭.1.inertiaDeg ℤ) : ℕ) : ℝ)) ^ (1 / (2 * (d : ℝ))) =
        ∏ p : {p // p ∈ S_Q},
          ((p.1 ^ (k p.1 * ∑ 𝔭 : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F),
            𝔭.1.inertiaDeg ℤ) : ℕ) : ℝ) ^ (1 / (2 * (d : ℝ))) :=
      (Real.finsetProd_rpow Finset.univ _ (fun _ _ => Nat.cast_nonneg _) _).symm
    rw [hprod_rpow, ← Finset.prod_coe_sort S_Q]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hp_pos : (0 : ℝ) < p.1 := by exact_mod_cast (hSQ p.1 p.2).1.pos
    have he_pos : (0 : ℝ) < e p.1 := by exact_mod_cast (hSQ p.1 p.2).2.1
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    congr 1
    push_cast
    have hfsum := congr_arg ((↑) : ℕ → ℝ) (hfsum_eq p)
    push_cast at hfsum
    rw [← hfsum]
    have hfsum_ne : (∑ 𝔭 : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F),
        (𝔭.1.inertiaDeg ℤ : ℝ)) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hfsum
      exact hd_real_pos.ne' hfsum.symm
    field_simp [he_pos.ne', hfsum_ne]
  let toΛ : {β // β ∈ B} → Λ := fun β =>
    ⟨embed β.1, β.1, (hB_prop β.1 β.2).1, rfl⟩
  let S : Finset Λ := B.attach.image toΛ
  have hS_card : S.card = B.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro a b hab
    exact Subtype.ext (hembed_inj (congr_arg Subtype.val hab))
  have hS_norm : ∀ v ∈ S, ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖ ≤ 1 := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨⟨β, hβB⟩, _, rfl⟩
    have hnorm_all : ∀ i : Fin d, ‖φ i β‖ = 1 :=
      fun i => cm_norm_one_embedding_norm F K (hB_prop β hβB).2 (φ i)
    have hsq : ‖embed β‖ ^ 2 = 1 := by
      rw [hnorm_sq β]
      simp [hnorm_all, Finset.sum_const, inv_mul_cancel₀ hd_real_pos.ne']
    by_contra! hlt
    nlinarith [norm_nonneg (embed β)]
  have hS_π : ∀ v ∈ S, ‖π v‖ = 1 := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨⟨β, hβB⟩, _, rfl⟩
    rw [hπ_norm β ⟨β, (hB_prop β hβB).1, rfl⟩]
    exact cm_norm_one_embedding_norm F K (hB_prop β hβB).2 (φ i₀)
  refine ⟨Λ, ρ, π, S, hρ_pos, hρ_lb, hπ_inj, hS_norm, hS_π, hρ_inv.le, ?_⟩
  rw [hS_card]
  exact hprod_lb.trans hL_card

end H4Proof
end SawinH4Sec

namespace SawinLattice2d
open Filter MeasureTheory NumberField
open scoped BigOperators EuclideanGeometry

lemma nontrivial_euclid_two_mul {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin (2 * d))) := by
  refine ⟨⟨0, WithLp.toLp 2 (fun _ => (1 : ℝ)), fun h => ?_⟩⟩
  have hi : (0 : ℝ) = 1 := congr_fun (congrArg WithLp.ofLp h) ⟨0, by omega⟩
  norm_num at hi

lemma vol_ball_two_mul {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin (2 * d)))
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) =
      r ^ (2 * d) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * d))) 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin (2 * d))) := nontrivial_euclid_two_mul hd
  rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume x r,
    Measure.addHaar_real_closedBall volume x hr, finrank_euclideanSpace_fin]

lemma vol_unit_ball_pos (d : ℕ) :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * d))) 1) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos
    (ne_of_gt (Metric.measure_ball_pos volume 0 zero_lt_one))
    (ne_of_lt measure_ball_lt_top)

lemma lattice_finset_card_le {d : ℕ} (hd : 1 ≤ d)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d)))}
    {ρ : ℝ} (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖)
    (w : EuclideanSpace ℝ (Fin (2 * d))) {r : ℝ} (hr : 0 < r)
    (T : Finset Λ)
    (hT : ∀ v ∈ T, (v : EuclideanSpace ℝ (Fin (2 * d))) ∈ Metric.ball w r) :
    (T.card : ℝ) ≤ (2 * r / ρ + 1) ^ (2 * d) := by
  let E := EuclideanSpace ℝ (Fin (2 * d))
  have hV1 : 0 < volume.real (Metric.ball (0 : E) 1) := vol_unit_ball_pos d
  have hdisj : (T : Set Λ).PairwiseDisjoint (fun v : Λ => Metric.ball (v : E) (ρ / 2)) := by
    intro v₁ _ v₂ _ hne
    dsimp [Function.onFun]
    apply Metric.ball_disjoint_ball
    have hnorm := hΛ (v₁ - v₂) (sub_ne_zero.2 hne)
    rw [dist_eq_norm]
    have hcoe : ((v₁ - v₂ : Λ) : E) = (v₁ : E) - (v₂ : E) := rfl
    linarith [hcoe ▸ hnorm]
  have hsub : (⋃ v ∈ T, Metric.ball (v : E) (ρ / 2)) ⊆ Metric.ball w (r + ρ / 2) := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    rcases hz with ⟨v, hvT, hzv⟩
    have hvw : dist (v : E) w < r := Metric.mem_ball.1 (hT v hvT)
    have hzv' : dist z (v : E) < ρ / 2 := Metric.mem_ball.1 hzv
    rw [Metric.mem_ball]
    linarith [dist_triangle z (v : E) w]
  have hmeas_union : volume.real (⋃ v ∈ T, Metric.ball (v : E) (ρ / 2)) =
      ∑ v ∈ T, volume.real (Metric.ball (v : E) (ρ / 2)) := by
    refine measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_ball) ?_
    intro _ _
    exact ne_of_lt measure_ball_lt_top
  have hmono : volume.real (⋃ v ∈ T, Metric.ball (v : E) (ρ / 2)) ≤
      volume.real (Metric.ball w (r + ρ / 2)) :=
    measureReal_mono hsub (ne_of_lt measure_ball_lt_top)
  rw [hmeas_union, vol_ball_two_mul hd w (by positivity)] at hmono
  have hsum_eq : (∑ v ∈ T, volume.real (Metric.ball (v : E) (ρ / 2))) =
      (T.card : ℝ) * ((ρ / 2) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) := by
    have hconst : ∀ v ∈ T, volume.real (Metric.ball (v : E) (ρ / 2)) =
        (ρ / 2) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1) :=
      fun v _ => vol_ball_two_mul hd (v : E) (by positivity)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq] at hmono
  have hpos_denom : 0 < (ρ / 2) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1) := by positivity
  have hbase : r + ρ / 2 = (2 * r / ρ + 1) * (ρ / 2) := by field_simp
  rw [hbase, mul_pow] at hmono
  exact le_of_mul_le_mul_right (by linarith) hpos_denom

lemma lattice_ball_finite {d : ℕ} (hd : 1 ≤ d)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d)))}
    {ρ : ℝ} (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖)
    (w : EuclideanSpace ℝ (Fin (2 * d))) {r : ℝ} (hr : 0 < r) :
    {v : Λ | (v : EuclideanSpace ℝ (Fin (2 * d))) ∈ Metric.ball w r}.Finite := by
  by_contra hinf
  have hinf' : {v : Λ | (v : EuclideanSpace ℝ (Fin (2 * d))) ∈ Metric.ball w r}.Infinite := hinf
  set B := (2 * r / ρ + 1) ^ (2 * d)
  obtain ⟨T, hTsub, hTcard⟩ := hinf'.exists_subset_card_eq (Nat.floor B + 1)
  have hle := lattice_finset_card_le hd hρ hΛ w hr T (fun v hv => hTsub hv)
  have hgt : B < (T.card : ℝ) := by
    rw [hTcard]
    push_cast
    exact Nat.lt_floor_add_one B
  linarith

lemma ordered_unit_le_two_unitDistNum (U : Finset (EuclideanSpace ℝ (Fin 2))) :
    (U.offDiag.filter (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      dist p.1 p.2 = 1)).card ≤ 2 * unitDistNum U := by
  classical
  let F_ord := U.offDiag.filter (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
    dist p.1 p.2 = 1)
  let F_sym := U.sym2.filter (fun q : Sym2 (EuclideanSpace ℝ (Fin 2)) => dist q.out.1 q.out.2 = 1)
  have hsub : F_ord ⊆ F_sym.biUnion
      (fun q => ({q.out, q.out.swap} : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))) := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hp_off, hp_dist⟩
    rcases Finset.mem_offDiag.1 hp_off with ⟨hp1, hp2, _⟩
    let q : Sym2 (EuclideanSpace ℝ (Fin 2)) := s(p.1, p.2)
    have hq_sym2 : q ∈ U.sym2 := by
      rw [Finset.mem_sym2_iff]
      intro a ha
      rcases Sym2.mem_iff.1 ha with rfl | rfl <;> assumption
    have hq_out_eq : s(q.out.1, q.out.2) = s(p.1, p.2) := Quot.out_eq q
    have hcases := Sym2.eq_iff.1 hq_out_eq
    have hq_dist : dist q.out.1 q.out.2 = 1 := by
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hp_dist
      · rw [h1, h2, dist_comm]; exact hp_dist
    refine Finset.mem_biUnion.2 ⟨q, Finset.mem_filter.2 ⟨hq_sym2, hq_dist⟩, ?_⟩
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hpq : p = q.out := Prod.ext h1.symm h2.symm
      rw [hpq]
      exact Finset.mem_insert_self _ _
    · have hpq : p = q.out.swap := Prod.ext h2.symm h1.symm
      rw [hpq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hcard1 : F_ord.card ≤ (F_sym.biUnion
      (fun q => ({q.out, q.out.swap} : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))))).card :=
    Finset.card_le_card hsub
  have hcard2 : (F_sym.biUnion
      (fun q => ({q.out, q.out.swap} : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))))).card ≤
      ∑ q ∈ F_sym, ({q.out, q.out.swap} : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))).card :=
    Finset.card_biUnion_le
  have hcard3 : ∑ q ∈ F_sym, ({q.out, q.out.swap} :
      Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))).card ≤ ∑ _q ∈ F_sym, 2 :=
    Finset.sum_le_sum fun _ _ => (Finset.card_insert_le _ _).trans (by simp)
  have hsym_eq : F_sym.card = unitDistNum U := rfl
  simp only [Finset.sum_const, smul_eq_mul] at hcard3
  rw [hsym_eq] at hcard3
  linarith

lemma exists_exp_gt_poly (M₀ : ℝ) (hM₀ : 0 < M₀) (p : ℕ) :
    ∃ K : ℕ, M₀ * ((K : ℝ) + 1) ^ p < (3 / 2 : ℝ) ^ K := by
  let s : ℝ := (3 / 2 : ℝ) ^ ((1 : ℝ) / ((p + 1 : ℕ) : ℝ))
  have hs_gt : 1 < s := Real.one_lt_rpow (by norm_num) (by positivity)
  have hs_pow : s ^ (p + 1) = (3 / 2 : ℝ) := by
    dsimp [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      one_div_mul_cancel (by positivity), Real.rpow_one]
  let δ : ℝ := s - 1
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let B : ℝ := max 1 (1 / δ)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBδ : 1 / δ ≤ B := le_max_right _ _
  have hBpos : 0 < B := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((M₀ * B ^ p) / δ)
  refine ⟨K, ?_⟩
  have hbern : 1 + (K : ℝ) * δ ≤ s ^ K := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ δ by linarith) K
    have h2 : (1 : ℝ) + δ = s := by dsimp [δ]; ring
    rw [h2] at h1
    linarith
  have hK1 : (K : ℝ) + 1 ≤ B * (1 + (K : ℝ) * δ) := by
    have hmul : (K : ℝ) ≤ B * ((K : ℝ) * δ) := by
      calc (K : ℝ) = (1 / δ) * ((K : ℝ) * δ) := by field_simp
        _ ≤ B * ((K : ℝ) * δ) := mul_le_mul_of_nonneg_right hBδ (by positivity)
    nlinarith
  have hK1_pow : ((K : ℝ) + 1) ^ p ≤ B ^ p * (1 + (K : ℝ) * δ) ^ p := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hK1 p
  have hlin : M₀ * B ^ p < 1 + (K : ℝ) * δ := by
    have := (div_lt_iff₀ hδ).1 hK
    linarith
  have hpos_pow : 0 < (1 + (K : ℝ) * δ) ^ p := by positivity
  calc M₀ * ((K : ℝ) + 1) ^ p
      ≤ M₀ * (B ^ p * (1 + (K : ℝ) * δ) ^ p) := mul_le_mul_of_nonneg_left hK1_pow hM₀.le
    _ = (M₀ * B ^ p) * (1 + (K : ℝ) * δ) ^ p := by ring
    _ < (1 + (K : ℝ) * δ) * (1 + (K : ℝ) * δ) ^ p := mul_lt_mul_of_pos_right hlin hpos_pow
    _ = (1 + (K : ℝ) * δ) ^ (p + 1) := by rw [pow_succ']
    _ ≤ (s ^ K) ^ (p + 1) := pow_le_pow_left₀ (by positivity) hbern (p + 1)
    _ = (s ^ (p + 1)) ^ K := by rw [← pow_mul, mul_comm, pow_mul]
    _ = (3 / 2 : ℝ) ^ K := by rw [hs_pow]

lemma exists_doubling_radius {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ} (hR : 1 < R) (hρ : 0 < ρ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d))))
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖) :
    ∃ m : ℕ,
      (((lattice_ball_finite hd hρ hΛ 0 (r := ((2 * (m + 1) + 1 : ℕ) : ℝ) * R) (by positivity)).toFinset.card : ℝ)) ≤
        (3 / 2 : ℝ) *
          (((lattice_ball_finite hd hρ hΛ 0 (r := ((2 * m + 1 : ℕ) : ℝ) * R) (by positivity)).toFinset.card : ℝ)) := by
  let f : ℕ → ℕ := fun m =>
    (lattice_ball_finite hd hρ hΛ 0 (r := ((2 * m + 1 : ℕ) : ℝ) * R) (by positivity)).toFinset.card
  by_contra hno
  push Not at hno
  have hf0 : 1 ≤ f 0 := by
    have h0mem : (0 : Λ) ∈ (lattice_ball_finite hd hρ hΛ 0
        (r := ((2 * 0 + 1 : ℕ) : ℝ) * R) (by positivity)).toFinset := by
      rw [Set.Finite.mem_toFinset]
      change (0 : EuclideanSpace ℝ (Fin (2 * d))) ∈ Metric.ball 0 (((2 * 0 + 1 : ℕ) : ℝ) * R)
      rw [Metric.mem_ball, dist_self]
      positivity
    exact Finset.card_pos.2 ⟨0, h0mem⟩
  have hgrow : ∀ K : ℕ, (3 / 2 : ℝ) ^ K ≤ (f K : ℝ) := by
    intro K
    induction K with
    | zero =>
      simp only [pow_zero]
      exact_mod_cast hf0
    | succ k ih =>
      have hk := hno k
      have hstep : (3 / 2 : ℝ) ^ (k + 1) = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ k := by rw [pow_succ']
      rw [hstep]
      have h1 : (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ k ≤ (3 / 2 : ℝ) * (f k : ℝ) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      exact h1.trans (le_of_lt hk)
  let C : ℝ := 4 * R / ρ + 1
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hpoly : ∀ K : ℕ, (f K : ℝ) ≤ C ^ (2 * d) * ((K : ℝ) + 1) ^ (2 * d) := by
    intro K
    have hle := lattice_finset_card_le hd hρ hΛ 0
      (r := ((2 * K + 1 : ℕ) : ℝ) * R) (by positivity)
      (lattice_ball_finite hd hρ hΛ 0 (r := ((2 * K + 1 : ℕ) : ℝ) * R) (by positivity)).toFinset
      (fun v hv => by simpa using hv)
    have hlin : 2 * (((2 * K + 1 : ℕ) : ℝ) * R) / ρ + 1 ≤ C * ((K : ℝ) + 1) := by
      have hdiff : C * ((K : ℝ) + 1) - (2 * (((2 * K + 1 : ℕ) : ℝ) * R) / ρ + 1) =
          2 * R / ρ + (K : ℝ) := by
        dsimp [C]; push_cast; ring
      have hnn : 0 ≤ 2 * R / ρ + (K : ℝ) := by positivity
      linarith
    calc (f K : ℝ)
        ≤ (2 * (((2 * K + 1 : ℕ) : ℝ) * R) / ρ + 1) ^ (2 * d) := hle
      _ ≤ (C * ((K : ℝ) + 1)) ^ (2 * d) := pow_le_pow_left₀ (by positivity) hlin (2 * d)
      _ = C ^ (2 * d) * ((K : ℝ) + 1) ^ (2 * d) := mul_pow _ _ _
  obtain ⟨K, hK⟩ := exists_exp_gt_poly (C ^ (2 * d)) (by positivity) (2 * d)
  linarith [hgrow K, hpoly K]

lemma sawin_lattice_half_factor
    {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 1 < R)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d))))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖)
    (π : Λ →+ EuclideanSpace ℝ (Fin 2)) (hπ : Function.Injective π)
    (S : Finset Λ)
    (hS_norm : ∀ v ∈ S, ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖ ≤ 1)
    (hS_proj : ∀ v ∈ S, ‖π v‖ = 1) :
    ∃ U : Finset (EuclideanSpace ℝ (Fin 2)),
      0 < U.card ∧ (U.card : ℝ) ≤ (2 * R / ρ + 1) ^ (2 * d) ∧
      ((1 : ℝ) - 1 / R) ^ (2 * d) * (S.card : ℝ) * (U.card : ℝ) ≤ 4 * (unitDistNum U : ℝ) := by
  classical
  let E := EuclideanSpace ℝ (Fin (2 * d))
  obtain ⟨m, hm⟩ := exists_doubling_radius hd hR hρ Λ hΛ
  let M : ℝ := ((2 * m + 2 : ℕ) : ℝ) * R
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hMR_sub : M - R = ((2 * m + 1 : ℕ) : ℝ) * R := by
    dsimp [M]; push_cast; ring
  have hMR_add : M + R = ((2 * (m + 1) + 1 : ℕ) : ℝ) * R := by
    dsimp [M]; push_cast; ring
  have hR1 : 0 < R - 1 := by linarith
  have hRpos : 0 < R := by linarith
  let F : Finset Λ :=
    (lattice_ball_finite hd hρ hΛ 0 (r := ((2 * (m + 1) + 1 : ℕ) : ℝ) * R) (by positivity)).toFinset
  let F_in : Finset Λ :=
    (lattice_ball_finite hd hρ hΛ 0 (r := ((2 * m + 1 : ℕ) : ℝ) * R) (by positivity)).toFinset
  have hFin_sub : F_in ⊆ F := by
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv ⊢
    change (v : E) ∈ Metric.ball 0 (((2 * m + 1 : ℕ) : ℝ) * R) at hv
    change (v : E) ∈ Metric.ball 0 (((2 * (m + 1) + 1 : ℕ) : ℝ) * R)
    rw [Metric.mem_ball] at hv ⊢
    have hlt : ((2 * m + 1 : ℕ) : ℝ) * R ≤ ((2 * (m + 1) + 1 : ℕ) : ℝ) * R := by
      push_cast; nlinarith
    linarith
  have hFin_pos : 0 < F_in.card := by
    refine Finset.card_pos.2 ⟨0, ?_⟩
    rw [Set.Finite.mem_toFinset]
    change (0 : E) ∈ Metric.ball 0 (((2 * m + 1 : ℕ) : ℝ) * R)
    rw [Metric.mem_ball, dist_self]
    positivity
  have hF_le : (F.card : ℝ) ≤ (3 / 2 : ℝ) * (F_in.card : ℝ) := hm
  let cntR : E → ℝ := fun y =>
    ∑ x ∈ F, (Metric.ball (x : E) R).indicator (fun _ => (1 : ℝ)) y
  let cntR1 : E → ℝ := fun y =>
    ∑ x ∈ F, (Metric.ball (x : E) (R - 1)).indicator (fun _ => (1 : ℝ)) y
  let c : ℝ := ((1 : ℝ) - 1 / R) ^ (2 * d)
  let h : E → ℝ := fun y => 2 * cntR1 y - c * cntR y
  have hvolM_lt : volume (Metric.ball (0 : E) M) ≠ ⊤ := ne_of_lt measure_ball_lt_top
  have hint_ind : ∀ (x : E) (r : ℝ),
      IntegrableOn ((Metric.ball x r).indicator (fun _ => (1 : ℝ))) (Metric.ball (0 : E) M) volume :=
    fun x r => (integrableOn_const (C := (1 : ℝ)) hvolM_lt (by simp)).indicator measurableSet_ball
  have hint_cntR : IntegrableOn cntR (Metric.ball (0 : E) M) volume :=
    integrable_finsetSum F (fun x _ => hint_ind (x : E) R)
  have hint_cntR1 : IntegrableOn cntR1 (Metric.ball (0 : E) M) volume :=
    integrable_finsetSum F (fun x _ => hint_ind (x : E) (R - 1))
  have hint_h : IntegrableOn h (Metric.ball (0 : E) M) volume :=
    (hint_cntR1.const_mul 2).sub (hint_cntR.const_mul c)
  have hI1 : (F_in.card : ℝ) * ((R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) ≤
      ∫ y in Metric.ball (0 : E) M, cntR1 y := by
    have hsum : ∫ y in Metric.ball (0 : E) M, cntR1 y =
        ∑ x ∈ F, volume.real (Metric.ball (0 : E) M ∩ Metric.ball (x : E) (R - 1)) := by
      dsimp [cntR1]
      rw [integral_finsetSum F (fun x _ => hint_ind (x : E) (R - 1))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [setIntegral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one]
    rw [hsum]
    have hsub_sum : ∑ x ∈ F_in, volume.real (Metric.ball (0 : E) M ∩ Metric.ball (x : E) (R - 1)) ≤
        ∑ x ∈ F, volume.real (Metric.ball (0 : E) M ∩ Metric.ball (x : E) (R - 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hFin_sub (fun _ _ _ => measureReal_nonneg)
    have hinner : ∑ x ∈ F_in, volume.real (Metric.ball (0 : E) M ∩ Metric.ball (x : E) (R - 1)) =
        (F_in.card : ℝ) * ((R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) := by
      have hterm : ∀ x ∈ F_in,
          volume.real (Metric.ball (0 : E) M ∩ Metric.ball (x : E) (R - 1)) =
            (R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1) := by
        intro x hx
        rw [Set.Finite.mem_toFinset] at hx
        change (x : E) ∈ Metric.ball 0 (((2 * m + 1 : ℕ) : ℝ) * R) at hx
        have hball_sub : Metric.ball (x : E) (R - 1) ⊆ Metric.ball (0 : E) M := by
          intro z hz
          rw [Metric.mem_ball] at hx hz ⊢
          have htri := dist_triangle z (x : E) 0
          linarith [hMR_sub]
        rw [Set.inter_eq_right.2 hball_sub]
        exact vol_ball_two_mul hd (x : E) hR1.le
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    linarith
  have hI2 : ∫ y in Metric.ball (0 : E) M, cntR y ≤
      (F.card : ℝ) * (R ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) := by
    have hsum : ∫ y in Metric.ball (0 : E) M, cntR y =
        ∑ x ∈ F, volume.real (Metric.ball (0 : E) M ∩ Metric.ball (x : E) R) := by
      dsimp [cntR]
      rw [integral_finsetSum F (fun x _ => hint_ind (x : E) R)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [setIntegral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one]
    rw [hsum]
    calc ∑ x ∈ F, volume.real (Metric.ball (0 : E) M ∩ Metric.ball (x : E) R)
        ≤ ∑ x ∈ F, volume.real (Metric.ball (x : E) R) :=
          Finset.sum_le_sum fun x _ =>
            measureReal_mono Set.inter_subset_right (ne_of_lt measure_ball_lt_top)
      _ = ∑ _x ∈ F, (R ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) :=
          Finset.sum_congr rfl fun x _ => vol_ball_two_mul hd (x : E) hRpos.le
      _ = (F.card : ℝ) * (R ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcR : c * R ^ (2 * d) = (R - 1) ^ (2 * d) := by
    dsimp [c]
    rw [← mul_pow]
    congr 1
    field_simp
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]
    have h1 : (0 : ℝ) ≤ 1 - 1 / R := by
      rw [sub_nonneg, div_le_one hRpos]
      exact hR.le
    exact pow_nonneg h1 _
  have hV1 : 0 < volume.real (Metric.ball (0 : E) 1) := vol_unit_ball_pos d
  have hIh_pos : 0 < ∫ y in Metric.ball (0 : E) M, h y := by
    have hlin : ∫ y in Metric.ball (0 : E) M, h y =
        2 * (∫ y in Metric.ball (0 : E) M, cntR1 y) -
          c * (∫ y in Metric.ball (0 : E) M, cntR y) := by
      dsimp [h]
      rw [integral_sub (hint_cntR1.const_mul 2) (hint_cntR.const_mul c),
        integral_const_mul, integral_const_mul]
    rw [hlin]
    have hterm2 : c * (∫ y in Metric.ball (0 : E) M, cntR y) ≤
        (F.card : ℝ) * ((R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) := by
      calc c * (∫ y in Metric.ball (0 : E) M, cntR y)
          ≤ c * ((F.card : ℝ) * (R ^ (2 * d) * volume.real (Metric.ball (0 : E) 1))) :=
            mul_le_mul_of_nonneg_left hI2 hc_nonneg
        _ = (F.card : ℝ) * ((c * R ^ (2 * d)) * volume.real (Metric.ball (0 : E) 1)) := by ring
        _ = (F.card : ℝ) * ((R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) := by rw [hcR]
    have hFin_posR : (0 : ℝ) < (F_in.card : ℝ) := Nat.cast_pos.2 hFin_pos
    have hscale_pos : 0 < (R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1) := by positivity
    nlinarith
  have hex_y : ∃ y ∈ Metric.ball (0 : E) M, 0 < h y := by
    by_contra hno
    push Not at hno
    have hle0 : ∫ y in Metric.ball (0 : E) M, h y ≤ 0 :=
      setIntegral_nonpos measurableSet_ball hno
    linarith
  obtain ⟨y, hyM, hy_pos⟩ := hex_y
  let A : Finset Λ := (lattice_ball_finite hd hρ hΛ y hRpos).toFinset
  let A_in : Finset Λ := (lattice_ball_finite hd hρ hΛ y hR1).toFinset
  have hA_sub_F : A ⊆ F := by
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv ⊢
    change (v : E) ∈ Metric.ball y R at hv
    change (v : E) ∈ Metric.ball 0 (((2 * (m + 1) + 1 : ℕ) : ℝ) * R)
    rw [Metric.mem_ball] at hv hyM ⊢
    have htri := dist_triangle (v : E) y 0
    linarith [hMR_add]
  have hAin_sub_A : A_in ⊆ A := by
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv ⊢
    change (v : E) ∈ Metric.ball y (R - 1) at hv
    change (v : E) ∈ Metric.ball y R
    rw [Metric.mem_ball] at hv ⊢
    linarith
  have hcntR_eq : cntR y = (A.card : ℝ) := by
    dsimp [cntR]
    have hind : ∀ x ∈ F, (Metric.ball (x : E) R).indicator (fun _ => (1 : ℝ)) y =
        if x ∈ A then (1 : ℝ) else 0 := by
      intro x _
      by_cases hxA : x ∈ A
      · have hxy : y ∈ Metric.ball (x : E) R := by
          rw [Set.Finite.mem_toFinset] at hxA
          change (x : E) ∈ Metric.ball y R at hxA
          rw [Metric.mem_ball] at hxA ⊢
          rwa [dist_comm]
        simp [hxA, hxy]
      · have hxy : y ∉ Metric.ball (x : E) R := by
          intro hmem
          apply hxA
          rw [Set.Finite.mem_toFinset]
          change (x : E) ∈ Metric.ball y R
          rw [Metric.mem_ball] at hmem ⊢
          rwa [dist_comm]
        simp [hxA, hxy]
    rw [Finset.sum_congr rfl hind, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hA_sub_F]
    simp
  have hcntR1_eq : cntR1 y = (A_in.card : ℝ) := by
    dsimp [cntR1]
    have hind : ∀ x ∈ F, (Metric.ball (x : E) (R - 1)).indicator (fun _ => (1 : ℝ)) y =
        if x ∈ A_in then (1 : ℝ) else 0 := by
      intro x _
      by_cases hxA : x ∈ A_in
      · have hxy : y ∈ Metric.ball (x : E) (R - 1) := by
          rw [Set.Finite.mem_toFinset] at hxA
          change (x : E) ∈ Metric.ball y (R - 1) at hxA
          rw [Metric.mem_ball] at hxA ⊢
          rwa [dist_comm]
        simp [hxA, hxy]
      · have hxy : y ∉ Metric.ball (x : E) (R - 1) := by
          intro hmem
          apply hxA
          rw [Set.Finite.mem_toFinset]
          change (x : E) ∈ Metric.ball y (R - 1)
          rw [Metric.mem_ball] at hmem ⊢
          rwa [dist_comm]
        simp [hxA, hxy]
    rw [Finset.sum_congr rfl hind, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hAin_sub_A.trans hA_sub_F)]
    simp
  have hy_ratio : c * (A.card : ℝ) < 2 * (A_in.card : ℝ) := by
    dsimp [h] at hy_pos
    rw [hcntR_eq, hcntR1_eq] at hy_pos
    linarith
  have hAin_pos : 0 < A_in.card := by
    have h2 : (0 : ℝ) < 2 * (A_in.card : ℝ) :=
      lt_of_le_of_lt (mul_nonneg hc_nonneg (Nat.cast_nonneg _)) hy_ratio
    exact Nat.cast_pos.1 (show (0 : ℝ) < (A_in.card : ℝ) by linarith)
  have hA_pos : 0 < A.card := lt_of_lt_of_le hAin_pos (Finset.card_le_card hAin_sub_A)
  let U : Finset (EuclideanSpace ℝ (Fin 2)) := A.image π
  have hU_card : U.card = A.card := Finset.card_image_of_injective A hπ
  have hU_le : (U.card : ℝ) ≤ (2 * R / ρ + 1) ^ (2 * d) := by
    rw [hU_card]
    exact lattice_finset_card_le hd hρ hΛ y hRpos A (fun v hv => by simpa [A] using hv)
  have hpairs : A_in.card * S.card ≤
      (U.offDiag.filter (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        dist p.1 p.2 = 1)).card := by
    let φ : Λ × Λ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      fun vs => (π vs.1, π (vs.1 + vs.2))
    have hinj : Set.InjOn φ (↑(A_in ×ˢ S) : Set (Λ × Λ)) := by
      intro p₁ _ p₂ _ hEq
      have h1 : π p₁.1 = π p₂.1 := congrArg Prod.fst hEq
      have h2 : π (p₁.1 + p₁.2) = π (p₂.1 + p₂.2) := congrArg Prod.snd hEq
      have hv : p₁.1 = p₂.1 := hπ h1
      have hvs : p₁.1 + p₁.2 = p₂.1 + p₂.2 := hπ h2
      have hs : p₁.2 = p₂.2 := add_left_cancel (hv ▸ hvs)
      exact Prod.ext hv hs
    have hmaps : ∀ vs ∈ A_in ×ˢ S,
        φ vs ∈ U.offDiag.filter (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
          dist p.1 p.2 = 1) := by
      intro vs hvs
      rcases Finset.mem_product.1 hvs with ⟨hv_in, hsS⟩
      have hvA : vs.1 ∈ A := hAin_sub_A hv_in
      have hv_sum : vs.1 + vs.2 ∈ A := by
        rw [Set.Finite.mem_toFinset] at hv_in ⊢
        change (vs.1 : E) ∈ Metric.ball y (R - 1) at hv_in
        change ((vs.1 + vs.2 : Λ) : E) ∈ Metric.ball y R
        rw [Metric.mem_ball, dist_eq_norm] at hv_in ⊢
        have hcoe : ((vs.1 + vs.2 : Λ) : E) - y = ((vs.1 : E) - y) + (vs.2 : E) := by
          change ((vs.1 : E) + (vs.2 : E)) - y = ((vs.1 : E) - y) + (vs.2 : E)
          abel
        rw [hcoe]
        have htri := norm_add_le ((vs.1 : E) - y) (vs.2 : E)
        linarith [hS_norm vs.2 hsS]
      have hdist : dist (π vs.1) (π (vs.1 + vs.2)) = 1 := by
        rw [dist_eq_norm, map_add, sub_add_cancel_left, norm_neg]
        exact hS_proj vs.2 hsS
      have hne : π vs.1 ≠ π (vs.1 + vs.2) := by
        intro heq
        rw [heq, dist_self] at hdist
        norm_num at hdist
      exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2
        ⟨Finset.mem_image_of_mem π hvA, Finset.mem_image_of_mem π hv_sum, hne⟩, hdist⟩
    have hcard_prod : (A_in ×ˢ S).card = A_in.card * S.card := Finset.card_product A_in S
    rw [← hcard_prod, ← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card fun p hp => ?_
    obtain ⟨vs, hvs, rfl⟩ := Finset.mem_image.1 hp
    exact hmaps vs hvs
  have hreal_le : (A_in.card : ℝ) * (S.card : ℝ) ≤ 2 * (unitDistNum U : ℝ) := by
    exact_mod_cast hpairs.trans (ordered_unit_le_two_unitDistNum U)
  refine ⟨U, hU_card ▸ hA_pos, hU_le, ?_⟩
  rw [hU_card]
  have hmul : (c * (A.card : ℝ)) * (S.card : ℝ) ≤ (2 * (A_in.card : ℝ)) * (S.card : ℝ) :=
    mul_le_mul_of_nonneg_right hy_ratio.le (Nat.cast_nonneg _)
  dsimp [c] at hmul
  linarith

lemma exp_algebra_two_d {R lam P2 : ℝ} {d : ℕ} (hlam : 1 < lam) (hR : 1 < R)
    (hP2 : 0 < P2) :
    ((1 - 1 / R) * Real.sqrt (2 * Real.pi / Real.exp 1) * P2 /
      (lam ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log lam))) ^ (2 * d) / (8 * lam ^ 2) =
    ((1 - 1 / R) ^ (2 * d) * (P2 ^ (2 * d))) /
      (2 ^ d * (8 * lam ^ 2 * (Real.sqrt lam * Real.log lam * (Real.exp 1 / (4 * Real.pi))) ^ d)) := by
  have hlog : 0 < Real.log lam := Real.log_pos hlam
  have hlam0 : 0 < lam := by linarith
  have hsqrt_lam : (lam ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt lam := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0.le, Real.sqrt_eq_rpow]
    norm_num
  have hsqrt_log : (Real.sqrt (Real.log lam)) ^ 2 = Real.log lam := Real.sq_sqrt hlog.le
  have hsqrt_pi : (Real.sqrt (2 * Real.pi / Real.exp 1)) ^ 2 = 2 * Real.pi / Real.exp 1 :=
    Real.sq_sqrt (by positivity)
  have hsq : ((1 - 1 / R) * Real.sqrt (2 * Real.pi / Real.exp 1) * P2 /
      (lam ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log lam))) ^ 2 =
      ((1 - 1 / R) ^ 2 * (P2 ^ 2)) /
        (2 * (Real.sqrt lam * Real.log lam * (Real.exp 1 / (4 * Real.pi)))) := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, hsqrt_pi, hsqrt_lam, hsqrt_log]
    field_simp
    ring
  set C : ℝ := Real.sqrt lam * Real.log lam * (Real.exp 1 / (4 * Real.pi))
  have h1 : ((1 - 1 / R) * Real.sqrt (2 * Real.pi / Real.exp 1) * P2 /
      (lam ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log lam))) ^ (2 * d) =
      ((1 - 1 / R) ^ (2 * d) * P2 ^ (2 * d)) / (2 ^ d * C ^ d) := by
    calc ((1 - 1 / R) * Real.sqrt (2 * Real.pi / Real.exp 1) * P2 /
        (lam ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log lam))) ^ (2 * d)
        = (((1 - 1 / R) * Real.sqrt (2 * Real.pi / Real.exp 1) * P2 /
            (lam ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log lam))) ^ 2) ^ d := pow_mul _ 2 d
      _ = (((1 - 1 / R) ^ 2 * P2 ^ 2) / (2 * C)) ^ d := by rw [hsq]
      _ = ((1 - 1 / R) ^ 2 * P2 ^ 2) ^ d / (2 * C) ^ d := div_pow _ _ d
      _ = (((1 - 1 / R) ^ 2) ^ d * (P2 ^ 2) ^ d) / (2 ^ d * C ^ d) := by rw [mul_pow, mul_pow]
      _ = ((1 - 1 / R) ^ (2 * d) * P2 ^ (2 * d)) / (2 ^ d * C ^ d) := by rw [← pow_mul, ← pow_mul]
  rw [h1, div_div, mul_assoc (2 ^ d) (C ^ d) (8 * lam ^ 2), mul_comm (C ^ d) (8 * lam ^ 2)]

end SawinLattice2d

namespace SawinErdos92Glue

open Finset Filter NumberField Real
open scoped EuclideanGeometry Topology nonZeroDivisors

lemma unitDistNum_erase_le (P : Finset (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    unitDistNum P ≤ unitDistNum (P.erase x) + ((P.erase x).filter fun y => dist x y = 1).card := by
  classical
  let edges (F : Finset (EuclideanSpace ℝ (Fin 2))) := F.sym2.filter fun z => dist z.out.1 z.out.2 = 1
  let nbrs := (P.erase x).filter fun y => dist x y = 1
  let inc := nbrs.image fun y => s(x, y)
  have hcov : edges P ⊆ edges (P.erase x) ∪ inc := by
    intro z hz
    obtain ⟨hzP, hdist⟩ := Finset.mem_filter.mp hz
    let a := z.out.1
    let b := z.out.2
    have hrep : s(a, b) = z := Quot.out_eq z
    have hab : a ∈ P ∧ b ∈ P := Finset.mk_mem_sym2_iff.mp (hrep ▸ hzP)
    change dist a b = 1 at hdist
    have hne : a ≠ b := fun h => by simpa [h] using hdist
    by_cases ha : a = x
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha ▸ hne.symm, hab.2⟩, ha ▸ hdist⟩, ha ▸ hrep⟩)
    by_cases hb : b = x
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha, hab.1⟩, ?_⟩, ?_⟩)
      · simpa only [← hb, dist_comm b a] using hdist
      · rw [← hb, Sym2.eq_swap, hrep]
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hrep ▸ Finset.mk_mem_sym2_iff.mpr
          ⟨Finset.mem_erase.mpr ⟨ha, hab.1⟩, Finset.mem_erase.mpr ⟨hb, hab.2⟩⟩, hdist⟩)
  calc unitDistNum P = (edges P).card := rfl
    _ ≤ (edges (P.erase x) ∪ inc).card := Finset.card_le_card hcov
    _ ≤ (edges (P.erase x)).card + inc.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left Finset.card_image_le _

lemma exists_low_unit_deg {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : P.Nonempty) :
    ∃ x ∈ P, ((P.erase x).filter fun y => dist x y = 1).card ≤ Erdos92.f P.card := by
  classical
  by_contra! h
  have hprop : Erdos92.hasMinEquidistantProperty (Erdos92.f P.card + 1) P := by
    refine ⟨hP, fun x hx => (Nat.succ_le_of_lt (h x hx)).trans ?_⟩
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt (h x hx))
    obtain ⟨hyE, hyD⟩ := Finset.mem_filter.mp hy
    unfold Erdos92.maxEquidistantPointsAt
    refine le_csSup ⟨P.card, ?_⟩ (Finset.mem_image.mpr ⟨1, Finset.mem_image.mpr ⟨y, hyE, hyD⟩, rfl⟩)
    intro k hk
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hk
    exact (Finset.card_filter_le _ _).trans Finset.card_erase_le
  have hf : Erdos92.f P.card + 1 ≤ Erdos92.f P.card :=
    le_csSup (Erdos92.possible_f_values_BddAbove P.card) ⟨P, rfl, hprop⟩
  omega

lemma sharp_peeling_bound (P : Finset (EuclideanSpace ℝ (Fin 2))) (D : ℝ)
    (hD : ∀ m ≤ P.card, (Erdos92.f m : ℝ) ≤ D) :
    (unitDistNum P : ℝ) ≤ (P.card : ℝ) * D := by
  classical
  revert hD
  refine Finset.strongInductionOn P ?_
  intro P ih hD
  by_cases hp : P.Nonempty
  · obtain ⟨x, hx, hdeg⟩ := exists_low_unit_deg hp
    have hstep := ih (P.erase x) (Finset.erase_ssubset hx)
      (fun m hm => hD m (hm.trans Finset.card_erase_le))
    have hbd : (((P.erase x).filter fun y => dist x y = 1).card : ℝ) ≤ D :=
      (show (((P.erase x).filter fun y => dist x y = 1).card : ℝ) ≤ (Erdos92.f P.card : ℝ) by
        exact_mod_cast hdeg).trans (hD P.card le_rfl)
    have hcnt : (unitDistNum P : ℝ) ≤
        (unitDistNum (P.erase x) : ℝ) + (((P.erase x).filter fun y => dist x y = 1).card : ℝ) := by
      exact_mod_cast unitDistNum_erase_le P x
    have hcard : ((P.erase x).card : ℝ) + 1 = (P.card : ℝ) := by
      rw [Finset.card_erase_of_mem hx]
      exact_mod_cast Nat.sub_add_cancel (Finset.card_pos.mpr hp)
    calc (unitDistNum P : ℝ)
        ≤ ((P.erase x).card : ℝ) * D + D := by linarith
      _ = (((P.erase x).card : ℝ) + 1) * D := by ring
      _ = (P.card : ℝ) * D := by rw [hcard]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hp]
    simp [unitDistNum]

lemma f_le_card (n : ℕ) : Erdos92.f n ≤ n := by
  unfold Erdos92.f
  refine csSup_le' fun m hm => ?_
  rcases hm with ⟨P, hcard, ⟨x, hx⟩, hall⟩
  refine (hall x hx).trans ?_
  unfold Erdos92.maxEquidistantPointsAt
  refine csSup_le' fun m hm => ?_
  rw [Finset.mem_coe, Finset.mem_image] at hm
  obtain ⟨d, _, rfl⟩ := hm
  exact (Finset.card_filter_le _ _).trans (Finset.card_erase_le.trans_eq hcard)

set_option maxRecDepth 8000 in
lemma sawin_parameters_surplus
    (htower :
      let S : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,47,71,79,97,101,107,109,139,151,163,167,179}
      let e (p : ℕ) : ℕ := if p ≤ 29 then 2 else 1
      ∀ N : ℕ, ∃ (F K : Type) (_ : Field F) (_ : CharZero F) (_ : NumberField F)
          (_ : IsTotallyReal F) (_ : Field K) (_ : CharZero K) (_ : NumberField K)
          (_ : IsTotallyComplex K) (_ : Algebra F K) (_ : Algebra.IsQuadraticExtension F K),
        N ≤ Module.finrank ℚ F ∧
        |(NumberField.discr K : ℝ)| / |(NumberField.discr F : ℝ)| ≤
          (Real.sqrt 26165522663340060) ^ (Module.finrank ℚ F) ∧
        ∀ p ∈ S, ∀ 𝔭 ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
          𝔭.ramificationIdx ℤ = e p ∧ 𝔭.inertiaDeg ℤ ≤ 2 ∧ Nat.card (𝔭.primesOver (𝓞 K)) = 2) :
    ∃ (S_Q : Finset ℕ) (e f k : ℕ → ℕ) (lam R : ℝ),
      1 < lam ∧ 1 < R ∧
      (∀ p ∈ S_Q, p.Prime ∧ 1 ≤ e p ∧ 1 ≤ f p ∧ 1 ≤ k p) ∧
      lam ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log lam) <
        (1 - 1 / R) * Real.sqrt (2 * Real.pi / Real.exp 1) *
          (∏ p ∈ S_Q, ((k p : ℝ) + 1) ^ ((1 : ℝ) / (2 * (e p : ℝ) * (f p : ℝ)))) ∧
      ∀ N : ℕ, ∃ (F K : Type) (_ : Field F) (_ : CharZero F) (_ : NumberField F)
        (_ : IsTotallyReal F) (_ : Field K) (_ : CharZero K) (_ : NumberField K)
        (_ : IsTotallyComplex K) (_ : Algebra F K) (_ : Algebra.IsQuadraticExtension F K),
        N ≤ Module.finrank ℚ F ∧
        |(NumberField.discr K : ℝ)| / |(NumberField.discr F : ℝ)| ≤ lam ^ (Module.finrank ℚ F) ∧
        ∀ p ∈ S_Q, ∀ 𝔭 ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
          𝔭.ramificationIdx ℤ = e p ∧ 𝔭.inertiaDeg ℤ ≤ f p ∧ Nat.card (𝔭.primesOver (𝓞 K)) = 2 := by
  let S : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,47,71,79,97,101,107,109,139,151,163,167,179}
  let e (p : ℕ) : ℕ := if p ≤ 29 then 2 else 1
  let j (p : ℕ) : ℕ := if p ≤ 29 then 1 else 2
  let k : ℕ → ℕ := fun p => if p = 2 then 50 else if p = 3 then 31 else if p = 5 then 21 else if p = 7 then 17 else if p = 11 then 14 else if p = 13 then 13 else if p = 17 then 12 else if p = 19 then 11 else if p = 23 then 10 else if p = 29 then 10 else if p = 47 then 8 else if p = 71 then 7 else if p = 79 then 7 else if p = 97 then 7 else if p = 101 then 7 else if p = 107 then 7 else if p = 109 then 7 else 6
  have hS : ∀ p ∈ S, p.Prime ∧ 1 ≤ e p ∧ 1 ≤ (2:ℕ) ∧ 1 ≤ k p := by decide +kernel
  refine ⟨S, e, fun _ => 2, k, Real.sqrt 26165522663340060, 72, ?_, by norm_num, hS, ?_, htower⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  let B := ∏ p ∈ S, ((k p : ℝ) + 1) ^ ((1 : ℝ) / (2 * (e p : ℝ) * 2))
  have hb (p : ℕ) : ((1 : ℝ) / (2 * (e p : ℝ) * 2)) * 8 = (j p : ℝ) := by
    by_cases hp : p ≤ 29 <;> norm_num [e, j, hp]
  have hVB : (∏ p ∈ S, (k p + 1) ^ (j p)) = 4028003754363836120804840523694080 := by decide +kernel
  have hB : B ^ 8 = (4028003754363836120804840523694080 : ℝ) := by
    calc B ^ 8 = ∏ p ∈ S, ((k p : ℝ) + 1) ^ (j p) := by
          dsimp only [B]
          rw [← Finset.prod_pow]
          apply Finset.prod_congr rfl
          intro p _
          rw [← Real.rpow_mul_natCast (by positivity), show ((8 : ℕ) : ℝ) = 8 by norm_num,
            hb, Real.rpow_natCast]
      _ = _ := by exact_mod_cast hVB
  have hB0 : 0 ≤ B := Finset.prod_nonneg fun p _ => Real.rpow_nonneg (by positivity) _
  have hBr : (4028003754363836120804840523694080 : ℝ) ^ (8 : ℝ)⁻¹ = B := by
    rw [← hB]; exact Real.pow_rpow_inv_natCast hB0 (n := 8) (by decide)
  have hrhs := Sawin90.rhs
  rw [hBr] at hrhs
  let D : ℝ := 26165522663340060
  have hDpos : 0 < D := by norm_num [D]
  have hlogpos : 0 < Real.log (Real.sqrt D) :=
    Real.log_pos ((Real.lt_sqrt (by norm_num)).2 (by norm_num [D]))
  have hdenpos : 0 < (Real.sqrt D) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (Real.sqrt D)) :=
    mul_pos (Real.rpow_pos_of_pos (Real.sqrt_pos.2 hDpos) _) (Real.sqrt_pos.2 hlogpos)
  have hgt1 : 1 < (1 - 1 / 72) * Real.sqrt (2 * Real.pi / Real.exp 1) * B /
      ((Real.sqrt D) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (Real.sqrt D))) :=
    lt_trans (by norm_num : (1 : ℝ) < 48.53) hrhs
  exact (one_lt_div hdenpos).mp hgt1

lemma sawin_pigeonhole_from_louboutin
    (hnorm_idx : ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F]
      [Field K] [NumberField K] [IsTotallyComplex K]
      [Algebra F K] [Algebra.IsQuadraticExtension F K]
      (T : ClassGroup (𝓞 K) →* ClassGroup (𝓞 F)),
      (∀ I : (Ideal (𝓞 K))⁰, ∃ J : (Ideal (𝓞 F))⁰,
        J.val = Ideal.relNorm (𝓞 F) I.val ∧ T (ClassGroup.mk0 I) = ClassGroup.mk0 J) →
      T.range.index ≤ 2)
    (hloub : ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
      let F := maximalRealSubfield K
      let d := Module.finrank ℚ F
      dedekindZeta_residue K ≤ dedekindZeta_residue F *
        (2 * (Real.exp 1 * Real.log (|(NumberField.discr K : ℝ)| / |(NumberField.discr F : ℝ)|) /
          (2 * (d : ℝ))) ^ d))
    (F K : Type) [Field F] [CharZero F] [NumberField F] [IsTotallyReal F]
    [Field K] [CharZero K] [NumberField K] [IsTotallyComplex K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] (lam : ℝ)
    (hlam : 1 < lam)
    (hdisc : |(NumberField.discr K : ℝ)| / |(NumberField.discr F : ℝ)| ≤ lam ^ (Module.finrank ℚ F))
    (L : Finset (Ideal (𝓞 K))) (hLne : L.Nonempty) (hLnz : ∀ J ∈ L, J ≠ ⊥)
    (hLsame : ∀ J₁ ∈ L, ∀ J₂ ∈ L, Ideal.relNorm (𝓞 F) J₁ = Ideal.relNorm (𝓞 F) J₂) :
    ∃ J₀ ∈ L, ∃ B : Finset K,
      (∀ β ∈ B, (∀ a ∈ J₀, ∃ b : 𝓞 K, algebraMap (𝓞 K) K b = β * algebraMap (𝓞 K) K a) ∧
        Algebra.norm F β = 1) ∧
      (L.card : ℝ) ≤ (B.card : ℝ) *
        (2 ^ (Module.finrank ℚ F) *
          (8 * lam ^ 2 * (Real.sqrt lam * Real.log lam * (Real.exp 1 / (4 * Real.pi))) ^
            (Module.finrank ℚ F))) := by
  obtain ⟨T, spec, build⟩ := sawin_h3_r1_h1 F K
  obtain ⟨J₀, hJ₀, B, hB_ok, hB_bd⟩ := build L hLne hLnz hLsame
  refine ⟨J₀, hJ₀, B, hB_ok, ?_⟩
  have hidx := hnorm_idx F K T spec
  have hdoubled := hB_bd.trans (Nat.mul_le_mul_left _ hidx)
  have hnbound : L.card * classNumber F ≤ B.card * 2 ^ (Module.finrank ℚ F) * classNumber K := by
    rw [Nat.mul_assoc, Nat.mul_comm _ 2] at hdoubled
    omega
  have hrb : (L.card : ℝ) * (classNumber F : ℝ) ≤
      (B.card : ℝ) * 2 ^ (Module.finrank ℚ F) * (classNumber K : ℝ) := by exact_mod_cast hnbound
  have hclass_bd : (classNumber K : ℝ) ≤ (classNumber F : ℝ) *
      (8 * lam ^ 2 * (Real.sqrt lam * Real.log lam * (Real.exp 1 / (4 * Real.pi))) ^
        (Module.finrank ℚ F)) := by
    let : IsCMField K := IsCMField.ofCMExtension F K
    let eqv := CMExtension.equivMaximalRealSubfield F K
    have dim := eqv.toRatAlgEquiv.toLinearEquiv.finrank_eq
    have hd := discr_eq_discr_of_algEquiv F eqv.toRatAlgEquiv
    apply OMA.ResidueSawin90.transfer F K lam hlam hdisc
      (OMA.CycloSawin90.torsion_le F K lam (by linarith) hdisc)
    rw [dim]
    apply OMA.ResidueSawin90.analytic_cap (maximalRealSubfield K) K lam _ (hloub K)
    simpa only [← dim, ← hd] using hdisc
  apply le_of_mul_le_mul_right (a := (classNumber F : ℝ)) _ (Nat.cast_pos.mpr (classNumber_pos F))
  calc (L.card : ℝ) * (classNumber F : ℝ)
      ≤ (B.card : ℝ) * 2 ^ (Module.finrank ℚ F) * (classNumber K : ℝ) := hrb
    _ ≤ (B.card : ℝ) * 2 ^ (Module.finrank ℚ F) *
          ((classNumber F : ℝ) *
            (8 * lam ^ 2 * (Real.sqrt lam * Real.log lam * (Real.exp 1 / (4 * Real.pi))) ^
              (Module.finrank ℚ F))) :=
        mul_le_mul_of_nonneg_left hclass_bd (by positivity)
    _ = _ := by ring

end SawinErdos92Glue

namespace OMA.R_Erdos92_erdos_92_variants_weak_R2

open Filter NumberField
open scoped EuclideanGeometry Topology nonZeroDivisors

/-- Sawin's concrete 22-prime totally real and CM splitting tower of unbounded degree
with relative root-discriminant bound `sqrt 26165522663340060` (Golod-Shafarevich class field
tower, Sawin arXiv:2605.20579 Lemma 12). -/
def H1 : Prop :=
  let S : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,47,71,79,97,101,107,109,139,151,163,167,179}
  let e (p : ℕ) : ℕ := if p ≤ 29 then 2 else 1
  ∀ N : ℕ, ∃ (F K : Type) (_ : Field F) (_ : CharZero F) (_ : NumberField F)
      (_ : IsTotallyReal F) (_ : Field K) (_ : CharZero K) (_ : NumberField K)
      (_ : IsTotallyComplex K) (_ : Algebra F K) (_ : Algebra.IsQuadraticExtension F K),
    N ≤ Module.finrank ℚ F ∧
    |(NumberField.discr K : ℝ)| / |(NumberField.discr F : ℝ)| ≤
      (Real.sqrt 26165522663340060) ^ (Module.finrank ℚ F) ∧
    ∀ p ∈ S, ∀ 𝔭 ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
      𝔭.ramificationIdx ℤ = e p ∧ 𝔭.inertiaDeg ℤ ≤ 2 ∧ Nat.card (𝔭.primesOver (𝓞 K)) = 2

/-- Louboutin's explicit upper bound on the ratio of Dedekind zeta residues at `s = 1` for
CM extensions (Louboutin, J. Number Theory 85 (2000), Theorem 2). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
    let F := maximalRealSubfield K
    let d := Module.finrank ℚ F
    dedekindZeta_residue K ≤ dedekindZeta_residue F *
      (2 * (Real.exp 1 * Real.log (|(NumberField.discr K : ℝ)| / |(NumberField.discr F : ℝ)|) /
        (2 * (d : ℝ))) ^ d)

/-- Class-field-theoretic norm index bound: for a totally real field `F` and a totally complex
quadratic extension `K / F`, the image of `ClassGroup (𝓞 K)` under the relative ideal norm has
index at most `2` in `ClassGroup (𝓞 F)` (Sawin Lemma 6). -/
def H3 : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K]
    (T : ClassGroup (𝓞 K) →* ClassGroup (𝓞 F)),
    (∀ I : (Ideal (𝓞 K))⁰, ∃ J : (Ideal (𝓞 F))⁰,
      J.val = Ideal.relNorm (𝓞 F) I.val ∧ T (ClassGroup.mk0 I) = ClassGroup.mk0 J) →
    T.range.index ≤ 2

theorem main : H1 → H2 → H3 → type_of% @Erdos92.erdos_92.variants.weak := by
  intro h1 h2 h3
  obtain ⟨S_Q, e, f, k, lam, R, hlam, hR, hp_S, hgain, htower⟩ :=
    SawinErdos92Glue.sawin_parameters_surplus h1
  have hR_pos : 0 < R := by linarith
  let P1 : ℝ := ∏ p ∈ S_Q, (p : ℝ) ^ ((k p : ℝ) / (2 * (e p : ℝ)))
  let P2 : ℝ := ∏ p ∈ S_Q, ((k p : ℝ) + 1) ^ ((1 : ℝ) / (2 * (e p : ℝ) * (f p : ℝ)))
  have hP1_pos : 0 < P1 := Finset.prod_pos fun p hp =>
    Real.rpow_pos_of_pos (Nat.cast_pos.2 (hp_S p hp).1.pos) _
  have hP2_pos : 0 < P2 := Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos (by positivity) _
  let X : ℝ := 2 * R * P1 + 1
  have hX_gt1 : 1 < X := by dsimp [X]; nlinarith
  have hX_pos : 0 < X := by linarith
  have hlog_lam : 0 < Real.log lam := Real.log_pos hlam
  let denom : ℝ := lam ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log lam)
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
  let Y : ℝ := (1 - 1 / R) * Real.sqrt (2 * Real.pi / Real.exp 1) * P2 / denom
  have hY_gt1 : 1 < Y := (one_lt_div hdenom_pos).2 hgain
  have hY_pos : 0 < Y := by linarith
  let c : ℝ := Real.log Y / (2 * Real.log X)
  have hlogX : 0 < Real.log X := Real.log_pos hX_gt1
  have hlogY : 0 < Real.log Y := Real.log_pos hY_gt1
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hXc_sq : (X ^ c) ^ 2 = Y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
    have hexp : c * (2 : ℕ) = Real.log Y / Real.log X := by dsimp [c]; field_simp
    rw [hexp, Real.rpow_def_of_pos hX_pos, mul_div_cancel₀ _ hlogX.ne', Real.exp_log hY_pos]
  have hpoly : ∀ N : ℕ, ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      N ≤ P.card ∧ (P.card : ℝ) ^ (1 + c) ≤ (unitDistNum P : ℝ) := by
    intro N
    have htend : Tendsto (fun d : ℕ => Y ^ d) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hY_gt1
    obtain ⟨D₀, hD₀⟩ := eventually_atTop.1
      (htend.eventually_ge_atTop (max (32 * lam ^ 2) (16 * lam ^ 2 * ((N : ℝ) + 1))))
    obtain ⟨F, K, _, _, _, _, _, _, _, _, _, _, hd_ge, hdiscr, hsplit⟩ := htower (max D₀ 1)
    let d : ℕ := Module.finrank ℚ F
    have hd1 : 1 ≤ d := (le_max_right D₀ 1).trans hd_ge
    have hdD₀ : D₀ ≤ d := (le_max_left D₀ 1).trans hd_ge
    have hYd_ge_32 : 32 * lam ^ 2 ≤ Y ^ d := (le_max_left _ _).trans (hD₀ d hdD₀)
    have hYd_ge_N : 16 * lam ^ 2 * ((N : ℝ) + 1) ≤ Y ^ d := (le_max_right _ _).trans (hD₀ d hdD₀)
    have hYd_le_Y2d : Y ^ d ≤ Y ^ (2 * d) := pow_le_pow_right₀ hY_gt1.le (by omega)
    let C_loss : ℝ := 2 ^ d * (8 * lam ^ 2 *
      (Real.sqrt lam * Real.log lam * (Real.exp 1 / (4 * Real.pi))) ^ d)
    have hC_pos : 0 < C_loss := by dsimp [C_loss]; positivity
    obtain ⟨Λ, ρ, π, S, hρ, hΛ, hπ, hS_norm, hS_proj, hρ_inv, hS_card⟩ :=
      H4Proof.h4_aux F K hd1 S_Q e f k C_loss hC_pos hp_S hsplit
        (SawinErdos92Glue.sawin_pigeonhole_from_louboutin h3 h2 F K lam hlam hdiscr)
    obtain ⟨U, hU_pos, hU_le, hU_dens⟩ :=
      SawinLattice2d.sawin_lattice_half_factor hd1 hR Λ hρ hΛ π hπ S hS_norm hS_proj
    have hP2_pow : P2 ^ (2 * d) =
        ∏ p ∈ S_Q, ((k p : ℝ) + 1) ^ ((d : ℝ) / ((e p : ℝ) * (f p : ℝ))) := by
      dsimp [P2]
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p hp => ?_
      obtain ⟨_, hep, hfp, _⟩ := hp_S p hp
      have h1 : (0 : ℝ) < (k p : ℝ) + 1 := by positivity
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1.le]
      congr 1
      have he0 : (e p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hf0 : (f p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      push_cast; field_simp
    have hS_lower : Y ^ (2 * d) / (8 * lam ^ 2) ≤ ((1 : ℝ) - 1 / R) ^ (2 * d) * (S.card : ℝ) := by
      have hexp : Y ^ (2 * d) / (8 * lam ^ 2) =
          ((1 - 1 / R) ^ (2 * d) * P2 ^ (2 * d)) / C_loss := by
        dsimp [Y, denom, C_loss]
        exact SawinLattice2d.exp_algebra_two_d hlam hR hP2_pos
      rw [hexp, hP2_pow, div_le_iff₀ hC_pos]
      have h1R : 0 ≤ (1 : ℝ) - 1 / R := by rw [sub_nonneg, div_le_one hR_pos]; exact hR.le
      calc ((1 : ℝ) - 1 / R) ^ (2 * d) *
            ∏ p ∈ S_Q, ((k p : ℝ) + 1) ^ ((d : ℝ) / ((e p : ℝ) * (f p : ℝ)))
          ≤ ((1 : ℝ) - 1 / R) ^ (2 * d) * ((S.card : ℝ) * C_loss) :=
            mul_le_mul_of_nonneg_left hS_card (pow_nonneg h1R _)
        _ = ((1 : ℝ) - 1 / R) ^ (2 * d) * (S.card : ℝ) * C_loss := by ring
    refine ⟨U, ?_, ?_⟩
    · have hU_sq : 4 * (unitDistNum U : ℝ) ≤ 2 * (U.card : ℝ) * (U.card : ℝ) := by
        have h1 : unitDistNum U ≤ U.card.choose 2 := unitDistNum_le_choose_two U
        have h2 : 2 * U.card.choose 2 ≤ U.card * U.card := by
          rw [Nat.choose_two_right]
          calc 2 * (U.card * (U.card - 1) / 2) ≤ U.card * (U.card - 1) := Nat.mul_div_le _ 2
            _ ≤ U.card * U.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        have h3 : 4 * unitDistNum U ≤ 2 * (U.card * U.card) := by omega
        have h4 : (4 * (unitDistNum U : ℝ)) ≤ 2 * ((U.card : ℝ) * (U.card : ℝ)) := by exact_mod_cast h3
        linarith
      have hU_ge_S : ((1 : ℝ) - 1 / R) ^ (2 * d) * (S.card : ℝ) ≤ 2 * (U.card : ℝ) :=
        le_of_mul_le_mul_right (hU_dens.trans hU_sq) (Nat.cast_pos.2 hU_pos)
      have hN_le_U : (N : ℝ) ≤ (U.card : ℝ) := by
        have h2 : (N : ℝ) + 1 ≤ Y ^ (2 * d) / (16 * lam ^ 2) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have hdiv2 : Y ^ (2 * d) / (16 * lam ^ 2) = (Y ^ (2 * d) / (8 * lam ^ 2)) / 2 := by ring
        linarith
      exact Nat.cast_le.1 hN_le_U
    · have hU_le_X : (U.card : ℝ) ≤ X ^ (2 * d) := by
        refine hU_le.trans (pow_le_pow_left₀ (by positivity) ?_ _)
        rw [div_eq_mul_inv]; dsimp [X, P1]
        linarith [mul_le_mul_of_nonneg_left hρ_inv (by linarith : (0 : ℝ) ≤ 2 * R)]
      have hU_c_le : (U.card : ℝ) ^ c ≤ Y ^ d := by
        calc (U.card : ℝ) ^ c
            ≤ (X ^ (2 * d)) ^ c := Real.rpow_le_rpow (Nat.cast_nonneg _) hU_le_X hc_pos.le
          _ = (X ^ c) ^ (2 * d) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le, mul_comm,
                Real.rpow_mul hX_pos.le, Real.rpow_natCast]
          _ = ((X ^ c) ^ 2) ^ d := pow_mul _ 2 d
          _ = Y ^ d := by rw [hXc_sq]
      have hYd_le_S : Y ^ d ≤ (1 / 4 : ℝ) * (((1 : ℝ) - 1 / R) ^ (2 * d) * (S.card : ℝ)) := by
        have hY2d_eq : Y ^ (2 * d) = Y ^ d * Y ^ d := by rw [two_mul, pow_add]
        have h1 : Y ^ d ≤ Y ^ (2 * d) / (32 * lam ^ 2) := by
          rw [le_div_iff₀ (by positivity), hY2d_eq]
          exact mul_le_mul_of_nonneg_left hYd_ge_32 (by positivity)
        calc Y ^ d ≤ Y ^ (2 * d) / (32 * lam ^ 2) := h1
          _ = (1 / 4 : ℝ) * (Y ^ (2 * d) / (8 * lam ^ 2)) := by ring
          _ ≤ (1 / 4 : ℝ) * (((1 : ℝ) - 1 / R) ^ (2 * d) * (S.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hS_lower (by norm_num)
      rw [show (1 + c : ℝ) = c + 1 by ring, Real.rpow_add (Nat.cast_pos.2 hU_pos), Real.rpow_one]
      calc (U.card : ℝ) ^ c * (U.card : ℝ)
          ≤ ((1 / 4 : ℝ) * (((1 : ℝ) - 1 / R) ^ (2 * d) * (S.card : ℝ))) * (U.card : ℝ) :=
            mul_le_mul_of_nonneg_right (hU_c_le.trans hYd_le_S) (Nat.cast_nonneg _)
        _ = (1 / 4 : ℝ) * (((1 : ℝ) - 1 / R) ^ (2 * d) * (S.card : ℝ) * (U.card : ℝ)) := by ring
        _ ≤ (1 / 4 : ℝ) * (4 * (unitDistNum U : ℝ)) :=
            mul_le_mul_of_nonneg_left hU_dens (by norm_num)
        _ = (unitDistNum U : ℝ) := by ring
  rintro ⟨o, ho, hfo⟩
  have hc2 : 0 < c / 2 := half_pos hc_pos
  have ho' : Tendsto o atTop (𝓝 0) := (Asymptotics.isLittleO_one_iff ℝ).mp ho
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (ho'.eventually (eventually_lt_nhds hc2))
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (c / 2)) atTop atTop :=
    (tendsto_rpow_atTop hc2).comp tendsto_natCast_atTop_atTop
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (htend.eventually_ge_atTop ((M₀ : ℝ) + 2))
  obtain ⟨P, hNP, hP⟩ := hpoly (max K₀ 1)
  have hn1 : 1 ≤ P.card := (le_max_right _ _).trans hNP
  have hnK : K₀ ≤ P.card := (le_max_left _ _).trans hNP
  have hn0 : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast (show 0 < P.card by omega)
  have ht : (M₀ : ℝ) + 2 ≤ (P.card : ℝ) ^ (c / 2) := hK₀ P.card hnK
  have hM : (0 : ℝ) ≤ (M₀ : ℝ) := Nat.cast_nonneg _
  have hpos : (0 : ℝ) ≤ (P.card : ℝ) ^ (c / 2) := Real.rpow_nonneg hn0.le _
  have hD : ∀ m ≤ P.card, (Erdos92.f m : ℝ) ≤ (M₀ : ℝ) + (P.card : ℝ) ^ (c / 2) := by
    intro m hm
    by_cases hmM : m < M₀ + 1
    · have hfm : Erdos92.f m ≤ M₀ := (SawinErdos92Glue.f_le_card m).trans (by omega)
      have hfm' : (Erdos92.f m : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hfm
      linarith
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      have hom : o m < c / 2 := hM₀ m (by omega)
      have hmn : (m : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hm
      have hchain : (Erdos92.f m : ℝ) ≤ (P.card : ℝ) ^ (c / 2) :=
        calc (Erdos92.f m : ℝ) ≤ (m : ℝ) ^ (o m) := hfo m
          _ ≤ (m : ℝ) ^ (c / 2) := Real.rpow_le_rpow_of_exponent_le hm1 hom.le
          _ ≤ (P.card : ℝ) ^ (c / 2) := Real.rpow_le_rpow (by linarith) hmn hc2.le
      linarith
  have hup := SawinErdos92Glue.sharp_peeling_bound P _ hD
  have hsq : ((P.card : ℝ) ^ (c / 2)) ^ 2 = (P.card : ℝ) ^ c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    congr 1; push_cast; ring
  have hpow : (P.card : ℝ) ^ (1 + c) = (P.card : ℝ) * ((P.card : ℝ) ^ (c / 2)) ^ 2 := by
    rw [hsq, Real.rpow_add hn0, Real.rpow_one]
  have hlow : (P.card : ℝ) * ((P.card : ℝ) ^ (c / 2)) ^ 2 ≤ (unitDistNum P : ℝ) := by
    rwa [← hpow]
  have hq : 0 < ((P.card : ℝ) ^ (c / 2)) ^ 2 - (M₀ : ℝ) - (P.card : ℝ) ^ (c / 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) hpos,
      mul_nonneg hM (show (0 : ℝ) ≤ (P.card : ℝ) ^ (c / 2) - 1 by linarith)]
  nlinarith [mul_pos hn0 hq]

end OMA.R_Erdos92_erdos_92_variants_weak_R2

