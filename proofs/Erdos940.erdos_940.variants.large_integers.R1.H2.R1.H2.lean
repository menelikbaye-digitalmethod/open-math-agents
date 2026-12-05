import OMAReductions.R_Erdos940_erdos_940_variants_large_integers_R1_H2_R1
import Mathlib

-- Credit: @kumagi

/-!
Prove the split-prime harmonic estimate for the regular quartic coefficients.
The Fourier trace gives twenty terms after the quadratic term is removed.
For each term, the quartic symbol at a Gaussian Jacobi sum factors through
an explicitly bounded rational period. Odd local symbols follow from the
Gauss-sum Frobenius identities, and the supplementary symbol at two follows
from a half-Jacobi product and Wilson's theorem.

The analytic bound uses cancellation of periodic lattice sums and the
Euler factors for Gaussian associates. The angular terms use the phase
z / conjugate z, and the non-angular terms use nonprincipal finite characters.
-/

namespace Erdos940SplitProof

open Finset ZMod Polynomial

/-- Ordered solutions of a weighted quartic over a finite ring. -/
def Solutions {R : Type} [CommRing R] (a : Fin 4 → R) (u : R) :=
  {x : Fin 4 → R // (∑ i, a i * (x i)^4) = u}

noncomputable def count {R : Type} [CommRing R] (a : Fin 4 → R) (u : R) : ℕ :=
  Nat.card (Solutions a u)

private noncomputable def exponentialSum {F : Type} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (s : F) : ℂ := ∑ x : F, ψ (s*x^4)

/-- The Fourier factorization for the zero target. -/
theorem count_zero_fourier {F : Type} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (a : Fin 4 → F) :
    (Fintype.card F : ℂ) * (count a 0 : ℂ) =
      ∑ t : F, ∏ i, exponentialSum ψ (t*a i) := by
  classical
  let f (v : Fin 4 → F) : F := ∑ i, a i * (v i)^4
  have hOrth (v : Fin 4 → F) : (∑ t : F, ψ (t * f v)) =
      if f v = 0 then (Fintype.card F : ℂ) else 0 := by
    simpa only [Nat.cast_ite, Nat.cast_zero] using AddChar.sum_mulShift (f v) hψ
  have hZero : (univ.filter (fun v : Fin 4 → F => f v = 0)).card = count a 0 := by
    simp only [count, Solutions, Nat.card_eq_fintype_card, Fintype.card_subtype, f]
  have hFactor (t : F) (v : Fin 4 → F) (S : Finset (Fin 4)) :
      ψ (∑ i ∈ S, (t*a i) * (v i)^4) = ∏ i ∈ S, ψ ((t*a i) * (v i)^4) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih => rw [sum_insert hj, prod_insert hj, AddChar.map_add_eq_mul, ih]
  calc
    _ = ∑ v : Fin 4 → F, (if f v = 0 then (Fintype.card F : ℂ) else 0) := by
      rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, hZero, mul_comm]
    _ = ∑ v : Fin 4 → F, ∑ t : F, ψ (t * f v) := by simp [hOrth]
    _ = ∑ t : F, ∑ v : Fin 4 → F, ψ (t * f v) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [f, mul_sum, ← mul_assoc, hFactor]
      exact (Fintype.prod_sum (fun i : Fin 4 => fun x : F => ψ (t*a i*x^4))).symm

private noncomputable def quadraticComplex (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    MulChar F ℂ :=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

private theorem quadratic_apply {F : Type} [Field F] [Fintype F] [DecidableEq F] (t : F) :
    quadraticComplex F t = (quadraticChar F t : ℂ) := rfl

private theorem quadratic_sq_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {t : F} (ht : t ≠ 0) : quadraticComplex F t ^ 2 = 1 := by
  rw [quadratic_apply]
  exact_mod_cast quadraticChar_sq_one ht

private theorem quadratic_ne_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) : quadraticComplex F ≠ 1 := by
  intro h
  apply quadraticChar_ne_one hF
  apply MulChar.ext
  intro x
  have hEq := congrArg (fun χ : MulChar F ℂ => χ (x : F)) h
  rw [quadratic_apply, MulChar.one_apply_coe] at hEq
  rw [MulChar.one_apply_coe]
  exact_mod_cast hEq

end Erdos940SplitProof

namespace Erdos940SplitProof

open Finset

private theorem gaussSum_norm {F : Type} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : χ ≠ 1) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ = Real.sqrt (Fintype.card F) := by
  have hStar (x : F) : (starRingEnd ℂ) (ψ x) = ψ⁻¹ x := by
    rw [AddChar.inv_apply, AddChar.map_neg_eq_inv]
    exact (Complex.inv_eq_conj (AddChar.norm_apply ψ x)).symm
  have hConj : (starRingEnd ℂ) (gaussSum χ ψ) = gaussSum χ⁻¹ ψ⁻¹ := by
    simp only [gaussSum, map_sum, map_mul, hStar, ← Complex.star_def, MulChar.star_apply']
  have hgs := gaussSum_mul_gaussSum_eq_card hχ hψ
  rw [← hConj, Complex.mul_conj] at hgs
  have hR := congrArg Complex.re hgs
  simp only [Complex.ofReal_re, Complex.natCast_re, Complex.normSq_eq_norm_sq] at hR
  rw [← hR, Real.sqrt_sq (norm_nonneg _)]

private theorem orderOf_value_generator {F : Type} [Field F] [Fintype F]
    (χ : MulChar F ℂ) (g : Fˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    orderOf (χ (g : F)) = orderOf χ := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [← χ.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply_coe]
  · apply orderOf_dvd_of_pow_eq_one
    apply (MulChar.eq_iff hg _ _).2
    rw [χ.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply_coe]

private theorem fourth_exists_iff {F : Type} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : orderOf χ = 4) {y : F} (hy : y ≠ 0) :
    (∃ x : F, x^4 = y) ↔ χ y = 1 := by
  classical
  have hPow : χ ^ 4 = 1 := hχ ▸ pow_orderOf_eq_one χ
  constructor
  · rintro ⟨x,rfl⟩
    have hx : x ≠ 0 := by
      intro h
      simp [h] at hy
    rw [map_pow, ← χ.pow_apply' (by decide : (4 : ℕ) ≠ 0), hPow, MulChar.one_apply hx.isUnit]
  · intro he
    obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 y hy))
    have hy' : (g : F)^n = y := by
      simpa using congrArg (fun u : Fˣ => (u : F)) hn
    have hD : 4 ∣ n := by
      have he' : χ (g : F)^n = 1 := by rwa [← map_pow, hy']
      simpa only [orderOf_value_generator χ g hg, hχ] using orderOf_dvd_of_pow_eq_one he'
    obtain ⟨m,hm⟩ := hD
    exact ⟨(g : F)^m, by rw [← pow_mul, mul_comm m 4, ← hm, hy']⟩

private theorem fourth_fiber_good {F : Type} [Field F] [Fintype F]
    (hD : 4 ∣ Fintype.card F - 1) {y : F} (hy : y ≠ 0) (h : ∃ x : F, x^4 = y) :
    Nat.card {x : F // x^4 = y} = 4 := by
  classical
  let Y : Fˣ := Units.mk0 y hy
  let f : Fˣ →* Fˣ := powMonoidHom 4
  let e : {x : F // x^4 = y} ≃ {u : Fˣ // f u = Y} :=
    { toFun := fun x => ⟨Units.mk0 x.val (fun hz => hy (by simpa [hz] using x.property.symm)),
        Units.ext (by simpa [f,Y] using x.property)⟩
      invFun := fun u => ⟨u.val, by simpa [f,Y] using congrArg (fun w : Fˣ => (w : F)) u.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (Units.ext rfl) }
  have hY : Y ∈ Set.range f := by
    obtain ⟨x,hx⟩ := h
    refine ⟨Units.mk0 x (fun h => hy (by simpa [h] using hx.symm)), Units.ext ?_⟩
    simpa [f,Y] using hx
  have hOne : (1 : Fˣ) ∈ Set.range f := ⟨1,map_one f⟩
  have hc := MonoidHom.card_fiber_eq_of_mem_range f hY hOne
  have hK := IsCyclic.card_powMonoidHom_ker Fˣ 4
  rw [Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units, Nat.gcd_eq_right hD] at hK
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, hc]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr ((Equiv.refl _).subtypeEquiv
    (fun _ => MonoidHom.mem_ker.symm))).trans hK

private theorem fourth_fiber_characters {F : Type} [Field F] [Fintype F]
    (χ : MulChar F ℂ) (hχ : orderOf χ = 4) (y : F) :
    (Nat.card {x : F // x^4 = y} : ℂ) = 1 + χ y + (χ^2) y + (χ^3) y := by
  classical
  rcases eq_or_ne y 0 with rfl | hy
  · let e : {x : F // x^4 = 0} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨0, by simp⟩
        left_inv := fun x => Subtype.ext ((pow_eq_zero_iff (by decide : (4 : ℕ) ≠ 0)).mp x.property).symm
        right_inv := fun _ => rfl }
    simp only [Nat.card_congr e, Nat.card_unique, Nat.cast_one, MulChar.map_zero, add_zero]
  have h4 : (χ y)^4 = 1 := by
    rw [← χ.pow_apply' (by decide : (4 : ℕ) ≠ 0),
      ← hχ, pow_orderOf_eq_one, MulChar.one_apply hy.isUnit]
  by_cases hs : χ y = 1
  · have hD : 4 ∣ Fintype.card F - 1 := hχ ▸ MulChar.orderOf_dvd_card_sub_one F χ
    rw [fourth_fiber_good hD hy ((fourth_exists_iff hχ hy).mpr hs),
      χ.pow_apply' (by decide : (2 : ℕ) ≠ 0), χ.pow_apply' (by decide : (3 : ℕ) ≠ 0), hs]
    norm_num
  · let : IsEmpty {x : F // x^4 = y} :=
      ⟨fun x => hs ((fourth_exists_iff hχ hy).mp ⟨x.val,x.property⟩)⟩
    simp only [Nat.card_eq_fintype_card, Fintype.card_of_isEmpty, Nat.cast_zero,
      χ.pow_apply' (by decide : (2 : ℕ) ≠ 0), χ.pow_apply' (by decide : (3 : ℕ) ≠ 0)]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hs)
    linear_combination -h4

def exponent (j : Fin 3) : ℕ := j.val + 1

private theorem quartic_exponential {F : Type} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : orderOf χ = 4) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    {s : F} (hs : s ≠ 0) :
    exponentialSum ψ s = ∑ j : Fin 3, ((χ^exponent j)⁻¹) s * gaussSum (χ^exponent j) ψ := by
  classical
  have he : exponentialSum ψ s =
      ∑ y : F, (1 + χ y + (χ^2) y + (χ^3) y) * ψ (s*y) := by
    unfold exponentialSum
    rw [← Finset.sum_fiberwise' univ (fun v : F => v^4) (fun y => ψ (s*y))]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      fourth_fiber_characters χ hχ y]
  have hz : (∑ y : F, ψ (s*y)) = 0 := by
    simpa only [mul_comm s, if_neg hs, Nat.cast_zero] using AddChar.sum_mulShift s hψ
  have hGauss (k : ℕ) : (∑ x : F, (χ^k) x * ψ (s*x)) =
      (χ^k)⁻¹ s * gaussSum (χ^k) ψ := by
    simpa only [gaussSum, AddChar.mulShift_apply, Units.val_mk0, mul_comm s] using
      gaussSum_mulShift_eq (χ^k) ψ (Units.mk0 s hs)
  have hG1 := hGauss 1
  rw [pow_one] at hG1
  rw [he]
  simp only [add_mul, Finset.sum_add_distrib, one_mul, hz, zero_add, hGauss, hG1,
    Fin.sum_univ_three, exponent]
  rw [show (0 : Fin 3).val+1=1 by decide, show (1 : Fin 3).val+1=2 by decide,
    show (2 : Fin 3).val+1=3 by decide, pow_one]

end Erdos940SplitProof

namespace Erdos940SplitProof

open Finset

abbrev Pattern := Fin 4 → Fin 3

private def totalExponent (k : Pattern) : ℕ := ∑ i, exponent (k i)

def tracePatterns : Finset Pattern := Finset.univ.filter (fun k => 4 ∣ totalExponent k)

theorem tracePatterns_card : tracePatterns.card = 21 := by decide

noncomputable def traceTerm {F : Type} [Field F] [Fintype F]
    (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (a : Fin 4 → F) (k : Pattern) : ℂ :=
  ∏ i, ((χ^exponent (k i))⁻¹) (a i) * gaussSum (χ^exponent (k i)) ψ

private theorem character_pattern_product_nonzero {F : Type} [Field F]
    (χ : MulChar F ℂ) (k : Pattern) {t : F} (ht : t ≠ 0) :
    (∏ i, ((χ^exponent (k i))⁻¹) t) = (χ^(totalExponent k))⁻¹ t := by
  classical
  unfold totalExponent
  suffices ∀ S : Finset (Fin 4),
    (∏ i ∈ S, ((χ^exponent (k i))⁻¹) t) = (χ^(∑ i ∈ S, exponent (k i)))⁻¹ t from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp [MulChar.one_apply ht.isUnit]
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, pow_add, mul_inv_rev, MulChar.mul_apply]
    ring

private theorem character_sum_off_zero {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (χ : MulChar F ℂ) (hχ : orderOf χ = 4) (n : ℕ) :
    (∑ t ∈ (Finset.univ : Finset F).erase 0, (χ^n)⁻¹ t) =
      if 4 ∣ n then (Fintype.card F : ℂ)-1 else 0 := by
  classical
  have he : ((χ^n)⁻¹ : MulChar F ℂ) = 1 ↔ 4 ∣ n := by
    rw [inv_eq_one, ← orderOf_dvd_iff_pow_eq_one, hχ]
  by_cases hn : 4 ∣ n
  · rw [if_pos hn, he.mpr hn]
    calc
      _ = ∑ _ ∈ (Finset.univ : Finset F).erase 0, (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro t ht
        exact MulChar.one_apply (Finset.mem_erase.mp ht).1.isUnit
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ _), card_univ,
          Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  · rw [if_neg hn]
    have h := MulChar.sum_eq_zero_of_ne_one (fun hr => hn (he.mp hr))
    rw [← Finset.sum_erase_add _ _ (mem_univ (0 : F)), MulChar.map_zero, add_zero] at h
    exact h

private theorem quartic_trace_identity {F : Type} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : orderOf χ = 4) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) :
    (Fintype.card F : ℂ) * (count a 0 : ℂ) = (Fintype.card F : ℂ)^4 +
      ((Fintype.card F : ℂ)-1) * ∑ k ∈ tracePatterns, traceTerm χ ψ a k := by
  classical
  have ht (t : F) (ht : t ≠ 0) :
      (∏ i, exponentialSum ψ (t*a i)) =
        ∑ k : Pattern, (χ^totalExponent k)⁻¹ t * traceTerm χ ψ a k := by
    calc
      _ = ∏ i : Fin 4, ∑ j : Fin 3,
          ((χ^exponent j)⁻¹) (t*a i) * gaussSum (χ^exponent j) ψ :=
        Finset.prod_congr rfl (fun i _ => quartic_exponential hχ hψ (mul_ne_zero ht (ha i)))
      _ = _ := by
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl
        intro k _
        simp_rw [map_mul, mul_assoc, Finset.prod_mul_distrib, ← mul_assoc,
          character_pattern_product_nonzero χ k ht, traceTerm]
        rw [Finset.prod_mul_distrib, mul_assoc]
  have hz : (∏ i : Fin 4, exponentialSum ψ ((0 : F)*a i)) = (Fintype.card F : ℂ)^4 := by
    simp [exponentialSum]
  have hS := count_zero_fourier hψ a
  rw [← Finset.sum_erase_add _ _ (mem_univ (0 : F)), hz, add_comm] at hS
  rw [hS]
  congr 1
  calc
    _ = ∑ k : Pattern, ∑ t ∈ (Finset.univ : Finset F).erase 0,
        (χ^totalExponent k)⁻¹ t * traceTerm χ ψ a k := by
      rw [← Finset.sum_comm]
      exact Finset.sum_congr rfl (fun t ht' => ht t (Finset.mem_erase.mp ht').1)
    _ = _ := by
      simp only [← Finset.sum_mul, character_sum_off_zero χ hχ, ite_mul, zero_mul,
        tracePatterns, Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]

end Erdos940SplitProof

namespace Erdos940SplitProofBias

open Finset

private def sign (t : ZMod 2) : ℝ := if t = 0 then 1 else -1

/-- The real quadratic character indexed by a parity vector. -/
def character {ι : Type} [Fintype ι] (a b : ι → ZMod 2) : ℝ :=
  sign (∑ i, a i * b i)

end Erdos940SplitProofBias

namespace Erdos940SplitProofPrimes

open Finset Erdos940SplitProofBias

/-- The parity vector of the prime exponents of a positive coefficient product. -/
def parity (P : Finset ℕ) (D : ℕ) (l : P) : ZMod 2 := D.factorization l.val

end Erdos940SplitProofPrimes

namespace Erdos940SplitProofPrimeHarmonic

open Finset Filter
open scoped Topology

def primesThrough (B : ℕ) : Finset ℕ := (Finset.range (B+1)).filter Nat.Prime

theorem mem_primesThrough {B p : ℕ} : p ∈ primesThrough B ↔ p.Prime ∧ p ≤ B := by
  simp [primesThrough, and_comm]

private theorem primeFactors_factorial (B : ℕ) : B.factorial.primeFactors = primesThrough B := by
  ext p
  rw [Nat.mem_primeFactors, mem_primesThrough]
  refine ⟨fun h => ⟨h.1, h.1.dvd_factorial.mp h.2.1⟩, fun h => ?_⟩
  exact ⟨h.1,h.1.dvd_factorial.mpr h.2,Nat.factorial_ne_zero _⟩

private theorem div_le_factorial_exp {B p : ℕ} (hp : p.Prime) :
    B/p ≤ B.factorial.factorization p := by
  let k := Nat.log p B + 2
  rw [Nat.factorization_factorial hp (show Nat.log p B < k by dsimp [k]; omega)]
  have h := Finset.single_le_sum
    (s := Finset.Ico 1 k) (f := fun i => B/p^i) (fun i _ => Nat.zero_le _) (a := 1)
    (by simp [k])
  simpa only [pow_one] using h

private theorem div_real_le_twice_nat_div {B p : ℕ} (hp : 0 < p) (hb : p ≤ B) :
    (B : ℝ)/(p : ℝ) ≤ 2 * (B/p : ℕ) := by
  have hq : 0 < B/p := Nat.div_pos hb hp
  have hB : B ≤ 2*p*(B/p) := by
    calc
      B = p*(B/p)+B%p := (Nat.div_add_mod _ _).symm
      _ ≤ p*(B/p)+p*(B/p) := Nat.add_le_add_left
        ((Nat.mod_lt _ hp).le.trans (Nat.le_mul_of_pos_right p hq)) _
      _ = _ := by ring
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  apply (div_le_iff₀ hpR).mpr
  have hBR : (B : ℝ) ≤ 2*(p : ℝ)*(B/p : ℕ) := by exact_mod_cast hB
  linarith only [hBR]

/-- A factorial bound on the weighted prime harmonic sum, with no
asymptotic prime-counting result. -/
theorem weighted_harmonic_le {B : ℕ} (hB : 0 < B) :
    (∑ p ∈ primesThrough B, Real.log p / (p : ℝ)) ≤ 2*Real.log B := by
  have hBR : 0 < (B : ℝ) := by exact_mod_cast hB
  have hLog : (∑ p ∈ primesThrough B, (B.factorial.factorization p : ℝ)*Real.log p) =
      Real.log (B.factorial : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
      primeFactors_factorial]
  have hFact : Real.log (B.factorial : ℝ) ≤ (B : ℝ)*Real.log B := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos B)
    exact_mod_cast Nat.factorial_le_pow B
  calc
    _ ≤ ∑ p ∈ primesThrough B,
        (2 / (B : ℝ)) * ((B.factorial.factorization p : ℝ)*Real.log p) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hPrime,hpB⟩ := mem_primesThrough.mp hp
      have hpR : 0 < (p : ℝ) := by exact_mod_cast hPrime.pos
      have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hPrime.pos)
      have hq := div_real_le_twice_nat_div hPrime.pos hpB
      have he : ((B/p : ℕ) : ℝ) ≤ (B.factorial.factorization p : ℝ) := by
        exact_mod_cast div_le_factorial_exp hPrime (B := B)
      have hI := hq.trans (mul_le_mul_of_nonneg_left he (by norm_num))
      have hJ := mul_le_mul_of_nonneg_right hI hlog
      apply (mul_le_mul_iff_right₀ hBR).mp
      calc
        _ = ((B : ℝ)/p)*Real.log p := by field_simp
        _ ≤ (2 * B.factorial.factorization p) * Real.log p := hJ
        _ = _ := by field_simp
    _ = (2/(B : ℝ))*Real.log (B.factorial : ℝ) := by rw [← Finset.mul_sum, hLog]
    _ ≤ (2/(B : ℝ))*((B : ℝ)*Real.log B) := mul_le_mul_of_nonneg_left hFact (by positivity)
    _ = _ := by field_simp

end Erdos940SplitProofPrimeHarmonic

namespace Erdos940SplitProof

open Finset Erdos940SplitProofPrimes Erdos940SplitProofPrimeHarmonic

def oddPrimesThrough (B : ℕ) : Finset ℕ := (primesThrough B).erase 2

def OddPrimeSet (Q : Finset ℕ) : Prop := ∀ p ∈ Q, p.Prime ∧ p ≠ 2

theorem oddPrimesThrough_odd (B : ℕ) : OddPrimeSet (oddPrimesThrough B) := by
  intro p hp
  obtain ⟨hp2,hp'⟩ := Finset.mem_erase.mp hp
  exact ⟨(mem_primesThrough.mp hp').1,hp2⟩

theorem odd_good_prime_of_not_dvd_product {p : ℕ} (a : Fin 4 → ℕ) (h : ¬p ∣ ∏ i, a i) :
    ∀ i, ¬ p ∣ a i := fun i hi => h (hi.trans (Finset.dvd_prod_of_mem a (Finset.mem_univ i)))

end Erdos940SplitProof

namespace Erdos940SplitProofReciprocity

open ZMod

private structure SquarePairs (a b c d g u v e : ℕ) : Prop where
  ab : ∃ r, a*b = (g*u)*r^2
  cd : ∃ r, c*d = (g*u)*r^2
  ac : ∃ r, a*c = (2^e*g*v)*r^2
  bd : ∃ r, b*d = (2^e*g*v)*r^2
  ad : ∃ r, a*d = (2^e*u*v)*r^2
  bc : ∃ r, b*c = (2^e*u*v)*r^2

end Erdos940SplitProofReciprocity

namespace Erdos940SplitProof

open Finset Erdos940SplitProofPrimes Erdos940SplitProofPrimeHarmonic

/-- The exceptional coefficient types are precisely the two sources of
a principal character in the regular Euler-product estimate. -/
def PrincipalType (a : Fin 4 → ℕ) : Prop :=
  IsSquare (∏ i, a i) ∨ ∃ (σ : Equiv.Perm (Fin 4)) (w : ℚ),
    (a (σ 0) : ℚ) * (a (σ 1) : ℚ)^3 * (a (σ 2) : ℚ)^2 * (a (σ 3) : ℚ)^2 = 4*w^4

theorem coefficientProduct_reindex (a : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)) :
    (∏ i, a (σ i)) = ∏ i, a i :=
  Fintype.prod_equiv σ _ _ (fun _ => rfl)

end Erdos940SplitProof

namespace Erdos940SplitProofKernel

open Nat

/-- The part remaining after the canonical rth power is removed. -/
def IsKernel (r d : ℕ) : Prop :=
  0 < d ∧ ∀ p, d.factorization p = 0 ∨
    r < d.factorization p ∧ d.factorization p < 2 * r

open Finset Filter
open scoped Topology

end Erdos940SplitProofKernel

namespace Erdos940SplitProofWeights

open Erdos940SplitProofKernel Finset Filter

private theorem kernel_vals {d : ℕ} (hd : IsKernel 4 d) (p : ℕ) :
    d.factorization p = 0 ∨ d.factorization p = 5 ∨
      d.factorization p = 6 ∨ d.factorization p = 7 := by
  rcases hd.2 p with h | h <;> omega

private theorem split {d : ℕ} (hd : IsKernel 4 d) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ d = a^5*b^6*c^7 := by
  let ff (e : ℕ) (he : e ≠ 0) :=
    d.factorization.mapRange (fun k => if k=e then 1 else 0) (by simp [Ne.symm he])
  let d₁ := ff 5 (by decide)
  let d₂ := ff 6 (by decide)
  let d₃ := ff 7 (by decide)
  let a := d₁.prod (· ^ ·)
  let b := d₂.prod (· ^ ·)
  let c := d₃.prod (· ^ ·)
  have primeSupport (e : ℕ) (he : e ≠ 0) : ∀ p ∈ (ff e he).support, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)
  have ha : 0 < a := Finset.prod_pos (fun p hp => Nat.pow_pos ((primeSupport 5 (by decide) p hp).pos))
  have hb : 0 < b := Finset.prod_pos (fun p hp => Nat.pow_pos ((primeSupport 6 (by decide) p hp).pos))
  have hc : 0 < c := Finset.prod_pos (fun p hp => Nat.pow_pos ((primeSupport 7 (by decide) p hp).pos))
  have hfa : a.factorization = d₁ := Nat.prod_pow_factorization_eq_self (primeSupport 5 (by decide))
  have hfb : b.factorization = d₂ := Nat.prod_pow_factorization_eq_self (primeSupport 6 (by decide))
  have hfc : c.factorization = d₃ := Nat.prod_pow_factorization_eq_self (primeSupport 7 (by decide))
  have hAB : a^5*b^6 ≠ 0 := mul_ne_zero (pow_ne_zero _ ha.ne') (pow_ne_zero _ hb.ne')
  refine ⟨a,b,c,ha,hb,hc,?_⟩
  apply Nat.factorization_inj hd.1.ne' (mul_ne_zero hAB (pow_ne_zero _ hc.ne'))
  rw [Nat.factorization_mul hAB (pow_ne_zero _ hc.ne'),
    Nat.factorization_mul (pow_ne_zero _ ha.ne') (pow_ne_zero _ hb.ne'),
    Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow, hfa,hfb,hfc]
  ext p
  change d.factorization p = (5 * (if d.factorization p=5 then 1 else 0) +
    6 * (if d.factorization p=6 then 1 else 0)) + 7 * (if d.factorization p=7 then 1 else 0)
  rcases kernel_vals hd p with h | h | h | h <;> simp [h]

end Erdos940SplitProofWeights

namespace Erdos940SplitProof

open Finset

def multiplicities (k : Pattern) (j : Fin 3) : ℕ :=
  (Finset.univ.filter (fun i => k i = j)).card

def shape (k : Pattern) : ℕ × ℕ × ℕ :=
  (multiplicities k 0,multiplicities k 1,multiplicities k 2)

theorem trace_shape_cases (k : Pattern) :
    k ∈ tracePatterns ↔
      shape k = (0,4,0) ∨ shape k = (2,0,2) ∨
      shape k = (1,2,1) ∨ shape k = (4,0,0) ∨ shape k = (0,0,4) := by
  revert k
  decide

/-- The quartic Gauss sums give exactly the two finite-character phases
and the Jacobi-square phase appearing in the split-prime trace. -/
theorem split_gauss_phases {F : Type} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : orderOf χ = 4) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    gaussSum (χ^2) ψ ^ 2 = (Fintype.card F : ℂ) ∧
    gaussSum χ ψ * gaussSum (χ^3) ψ = χ (-1) * (Fintype.card F : ℂ) ∧
    gaussSum χ ψ ^ 4 = (Fintype.card F : ℂ)*jacobiSum χ χ^2 := by
  have h₂ : χ^2 ≠ 1 := by
    intro h
    have hh := orderOf_dvd_of_pow_eq_one h
    rw [hχ] at hh
    omega
  have h1 : χ ≠ 1 := by
    intro h
    simp [h] at hχ
  have hQuad : (χ^2).IsQuadratic := by
    apply MulChar.isQuadratic_iff_sq_eq_one.mpr
    rw [← pow_mul, show (2 : ℕ)*2=4 by decide, ← hχ, pow_orderOf_eq_one]
  have hAtNeg : (χ^2) (-1) = 1 := by
    rw [χ.pow_apply' (by decide : (2 : ℕ) ≠ 0), ← map_pow, neg_one_sq, map_one]
  have hG₂ := gaussSum_sq h₂ hQuad hψ
  rw [hAtNeg,one_mul] at hG₂
  have hG₁₃ := gaussSum_mul_gaussSum_pow_orderOf_sub_one h1 hψ
  rw [hχ, show (4 : ℕ)-1=3 by decide] at hG₁₃
  have hJ := jacobiSum_mul_nontrivial (χ := χ) (φ := χ) (by simpa only [pow_two] using h₂) ψ
  rw [← pow_two, ← pow_two] at hJ
  refine ⟨hG₂,hG₁₃,?_⟩
  rw [show (4 : ℕ) = 2*2 by decide,pow_mul,← hJ,mul_pow,hG₂]

private theorem real_imag_fourth (x y : ℚ) :
    (((x : ℂ)+(y : ℂ)*Complex.I)^4).re = ((x^4-6*x^2*y^2+y^4 : ℚ) : ℝ) ∧
    (((x : ℂ)+(y : ℂ)*Complex.I)^4).im = ((4*x*y*(x^2-y^2) : ℚ) : ℝ) := by
  constructor <;>
    push_cast <;>
    simp [pow_succ, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;>
    ring

private theorem zero_imag_iff {x y : ℚ} (h : 4*x*y*(x^2-y^2) = 0) :
    x = 0 ∨ y = 0 ∨ x^2=y^2 := by
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · norm_num at h
      · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (sub_eq_zero.mp h))

/-- Positive rational fourth powers in the Gaussian rationals already have
rational fourth roots. -/
theorem positive_gaussian_fourth_iff {R : ℚ} (hR : 0 < R) :
    (∃ x y : ℚ, ((x : ℂ)+(y : ℂ)*Complex.I)^4 = (R : ℂ)) ↔
    ∃ z : ℚ, R=z^4 := by
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨hRe,hIm⟩ := real_imag_fourth x y
    have he : x^4-6*x^2*y^2+y^4=R := by
      have h' := hRe.symm.trans (congrArg Complex.re h)
      exact_mod_cast h'
    have h0 : 4*x*y*(x^2-y^2)=0 := by
      have h' := hIm.symm.trans (congrArg Complex.im h)
      exact_mod_cast h'
    rcases zero_imag_iff h0 with hx | hy | hs
    · exact ⟨y,by simpa [hx] using he.symm⟩
    · exact ⟨x,by simpa [hy] using he.symm⟩
    · have hh : x^4-6*x^2*y^2+y^4 = -4*x^4 := by
        rw [show y^4 = (y^2)^2 by ring, ← hs]
        ring
      rw [hh] at he
      nlinarith [show 0 ≤ x^4 by positivity]
  · rintro ⟨z,rfl⟩
    exact ⟨z,0,by push_cast; simp⟩

/-- The negative rational fourth-power class in the Gaussian rationals
is precisely minus four times a rational fourth power. -/
theorem negative_gaussian_fourth_iff {R : ℚ} (hR : 0 < R) :
    (∃ x y : ℚ, ((x : ℂ)+(y : ℂ)*Complex.I)^4 = -(R : ℂ)) ↔
    ∃ z : ℚ, R=4*z^4 := by
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨hRe,hIm⟩ := real_imag_fourth x y
    have he : x^4-6*x^2*y^2+y^4= -R := by
      have h' := hRe.symm.trans (congrArg Complex.re h)
      exact_mod_cast h'
    have h0 : 4*x*y*(x^2-y^2)=0 := by
      have h' := hIm.symm.trans (congrArg Complex.im h)
      exact_mod_cast h'
    rcases zero_imag_iff h0 with hx | hy | hs
    · rw [hx] at he
      nlinarith [show 0 ≤ y^4 by positivity]
    · rw [hy] at he
      nlinarith [show 0 ≤ x^4 by positivity]
    · refine ⟨x,?_⟩
      rw [show y^4 = (y^2)^2 by ring, ← hs] at he
      linear_combination he
  · rintro ⟨z,hz⟩
    refine ⟨z,z,?_⟩
    obtain ⟨hRe,hIm⟩ := real_imag_fourth z z
    apply Complex.ext
    · rw [hRe, Complex.neg_re, ← Complex.ofReal_ratCast, Complex.ofReal_re, hz]
      push_cast
      ring
    · rw [hIm, Complex.neg_im, ← Complex.ofReal_ratCast, Complex.ofReal_im]
      simp

end Erdos940SplitProof

namespace Erdos940SplitProof

open Finset Erdos940SplitProofWeights

/-- The coefficient of (p-1)/p² in the normalized zero-target count. -/
noncomputable def primeTrace (a : Fin 4 → ℕ) (p : ℕ) : ℝ :=
  ((count (fun i => (a i : ZMod p)) 0 : ℝ)-(p : ℝ)^3)/((p : ℝ)*((p : ℝ)-1))

end Erdos940SplitProof

namespace Erdos940SplitProof

open Finset Erdos940SplitProofWeights

noncomputable def quadraticComponent (a : Fin 4 → ℕ) (p : ℕ) : ℝ :=
  (jacobiSym ((∏ i, a i : ℕ) : ℤ) p : ℝ)

noncomputable def goodSplitCorrection (B : ℕ) (a : Fin 4 → ℕ) : ℝ :=
  ∑ p ∈ (oddPrimesThrough B).filter (fun p => ¬p ∣ ∏ i, a i ∧ p%4=1),
    (primeTrace a p-quadraticComponent a p)/(p : ℝ)

end Erdos940SplitProof

namespace Erdos940SplitProof

open Finset Complex

/-- Every value of a quartic character is a Gaussian integer. -/
private theorem quartic_value_gaussian {F : Type} [Field F] {χ : MulChar F ℂ}
    (hχ : orderOf χ = 4) (a : F) : ∃ z : GaussianInt, (z : ℂ) = χ a := by
  by_cases ha : a = 0
  · refine ⟨0,?_⟩
    rw [ha,GaussianInt.toComplex_zero,χ.map_nonunit not_isUnit_zero]
  have hUnit : IsUnit a := isUnit_iff_ne_zero.mpr ha
  have hFour : (χ a)^4 = 1 := by
    rw [← χ.pow_apply' (by decide : (4 : ℕ) ≠ 0),← hχ,pow_orderOf_eq_one,
      MulChar.one_apply hUnit]
  have hTwo : ((χ a)^2)^2=1 := by simpa only [← pow_mul, show (2 : ℕ)*2=4 by decide] using hFour
  rcases sq_eq_one_iff.mp hTwo with hz | hz
  · rcases sq_eq_one_iff.mp hz with hp | hm
    · exact ⟨1, by rw [GaussianInt.toComplex_one,hp]⟩
    · refine ⟨-1,?_⟩
      rw [GaussianInt.toComplex_neg,GaussianInt.toComplex_one,hm]
  · have he : (χ a-I)*(χ a+I)=0 := by
      calc
        _ = (χ a)^2-I^2 := by ring
        _ = _ := by rw [hz,I_sq,sub_self]
    rcases mul_eq_zero.mp he with hP | hM
    · refine ⟨⟨0,1⟩,?_⟩
      simpa [GaussianInt.toComplex_def'] using (sub_eq_zero.mp hP).symm
    · refine ⟨⟨0,-1⟩,?_⟩
      have h := eq_neg_of_add_eq_zero_left hM
      simpa [GaussianInt.toComplex_def'] using h.symm

/-- The quartic Jacobi sum is a Gaussian integer of norm equal to the field size. -/
theorem quarticJacobi_gaussian_norm {F : Type} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : orderOf χ = 4)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    ∃ j : GaussianInt, (j : ℂ) = jacobiSum χ χ ∧ j.norm = Fintype.card F := by
  classical
  choose z hz using quartic_value_gaussian hχ
  let j : GaussianInt := ∑ x : F, z x*z (1-x)
  have hj : (j : ℂ) = jacobiSum χ χ := by
    simp only [j,map_sum,map_mul,hz,jacobiSum]
  have hNon : χ ≠ 1 := by
    intro h
    simp [h] at hχ
  let q : ℝ := Fintype.card F
  have hq : 0 < q := by dsimp [q]; exact_mod_cast Fintype.card_pos
  have hG := congrArg norm (split_gauss_phases hχ hψ).2.2
  simp only [norm_pow,norm_mul,Complex.norm_natCast,gaussSum_norm hNon hψ] at hG
  change (Real.sqrt q)^4 = q*‖jacobiSum χ χ‖^2 at hG
  rw [show (4 : ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hq.le,pow_two q] at hG
  have hJ : ‖jacobiSum χ χ‖^2 = q := mul_left_cancel₀ hq.ne' hG.symm
  refine ⟨j,hj,?_⟩
  have hNorm : (j.norm : ℝ) = (Fintype.card F : ℝ) := by
    rw [GaussianInt.intCast_real_norm,hj,normSq_eq_norm_sq,hJ]
  exact_mod_cast hNorm

end Erdos940SplitProof

namespace Erdos940SplitProof

open Complex
open scoped ComplexConjugate

theorem prime_of_prime_gaussian_norm {j : GaussianInt} {p : ℕ} (hp : p.Prime)
    (hj : j.norm = (p : ℤ)) : Prime j := by
  have hjN : j.norm.natAbs = p := by rw [hj,Int.natAbs_natCast]
  apply irreducible_iff_prime.mp
  refine irreducible_iff.mpr ⟨?_,?_⟩
  · intro hu
    have h1 := Zsqrtd.norm_eq_one_iff.mpr hu
    rw [hjN] at h1
    exact hp.ne_one h1
  · intro a b hab
    have hEq : a.norm.natAbs*b.norm.natAbs=p := by
      simpa only [hab,Zsqrtd.norm_mul,Int.natAbs_mul] using hjN
    have haD : a.norm.natAbs ∣ p := ⟨b.norm.natAbs,hEq.symm⟩
    rcases hp.eq_one_or_self_of_dvd _ haD with hOne | hP
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp hOne)
    · right
      apply Zsqrtd.norm_eq_one_iff.mp
      rw [hP] at hEq
      exact mul_left_cancel₀ hp.ne_zero (hEq.trans (mul_one p).symm)

/-- The Jacobi-square phase is precisely the angular factor of a Gaussian
prime of norm p. -/
theorem quarticJacobi_gaussian_prime_phase {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 4)
    {ψ : AddChar (ZMod p) ℂ} (hψ : ψ.IsPrimitive) :
    ∃ j : GaussianInt, Prime j ∧ j.norm = (p : ℤ) ∧ (j : ℂ) = jacobiSum χ χ ∧
      (jacobiSum χ χ)^2/(p : ℂ) = (j : ℂ)/conj (j : ℂ) := by
  obtain ⟨j,hj,hn⟩ := quarticJacobi_gaussian_norm hχ hψ
  rw [ZMod.card] at hn
  have hp := Fact.out (p := p.Prime)
  refine ⟨j,prime_of_prime_gaussian_norm hp hn,hn,hj,?_⟩
  have hEq : (j : ℂ)*conj (j : ℂ) = (p : ℂ) := by
    rw [Complex.mul_conj,← GaussianInt.intCast_complex_norm,hn,Int.cast_natCast]
  have hj0 : (j : ℂ) ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hEq
    exact hp.ne_zero (by exact_mod_cast hEq.symm)
  rw [← hj,← hEq,pow_two,mul_div_mul_left _ _ hj0]

end Erdos940SplitProof

namespace Erdos940SplitProof

open Complex

private noncomputable def quarticLift {F : Type} [Field F]
    (χ : MulChar F ℂ) (hχ : orderOf χ=4) : F →* GaussianInt where
  toFun a := Classical.choose (quartic_value_gaussian hχ a)
  map_one' := by
    apply GaussianInt.toComplex_injective
    rw [GaussianInt.toComplex_one]
    exact (Classical.choose_spec (quartic_value_gaussian hχ 1)).trans (map_one χ)
  map_mul' a b := by
    apply GaussianInt.toComplex_injective
    rw [GaussianInt.toComplex_mul,Classical.choose_spec (quartic_value_gaussian hχ a),
      Classical.choose_spec (quartic_value_gaussian hχ b),
      Classical.choose_spec (quartic_value_gaussian hχ (a*b)),map_mul]

private theorem quarticLift_cast {F : Type} [Field F]
    (χ : MulChar F ℂ) (hχ : orderOf χ=4) (x : F) :
    ((quarticLift χ hχ x : GaussianInt) : ℂ) = χ x :=
  Classical.choose_spec (quartic_value_gaussian hχ x)

end Erdos940SplitProof

namespace Erdos940SplitProof

private theorem quarticLift_zero {F : Type} [Field F] (χ : MulChar F ℂ)
    (hχ : orderOf χ=4) : quarticLift χ hχ 0=0 := by
  apply GaussianInt.toComplex_injective
  rw [quarticLift_cast,GaussianInt.toComplex_zero,χ.map_nonunit not_isUnit_zero]

private noncomputable def quarticTransport {F K : Type} [Field F] [Field K]
    (χ : MulChar F ℂ) (hχ : orderOf χ=4) (ρ : GaussianInt →+* K) : MulChar F K where
  toMonoidHom := ρ.toMonoidHom.comp (quarticLift χ hχ)
  map_nonunit' x hx := by
    have hz : x=0 := by
      by_contra hn
      exact hx (isUnit_iff_ne_zero.mpr hn)
    subst x
    change ρ (quarticLift χ hχ 0) = 0
    rw [quarticLift_zero,map_zero]

/-- Reduction to odd characteristic preserves the order of a quartic
character and reduces its Gaussian Jacobi sum. -/
theorem quarticTransport_data {F K : Type} [Field F] [Fintype F] [Field K]
    (χ : MulChar F ℂ) (hχ : orderOf χ=4) (ρ : GaussianInt →+* K)
    (hK : (-1 : K) ≠ 1) (j : GaussianInt) (hj : (j : ℂ) = jacobiSum χ χ) :
    orderOf (quarticTransport χ hχ ρ) = 4 ∧
      jacobiSum (quarticTransport χ hχ ρ) (quarticTransport χ hχ ρ) = ρ j := by
  classical
  let ξ := quarticTransport χ hχ ρ
  have hξ (x : F) : ξ x = ρ (quarticLift χ hχ x) := rfl
  have hχ4 : χ^4=1 := by rw [← hχ,pow_orderOf_eq_one]
  have hξ4 : ξ^4=1 := by
    ext x
    have hLift : (quarticLift χ hχ (x : F))^4=1 := by
      apply GaussianInt.toComplex_injective
      rw [map_pow,quarticLift_cast,← χ.pow_apply_coe 4 x,hχ4,
        MulChar.one_apply_coe,GaussianInt.toComplex_one]
    rw [ξ.pow_apply_coe 4 x,hξ,← map_pow,hLift,map_one,MulChar.one_apply_coe]
  have hξ2 : ξ^2 ≠ 1 := by
    intro h
    obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hGen : orderOf (χ (g : F)) = 4 := (orderOf_value_generator χ g hg).trans hχ
    have hSq : χ (g : F)^2 = -1 := by
      apply (sq_eq_one_iff.mp ?_).resolve_left
      · intro hn
        have hDiv := orderOf_dvd_of_pow_eq_one hn
        rw [hGen] at hDiv
        omega
      · rw [← pow_mul,show (2 : ℕ)*2=4 by decide,← hGen,pow_orderOf_eq_one]
    have hLiftSq : (quarticLift χ hχ (g : F))^2 = -1 := by
      apply GaussianInt.toComplex_injective
      rw [map_pow,quarticLift_cast,hSq,GaussianInt.toComplex_neg,GaussianInt.toComplex_one]
    have hh := congrArg (fun μ : MulChar F K => μ (g : F)) h
    rw [ξ.pow_apply_coe 2 g,MulChar.one_apply_coe,hξ,← map_pow,hLiftSq,map_neg,map_one] at hh
    exact hK hh
  have hOrd : orderOf ξ = 4 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1) hξ2 hξ4
  have hJ : j = ∑ x : F, quarticLift χ hχ x*quarticLift χ hχ (1-x) := by
    apply GaussianInt.toComplex_injective
    simpa only [jacobiSum,map_sum,map_mul,quarticLift_cast] using hj
  refine ⟨hOrd,?_⟩
  change jacobiSum ξ ξ = ρ j
  simp only [jacobiSum,hJ,map_sum,map_mul,hξ]

end Erdos940SplitProof

namespace Erdos940SplitProof

open Finset

private theorem sum_mod_two_of_midpoint_symmetry {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (f : ZMod p → ZMod 2) (hf : ∀ x, f (1-x)=f x) :
    (∑ x : ZMod p, f x) = f ((2 : ZMod p)⁻¹) := by
  let t := (2 : ZMod p)⁻¹
  have hp := (Fact.out : p.Prime).two_le
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
      ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hT : 2*t=1 := mul_inv_cancel₀ h2
  have hInv (x : ZMod p) : 1-(1-x)=x := by ring
  have hFixed (x : ZMod p) (hx : 1-x=x) : x=t := by
    have hx2 : 2*x=1 := by linear_combination -hx
    exact mul_left_cancel₀ h2 (hx2.trans hT.symm)
  have hMem (x : ZMod p) (hx : x ∈ (univ : Finset (ZMod p)).erase t) :
      1-x ∈ (univ : Finset (ZMod p)).erase t := by
    have hne := (mem_erase.mp hx).1
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    intro h
    apply hne
    linear_combination -h-hT
  have hSum : ∑ x ∈ (univ : Finset (ZMod p)).erase t, f x = 0 := by
    refine sum_involution (fun x _ => 1-x) ?_ ?_ hMem ?_
    · intro x _
      rw [hf,← two_mul,show (2 : ZMod 2)=0 by decide,zero_mul]
    · intro x hx _ he
      exact (mem_erase.mp hx).1 (hFixed _ he)
    · intro x _
      exact hInv x
  rw [← sum_erase_add _ _ (mem_univ t),hSum,zero_add]

/-- A quartic Jacobi sum at an odd prime has odd real part and even
imaginary part, which fixes the angular sign of its primary associate. -/
theorem quarticJacobi_odd_real_even_imag {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ=4) (j : GaussianInt)
    (hj : (j : ℂ) = jacobiSum χ χ) :
    (j.re : ZMod 2)=1 ∧ (j.im : ZMod 2)=0 := by
  classical
  let u := quarticLift χ hχ
  let v (x : ZMod p) := u x*u (1-x)
  let t := (2 : ZMod p)⁻¹
  have ht : 1-t=t := by
    have hp := (Fact.out : p.Prime).two_le
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
        ((ZMod.natCast_eq_zero_iff 2 p).mp h)
    have h := mul_inv_cancel₀ h2
    change 1-(2 : ZMod p)⁻¹=(2 : ZMod p)⁻¹
    linear_combination -h
  have hJ : j = ∑ x, v x := by
    apply GaussianInt.toComplex_injective
    simpa only [jacobiSum,v,u,map_sum,map_mul,quarticLift_cast] using hj
  have hSym (x : ZMod p) : v (1-x)=v x := by
    unfold v
    rw [show 1-(1-x)=x by ring,mul_comm]
  have hT : v t = 1 ∨ v t = -1 := by
    have ht0 : t ≠ 0 := by intro hn; rw [hn,sub_zero] at ht; exact one_ne_zero ht
    have hFour : (χ t)^4 = 1 := by
      rw [← χ.pow_apply' (by decide : (4 : ℕ) ≠ 0),← hχ,pow_orderOf_eq_one,
        MulChar.one_apply (isUnit_iff_ne_zero.mpr ht0)]
    have hTwo : ((χ t)^2)^2=1 := by
      simpa only [← pow_mul,show (2 : ℕ)*2=4 by decide] using hFour
    have hV : (v t : ℂ) = (χ t)^2 := by
      simp only [v,ht,u,GaussianInt.toComplex_mul,quarticLift_cast,pow_two]
    rcases sq_eq_one_iff.mp hTwo with hh | hh
    · exact Or.inl (GaussianInt.toComplex_injective (hV.trans (hh.trans GaussianInt.toComplex_one.symm)))
    · right
      apply GaussianInt.toComplex_injective
      rw [hV,hh,GaussianInt.toComplex_neg,GaussianInt.toComplex_one]
  let reHom : GaussianInt →+ ℤ := { toFun := Zsqrtd.re, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let imHom : GaussianInt →+ ℤ := { toFun := Zsqrtd.im, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hr : (j.re : ZMod 2) = ((v t).re : ZMod 2) := by
    rw [hJ]
    change ((reHom (∑ x, v x) : ℤ) : ZMod 2) = _
    rw [map_sum,Int.cast_sum]
    exact sum_mod_two_of_midpoint_symmetry hp2 _ (fun x => by rw [hSym])
  have hi : (j.im : ZMod 2) = ((v t).im : ZMod 2) := by
    rw [hJ]
    change ((imHom (∑ x, v x) : ℤ) : ZMod 2) = _
    rw [map_sum,Int.cast_sum]
    exact sum_mod_two_of_midpoint_symmetry hp2 _ (fun x => by rw [hSym])
  rcases hT with h | h <;> rw [hr,hi,h] <;> decide

end Erdos940SplitProof

namespace Erdos940SplitProof

open Finset ZMod

private theorem quartic_sq_eq_quadratic {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 4) :
    χ^2 = quadraticComplex (ZMod p) := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  apply (MulChar.eq_iff hg _ _).mpr
  have hG : orderOf (χ (g : ZMod p)) = 4 :=
    (orderOf_value_generator χ g hg).trans hχ
  have hχneg : χ (g : ZMod p)^2 = -1 := by
    apply (sq_eq_one_iff.mp ?_).resolve_left
    · intro h
      have hD := orderOf_dvd_of_pow_eq_one h
      rw [hG] at hD
      omega
    · rw [← pow_mul, show (2 : ℕ)*2=4 by decide, ← hG,pow_orderOf_eq_one]
  have hChar : quadraticComplex (ZMod p) ≠ 1 := by
    apply quadratic_ne_one
    rwa [ringChar_zmod_n]
  have hQneg : quadraticComplex (ZMod p) (g : ZMod p) = -1 := by
    apply (sq_eq_one_iff.mp (quadratic_sq_one g.ne_zero)).resolve_left
    intro h
    apply hChar
    apply (MulChar.eq_iff hg _ _).mpr
    rw [h,MulChar.one_apply_coe]
  rw [χ.pow_apply_coe,hχneg,hQneg]

private theorem quartic_at_neg_one_eq_two {p : ℕ} [Fact p.Prime] (hp : p%4=1)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 4) :
    χ (-1) = (legendreSym p 2 : ℂ) := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hp2 : p ≠ 2 := by omega
  have hPrim : orderOf g = p-1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,Fintype.card_units,ZMod.card]
  have hpRange := (Fact.out : p.Prime).two_le
  have he : (p-1)/2 * 2 = p-1 := by omega
  have he' : (p-1)/2 = 2*((p-1)/4) := by omega
  have hPow : (g : ZMod p)^((p-1)/2) = -1 := by
    have hEq : ((g : ZMod p)^((p-1)/2))^2 = 1 := by
      rw [← pow_mul,he,← hPrim,← Units.val_pow_eq_pow_val,pow_orderOf_eq_one,Units.val_one]
    apply (sq_eq_one_iff.mp hEq).resolve_left
    intro h
    have h' : g^((p-1)/2)=1 := Units.ext h
    have ht := orderOf_dvd_of_pow_eq_one h'
    rw [hPrim] at ht
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) ht
  have hNeg : χ (g : ZMod p)^2 = -1 := by
    have hEqu := quartic_sq_eq_quadratic hp2 hχ
    have hh : quadraticComplex (ZMod p) (g : ZMod p) ≠ 1 := by
      intro h
      have hN := quadratic_ne_one (F := ZMod p) (by rwa [ringChar_zmod_n])
      apply hN
      exact (MulChar.eq_iff hg _ _).2 (h.trans (MulChar.one_apply_coe g).symm)
    rw [← χ.pow_apply_coe,hEqu, (sq_eq_one_iff.mp (quadratic_sq_one g.ne_zero)).resolve_left hh]
  rw [← hPow,map_pow,he',pow_mul,hNeg,legendreSym.at_two hp2,ZMod.χ₈_nat_eq_if_mod_eight]
  have hOdd : p%2 ≠ 0 := by omega
  rw [if_neg hOdd]
  have hCases : p%8=1 ∨ p%8=5 := by omega
  rcases hCases with h1 | h5
  · have hE : Even ((p-1)/4) := by
      use p/8
      omega
    rw [hE.neg_one_pow]
    norm_num [h1]
  · have hE : Odd ((p-1)/4) := by
      use p/8
      omega
    rw [hE.neg_one_pow]
    norm_num [h5]

end Erdos940SplitProof

namespace Erdos940SplitProofReciprocity

open Finset

private theorem factorial_cast_range (p r : ℕ) :
    ((r.factorial : ℕ) : ZMod p) = ∏ i ∈ range r, ((i : ZMod p)+1) := by
  rw [Nat.factorial_eq_prod_range_add_one]
  simp only [Nat.cast_prod,Nat.cast_add,Nat.cast_one]

private theorem half_factorial_square {p m : ℕ} [Fact p.Prime]
    (hp : p=2*m+1) (hm : Even m) :
    (((m.factorial : ℕ) : ZMod p))^2 = -1 := by
  have hReflect (i : ℕ) (hi : i ∈ range m) :
      (((m+i : ℕ) : ZMod p)+1) = -(((m-1-i : ℕ) : ZMod p)+1) := by
    have hlt := mem_range.mp hi
    have hNat : (m+i)+1+((m-1-i)+1)=p := by omega
    have hh := congrArg (fun x : ℕ => (x : ZMod p)) hNat
    simp only [Nat.cast_add,Nat.cast_one,ZMod.natCast_self] at hh
    simpa only [Nat.cast_add] using eq_neg_of_add_eq_zero_left hh
  have hTail : (∏ i ∈ range m, (((m+i : ℕ) : ZMod p)+1)) =
      ((m.factorial : ℕ) : ZMod p) := by
    calc
      _ = ∏ i ∈ range m, ((-1 : ZMod p)*(((m-1-i : ℕ) : ZMod p)+1)) :=
        prod_congr rfl (fun i hi => by rw [hReflect i hi,neg_one_mul])
      _ = _ := by
        rw [prod_mul_distrib,prod_const,card_range,hm.neg_one_pow,one_mul,
          prod_range_reflect (fun i : ℕ => (i : ZMod p)+1) m,← factorial_cast_range]
  have hDouble : (((2*m).factorial : ℕ) : ZMod p) =
      ((m.factorial : ℕ) : ZMod p)^2 := by
    rw [factorial_cast_range,two_mul,prod_range_add,← factorial_cast_range,
      hTail,pow_two]
  have hWilson := ZMod.wilsons_lemma p
  rw [show p-1=2*m by omega,hDouble] at hWilson
  exact hWilson

/-- The representative product for the involution x ↦ 1−x is −2.
It follows from Wilson's theorem and is used to recover the quartic
symbol of two from the Gaussian Jacobi sum. -/
theorem half_jacobi_input_product {p m : ℕ} [Fact p.Prime]
    (hp : p=2*m+1) (hm : Even m) (hmPos : 0 < m) :
    (∏ k ∈ range (m-1), ((k : ZMod p)+2)*(1-((k : ZMod p)+2))) = -2 := by
  let U : ZMod p := ∏ k ∈ range (m-1), ((k : ZMod p)+2)*(1-((k : ZMod p)+2))
  let A : ZMod p := ((m.factorial : ℕ) : ZMod p)
  let B : ZMod p := (((m-1).factorial : ℕ) : ZMod p)
  have hA : A^2=-1 := half_factorial_square hp hm
  have hM : m-1+1=m := by omega
  have hF : A=(m : ZMod p)*B := by
    have h : m.factorial=m*(m-1).factorial := by
      calc
        m.factorial = (m-1+1).factorial := by rw [hM]
        _ = (m-1+1)*(m-1).factorial := Nat.factorial_succ _
        _ = _ := by rw [hM]
    simpa only [A,B,Nat.cast_mul] using congrArg (fun n : ℕ => (n : ZMod p)) h
  have hP : (∏ k ∈ range (m-1), ((k : ZMod p)+2)) = A := by
    calc
      _ = ∏ k ∈ range ((m-1)+1), ((k : ZMod p)+1) := by
        rw [prod_range_succ']
        simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add,mul_one,add_assoc,one_add_one_eq_two]
      _ = _ := by rw [hM,← factorial_cast_range]
  have hmOdd : Odd (m-1) := by
    obtain ⟨t,ht⟩ := hm
    refine ⟨t-1,?_⟩
    omega
  have hU : U=(-1 : ZMod p)*A*B := by
    calc
      U = ∏ k ∈ range (m-1), (-1 : ZMod p)*(((k : ZMod p)+2)*((k : ZMod p)+1)) :=
        prod_congr rfl (fun k _ => by ring)
      _ = _ := by
        rw [prod_mul_distrib,prod_const,card_range,hmOdd.neg_one_pow,prod_mul_distrib,
          hP,← factorial_cast_range]
        change (-1 : ZMod p)*(A*B)=(-1)*A*B
        ring
  have hUM : U*(m : ZMod p)=1 := by
    calc
      _ = (-1 : ZMod p)*(A*((m : ZMod p)*B)) := by rw [hU]; ring
      _ = _ := by rw [← hF,← pow_two,hA,neg_one_mul,neg_neg]
  have hNegTwo : (-2 : ZMod p)*(m : ZMod p)=1 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) hp
    simp only [ZMod.natCast_self,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at h
    linear_combination h
  have hmNe : (m : ZMod p) ≠ 0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt hmPos (by omega)) ((ZMod.natCast_eq_zero_iff m p).mp h)
  exact mul_right_cancel₀ hmNe (hUM.trans hNegTwo.symm)

end Erdos940SplitProofReciprocity

namespace Erdos940SplitProofReciprocity

open Finset

private theorem zmod_sum_eq_sum_range {G : Type*} [AddCommMonoid G] {p : ℕ} [Fact p.Prime]
    (f : ZMod p → G) : (∑ x : ZMod p, f x) = ∑ a ∈ range p, f (a : ZMod p) := by
  let e := (ZMod.finEquiv p).toEquiv
  have hE (a : Fin p) : (a.val : ZMod p) = e a := by
    have hVal : (e a).val=a.val := by
      cases p with
      | zero => exact Fin.elim0 a
      | succ p => rfl
    rw [← hVal,ZMod.natCast_zmod_val]
  rw [← Fin.sum_univ_eq_sum_range (fun a : ℕ => f (a : ZMod p)) p]
  exact (Fintype.sum_equiv e (fun a => f (a.val : ZMod p)) f
    (fun a => congrArg f (hE a))).symm

/-- Pairing x with 1−x leaves one midpoint and one copy of each
representative in the interval from two to the lower half. -/
theorem pair_half_jacobi_sum {G : Type*} [AddCommMonoid G] {p m : ℕ} [Fact p.Prime]
    (hp : p=2*m+1) (hm : 0 < m) (f : ZMod p → G)
    (h0 : f 0=0) (hf : ∀ x, f (1-x)=f x) :
    (∑ x : ZMod p, f x) = f ((m : ZMod p)+1)+2 •
      (∑ k ∈ range (m-1), f ((k : ZMod p)+2)) := by
  let F (a : ℕ) := f (a : ZMod p)
  let R := ∑ k ∈ range (m-1), f ((k : ZMod p)+2)
  have h1 : f 1=0 := by simpa [h0] using hf 0
  have hBelow : ∑ i ∈ range (m+1), F i = R := by
    have h : m+1 = 2+(m-1) := by omega
    conv_lhs => rw [h,sum_range_add]
    simp only [sum_range_succ,range_one,sum_singleton,F,Nat.cast_zero,Nat.cast_one,h0,h1,zero_add]
    unfold R
    apply sum_congr rfl
    intro k _
    rw [Nat.cast_add,Nat.cast_ofNat,add_comm]
  have hAbove : ∑ k ∈ range (m-1), F (m+2+k) = R := by
    rw [← sum_range_reflect (fun k => F (m+2+k)) (m-1)]
    apply sum_congr rfl
    intro k hk
    have hBounds := mem_range.mp hk
    have hNat : (m+2+(m-1-1-k))+(k+2)=p+1 := by omega
    have hCast := congrArg (fun a : ℕ => (a : ZMod p)) hNat
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,ZMod.natCast_self,zero_add] at hCast
    have hArg : ((m+2+(m-1-1-k) : ℕ) : ZMod p) = 1-((k : ZMod p)+2) := by
      apply eq_sub_of_add_eq
      push_cast
      exact hCast
    change f ((m+2+(m-1-1-k) : ℕ) : ZMod p) = f ((k : ZMod p)+2)
    rw [hArg,hf]
  rw [zmod_sum_eq_sum_range]
  change (∑ x ∈ range p, F x)=_
  have h : p=(m+2)+(m-1) := by omega
  rw [congrArg range h,sum_range_add,hAbove,show m+2=(m+1)+1 by omega,sum_range_succ,hBelow]
  simp only [F,Nat.cast_add,Nat.cast_one,two_nsmul,R]
  ac_rfl

end Erdos940SplitProofReciprocity

namespace Erdos940SplitProofReciprocity

open Finset Complex

private abbrev gaussianI : GaussianInt := Zsqrtd.sqrtd

private def negativeRoot (z : GaussianInt) : ℤ := if z=(-1 : GaussianInt) then 1 else 0
private def imaginaryRoot (z : GaussianInt) : ℤ := if z.re=0 then 1 else 0

private theorem gaussian_fourth_root_cases (z : GaussianInt) (hz : z^4=1) :
    z=1 ∨ z=-1 ∨ z=gaussianI ∨ z=-gaussianI := by
  have hi : gaussianI^2=(-1 : GaussianInt) := by rw [pow_two]; exact Zsqrtd.dmuld
  have hs : (z^2)^2=1 := by simpa only [← pow_mul,show (2 : ℕ)*2=4 by decide] using hz
  rcases sq_eq_one_iff.mp hs with h | h
  · rcases sq_eq_one_iff.mp h with hp | hm
    · exact Or.inl hp
    · exact Or.inr (Or.inl hm)
  · have he : (z-gaussianI)*(z+gaussianI)=0 := by
      calc
        _ = z^2-gaussianI^2 := by ring
        _ = _ := by rw [h,hi,sub_self]
    rcases mul_eq_zero.mp he with hp | hm
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp hp)))
    · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hm)))

private theorem root_count_identities (z : GaussianInt) (hz : z^4=1) :
    z.re=1-2*negativeRoot z-imaginaryRoot z ∧
      (z^2).re=1-2*imaginaryRoot z := by
  rcases gaussian_fourth_root_cases z hz with h | h | h | h <;> rw [h] <;> decide

private theorem root_from_count (z : GaussianInt) (hz : z^4=1) :
    (z : ℂ)=(-1 : ℂ)^(negativeRoot z)*I^z.im := by
  have hi : (gaussianI : ℂ)=I := by
    change ((⟨0,1⟩ : GaussianInt) : ℂ)=I
    rw [GaussianInt.toComplex_def']
    simp
  rcases gaussian_fourth_root_cases z hz with h | h | h | h
  · rw [h,GaussianInt.toComplex_one,show negativeRoot (1 : GaussianInt)=0 by decide]
    simp
  · rw [h,GaussianInt.toComplex_neg,GaussianInt.toComplex_one,
      show negativeRoot (-1 : GaussianInt)=1 by decide]
    simp
  · rw [h,hi,show negativeRoot gaussianI=0 by decide]
    simp
  · rw [h,GaussianInt.toComplex_neg,hi,show negativeRoot (-gaussianI)=0 by decide]
    simp [inv_I]

private theorem prod_zpow_eq_zpow_sum' {ι : Type*} (s : Finset ι) {v : ℂ} (hv : v≠0)
    (f : ι → ℤ) : (∏ i ∈ s, v^(f i))=v^(∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi,sum_insert hi,ih,zpow_add₀ hv]

/-- Real and imaginary coordinates of a half-Jacobi sum recover the
product of its quartic roots. -/
theorem root_product_from_counts {ι : Type*} (s : Finset ι) (v : ι → GaussianInt)
    (hV : ∀ i ∈ s, (v i)^4=1) :
    let A := ∑ i ∈ s, (v i).re
    let B := ∑ i ∈ s, (v i).im
    let C := ∑ i ∈ s, ((v i)^2).re
    let d := ∑ i ∈ s, negativeRoot (v i)
    4*d = (s.card : ℤ)+C-2*A ∧
      (∏ i ∈ s, (v i : ℂ))=(-1 : ℂ)^d*I^B := by
  intro A B C d
  let j := ∑ i ∈ s, imaginaryRoot (v i)
  have hA : A=(s.card : ℤ)-2*d-j := by
    calc
      A = ∑ i ∈ s, (1-2*negativeRoot (v i)-imaginaryRoot (v i)) :=
        sum_congr rfl fun i hi => (root_count_identities (v i) (hV i hi)).1
      _ = _ := by simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum,d,j]
  have hC : C=(s.card : ℤ)-2*j := by
    calc
      C = ∑ i ∈ s, (1-2*imaginaryRoot (v i)) :=
        sum_congr rfl fun i hi => (root_count_identities (v i) (hV i hi)).2
      _ = _ := by simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum,j]
  refine ⟨by omega,?_⟩
  calc
    _ = ∏ i ∈ s, ((-1 : ℂ)^(negativeRoot (v i))*I^(v i).im) :=
      prod_congr rfl fun i hi => root_from_count (v i) (hV i hi)
    _ = _ := by
      rw [prod_mul_distrib,prod_zpow_eq_zpow_sum' _ (by norm_num : (-1 : ℂ) ≠ 0),
        prod_zpow_eq_zpow_sum' _ I_ne_zero]

end Erdos940SplitProofReciprocity

namespace Erdos940SplitProofReciprocity

private theorem square_mod_sixteen (x : ℤ) : x^2 ≡ (x%8)^2 [ZMOD 16] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-((x/8)*(x%8+4*(x/8))),?_⟩
  have he : x = x%8+8*(x/8) := by omega
  conv_lhs => enter [2,1]; rw [he]
  ring

/-- The negative-root count in the half-Jacobi product is even. -/
theorem negative_half_count_data (a b m ε d : ℤ)
    (hb : Even b) (hm : Even m)
    (hε : ε = if m%4=0 then 1 else -1)
    (hNorm : a^2+b^2=2*m+1) (hCount : 4*d=m-2-a+ε) :
    Even d ∧ a%4=3 ∧ b%4=m%4 := by
  obtain ⟨b₀,hb₀⟩ := hb
  obtain ⟨m₀,hm₀⟩ := hm
  have hAr : a%8=3 ∨ a%8=7 := by
    by_cases h0 : m%4=0
    · rw [if_pos h0] at hε
      omega
    · rw [if_neg h0] at hε
      omega
  have hBr : b%8=0 ∨ b%8=2 ∨ b%8=4 ∨ b%8=6 := by omega
  have hMr : m%8=0 ∨ m%8=2 ∨ m%8=4 ∨ m%8=6 := by omega
  have hN := (square_mod_sixteen a).add (square_mod_sixteen b)
  rw [hNorm] at hN
  have hTm : (2*m+1) ≡ (2*(m%8)+1) [ZMOD 16] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(m/8),?_⟩
    omega
  have hMod := hN.symm.trans hTm
  change (((a%8)^2+(b%8)^2)%16)=(2*(m%8)+1)%16 at hMod
  have hε' : ε=if (m%8)%4=0 then 1 else -1 := by
    rw [hε,show (m%8)%4=m%4 by omega]
  have ha4 : a%4=3 := by omega
  suffices H : d=d/2+d/2 ∧ b%4=m%4 from ⟨⟨d/2,H.1⟩,ha4,H.2⟩
  rcases hAr with ha | ha <;> rcases hBr with hb | hb | hb | hb <;>
    rcases hMr with hm | hm | hm | hm <;>
    norm_num [ha,hb,hm] at hMod <;> norm_num [hm] at hε' <;> omega

theorem negative_half_count_even (a b m ε d : ℤ)
    (hb : Even b) (hm : Even m)
    (hε : ε = if m%4=0 then 1 else -1)
    (hNorm : a^2+b^2=2*m+1) (hCount : 4*d=m-2-a+ε) :
    Even d := (negative_half_count_data a b m ε d hb hm hε hNorm hCount).1

end Erdos940SplitProofReciprocity

namespace Erdos940SplitProof

open Finset Complex Erdos940SplitProofReciprocity

private theorem lift_pow_four_of_isUnit {F : Type} [Field F] {χ : MulChar F ℂ}
    (hχ : orderOf χ=4) {x : F} (hx : IsUnit x) :
    (quarticLift χ hχ x)^4=1 := by
  apply GaussianInt.toComplex_injective
  have hχ4 : χ^4=1 := by rw [← hχ,pow_orderOf_eq_one]
  rw [map_pow,quarticLift_cast,← χ.pow_apply' (by decide : (4 : ℕ) ≠ 0),hχ4,
    MulChar.one_apply hx,GaussianInt.toComplex_one]

/-- The representative product and the two half-Jacobi sums give an
explicit supplementary formula for the quartic symbol of two. -/
theorem quartic_at_two_from_jacobi {p m : ℕ} [Fact p.Prime]
    (hp : p=2*m+1) (hm : Even m) (hmPos : 0 < m) (hp1 : p%4=1)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ=4)
    (j : GaussianInt) (hj : (j : ℂ)=jacobiSum χ χ) :
    let ε := (quarticLift χ hχ (-1 : ZMod p)).re
    χ (2 : ZMod p)= (ε : ℂ)*(-1 : ℂ)^(((m : ℤ)-2-j.re+ε)/4)*I^(j.im/2) ∧
      (4 : ℤ) ∣ (m : ℤ)-2-j.re+ε ∧ Even j.im := by
  classical
  let u := quarticLift χ hχ
  let v (x : ZMod p) := u x*u (1-x)
  let t : ZMod p := (m : ZMod p)+1
  let ε := (u (-1 : ZMod p)).re
  let S := range (m-1)
  let X (k : ℕ) : ZMod p := (k : ZMod p)+2
  let A := ∑ k ∈ S, (v (X k)).re
  let B := ∑ k ∈ S, (v (X k)).im
  let C := ∑ k ∈ S, ((v (X k))^2).re
  let d := ∑ k ∈ S, negativeRoot (v (X k))
  let reHom : GaussianInt →+ ℤ :=
    { toFun := Zsqrtd.re, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let imHom : GaussianInt →+ ℤ :=
    { toFun := Zsqrtd.im, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hV (x : ZMod p) : (v x : ℂ)=χ x*χ (1-x) := by
    simp only [v,u,GaussianInt.toComplex_mul,quarticLift_cast]
  have hv0 : v 0=0 := by
    simp [v,u,quarticLift_zero]
  have hvSym (x : ZMod p) : v (1-x)=v x := by
    unfold v
    rw [show 1-(1-x)=x by ring,mul_comm]
  have hPrime2 : p ≠ 2 := by omega
  have hχ4 : χ^4=1 := by rw [← hχ,pow_orderOf_eq_one]
  have hχqSq : (χ^2)^2=1 := by rwa [← pow_mul]
  have hχqNe : χ^2≠1 := by
    intro h
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [hχ] at hd
    omega
  have hχnegSq : (χ (-1 : ZMod p))^2=1 := by rw [← map_pow,neg_one_sq,map_one]
  have hχtwo : (χ (2 : ZMod p))^2=χ (-1 : ZMod p) := by
    rw [← χ.pow_apply' (by decide : (2 : ℕ) ≠ 0),quartic_sq_eq_quadratic hPrime2 hχ,
      quadratic_apply,quartic_at_neg_one_eq_two hp1 hχ,legendreSym]
    push_cast
    rfl
  have ht2 : (2 : ZMod p)*t=1 := by
    have hh := congrArg (fun n : ℕ => (n : ZMod p)) hp
    simp only [ZMod.natCast_self,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at hh
    dsimp only [t]
    linear_combination -hh
  have ht : 1-t=t := by linear_combination -ht2
  have htV : v t=u (-1) := by
    apply GaussianInt.toComplex_injective
    rw [hV,ht,← pow_two,quarticLift_cast]
    have h := congrArg (fun z : ℂ => z^2) (show χ t*χ (2 : ZMod p)=1 by
      rw [← map_mul,mul_comm,ht2,map_one])
    simp only [mul_pow,one_pow,hχtwo] at h
    rw [pow_two] at hχnegSq
    exact mul_right_cancel₀ (show χ (-1 : ZMod p) ≠ 0 from
      fun hz => by rw [hz,zero_mul] at hχnegSq; exact zero_ne_one hχnegSq)
      (h.trans hχnegSq.symm)
  have hε : χ (-1 : ZMod p) = (ε : ℂ) := by
    rcases sq_eq_one_iff.mp hχnegSq with h | h
    · have hu : u (-1)=1 := GaussianInt.toComplex_injective
        ((quarticLift_cast χ hχ _).trans (h.trans GaussianInt.toComplex_one.symm))
      rw [h,show ε=1 from by dsimp only [ε]; rw [hu]; rfl,Int.cast_one]
    · have hu : u (-1)=-1 := by
        apply GaussianInt.toComplex_injective
        rw [quarticLift_cast,h,GaussianInt.toComplex_neg,GaussianInt.toComplex_one]
      rw [h,show ε=-1 from by dsimp only [ε]; rw [hu]; rfl,Int.cast_neg,Int.cast_one]
  have htIm : (v t).im=0 := by
    rw [htV]
    have hc : ((u (-1) : GaussianInt) : ℂ) = (ε : ℂ) := (quarticLift_cast χ hχ _).trans hε
    have hh := congrArg Complex.im hc
    simpa only [← GaussianInt.intCast_im,Complex.intCast_im,Int.cast_eq_zero] using hh
  have htSq : (v t)^2=1 := by
    apply GaussianInt.toComplex_injective
    rw [map_pow,htV,quarticLift_cast,hχnegSq,GaussianInt.toComplex_one]

  have hJ : j = ∑ x, v x := by
    apply GaussianInt.toComplex_injective
    simpa only [jacobiSum,map_sum,hV] using hj
  have hPair := pair_half_jacobi_sum hp hmPos v hv0 hvSym
  change (∑ x, v x)=v t+2 • ∑ k ∈ S, v (X k) at hPair
  have hRe : j.re=ε+2*A := by
    have h := congrArg reHom (hJ.trans hPair)
    simp only [map_add,map_nsmul,map_sum] at h
    change j.re = (v t).re+2 • A at h
    rw [htV,two_nsmul] at h
    change j.re = ε+(A+A) at h
    omega
  have hIm : j.im=2*B := by
    have h := congrArg imHom (hJ.trans hPair)
    simp only [map_add,map_nsmul,map_sum] at h
    change j.im = (v t).im+2 • B at h
    rw [htIm,zero_add,two_nsmul] at h
    omega

  have hQuadJ : (∑ x, (v x)^2) = (-1 : GaussianInt) := by
    apply GaussianInt.toComplex_injective
    have hInv : (χ^2)⁻¹=χ^2 := inv_eq_of_mul_eq_one_right (by rwa [← pow_two])
    have hQ := jacobiSum_nontrivial_inv hχqNe
    rw [hInv,χ.pow_apply' (by decide : (2 : ℕ) ≠ 0),hχnegSq] at hQ
    simpa only [jacobiSum,χ.pow_apply' (by decide : (2 : ℕ) ≠ 0),
      map_sum,map_pow,hV,mul_pow,GaussianInt.toComplex_neg,GaussianInt.toComplex_one] using hQ
  have hQuadPair := pair_half_jacobi_sum hp hmPos (fun x => (v x)^2)
    (by rw [hv0,zero_pow (by decide : (2 : ℕ) ≠ 0)]) (fun x => by rw [hvSym])
  change (∑ x, (v x)^2)=(v t)^2+2 • ∑ k ∈ S, (v (X k))^2 at hQuadPair
  have hC : C=-1 := by
    have h := congrArg reHom (hQuadJ.symm.trans hQuadPair)
    rw [htSq,map_add,map_nsmul,map_sum,two_nsmul] at h
    change (-1 : ℤ)=1+(C+C) at h
    omega

  have hRoot (k : ℕ) (hk : k ∈ S) : (v (X k))^4=1 := by
    have hk' : k < m-1 := mem_range.mp hk
    have hN (a : ℕ) (ha : 0 < a) (hb : a < p) : (a : ZMod p) ≠ 0 :=
      fun h => (Nat.not_dvd_of_pos_of_lt ha hb) ((ZMod.natCast_eq_zero_iff a p).mp h)
    have hX : X k ≠ 0 := by
      simpa only [X,Nat.cast_add,Nat.cast_ofNat] using hN (k+2) (by omega) (by omega)
    have hY : 1-X k ≠ 0 := by
      have hh : 1-X k = -((k+1 : ℕ) : ZMod p) := by unfold X; push_cast; ring
      rw [hh]
      exact neg_ne_zero.mpr (hN (k+1) (by omega) (by omega))
    unfold v u
    rw [mul_pow,lift_pow_four_of_isUnit hχ (isUnit_iff_ne_zero.mpr hX),
      lift_pow_four_of_isUnit hχ (isUnit_iff_ne_zero.mpr hY),one_mul]
  have hCounts := root_product_from_counts S (fun k => v (X k)) hRoot
  change 4*d=(S.card : ℤ)+C-2*A ∧
    (∏ k ∈ S, (v (X k) : ℂ))=(-1 : ℂ)^d*I^B at hCounts
  have hDq : d = ((m : ℤ)-2-j.re+ε)/4 := by
    have hd := hCounts.1
    simp only [S,card_range,Int.natCast_sub (show 1 ≤ m by omega),Int.natCast_one] at hd
    omega
  have hBq : B=j.im/2 := by omega
  have hProd : (∏ k ∈ S, (v (X k) : ℂ)) = χ (-2 : ZMod p) := by
    simp_rw [hV,← map_mul]
    rw [← map_prod]
    exact congrArg χ (half_jacobi_input_product hp hm hmPos)
  have hP := hProd.symm.trans hCounts.2
  rw [show (-2 : ZMod p)=(-1)*2 by ring,map_mul,hε] at hP
  change (χ (2 : ZMod p)=(ε : ℂ)*(-1 : ℂ)^(((m : ℤ)-2-j.re+ε)/4)*I^(j.im/2)) ∧
    (4 : ℤ) ∣ (m : ℤ)-2-j.re+ε ∧ Even j.im
  refine ⟨?_,⟨d,?_⟩,⟨B,?_⟩⟩
  · rw [← hDq,← hBq,mul_assoc,← hP,← mul_assoc,← pow_two,← hε,hχnegSq,one_mul]
  · have hd := hCounts.1
    simp only [S,card_range,Int.natCast_sub (show 1 ≤ m by omega),Int.natCast_one] at hd
    omega
  · omega

end Erdos940SplitProof

namespace Erdos940SplitProof

open Complex Erdos940SplitProofReciprocity

private theorem quartic_sign_from_half_mod_four {p m : ℕ} [Fact p.Prime]
    (hp : p=2*m+1) (hm : Even m) (hp1 : p%4=1)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ=4) :
    (quarticLift χ hχ (-1 : ZMod p)).re =
      if (m : ℤ)%4=0 then 1 else -1 := by
  let ε := (quarticLift χ hχ (-1 : ZMod p)).re
  have hp2 : p≠2 := by omega
  have hc := (quarticLift_cast χ hχ (-1 : ZMod p)).trans (quartic_at_neg_one_eq_two hp1 hχ)
  have hre : ε = legendreSym p 2 := by
    have hh := congrArg Complex.re hc
    simp only [← GaussianInt.intCast_re,Complex.intCast_re] at hh
    change (ε : ℝ) = (legendreSym p 2 : ℝ) at hh
    exact_mod_cast hh
  change ε = _
  rw [hre,legendreSym.at_two hp2,ZMod.χ₈_nat_eq_if_mod_eight]
  have hpOdd : p%2≠0 := by omega
  rw [if_neg hpOdd]
  obtain ⟨k,hk⟩ := hm
  by_cases h0 : (m : ℤ)%4=0
  · have he : p%8=1 := by omega
    simp [h0,he]
  · have he : p%8=5 := by omega
    simp [h0,he]

/-- The four-valued symbol of two can be read from the imaginary
coordinate of the unnormalized Gaussian Jacobi sum and p modulo eight. -/
theorem quartic_at_two_simplified {p m : ℕ} [Fact p.Prime]
    (hp : p=2*m+1) (hm : Even m) (hmPos : 0 < m) (hp1 : p%4=1)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ=4)
    (j : GaussianInt) (hj : (j : ℂ)=jacobiSum χ χ) (hN : j.norm=(p : ℤ)) :
    χ (2 : ZMod p)=
      ((((if (m : ℤ)%4=0 then 1 else -1) : ℤ) : ℂ))*I^(j.im/2) := by
  have h := quartic_at_two_from_jacobi hp hm hmPos hp1 hχ j hj
  let ε := (quarticLift χ hχ (-1 : ZMod p)).re
  change (χ (2 : ZMod p)= (ε : ℂ)*(-1 : ℂ)^(((m : ℤ)-2-j.re+ε)/4)*I^(j.im/2)) ∧
      (4 : ℤ) ∣ (m : ℤ)-2-j.re+ε ∧ Even j.im at h
  have hε : ε = if (m : ℤ)%4=0 then 1 else -1 := quartic_sign_from_half_mod_four hp hm hp1 hχ
  have hEvenM : Even ((m : ℕ) : ℤ) := by exact_mod_cast hm
  have hNorm : j.re^2+j.im^2=2*(m : ℤ)+1 := by
    have hh : (j.norm : ℤ)=2*(m : ℤ)+1 := by rw [hN,hp]; push_cast; ring
    rw [Zsqrtd.norm_def] at hh
    linear_combination hh
  obtain ⟨d,hd⟩ := h.2.1
  have hEvenD := negative_half_count_even j.re j.im m ε d h.2.2 hEvenM hε hNorm hd.symm
  have hdEq : ((m : ℤ)-2-j.re+ε)/4=d := by omega
  have hSign : (-1 : ℂ)^d=1 := hEvenD.neg_one_zpow
  rw [h.1,hdEq,hSign,mul_one,hε]

end Erdos940SplitProof

namespace Erdos940SplitProofReciprocity

open Complex

private abbrev GaussianModEight := QuadraticAlgebra (ZMod 8) (-1) 0
private abbrev RootCode := WithZero (Multiplicative (ZMod 4))

/-- The imaginary coordinate of the primary associate, computed modulo eight. -/
private def primaryImaginary (z : GaussianModEight) : ZMod 8 :=
  if z.re.val%2=1 then
    if (z.re+z.im).val%4=1 then z.im else -z.im
  else
    if (z.im-z.re).val%4=1 then -z.re else z.re

private def twoCode (z : GaussianModEight) : RootCode :=
  if z.re.val%2=z.im.val%2 then 0
  else ↑(Multiplicative.ofAdd (-( ((primaryImaginary z).val/2 : ℕ) : ZMod 4)))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 20000 in
private theorem twoCode_mul_coordinates :
    ∀ a b c d : ZMod 8, twoCode ((⟨a,b⟩ : GaussianModEight)*⟨c,d⟩) =
      twoCode ⟨a,b⟩ * twoCode ⟨c,d⟩ := by decide

private theorem twoCode_mul (z w : GaussianModEight) : twoCode (z*w)=twoCode z*twoCode w := by
  rcases z with ⟨a,b⟩
  rcases w with ⟨c,d⟩
  exact twoCode_mul_coordinates a b c d

private theorem gaussianModEight_norm_coprime :
    ∀ a b : ZMod 8, a.val%2 ≠ b.val%2 →
      ((⟨a,b⟩ : GaussianModEight).norm.val).Coprime 8 := by decide

private theorem twoCode_nonunit (z : GaussianModEight) (hz : ¬ IsUnit z) : twoCode z=0 := by
  unfold twoCode
  split
  · rfl
  · next h =>
    exfalso
    apply hz
    apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    have hN := gaussianModEight_norm_coprime z.re z.im h
    rw [← ZMod.natCast_zmod_val (z.norm)]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hN

private noncomputable def rootCodeToComplex : RootCode →*₀ ℂ :=
  WithZero.lift' (AddChar.zmodChar 4 (show I^4=1 by rw [show (4 : ℕ)=2*2 by decide,pow_mul,I_sq,neg_one_sq])).toMonoidHom

/-- The character predicted by the supplementary formula for the rational
numerator two is a multiplicative character of Gaussian period eight. -/
noncomputable def twoPeriodicCharacter : MulChar GaussianModEight ℂ where
  toFun z := rootCodeToComplex (twoCode z)
  map_one' := by rw [show twoCode (1 : GaussianModEight)=1 by decide,map_one]
  map_mul' z w := by rw [twoCode_mul,map_mul]
  map_nonunit' z hz := by rw [twoCode_nonunit z hz,map_zero]

end Erdos940SplitProofReciprocity

namespace Erdos940SplitProofReciprocity

open Complex

private theorem I_pow_four : I^4=1 := by
  rw [show (4 : ℕ)=2*2 by decide,pow_mul,I_sq,neg_one_sq]

private theorem I_zpow_mod_four (n : ℤ) : I^n=I^(n%4) := by
  have hEq : n=4*(n/4)+n%4 := by omega
  conv_lhs => rw [hEq]
  rw [zpow_add₀ I_ne_zero,zpow_mul,show I^(4 : ℤ)=1 by exact I_pow_four,one_zpow,one_mul]

private theorem raw_twoCode_formula :
    ∀ a b : ZMod 8, a.val%4=3 → b.val%2=0 →
      twoCode (⟨a,b⟩ : GaussianModEight) =
        ↑(Multiplicative.ofAdd (((b.val/2+(if b.val%4=0 then 0 else 2) : ℕ) : ZMod 4))) := by
  decide

private theorem half_imaginary_from_residue (b : ℤ) :
    I^(b/2) = I^((b : ZMod 8).val/2) := by
  rw [I_zpow_mod_four,← zpow_natCast]
  congr 1
  rw [Int.natCast_ediv,ZMod.val_intCast]
  omega

/-- On the parity classes of a Gaussian Jacobi sum the finite character
agrees with the direct half-Jacobi formula. -/
theorem twoPeriodicCharacter_jacobi_coordinates (a b m : ℤ)
    (ha : a%4=3) (hb : Even b) (hbm : b%4=m%4) :
    twoPeriodicCharacter (⟨(a : ZMod 8),(b : ZMod 8)⟩ : GaussianModEight) =
      (((if m%4=0 then 1 else -1) : ℤ) : ℂ)*I^(b/2) := by
  have haV : (a : ZMod 8).val%4=3 := by
    have h := ZMod.val_intCast (n := 8) a
    omega
  have hbV : (b : ZMod 8).val%2=0 := by
    obtain ⟨c,hc⟩ := hb
    have h := ZMod.val_intCast (n := 8) b
    omega
  have hd : (b : ZMod 8).val%4 = 0 ↔ m%4=0 := by
    have h := ZMod.val_intCast (n := 8) b
    omega
  rw [half_imaginary_from_residue]
  change rootCodeToComplex (twoCode ⟨(a : ZMod 8),(b : ZMod 8)⟩)=_
  rw [raw_twoCode_formula _ _ haV hbV]
  let k := (b : ZMod 8).val/2+(if (b : ZMod 8).val%4=0 then 0 else 2)
  change AddChar.zmodChar 4 I_pow_four (k : ZMod 4) = _
  rw [AddChar.zmodChar_apply']
  by_cases h : m%4=0
  · have h' := hd.mpr h
    simp [k,h,h']
  · have h' : ¬ (b : ZMod 8).val%4=0 := fun hh => h (hd.mp hh)
    simp only [k,h,h',if_false,pow_add,I_sq,Int.cast_neg,Int.cast_one]
    ring

end Erdos940SplitProofReciprocity

namespace Erdos940SplitProofReciprocity

open Complex

theorem twoPeriodicCharacter_neg_one : twoPeriodicCharacter (-1 : GaussianModEight) = 1 := by
  change rootCodeToComplex (twoCode (-1 : GaussianModEight)) = 1
  rw [show twoCode (-1 : GaussianModEight) = 1 by decide, map_one]

theorem twoPeriodicCharacter_imaginary :
    twoPeriodicCharacter (⟨0,1⟩ : GaussianModEight) = 1 := by
  change rootCodeToComplex (twoCode ⟨0,1⟩) = 1
  rw [show twoCode (⟨0,1⟩ : GaussianModEight) = 1 by decide, map_one]

theorem twoPeriodicCharacter_witness :
    twoPeriodicCharacter (⟨1,2⟩ : GaussianModEight) = I := by
  change rootCodeToComplex (twoCode ⟨1,2⟩) = I
  rw [show twoCode (⟨1,2⟩ : GaussianModEight) = ↑(Multiplicative.ofAdd (1 : ZMod 4)) by decide]
  exact pow_one I

end Erdos940SplitProofReciprocity

namespace Erdos940SplitProof

open Complex Erdos940SplitProofReciprocity

/-- The supplementary character modulo eight represents the quartic
symbol of two on every Gaussian Jacobi sum in the chosen orientation. -/
theorem quartic_at_two_periodic {p : ℕ} [Fact p.Prime] (hp1 : p%4=1)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ=4)
    (j : GaussianInt) (hj : (j : ℂ)=jacobiSum χ χ) (hN : j.norm=(p : ℤ)) :
    χ (2 : ZMod p) = twoPeriodicCharacter
      (⟨(j.re : ZMod 8), (j.im : ZMod 8)⟩ : QuadraticAlgebra (ZMod 8) (-1) 0) := by
  let m := (p-1)/2
  have hPrime := Fact.out (p := p.Prime)
  have hp : p=2*m+1 := by dsimp [m]; omega
  have hm : Even m := by use m/2; omega
  have hmPos : 0 < m := by have := hPrime.two_le; dsimp [m]; omega
  have h := quartic_at_two_from_jacobi hp hm hmPos hp1 hχ j hj
  let ε := (quarticLift χ hχ (-1 : ZMod p)).re
  have hε : ε = if (m : ℤ)%4=0 then 1 else -1 :=
    quartic_sign_from_half_mod_four hp hm hp1 hχ
  have hEvenM : Even (m : ℤ) := by exact_mod_cast hm
  have hNorm : j.re^2+j.im^2=2*(m : ℤ)+1 := by
    have hh : (j.norm : ℤ)=2*(m : ℤ)+1 := by rw [hN,hp]; push_cast; ring
    rw [Zsqrtd.norm_def] at hh
    linear_combination hh
  obtain ⟨d,hd⟩ := h.2.1
  have hCoords := negative_half_count_data j.re j.im m ε d
    h.2.2 hEvenM hε hNorm hd.symm
  rw [quartic_at_two_simplified hp hm hmPos hp1 hχ j hj hN,
    twoPeriodicCharacter_jacobi_coordinates j.re j.im m hCoords.2.1 h.2.2 hCoords.2.2]

end Erdos940SplitProof

namespace Erdos940SplitProof

open Complex Erdos940SplitProofReciprocity

/-- The square of the supplementary character is the sign character
on the Gaussian Jacobi sums of the split primes. -/
theorem quartic_at_neg_one_periodic {p : ℕ} [Fact p.Prime] (hp1 : p%4=1)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ=4)
    (j : GaussianInt) (hj : (j : ℂ)=jacobiSum χ χ) (hN : j.norm=(p : ℤ)) :
    χ (-1 : ZMod p) = (twoPeriodicCharacter
      (⟨(j.re : ZMod 8), (j.im : ZMod 8)⟩ : QuadraticAlgebra (ZMod 8) (-1) 0))^2 := by
  let m := (p-1)/2
  have hPrime := Fact.out (p := p.Prime)
  have hp : p=2*m+1 := by dsimp [m]; omega
  have hm : Even m := by use m/2; omega
  have hmPos : 0 < m := by have := hPrime.two_le; dsimp [m]; omega
  have h := quartic_at_two_from_jacobi hp hm hmPos hp1 hχ j hj
  let ε := (quarticLift χ hχ (-1 : ZMod p)).re
  have hε : ε = if (m : ℤ)%4=0 then 1 else -1 :=
    quartic_sign_from_half_mod_four hp hm hp1 hχ
  have hEvenM : Even (m : ℤ) := by exact_mod_cast hm
  have hNorm : j.re^2+j.im^2=2*(m : ℤ)+1 := by
    have hh : (j.norm : ℤ)=2*(m : ℤ)+1 := by rw [hN,hp]; push_cast; ring
    rw [Zsqrtd.norm_def] at hh
    linear_combination hh
  obtain ⟨d,hd⟩ := h.2.1
  have hCoords := negative_half_count_data j.re j.im m ε d
    h.2.2 hEvenM hε hNorm hd.symm
  have hSign : χ (-1 : ZMod p) = (ε : ℂ) := by
    have h := quartic_at_neg_one_eq_two hp1 hχ
    have hr := congrArg Complex.re h
    have hLift := congrArg Complex.re (quarticLift_cast χ hχ (-1 : ZMod p))
    simp only [← GaussianInt.intCast_re, Complex.intCast_re] at hLift
    rw [h, ← Complex.ofReal_intCast]
    congr 1
    simpa [ε] using hr.symm.trans hLift.symm
  have hB : (2 : ℤ)*(j.im/2)=j.im := by obtain ⟨k,hk⟩ := h.2.2; omega
  have hε2 : (ε : ℂ)^2=1 := by rw [hε]; split <;> norm_num
  rw [← quartic_at_two_periodic hp1 hχ j hj hN, quartic_at_two_simplified hp hm hmPos hp1 hχ j hj hN,
    hSign, ←hε, mul_pow, hε2, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm (j.im/2)]
  change (ε : ℂ)=I^((2 : ℤ)*(j.im/2))
  rw [hB]
  have hb4 : j.im%4 = if (m : ℤ)%4=0 then 0 else 2 := by
    rw [hCoords.2.2]
    obtain ⟨k,hk⟩ := hEvenM
    split <;> omega
  rw [I_zpow_mod_four, hb4, hε]
  split <;> norm_num [I_sq]

end Erdos940SplitProof

namespace Erdos940SplitProofReciprocity

open MulChar AddChar

private theorem gauss_fourth {F K : Type} [Field F] [Fintype F] [Field K]
    {χ : MulChar F K} (hχ : orderOf χ = 4) {ψ : AddChar F K} (hψ : ψ.IsPrimitive) :
    (gaussSum χ ψ)^4 = (Fintype.card F : K)*(jacobiSum χ χ)^2 := by
  have h₂ : χ^2 ≠ 1 := by
    intro h
    have hh := orderOf_dvd_of_pow_eq_one h
    rw [hχ] at hh
    omega
  have hQuad : (χ^2).IsQuadratic := by
    apply MulChar.isQuadratic_iff_sq_eq_one.mpr
    rw [← pow_mul,show (2 : ℕ)*2=4 by decide,← hχ,pow_orderOf_eq_one]
  have hAtNeg : (χ^2) (-1)=1 := by
    rw [χ.pow_apply' (by decide : (2 : ℕ) ≠ 0),← map_pow,neg_one_sq,map_one]
  have hG := gaussSum_sq h₂ hQuad hψ
  rw [hAtNeg,one_mul] at hG
  have hJ := jacobiSum_mul_nontrivial (χ := χ) (φ := χ) (by simpa only [pow_two] using h₂) ψ
  rw [← pow_two,← pow_two] at hJ
  rw [show (4 : ℕ)=2*2 by decide,pow_mul,← hJ,mul_pow,hG]

/-- The quartic symbol of an odd prime q congruent to one modulo four is
determined by the reduced Jacobi sum through the Gauss-sum Frobenius map. -/
theorem mod_one_frobenius {F K : Type} [Field F] [Fintype F] [Field K]
    {q n : ℕ} [Fact q.Prime] [CharP K q] (hq : q = 4*n+1)
    (hqU : IsUnit (q : F)) (hF : (Fintype.card F : K) ≠ 0)
    {χ : MulChar F K} (hχ : orderOf χ = 4)
    {ψ : AddChar F K} (hψ : ψ.IsPrimitive) :
    χ (q : F)*((Fintype.card F : K)*(jacobiSum χ χ)^2)^n = 1 := by
  let G := gaussSum χ ψ
  have hχ4 : χ^4=1 := by rw [← hχ,pow_orderOf_eq_one]
  have hχq : χ^q=χ := by rw [hq,pow_succ,pow_mul,hχ4,one_pow,one_mul]
  have hGq : G^q = gaussSum χ (ψ.mulShift hqU.unit) := by
    dsimp only [G]
    rw [gaussSum_frob,hχq,pow_mulShift,hqU.unit_spec]
  have h := gaussSum_mulShift χ ψ hqU.unit
  rw [← hGq,hqU.unit_spec] at h
  change χ (q : F)*G^q = G at h
  have hGq' : G^q = (((Fintype.card F : K)*(jacobiSum χ χ)^2)^n)*G := by
    rw [hq,pow_succ,pow_mul,show G^4 = _ from gauss_fourth hχ hψ]
  rw [hGq'] at h
  have hp : χ (q : F)*(((Fintype.card F : K)*(jacobiSum χ χ)^2)^n)*G = 1*G := by
    rw [mul_assoc,h,one_mul]
  apply mul_right_cancel₀ ?_ hp
  apply gaussSum_ne_zero_of_nontrivial hF _ hψ
  intro hn
  simp [hn] at hχ

/-- The companion Frobenius relation for q congruent to three modulo four. -/
theorem mod_three_frobenius {F K : Type} [Field F] [Fintype F] [Field K]
    {q n : ℕ} [Fact q.Prime] [CharP K q] (hq : q+1 = 4*n)
    (hqU : IsUnit (q : F))
    {χ : MulChar F K} (hχ : orderOf χ = 4)
    {ψ : AddChar F K} (hψ : ψ.IsPrimitive) :
    ((Fintype.card F : K)*(jacobiSum χ χ)^2)^n =
      χ (q : F)*χ (-1)*(Fintype.card F : K) := by
  let G := gaussSum χ ψ
  have hχ4 : χ^4=1 := by rw [← hχ,pow_orderOf_eq_one]
  have hχq : χ^q=χ⁻¹ := by
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← pow_succ',hq,pow_mul,hχ4,one_pow]
  have hχ3 : χ^3=χ⁻¹ := by
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    rwa [← pow_succ']
  have hGq : G^q = χ (q : F)*gaussSum (χ^3) ψ := by
    dsimp only [G]
    rw [gaussSum_frob,hχq,pow_mulShift,← hqU.unit_spec,gaussSum_mulShift_eq,inv_inv,← hχ3]
  have hNon : χ ≠ 1 := by
    intro hn
    simp [hn] at hχ
  have hProd := gaussSum_mul_gaussSum_pow_orderOf_sub_one hNon hψ
  rw [hχ,show (4 : ℕ)-1=3 by decide] at hProd
  change G*gaussSum (χ^3) ψ = χ (-1)*(Fintype.card F : K) at hProd
  calc
    _ = (G^4)^n := by rw [show G^4 = _ from gauss_fourth hχ hψ]
    _ = G^q*G := by rw [← pow_mul,← hq,pow_succ]
    _ = χ (q : F)*(G*gaussSum (χ^3) ψ) := by rw [hGq]; ring
    _ = _ := by rw [hProd]; ring

end Erdos940SplitProofReciprocity

namespace Erdos940SplitProof

open Erdos940SplitProofReciprocity

/-- Odd-prime quartic symbols are recovered from the reduced Gaussian Jacobi
sum and its conjugate by Frobenius, without the additive character. -/
theorem odd_symbol_from_gaussian_jacobi {p q : ℕ}
    [Fact p.Prime] [Fact q.Prime] {K : Type} [Field K] [CharP K q]
    (ρ : GaussianInt →+* K) (hK : (-1 : K) ≠ 1)
    (hQ : IsUnit (q : ZMod p)) (hP : (p : K) ≠ 0)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 4)
    {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive)
    (j : GaussianInt) (hj : (j : ℂ) = jacobiSum χ χ) (hN : j.norm = (p : ℤ)) :
    let A := (ρ j*ρ (star j))*(ρ j)^2
    (∀ n : ℕ, q=4*n+1 → ρ (quarticLift χ hχ (q : ZMod p))*A^n=1) ∧
    (∀ n : ℕ, q+1=4*n →
      A^n = ρ (quarticLift χ hχ (-(q : ZMod p)))*(ρ j*ρ (star j))) := by
  let A := (ρ j*ρ (star j))*(ρ j)^2
  let ξ := quarticTransport χ hχ ρ
  have hData := quarticTransport_data χ hχ ρ hK j hj
  change orderOf ξ=4 ∧ jacobiSum ξ ξ=ρ j at hData
  have hF : (Fintype.card (ZMod p) : K) ≠ 0 := by simpa only [ZMod.card] using hP
  have hNorm : (Fintype.card (ZMod p) : K) = ρ j*ρ (star j) := by
    have h := congrArg ρ (Zsqrtd.norm_eq_mul_conj j)
    simpa only [hN,Int.cast_natCast,map_natCast,map_mul,ZMod.card] using h
  refine ⟨?_,?_⟩
  · intro n hn
    have h := mod_one_frobenius hn hQ hF hData.1 hψ
    rw [hNorm,hData.2] at h
    exact h
  · intro n hn
    have h := mod_three_frobenius hn hQ hData.1 hψ
    have hMul : ξ (q : ZMod p)*ξ (-1)=ξ (-(q : ZMod p)) := by rw [← map_mul,mul_neg_one]
    rw [hNorm,hData.2,hMul] at h
    exact h

end Erdos940SplitProof

namespace Erdos940SplitProof

private theorem identify_fourth_roots {R K : Type} [CommRing R] [IsDomain R] [Field K]
    (ρ : R →+* K) (hK : (-1 : K) ≠ 1) {u v : R}
    (hu : u^4=1) (hv : v^4=1) (he : ρ u=ρ v) : u=v := by
  let w := u*v^3
  have hw : w^4=1 := by
    unfold w
    rw [mul_pow,hu,one_mul,← pow_mul,pow_mul v 4 3,hv,one_pow]
  have hwMap : ρ w=1 := by
    have hvMap : (ρ v)^4=1 := by rw [← map_pow,hv,map_one]
    rw [show w=u*v^3 from rfl,map_mul,map_pow,he,← pow_succ',hvMap]
  have hh : (w^2)^2=1 := by simpa only [← pow_mul,show (2 : ℕ)*2=4 by decide] using hw
  have hp : w^2=1 := (sq_eq_one_iff.mp hh).resolve_right (by
    intro h
    have hR := congrArg ρ h
    rw [map_pow,hwMap,one_pow,map_neg,map_one] at hR
    exact hK hR.symm)
  have hw1 : w=1 := (sq_eq_one_iff.mp hp).resolve_right (by
    intro h
    rw [h,map_neg,map_one] at hwMap
    exact hK hwMap)
  have hvTerm : v^3*v=1 := by rwa [← pow_succ]
  calc
    u = u*(v^3*v) := by rw [hvTerm,mul_one]
    _ = w*v := by dsimp only [w]; ring
    _ = _ := by rw [hw1,one_mul]

private theorem quarticLift_pow_four {F : Type} [Field F] {χ : MulChar F ℂ}
    (hχ : orderOf χ=4) {x : F} (hx : IsUnit x) :
    (quarticLift χ hχ x)^4=1 := by
  apply GaussianInt.toComplex_injective
  have hχ4 : χ^4=1 := by rw [← hχ,pow_orderOf_eq_one]
  rw [map_pow,quarticLift_cast,← χ.pow_apply' (by decide : (4 : ℕ) ≠ 0),hχ4,
    MulChar.one_apply hx,GaussianInt.toComplex_one]

end Erdos940SplitProof

namespace Erdos940SplitProof

private theorem conjugate_is_frobenius {K : Type} [Field K] {q n : ℕ}
    [Fact q.Prime] [CharP K q] (hq : q+1=4*n) (ρ : GaussianInt →+* K) (j : GaussianInt) :
    ρ (star j) = (ρ j)^q := by
  let i : GaussianInt := Zsqrtd.sqrtd
  let t := ρ i
  have hSq : t^2=(-1 : K) := by
    have h : ρ i*ρ i = ρ ((-1 : ℤ) : GaussianInt) := by
      rw [← map_mul,show i*i=((-1 : ℤ) : GaussianInt) from Zsqrtd.dmuld]
    rw [map_intCast,Int.cast_neg,Int.cast_one] at h
    simpa only [t,pow_two] using h
  have hFour : t^4=1 := by
    rw [show (4 : ℕ)=2*2 by decide,pow_mul,hSq,neg_one_sq]
  have hq' : q=4*(n-1)+3 := by omega
  have htq : t^q=-t := by
    rw [hq',pow_add,pow_mul,hFour,one_pow,one_mul,show (3 : ℕ)=2+1 by decide,
      pow_succ,hSq,neg_one_mul]
  have hDec (a : GaussianInt) :
      ρ a = (a.re : K)+t*(a.im : K) := by
    obtain ⟨x,y⟩ := a
    conv_lhs => rw [Zsqrtd.decompose,map_add,map_mul,map_intCast,map_intCast]
  have hCast (b : ℤ) : ((b : ℤ) : K)^q = (b : K) := by
    rw [← frobenius_def,map_intCast]
  rw [hDec (star j),hDec j,Zsqrtd.re_star,Zsqrtd.im_star,Int.cast_neg]
  rw [← frobenius_def,map_add,map_mul]
  have hF : frobenius K q t = -t := htq
  rw [hF,show frobenius K q (j.re : K) = (j.re : K) from hCast _,
    show frobenius K q (j.im : K) = (j.im : K) from hCast _]
  ring

/-- Inert odd test primes give a pure power of the reduced Jacobi sum,
with exponent (q²-1)/4. -/
theorem inert_odd_symbol_as_power {p q n : ℕ}
    [Fact p.Prime] [Fact q.Prime] {K : Type} [Field K] [CharP K q]
    (hq : q+1=4*n) (ρ : GaussianInt →+* K) (hK : (-1 : K) ≠ 1)
    (hQ : IsUnit (q : ZMod p)) (hP : (p : K) ≠ 0)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ=4)
    {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive)
    (j : GaussianInt) (hj : (j : ℂ)=jacobiSum χ χ) (hN : j.norm=(p : ℤ)) :
    ρ (quarticLift χ hχ (-(q : ZMod p))) = (ρ j)^((q-1)*n) := by
  have h := (odd_symbol_from_gaussian_jacobi ρ hK hQ hP hχ hψ j hj hN).2 n hq
  have hNJ : ρ j*ρ (star j) = (ρ j)^(q+1) := by
    rw [conjugate_is_frobenius hq ρ j,pow_succ']
  rw [hNJ,← pow_add,← pow_mul] at h
  have hExp : (q+1+2)*n = (q-1)*n+(q+1) := by
    have hqPos : 1 ≤ q := (Fact.out : q.Prime).pos
    have he : q+1+2=(q-1)+4 := by omega
    rw [he,Nat.add_mul,← hq]
  have hNorm : (p : K)=(ρ j)^(q+1) := by
    have hp := congrArg ρ (Zsqrtd.norm_eq_mul_conj j)
    simpa only [hN,Int.cast_natCast,map_natCast,map_mul,conjugate_is_frobenius hq ρ j,
      ← pow_succ'] using hp
  have hz : (ρ j)^(q+1) ≠ 0 := hNorm ▸ hP
  rw [hExp,pow_add] at h
  exact (mul_right_cancel₀ hz h).symm

end Erdos940SplitProof

namespace Erdos940SplitProof

private def reduceFourthRoots {K : Type} [Field K] (ρ : GaussianInt →+* K) :
    rootsOfUnity 4 GaussianInt →* rootsOfUnity 4 K where
  toFun z := ⟨Units.map ρ z.val,by
    apply (mem_rootsOfUnity' 4 _).mpr
    change (ρ (z.val : GaussianInt))^4=1
    rw [← map_pow,(mem_rootsOfUnity' 4 z.val).mp z.property,map_one]⟩
  map_one' := Subtype.ext (map_one (Units.map ρ.toMonoidHom))
  map_mul' a b := by
    apply Subtype.ext
    exact map_mul (Units.map ρ.toMonoidHom) a.val b.val

private theorem reduceFourthRoots_coe {K : Type} [Field K] (ρ : GaussianInt →+* K)
    (z : rootsOfUnity 4 GaussianInt) :
    ((reduceFourthRoots ρ z).val : K) = ρ (z.val : GaussianInt) := by
  change ((Units.map ρ.toMonoidHom z.val : Kˣ) : K) = _
  rw [Units.coe_map]
  rfl

/-- Reduction to odd characteristic identifies the four Gaussian units with
the four roots of unity in the residue field. -/
theorem reduceFourthRoots_bijective {K : Type} [Field K] (ρ : GaussianInt →+* K)
    (hK : (-1 : K) ≠ 1) : Function.Bijective (reduceFourthRoots ρ) := by
  constructor
  · intro u v h
    apply rootsOfUnity.coe_injective
    have he := congrArg (fun z : rootsOfUnity 4 K => (z.val : K)) h
    rw [reduceFourthRoots_coe,reduceFourthRoots_coe] at he
    exact identify_fourth_roots ρ hK
      ((mem_rootsOfUnity' 4 u.val).mp u.property) ((mem_rootsOfUnity' 4 v.val).mp v.property) he
  · intro u
    let z : K := u.val
    let i : GaussianInt := Zsqrtd.sqrtd
    have hi : i^2=(-1 : GaussianInt) := by
      rw [pow_two]
      exact Zsqrtd.dmuld
    have hI : (ρ i)^2=(-1 : K) := by rw [← map_pow,hi,map_neg,map_one]
    have hi₄ : i^4=1 := by rw [show (4 : ℕ)=2*2 by decide,pow_mul,hi,neg_one_sq]
    have hz : z^4=1 := (mem_rootsOfUnity' 4 u.val).mp u.property
    have hz₂ : (z^2)^2=1 := by simpa only [← pow_mul,show (2 : ℕ)*2=4 by decide] using hz
    have hExist : ∃ v : GaussianInt, v^4=1 ∧ ρ v=z := by
      rcases sq_eq_one_iff.mp hz₂ with h | h
      · rcases sq_eq_one_iff.mp h with h' | h'
        · exact ⟨1,one_pow _,(map_one ρ).trans h'.symm⟩
        · exact ⟨-1,by norm_num,(by rw [h',map_neg,map_one])⟩
      · have hProd : (z-ρ i)*(z+ρ i)=0 := by
          calc
            _ = z^2-(ρ i)^2 := by ring
            _ = _ := by rw [h,hI,sub_self]
        rcases mul_eq_zero.mp hProd with h' | h'
        · exact ⟨i,hi₄,(sub_eq_zero.mp h').symm⟩
        · exact ⟨-i,by rw [(by decide : Even (4 : ℕ)).neg_pow,hi₄],
            (by rw [map_neg,eq_neg_of_add_eq_zero_left h'])⟩
    obtain ⟨v,hv,hvE⟩ := hExist
    refine ⟨rootsOfUnity.mkOfPowEq v hv,?_⟩
    apply rootsOfUnity.coe_injective
    change ((reduceFourthRoots ρ (rootsOfUnity.mkOfPowEq v hv)).val : K) = z
    rw [reduceFourthRoots_coe,rootsOfUnity.coe_mkOfPowEq,hvE]

private noncomputable def liftResidueFourthRoots {K : Type} [Field K]
    (ρ : GaussianInt →+* K) (hK : (-1 : K) ≠ 1) : rootsOfUnity 4 K ≃* rootsOfUnity 4 GaussianInt :=
  (MulEquiv.ofBijective _ (reduceFourthRoots_bijective ρ hK)).symm

end Erdos940SplitProof

namespace Erdos940SplitProof

private def fourthPowerOnUnits {K : Type} [Field K] [Fintype K] (n : ℕ)
    (hCard : Fintype.card K-1=4*n) : Kˣ →* rootsOfUnity 4 K where
  toFun x := ⟨x^n, (mem_rootsOfUnity _ _).mpr (by
    classical
    rw [← pow_mul,mul_comm n,← hCard,← Fintype.card_units]
    exact pow_card_eq_one)⟩
  map_one' := Subtype.ext (one_pow n)
  map_mul' _ _ := Subtype.ext (mul_pow _ _ _)

private theorem fourthPowerOnUnits_surjective {K : Type} [Field K] [Fintype K] (n : ℕ)
    (hCard : Fintype.card K-1=4*n) : Function.Surjective (fourthPowerOnUnits n hCard) := by
  classical
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hG : orderOf g=4*n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg,Nat.card_eq_fintype_card,Fintype.card_units,hCard]
  intro u
  obtain ⟨a,ha⟩ := mem_powers_iff_mem_zpowers.mpr (hg u.val)
  change g^a = u.val at ha
  have hu : (u.val : Kˣ)^4=1 := (mem_rootsOfUnity 4 u.val).mp u.property
  rw [← ha,← pow_mul] at hu
  have hd := orderOf_dvd_of_pow_eq_one hu
  rw [hG,mul_comm a 4,Nat.mul_dvd_mul_iff_left (by decide : 0<4)] at hd
  obtain ⟨b,hb⟩ := hd
  refine ⟨g^b,Subtype.ext ?_⟩
  change (g^b)^n=u.val
  rw [← pow_mul,mul_comm b n,← hb,ha]

private noncomputable def gaussianRootComplexUnits :
    rootsOfUnity 4 GaussianInt →* ℂˣ :=
  (Units.map GaussianInt.toComplex.toMonoidHom).comp (rootsOfUnity 4 GaussianInt).subtype

private noncomputable def finiteQuarticPowerChar {K : Type} [Field K] [Fintype K]
    (n : ℕ) (hCard : Fintype.card K-1=4*n) (ρ : GaussianInt →+* K)
    (hK : (-1 : K) ≠ 1) : MulChar K ℂ :=
  MulChar.ofUnitHom
    (gaussianRootComplexUnits.comp
      ((liftResidueFourthRoots ρ hK).toMonoidHom.comp (fourthPowerOnUnits n hCard)))

/-- A quartic power in a finite residue field lifts to the corresponding
complex character; the power map reaches all four values. -/
theorem finiteQuarticPowerChar_eval {K : Type} [Field K] [Fintype K]
    (n : ℕ) (hCard : Fintype.card K-1=4*n) (ρ : GaussianInt →+* K)
    (hK : (-1 : K) ≠ 1) (x : Kˣ) :
    ∃ z : GaussianInt, z^4=1 ∧
      (z : ℂ)=finiteQuarticPowerChar n hCard ρ hK (x : K) ∧
      ρ z=(x : K)^n := by
  let e := liftResidueFourthRoots ρ hK
  let w := fourthPowerOnUnits n hCard x
  let u := e w
  have hU : reduceFourthRoots ρ u=w :=
    (MulEquiv.ofBijective _ (reduceFourthRoots_bijective ρ hK)).apply_symm_apply w
  refine ⟨u.val,(mem_rootsOfUnity' 4 u.val).mp u.property,?_,?_⟩
  · rw [finiteQuarticPowerChar,MulChar.ofUnitHom_coe]
    change _ = ((Units.map GaussianInt.toComplex.toMonoidHom u.val : ℂˣ) : ℂ)
    rw [Units.coe_map]
    rfl
  · have h := congrArg (fun z : rootsOfUnity 4 K => (z.val : K)) hU
    rw [reduceFourthRoots_coe] at h
    change ρ (u.val : GaussianInt) = ((x^n : Kˣ) : K) at h
    exact h.trans (Units.val_pow_eq_pow_val x n)

/-- The finite-field power character has exact order four. -/
theorem finiteQuarticPowerChar_order {K : Type} [Field K] [Fintype K]
    (n : ℕ) (hCard : Fintype.card K-1=4*n) (ρ : GaussianInt →+* K)
    (hK : (-1 : K) ≠ 1) : orderOf (finiteQuarticPowerChar n hCard ρ hK)=4 := by
  let χ := finiteQuarticPowerChar n hCard ρ hK
  have h4 : χ^4=1 := by
    ext x
    obtain ⟨z,hz,hZ,_⟩ := finiteQuarticPowerChar_eval n hCard ρ hK x
    change (z : ℂ)=χ (x : K) at hZ
    rw [χ.pow_apply_coe 4 x,MulChar.one_apply_coe,← hZ,← map_pow,hz,GaussianInt.toComplex_one]
  have h2 : χ^2≠1 := by
    intro h
    let i : GaussianInt := Zsqrtd.sqrtd
    have hi : i^2=(-1 : GaussianInt) := by rw [pow_two]; exact Zsqrtd.dmuld
    have hi₄ : i^4=1 := by rw [show (4 : ℕ)=2*2 by decide,pow_mul,hi,neg_one_sq]
    let u := rootsOfUnity.mkOfPowEq i hi₄
    let w := reduceFourthRoots ρ u
    obtain ⟨x,hX⟩ := fourthPowerOnUnits_surjective n hCard w
    have hx : χ (x : K)=(i : ℂ) := by
      change finiteQuarticPowerChar n hCard ρ hK (x : K) = _
      rw [finiteQuarticPowerChar,MulChar.ofUnitHom_coe]
      have hu : liftResidueFourthRoots ρ hK (fourthPowerOnUnits n hCard x) = u := by
        rw [hX]
        exact (MulEquiv.ofBijective _ (reduceFourthRoots_bijective ρ hK)).symm_apply_apply u
      change ((Units.map GaussianInt.toComplex.toMonoidHom
        (liftResidueFourthRoots ρ hK (fourthPowerOnUnits n hCard x)).val : ℂˣ) : ℂ) = _
      rw [hu,Units.coe_map]
      rfl
    have he := congrArg (fun μ : MulChar K ℂ => μ (x : K)) h
    rw [χ.pow_apply_coe 2 x,MulChar.one_apply_coe,hx,← map_pow,hi,GaussianInt.toComplex_neg,
      GaussianInt.toComplex_one] at he
    exact (by norm_num : (-1 : ℂ) ≠ 1) he
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_pow (p := 2) (n := 1) h2 h4

end Erdos940SplitProof

namespace Erdos940SplitProof

abbrev GaussianAtPrime (q : ℕ) := QuadraticAlgebra (ZMod q) (-1) 0

def reduceGaussianPrime (q : ℕ) : GaussianInt →+* GaussianAtPrime q where
  toFun z := ⟨(z.re : ZMod q),(z.im : ZMod q)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring

set_option maxHeartbeats 1000000 in
/-- At an inert odd test prime, the signed rational numerator is the
exact-order-four character of the Gaussian residue field. -/
theorem inert_gaussian_residue_character {q : ℕ} [Fact q.Prime] (hq : q%4=3) :
    ∃ θ : MulChar (GaussianAtPrime q) ℂ, orderOf θ=4 ∧ θ (-1) = 1 ∧
    ∀ (p : ℕ) [Fact p.Prime], p≠q →
      ∀ (χ : MulChar (ZMod p) ℂ), orderOf χ=4 →
      ∀ j : GaussianInt, (j : ℂ)=jacobiSum χ χ → j.norm=(p : ℤ) →
        χ (-(q : ZMod p)) = θ (reduceGaussianPrime q j) := by
  let : Fact (∀ r : ZMod q, r^2≠(-1 : ZMod q)+0*r) := ⟨by
    intro r hr
    have h : r^2=(-1 : ZMod q) := by simpa using hr
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one h hq⟩
  let R := GaussianAtPrime q
  let : Field R := inferInstance
  let e := QuadraticAlgebra.equivProd (-1 : ZMod q) 0
  let : Fintype R := Fintype.ofEquiv (ZMod q × ZMod q) e.symm
  letI : CharP R q := charP_of_injective_algebraMap (algebraMap (ZMod q) R).injective q
  let n := (q+1)/4
  have hq4 : q+1=4*n := by dsimp [n]; omega
  have hqPrime := Fact.out (p := q.Prime)
  have hq2 : q≠2 := by omega
  have hRCard : Fintype.card R-1 = 4*((q-1)*n) := by
    have hC : Fintype.card R=q*q := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_prod, Nat.card_zmod]
    rw [hC]
    have h := Nat.sub_add_cancel (show 1≤q by exact hqPrime.pos)
    have he : q*q-1=(q-1)*(q+1) := by
      rw [Nat.mul_add, Nat.sub_mul, Nat.mul_one, Nat.one_mul]
      have hqq : q ≤ q*q := Nat.le_mul_of_pos_right q hqPrime.pos
      omega
    rw [he,hq4]
    ring
  have hTwo {K : Type} [Field K] [CharP K q] : ((2 : ℕ) : K) ≠ 0 := by
    intro hz
    rcases Nat.prime_two.eq_one_or_self_of_dvd q ((CharP.cast_eq_zero_iff K q 2).mp hz) with h | h
    · exact hqPrime.ne_one h
    · exact hq2 h
  have hNeg {K : Type} [Field K] [CharP K q] : (-1 : K)≠1 := by
    intro h
    apply hTwo (K := K)
    push_cast
    linear_combination -h
  let θ := finiteQuarticPowerChar ((q-1)*n) hRCard (reduceGaussianPrime q) (hNeg (K := R))
  have hMinus : θ (-1) = 1 := by
    let u : Rˣ := -1
    obtain ⟨z,hz,hzc,hzr⟩ :=
      finiteQuarticPowerChar_eval ((q-1)*n) hRCard (reduceGaussianPrime q) (hNeg (K := R)) u
    have he : Even (q-1) := by use (q-1)/2; omega
    have he' : Even ((q-1)*n) := he.mul_right n
    change (reduceGaussianPrime q) z = (-1 : R)^((q-1)*n) at hzr
    rw [he'.neg_one_pow, ← map_one (reduceGaussianPrime q)] at hzr
    have hz₁ := identify_fourth_roots (reduceGaussianPrime q) (hNeg (K := R))
      hz (one_pow 4) hzr
    simpa [hz₁,θ,u, Units.coe_neg_one] using hzc.symm
  refine ⟨θ,finiteQuarticPowerChar_order _ hRCard _ (hNeg (K := R)),hMinus,?_⟩
  intro p hpI hpq χ hχ j hj hN
  let K := AlgebraicClosure R
  letI : CharP K q := charP_of_injective_algebraMap (algebraMap R K).injective q
  let ρ : GaussianInt →+* K := (algebraMap R K).comp (reduceGaussianPrime q)
  have hP {S : Type} [Field S] [CharP S q] : (p : S)≠0 := by
    intro h0
    rcases hpI.out.eq_one_or_self_of_dvd q ((CharP.cast_eq_zero_iff S q p).mp h0) with h | h
    · exact hqPrime.ne_one h
    · exact hpq h.symm
  have hQ : IsUnit (q : ZMod p) := by
    apply isUnit_iff_ne_zero.mpr
    intro h0
    rcases hqPrime.eq_one_or_self_of_dvd p ((ZMod.natCast_eq_zero_iff q p).mp h0) with h | h
    · exact hpI.out.ne_one h
    · exact hpq h
  have hNZ : reduceGaussianPrime q j ≠ 0 := by
    have h := congrArg (reduceGaussianPrime q) (Zsqrtd.norm_eq_mul_conj j)
    rw [hN,Int.cast_natCast,map_natCast,map_mul] at h
    intro hz
    rw [hz,zero_mul] at h
    exact hP h
  let x : Rˣ := (isUnit_iff_ne_zero.mpr hNZ).unit
  have hx : (x : R) = reduceGaussianPrime q j := IsUnit.unit_spec _
  obtain ⟨z,hz,hzc,hzr⟩ := finiteQuarticPowerChar_eval ((q-1)*n) hRCard (reduceGaussianPrime q) (hNeg (K := R)) x
  letI : NeZero (p : K) := ⟨hP⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K p
  have hInert := inert_odd_symbol_as_power hq4 ρ hNeg hQ hP hχ
    (AddChar.zmodChar_primitive_of_primitive_root p hζ) j hj hN
  have hEq : ρ (quarticLift χ hχ (-(q : ZMod p))) = ρ z := by
    rw [hInert]
    have h := congrArg (algebraMap R K) hzr
    change ρ z = (algebraMap R K) ((x : R)^((q-1)*n)) at h
    rw [map_pow,hx] at h
    exact h.symm
  have hG := identify_fourth_roots ρ hNeg (quarticLift_pow_four hχ hQ.neg) hz hEq
  have h := congrArg GaussianInt.toComplex hG
  rw [quarticLift_cast,hzc,hx] at h
  exact h

end Erdos940SplitProof

namespace Erdos940SplitProof

private def evaluateSplitResidue {q : ℕ} (t : ZMod q) (ht : t*t=(-1 : ZMod q)) :
    GaussianAtPrime q →+* ZMod q where
  toFun z := z.re+z.im*t
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' a b := by simp; ring
  map_mul' a b := by
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    linear_combination -a.im*b.im*ht

private theorem eval_split_norm {q : ℕ} (t : ZMod q) (ht : t*t=(-1 : ZMod q))
    (z : GaussianAtPrime q) :
    evaluateSplitResidue t ht z *
      evaluateSplitResidue (-t) (by simpa only [neg_mul_neg] using ht) z = z.norm := by
  change (z.re+z.im*t)*(z.re+z.im*(-t))=z.norm
  rw [QuadraticAlgebra.norm_def]
  linear_combination -z.im^2*ht

private def splitBlendedUnits {q : ℕ} (t : ZMod q) (ht : t*t=(-1 : ZMod q)) :
    (GaussianAtPrime q)ˣ →* (ZMod q)ˣ where
  toFun u := ((Units.map (evaluateSplitResidue t ht).toMonoidHom u)^3 *
    Units.map (evaluateSplitResidue (-t) (by simpa only [neg_mul_neg] using ht)).toMonoidHom u)⁻¹
  map_one' := by simp
  map_mul' a b := by simp only [map_mul,mul_pow,mul_inv_rev]; ac_rfl

private theorem norm_reduceGaussianPrime (q : ℕ) (j : GaussianInt) :
    (reduceGaussianPrime q j).norm=(j.norm : ZMod q) := by
  rw [QuadraticAlgebra.norm_def,Zsqrtd.norm_def]
  change (j.re : ZMod q)*(j.re : ZMod q)+0*(j.re : ZMod q)*(j.im : ZMod q)-
    (-1)*(j.im : ZMod q)*(j.im : ZMod q) =
    ((j.re*j.re-(-1)*j.im*j.im : ℤ) : ZMod q)
  push_cast
  ring

set_option maxHeartbeats 1000000 in
/-- At a split odd test prime, the rational numerator is represented by
the two projections of the Gaussian residue algebra. -/
theorem split_gaussian_residue_character {q : ℕ} [Fact q.Prime] (hq : q%4=1) :
    ∃ θ : MulChar (GaussianAtPrime q) ℂ, orderOf θ=4 ∧ θ (-1) = 1 ∧
    ∀ (p : ℕ) [Fact p.Prime], p≠q →
      ∀ (χ : MulChar (ZMod p) ℂ), orderOf χ=4 →
      ∀ j : GaussianInt, (j : ℂ)=jacobiSum χ χ → j.norm=(p : ℤ) →
        χ (q : ZMod p) = θ (reduceGaussianPrime q j) := by
  let R := ZMod q
  let G := GaussianAtPrime q
  let n := (q-1)/4
  have hqPrime := Fact.out (p := q.Prime)
  have hq2 : q≠2 := by omega
  have hq4 : q=4*n+1 := by dsimp [n]; omega
  have hn : Fintype.card R-1=4*n := by change Fintype.card (ZMod q)-1=_; rw [ZMod.card,hq4]; omega
  obtain ⟨t,ht⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mpr (by omega)
  have ht' : t*t=(-1 : R) := ht.symm
  let a := evaluateSplitResidue t ht'
  let b := evaluateSplitResidue (-t) (by simpa only [neg_mul_neg] using ht')
  let ρ₀ : GaussianInt →+* R := a.comp (reduceGaussianPrime q)
  let g := splitBlendedUnits t ht'
  have hTwo {K : Type} [Field K] [CharP K q] : ((2 : ℕ) : K) ≠ 0 := by
    intro hz
    rcases Nat.prime_two.eq_one_or_self_of_dvd q ((CharP.cast_eq_zero_iff K q 2).mp hz) with h | h
    · exact hqPrime.ne_one h
    · exact hq2 h
  have hNeg {K : Type} [Field K] [CharP K q] : (-1 : K)≠1 := by
    intro h
    apply hTwo (K := K)
    push_cast
    linear_combination -h
  let φ := finiteQuarticPowerChar n hn ρ₀ (hNeg (K := R))
  let θ : MulChar G ℂ := MulChar.ofUnitHom (φ.toUnitHom.comp g)
  have hEval (x : Gˣ) : θ (x : G)=φ (g x : R) := by simp [θ,MulChar.ofUnitHom_coe]
  have hOrd : orderOf θ=4 := by
    have hφO : orderOf φ=4 := finiteQuarticPowerChar_order n hn ρ₀ (hNeg (K := R))
    have hφ₄ : φ^4=1 := by rw [← hφO,pow_orderOf_eq_one]
    have hθ₄ : θ^4=1 := by
      ext x
      rw [θ.pow_apply_coe 4 x,hEval,← φ.pow_apply_coe 4 (g x),hφ₄, MulChar.one_apply_coe, MulChar.one_apply_coe]
    have hθ₂ : θ^2≠1 := by
      intro h
      have hφ₂ : φ^2≠1 := by
        intro h
        have hd := orderOf_dvd_of_pow_eq_one h
        rw [hφO] at hd
        omega
      obtain ⟨x,hx⟩ := MulChar.ne_one_iff.mp hφ₂
      let z : G := ⟨((x : R)+1)/2,((x : R)-1)/(2*t)⟩
      have ht0 : t≠0 := by
        intro h
        exact (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod q) ≠ 0)) (by simpa [h] using ht'.symm)
      have h20 : (2 : ZMod q)≠0 := hTwo (K := ZMod q)
      have haz : a z=(x : R) := by
        change ((x : ZMod q)+1)/2+((x : ZMod q)-1)/(2*t)*t=_
        rw [← div_div, div_mul_cancel₀ _ ht0, ← add_div]
        rw [show (x : ZMod q)+1+((x : ZMod q)-1) = (x : ZMod q)*2 by ring]
        exact mul_div_cancel_right₀ _ h20
      have hbz : b z=1 := by
        change ((x : ZMod q)+1)/2+((x : ZMod q)-1)/(2*t)*(-t)=_
        rw [mul_neg, ← div_div, div_mul_cancel₀ _ ht0, ← sub_eq_add_neg, ← sub_div]
        rw [show (x : ZMod q)+1-((x : ZMod q)-1) = 2 by ring, div_self h20]
      have hUnit : IsUnit z := by
        apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
        have h := eval_split_norm t ht' z
        change a z*b z=z.norm at h
        rw [haz,hbz,mul_one] at h
        exact h ▸ x.isUnit
      let u := hUnit.unit
      have hu : (u : G)=z := hUnit.unit_spec
      have hG : g u=(x^3)⁻¹ := by
        apply Units.ext
        change (↑(((Units.map a.toMonoidHom u)^3*Units.map b.toMonoidHom u)⁻¹) : R) =
          (↑((x^3 : Rˣ)⁻¹) : R)
        simp only [Units.val_inv_eq_inv_val,Units.val_mul,Units.val_pow_eq_pow_val,
          Units.coe_map]
        change ((a (u : G))^3*b (u : G))⁻¹=((x : R)^3)⁻¹
        rw [hu,haz,hbz,mul_one]
      have hφx : (φ (x : R))^4=1 := by rw [← φ.pow_apply_coe 4 x,hφ₄,MulChar.one_apply_coe]
      have hφinv : φ (((x^3)⁻¹ : Rˣ) : R) = φ (x : R) := by
        rw [← MulChar.coe_toUnitHom, map_inv,map_pow,Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val,
          MulChar.coe_toUnitHom]
        have hne : φ (x : R) ≠ 0 := by
          rw [← MulChar.coe_toUnitHom]
          exact Units.ne_zero _
        apply mul_right_cancel₀ (pow_ne_zero 3 hne)
        rw [inv_mul_cancel₀ (pow_ne_zero 3 hne),← pow_succ',hφx]
      have hh := congrArg (fun μ : MulChar G ℂ => μ (u : G)) h
      rw [θ.pow_apply_coe 2 u,MulChar.one_apply_coe,hEval,hG,hφinv] at hh
      rw [φ.pow_apply_coe 2 x] at hx
      exact hx hh
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p:=2) (n:=1) hθ₂ hθ₄
  have hMinus : θ (-1) = 1 := by
    let u : Gˣ := -1
    have hg : g u = 1 := by
      apply Units.ext
      change (↑(((Units.map a.toMonoidHom u)^3*Units.map b.toMonoidHom u)⁻¹) : R) = 1
      simp only [Units.val_inv_eq_inv_val, Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map]
      change ((a (-1))^3*b (-1))⁻¹ = (1 : R)
      rw [map_neg,map_one,map_neg,map_one]
      norm_num
    change θ (u : G) = 1
    rw [hEval,hg,Units.val_one,map_one]
  refine ⟨θ,hOrd,hMinus,?_⟩
  intro p hpI hpq χ hχ j hj hN
  let K := AlgebraicClosure R
  letI : CharP K q := charP_of_injective_algebraMap (algebraMap R K).injective q
  let ρ : GaussianInt →+* K := (algebraMap R K).comp ρ₀
  have hP {S : Type} [Field S] [CharP S q] : (p : S)≠0 := by
    intro hz
    rcases hpI.out.eq_one_or_self_of_dvd q ((CharP.cast_eq_zero_iff S q p).mp hz) with h | h
    · exact hqPrime.ne_one h
    · exact hpq h.symm
  have hQ : IsUnit (q : ZMod p) := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    rcases hqPrime.eq_one_or_self_of_dvd p ((ZMod.natCast_eq_zero_iff q p).mp hz) with h | h
    · exact hpI.out.ne_one h
    · exact hpq h
  let w := reduceGaussianPrime q j
  have hWNorm : w.norm=(p : R) := by dsimp only [w]; rw [norm_reduceGaussianPrime,hN,Int.cast_natCast]
  have hW : IsUnit w := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (hWNorm ▸ isUnit_iff_ne_zero.mpr hP)
  let u := hW.unit
  have hu : (u : G)=w := hW.unit_spec
  obtain ⟨z,hz,hzc,hzR⟩ := finiteQuarticPowerChar_eval n hn ρ₀ (hNeg (K := R)) (g u)
  have hzθ : (z : ℂ)=θ w := by rw [hzc,← hEval,hu]
  letI : NeZero (p : K) := ⟨hP⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K p
  have hF := (odd_symbol_from_gaussian_jacobi ρ hNeg hQ hP hχ
    (AddChar.zmodChar_primitive_of_primitive_root p hζ) j hj hN).1 n hq4
  let A := (ρ j)^3*ρ (star j)
  have hA : (ρ j*ρ (star j))*(ρ j)^2 = A := by dsimp only [A]; ring
  simp only [hA] at hF
  have haW : a w = ρ₀ j := rfl
  have hbW : b w = ρ₀ (star j) := by
    change (j.re : R)+(j.im : R)*(-t) = ((star j).re : R)+((star j).im : R)*t
    rw [Zsqrtd.re_star,Zsqrtd.im_star,Int.cast_neg]
    ring
  have hBlend : (g u : Rˣ).val = ((ρ₀ j)^3*ρ₀ (star j))⁻¹ := by
    change (((Units.map a.toMonoidHom u)^3*Units.map b.toMonoidHom u)⁻¹ : Rˣ).val = _
    rw [Units.val_inv_eq_inv_val,Units.val_mul,Units.val_pow_eq_pow_val,Units.coe_map,Units.coe_map]
    change ((a (u : G))^3*b (u : G))⁻¹=_
    rw [hu,haW,hbW]
  have hzMap := congrArg (algebraMap R K) hzR
  change ρ z=(algebraMap R K) (((g u : Rˣ) : R)^n) at hzMap
  rw [hBlend,map_pow,map_inv₀,map_mul,map_pow] at hzMap
  change ρ z=(A⁻¹)^n at hzMap
  rw [inv_pow] at hzMap
  have hA0 : A^n≠0 := by intro h; rw [h,mul_zero] at hF; exact zero_ne_one hF
  have hEq : ρ (quarticLift χ hχ (q : ZMod p))=ρ z :=
    mul_right_cancel₀ hA0 (hF.trans (by rw [hzMap,inv_mul_cancel₀ hA0]))
  have hG := identify_fourth_roots ρ hNeg (quarticLift_pow_four hχ hQ) hz hEq
  have h := congrArg GaussianInt.toComplex hG
  rw [quarticLift_cast,hzθ] at h
  exact h

end Erdos940SplitProof

namespace Erdos940SplitProof

open Finset

private theorem prod_by_shape (k : Pattern) (G : Fin 3 → ℂ) :
    ∏ i, G (k i) = G 0^multiplicities k 0 * G 1^multiplicities k 1 *
      G 2^multiplicities k 2 := by
  calc
    ∏ i, G (k i) = ∏ j : Fin 3, ∏ _i ∈ Finset.univ.filter (fun i => k i = j), G j :=
      (Finset.prod_fiberwise' Finset.univ k G).symm
    _ = _ := by simp only [Finset.prod_const,Fin.prod_univ_three,multiplicities]

noncomputable def gaussPhase {F : Type} [Field F] [Fintype F]
    (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (k : Pattern) : ℂ :=
  (∏ i, gaussSum (χ^exponent (k i)) ψ)/(Fintype.card F : ℂ)^2

/-- The balanced paired patterns have no Gauss phase, the mixed patterns
contribute the supplementary sign, and the all-ones pattern gives a Jacobi sum. -/
theorem gaussPhase_shapes {F : Type} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : orderOf χ = 4)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (k : Pattern) :
    (shape k = (2,0,2) → gaussPhase χ ψ k = 1) ∧
    (shape k = (1,2,1) → gaussPhase χ ψ k = χ (-1)) ∧
    (shape k = (4,0,0) → gaussPhase χ ψ k =
      (jacobiSum χ χ)^2/(Fintype.card F : ℂ)) := by
  let Q : ℂ := Fintype.card F
  let G₁ : ℂ := gaussSum χ ψ
  let G₂ : ℂ := gaussSum (χ^2) ψ
  let G₃ : ℂ := gaussSum (χ^3) ψ
  have hQ : Q ≠ 0 := by
    dsimp only [Q]
    exact_mod_cast Fintype.card_ne_zero
  obtain ⟨h₂,h₁₃,h₁₄⟩ := split_gauss_phases hχ hψ
  change G₂^2 = Q at h₂
  change G₁*G₃ = χ (-1)*Q at h₁₃
  change G₁^4 = Q*(jacobiSum χ χ)^2 at h₁₄
  have hSign : χ (-1)^2=1 := by rw [← map_pow,neg_one_sq,map_one]
  have hFactors : gaussPhase χ ψ k =
      (G₁^multiplicities k 0*G₂^multiplicities k 1*G₃^multiplicities k 2)/Q^2 := by
    unfold gaussPhase
    rw [prod_by_shape k (fun j => gaussSum (χ^exponent j) ψ)]
    have e0 : exponent 0=1 := by decide
    have e1 : exponent 1=2 := by decide
    have e2 : exponent 2=3 := by decide
    simp only [e0,e1,e2,pow_one,G₁,G₂,G₃,Q]
  refine ⟨?_,?_,?_⟩
  · intro hk
    have h0 := congrArg Prod.fst hk
    have h1 := congrArg (fun z => z.2.1) hk
    have h2 := congrArg (fun z => z.2.2) hk
    change multiplicities k 0 = 2 at h0
    change multiplicities k 1 = 0 at h1
    change multiplicities k 2 = 2 at h2
    rw [hFactors,h0,h1,h2,pow_zero,mul_one,← mul_pow,h₁₃,mul_pow,hSign,one_mul]
    exact div_self (pow_ne_zero 2 hQ)
  · intro hk
    have h0 := congrArg Prod.fst hk
    have h1 := congrArg (fun z => z.2.1) hk
    have h2 := congrArg (fun z => z.2.2) hk
    change multiplicities k 0 = 1 at h0
    change multiplicities k 1 = 2 at h1
    change multiplicities k 2 = 1 at h2
    simp only [hFactors,h0,h1,h2,pow_one,h₂]
    rw [show G₁*Q*G₃ = (G₁*G₃)*Q by ring,h₁₃]
    rw [mul_assoc,← pow_two,mul_div_cancel_right₀ _ (pow_ne_zero 2 hQ)]
  · intro hk
    have h0 := congrArg Prod.fst hk
    have h1 := congrArg (fun z => z.2.1) hk
    have h2 := congrArg (fun z => z.2.2) hk
    change multiplicities k 0 = 4 at h0
    change multiplicities k 1 = 0 at h1
    change multiplicities k 2 = 0 at h2
    rw [hFactors,h0,h1,h2,pow_zero,pow_zero,mul_one,mul_one,h₁₄]
    change (Q*(jacobiSum χ χ)^2)/Q^2 = (jacobiSum χ χ)^2/Q
    field_simp

/-- The all-threes phase is the corresponding Jacobi square for χ cubed. -/
theorem gaussPhase_all_threes {F : Type} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : orderOf χ = 4)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (k : Pattern)
    (hk : shape k = (0,0,4)) :
    gaussPhase χ ψ k = (jacobiSum (χ^3) (χ^3))^2/(Fintype.card F : ℂ) := by
  have h0 := congrArg Prod.fst hk
  have h1 := congrArg (fun z => z.2.1) hk
  have h2 := congrArg (fun z => z.2.2) hk
  change multiplicities k 0 = 0 at h0
  change multiplicities k 1 = 0 at h1
  change multiplicities k 2 = 4 at h2
  have hOrder : orderOf (χ^3) = 4 := by
    rw [orderOf_pow' _ (by decide : (3 : ℕ) ≠ 0),hχ]
    decide
  have hG := (split_gauss_phases hOrder hψ).2.2
  have hQ : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold gaussPhase
  rw [prod_by_shape k (fun j => gaussSum (χ^exponent j) ψ)]
  have e2 : exponent 2 = 3 := by decide
  simp only [h0,h1,h2,pow_zero,one_mul,e2,hG]
  field_simp

end Erdos940SplitProof

namespace Erdos940SplitProof

open Finset

def coefficientRadicand {R : Type} [CommMonoid R] (a : Fin 4 → R) (k : Pattern) : R :=
  ∏ i, a i^(4-exponent (k i))

theorem exponent_bounds (j : Fin 3) : 1 ≤ exponent j ∧ exponent j ≤ 3 := by
  revert j
  decide

/-- The coefficient part is the quartic residue symbol of an integral radicand.
The same formula gives the paired, mixed, and homogeneous radicands. -/
theorem normalized_traceTerm {F : Type} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : orderOf χ = 4)
    (ψ : AddChar F ℂ) (a : Fin 4 → F) (k : Pattern) :
    traceTerm χ ψ a k/(Fintype.card F : ℂ)^2 =
      χ (coefficientRadicand a k)*gaussPhase χ ψ k := by
  have hinv (j : Fin 3) : (χ^exponent j)⁻¹ = χ^(4-exponent j) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, Nat.add_sub_of_le (by have := (exponent_bounds j).2; omega),
      ← hχ, pow_orderOf_eq_one]
  have hprod : (∏ i, (χ^exponent (k i))⁻¹ (a i)) = χ (coefficientRadicand a k) := by
    rw [coefficientRadicand,map_prod]
    apply prod_congr rfl
    intro i _
    rw [hinv,χ.pow_apply' (by have := (exponent_bounds (k i)).2; omega),map_pow]
  unfold traceTerm gaussPhase
  rw [prod_mul_distrib,hprod,mul_div_assoc]

theorem coefficientRadicand_natCast {p : ℕ} (a : Fin 4 → ℕ) (k : Pattern) :
    ((coefficientRadicand a k : ℕ) : ZMod p) =
      coefficientRadicand (fun i => (a i : ZMod p)) k := by
  simp only [coefficientRadicand,Nat.cast_prod,Nat.cast_pow]

/-- Each radicand grows at most cubically in the product of the coefficients. -/
theorem coefficientRadicand_bounds (a : Fin 4 → ℕ) (ha : ∀ i, 0 < a i) (k : Pattern) :
    0 < coefficientRadicand a k ∧ coefficientRadicand a k ≤ (∏ i, a i)^3 := by
  unfold coefficientRadicand
  refine ⟨Finset.prod_pos (fun i _ => pow_pos (ha i) _),?_⟩
  rw [← Finset.prod_pow]
  apply Finset.prod_le_prod'
  intro i _
  have h := (exponent_bounds (k i)).1
  exact Nat.pow_le_pow_right (ha i) (by omega)

end Erdos940SplitProof

namespace Erdos940SplitProof

open Finset

set_option maxHeartbeats 1000000 in
private theorem paired_placement (k : Pattern) (hk : shape k = (2,0,2)) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, k (σ i) = ![2,2,0,0] i := by
  revert k
  decide

set_option maxHeartbeats 1000000 in
private theorem mixed_placement (k : Pattern) (hk : shape k = (1,2,1)) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, k (σ i) = ![2,0,1,1] i := by
  revert k
  decide

private theorem coefficientRadicand_reindex (a : Fin 4 → ℕ) (k : Pattern)
    (σ : Equiv.Perm (Fin 4)) :
    coefficientRadicand (fun i => a (σ i)) (fun i => k (σ i)) =
      coefficientRadicand a k := by
  unfold coefficientRadicand
  exact Fintype.prod_equiv σ _ _ (fun _ => rfl)

/-- The paired radicand is the coefficient product times a square. -/
theorem paired_radicand_times_square (a : Fin 4 → ℕ) (ha : ∀ i, 0 < a i)
    (k : Pattern) (hk : shape k = (2,0,2)) :
    ∃ t : ℕ, 0 < t ∧ coefficientRadicand a k = (∏ i, a i)*t^2 := by
  obtain ⟨σ,hσ⟩ := paired_placement k hk
  let b (i : Fin 4) := a (σ i)
  have hReindex := coefficientRadicand_reindex a k σ
  have hshape : (fun i => k (σ i)) = ![2,2,0,0] := funext hσ
  rw [hshape] at hReindex
  have hD : ∏ i, b i = ∏ i, a i := coefficientProduct_reindex a σ
  refine ⟨b 2*b 3,Nat.mul_pos (ha _) (ha _),?_⟩
  rw [← hReindex,← hD]
  unfold coefficientRadicand
  rw [Fin.prod_univ_four,Fin.prod_univ_four]
  change b 0^1*b 1^1*b 2^3*b 3^3 = (b 0*b 1*b 2*b 3)*(b 2*b 3)^2
  ring

/-- The positive paired radicands of regular coefficients are not Gaussian fourth powers. -/
theorem paired_radicand_not_gaussian_fourth (a : Fin 4 → ℕ) (ha : ∀ i, 0 < a i)
    (hA : ¬ PrincipalType a) (k : Pattern) (hk : shape k = (2,0,2)) :
    ¬ ∃ x y : ℚ, ((x : ℂ)+(y : ℂ)*Complex.I)^4 = ((coefficientRadicand a k : ℕ) : ℂ) := by
  let R := coefficientRadicand a k
  have hR : 0 < (R : ℚ) := by exact_mod_cast (coefficientRadicand_bounds a ha k).1
  intro h
  have hc : ((R : ℚ) : ℂ) = (R : ℂ) := by norm_cast
  change ∃ x y : ℚ, ((x : ℂ)+(y : ℂ)*Complex.I)^4 = (R : ℂ) at h
  rw [← hc] at h
  obtain ⟨w,hw⟩ := (positive_gaussian_fourth_iff hR).mp h
  obtain ⟨t,ht,htR⟩ := paired_radicand_times_square a ha k hk
  have htq : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  have he : (R : ℚ) = ((∏ i, a i : ℕ) : ℚ)*(t : ℚ)^2 := by exact_mod_cast htR
  apply hA
  left
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨w^2/(t : ℚ),?_⟩
  rw [he] at hw
  field_simp
  linear_combination hw

/-- The negative mixed radicands of regular coefficients are not Gaussian fourth powers. -/
theorem mixed_radicand_not_gaussian_fourth (a : Fin 4 → ℕ) (ha : ∀ i, 0 < a i)
    (hA : ¬ PrincipalType a) (k : Pattern) (hk : shape k = (1,2,1)) :
    ¬ ∃ x y : ℚ, ((x : ℂ)+(y : ℂ)*Complex.I)^4 = -((coefficientRadicand a k : ℕ) : ℂ) := by
  let R := coefficientRadicand a k
  have hR : 0 < (R : ℚ) := by exact_mod_cast (coefficientRadicand_bounds a ha k).1
  intro h
  have hc : ((R : ℚ) : ℂ) = (R : ℂ) := by norm_cast
  change ∃ x y : ℚ, ((x : ℂ)+(y : ℂ)*Complex.I)^4 = -(R : ℂ) at h
  rw [← hc] at h
  obtain ⟨w,hw⟩ := (negative_gaussian_fourth_iff hR).mp h
  obtain ⟨σ,hσ⟩ := mixed_placement k hk
  have hReindex := coefficientRadicand_reindex a k σ
  rw [show (fun i => k (σ i)) = ![2,0,1,1] from funext hσ] at hReindex
  have he : R = a (σ 0)*a (σ 1)^3*a (σ 2)^2*a (σ 3)^2 := by
    change coefficientRadicand a k = _
    rw [← hReindex]
    unfold coefficientRadicand
    rw [Fin.prod_univ_four]
    change a (σ 0)^1*a (σ 1)^3*a (σ 2)^2*a (σ 3)^2 = _
    rw [pow_one]
  apply hA
  right
  refine ⟨σ,w,?_⟩
  rw [he] at hw
  push_cast at hw
  exact hw

end Erdos940SplitProof

namespace Erdos940SplitProof

open Finset

private theorem re_div_prime_sq (p : ℕ) (z : ℂ) :
    (z/(p : ℂ)^2).re = z.re/(p : ℝ)^2 := by
  rw [show (p : ℂ)^2 = ((p : ℝ)^2 : ℝ) by push_cast; rfl,
    div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,← div_eq_mul_inv]

/-- Normalize the split-prime Fourier trace as a sum of the real parts
of the 21 local terms divided by p². -/
theorem primeTrace_eq_traceTerms {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 4)
    {ψ : AddChar (ZMod p) ℂ} (hψ : ψ.IsPrimitive)
    (a : Fin 4 → ℕ) (ha : ∀ i, ¬p ∣ a i) :
    primeTrace a p = ∑ k ∈ tracePatterns,
      (traceTerm χ ψ (fun i => (a i : ZMod p)) k/(p : ℂ)^2).re := by
  let b (i : Fin 4) : ZMod p := a i
  have hb (i : Fin 4) : b i ≠ 0 :=
    fun h => ha i ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hId := quartic_trace_identity hχ hψ b hb
  rw [ZMod.card] at hId
  let T := ∑ k ∈ tracePatterns, traceTerm χ ψ b k
  have hC : (p : ℂ)*(count b 0 : ℂ) = (p : ℂ)^4+((p : ℂ)-1)*T := hId
  have hR := congrArg Complex.re hC
  have hE : (p : ℝ)*(count b 0 : ℝ) = (p : ℝ)^4+((p : ℝ)-1)*T.re := by
    simpa [pow_succ,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]
      using hR
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ)-1 ≠ 0 := by linarith
  simp_rw [re_div_prime_sq]
  rw [← Finset.sum_div]
  have hTr : (∑ k ∈ tracePatterns, (traceTerm χ ψ b k).re) = T.re := by
    unfold T
    exact (Complex.re_sum _ _).symm
  change ((count b 0 : ℝ)-(p : ℝ)^3)/((p : ℝ)*((p : ℝ)-1)) =
    (∑ k ∈ tracePatterns, (traceTerm χ ψ b k).re)/(p : ℝ)^2
  rw [hTr]
  field_simp
  linear_combination hE

def quadraticPattern : Pattern := fun _ => 1

theorem quadraticPattern_mem : quadraticPattern ∈ tracePatterns := by decide

set_option maxHeartbeats 600000 in
/-- The all-twos term contributes the ordinary quadratic character. -/
theorem quadratic_trace_term {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 4)
    {ψ : AddChar (ZMod p) ℂ} (hψ : ψ.IsPrimitive) (a : Fin 4 → ℕ) :
    (traceTerm χ ψ (fun i => (a i : ZMod p)) quadraticPattern/(p : ℂ)^2).re =
      quadraticComponent a p := by
  let b (i : Fin 4) : ZMod p := a i
  let G : ℂ := gaussSum (χ^2) ψ
  have hs : (χ^2)^2=1 := by
    rw [← pow_mul,show (2 : ℕ)*2=4 by decide,← hχ,pow_orderOf_eq_one]
  have hi : (χ^2)⁻¹=χ^2 := inv_eq_of_mul_eq_one_right (by rwa [← pow_two])
  have hG : G^2 = (p : ℂ) := by
    simpa only [G,ZMod.card] using (split_gauss_phases hχ hψ).1
  have hG4 : G^4 = (p : ℂ)^2 := by
    rw [show (4 : ℕ) = 2*2 by decide,pow_mul,hG]
  have hTrace : traceTerm χ ψ b quadraticPattern = (χ^2) (∏ i, b i)*(p : ℂ)^2 := by
    have hk (i : Fin 4) : exponent (quadraticPattern i) = 2 := rfl
    unfold traceTerm
    simp only [hk,hi,Finset.prod_mul_distrib,← map_prod,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin]
    rw [show gaussSum (χ^2) ψ ^ 4 = (p : ℂ)^2 from hG4]
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hSym : (χ^2) (∏ i, b i) = (legendreSym p ((∏ i, a i : ℕ) : ℤ) : ℂ) := by
    rw [quartic_sq_eq_quadratic hp2 hχ]
    simp only [b,quadratic_apply,legendreSym,Int.cast_natCast,Int.cast_prod,Nat.cast_prod]
  change (traceTerm χ ψ b quadraticPattern/(p : ℂ)^2).re = _
  rw [hTrace,mul_div_cancel_right₀ _ (pow_ne_zero 2 hp0),hSym,Complex.intCast_re]
  unfold quadraticComponent
  rw [jacobiSym.legendreSym.to_jacobiSym]

/-- The split correction consists exactly of the twenty terms left after
the ordinary quadratic contribution has been removed. -/
theorem split_correction_eq_other_terms {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 4)
    {ψ : AddChar (ZMod p) ℂ} (hψ : ψ.IsPrimitive)
    (a : Fin 4 → ℕ) (ha : ∀ i, ¬p ∣ a i) :
    primeTrace a p-quadraticComponent a p =
      ∑ k ∈ tracePatterns.erase quadraticPattern,
        (traceTerm χ ψ (fun i => (a i : ZMod p)) k/(p : ℂ)^2).re := by
  rw [primeTrace_eq_traceTerms hχ hψ a ha,← Finset.sum_erase_add _ _ quadraticPattern_mem,
    quadratic_trace_term hp2 hχ hψ,add_sub_cancel_right]

end Erdos940SplitProof

namespace Erdos940SplitProofGaussianCRT

abbrev Res (m : ℕ) := QuadraticAlgebra (ZMod m) (-1) 0

/-- Reduction of the two coordinates to a divisor of the period. -/
def restrict {m n : ℕ} (h : n ∣ m) : Res m →+* Res n where
  toFun z := ⟨ZMod.castHom h (ZMod n) z.re, ZMod.castHom h (ZMod n) z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by
    ext <;> simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, map_one, map_zero]
  map_add' z w := by
    ext <;> simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
  map_mul' z w := by
    ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      map_add, map_mul, map_zero, map_one, map_neg]

def reduce (m : ℕ) : GaussianInt →+* Res m where
  toFun z := ⟨(z.re : ZMod m), (z.im : ZMod m)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]

@[simp] theorem restrict_reduce {m n : ℕ} (h : n ∣ m) (z : GaussianInt) :
    restrict h (reduce m z) = reduce n z := by
  ext
  · change (ZMod.castHom h (ZMod n)) (z.re : ZMod m) = (z.re : ZMod n)
    rw [map_intCast]
  · change (ZMod.castHom h (ZMod n)) (z.im : ZMod m) = (z.im : ZMod n)
    rw [map_intCast]

private theorem integer_crt_apply_intCast {m n : ℕ} (h : m.Coprime n) (k : ℤ) :
    ZMod.chineseRemainder h (k : ZMod (m*n)) = ((k : ZMod m),(k : ZMod n)) := by
  rw [map_intCast]
  rfl

private theorem restrict_crt_coordinates {m n : ℕ} (h : m.Coprime n) (z : ZMod (m*n)) :
    ((ZMod.castHom (dvd_mul_right m n) (ZMod m) z), (ZMod.castHom (dvd_mul_left n m) (ZMod n) z)) =
      ZMod.chineseRemainder h z := by
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective z
  rw [map_intCast,map_intCast,integer_crt_apply_intCast]

/-- Gaussian CRT, with the inverse computed separately on the coordinates. -/
def gaussianCRT {m n : ℕ} (h : m.Coprime n) : Res (m*n) ≃+* Res m × Res n where
  toFun z := (restrict (dvd_mul_right m n) z, restrict (dvd_mul_left n m) z)
  invFun z := ⟨(ZMod.chineseRemainder h).symm (z.1.re,z.2.re),
    (ZMod.chineseRemainder h).symm (z.1.im,z.2.im)⟩
  left_inv z := by
    apply QuadraticAlgebra.ext
    · change (ZMod.chineseRemainder h).symm
        (ZMod.castHom (dvd_mul_right m n) (ZMod m) z.re,
          ZMod.castHom (dvd_mul_left n m) (ZMod n) z.re) = z.re
      rw [restrict_crt_coordinates h,RingEquiv.symm_apply_apply]
    · change (ZMod.chineseRemainder h).symm
        (ZMod.castHom (dvd_mul_right m n) (ZMod m) z.im,
          ZMod.castHom (dvd_mul_left n m) (ZMod n) z.im) = z.im
      rw [restrict_crt_coordinates h,RingEquiv.symm_apply_apply]
  right_inv z := by
    have hRe := (ZMod.chineseRemainder h).apply_symm_apply (z.1.re,z.2.re)
    have hIm := (ZMod.chineseRemainder h).apply_symm_apply (z.1.im,z.2.im)
    rw [← restrict_crt_coordinates h] at hRe hIm
    exact Prod.ext
      (QuadraticAlgebra.ext (congrArg Prod.fst hRe) (congrArg Prod.fst hIm))
      (QuadraticAlgebra.ext (congrArg Prod.snd hRe) (congrArg Prod.snd hIm))
  map_mul' z w := Prod.ext (map_mul _ _ _) (map_mul _ _ _)
  map_add' z w := Prod.ext (map_add _ _ _) (map_add _ _ _)

theorem crt_units {m n : ℕ} (h : m.Coprime n) (u : (Res m)ˣ) (v : (Res n)ˣ) :
    ∃ w : (Res (m*n))ˣ, restrict (dvd_mul_right m n) (w : Res (m*n)) = u ∧
      restrict (dvd_mul_left n m) (w : Res (m*n)) = v := by
  let uv : (Res m × Res n)ˣ :=
    ⟨((u : Res m),(v : Res n)), ((↑u⁻¹ : Res m),(↑v⁻¹ : Res n)),
      Prod.ext (u.val_inv) (v.val_inv), Prod.ext (u.inv_val) (v.inv_val)⟩
  let w := Units.map (gaussianCRT h).symm.toMonoidHom uv
  have hw : (gaussianCRT h) (w : Res (m*n)) = ((u : Res m),(v : Res n)) :=
    (gaussianCRT h).apply_symm_apply ((u : Res m),(v : Res n))
  exact ⟨w, congrArg Prod.fst hw, congrArg Prod.snd hw⟩

end Erdos940SplitProofGaussianCRT

namespace Erdos940SplitProofGaussianCRT

open Finset

/-- A product character on a pair of relatively prime periods. -/
noncomputable def pairCharacter {m n : ℕ} (A : MulChar (Res m) ℂ)
    (B : MulChar (Res n) ℂ) : MulChar (Res (m*n)) ℂ :=
  MulChar.ofUnitHom
    ((A.toUnitHom.comp (Units.map (restrict (dvd_mul_right m n)).toMonoidHom)) *
      (B.toUnitHom.comp (Units.map (restrict (dvd_mul_left n m)).toMonoidHom)))

theorem pairCharacter_eval {m n : ℕ} (A : MulChar (Res m) ℂ)
    (B : MulChar (Res n) ℂ) (x : (Res (m*n))ˣ) :
    pairCharacter A B (x : Res (m*n)) =
      A (restrict (dvd_mul_right m n) (x : Res (m*n))) *
        B (restrict (dvd_mul_left n m) (x : Res (m*n))) := by
  rw [pairCharacter,MulChar.ofUnitHom_coe]
  simp only [MonoidHom.mul_apply,Units.val_mul,MonoidHom.comp_apply,MulChar.coe_toUnitHom,
    Units.coe_map]
  rfl

theorem pairCharacter_eval_reduce {m n : ℕ} (A : MulChar (Res m) ℂ)
    (B : MulChar (Res n) ℂ) (z : GaussianInt) (hz : IsUnit (reduce (m*n) z)) :
    pairCharacter A B (reduce (m*n) z) = A (reduce m z)*B (reduce n z) := by
  simpa only [hz.unit_spec,restrict_reduce] using pairCharacter_eval A B hz.unit

theorem pairCharacter_eq_one {m n : ℕ} (h : m.Coprime n)
    (A : MulChar (Res m) ℂ) (B : MulChar (Res n) ℂ) :
    pairCharacter A B = 1 ↔ A = 1 ∧ B = 1 := by
  constructor
  · intro hAB
    constructor
    · ext u
      obtain ⟨w,hw₁,hw₂⟩ := crt_units h u 1
      have hw := pairCharacter_eval A B w
      rw [hAB, MulChar.one_apply_coe, hw₁,hw₂,Units.val_one,map_one,mul_one] at hw
      rw [MulChar.one_apply_coe, ←hw]
    · ext v
      obtain ⟨w,hw₁,hw₂⟩ := crt_units h 1 v
      have hw := pairCharacter_eval A B w
      rw [hAB, MulChar.one_apply_coe, hw₁,hw₂,Units.val_one,map_one,one_mul] at hw
      rw [MulChar.one_apply_coe, ←hw]
  · rintro ⟨rfl,rfl⟩
    ext w
    rw [pairCharacter_eval,MulChar.one_apply_coe]
    have hm : IsUnit (restrict (dvd_mul_right m n) (w : Res (m*n))) :=
      w.isUnit.map (restrict (dvd_mul_right m n)).toMonoidHom
    have hn : IsUnit (restrict (dvd_mul_left n m) (w : Res (m*n))) :=
      w.isUnit.map (restrict (dvd_mul_left n m)).toMonoidHom
    rw [MulChar.one_apply hm,MulChar.one_apply hn,one_mul]

/-- Independent local characters give an evaluable product on a single
period. The product is principal exactly when all its factors are. -/
theorem exists_product_character (s : Finset ℕ) (period : ℕ → ℕ)
    (hDistinct : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (period i).Coprime (period j))
    (base : ℕ) (hBase : ∀ i ∈ s, (period i).Coprime base)
    (A : MulChar (Res base) ℂ) (C : ∀ i, MulChar (Res (period i)) ℂ) :
    ∃ θ : MulChar (Res ((∏ i ∈ s, period i)*base)) ℂ,
      (θ=1 ↔ A=1 ∧ ∀ i ∈ s, C i=1) ∧
      ∀ z : GaussianInt, IsUnit (reduce ((∏ i ∈ s, period i)*base) z) →
        θ (reduce ((∏ i ∈ s, period i)*base) z) =
          A (reduce base z)*(∏ i ∈ s, C i (reduce (period i) z)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (∏ j ∈ (∅ : Finset ℕ), period j)*base = base by simp]
    simpa using (show ∃ θ : MulChar (Res base) ℂ,
      (θ=1 ↔ A=1) ∧ ∀ z : GaussianInt, IsUnit (reduce base z) →
        θ (reduce base z)=A (reduce base z) from ⟨A,Iff.rfl,fun _ _ => rfl⟩)
  | @insert i s hi ih =>
    obtain ⟨θ,hθp,hθe⟩ := ih
      (fun j hj k hk hne => hDistinct j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hne)
      (fun j hj => hBase j (mem_insert_of_mem hj))
    have hCoprime : (period i).Coprime ((∏ j ∈ s, period j)*base) :=
      Nat.Coprime.mul_right
        (Nat.Coprime.prod_right fun j hj =>
          hDistinct i (mem_insert_self _ _) j (mem_insert_of_mem hj)
            (fun h => hi (h ▸ hj)))
        (hBase i (mem_insert_self _ _))
    rw [show (∏ j ∈ insert i s, period j)*base = period i*((∏ j ∈ s, period j)*base) by
      rw [Finset.prod_insert hi,mul_assoc]]
    refine ⟨pairCharacter (C i) θ, ?_, ?_⟩
    · rw [pairCharacter_eq_one hCoprime, hθp]
      simp only [Finset.mem_insert, forall_eq_or_imp]
      tauto
    · intro z hz
      have hUnit : IsUnit (reduce ((∏ j ∈ s, period j)*base) z) := by
        have hUnit' : IsUnit (restrict (dvd_mul_left ((∏ j ∈ s, period j)*base) (period i))
            (reduce (period i*((∏ j ∈ s, period j)*base)) z)) :=
          hz.map (restrict (dvd_mul_left ((∏ j ∈ s, period j)*base) (period i))).toMonoidHom
        rwa [restrict_reduce] at hUnit'
      rw [pairCharacter_eval_reduce _ _ _ hz, hθe z hUnit, Finset.prod_insert hi]
      ac_rfl

end Erdos940SplitProofGaussianCRT

namespace Erdos940SplitProofGaussianCRT

open Finset Complex

def oddFactors (R : ℕ) : Finset ℕ := R.primeFactors.erase 2

def radicandPeriod (R : ℕ) : ℕ := (∏ q ∈ oddFactors R, q)*8

theorem mem_oddFactors {R q : ℕ} (h : q ∈ oddFactors R) : q.Prime ∧ q ≠ 2 ∧ q ∣ R := by
  obtain ⟨hq2,hq⟩ := Finset.mem_erase.mp h
  exact ⟨Nat.prime_of_mem_primeFactors hq,hq2,Nat.dvd_of_mem_primeFactors hq⟩

theorem radicandPeriod_pos (R : ℕ) : 0 < radicandPeriod R :=
  Nat.mul_pos (Finset.prod_pos fun _ h => (mem_oddFactors h).1.pos) (by decide)

theorem even_radicandPeriod (R : ℕ) : 2 ∣ radicandPeriod R := by
  exact dvd_mul_of_dvd_right (by decide : 2 ∣ 8) _

theorem radicandPeriod_le {R : ℕ} (hR : 0 < R) : radicandPeriod R ≤ 8*R := by
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q) (Finset.erase_subset 2 R.primeFactors)
  have h := Nat.le_of_dvd hR (hd.trans (Nat.prod_primeFactors_dvd R))
  rw [radicandPeriod,mul_comm]
  exact Nat.mul_le_mul_left 8 h

theorem oddFactors_coprime {R : ℕ} {i j : ℕ} (hi : i ∈ oddFactors R)
    (hj : j ∈ oddFactors R) (hne : i ≠ j) : i.Coprime j :=
  (Nat.coprime_primes (mem_oddFactors hi).1 (mem_oddFactors hj).1).mpr hne

theorem oddFactors_coprime_eight {R q : ℕ} (h : q ∈ oddFactors R) : q.Coprime 8 := by
  have hh := (Nat.coprime_primes (mem_oddFactors h).1 Nat.prime_two).mpr (mem_oddFactors h).2.1
  exact hh.pow_right 3

theorem radicand_factorization {R : ℕ} (hR : R ≠ 0) :
    R = 2^R.factorization 2*(∏ q ∈ oddFactors R, q^R.factorization q) := by
  nth_rw 1 [Nat.prod_primeFactors_pow_factorization hR]
  change (∏ q ∈ R.primeFactors, q^R.factorization q) =
    2^R.factorization 2*(∏ q ∈ oddFactors R, q^R.factorization q)
  by_cases h : 2 ∈ R.primeFactors
  · exact (Finset.mul_prod_erase _ _ h).symm
  · have he : R.factorization 2 = 0 := by
      exact Finsupp.notMem_support_iff.mp h
    simp [oddFactors,Finset.erase_eq_of_notMem h,he]

theorem radicandPeriod_coprime_prime {R p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpR : ¬ p ∣ R) : p.Coprime (radicandPeriod R) := by
  apply Nat.Coprime.mul_right
  · apply Nat.Coprime.prod_right
    intro q hq
    exact (Nat.coprime_primes hp (mem_oddFactors hq).1).mpr
      (fun h => hpR (h ▸ (mem_oddFactors hq).2.2))
  · exact ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_right 3

theorem norm_reduce (m : ℕ) (z : GaussianInt) :
    (reduce m z).norm=(z.norm : ZMod m) := by
  rw [QuadraticAlgebra.norm_def,Zsqrtd.norm_def]
  change (z.re : ZMod m)*(z.re : ZMod m)+0*(z.re : ZMod m)*(z.im : ZMod m)-
    (-1)*(z.im : ZMod m)*(z.im : ZMod m) = ((z.re*z.re-(-1)*z.im*z.im : ℤ) : ZMod m)
  push_cast
  ring

theorem unit_reduce_of_norm_coprime {m p : ℕ} (z : GaussianInt) (hN : z.norm=(p : ℤ))
    (h : p.Coprime m) : IsUnit (reduce m z) := by
  apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
  rw [norm_reduce, hN,Int.cast_natCast]
  exact (ZMod.isUnit_iff_coprime _ _).mpr h

private theorem odd_factors_fourth {R : ℕ} (h : ∀ q ∈ oddFactors R, 4 ∣ R.factorization q) :
    ∃ w : ℕ, (∏ q ∈ oddFactors R, q^R.factorization q) = w^4 := by
  refine ⟨∏ q ∈ oddFactors R, q^(R.factorization q/4),?_⟩
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro q hq
  rw [← pow_mul]
  congr 1
  have := Nat.mod_add_div (R.factorization q) 4
  rw [Nat.mod_eq_zero_of_dvd (h q hq),zero_add,mul_comm] at this
  exact this.symm

/-- If the independent local exponents all vanish modulo four, the signed
radicand is the fourth power of a Gaussian integer. -/
theorem gaussian_fourth_of_local_orders {R : ℕ} (hR : R ≠ 0) (negative : Bool)
    (hOdd : ∀ q ∈ oddFactors R, 4 ∣ R.factorization q)
    (hTwo : 4 ∣ R.factorization 2+2*(if negative then 1 else 0)) :
    ∃ w : GaussianInt, (w : ℂ)^4 = (if negative then -(R : ℂ) else (R : ℂ)) := by
  obtain ⟨w,hw⟩ := odd_factors_fourth hOdd
  have hRepr := radicand_factorization hR
  rw [hw] at hRepr
  cases negative
  · simp only [Bool.false_eq_true,if_false,mul_zero,add_zero] at hTwo ⊢
    let k := 2^(R.factorization 2/4)*w
    have hRk : R=k^4 := by
      have he : (R.factorization 2/4)*4=R.factorization 2 := by
        obtain ⟨j,hj⟩ := hTwo
        omega
      change R=(2^(R.factorization 2/4)*w)^4
      rwa [mul_pow,← pow_mul,he]
    refine ⟨(k : GaussianInt),?_⟩
    simpa using congrArg (fun x : ℕ => (x : ℂ)) hRk.symm
  · simp only [if_true, mul_one] at hTwo ⊢
    let k := 2^(R.factorization 2/4)*w
    have he : R.factorization 2=(R.factorization 2/4)*4+2 := by
      obtain ⟨j,hj⟩ := hTwo
      omega
    have hRk : R=4*k^4 := by
      change R=4*(2^(R.factorization 2/4)*w)^4
      nth_rw 1 [hRepr]
      rw [mul_pow,← pow_mul]
      nth_rw 1 [he]
      rw [pow_add]
      ring
    refine ⟨⟨k,k⟩,?_⟩
    rw [hRk,GaussianInt.toComplex_def]
    push_cast
    have hh : ((1 : ℂ)+I)^4 = -4 := by
      rw [show (4 : ℕ)=2*2 by decide, pow_mul, add_sq, I_sq]
      ring_nf
      rw [I_sq]
      norm_num
    rw [← show (k : ℂ)*(1+I)=(k : ℂ)+(k : ℂ)*I by ring, mul_pow,hh]
    ring

end Erdos940SplitProofGaussianCRT

namespace Erdos940SplitProofGaussian

open Finset

/-- After whole periods cancel, the prefix sum can contain fewer than m terms. -/
theorem periodic_prefix_bound {f : ℕ → ℂ} {m : ℕ} {A : ℝ}
    (hm : 0 < m) (hp : Function.Periodic f m)
    (hzero : ∑ i ∈ range m, f i = 0) (hA : ∀ i, ‖f i‖ ≤ A) (N : ℕ) :
    ‖∑ i ∈ range N, f i‖ ≤ m*A := by
  have hA0 : 0 ≤ A := (norm_nonneg (f 0)).trans (hA 0)
  have hshift (k i : ℕ) : f (m*k+i) = f i := by
    simpa [nsmul_eq_mul,add_comm,mul_comm] using hp.nsmul k i
  have hblocks (k : ℕ) : ∑ i ∈ range (m*k), f i = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,sum_range_add,ih,zero_add]
      simpa only [hshift] using hzero
  have hmod : (∑ i ∈ range N, f i) = ∑ i ∈ range (N%m), f i := by
    conv_lhs => rw [← Nat.div_add_mod N m,sum_range_add,hblocks,zero_add]
    simp_rw [hshift]
  rw [hmod]
  calc
    _ ≤ ∑ i ∈ range (N%m), ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ range (N%m), A := sum_le_sum fun i _ => hA i
    _ ≤ _ := by
      simp only [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt N hm).le) hA0

/-- Summation by parts controls a weighted incomplete period by the endpoint
weight and the total discrete variation. -/
theorem periodic_weighted_bound {f : ℕ → ℂ} {m : ℕ} {A : ℝ}
    (hm : 0 < m) (hp : Function.Periodic f m)
    (hzero : ∑ i ∈ range m, f i = 0) (hA : ∀ i, ‖f i‖ ≤ A)
    (w : ℕ → ℂ) (N : ℕ) :
    ‖∑ i ∈ range N, w i*f i‖ ≤
      (m*A)*(‖w (N-1)‖ + ∑ i ∈ range (N-1), ‖w (i+1)-w i‖) := by
  let S (j : ℕ) := ∑ i ∈ range j, f i
  have hS (j : ℕ) : ‖S j‖ ≤ m*A := periodic_prefix_bound hm hp hzero hA j
  have hparts : ∑ i ∈ range N, w i*f i =
      w (N-1)*S N - ∑ i ∈ range (N-1), (w (i+1)-w i)*S (i+1) :=
    sum_range_by_parts w f N
  rw [hparts]
  calc
    _ ≤ ‖w (N-1)*S N‖ + ‖∑ i ∈ range (N-1), (w (i+1)-w i)*S (i+1)‖ :=
      norm_sub_le _ _
    _ ≤ ‖w (N-1)‖*(m*A) + ∑ i ∈ range (N-1), ‖w (i+1)-w i‖*(m*A) := by
      apply add_le_add
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hS N) (norm_nonneg _)
      · refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hS (i+1)) (norm_nonneg _)
    _ = _ := by rw [← sum_mul,← add_mul,mul_comm]

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

open Finset

private noncomputable def periodMean (f : ℤ → ℂ) (m : ℕ) : ℂ :=
  (∑ i ∈ range m, f i)/(m : ℂ)

private theorem sum_full_period_at {f : ℤ → ℂ} {m : ℕ} (hm : 0 < m)
    (hf : Function.Periodic f (m : ℤ)) (a : ℤ) :
    (∑ i ∈ range m, f (a+i)) = ∑ i ∈ range m, f i := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let S (b : ℤ) := ∑ i ∈ range (n+1), f (b+i)
  have hS : Function.Periodic S (1 : ℤ) := by
    intro b
    have hShift (i : ℕ) : b+1+(i : ℤ) = b+((i+1 : ℕ) : ℤ) := by
      push_cast
      ring
    have hleft : S (b+1) = (∑ i ∈ range n, f (b+((i+1 : ℕ) : ℤ))) + f b := by
      dsimp [S]
      rw [sum_range_succ]
      simp_rw [hShift]
      simpa [Nat.cast_add] using congrArg (fun z => (∑ i ∈ range n, f (b+((i+1 : ℕ) : ℤ))) + z) (hf b)
    have hright : S b = (∑ i ∈ range n, f (b+((i+1 : ℕ) : ℤ))) + f b := by
      dsimp [S]
      simp only [sum_range_succ',Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
    exact hleft.trans hright.symm
  simpa [zero_add,zsmul_eq_mul,mul_one,S] using (hS.zsmul a) 0

private theorem norm_periodMean_le {f : ℤ → ℂ} {m : ℕ} {A : ℝ} (hm : 0 < m)
    (hA : ∀ i, ‖f i‖ ≤ A) : ‖periodMean f m‖ ≤ A := by
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  rw [periodMean,norm_div,Complex.norm_natCast,div_le_iff₀ hM]
  have hNorm : ‖∑ i ∈ range m, f (i : ℤ)‖ ≤ ∑ _ ∈ range m, A :=
    (norm_sum_le _ _).trans (sum_le_sum fun i _ => hA i)
  simpa only [sum_const,card_range,nsmul_eq_mul,mul_comm] using hNorm

/-- A centered periodic sequence has a weighted interval sum controlled by
the discrete variation of the weight, uniformly in the integer start. -/
theorem centered_periodic_interval_bound {f : ℤ → ℂ} {m : ℕ} {A : ℝ}
    (hm : 0 < m) (hf : Function.Periodic f (m : ℤ)) (hA : ∀ i, ‖f i‖ ≤ A)
    (w : ℤ → ℂ) (a : ℤ) (N : ℕ) :
    ‖∑ i ∈ range N, w (a+i)*(f (a+i)-periodMean f m)‖ ≤
      (m*(2*A))*(‖w (a+((N-1 : ℕ) : ℤ))‖ +
        ∑ i ∈ range (N-1), ‖w (a+((i+1 : ℕ) : ℤ))-w (a+i)‖) := by
  let g (i : ℕ) := f (a+i)-periodMean f m
  have hp : Function.Periodic g m := by
    intro i
    dsimp [g]
    rw [← add_assoc,hf (a+(i : ℤ))]
  have hzero : ∑ i ∈ range m, g i = 0 := by
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [g,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    rw [sum_full_period_at hm hf a,periodMean]
    field_simp
    ring
  have hBound (i : ℕ) : ‖g i‖ ≤ 2*A := by
    have h := add_le_add (hA (a+i)) (norm_periodMean_le hm hA)
    simpa only [two_mul] using (norm_sub_le _ _).trans h
  exact periodic_weighted_bound hm hp hzero hBound (fun i => w (a+i)) N

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

open Finset

private noncomputable def variationCost (w : ℤ → ℂ) (a : ℤ) (N : ℕ) : ℝ :=
  ‖w (a+((N-1 : ℕ) : ℤ))‖ +
    ∑ i ∈ range (N-1), ‖w (a+((i+1 : ℕ) : ℤ))-w (a+i)‖

/-- Centering along rows and then along columns leaves a term proportional
to the side length, provided the constant part cancels. -/
theorem weighted_square_cancel {f w : ℤ → ℤ → ℂ} {m : ℕ} {A K : ℝ}
    (hm : 0 < m) (hA : ∀ x y, ‖f x y‖ ≤ A)
    (hx : ∀ y, Function.Periodic (fun x => f x y) (m : ℤ))
    (hy : ∀ x, Function.Periodic (f x) (m : ℤ))
    (a : ℤ) (N : ℕ)
    (hX : ∀ y, variationCost (fun x => w x y) a N ≤ K)
    (hY : ∀ x, variationCost (w x) a N ≤ K)
    (hMean : periodMean (fun x => periodMean (f x) m) m = 0 ∨
      (∑ i ∈ range N, ∑ j ∈ range N, w (a+i) (a+j)) = 0) :
    ‖∑ i ∈ range N, ∑ j ∈ range N, w (a+i) (a+j)*f (a+i) (a+j)‖ ≤
      4*m*A*K*N := by
  let v (i : ℕ) : ℤ := a+i
  let g (x : ℤ) : ℂ := periodMean (f x) m
  let μ : ℂ := periodMean g m
  let U : ℂ := ∑ i ∈ range N, ∑ j ∈ range N, w (v i) (v j)*(f (v i) (v j)-g (v i))
  let V : ℂ := ∑ j ∈ range N, ∑ i ∈ range N, w (v i) (v j)*(g (v i)-μ)
  let W : ℂ := ∑ i ∈ range N, ∑ j ∈ range N, w (v i) (v j)
  have ha₀ : 0 ≤ A := (norm_nonneg (f 0 0)).trans (hA 0 0)
  have hScale : 0 ≤ (m : ℝ)*(2*A) := by positivity
  have hg (x : ℤ) : ‖g x‖ ≤ A := norm_periodMean_le hm (hA x)
  have hgP : Function.Periodic g (m : ℤ) := by
    intro x
    dsimp [g,periodMean]
    congr 1
    exact sum_congr rfl fun y _ => hx y x
  have hU : ‖U‖ ≤ (N : ℝ)*(m*(2*A)*K) := by
    calc
      _ ≤ ∑ i ∈ range N, ‖∑ j ∈ range N, w (v i) (v j)*(f (v i) (v j)-g (v i))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ ∈ range N, (m*(2*A)*K) := by
        apply sum_le_sum
        intro i _
        exact (centered_periodic_interval_bound hm (hy (v i)) (hA (v i)) (w (v i)) a N).trans
          (mul_le_mul_of_nonneg_left (hY (v i)) hScale)
      _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]
  have hV : ‖V‖ ≤ (N : ℝ)*(m*(2*A)*K) := by
    calc
      _ ≤ ∑ j ∈ range N, ‖∑ i ∈ range N, w (v i) (v j)*(g (v i)-μ)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ ∈ range N, (m*(2*A)*K) := by
        apply sum_le_sum
        intro j _
        exact (centered_periodic_interval_bound hm hgP hg (fun x => w x (v j)) a N).trans
          (mul_le_mul_of_nonneg_left (hX (v j)) hScale)
      _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]
  have hsplit : ∑ i ∈ range N, ∑ j ∈ range N, w (v i) (v j)*f (v i) (v j) =
      U+V+W*μ := by
    calc
      _ = ∑ i ∈ range N, ∑ j ∈ range N,
          (w (v i) (v j)*(f (v i) (v j)-g (v i)) +
            w (v i) (v j)*(g (v i)-μ) + w (v i) (v j)*μ) := by
        apply sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        ring
      _ = _ := by
        have hSwap : (∑ i ∈ range N, ∑ j ∈ range N,
            w (v i) (v j)*(g (v i)-μ)) = V :=
          Finset.sum_comm
        have hConst : (∑ i ∈ range N, ∑ j ∈ range N, w (v i) (v j)*μ) = W*μ := by
          simp only [← sum_mul,W]
        simp only [sum_add_distrib,hSwap,hConst,U]
  have hzero : W*μ = 0 := hMean.elim (fun h => mul_eq_zero_of_right _ h)
    (fun h => mul_eq_zero_of_left h _)
  change ‖∑ i ∈ range N, ∑ j ∈ range N, w (v i) (v j)*f (v i) (v j)‖ ≤ _
  rw [hsplit,hzero,add_zero]
  calc
    _ ≤ ‖U‖+‖V‖ := norm_add_le _ _
    _ ≤ (N : ℝ)*(m*(2*A)*K)+(N : ℝ)*(m*(2*A)*K) := add_le_add hU hV
    _ = _ := by ring

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

open Finset

/-- A quarter turn reverses an angular weight of exponent two. Thus its
unweighted sum over a centered square, or a disk inside it, vanishes. -/
theorem centered_square_rotation_zero (w : ℤ → ℤ → ℂ)
    (hRot : ∀ x y, w (-y) x = -w x y) (R : ℕ) :
    (∑ i ∈ range (2*R+1), ∑ j ∈ range (2*R+1),
      w (-(R : ℤ)+i) (-(R : ℤ)+j)) = 0 := by
  let N := 2*R+1
  let d (i : ℕ) : ℤ := -(R : ℤ)+i
  let S : ℂ := ∑ i ∈ range N, ∑ j ∈ range N, w (d i) (d j)
  have hflip (j : ℕ) (hj : j ∈ range N) : d (N-1-j) = -d j := by
    have h' := mem_range.mp hj
    dsimp [N,d] at *
    omega
  have hReflect (i : ℕ) :
      (∑ j ∈ range N, w (d j) (d i)) = ∑ j ∈ range N, w (-d j) (d i) := by
    rw [← sum_range_reflect (fun j => w (d j) (d i)) N]
    exact sum_congr rfl fun j hj => congrArg (fun x => w x (d i)) (hflip j hj)
  have hNeg : S = -S := by
    calc
      S = ∑ i ∈ range N, ∑ j ∈ range N, w (d j) (d i) := sum_comm
      _ = ∑ i ∈ range N, ∑ j ∈ range N, w (-d j) (d i) :=
        sum_congr rfl fun i _ => hReflect i
      _ = -S := by simp only [hRot,sum_neg_distrib,S]
  change S = 0
  linear_combination (1/2 : ℂ)*hNeg

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

open Finset Complex
open scoped ComplexConjugate

private noncomputable def latticeCoord (x y : ℝ) : ℂ := (x : ℂ)+(y : ℂ)*I

private noncomputable def anglePhase (x y : ℝ) : ℂ :=
  latticeCoord x y / conj (latticeCoord x y)

private theorem conj_latticeCoord (x y : ℝ) :
    conj (latticeCoord x y) = (x : ℂ)-(y : ℂ)*I := by
  simp [latticeCoord,sub_eq_add_neg]

private theorem norm_anglePhase_le_one (x y : ℝ) : ‖anglePhase x y‖ ≤ 1 := by
  unfold anglePhase
  rw [norm_div,norm_conj]
  by_cases h : ‖latticeCoord x y‖ = 0
  · simp [h]
  · rw [div_self h]

private theorem anglePhase_rotation (x y : ℝ) :
    anglePhase (-y) x = -anglePhase x y := by
  have hr : latticeCoord (-y) x = I*latticeCoord x y := by
    simp only [latticeCoord,ofReal_neg,mul_add,← mul_assoc]
    rw [mul_comm I (y : ℂ),mul_assoc,I_mul_I]
    ring
  unfold anglePhase
  rw [hr,map_mul,conj_I,neg_mul,div_neg,mul_div_mul_left _ _ I_ne_zero]

private noncomputable def diskAnglePhase (X : ℕ) (x y : ℤ) : ℂ :=
  if x^2+y^2 ≤ (X : ℤ) then anglePhase x y else 0

/-- The constant row/column mean cancels for the exact angular disk weight. -/
theorem diskAnglePhase_sum_zero (R X : ℕ) :
    (∑ i ∈ range (2*R+1), ∑ j ∈ range (2*R+1),
      diskAnglePhase X (-(R : ℤ)+i) (-(R : ℤ)+j)) = 0 := by
  apply centered_square_rotation_zero
  intro x y
  have hR : (-y)^2+x^2 = x^2+y^2 := by ring
  unfold diskAnglePhase
  rw [hR]
  push_cast
  split
  · exact anglePhase_rotation _ _
  · simp

private theorem latticeCoord_ne_zero {x y : ℝ} (hx : x ≠ 0) :
    latticeCoord x y ≠ 0 := by
  intro h
  exact hx (by simpa [latticeCoord,add_re,mul_re] using congrArg Complex.re h)

/-- The exact change of the angular phase along one coordinate. -/
theorem norm_anglePhase_sub {x : ℝ} (hx : x ≠ 0) (y z : ℝ) :
    ‖anglePhase x z-anglePhase x y‖ =
      2 * |x| * |z-y|/(‖latticeCoord x z‖*‖latticeCoord x y‖) := by
  have hZ : conj (latticeCoord x z) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr (latticeCoord_ne_zero hx)
  have hY : conj (latticeCoord x y) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr (latticeCoord_ne_zero hx)
  have hE : latticeCoord x z*conj (latticeCoord x y) -
      conj (latticeCoord x z)*latticeCoord x y =
      2*(x : ℂ)*((z-y : ℝ) : ℂ)*I := by
    rw [conj_latticeCoord,conj_latticeCoord]
    simp only [latticeCoord,ofReal_sub]
    ring
  unfold anglePhase
  rw [div_sub_div _ _ hZ hY,hE,norm_div]
  simp only [norm_mul,norm_conj,norm_I,mul_one,norm_real,Real.norm_eq_abs]
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num]

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

open Finset Complex

private theorem abs_x_le_coord_norm (x y : ℝ) : |x| ≤ ‖latticeCoord x y‖ := by
  simpa [latticeCoord,add_re,mul_re] using abs_re_le_norm (latticeCoord x y)

private theorem abs_y_le_coord_norm (x y : ℝ) : |y| ≤ ‖latticeCoord x y‖ := by
  simpa [latticeCoord,add_im,mul_im] using abs_im_le_norm (latticeCoord x y)

private theorem sum_reciprocal_steps (n k : ℕ) (hn : 0 < n) :
    (∑ j ∈ range k, (2*(n : ℝ))/(((n : ℝ)+j+1)*((n : ℝ)+j))) =
      2-(2*(n : ℝ))/((n : ℝ)+k) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  induction k with
  | zero =>
    simp only [range_zero,sum_empty,Nat.cast_zero,add_zero]
    rw [mul_div_cancel_right₀ _ hnR.ne',sub_self]
  | succ k ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    have h₁ : (n : ℝ)+k ≠ 0 := by positivity
    have h₂ : (n : ℝ)+k+1 ≠ 0 := by positivity
    rw [← add_assoc (n : ℝ) (k : ℝ) 1]
    field_simp
    ring

/-- The angular weight has total variation at most four along the
nonnegative half of any vertical line with nonzero integer abscissa. -/
theorem anglePhase_half_line_variation (x : ℤ) (hx : x ≠ 0) (R : ℕ) :
    (∑ y ∈ range R, ‖anglePhase (x : ℝ) ((y : ℝ)+1)-anglePhase (x : ℝ) y‖) ≤ 4 := by
  let n := x.natAbs
  have hn : 0 < n := Int.natAbs_pos.mpr hx
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hxR : (x : ℝ) ≠ 0 := by exact_mod_cast hx
  have hAbs : |(x : ℝ)| = (n : ℝ) := by
    rw [← Int.cast_abs]
    simpa only [Int.cast_natCast,n] using congrArg (fun j : ℤ => (j : ℝ)) (Int.abs_eq_natAbs x)
  let step (y : ℕ) : ℝ := ‖anglePhase (x : ℝ) ((y : ℝ)+1)-anglePhase (x : ℝ) y‖
  have hStep (y : ℕ) :
      step y = 2*(n : ℝ)/(‖latticeCoord x ((y : ℝ)+1)‖*‖latticeCoord x y‖) := by
    unfold step
    rw [norm_anglePhase_sub hxR,hAbs,add_sub_cancel_left,abs_one,mul_one]
  have hShort (r : ℕ) (hr : r ≤ n) : (∑ y ∈ range r, step y) ≤ 2 := by
    have hCap (y : ℕ) : step y ≤ 2/(n : ℝ) := by
      rw [hStep]
      have h₁ := abs_x_le_coord_norm (x : ℝ) ((y : ℝ)+1)
      have h₂ := abs_x_le_coord_norm (x : ℝ) y
      rw [hAbs] at h₁ h₂
      calc
        _ ≤ 2*(n : ℝ)/((n : ℝ)*n) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hnR hnR)
            (mul_le_mul h₁ h₂ hnR.le (norm_nonneg _))
        _ = _ := by rw [← div_div, mul_div_cancel_right₀ _ hnR.ne']
    calc
      _ ≤ ∑ _ ∈ range r, 2/(n : ℝ) := sum_le_sum fun y _ => hCap y
      _ = (r : ℝ)*(2/(n : ℝ)) := by simp only [sum_const,card_range,nsmul_eq_mul]
      _ ≤ (n : ℝ)*(2/(n : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)
      _ = _ := by rw [mul_div_assoc',mul_comm (n : ℝ) 2,mul_div_cancel_right₀ _ hnR.ne']
  have hTail (k : ℕ) : (∑ j ∈ range k, step (n+j)) ≤ 2 := by
    have hCap (j : ℕ) :
        step (n+j) ≤ 2*(n : ℝ)/(((n : ℝ)+j+1)*((n : ℝ)+j)) := by
      rw [hStep,Nat.cast_add]
      have h₁ := abs_y_le_coord_norm (x : ℝ) ((n : ℝ)+j+1)
      have h₂ := abs_y_le_coord_norm (x : ℝ) ((n : ℝ)+j)
      rw [abs_of_nonneg (by positivity)] at h₁
      rw [abs_of_nonneg (by positivity)] at h₂
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul h₁ h₂ (by positivity) (norm_nonneg _))
    calc
      _ ≤ ∑ j ∈ range k, 2*(n : ℝ)/(((n : ℝ)+j+1)*((n : ℝ)+j)) :=
        sum_le_sum fun j _ => hCap j
      _ = _ := sum_reciprocal_steps n k hn
      _ ≤ _ := sub_le_self _ (by positivity)
  change (∑ y ∈ range R, step y) ≤ 4
  by_cases hR : R ≤ n
  · linarith [hShort R hR]
  · rw [← Nat.add_sub_of_le (Nat.le_of_not_ge hR),sum_range_add]
    linarith [hShort n le_rfl,hTail (R-n)]

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

open Finset Complex
open scoped ComplexConjugate

private theorem anglePhase_axis (y : ℕ) :
    anglePhase 0 y = if y = 0 then 0 else -1 := by
  by_cases h : y = 0
  · simp [h,anglePhase,latticeCoord]
  · rw [if_neg h]
    have hN : (y : ℂ)*I ≠ 0 := mul_ne_zero (by exact_mod_cast h) I_ne_zero
    unfold anglePhase
    rw [conj_latticeCoord]
    simp only [latticeCoord,ofReal_zero,zero_add,zero_sub,ofReal_natCast,div_neg,div_self hN]

private theorem anglePhase_half_line_variation_all (x : ℤ) (R : ℕ) :
    (∑ y ∈ range R, ‖anglePhase (x : ℝ) ((y : ℝ)+1)-anglePhase (x : ℝ) y‖) ≤ 4 := by
  by_cases hx : x = 0
  · subst x
    rw [Int.cast_zero]
    cases R with
    | zero => simp
    | succ R =>
      simp_rw [← Nat.cast_succ,anglePhase_axis]
      rw [sum_range_succ']
      simp
  · exact anglePhase_half_line_variation x hx R

private theorem norm_diskAnglePhase_le_one (X : ℕ) (x y : ℤ) :
    ‖diskAnglePhase X x y‖ ≤ 1 := by
  unfold diskAnglePhase
  split
  · exact norm_anglePhase_le_one _ _
  · simp

private theorem anglePhase_conj (x y : ℝ) : anglePhase x (-y) = conj (anglePhase x y) := by
  have h : latticeCoord x (-y) = conj (latticeCoord x y) := by
    rw [conj_latticeCoord]
    simp [latticeCoord,sub_eq_add_neg]
  unfold anglePhase
  rw [h,map_div₀]

private theorem diskAnglePhase_conj (X : ℕ) (x y : ℤ) :
    diskAnglePhase X x (-y) = conj (diskAnglePhase X x y) := by
  unfold diskAnglePhase
  rw [neg_sq]
  split
  · rw [Int.cast_neg,anglePhase_conj]
  · simp

private theorem sum_differences (g : ℕ → ℝ) (R : ℕ) :
    (∑ i ∈ range R, (g i-g (i+1))) = g 0-g R := by
  induction R with
  | zero => simp
  | succ R ih => rw [sum_range_succ,ih]; ring

private theorem diskAnglePhase_half_line_variation (x : ℤ) (R X : ℕ) :
    (∑ y ∈ range R, ‖diskAnglePhase X x ((y : ℤ)+1)-diskAnglePhase X x y‖) ≤ 5 := by
  let P (y : ℕ) : Prop := x^2+(y : ℤ)^2 ≤ (X : ℤ)
  let g (y : ℕ) : ℝ := if P y then 1 else 0
  let δ (y : ℕ) : ℝ := ‖anglePhase (x : ℝ) ((y : ℝ)+1)-anglePhase (x : ℝ) y‖
  have hP (y : ℕ) (hy : P (y+1)) : P y := by
    dsimp [P] at *
    have ht : (0 : ℤ) ≤ y := by positivity
    nlinarith
  have hStep (y : ℕ) :
      ‖diskAnglePhase X x ((y : ℤ)+1)-diskAnglePhase X x y‖ ≤
        δ y+(g y-g (y+1)) := by
    have hsucc : ((y+1 : ℕ) : ℤ) = (y : ℤ)+1 := by push_cast; rfl
    have hnonneg : 0 ≤ δ y := norm_nonneg _
    rw [← hsucc]
    change ‖(if P (y+1) then anglePhase (x : ℝ) (((y+1 : ℕ) : ℤ) : ℝ) else 0) -
      (if P y then anglePhase (x : ℝ) (((y : ℕ) : ℤ) : ℝ) else 0)‖ ≤ δ y+(g y-g (y+1))
    by_cases hn : P (y+1)
    · have hp := hP y hn
      simp [hn,hp,g,δ]
    · by_cases hp : P y
      · simp only [hn,hp,g,if_false,if_true,zero_sub,norm_neg,sub_zero,Int.cast_natCast]
        linarith [norm_anglePhase_le_one (x : ℝ) (y : ℝ)]
      · simp [hn,hp,g,hnonneg]
  calc
    _ ≤ ∑ y ∈ range R, (δ y+(g y-g (y+1))) := sum_le_sum fun y _ => hStep y
    _ = (∑ y ∈ range R, δ y)+(g 0-g R) := by rw [sum_add_distrib,sum_differences]
    _ ≤ _ := by
      have h0 : g 0 ≤ 1 := by unfold g; split <;> norm_num
      have hR : 0 ≤ g R := by unfold g; split <;> norm_num
      linarith [anglePhase_half_line_variation_all x R]

private theorem reflected_column_cost (w : ℤ → ℂ) (R : ℕ) (K : ℝ)
    (hEnd : ∀ y, ‖w y‖ ≤ 1)
    (hEven : ∀ y : ℤ, ‖w (-(y+1)+1)-w (-(y+1))‖ = ‖w (y+1)-w y‖)
    (hBase : (∑ i ∈ range R, ‖w ((i : ℤ)+1)-w (i : ℤ)‖) ≤ K) :
    variationCost w (-(R : ℤ)) (2*R+1) ≤ 1+2*K := by
  let step (y : ℤ) : ℝ := ‖w (y+1)-w y‖
  have hReflect :
      (∑ i ∈ range R, step (-(R : ℤ)+i)) = ∑ i ∈ range R, step (i : ℤ) := by
    rw [← sum_range_reflect (fun i => step (-(R : ℤ)+i)) R]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have he : -(R : ℤ)+((R-1-i : ℕ) : ℤ) = -((i : ℤ)+1) := by omega
    rw [he]
    exact hEven (i : ℤ)
  have hPos :
      (∑ i ∈ range R, step (-(R : ℤ)+((R+i : ℕ) : ℤ))) = ∑ i ∈ range R, step (i : ℤ) := by
    apply sum_congr rfl
    intro i _
    congr 1
    push_cast
    ring
  have hN : 2*R+1-1 = R+R := by omega
  unfold variationCost
  change ‖w (-(R : ℤ)+((2*R+1-1 : ℕ) : ℤ))‖ +
    (∑ i ∈ range (2*R+1-1), ‖w (-(R : ℤ)+((i+1 : ℕ) : ℤ))-w (-(R : ℤ)+i)‖) ≤ 1+2*K
  have hstep (i : ℕ) :
      ‖w (-(R : ℤ)+((i+1 : ℕ) : ℤ))-w (-(R : ℤ)+i)‖ = step (-(R : ℤ)+i) := by
    dsimp [step]
    rw [← add_assoc]
  simp_rw [hstep]
  rw [hN,sum_range_add,hReflect,hPos]
  linarith [hEnd (-(R : ℤ)+((R+R : ℕ) : ℤ))]

private theorem diskAnglePhase_column_cost (x : ℤ) (R X : ℕ) :
    variationCost (diskAnglePhase X x) (-(R : ℤ)) (2*R+1) ≤ 11 := by
  refine (reflected_column_cost (diskAnglePhase X x) R 5 (norm_diskAnglePhase_le_one X x) ?_ ?_).trans
    (by norm_num)
  · intro y
    have h : -(y+1)+1 = -y := by omega
    rw [h,diskAnglePhase_conj,diskAnglePhase_conj,← map_sub,norm_conj,norm_sub_rev]
  · exact diskAnglePhase_half_line_variation x R X

private theorem diskAnglePhase_row_cost (y : ℤ) (R X : ℕ) :
    variationCost (fun x => diskAnglePhase X x y) (-(R : ℤ)) (2*R+1) ≤ 11 := by
  have h (x : ℤ) : diskAnglePhase X x y = -diskAnglePhase X (-y) x := by
    have he : (-y)^2+x^2 = x^2+y^2 := by ring
    unfold diskAnglePhase
    rw [he]
    push_cast
    split
    · rw [anglePhase_rotation,neg_neg]
    · simp
  have hstep (i j : ℤ) :
      ‖diskAnglePhase X i y-diskAnglePhase X j y‖ =
        ‖diskAnglePhase X (-y) i-diskAnglePhase X (-y) j‖ := by
    rw [h i,h j,show -diskAnglePhase X (-y) i - -diskAnglePhase X (-y) j =
      -(diskAnglePhase X (-y) i-diskAnglePhase X (-y) j) by ring,norm_neg]
  unfold variationCost
  simp only [hstep]
  have hEndpoint (i : ℤ) : ‖diskAnglePhase X i y‖ = ‖diskAnglePhase X (-y) i‖ := by
    rw [h i,norm_neg]
  rw [hEndpoint]
  exact diskAnglePhase_column_cost (-y) R X

/-- A bounded doubly periodic function times the angular disk weight has
a sum bounded by the period times the radius. -/
theorem angular_disk_periodic_sum_bound {f : ℤ → ℤ → ℂ} {m : ℕ} {A : ℝ}
    (hm : 0 < m) (hA : ∀ x y, ‖f x y‖ ≤ A)
    (hx : ∀ y, Function.Periodic (fun x => f x y) (m : ℤ))
    (hy : ∀ x, Function.Periodic (f x) (m : ℤ)) (R X : ℕ) :
    ‖∑ i ∈ range (2*R+1), ∑ j ∈ range (2*R+1),
      diskAnglePhase X (-(R : ℤ)+i) (-(R : ℤ)+j)*f (-(R : ℤ)+i) (-(R : ℤ)+j)‖ ≤
      4*m*A*11*((2*R+1 : ℕ) : ℝ) :=
  weighted_square_cancel hm hA hx hy (-(R : ℤ)) (2*R+1)
    (fun y => diskAnglePhase_row_cost y R X) (fun x => diskAnglePhase_column_cost x R X)
    (Or.inr (diskAnglePhase_sum_zero R X))

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

open Finset

abbrev GaussianResidue (m : ℕ) := QuadraticAlgebra (ZMod m) (-1) 0

private def gaussianResidue (m : ℕ) (x y : ℤ) : GaussianResidue m := ⟨(x : ZMod m),(y : ZMod m)⟩

private theorem gaussianResidue_periodic_left (m : ℕ) (y : ℤ) :
    Function.Periodic (fun x => gaussianResidue m x y) (m : ℤ) := by
  intro x
  simp [gaussianResidue,Int.cast_add,Int.cast_natCast]

private theorem gaussianResidue_periodic_right (m : ℕ) (x : ℤ) :
    Function.Periodic (gaussianResidue m x) (m : ℤ) := by
  intro y
  simp [gaussianResidue,Int.cast_add,Int.cast_natCast]

/-- A nonprincipal character has zero two-dimensional mean over its
rational period lattice. -/
theorem gaussianResidue_character_mean_zero {m : ℕ} [NeZero m]
    {χ : MulChar (GaussianResidue m) ℂ} (hχ : χ ≠ 1) :
    periodMean (fun x => periodMean (fun y => χ (gaussianResidue m x y)) m) m = 0 := by
  classical
  let e := (ZMod.finEquiv m).toEquiv
  let q := (QuadraticAlgebra.equivProd (-1 : ZMod m) 0).symm
  let : Fintype (GaussianResidue m) := Fintype.ofEquiv (ZMod m × ZMod m) q
  have hCast (i : Fin m) : (e i : ZMod m) = (i.val : ZMod m) := by
    have hVal : (e i).val = i.val := by
      cases m with
      | zero => exact Fin.elim0 i
      | succ m => rfl
    rw [← hVal,ZMod.natCast_zmod_val]
  have hSum : (∑ i ∈ range m, ∑ j ∈ range m,
      χ (gaussianResidue m (i : ℤ) (j : ℤ))) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range m, χ (gaussianResidue m (i : ℤ) (j : ℤ))) m]
    simp_rw [← Fin.sum_univ_eq_sum_range (fun j => χ (gaussianResidue m (_ : ℤ) (j : ℤ))) m]
    rw [← Fintype.sum_prod_type']
    let E := (Equiv.prodCongr e e).trans q
    have hE (z : Fin m × Fin m) :
        χ (gaussianResidue m (z.1.val : ℤ) (z.2.val : ℤ)) = χ (E z) := by
      simp only [gaussianResidue,E,Equiv.trans_apply,Equiv.prodCongr_apply,q,
        QuadraticAlgebra.equivProd_symm_apply,Int.cast_natCast]
      congr 1
      ext <;> exact (hCast _).symm
    rw [Fintype.sum_equiv E _ _ hE]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  unfold periodMean
  rw [← sum_div,hSum,zero_div,zero_div]

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

open Finset

private noncomputable def diskIndicator (X : ℕ) (x y : ℤ) : ℂ :=
  if x^2+y^2 ≤ (X : ℤ) then 1 else 0

private theorem diskIndicator_neg (X : ℕ) (x y : ℤ) :
    diskIndicator X x (-y) = diskIndicator X x y := by
  unfold diskIndicator
  rw [neg_sq]

private theorem diskIndicator_swap (X : ℕ) (x y : ℤ) :
    diskIndicator X x y = diskIndicator X y x := by
  unfold diskIndicator
  rw [add_comm]

private theorem diskIndicator_column_cost (x : ℤ) (R X : ℕ) :
    variationCost (diskIndicator X x) (-(R : ℤ)) (2*R+1) ≤ 3 := by
  refine (reflected_column_cost (diskIndicator X x) R 1 ?_ ?_ ?_).trans (by norm_num)
  · intro y
    unfold diskIndicator
    split <;> simp
  · intro y
    have h : -(y+1)+1 = -y := by omega
    rw [h,diskIndicator_neg,diskIndicator_neg,norm_sub_rev]
  · let P (y : ℕ) : Prop := x^2+(y : ℤ)^2 ≤ (X : ℤ)
    let g (y : ℕ) : ℝ := if P y then 1 else 0
    have hP (y : ℕ) (hy : P (y+1)) : P y := by
      dsimp [P] at *
      have ht : (0 : ℤ) ≤ y := by positivity
      nlinarith
    have hg (y : ℕ) : ‖diskIndicator X x ((y : ℤ)+1)-diskIndicator X x y‖ = g y-g (y+1) := by
      change ‖(if P (y+1) then (1 : ℂ) else 0) - (if P y then 1 else 0)‖ = g y-g (y+1)
      by_cases hn : P (y+1)
      · simp [g,hn,hP y hn]
      · by_cases hp : P y <;> simp [g,hn,hp]
    simp_rw [hg]
    rw [sum_differences]
    have h0 : g 0 ≤ 1 := by unfold g; split <;> norm_num
    have hR : 0 ≤ g R := by unfold g; split <;> norm_num
    linarith

/-- A bounded periodic function with zero mean has an unweighted disk sum
bounded by its period times the radius. -/
theorem ordinary_disk_periodic_sum_bound {f : ℤ → ℤ → ℂ} {m : ℕ} {A : ℝ}
    (hm : 0 < m) (hA : ∀ x y, ‖f x y‖ ≤ A)
    (hx : ∀ y, Function.Periodic (fun x => f x y) (m : ℤ))
    (hy : ∀ x, Function.Periodic (f x) (m : ℤ))
    (hMean : periodMean (fun x => periodMean (f x) m) m = 0) (R X : ℕ) :
    ‖∑ i ∈ range (2*R+1), ∑ j ∈ range (2*R+1),
      diskIndicator X (-(R : ℤ)+i) (-(R : ℤ)+j)*f (-(R : ℤ)+i) (-(R : ℤ)+j)‖ ≤
      4*m*A*3*((2*R+1 : ℕ) : ℝ) := by
  apply weighted_square_cancel hm hA hx hy _ _ _ _ (Or.inl hMean)
  · intro y
    simpa only [diskIndicator_swap X _ y] using diskIndicator_column_cost y R X
  · exact fun x => diskIndicator_column_cost x R X

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

open Finset

private theorem gaussianResidue_character_norm_le_one {m : ℕ} [NeZero m]
    (χ : MulChar (GaussianResidue m) ℂ) (z : GaussianResidue m) : ‖χ z‖ ≤ 1 := by
  let q := (QuadraticAlgebra.equivProd (-1 : ZMod m) 0).symm
  let : Fintype (GaussianResidue m) := Fintype.ofEquiv (ZMod m × ZMod m) q
  by_cases h : IsUnit z
  · obtain ⟨u,rfl⟩ := h
    suffices ‖χ (u : GaussianResidue m)‖ = 1 from this.le
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _)
      (Nat.card_pos (α := (GaussianResidue m)ˣ)).ne').mp ?_
    rw [← norm_pow,← map_pow,← Units.val_pow_eq_pow_val,pow_card_eq_one',Units.val_one,map_one,
      norm_one]
  · rw [χ.map_nonunit h,norm_zero]
    exact zero_le_one

/-- Both periodic character sums on the Gaussian lattice have a uniform
boundary-sized estimate. The ordinary sum uses the nonprincipal hypothesis. -/
theorem gaussianResidue_disk_character_sums {m : ℕ} [NeZero m]
    (χ : MulChar (GaussianResidue m) ℂ) (R X : ℕ) :
    (χ ≠ 1 →
      ‖∑ i ∈ range (2*R+1), ∑ j ∈ range (2*R+1),
        diskIndicator X (-(R : ℤ)+i) (-(R : ℤ)+j)*
          χ (gaussianResidue m (-(R : ℤ)+i) (-(R : ℤ)+j))‖ ≤
        12*m*((2*R+1 : ℕ) : ℝ)) ∧
    (‖∑ i ∈ range (2*R+1), ∑ j ∈ range (2*R+1),
      diskAnglePhase X (-(R : ℤ)+i) (-(R : ℤ)+j)*
        χ (gaussianResidue m (-(R : ℤ)+i) (-(R : ℤ)+j))‖ ≤
      44*m*((2*R+1 : ℕ) : ℝ)) := by
  let f (x y : ℤ) := χ (gaussianResidue m x y)
  have hA (x y : ℤ) : ‖f x y‖ ≤ 1 := gaussianResidue_character_norm_le_one χ _
  have hx (y : ℤ) : Function.Periodic (fun x => f x y) (m : ℤ) := by
    intro x
    exact congrArg χ (gaussianResidue_periodic_left m y x)
  have hy (x : ℤ) : Function.Periodic (f x) (m : ℤ) := by
    intro y
    exact congrArg χ (gaussianResidue_periodic_right m x y)
  constructor
  · intro hχ
    have h := ordinary_disk_periodic_sum_bound (NeZero.pos m) hA hx hy
      (gaussianResidue_character_mean_zero hχ) R X
    convert h using 1 <;> ring
  · have h := angular_disk_periodic_sum_bound (NeZero.pos m) hA hx hy R X
    convert h using 1 <;> ring

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

open Finset

private def gaussianSize (z : ℤ × ℤ) : ℕ := z.1.natAbs^2+z.2.natAbs^2

private theorem gaussianSize_cast (z : ℤ × ℤ) :
    (gaussianSize z : ℤ) = z.1^2+z.2^2 := by
  simp only [gaussianSize, Int.natCast_add,Int.natCast_pow,Int.natCast_natAbs,sq_abs]

private noncomputable def gaussianBox (R : ℕ) : Finset (ℤ × ℤ) :=
  (Icc (-(R : ℤ)) R) ×ˢ (Icc (-(R : ℤ)) R)

private theorem mem_gaussianBox_of_size {z : ℤ × ℤ} {N : ℕ} (h : gaussianSize z ≤ N) :
    z ∈ gaussianBox N.sqrt := by
  rw [gaussianSize] at h
  have hleft : z.1.natAbs ≤ N.sqrt := Nat.le_sqrt'.mpr (le_trans (Nat.le_add_right _ _) h)
  have hright : z.2.natAbs ≤ N.sqrt := Nat.le_sqrt'.mpr (le_trans (Nat.le_add_left _ _) h)
  have hleft' : |z.1| ≤ (N.sqrt : ℤ) := by
    have hleft'' : (z.1.natAbs : ℤ) ≤ (N.sqrt : ℤ) := by exact_mod_cast hleft
    simpa only [Int.natCast_natAbs] using hleft''
  have hright' : |z.2| ≤ (N.sqrt : ℤ) := by
    have hright'' : (z.2.natAbs : ℤ) ≤ (N.sqrt : ℤ) := by exact_mod_cast hright
    simpa only [Int.natCast_natAbs] using hright''
  exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp hleft'),mem_Icc.mpr (abs_le.mp hright')⟩

private noncomputable def gaussianFiber (n : ℕ) : Finset (ℤ × ℤ) :=
  (gaussianBox n.sqrt).filter (fun z => gaussianSize z = n)

private theorem sum_gaussianFiber_prefix {G : Type*} [AddCommMonoid G] (a : ℤ × ℤ → G) (N : ℕ) :
    (∑ n ∈ range N, ∑ z ∈ gaussianFiber n, a z) =
      ∑ z ∈ (gaussianBox N.sqrt).filter (fun z => gaussianSize z < N), a z := by
  let t := (gaussianBox N.sqrt).filter (fun z => gaussianSize z < N)
  have hFiber (n : ℕ) (hn : n ∈ range N) : gaussianFiber n = t.filter (fun z => gaussianSize z=n) := by
    ext z
    simp only [gaussianFiber,t,mem_filter]
    constructor
    · rintro ⟨_,hz⟩
      have hlt : gaussianSize z < N := hz ▸ mem_range.mp hn
      exact ⟨⟨mem_gaussianBox_of_size hlt.le,hlt⟩,hz⟩
    · rintro ⟨_,hz⟩
      exact ⟨mem_gaussianBox_of_size hz.le,hz⟩
  calc
    _ = ∑ n ∈ range N, ∑ z ∈ t.filter (fun z => gaussianSize z=n), a z := by
      apply sum_congr rfl
      intro n hn
      rw [hFiber n hn]
    _ = _ := sum_fiberwise_of_maps_to (g := gaussianSize)
      (fun z hz => mem_range.mpr (mem_filter.mp hz).2) a

private theorem sum_gaussianBox {G : Type*} [AddCommMonoid G] (a : ℤ × ℤ → G) (R : ℕ) :
    (∑ z ∈ gaussianBox R, a z) =
      ∑ i ∈ range (2*R+1), ∑ j ∈ range (2*R+1), a (-(R : ℤ)+i,-(R : ℤ)+j) := by
  have hN : ((R : ℤ)+1-(-(R : ℤ))).toNat = 2*R+1 := by omega
  unfold gaussianBox
  rw [sum_product,Int.Icc_eq_finset_map,hN]
  simp only [sum_map,Function.Embedding.trans_apply,Nat.castEmbedding_apply,addLeftEmbedding_apply]

private theorem gaussianBox_card (R : ℕ) : (gaussianBox R).card = (2*R+1)^2 := by
  have hN : ((R : ℤ)+1-(-(R : ℤ))).toNat = 2*R+1 := by omega
  simp only [gaussianBox,card_product,Int.card_Icc,hN,pow_two]

private noncomputable def gaussianWeight (angular : Bool) (z : ℤ × ℤ) : ℂ :=
  if angular then anglePhase z.1 z.2 else 1

private noncomputable def gaussianCoefficient {m : ℕ} (χ : MulChar (GaussianResidue m) ℂ)
    (angular : Bool) (n : ℕ) : ℂ :=
  ∑ z ∈ gaussianFiber n, gaussianWeight angular z*χ (gaussianResidue m z.1 z.2)

private theorem gaussianCoefficient_abs_mass {m : ℕ} [NeZero m]
    (χ : MulChar (GaussianResidue m) ℂ) (angular : Bool) (N : ℕ) :
    (∑ n ∈ range N, ‖gaussianCoefficient χ angular n‖) ≤ 9*(N : ℝ) := by
  by_cases hN : N=0
  · simp [hN]
  have hSize : (gaussianBox N.sqrt).card ≤ 9*N := by
    rw [gaussianBox_card]
    have hSq := Nat.sqrt_le' N
    have hS : 1 ≤ N.sqrt := Nat.le_sqrt'.mpr (by simpa using Nat.one_le_iff_ne_zero.mpr hN)
    have hLe : 2*N.sqrt+1 ≤ 3*N.sqrt := by omega
    exact (Nat.pow_le_pow_left hLe 2).trans (by nlinarith only [hSq])
  calc
    _ ≤ ∑ n ∈ range N, ∑ z ∈ gaussianFiber n, (1 : ℝ) := by
      apply sum_le_sum
      intro n _
      refine (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
      rw [norm_mul]
      have hf : ‖gaussianWeight angular z‖ ≤ 1 := by
        cases angular
        · simp [gaussianWeight]
        · exact norm_anglePhase_le_one _ _
      exact mul_le_one₀ hf (norm_nonneg _) (gaussianResidue_character_norm_le_one χ _)
    _ ≤ _ := by
      rw [sum_gaussianFiber_prefix]
      simp only [sum_const,nsmul_eq_mul,mul_one]
      have hCard := (card_filter_le (gaussianBox N.sqrt) (fun z => gaussianSize z < N)).trans hSize
      exact_mod_cast hCard

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

open Finset

private theorem gaussianCoefficient_sqrt_cancellation {m : ℕ} [NeZero m]
    (χ : MulChar (GaussianResidue m) ℂ) (angular : Bool)
    (hχ : angular = false → χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ range N, gaussianCoefficient χ angular n‖ ≤ ((m : ℝ)*132)*Real.sqrt N := by
  by_cases hN : N = 0
  · simp [hN]
  let R := N.sqrt
  let X := N-1
  let f (x y : ℤ) := χ (gaussianResidue m x y)
  let w (x y : ℤ) := if angular then diskAnglePhase X x y else diskIndicator X x y
  have hIff (z : ℤ × ℤ) : gaussianSize z < N ↔ z.1^2+z.2^2 ≤ (X : ℤ) := by
    rw [← gaussianSize_cast]
    change gaussianSize z < N ↔ (gaussianSize z : ℤ) ≤ ((N-1 : ℕ) : ℤ)
    omega
  have hLocal (z : ℤ × ℤ) :
      (if gaussianSize z < N then gaussianWeight angular z*f z.1 z.2 else 0) =
        w z.1 z.2*f z.1 z.2 := by
    by_cases hs : gaussianSize z < N
    · have h := (hIff z).mp hs
      cases angular <;> simp [hs,gaussianWeight,w,diskAnglePhase,diskIndicator,h]
    · have h : ¬z.1^2+z.2^2 ≤ (X : ℤ) := fun hz => hs ((hIff z).mpr hz)
      cases angular <;> simp [hs,w,diskAnglePhase,diskIndicator,h]
  simp only [gaussianCoefficient]
  rw [sum_gaussianFiber_prefix,sum_filter,sum_gaussianBox]
  change ‖∑ i ∈ range (2*R+1), ∑ j ∈ range (2*R+1),
     (if gaussianSize (-(R : ℤ)+i,-(R : ℤ)+j) < N then
         gaussianWeight angular (-(R : ℤ)+i,-(R : ℤ)+j)*f (-(R : ℤ)+i) (-(R : ℤ)+j)
       else 0)‖ ≤ _
  simp_rw [hLocal]
  have hSum : ‖∑ i ∈ range (2*R+1), ∑ j ∈ range (2*R+1),
      w (-(R : ℤ)+i) (-(R : ℤ)+j)*f (-(R : ℤ)+i) (-(R : ℤ)+j)‖ ≤
      44*m*((2*R+1 : ℕ) : ℝ) := by
    have h := gaussianResidue_disk_character_sums χ R X
    cases angular with
    | true => exact h.2
    | false =>
      refine (h.1 (hχ rfl)).trans ?_
      gcongr <;> norm_num
  have hSq : (R : ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have hRs : (R : ℝ) ≤ Real.sqrt N := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt (by positivity)]
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  have hOne : (1 : ℝ) ≤ Real.sqrt N := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hNR
  refine hSum.trans ?_
  push_cast
  have hR : 2*(R : ℝ)+1 ≤ 3*Real.sqrt N := by linarith
  calc
    _ ≤ 44*m*(3*Real.sqrt N) := mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := by ring

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

open Finset

private noncomputable def invNat (n : ℕ) : ℝ := (n : ℝ)⁻¹
private noncomputable def invSqrt (n : ℕ) : ℝ := (Real.sqrt n)⁻¹

private theorem inverse_step_bound (n : ℕ) (hn : 0 < n) :
    (invNat n-invNat (n+1))*Real.sqrt (n+1 : ℕ) ≤ 3*(invSqrt n-invSqrt (n+1)) := by
  let a := Real.sqrt (n : ℝ)
  let b := Real.sqrt (n+1 : ℕ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < a := Real.sqrt_pos_of_pos hnR
  have hb : 0 < b := Real.sqrt_pos_of_pos (by positivity)
  have ha2 : a^2 = (n : ℝ) := Real.sq_sqrt hnR.le
  have hb2 : b^2 = (n : ℝ)+1 := by
    unfold b
    rw [Real.sq_sqrt (by positivity),Nat.cast_add,Nat.cast_one]
  have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
  have hbcap : b ≤ 2*a := by
    apply (sq_le_sq₀ hb.le (by positivity)).mp
    rw [mul_pow,ha2,hb2]
    have hnR' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hf : (a+b)/a ≤ 3 := (div_le_iff₀ ha).mpr (by linarith)
  change ((n : ℝ)⁻¹-((n+1 : ℕ) : ℝ)⁻¹)*b ≤ 3*(a⁻¹-b⁻¹)
  have hnB : ((n+1 : ℕ) : ℝ) = b^2 := by simpa [Nat.cast_add] using hb2.symm
  rw [← ha2,hnB]
  have hEq : ((a^2)⁻¹-(b^2)⁻¹)*b = ((a+b)/a)*(a⁻¹-b⁻¹) := by
    field_simp
    ring
  rw [hEq]
  apply mul_le_mul_of_nonneg_right hf
  exact sub_nonneg.mpr (inv_le_inv₀ hb ha |>.mpr hab)

private theorem tail_endpoint_bound {N : ℕ} (hN : 2 ≤ N) :
    invNat (N-1)*Real.sqrt N ≤ 2*invSqrt N := by
  have hn : (0 : ℝ) < N := by positivity
  have hS : 0 < Real.sqrt N := Real.sqrt_pos_of_pos hn
  have hP : (0 : ℝ) < (N-1 : ℕ) := by exact_mod_cast (show 0 < N-1 by omega)
  have hNN : (N : ℝ) ≤ 2*((N-1 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ 2*(N-1) by omega)
  unfold invNat invSqrt
  rw [inv_mul_eq_div,← div_eq_mul_inv]
  apply (div_le_div_iff₀ hP hS).mpr
  rwa [← pow_two,Real.sq_sqrt hn.le]

/-- If prefix sums grow at most as the square root, every reciprocal-weighted
tail starting at M is bounded by five times the prefactor divided by sqrt(M). -/
theorem norm_reciprocal_tail_le {f : ℕ → ℂ} {C : ℝ}
    (hC : 0 ≤ C)
    (hF : ∀ n, ‖∑ i ∈ range n, f i‖ ≤ C*Real.sqrt n)
    {M N : ℕ} (hM : 0 < M) (hMN : M < N) :
    ‖∑ i ∈ Ico M N, invNat i • f i‖ ≤ 5*C*invSqrt M := by
  let S (n : ℕ) := ∑ i ∈ range n, f i
  have hPos (i : ℕ) : 0 ≤ invNat i := by unfold invNat; positivity
  have hDec (i : ℕ) (hi : M ≤ i) : invNat (i+1) ≤ invNat i := by
    have hi' : (0 : ℝ) < i := by exact_mod_cast (hM.trans_le hi)
    exact inv_le_inv₀ (by positivity) hi' |>.mpr (by exact_mod_cast Nat.le_succ i)
  have hPart := sum_Ico_by_parts invNat f hMN
  change (∑ i ∈ Ico M N, invNat i • f i) = invNat (N-1) • S N -
    invNat M • S M - ∑ i ∈ Ico M (N-1), (invNat (i+1)-invNat i) • S (i+1) at hPart
  rw [hPart]
  have hTop : ‖invNat (N-1) • S N‖ ≤ C*(2*invSqrt N) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hPos _)]
    calc
      _ ≤ invNat (N-1)*(C*Real.sqrt N) := mul_le_mul_of_nonneg_left (hF N) (hPos _)
      _ = C*(invNat (N-1)*Real.sqrt N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (tail_endpoint_bound (by omega)) hC
  have hBot : ‖invNat M • S M‖ ≤ C*invSqrt M := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hPos _)]
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM
    have hr : (Real.sqrt M)^2 = (M : ℝ) := Real.sq_sqrt hMR.le
    have hs : Real.sqrt M ≠ 0 := (Real.sqrt_pos_of_pos hMR).ne'
    calc
      _ ≤ invNat M*(C*Real.sqrt M) := mul_le_mul_of_nonneg_left (hF M) (hPos _)
      _ = _ := by
        have hWeight : invNat M = ((Real.sqrt M)^2)⁻¹ := by rw [hr,invNat]
        rw [hWeight,invSqrt]
        field_simp
  have hSum :
      ‖∑ i ∈ Ico M (N-1), (invNat (i+1)-invNat i) • S (i+1)‖ ≤
        3*C*(invSqrt M-invSqrt (N-1)) := by
    calc
      _ ≤ ∑ i ∈ Ico M (N-1), 3*C*(invSqrt i-invSqrt (i+1)) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
        have hD := hDec i (mem_Ico.mp hi).1
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hD),neg_sub]
        calc
          _ ≤ (invNat i-invNat (i+1))*(C*Real.sqrt (i+1 : ℕ)) :=
            mul_le_mul_of_nonneg_left (hF _) (sub_nonneg.mpr hD)
          _ = C*((invNat i-invNat (i+1))*Real.sqrt (i+1 : ℕ)) := by ring
          _ ≤ _ := by
            have hh := mul_le_mul_of_nonneg_left
              (inverse_step_bound i (hM.trans_le (mem_Ico.mp hi).1)) hC
            linarith only [hh]
      _ = _ := by
        rw [← mul_sum]
        simp_rw [← neg_sub (invSqrt (_+1)) (invSqrt _),sum_neg_distrib]
        rw [sum_Ico_sub _ (by omega),neg_sub]
  have hMon : invSqrt N ≤ invSqrt (N-1) := by
    have hN' : (0 : ℝ) < (N-1 : ℕ) := by exact_mod_cast (show 0 < N-1 by omega)
    have hs := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le N 1 : ((N-1 : ℕ) : ℝ) ≤ N)
    have hNR : (0 : ℝ) < N := by exact_mod_cast hM.trans hMN
    exact (inv_le_inv₀ (Real.sqrt_pos_of_pos hNR) (Real.sqrt_pos_of_pos hN')).mpr hs
  have hL : 0 ≤ invSqrt (N-1) := by unfold invSqrt; positivity
  calc
    _ ≤ ‖invNat (N-1) • S N‖ + ‖invNat M • S M‖ +
        ‖∑ i ∈ Ico M (N-1), (invNat (i+1)-invNat i) • S (i+1)‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ C*(2*invSqrt N) + C*invSqrt M + 3*C*(invSqrt M-invSqrt (N-1)) :=
      add_le_add (add_le_add hTop hBot) hSum
    _ ≤ _ := by
      have hZ : 0 ≤ invSqrt M := by unfold invSqrt; positivity
      nlinarith only [mul_le_mul_of_nonneg_left hMon hC,mul_nonneg hC hL,mul_nonneg hC hZ]

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

open Finset

private theorem reciprocal_mass_prefix {g : ℕ → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hg : ∀ n, 0 ≤ g n)
    (hMass : ∀ n, (∑ i ∈ range n, g i) ≤ A*n) (N : ℕ) (hN : 0 < N) :
    (∑ i ∈ range N, invNat i*g i) ≤ A*(3+Real.log N) := by
  have h1 : 1 ≤ N := hN
  rw [← sum_range_add_sum_Ico _ h1]
  simp only [range_one,sum_singleton,invNat,Nat.cast_zero,inv_zero,zero_mul,zero_add]
  by_cases hN' : N=1
  · simp [hN',mul_nonneg hA (by norm_num : (0 : ℝ) ≤ 3)]
  have hTR : 1 < N := lt_of_le_of_ne h1 (Ne.symm hN')
  let S (n : ℕ) := ∑ i ∈ range n, g i
  have hp := sum_Ico_by_parts invNat g hTR
  simp only [smul_eq_mul] at hp
  change (∑ i ∈ Ico 1 N, invNat i*g i) = invNat (N-1)*S N-invNat 1*S 1-
    ∑ i ∈ Ico 1 (N-1), (invNat (i+1)-invNat i)*S (i+1) at hp
  change (∑ i ∈ Ico 1 N, invNat i*g i) ≤ _
  rw [hp,sub_eq_add_neg,sub_eq_add_neg,← sum_neg_distrib]
  have hStart : 0 ≤ invNat 1*S 1 := by
    exact mul_nonneg (by unfold invNat; positivity) (sum_nonneg fun i _ => hg i)
  have hTop : invNat (N-1)*S N ≤ 2*A := by
    have hR : (0 : ℝ) < (N-1 : ℕ) := by exact_mod_cast (show 0 < N-1 by omega)
    have hNum : (N : ℝ) ≤ 2*((N-1 : ℕ) : ℝ) := by
      exact_mod_cast (show N ≤ 2*(N-1) by omega)
    calc
      _ ≤ invNat (N-1)*(A*(N : ℝ)) :=
        mul_le_mul_of_nonneg_left (hMass N) (by unfold invNat; positivity)
      _ = A*((N : ℝ)/((N-1 : ℕ) : ℝ)) := by rw [invNat,div_eq_mul_inv]; ring
      _ ≤ A*2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hR).mpr hNum) hA
      _ = _ := mul_comm _ _
  have hSteps : (∑ i ∈ Ico 1 (N-1), -((invNat (i+1)-invNat i)*S (i+1))) ≤
      A*(1+Real.log N) := by
    calc
      _ ≤ ∑ i ∈ Ico 1 (N-1), A*invNat i := by
        apply sum_le_sum
        intro i hi
        have hiR : (0 : ℝ) < i := by exact_mod_cast (mem_Ico.mp hi).1
        have hDelta : 0 ≤ invNat i-invNat (i+1) := by
          unfold invNat
          exact sub_nonneg.mpr ((inv_le_inv₀ (by positivity) hiR).mpr (by exact_mod_cast Nat.le_succ i))
        have hStep : (invNat i-invNat (i+1))*((i+1 : ℕ) : ℝ) = invNat i := by
          unfold invNat
          rw [Nat.cast_add,Nat.cast_one]
          have hi' : (i : ℝ)+1 ≠ 0 := by positivity
          field_simp
          ring
        rw [← neg_mul,neg_sub]
        calc
          _ ≤ (invNat i-invNat (i+1))*(A*((i+1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (hMass _) hDelta
          _ = A*((invNat i-invNat (i+1))*((i+1 : ℕ) : ℝ)) := by ring
          _ = _ := by rw [hStep]
      _ = A*(∑ i ∈ Ico 1 (N-1), invNat i) := by rw [mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hA
        calc
          _ ≤ (harmonic N : ℝ) := by
            unfold invNat
            rw [harmonic_eq_sum_Icc]
            push_cast
            apply sum_le_sum_of_subset_of_nonneg
            · intro i hi
              rw [mem_Ico] at hi
              exact mem_Icc.mpr ⟨hi.1,by omega⟩
            · intro _ _ _
              positivity
          _ ≤ _ := harmonic_le_one_add_log N
  linarith only [hTop,hSteps,hStart]

/-- Linear absolute mass and square-root cancellation yield logarithmic
bounds for every reciprocal-weighted prefix. -/
theorem norm_reciprocal_prefix_le {f : ℕ → ℂ} (m : ℕ) (hm : 0 < m)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hMass : ∀ n, (∑ i ∈ range n, ‖f i‖) ≤ A*n)
    (hCancel : ∀ n, ‖∑ i ∈ range n, f i‖ ≤ ((m : ℝ)*B)*Real.sqrt n)
    (N : ℕ) :
    ‖∑ i ∈ range N, invNat i • f i‖ ≤ A*(3+Real.log (m^2 : ℕ))+5*B := by
  let M := m^2
  have hM : 0 < M := pow_pos hm _
  have hMassN (k : ℕ) (hk : k ≤ M) :
      ‖∑ i ∈ range k, invNat i • f i‖ ≤ A*(3+Real.log M) := by
    calc
      _ ≤ ∑ i ∈ range k, ‖invNat i • f i‖ := norm_sum_le _ _
      _ = ∑ i ∈ range k, invNat i*‖f i‖ := by
        apply sum_congr rfl
        intro i _
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg]
        unfold invNat
        positivity
      _ ≤ ∑ i ∈ range M, invNat i*‖f i‖ :=
        sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun i _ _ => by unfold invNat; positivity)
      _ ≤ _ := reciprocal_mass_prefix hA (fun i => norm_nonneg _) hMass M hM
  by_cases hNM : N ≤ M
  · exact (hMassN N hNM).trans (le_add_of_nonneg_right (by positivity))
  have hMN : M < N := Nat.lt_of_not_ge hNM
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hTail := norm_reciprocal_tail_le (show 0 ≤ (m : ℝ)*B by positivity) hCancel hM hMN
  have hEq : 5*((m : ℝ)*B)*invSqrt M = 5*B := by
    unfold M invSqrt
    rw [Nat.cast_pow,Real.sqrt_sq hmR.le]
    field_simp
  rw [hEq] at hTail
  rw [← sum_range_add_sum_Ico _ hMN.le]
  exact (norm_add_le _ _).trans (add_le_add (hMassN M le_rfl) hTail)

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

open Finset Filter

private theorem norm_antitone_weight_sum_le {f : ℕ → ℂ} {w : ℕ → ℝ} {C : ℝ}
    (hF : ∀ n, ‖∑ i ∈ range n, f i‖ ≤ C)
    (hW0 : ∀ n, 0 ≤ w n) (hW : Antitone w) (N : ℕ) :
    ‖∑ i ∈ range N, w i • f i‖ ≤ C*w 0 := by
  let S (n : ℕ) := ∑ i ∈ range n, f i
  have hPart := sum_range_by_parts w f N
  change (∑ i ∈ range N, w i • f i) = w (N-1) • S N -
    ∑ i ∈ range (N-1), (w (i+1)-w i) • S (i+1) at hPart
  rw [hPart]
  calc
    _ ≤ ‖w (N-1) • S N‖ + ‖∑ i ∈ range (N-1), (w (i+1)-w i) • S (i+1)‖ :=
      norm_sub_le _ _
    _ ≤ w (N-1)*C + ∑ i ∈ range (N-1), (w i-w (i+1))*C := by
      apply add_le_add
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hW0 _)]
        exact mul_le_mul_of_nonneg_left (hF N) (hW0 _)
      · refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
        have hD := sub_nonneg.mpr (hW (Nat.le_succ i))
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hW (Nat.le_succ i))),neg_sub]
        exact mul_le_mul_of_nonneg_left (hF _) hD
    _ = _ := by
      rw [← sum_mul]
      have hTel (k : ℕ) : (∑ i ∈ range k, (w i-w (i+1))) = w 0-w k := by
        induction k with
        | zero => simp
        | succ k ih => rw [sum_range_succ,ih]; ring
      rw [hTel]
      ring

/-- The same logarithmic estimate holds for every absolutely convergent
smoothed L-series on the real line to the right of one. -/
theorem norm_smoothed_series_le {f : ℕ → ℂ} (m : ℕ) (hm : 0 < m)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hMass : ∀ n, (∑ i ∈ range n, ‖f i‖) ≤ A*n)
    (hCancel : ∀ n, ‖∑ i ∈ range n, f i‖ ≤ ((m : ℝ)*B)*Real.sqrt n)
    {s : ℝ} (hs : 1 < s)
    (hS : Summable (fun n : ℕ => (n : ℝ)^(-s) • f n)) :
    ‖∑' n : ℕ, (n : ℝ)^(-s) • f n‖ ≤ A*(3+Real.log (m^2 : ℕ))+5*B := by
  let w (n : ℕ) : ℝ := if n=0 then 1 else (n : ℝ)^(1-s)
  let g (n : ℕ) : ℂ := invNat n • f n
  have hW0 (n : ℕ) : 0 ≤ w n := by unfold w; split <;> positivity
  have hW : Antitone w := by
    intro a b hab
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · simp [w,ha,hb]
      · simp only [w,ha,hb,if_true,if_false]
        have hB1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb
        exact Real.rpow_le_one_of_one_le_of_nonpos hB1 (by linarith)
    · have hb : b ≠ 0 := fun hz => ha (Nat.eq_zero_of_le_zero (hz ▸ hab))
      simp only [w,ha,hb,if_false]
      have hAp : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
      exact Real.rpow_le_rpow_of_nonpos hAp (by exact_mod_cast hab) (by linarith)
  have hTerm (n : ℕ) : (n : ℝ)^(-s) • f n = w n • g n := by
    by_cases hn : n = 0
    · simp [hn,w,g,invNat,Real.zero_rpow (show -s ≠ 0 by linarith)]
    have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    simp only [w,hn,if_false,g,invNat,smul_smul]
    rw [← Real.rpow_neg_one,← Real.rpow_add hnp]
    congr 2
    ring
  apply le_of_tendsto hS.hasSum.tendsto_sum_nat.norm
  filter_upwards with N
  simp only [hTerm]
  have hG (n : ℕ) : ‖∑ i ∈ range n, g i‖ ≤ A*(3+Real.log (m^2 : ℕ))+5*B :=
    norm_reciprocal_prefix_le m hm hA hB hMass hCancel n
  have h := norm_antitone_weight_sum_le hG hW0 hW N
  have hWz : w 0 = 1 := by simp [w]
  rwa [hWz,mul_one] at h

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

open Finset

private theorem weighted_mass_le {g w : ℕ → ℝ} {A : ℝ}
    (hW0 : ∀ n, 0 ≤ w n) (hW : Antitone w)
    (hMass : ∀ n, (∑ i ∈ range n, g i) ≤ A*n) (N : ℕ) :
    (∑ i ∈ range N, w i*g i) ≤ ∑ i ∈ range N, w i*A := by
  have hG := sum_range_by_parts w g N
  have hA := sum_range_by_parts w (fun _ => A) N
  simp only [smul_eq_mul,sum_const,card_range,nsmul_eq_mul] at hG hA
  rw [hG,hA]
  apply sub_le_sub
  · simpa only [mul_comm A] using mul_le_mul_of_nonneg_left (hMass N) (hW0 _)
  · apply sum_le_sum
    intro i _
    have hd := sub_nonpos.mpr (hW (Nat.le_succ i))
    simpa only [mul_comm A] using mul_le_mul_of_nonpos_left (hMass (i+1)) hd

/-- Linear absolute mass already suffices for absolute convergence for s > 1. -/
theorem summable_norm_smoothed_of_linear_mass {f : ℕ → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hMass : ∀ n, (∑ i ∈ range n, ‖f i‖) ≤ A*n) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => ‖(n : ℝ)^(-s) • f n‖) := by
  let w (n : ℕ) : ℝ := if n=0 then 1 else (n : ℝ)^(-s)
  have hW0 (n : ℕ) : 0 ≤ w n := by unfold w; split <;> positivity
  have hW : Antitone w := by
    intro a b hab
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · simp [w,ha,hb]
      · simp only [w,ha,hb,if_true,if_false]
        have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb
        exact Real.rpow_le_one_of_one_le_of_nonpos hb₁ (by linarith)
    · have hb : b ≠ 0 := fun hz => ha (Nat.eq_zero_of_le_zero (hz ▸ hab))
      simp only [w,ha,hb,if_false]
      have hap : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
      exact Real.rpow_le_rpow_of_nonpos hap (by exact_mod_cast hab) (by linarith)
  have hS : Summable w := by
    apply (summable_nat_add_iff 1).mp
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (show -s < -1 by linarith))
    simpa [w] using h
  have hSeq : Summable (fun i : ℕ => w i*A) := hS.mul_right A
  refine summable_of_sum_range_le (fun i => norm_nonneg _) (c := ∑' i, w i*A) ?_
  intro N
  calc
    _ ≤ ∑ i ∈ range N, w i*‖f i‖ := by
      apply sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      by_cases hi : i = 0
      · simp [w,hi,Real.zero_rpow (show -s ≠ 0 by linarith)]
      · simp [w,hi]
    _ ≤ ∑ i ∈ range N, w i*A := weighted_mass_le hW0 hW hMass N
    _ ≤ _ := hSeq.sum_le_tsum _ (fun i _ => mul_nonneg (hW0 i) hA)

theorem summable_smoothed_of_linear_mass {f : ℕ → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hMass : ∀ n, (∑ i ∈ range n, ‖f i‖) ≤ A*n) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => (n : ℝ)^(-s) • f n) :=
  (summable_norm_smoothed_of_linear_mass hA hMass hs).of_norm

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

/-- The Gaussian character series has logarithmic growth in the rational
period, uniformly on the real half-line s > 1. -/
theorem gaussianCharacter_series_bound {m : ℕ} [NeZero m]
    (χ : MulChar (GaussianResidue m) ℂ) (angular : Bool)
    (hχ : angular = false → χ ≠ 1) {s : ℝ} (hs : 1 < s) :
    ‖∑' n : ℕ, (n : ℝ)^(-s) • gaussianCoefficient χ angular n‖ ≤
      9*(3+Real.log (m^2 : ℕ))+660 := by
  have hMass := gaussianCoefficient_abs_mass χ angular
  have hCancel := gaussianCoefficient_sqrt_cancellation χ angular hχ
  have hS := summable_smoothed_of_linear_mass (by norm_num : (0 : ℝ) ≤ 9) hMass hs
  have h := norm_smoothed_series_le m (NeZero.pos m) (by norm_num : (0 : ℝ) ≤ 9)
    (by norm_num : (0 : ℝ) ≤ 132) hMass hCancel hs hS
  norm_num at h ⊢
  exact h

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

def gaussianNorm (z : GaussianInt) := z.norm.natAbs

private theorem gaussianNorm_mul (u v : GaussianInt) :
    gaussianNorm (u*v) = gaussianNorm u*gaussianNorm v := by
  simp only [gaussianNorm,Zsqrtd.norm_mul,Int.natAbs_mul]

private theorem gaussianNorm_natCast (n : ℕ) :
    gaussianNorm (n : GaussianInt) = n*n := by
  rw [gaussianNorm,Zsqrtd.norm_natCast,Int.natAbs_mul,Int.natAbs_natCast]

private theorem dvd_gaussianNorm (z : GaussianInt) : z ∣ (gaussianNorm z : GaussianInt) := by
  refine ⟨star z,?_⟩
  have h := Zsqrtd.norm_eq_mul_conj z
  rwa [gaussianNorm,← Int.cast_natCast,GaussianInt.abs_natCast_norm]

private theorem gaussianNorm_dvd {u v : GaussianInt} (h : u ∣ v) :
    gaussianNorm u ∣ gaussianNorm v := by
  rcases h with ⟨w,rfl⟩
  rw [gaussianNorm_mul]
  exact dvd_mul_right _ _

/-- Coprime rational norms give a factorization in the Gaussian integers
with the two prescribed norms. -/
theorem gaussian_factorization_of_coprime_norm {z : GaussianInt} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n)
    (hz : gaussianNorm z=m*n) :
    ∃ u v : GaussianInt, z=u*v ∧ gaussianNorm u=m ∧ gaussianNorm v=n := by
  letI := EuclideanDomain.gcdMonoid GaussianInt
  have hd : z ∣ (m : GaussianInt)*(n : GaussianInt) := by simpa [hz] using dvd_gaussianNorm z
  obtain ⟨u,v,hu,hv,huv⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  have hU₁ := gaussianNorm_dvd hu
  have hV₁ := gaussianNorm_dvd hv
  rw [gaussianNorm_natCast] at hU₁ hV₁
  have hMul : gaussianNorm u*gaussianNorm v=m*n := by rwa [huv,gaussianNorm_mul] at hz
  have hU₂ : gaussianNorm u ∣ m*n := ⟨gaussianNorm v,hMul.symm⟩
  have hV₂ : gaussianNorm v ∣ n*m := ⟨gaussianNorm u,by rw [mul_comm n,← hMul,mul_comm]⟩
  have hUd := Nat.dvd_gcd hU₁ hU₂
  have hVd := Nat.dvd_gcd hV₁ hV₂
  rw [Nat.gcd_mul_left,hcop.gcd_eq_one,mul_one] at hUd
  rw [Nat.gcd_mul_left,hcop.symm.gcd_eq_one,mul_one] at hVd
  obtain ⟨r,hr⟩ := hUd
  obtain ⟨s,hs⟩ := hVd
  have hPos : 0 < gaussianNorm u*gaussianNorm v := by rw [hMul]; exact Nat.mul_pos hm hn
  have hOne : r*s=1 := by
    have hEq : (gaussianNorm u*gaussianNorm v)*(r*s) =
        (gaussianNorm u*gaussianNorm v)*1 := by
      calc
        _ = (gaussianNorm u*r)*(gaussianNorm v*s) := by ring
        _ = _ := by rw [← hr,← hs,hMul,mul_one]
    exact mul_left_cancel₀ hPos.ne' hEq
  have hr1 : r = 1 := Nat.eq_one_of_dvd_one ⟨s,hOne.symm⟩
  have hs1 : s = 1 := Nat.eq_one_of_dvd_one ⟨r,by rw [mul_comm,hOne]⟩
  exact ⟨u,v,huv,by simpa only [hr1,mul_one] using hr.symm,
    by simpa only [hs1,mul_one] using hs.symm⟩

/-- The two coprime norm factors are unique up to Gaussian units. -/
theorem gaussian_coprime_norm_factors_associated {u v u' v' : GaussianInt} {m n : ℕ}
    (hcop : m.Coprime n) (hProd : u*v=u'*v')
    (hu : gaussianNorm u=m) (hu' : gaussianNorm u'=m)
    (hv : gaussianNorm v=n) (hv' : gaussianNorm v'=n) :
    Associated u u' ∧ Associated v v' := by
  have hC : IsCoprime (m : GaussianInt) (n : GaussianInt) := hcop.cast
  have hUC : u ∣ (m : GaussianInt) := by simpa only [hu] using dvd_gaussianNorm u
  have hUC' : u' ∣ (m : GaussianInt) := by simpa only [hu'] using dvd_gaussianNorm u'
  have hVC : v ∣ (n : GaussianInt) := by simpa only [hv] using dvd_gaussianNorm v
  have hVC' : v' ∣ (n : GaussianInt) := by simpa only [hv'] using dvd_gaussianNorm v'
  constructor
  · apply associated_of_dvd_dvd
    · apply (hC.of_isCoprime_of_dvd_left hUC |>.of_isCoprime_of_dvd_right hVC').dvd_of_dvd_mul_right
      exact ⟨v,hProd.symm⟩
    · apply (hC.of_isCoprime_of_dvd_left hUC' |>.of_isCoprime_of_dvd_right hVC).dvd_of_dvd_mul_right
      exact ⟨v',hProd⟩
  · apply associated_of_dvd_dvd
    · apply (hC.symm.of_isCoprime_of_dvd_left hVC |>.of_isCoprime_of_dvd_right hUC').dvd_of_dvd_mul_left
      exact ⟨u,by rw [← hProd,mul_comm]⟩
    · apply (hC.symm.of_isCoprime_of_dvd_left hVC' |>.of_isCoprime_of_dvd_right hUC).dvd_of_dvd_mul_left
      exact ⟨u',by rw [hProd,mul_comm]⟩

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

private noncomputable def gaussianAssociateNorm : Associates GaussianInt →* ℕ where
  toFun := Quotient.lift gaussianNorm (fun a b h => by
    obtain ⟨u,rfl⟩ := h
    rw [gaussianNorm_mul,show gaussianNorm (u : GaussianInt)=1 from
      Zsqrtd.norm_eq_one_iff.mpr u.isUnit,mul_one])
  map_one' := by change gaussianNorm 1 = 1; simp [gaussianNorm]
  map_mul' a b := by
    obtain ⟨a,rfl⟩ := Associates.mk_surjective a
    obtain ⟨b,rfl⟩ := Associates.mk_surjective b
    exact gaussianNorm_mul a b

abbrev AssociateNormFiber (m : ℕ) :=
  {z : Associates GaussianInt // gaussianAssociateNorm z=m}

private noncomputable def multiplyCoprimeFibers (m n : ℕ) :
    AssociateNormFiber m × AssociateNormFiber n → AssociateNormFiber (m*n) :=
  fun uv => ⟨uv.1.val*uv.2.val,by rw [map_mul,uv.1.property,uv.2.property]⟩

/-- Multiplication induces a bijection of the Gaussian associate norm
fibers when the two rational norms are coprime. -/
theorem multiplyCoprimeFibers_bijective (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) :
    Function.Bijective (multiplyCoprimeFibers m n) := by
  constructor
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩ ⟨⟨u',hu'⟩,⟨v',hv'⟩⟩ h
    obtain ⟨u,rfl⟩ := Associates.mk_surjective u
    obtain ⟨v,rfl⟩ := Associates.mk_surjective v
    obtain ⟨u',rfl⟩ := Associates.mk_surjective u'
    obtain ⟨v',rfl⟩ := Associates.mk_surjective v'
    have hEq : Associates.mk (u'*v') = Associates.mk (u*v) := by
      exact (congrArg Subtype.val h).symm
    obtain ⟨e,he⟩ := Associates.mk_eq_mk_iff_associated.mp hEq
    have heq : u*v=(u'*(e : GaussianInt))*v' := by
      rw [← he]
      ring
    have hNu : gaussianNorm (u'*(e : GaussianInt))=m := by
      change gaussianNorm u'=m at hu'
      rw [gaussianNorm_mul,show gaussianNorm (e : GaussianInt)=1 from
        Zsqrtd.norm_eq_one_iff.mpr e.isUnit,mul_one,hu']
    obtain ⟨hU,hV⟩ := gaussian_coprime_norm_factors_associated hcop heq hu hNu hv hv'
    apply Prod.ext
    · apply Subtype.ext
      apply Associates.mk_eq_mk_iff_associated.mpr
      exact hU.trans (show Associated u' (u'*(e : GaussianInt)) from ⟨e,rfl⟩).symm
    · exact Subtype.ext (Associates.mk_eq_mk_iff_associated.mpr hV)
  · rintro ⟨z,hz⟩
    obtain ⟨z,rfl⟩ := Associates.mk_surjective z
    obtain ⟨u,v,rfl,hu,hv⟩ := gaussian_factorization_of_coprime_norm hm hn hcop hz
    refine ⟨(⟨Associates.mk u,hu⟩,⟨Associates.mk v,hv⟩),?_⟩
    apply Subtype.ext
    rfl

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

open Finset

private noncomputable def associateNormCoefficient
    [∀ n, Fintype (AssociateNormFiber n)] (f : Associates GaussianInt →* ℂ) (n : ℕ) : ℂ :=
  ∑ z : AssociateNormFiber n, f z.val

/-- Summing a multiplicative function over the Gaussian associate norm
fibers gives multiplicative rational-index coefficients. -/
theorem associateNormCoefficient_mul
    [∀ n, Fintype (AssociateNormFiber n)] (f : Associates GaussianInt →* ℂ)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) :
    associateNormCoefficient f (m*n) = associateNormCoefficient f m*associateNormCoefficient f n := by
  classical
  let e := Equiv.ofBijective (multiplyCoprimeFibers m n)
    (multiplyCoprimeFibers_bijective m n hm hn hcop)
  have hE (z : AssociateNormFiber m × AssociateNormFiber n) :
      f z.1.val*f z.2.val = f (e z).val := (map_mul f _ _).symm
  unfold associateNormCoefficient
  rw [sum_mul_sum,← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv e _ _ hE).symm

private theorem associateNormFiber_one_eq_one (z : AssociateNormFiber 1) : z.val=1 := by
  obtain ⟨a,ha⟩ := Associates.mk_surjective z.val
  have haN : gaussianNorm a=1 := by exact (congrArg gaussianAssociateNorm ha).trans z.property
  have haU : IsUnit a := Zsqrtd.norm_eq_one_iff.mp haN
  rw [← ha]
  exact Associates.mk_eq_mk_iff_associated.mpr (associated_one_iff_isUnit.mpr haU)

private theorem associateNormCoefficient_one
    [∀ n, Fintype (AssociateNormFiber n)] (f : Associates GaussianInt →* ℂ) :
    associateNormCoefficient f 1=1 := by
  classical
  let z : AssociateNormFiber 1 := ⟨1,map_one gaussianAssociateNorm⟩
  have hZ (x : AssociateNormFiber 1) : x=z := Subtype.ext (associateNormFiber_one_eq_one x)
  change (∑ x, f (x : AssociateNormFiber 1).val)=1
  rw [show (Finset.univ : Finset (AssociateNormFiber 1)) = {z} from
    Finset.ext (fun x => by simp [hZ x])]
  simp [z]

/-- The associate norm coefficients form an arithmetic function to which
the ordinary Euler-product theorem applies. -/
noncomputable def gaussianNormArithmetic [∀ n, Fintype (AssociateNormFiber n)]
    (f : Associates GaussianInt →* ℂ) : ArithmeticFunction ℂ where
  toFun n := if n=0 then 0 else associateNormCoefficient f n
  map_zero' := if_pos rfl

theorem gaussianNormArithmetic_isMultiplicative [∀ n, Fintype (AssociateNormFiber n)]
    (f : Associates GaussianInt →* ℂ) :
    (gaussianNormArithmetic f).IsMultiplicative := by
  constructor
  · change (if (1 : ℕ)=0 then 0 else associateNormCoefficient f 1)=1
    rw [if_neg one_ne_zero,associateNormCoefficient_one]
  · intro m n hcop
    by_cases hm : m=0
    · simp [hm]
    by_cases hn : n=0
    · simp [hn]
    change (if m*n=0 then 0 else associateNormCoefficient f (m*n)) =
      (if m=0 then 0 else associateNormCoefficient f m)*(if n=0 then 0 else associateNormCoefficient f n)
    rw [if_neg (mul_ne_zero hm hn),if_neg hm,if_neg hn]
    exact associateNormCoefficient_mul f (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hcop

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

private abbrev GaussianNormFiber (n : ℕ) := {z : GaussianInt // gaussianNorm z=n}

private theorem gaussianNormFiber_finite (n : ℕ) : Finite (GaussianNormFiber n) := by
  let box := (Finset.Icc (-(n.sqrt : ℤ)) n.sqrt) ×ˢ (Finset.Icc (-(n.sqrt : ℤ)) n.sqrt)
  let into (z : GaussianNormFiber n) : {w // w ∈ box} :=
    ⟨(z.val.re,z.val.im),by
      have h : z.val.re.natAbs^2+z.val.im.natAbs^2=n := by
        simpa only [gaussianNorm,GaussianInt.natAbs_norm_eq,pow_two] using z.property
      have hR : z.val.re.natAbs ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
      have hI : z.val.im.natAbs ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
      apply Finset.mem_product.mpr
      constructor
      · apply Finset.mem_Icc.mpr
        apply abs_le.mp
        have hCast : (z.val.re.natAbs : ℤ) ≤ n.sqrt := by exact_mod_cast hR
        simpa only [Int.natCast_natAbs] using hCast
      · apply Finset.mem_Icc.mpr
        apply abs_le.mp
        have hCast : (z.val.im.natAbs : ℤ) ≤ n.sqrt := by exact_mod_cast hI
        simpa only [Int.natCast_natAbs] using hCast⟩
  apply Finite.of_injective into
  intro x y h
  apply Subtype.ext
  have hv : (x.val.re,x.val.im)=(y.val.re,y.val.im) := congrArg Subtype.val h
  exact Zsqrtd.ext (congrArg Prod.fst hv) (congrArg Prod.snd hv)

theorem associateNormFiber_finite (n : ℕ) : Finite (AssociateNormFiber n) := by
  let : Finite (GaussianNormFiber n) := gaussianNormFiber_finite n
  let f (z : GaussianNormFiber n) : AssociateNormFiber n :=
    ⟨Associates.mk z.val,z.property⟩
  apply Finite.of_surjective f
  rintro ⟨z,hz⟩
  obtain ⟨z,rfl⟩ := Associates.mk_surjective z
  exact ⟨⟨z,hz⟩,rfl⟩

private noncomputable def gaussianSeriesArithmetic [∀ n, Fintype (AssociateNormFiber n)]
    (f : Associates GaussianInt →* ℂ) (s : ℝ) : ArithmeticFunction ℂ where
  toFun n := (n : ℝ)^(-s) • gaussianNormArithmetic f n
  map_zero' := by rw [(gaussianNormArithmetic f).map_zero,smul_zero]

private theorem gaussianSeriesArithmetic_isMultiplicative
    [∀ n, Fintype (AssociateNormFiber n)] (f : Associates GaussianInt →* ℂ) (s : ℝ) :
    (gaussianSeriesArithmetic f s).IsMultiplicative := by
  have hf := gaussianNormArithmetic_isMultiplicative f
  constructor
  · change (↑(1 : ℕ) : ℝ)^(-s) • gaussianNormArithmetic f 1 = 1
    rw [Nat.cast_one,Real.one_rpow,one_smul,hf.1]
  · intro m n hcop
    change (↑(m*n) : ℝ)^(-s) • gaussianNormArithmetic f (m*n) =
      (m : ℝ)^(-s) • gaussianNormArithmetic f m * ((n : ℝ)^(-s) • gaussianNormArithmetic f n)
    rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),hf.2 hcop]
    simp only [Complex.real_smul,Complex.ofReal_mul]
    ring

/-- The Gaussian character series on associates admits an Euler product
over the rational prime norms. -/
theorem gaussianSeries_eulerProduct [∀ n, Fintype (AssociateNormFiber n)]
    (f : Associates GaussianInt →* ℂ) (s : ℝ)
    (hS : Summable (fun n : ℕ => ‖gaussianSeriesArithmetic f s n‖)) :
    HasProd (fun p : Nat.Primes => ∑' e, gaussianSeriesArithmetic f s ((p : ℕ)^e))
      (∑' n : ℕ, gaussianSeriesArithmetic f s n) :=
  (gaussianSeriesArithmetic_isMultiplicative f s).eulerProduct_hasProd hS

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

abbrev gaussianI : GaussianInt := Zsqrtd.sqrtd

theorem norm_one_classification (z : GaussianInt) (hz : gaussianNorm z=1) :
    z=1 ∨ z=-1 ∨ z=gaussianI ∨ z=-gaussianI := by
  have hSq : z.re.natAbs^2+z.im.natAbs^2=1 := by
    simpa only [gaussianNorm,GaussianInt.natAbs_norm_eq,pow_two] using hz
  have hR : z.re.natAbs ≤ 1 := by nlinarith
  have hI : z.im.natAbs ≤ 1 := by nlinarith
  have hr : |z.re| ≤ (1 : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hR
  have hi : |z.im| ≤ (1 : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hI
  obtain ⟨hr₁,hr₂⟩ := abs_le.mp hr
  obtain ⟨hi₁,hi₂⟩ := abs_le.mp hi
  have hr' : z.re=(-1 : ℤ) ∨ z.re=0 ∨ z.re=1 := by omega
  have hi' : z.im=(-1 : ℤ) ∨ z.im=0 ∨ z.im=1 := by omega
  rcases hr' with hR | hR | hR <;> rcases hi' with hI | hI | hI <;>
    norm_num [hR,hI] at hSq
  · exact Or.inr (Or.inl (by ext <;> simp [hR,hI]))
  · exact Or.inr (Or.inr (Or.inr (by ext <;> simp [hR,hI])))
  · exact Or.inr (Or.inr (Or.inl (by ext <;> simp [hR,hI])))
  · exact Or.inl (by ext <;> simp [hR,hI])

def gaussianIUnit : GaussianIntˣ :=
  Units.mkOfMulEqOne gaussianI (-gaussianI) (by
    rw [mul_neg,Zsqrtd.dmuld]
    rfl)

private def gaussianUnitFromFin : Fin 4 → GaussianIntˣ :=
  ![1,-1,gaussianIUnit,-gaussianIUnit]

/-- Each nonzero Gaussian associate has four unit representatives. -/
theorem gaussianUnitFromFin_bijective : Function.Bijective gaussianUnitFromFin := by
  constructor
  · intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim ((by decide : _ ≠ _) h)
  · intro u
    have hNorm : gaussianNorm (u : GaussianInt)=1 := Zsqrtd.norm_eq_one_iff.mpr u.isUnit
    rcases norm_one_classification _ hNorm with h | h | h | h
    · exact ⟨0,Units.ext h.symm⟩
    · exact ⟨1,Units.ext h.symm⟩
    · exact ⟨2,Units.ext h.symm⟩
    · exact ⟨3,Units.ext h.symm⟩

/-- For a Gaussian prime of odd rational prime norm, conjugation gives
the other prime above the rational prime. -/
theorem gaussian_not_associated_conjugate_of_odd_prime_norm {z : GaussianInt} {p : ℕ}
    (hp : p.Prime) (hp2 : p≠2) (hz : gaussianNorm z=p) :
    ¬ Associated z (star z) := by
  have hNorm : z.re.natAbs^2+z.im.natAbs^2=p := by
    simpa only [gaussianNorm,GaussianInt.natAbs_norm_eq,pow_two] using hz
  have hNotSquare : ∀ n : ℕ, n^2 ≠ p := by
    intro n h
    have hd : n ∣ p := ⟨n,by rw [← h,pow_two]⟩
    rcases hp.eq_one_or_self_of_dvd n hd with hn | hn
    · simp [hn,hp.ne_one.symm] at h
    · have hi := hp.one_lt
      rw [hn] at h
      nlinarith
  have hOdd : p%2=1 := by obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2; omega
  rintro ⟨u,hu⟩
  have hUnit : gaussianNorm (u : GaussianInt)=1 := Zsqrtd.norm_eq_one_iff.mpr u.isUnit
  rcases norm_one_classification _ hUnit with h | h | h | h
  · rw [h,mul_one] at hu
    have hIm := congrArg Zsqrtd.im hu
    rw [Zsqrtd.im_star] at hIm
    have hi : z.im=0 := by omega
    exact hNotSquare z.re.natAbs (by simpa [hi] using hNorm)
  · rw [h,mul_neg_one] at hu
    have hRe := congrArg Zsqrtd.re hu
    rw [Zsqrtd.re_star,Zsqrtd.re_neg] at hRe
    have hr : z.re=0 := by omega
    exact hNotSquare z.im.natAbs (by simpa [hr] using hNorm)
  · rw [h] at hu
    have hRe := congrArg Zsqrtd.re hu
    simp [Zsqrtd.re_mul,Zsqrtd.re_star] at hRe
    have hAbs : z.re.natAbs=z.im.natAbs := by rw [← hRe,Int.natAbs_neg]
    rw [hAbs] at hNorm
    omega
  · rw [h,mul_neg] at hu
    have hRe := congrArg Zsqrtd.re hu
    simp [Zsqrtd.re_mul,Zsqrtd.re_star] at hRe
    rw [← hRe] at hNorm
    omega

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

private def toNormAssociate {n : ℕ} (z : GaussianNormFiber n) : AssociateNormFiber n :=
  ⟨Associates.mk z.val,z.property⟩

private theorem associate_fiber_card {n : ℕ} (hn : 0 < n) (z : AssociateNormFiber n)
    [Fintype {x : GaussianNormFiber n // toNormAssociate x=z}] :
    Fintype.card {x : GaussianNormFiber n // toNormAssociate x=z} = 4 := by
  obtain ⟨a,ha⟩ := Associates.mk_surjective z.val
  have haN : gaussianNorm a=n := (congrArg gaussianAssociateNorm ha).trans z.property
  have ha0 : a ≠ 0 := by
    intro hz
    simp [hz,gaussianNorm] at haN
    exact hn.ne' haN.symm
  let U := {x : GaussianNormFiber n // toNormAssociate x=z}
  let g (u : GaussianIntˣ) : U :=
    ⟨⟨a*(u : GaussianInt),by
      rw [gaussianNorm_mul,show gaussianNorm (u : GaussianInt)=1 from
        Zsqrtd.norm_eq_one_iff.mpr u.isUnit,mul_one,haN]⟩,Subtype.ext
      ((Associates.mk_eq_mk_iff_associated.mpr (show Associated a (a*(u : GaussianInt)) from
        ⟨u,rfl⟩)).symm.trans ha)⟩
  have hG : Function.Bijective g := by
    constructor
    · intro u v h
      have hp : a*(u : GaussianInt)=a*(v : GaussianInt) :=
        congrArg (fun w : U => w.val.val) h
      exact Units.ext (mul_left_cancel₀ ha0 hp)
    · intro x
      have hEq : Associates.mk a=Associates.mk x.val.val :=
        ha.trans (congrArg Subtype.val x.property).symm
      obtain ⟨u,hu⟩ := Associates.mk_eq_mk_iff_associated.mp hEq
      exact ⟨u,Subtype.ext (Subtype.ext hu)⟩
  let e := (Equiv.ofBijective _ gaussianUnitFromFin_bijective).trans (Equiv.ofBijective g hG)
  simpa using (Fintype.card_congr e).symm

/-- The lattice sum counts each nonzero Gaussian associate exactly four
times, with equal character weight. -/
theorem gaussian_representative_sum_eq_four {n : ℕ} (hn : 0 < n)
    [Fintype (GaussianNormFiber n)] [∀ n, Fintype (AssociateNormFiber n)]
    (f : Associates GaussianInt →* ℂ) :
    (∑ w : GaussianNormFiber n, f (Associates.mk w.val)) =
      4*associateNormCoefficient f n := by
  classical
  let g : GaussianNormFiber n → AssociateNormFiber n := toNormAssociate
  change (∑ w : GaussianNormFiber n, f (g w).val) = _
  rw [← Fintype.sum_fiberwise' g (fun z => f z.val)]
  unfold associateNormCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have hc : Fintype.card {x : GaussianNormFiber n // g x=z} = 4 := associate_fiber_card hn z
  simp [hc]

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

private theorem gaussianNorm_pow (z : GaussianInt) (n : ℕ) :
    gaussianNorm (z^n)=(gaussianNorm z)^n :=
  map_pow (gaussianAssociateNorm.comp Associates.mkMonoidHom) z n

theorem gaussianNorm_star (z : GaussianInt) :
    gaussianNorm (star z)=gaussianNorm z := by
  rw [gaussianNorm,Zsqrtd.norm_conj,gaussianNorm]

private theorem gaussianNorm_of_associated {z w : GaussianInt} (h : Associated z w) :
    gaussianNorm z=gaussianNorm w :=
  congrArg gaussianAssociateNorm (Associates.mk_eq_mk_iff_associated.mpr h)

private theorem natCast_eq_mul_conjugate_of_norm {p : ℕ} {j : GaussianInt}
    (hj : gaussianNorm j=p) : (p : GaussianInt)=j*star j := by
  have h := Zsqrtd.norm_eq_mul_conj j
  rw [← GaussianInt.abs_natCast_norm j,Int.cast_natCast] at h
  exact (show j.norm.natAbs=p from hj) ▸ h

/-- A Gaussian integer with split prime-power norm factors, up to a unit,
into powers of the two primes above it. -/
theorem split_prime_power_norm_factor {p e : ℕ} (hp : p.Prime)
    {j z : GaussianInt} (hj : Prime j) (hj' : Prime (star j))
    (hN : gaussianNorm j=p) (hz : gaussianNorm z=p^e) :
    ∃ k ≤ e, Associated z (j^k*(star j)^(e-k)) := by
  let : GCDMonoid GaussianInt := EuclideanDomain.gcdMonoid GaussianInt
  have hd : z ∣ j^e*(star j)^e := by
    have h := dvd_gaussianNorm z
    rw [hz,Nat.cast_pow,natCast_eq_mul_conjugate_of_norm hN,mul_pow] at h
    exact h
  obtain ⟨u,v,hu,hv,huv⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨a,ha,ha'⟩ := (dvd_prime_pow hj e).mp hu
  obtain ⟨b,_,hb'⟩ := (dvd_prime_pow hj' e).mp hv
  have hab : Associated z (j^a*(star j)^b) := huv ▸ ha'.mul_mul hb'
  have hEq := gaussianNorm_of_associated hab
  rw [hz,gaussianNorm_mul,gaussianNorm_pow,gaussianNorm_pow,gaussianNorm_star,hN,← pow_add] at hEq
  have hExp : e=a+b := (pow_right_inj₀ hp.pos hp.ne_one).mp hEq
  refine ⟨a,ha,?_⟩
  rwa [show e-a=b by omega]

/-- For a rational prime inert in the Gaussian integers, the norm exponent
is even and gives the one associate above it. -/
theorem inert_prime_power_norm_factor {p e : ℕ} (hp : p.Prime)
    (hP : Prime (p : GaussianInt)) {z : GaussianInt} (hz : gaussianNorm z=p^e) :
    ∃ k : ℕ, e=2*k ∧ Associated z ((p : GaussianInt)^k) := by
  have hd : z ∣ (p : GaussianInt)^e := by
    have h := dvd_gaussianNorm z
    rwa [hz,Nat.cast_pow] at h
  obtain ⟨k,_,hk⟩ := (dvd_prime_pow hP e).mp hd
  have hEq := gaussianNorm_of_associated hk
  rw [hz,gaussianNorm_pow,gaussianNorm_natCast,← pow_two,← pow_mul] at hEq
  exact ⟨k,(pow_right_inj₀ hp.pos hp.ne_one).mp hEq,hk⟩

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

open Finset

private theorem powers_split_associates_injective {j : GaussianInt}
    (hj : Prime j) (hj' : Prime (star j)) (hNon : ¬ Associated j (star j)) (e : ℕ) :
    Function.Injective (fun k : ℕ => Associates.mk (j^k*(star j)^(e-k))) := by
  have hNo {a b : ℕ} (hab : a < b)
      (hEq : Associates.mk (j^a*(star j)^(e-a)) = Associates.mk (j^b*(star j)^(e-b))) :
      False := by
    have hD : j^b ∣ j^a*(star j)^(e-a) :=
      (dvd_mul_right _ _).trans (Associates.mk_eq_mk_iff_associated.mp hEq.symm).dvd
    have hRe : b = a+(b-a) := by omega
    rw [hRe,pow_add] at hD
    have hh : j^(b-a) ∣ (star j)^(e-a) :=
      (mul_dvd_mul_iff_left (pow_ne_zero a hj.ne_zero)).mp hD
    have hd : j ∣ star j := hj.dvd_of_dvd_pow
      ((dvd_pow_self _ (by omega : b-a ≠ 0)).trans hh)
    exact hNon (hj.irreducible.associated_of_dvd hj'.irreducible hd)
  intro a b h
  apply le_antisymm
  · exact le_of_not_gt (fun hlt => hNo hlt h.symm)
  · exact le_of_not_gt (fun hlt => hNo hlt h)

private noncomputable def splitNormFiberMap {p : ℕ} {j : GaussianInt}
    (hN : gaussianNorm j=p) (e : ℕ) (k : Fin (e+1)) : AssociateNormFiber (p^e) :=
  ⟨Associates.mk (j^k.val*(star j)^(e-k.val)),by
    change gaussianNorm (j^k.val*(star j)^(e-k.val))=_
    rw [gaussianNorm_mul,gaussianNorm_pow,gaussianNorm_pow,gaussianNorm_star,hN,← pow_add]
    have h : k.val+(e-k.val)=e := by omega
    rw [h]⟩

private theorem splitNormFiberMap_bijective {p : ℕ} (hp : p.Prime)
    {j : GaussianInt} (hj : Prime j) (hj' : Prime (star j))
    (hNon : ¬ Associated j (star j)) (hN : gaussianNorm j=p) (e : ℕ) :
    Function.Bijective (splitNormFiberMap hN e) := by
  constructor
  · intro k l h
    apply Fin.ext
    exact powers_split_associates_injective hj hj' hNon e (congrArg Subtype.val h)
  · rintro ⟨z,hz⟩
    obtain ⟨z,rfl⟩ := Associates.mk_surjective z
    obtain ⟨k,hk,ha⟩ := split_prime_power_norm_factor hp hj hj' hN hz
    exact ⟨⟨k,by omega⟩,Subtype.ext (Associates.mk_eq_mk_iff_associated.mpr ha.symm)⟩

/-- The split prime-power coefficient is the convolution of the two local
geometric sequences. -/
theorem split_norm_prime_power_coefficient
    [∀ n, Fintype (AssociateNormFiber n)] (f : Associates GaussianInt →* ℂ)
    {p : ℕ} (hp : p.Prime) {j : GaussianInt} (hj : Prime j) (hj' : Prime (star j))
    (hNon : ¬ Associated j (star j)) (hN : gaussianNorm j=p) (e : ℕ) :
    gaussianNormArithmetic f (p^e) =
      ∑ k ∈ range (e+1), (f (Associates.mk j))^k*(f (Associates.mk (star j)))^(e-k) := by
  classical
  let F := f.comp Associates.mkMonoidHom
  let E := Equiv.ofBijective _ (splitNormFiberMap_bijective hp hj hj' hNon hN e)
  change (if p^e=0 then 0 else associateNormCoefficient f (p^e)) = _
  rw [if_neg (pow_ne_zero _ hp.ne_zero)]
  change associateNormCoefficient f (p^e) = ∑ k ∈ range (e+1), (F j)^k*(F (star j))^(e-k)
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => (F j)^k*(F (star j))^(e-k)) (e+1)]
  unfold associateNormCoefficient
  apply (Fintype.sum_equiv E (fun (k : Fin (e+1)) => (F j)^k.val*(F (star j))^(e-k.val))
    (fun w : AssociateNormFiber (p^e) => f w.val) ?_).symm
  intro k
  change (F j)^k.val*(F (star j))^(e-k.val)=F (j^k.val*(star j)^(e-k.val))
  rw [map_mul,map_pow,map_pow]

private theorem inertNormFiber_empty_of_odd
    {p e : ℕ} (hp : p.Prime) (hP : Prime (p : GaussianInt))
    (he : ¬ 2 ∣ e) :
    IsEmpty (AssociateNormFiber (p^e)) := by
  refine ⟨?_⟩
  rintro ⟨z,hz⟩
  obtain ⟨z,rfl⟩ := Associates.mk_surjective z
  obtain ⟨k,hk,_⟩ := inert_prime_power_norm_factor hp hP hz
  exact he ⟨k,hk⟩

private theorem inertNormFiber_even_unique {p k : ℕ}
    (hp : p.Prime) (hP : Prime (p : GaussianInt)) (z : AssociateNormFiber (p^(2*k))) :
    z.val = Associates.mk ((p : GaussianInt)^k) := by
  obtain ⟨a,ha⟩ := Associates.mk_surjective z.val
  have hN : gaussianNorm a=p^(2*k) :=
    (congrArg gaussianAssociateNorm ha).trans z.property
  obtain ⟨l,hl,hA⟩ := inert_prime_power_norm_factor hp hP hN
  have h : l=k := by omega
  rw [h] at hA
  exact ha.symm.trans (Associates.mk_eq_mk_iff_associated.mpr hA)

/-- The inert prime contributes one term at each even power and zero
at any odd power. -/
theorem inert_norm_prime_power_coefficients [∀ n, Fintype (AssociateNormFiber n)]
    (f : Associates GaussianInt →* ℂ) {p : ℕ} (hp : p.Prime) (hP : Prime (p : GaussianInt))
    (k : ℕ) :
    gaussianNormArithmetic f (p^(2*k)) = (f (Associates.mk (p : GaussianInt)))^k ∧
      gaussianNormArithmetic f (p^(2*k+1)) = 0 := by
  classical
  let a : AssociateNormFiber (p^(2*k)) :=
    ⟨Associates.mk ((p : GaussianInt)^k),by
      change gaussianNorm ((p : GaussianInt)^k)=_
      rw [gaussianNorm_pow,gaussianNorm_natCast,← pow_two,← pow_mul]⟩
  constructor
  · change (if p^(2*k)=0 then 0 else associateNormCoefficient f (p^(2*k)))=_
    rw [if_neg (pow_ne_zero _ hp.ne_zero)]
    unfold associateNormCoefficient
    have ha (z : AssociateNormFiber (p^(2*k))) : z=a :=
      Subtype.ext (inertNormFiber_even_unique hp hP z)
    rw [show (univ : Finset (AssociateNormFiber (p^(2*k))))={a} from
      Finset.ext (fun z => by simp [ha z]),sum_singleton]
    exact map_pow (f.comp Associates.mkMonoidHom) (p : GaussianInt) k
  · change (if p^(2*k+1)=0 then 0 else associateNormCoefficient f (p^(2*k+1)))=_
    rw [if_neg (pow_ne_zero _ hp.ne_zero)]
    have : IsEmpty (AssociateNormFiber (p^(2*k+1))) :=
      inertNormFiber_empty_of_odd hp hP (by omega)
    simp [associateNormCoefficient]

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

open Finset

private noncomputable def rationalPrimeWeight (p : ℕ) (s : ℝ) : ℂ :=
  ((p : ℝ)^(-s) : ℝ)

private theorem weight_prime_power (p e : ℕ) (s : ℝ) :
    (((↑(p^e) : ℝ)^(-s) : ℝ) : ℂ) = (rationalPrimeWeight p s)^e := by
  have he : ((p:ℝ)^e)^(-s) = ((p : ℝ)^(-s))^e := by
    rw [← Real.rpow_natCast_mul (by positivity),mul_comm,Real.rpow_mul_natCast (by positivity)]
  rw [rationalPrimeWeight,← Complex.ofReal_pow,Nat.cast_pow,he]

private theorem weight_norm_lt_one {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 < s) :
    ‖rationalPrimeWeight p s‖ < 1 := by
  rw [rationalPrimeWeight,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

/-- The local factor at a split odd prime is the product of two
geometric factors, one for each prime above it. -/
theorem split_local_euler_factor [∀ n, Fintype (AssociateNormFiber n)]
    (f : Associates GaussianInt →* ℂ) {p : ℕ} (hp : p.Prime)
    {j : GaussianInt} (hj : Prime j) (hj' : Prime (star j)) (hNon : ¬ Associated j (star j))
    (hN : gaussianNorm j=p) {s : ℝ} (hs : 1 < s)
    (ha : ‖f (Associates.mk j)‖ ≤ 1) (hb : ‖f (Associates.mk (star j))‖ ≤ 1) :
    let w := rationalPrimeWeight p s
    (∑' e, gaussianSeriesArithmetic f s (p^e)) =
      (1-f (Associates.mk j)*w)⁻¹*(1-f (Associates.mk (star j))*w)⁻¹ := by
  let w := rationalPrimeWeight p s
  let a := f (Associates.mk j)
  let b := f (Associates.mk (star j))
  have hw := weight_norm_lt_one hp hs
  have hA : ‖a*w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt hw
  have hB : ‖b*w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans_lt hw
  have hTerm (e : ℕ) : gaussianSeriesArithmetic f s (p^e) =
      ∑ k ∈ range (e+1), (a*w)^k*(b*w)^(e-k) := by
    change ((↑(p^e) : ℝ)^(-s)) • gaussianNormArithmetic f (p^e) = _
    rw [split_norm_prime_power_coefficient f hp hj hj' hNon hN,Complex.real_smul,weight_prime_power,mul_sum]
    apply sum_congr rfl
    intro k hk
    have hke := mem_range.mp hk
    have hE : k+(e-k)=e := by omega
    change w^e*(a^k*b^(e-k)) = _
    calc
      _ = (w^k*w^(e-k))*(a^k*b^(e-k)) := by rw [← pow_add,hE]
      _ = _ := by rw [mul_pow,mul_pow]; ring
  change (∑' e, gaussianSeriesArithmetic f s (p^e)) = (1-a*w)⁻¹*(1-b*w)⁻¹
  simp_rw [hTerm]
  rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (summable_norm_geometric_of_norm_lt_one hA) (summable_norm_geometric_of_norm_lt_one hB),
    tsum_geometric_of_norm_lt_one hA,tsum_geometric_of_norm_lt_one hB]

set_option maxHeartbeats 600000 in
/-- The local factor at an inert prime starts at inverse norm p². -/
theorem inert_local_euler_factor [∀ n, Fintype (AssociateNormFiber n)]
    (f : Associates GaussianInt →* ℂ) {p : ℕ} (hp : p.Prime)
    (hP : Prime (p : GaussianInt)) {s : ℝ} (hs : 1 < s)
    (ha : ‖f (Associates.mk (p : GaussianInt))‖ ≤ 1) :
    (∑' e, gaussianSeriesArithmetic f s (p^e)) =
      (1-f (Associates.mk (p : GaussianInt))*(rationalPrimeWeight p s)^2)⁻¹ := by
  let w := rationalPrimeWeight p s
  let a := f (Associates.mk (p : GaussianInt))
  have hw := weight_norm_lt_one hp hs
  have hA : ‖a*w^2‖ < 1 := by
    rw [norm_mul,norm_pow]
    apply (mul_le_of_le_one_left (by positivity) ha).trans_lt
    exact (pow_lt_pow_left₀ hw (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).trans_eq (one_pow 2)
  have hEven (k : ℕ) : gaussianSeriesArithmetic f s (p^(2*k)) = (a*w^2)^k := by
    change ((↑(p^(2*k)) : ℝ)^(-s)) • gaussianNormArithmetic f (p^(2*k)) = _
    rw [(inert_norm_prime_power_coefficients f hp hP k).1,Complex.real_smul,weight_prime_power]
    change w^(2*k)*a^k = _
    calc
      _ = (w^2)^k*a^k := by rw [pow_mul]
      _ = _ := by rw [mul_pow,mul_comm]
  have hOdd (k : ℕ) : gaussianSeriesArithmetic f s (p^(2*k+1)) = 0 := by
    change ((↑(p^(2*k+1)) : ℝ)^(-s)) • gaussianNormArithmetic f (p^(2*k+1)) = _
    rw [(inert_norm_prime_power_coefficients f hp hP k).2,smul_zero]
  have hSE : Summable (fun k => gaussianSeriesArithmetic f s (p^(2*k))) := by
    simp_rw [hEven]
    exact summable_geometric_of_norm_lt_one hA
  have hSO : Summable (fun k => gaussianSeriesArithmetic f s (p^(2*k+1))) := by
    simp_rw [hOdd]
    exact summable_zero
  have hSplit := tsum_even_add_odd (f := fun e : ℕ => gaussianSeriesArithmetic f s (p^e)) hSE hSO
  calc
    _ = (∑' k, gaussianSeriesArithmetic f s (p^(2*k))) +
        (∑' k, gaussianSeriesArithmetic f s (p^(2*k+1))) := hSplit.symm
    _ = _ := by
      simp_rw [hEven,hOdd,tsum_zero,add_zero]
      exact tsum_geometric_of_norm_lt_one hA

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

open Finset Complex
open scoped ComplexConjugate

def reductionGaussian (m : ℕ) : GaussianInt →+* GaussianResidue m where
  toFun z := gaussianResidue m z.re z.im
  map_zero' := by ext <;> simp [gaussianResidue]
  map_one' := by ext <;> simp [gaussianResidue,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' z w := by ext <;> simp [gaussianResidue]
  map_mul' z w := by
    ext <;> simp [gaussianResidue,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring

noncomputable def gaussianAngleHom : GaussianInt →* ℂ where
  toFun z := (z : ℂ)/conj (z : ℂ)
  map_one' := by simp only [GaussianInt.toComplex_one,map_one,div_one]
  map_mul' z w := by
    rw [GaussianInt.toComplex_mul,map_mul,div_mul_div_comm]

noncomputable def weightedGaussianCharacter {m : ℕ}
    (χ : MulChar (GaussianResidue m) ℂ) (angular : Bool) : GaussianInt →* ℂ :=
  (if angular then gaussianAngleHom else 1)*(χ.toMonoidHom.comp (reductionGaussian m).toMonoidHom)

private theorem weightedGaussianCharacter_eval {m : ℕ}
    (χ : MulChar (GaussianResidue m) ℂ) (angular : Bool) (z : GaussianInt) :
    weightedGaussianCharacter χ angular z =
      gaussianWeight angular (z.re,z.im)*χ (gaussianResidue m z.re z.im) := by
  have hAngle : gaussianAngleHom z = anglePhase (z.re : ℝ) (z.im : ℝ) := by
    change (z : ℂ)/conj (z : ℂ) = anglePhase _ _
    rw [GaussianInt.toComplex_def]
    simp only [anglePhase,latticeCoord,Complex.ofReal_intCast]
  cases angular <;> simp [weightedGaussianCharacter,gaussianWeight,reductionGaussian,hAngle]

private noncomputable def gaussianAssociatesCharacter {f : GaussianInt →* ℂ}
    (hUnit : ∀ u : GaussianIntˣ, f u = 1) : Associates GaussianInt →* ℂ where
  toFun := Quotient.lift f (fun a b h => by obtain ⟨u,rfl⟩ := h; rw [map_mul,hUnit,mul_one])
  map_one' := map_one f
  map_mul' a b := by
    obtain ⟨a,rfl⟩ := Associates.mk_surjective a
    obtain ⟨b,rfl⟩ := Associates.mk_surjective b
    exact map_mul f a b

private noncomputable def latticeNormFiberEquiv (n : ℕ) :
    {z // z ∈ gaussianFiber n} ≃ GaussianNormFiber n where
  toFun z := ⟨⟨z.val.1,z.val.2⟩,by
    have hz := (mem_filter.mp z.property).2
    simpa only [gaussianSize,gaussianNorm,GaussianInt.natAbs_norm_eq,pow_two] using hz⟩
  invFun z := ⟨(z.val.re,z.val.im),by
    have hz : gaussianSize (z.val.re,z.val.im)=n := by
      simpa only [gaussianSize,gaussianNorm,GaussianInt.natAbs_norm_eq,pow_two] using z.property
    exact mem_filter.mpr ⟨mem_gaussianBox_of_size hz.le,hz⟩⟩
  left_inv z := by cases z; rfl
  right_inv z := by cases z; rfl

private theorem gaussianCoefficient_eq_four {m n : ℕ} (hn : 0 < n)
    [Fintype (GaussianNormFiber n)] [∀ n, Fintype (AssociateNormFiber n)]
    (χ : MulChar (GaussianResidue m) ℂ) (angular : Bool)
    (hUnit : ∀ u : GaussianIntˣ, weightedGaussianCharacter χ angular u=1) :
    gaussianCoefficient χ angular n =
      4*associateNormCoefficient (gaussianAssociatesCharacter hUnit) n := by
  classical
  let e := latticeNormFiberEquiv n
  let f := gaussianAssociatesCharacter hUnit
  have h := gaussian_representative_sum_eq_four hn f
  rw [← h]
  have hE (z : {z // z ∈ gaussianFiber n}) :
      gaussianWeight angular z.val*χ (gaussianResidue m z.val.1 z.val.2) =
        f (Associates.mk (e z).val) := by
    change _ = weightedGaussianCharacter χ angular ⟨z.val.1,z.val.2⟩
    rw [weightedGaussianCharacter_eval]
  have hSum := Fintype.sum_equiv e
    (fun z : {z // z ∈ gaussianFiber n} => gaussianWeight angular z.val*χ (gaussianResidue m z.val.1 z.val.2))
    (fun w : GaussianNormFiber n => f (Associates.mk w.val)) hE
  unfold gaussianCoefficient
  rw [← hSum]
  exact (Finset.sum_attach _ _).symm

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

/-- For a periodic Gaussian character with the required unit symmetry, the
Euler product over associate norms has the conductor-uniform series bound. -/
theorem bounded_gaussian_euler_product {m : ℕ} [NeZero m]
    [∀ n, Fintype (AssociateNormFiber n)]
    (χ : MulChar (GaussianResidue m) ℂ) (angular : Bool)
    (hχ : angular=false → χ≠1)
    (hUnit : ∀ u : GaussianIntˣ, weightedGaussianCharacter χ angular u=1)
    {s : ℝ} (hs : 1 < s) :
    let g := gaussianSeriesArithmetic (gaussianAssociatesCharacter hUnit) s
    HasProd (fun p : Nat.Primes => ∑' e, g ((p : ℕ)^e)) (∑' n, g n) ∧
      ‖∑' n, g n‖ ≤ (9*(3+Real.log (m^2 : ℕ))+660)/4 := by
  let f := gaussianAssociatesCharacter hUnit
  let g := gaussianSeriesArithmetic f s
  let r (n : ℕ) := (n : ℝ)^(-s) • gaussianCoefficient χ angular n
  have hTerm (n : ℕ) : r n = (4 : ℂ)*g n := by
    change r n = 4*((n : ℝ)^(-s) • gaussianNormArithmetic f n)
    by_cases hn : n=0
    · simp [hn,r,Real.zero_rpow (show -s ≠ 0 by linarith)]
    · let : Finite (GaussianNormFiber n) := gaussianNormFiber_finite n
      let : Fintype (GaussianNormFiber n) := Fintype.ofFinite _
      have h := gaussianCoefficient_eq_four (Nat.pos_of_ne_zero hn) χ angular hUnit
      change ((n : ℝ)^(-s) • gaussianCoefficient χ angular n) =
        4*((n : ℝ)^(-s) • (if n=0 then 0 else associateNormCoefficient f n))
      rw [if_neg hn,h]
      simp only [Complex.real_smul]
      ring
  have hr := summable_norm_smoothed_of_linear_mass (by norm_num : (0 : ℝ) ≤ 9)
    (gaussianCoefficient_abs_mass χ angular) hs
  have hg : Summable (fun n => ‖g n‖) := by
    have hS : Summable (fun n => ‖r n‖/4) := hr.div_const 4
    apply hS.congr
    intro n
    rw [hTerm n,norm_mul,show ‖(4 : ℂ)‖=4 by norm_num,mul_comm (4 : ℝ),mul_div_cancel_right₀]
    norm_num
  have hSum : (∑' n, r n) = (4 : ℂ)*(∑' n, g n) := by simp_rw [hTerm,tsum_mul_left]
  have hBound := gaussianCharacter_series_bound χ angular hχ hs
  change ‖∑' n, r n‖ ≤ _ at hBound
  rw [hSum,norm_mul,show ‖(4 : ℂ)‖=4 by norm_num] at hBound
  refine ⟨gaussianSeries_eulerProduct f s hg,?_⟩
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  rwa [mul_comm]

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

open Finset

private theorem norm_reductionGaussian (m : ℕ) (z : GaussianInt) :
    (reductionGaussian m z).norm = (gaussianNorm z : ZMod m) := by
  have h : (gaussianNorm z : ℤ) = z.norm := GaussianInt.abs_natCast_norm z
  have h' : (gaussianNorm z : ZMod m) = (z.norm : ZMod m) := by
    simpa only [Int.cast_natCast] using congrArg (fun a : ℤ => (a : ZMod m)) h
  rw [h',QuadraticAlgebra.norm_def]
  simp only [reductionGaussian,gaussianResidue,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk]
  rw [Zsqrtd.norm_def]
  push_cast
  ring

private theorem weightedGaussianCharacter_eq_zero_of_even_norm {m : ℕ} (hm : 2 ∣ m)
    (χ : MulChar (GaussianResidue m) ℂ) (angular : Bool)
    (z : GaussianInt) (hz : 2 ∣ gaussianNorm z) :
    weightedGaussianCharacter χ angular z=0 := by
  have hU : ¬ IsUnit (reductionGaussian m z) := by
    intro h
    have hn := h.map (QuadraticAlgebra.norm (R := ZMod m) (a := -1) (b := 0))
    rw [norm_reductionGaussian] at hn
    have h2 := hn.map (ZMod.castHom hm (ZMod 2))
    rw [map_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr hz] at h2
    exact not_isUnit_zero h2
  have h0 : χ (gaussianResidue m z.re z.im)=0 := χ.map_nonunit hU
  rw [weightedGaussianCharacter_eval,h0,mul_zero]

theorem weightedGaussianCharacter_norm_le_one {m : ℕ} [NeZero m]
    (χ : MulChar (GaussianResidue m) ℂ) (angular : Bool) (z : GaussianInt) :
    ‖weightedGaussianCharacter χ angular z‖ ≤ 1 := by
  rw [weightedGaussianCharacter_eval,norm_mul]
  apply mul_le_one₀ _ (norm_nonneg _) (gaussianResidue_character_norm_le_one χ _)
  cases angular
  · simp [gaussianWeight]
  · exact norm_anglePhase_le_one _ _

private theorem associates_weighted_gaussian_norm_le_one {m : ℕ} [NeZero m]
    (χ : MulChar (GaussianResidue m) ℂ) (angular : Bool)
    (hUnit : ∀ u : GaussianIntˣ, weightedGaussianCharacter χ angular u=1)
    (a : Associates GaussianInt) : ‖gaussianAssociatesCharacter hUnit a‖ ≤ 1 := by
  obtain ⟨z,rfl⟩ := Associates.mk_surjective a
  exact weightedGaussianCharacter_norm_le_one χ angular z

/-- With even rational period the ramified Euler factor is exactly one. -/
theorem ramified_local_euler_factor [∀ n, Fintype (AssociateNormFiber n)]
    {m : ℕ} (hm : 2 ∣ m) (χ : MulChar (GaussianResidue m) ℂ) (angular : Bool)
    (hUnit : ∀ u : GaussianIntˣ, weightedGaussianCharacter χ angular u=1) (s : ℝ) :
    (∑' e, gaussianSeriesArithmetic (gaussianAssociatesCharacter hUnit) s (2^e))=1 := by
  let f := gaussianAssociatesCharacter hUnit
  have hz (e : ℕ) (he : e≠0) : gaussianSeriesArithmetic f s (2^e)=0 := by
    have hN : gaussianNormArithmetic f (2^e)=0 := by
      change (if (2:ℕ)^e=0 then 0 else associateNormCoefficient f (2^e))=0
      rw [if_neg (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))]
      unfold associateNormCoefficient
      apply Finset.sum_eq_zero
      intro z _
      obtain ⟨w,hw⟩ := Associates.mk_surjective z.val
      rw [← hw]
      have hzN : gaussianNorm w=2^e :=
        (congrArg gaussianAssociateNorm hw).trans z.property
      have hD : 2 ∣ gaussianNorm w := by rw [hzN]; exact dvd_pow_self _ he
      exact weightedGaussianCharacter_eq_zero_of_even_norm hm χ angular w hD
    change ((↑((2 : ℕ)^e) : ℝ)^(-s)) • gaussianNormArithmetic f (2^e)=0
    rw [hN,smul_zero]
  change (∑' e, gaussianSeriesArithmetic f s (2^e))=1
  rw [tsum_eq_single 0 (fun e he => hz e he),pow_zero]
  exact (gaussianSeriesArithmetic_isMultiplicative f s).1

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

private theorem re_neg_log_lower (z : ℂ) (hz : ‖z‖ < 1) :
    z.re-‖z‖^2/2 ≤ (-Complex.log (1-z)).re := by
  have hz1 : (1 : ℂ)-z ≠ 0 := by
    intro h
    have he : z=1 := (sub_eq_zero.mp h).symm
    simp [he] at hz
  have hPos := norm_pos_iff.mpr hz1
  have hId : ‖(1 : ℂ)-z‖^2 = 1-2*z.re+‖z‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  have h := Real.log_le_sub_one_of_pos (pow_pos hPos 2)
  rw [Real.log_pow] at h
  norm_num at h
  rw [hId] at h
  rw [Complex.neg_re,Complex.log_re]
  linarith

private theorem primes_rpow_summable {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes => (p.val : ℝ)^(-s)) :=
  (Real.summable_nat_rpow.mpr (by linarith : -s < -1)).comp_injective Subtype.val_injective

/-- Two Gaussian Euler factors above a rational prime give a signed
prime harmonic estimate with a uniform error from higher powers. -/
theorem two_factor_prime_sum_upper {s : ℝ} (hs : 1 < s)
    (z₁ z₂ : Nat.Primes → ℂ)
    (h₁ : ∀ p, ‖z₁ p‖ ≤ (p.val : ℝ)^(-s))
    (h₂ : ∀ p, ‖z₂ p‖ ≤ (p.val : ℝ)^(-s))
    {L : ℂ} (hProd : HasProd (fun p => (1-z₁ p)⁻¹*(1-z₂ p)⁻¹) L)
    {T : ℝ} (hT : ‖L‖ ≤ T) :
    (∑' p : Nat.Primes, ((z₁ p).re+(z₂ p).re)) ≤ Real.log T +
      (∑' p : Nat.Primes, (p.val : ℝ)^(-(2 : ℝ))) := by
  let pWeight (p : Nat.Primes) := (p.val : ℝ)^(-s)
  let e (p : Nat.Primes) : ℂ := (-Complex.log (1-z₁ p))+(-Complex.log (1-z₂ p))
  have hLt (p : Nat.Primes) : pWeight p < 1 := by
    have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
    exact Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)
  have hNe {z : ℂ} (hz : ‖z‖ < 1) : (1 : ℂ)-z ≠ 0 := by
    intro he
    have he' : z=1 := (sub_eq_zero.mp he).symm
    simp [he'] at hz
  have hS₁ : Summable z₁ := (primes_rpow_summable hs).of_norm_bounded h₁
  have hS₂ : Summable z₂ := (primes_rpow_summable hs).of_norm_bounded h₂
  have hLog : Summable e := hS₁.clog_one_sub.neg.add hS₂.clog_one_sub.neg
  have hExp : Complex.exp (∑' p, e p) = L := by
    have h := hLog.hasSum.cexp.tprod_eq
    simp only [Function.comp_apply,e,Complex.exp_add,Complex.exp_neg,
      Complex.exp_log (hNe ((h₁ _).trans_lt (hLt _))),
      Complex.exp_log (hNe ((h₂ _).trans_lt (hLt _)))] at h
    exact h.symm.trans hProd.tprod_eq
  have hLn : ‖L‖ ≠ 0 := by rw [← hExp,Complex.norm_exp]; exact Real.exp_ne_zero _
  have hLogRe : (∑' p, (e p).re) = Real.log ‖L‖ := by
    rw [← hExp,Complex.norm_exp,Real.log_exp]
    exact (Complex.reCLM.map_tsum hLog).symm
  have hSq {z : Nat.Primes → ℂ} (hz : ∀ p, ‖z p‖ ≤ pWeight p) (p : Nat.Primes) :
      ‖z p‖^2 ≤ (p.val : ℝ)^(-(2 : ℝ)) := by
    have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast p.property.pos
    calc
      _ ≤ (pWeight p)^2 := pow_le_pow_left₀ (norm_nonneg _) (hz p) _
      _ = (p.val : ℝ)^(-s*2) := (Real.rpow_mul_natCast (by positivity) _ 2).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hp (by linarith)
  have hTerm (p : Nat.Primes) :
      (z₁ p).re+(z₂ p).re ≤ (e p).re+(p.val : ℝ)^(-(2 : ℝ)) := by
    have ha := re_neg_log_lower (z₁ p) ((h₁ p).trans_lt (hLt p))
    have hb := re_neg_log_lower (z₂ p) ((h₂ p).trans_lt (hLt p))
    change _ ≤ ((-Complex.log (1-z₁ p))+(-Complex.log (1-z₂ p))).re+_
    rw [Complex.add_re]
    linarith [hSq h₁ p,hSq h₂ p]
  have hSin := (hS₁.map Complex.reCLM Complex.reCLM.continuous).add
    (hS₂.map Complex.reCLM Complex.reCLM.continuous)
  have hSE : Summable (fun p : Nat.Primes => (e p).re) :=
    hLog.map Complex.reCLM Complex.reCLM.continuous
  have hSS := primes_rpow_summable (by norm_num : (1 : ℝ) < 2)
  calc
    _ ≤ ∑' p, ((e p).re+(p.val : ℝ)^(-(2 : ℝ))) :=
      Summable.tsum_le_tsum hTerm hSin (hSE.add hSS)
    _ = Real.log ‖L‖ + ∑' p : Nat.Primes, (p.val : ℝ)^(-(2 : ℝ)) := by
      rw [hSE.tsum_add hSS,hLogRe]
    _ ≤ _ := add_le_add_left (Real.log_le_log (norm_pos_iff.mpr (fun h => hLn (by rw [h,norm_zero]))) hT) _

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

open Finset

/-- The split-prime sum of an actual periodic Gaussian character, with or
without the angular factor, is bounded by the logarithm of its series bound. -/
theorem gaussian_split_prime_smoothed_upper {m : ℕ} [NeZero m]
    [∀ n, Fintype (AssociateNormFiber n)]
    (hm : 2 ∣ m) (χ : MulChar (GaussianResidue m) ℂ) (angular : Bool)
    (hχ : angular=false → χ≠1)
    (hUnit : ∀ u : GaussianIntˣ, weightedGaussianCharacter χ angular u=1)
    (J : Nat.Primes → GaussianInt)
    (hJ : ∀ p : Nat.Primes, p.val%4=1 →
      Prime (J p) ∧ Prime (star (J p)) ∧ gaussianNorm (J p)=p.val)
    {s : ℝ} (hs : 1 < s) :
    (∑' p : Nat.Primes, if p.val%4=1 then
      ((weightedGaussianCharacter χ angular (J p)).re+
        (weightedGaussianCharacter χ angular (star (J p))).re)*(p.val : ℝ)^(-s) else 0) ≤
      Real.log ((9*(3+Real.log (m^2 : ℕ))+660)/4) +
        2*(∑' p : Nat.Primes, (p.val : ℝ)^(-(2 : ℝ))) := by
  classical
  let f := gaussianAssociatesCharacter hUnit
  let L := ∑' n : ℕ, gaussianSeriesArithmetic f s n
  let T := (9*(3+Real.log (m^2 : ℕ))+660)/4
  let w (p : Nat.Primes) := rationalPrimeWeight p.val s
  let a (p : Nat.Primes) : ℂ :=
    if p.val%4=1 then f (Associates.mk (J p))*w p
    else if p.val=2 then 0 else f (Associates.mk (p.val : GaussianInt))*(w p)^2
  let b (p : Nat.Primes) : ℂ :=
    if p.val%4=1 then f (Associates.mk (star (J p)))*w p else 0
  let v (p : Nat.Primes) : ℝ := if p.val%4=1 then
      ((weightedGaussianCharacter χ angular (J p)).re+
        (weightedGaussianCharacter χ angular (star (J p))).re)*(p.val : ℝ)^(-s) else 0
  let P (p : Nat.Primes) := (p.val : ℝ)^(-s)
  let Q (p : Nat.Primes) := (p.val : ℝ)^(-(2 : ℝ))
  have hW (p : Nat.Primes) : ‖w p‖ = P p := Complex.norm_of_nonneg (by positivity)
  have hW₂ (p : Nat.Primes) : ‖(w p)^2‖ ≤ Q p := by
    rw [norm_pow,hW]
    have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast p.property.pos
    change ((p.val : ℝ)^(-s))^2 ≤ (p.val : ℝ)^(-(2 : ℝ))
    rw [← Real.rpow_mul_natCast (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le hp
    norm_num
    linarith
  have hf (x : Associates GaussianInt) : ‖f x‖ ≤ 1 :=
    associates_weighted_gaussian_norm_le_one χ angular hUnit x
  have hBasic (x : Associates GaussianInt) (p : Nat.Primes) : ‖f x*w p‖ ≤ P p := by
    rw [norm_mul,← hW]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf x)
  have hInert (p : Nat.Primes) : ‖f (Associates.mk (p.val : GaussianInt))*(w p)^2‖ ≤ Q p := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hW₂ p)
  have ha (p : Nat.Primes) : ‖a p‖ ≤ P p := by
    unfold a
    split
    · exact hBasic _ _
    · split
      · simpa using (show 0 ≤ P p by unfold P; positivity)
      · rw [← hW,norm_mul,norm_pow]
        have hw := (weight_norm_lt_one p.property hs).le
        have hsq : ‖w p‖^2 ≤ ‖w p‖ := by
          rw [pow_two]
          exact mul_le_of_le_one_left (norm_nonneg _) hw
        exact (mul_le_of_le_one_left (by positivity) (hf _)).trans hsq
  have hb (p : Nat.Primes) : ‖b p‖ ≤ P p := by
    unfold b
    split
    · exact hBasic _ _
    · simpa using (show 0 ≤ P p by unfold P; positivity)
  have hLoc (p : Nat.Primes) :
      (∑' e, gaussianSeriesArithmetic f s (p.val^e)) = (1-a p)⁻¹*(1-b p)⁻¹ := by
    by_cases h₄ : p.val%4=1
    · obtain ⟨hp,hp',hN⟩ := hJ p h₄
      have h₂ : p.val ≠ 2 := by omega
      have hNon := gaussian_not_associated_conjugate_of_odd_prime_norm p.property h₂ hN
      simpa only [a,b,h₄,if_true,w] using
        split_local_euler_factor f p.property hp hp' hNon hN hs (hf _) (hf _)
    · by_cases h₂ : p.val=2
      · have ha0 : a p=0 := by unfold a; rw [if_neg h₄,if_pos h₂]
        have hb0 : b p=0 := by simp only [b,h₄,if_false]
        rw [ha0,hb0,sub_zero,inv_one,mul_one,h₂]
        exact ramified_local_euler_factor hm χ angular hUnit s
      · have hOdd := p.property.odd_of_ne_two h₂
        obtain ⟨k,hk⟩ := hOdd
        have h₃ : p.val%4=3 := by omega
        let : Fact p.val.Prime := ⟨p.property⟩
        have hp := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p.val h₃
        simpa only [a,b,h₄,h₂,if_false,w,sub_zero,inv_one,mul_one] using
          inert_local_euler_factor f p.property hp hs (hf _)
  have hE := bounded_gaussian_euler_product χ angular hχ hUnit hs
  change HasProd (fun p : Nat.Primes => ∑' e, gaussianSeriesArithmetic f s (p.val^e)) L ∧
    ‖L‖ ≤ T at hE
  have hProd := hE.1
  simp_rw [hLoc] at hProd
  have hTotal := two_factor_prime_sum_upper hs a b ha hb hProd hE.2
  have hRe (p : Nat.Primes) (x : ℂ) : (x*w p).re = x.re*P p := by
    simp only [w,rationalPrimeWeight,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,P]
  have hCmp (p : Nat.Primes) : v p ≤ (a p).re+(b p).re+Q p := by
    have hQ0 : 0 ≤ Q p := by unfold Q; positivity
    by_cases h₄ : p.val%4=1
    · simp only [v,a,b,h₄,if_true,hRe]
      have h₁ : f (Associates.mk (J p)) = weightedGaussianCharacter χ angular (J p) := rfl
      have h₂ : f (Associates.mk (star (J p))) = weightedGaussianCharacter χ angular (star (J p)) := rfl
      rw [h₁,h₂,← add_mul]
      exact le_add_of_nonneg_right hQ0
    · by_cases h₂ : p.val=2
      · simpa [v,a,b,h₄,h₂] using hQ0
      · have hl := (Complex.abs_re_le_norm _).trans (hInert p)
        simp only [v,a,b,h₄,h₂,if_false,Complex.zero_re,add_zero]
        linarith [(abs_le.mp hl).1]
  have hPS := primes_rpow_summable hs
  have hQS : Summable Q := primes_rpow_summable (by norm_num : (1 : ℝ) < 2)
  have hV : Summable v := by
    apply (hPS.mul_left 2).of_norm_bounded
    intro p
    by_cases h₄ : p.val%4=1
    · have hReNorm (z : GaussianInt) : |(weightedGaussianCharacter χ angular z).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans (weightedGaussianCharacter_norm_le_one χ angular z)
      have h0 : 0 ≤ P p := by unfold P; positivity
      simp only [v,h₄,if_true,Real.norm_eq_abs,abs_mul]
      change |(weightedGaussianCharacter χ angular (J p)).re+
        (weightedGaussianCharacter χ angular (star (J p))).re| * |P p| ≤ 2*P p
      rw [abs_of_nonneg h0]
      apply mul_le_mul_of_nonneg_right _ h0
      exact (abs_add_le _ _).trans (by linarith [hReNorm (J p),hReNorm (star (J p))])
    · simp [v,h₄,P,Real.rpow_nonneg]
  have hAB : Summable (fun p : Nat.Primes => (a p).re+(b p).re) := by
    have hA : Summable a := hPS.of_norm_bounded ha
    have hB : Summable b := hPS.of_norm_bounded hb
    exact (hA.map Complex.reCLM Complex.reCLM.continuous).add (hB.map Complex.reCLM Complex.reCLM.continuous)
  change (∑' p, v p) ≤ Real.log T + 2*(∑' p, Q p)
  calc
    _ ≤ ∑' p, ((a p).re+(b p).re+Q p) := Summable.tsum_le_tsum hCmp hV (hAB.add hQS)
    _ ≤ _ := by rw [hAB.tsum_add hQS]; linarith only [hTotal]

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussianPrimeHarmonic

open Finset Filter
open scoped Topology

def primesThrough (B : ℕ) : Finset ℕ := (Finset.range (B+1)).filter Nat.Prime

theorem mem_primesThrough {B p : ℕ} : p ∈ primesThrough B ↔ p.Prime ∧ p ≤ B := by
  simp [primesThrough, and_comm]

private theorem primeFactors_factorial (B : ℕ) : B.factorial.primeFactors = primesThrough B := by
  ext p
  rw [Nat.mem_primeFactors, mem_primesThrough]
  refine ⟨fun h => ⟨h.1, h.1.dvd_factorial.mp h.2.1⟩, fun h => ?_⟩
  exact ⟨h.1,h.1.dvd_factorial.mpr h.2,Nat.factorial_ne_zero _⟩

private theorem div_le_factorial_exp {B p : ℕ} (hp : p.Prime) :
    B/p ≤ B.factorial.factorization p := by
  let k := Nat.log p B + 2
  rw [Nat.factorization_factorial hp (show Nat.log p B < k by dsimp [k]; omega)]
  have h := Finset.single_le_sum
    (s := Finset.Ico 1 k) (f := fun i => B/p^i) (fun i _ => Nat.zero_le _) (a := 1)
    (by simp [k])
  simpa only [pow_one] using h

private theorem div_real_le_twice_nat_div {B p : ℕ} (hp : 0 < p) (hb : p ≤ B) :
    (B : ℝ)/(p : ℝ) ≤ 2 * (B/p : ℕ) := by
  have hq : 0 < B/p := Nat.div_pos hb hp
  have hB : B ≤ 2*p*(B/p) := by
    calc
      B = p*(B/p)+B%p := (Nat.div_add_mod _ _).symm
      _ ≤ p*(B/p)+p*(B/p) := Nat.add_le_add_left
        ((Nat.mod_lt _ hp).le.trans (Nat.le_mul_of_pos_right p hq)) _
      _ = _ := by ring
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  apply (div_le_iff₀ hpR).mpr
  have hBR : (B : ℝ) ≤ 2*(p : ℝ)*(B/p : ℕ) := by exact_mod_cast hB
  linarith only [hBR]

/-- A factorial bound on the weighted prime harmonic sum, with no
asymptotic prime-counting result. -/
theorem weighted_harmonic_le {B : ℕ} (hB : 0 < B) :
    (∑ p ∈ primesThrough B, Real.log p / (p : ℝ)) ≤ 2*Real.log B := by
  have hBR : 0 < (B : ℝ) := by exact_mod_cast hB
  have hLog : (∑ p ∈ primesThrough B, (B.factorial.factorization p : ℝ)*Real.log p) =
      Real.log (B.factorial : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
      primeFactors_factorial]
  have hFact : Real.log (B.factorial : ℝ) ≤ (B : ℝ)*Real.log B := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos B)
    exact_mod_cast Nat.factorial_le_pow B
  calc
    _ ≤ ∑ p ∈ primesThrough B,
        (2 / (B : ℝ)) * ((B.factorial.factorization p : ℝ)*Real.log p) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hPrime,hpB⟩ := mem_primesThrough.mp hp
      have hpR : 0 < (p : ℝ) := by exact_mod_cast hPrime.pos
      have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hPrime.pos)
      have hq := div_real_le_twice_nat_div hPrime.pos hpB
      have he : ((B/p : ℕ) : ℝ) ≤ (B.factorial.factorization p : ℝ) := by
        exact_mod_cast div_le_factorial_exp hPrime (B := B)
      have hI := hq.trans (mul_le_mul_of_nonneg_left he (by norm_num))
      have hJ := mul_le_mul_of_nonneg_right hI hlog
      apply (mul_le_mul_iff_right₀ hBR).mp
      calc
        _ = ((B : ℝ)/p)*Real.log p := by field_simp
        _ ≤ (2 * B.factorial.factorization p) * Real.log p := hJ
        _ = _ := by field_simp
    _ = (2/(B : ℝ))*Real.log (B.factorial : ℝ) := by rw [← Finset.mul_sum, hLog]
    _ ≤ (2/(B : ℝ))*((B : ℝ)*Real.log B) := mul_le_mul_of_nonneg_left hFact (by positivity)
    _ = _ := by field_simp

end Erdos940SplitProofGaussianPrimeHarmonic

namespace Erdos940SplitProofGaussianPrimeHarmonic

open Finset

private noncomputable def smoothingExponent (B : ℕ) : ℝ := 1 / Real.log B

private theorem smoothingExponent_pos {B : ℕ} (hB : 1 < B) : 0 < smoothingExponent B :=
  one_div_pos.mpr (Real.log_pos (by exact_mod_cast hB))

private theorem harmonic_power_band {B k : ℕ} (hB : 1 < B) (hk : 1 ≤ k)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ B^k ≤ p ∧ p < B^(k+1)) :
    (∑ p ∈ S, (1 : ℝ)/p) ≤ 4 := by
  have hlog : 0 < Real.log B := Real.log_pos (by exact_mod_cast hB)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hA : 0 < (k : ℝ)*Real.log B := mul_pos hk0 hlog
  have hS' : S ⊆ primesThrough (B^(k+1)) :=
    fun p hp => mem_primesThrough.mpr ⟨(hS p hp).1,(hS p hp).2.2.le⟩
  have hB' : 0 < B^(k+1) := pow_pos (by omega) _
  have hC (p : ℕ) (hp : p ∈ S) : (k : ℝ)*Real.log B ≤ Real.log p := by
    rw [← Real.log_pow,← Nat.cast_pow]
    exact Real.log_le_log (by exact_mod_cast (show 0 < B^k by positivity))
      (by exact_mod_cast (hS p hp).2.1)
  apply (mul_le_mul_iff_right₀ hA).mp
  calc
    _ = ∑ p ∈ S, ((k : ℝ)*Real.log B) / (p : ℝ) := by simp only [Finset.mul_sum,div_eq_mul_inv,one_mul]
    _ ≤ ∑ p ∈ S, Real.log p/(p : ℝ) :=
      Finset.sum_le_sum fun p hp => div_le_div_of_nonneg_right (hC p hp) (by positivity)
    _ ≤ ∑ p ∈ primesThrough (B^(k+1)), Real.log p/(p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hS'
      intro p hp _
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_primesThrough.mp hp).1.pos)) (by positivity)
    _ ≤ 2*Real.log (↑(B^(k+1)) : ℝ) := weighted_harmonic_le hB'
    _ = 2*((k : ℝ)+1)*Real.log B := by rw [Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one]; ring
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hkR) hlog.le]

/-- Farther primes cost an absolute constant at exponent 1+1/log B.
The proof uses power bands of B and the factorial bound. -/
theorem summable_tail_smoothing_bound {B : ℕ} (hB : 1 < B) :
    (∑' p : {p : ℕ // p.Prime ∧ B < p},
      (p.val : ℝ)^(-(1+smoothingExponent B))) ≤
      ∑' k : ℕ, 4*Real.exp (-(k : ℝ)) := by
  classical
  let I := {p : ℕ // p.Prime ∧ B < p}
  let f (p : I) : ℝ := (p.val : ℝ)^(-(1+smoothingExponent B))
  let g (k : ℕ) : ℝ := 4*Real.exp (-(k : ℝ))
  have hG : Summable g := by
    have hq : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hs := (summable_geometric_of_lt_one (Real.exp_nonneg (-1)) hq).mul_left (4 : ℝ)
    simpa only [g,← Real.exp_nat_mul,mul_neg,mul_one] using hs
  have hF : Summable f := by
    have hq : -(1+smoothingExponent B) < -1 := by linarith [smoothingExponent_pos hB]
    exact ((Real.summable_nat_rpow.mpr hq)).comp_injective Subtype.val_injective
  apply hF.tsum_le_of_sum_le
  intro S
  let k (p : I) := Nat.log B p.val
  let K := S.image k
  have hMap (p : I) (hp : p ∈ S) : k p ∈ K := Finset.mem_image_of_mem _ hp
  have hGroup (j : ℕ) (hj : j ∈ K) : (∑ p ∈ S.filter (fun p => k p=j), f p) ≤ g j := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
    let j := k p
    have hj : 1 ≤ j := Nat.le_log_of_pow_le hB (by simpa using p.property.2.le)
    let R := S.filter (fun q => k q=j)
    let R' := R.map (⟨Subtype.val,Subtype.val_injective⟩ : I ↪ ℕ)
    have hBounds (q : I) (hq : q ∈ R) : B^j ≤ q.val ∧ q.val < B^(j+1) := by
      have he := (Finset.mem_filter.mp hq).2
      rw [← he]
      exact ⟨Nat.pow_log_le_self _ q.property.1.ne_zero,Nat.lt_pow_succ_log_self hB _⟩
    have hRec : (∑ q ∈ R, (1 : ℝ)/(q.val : ℝ)) ≤ 4 := by
      have hr := harmonic_power_band hB hj R' (by
        intro q hq
        obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hq
        exact ⟨v.property.1,hBounds v hv⟩)
      dsimp only [R'] at hr
      rw [Finset.sum_map] at hr
      exact hr
    have hf (q : I) (hq : q ∈ R) :
        f q ≤ (1/(q.val : ℝ))*Real.exp (-(j : ℝ)) := by
      have hqR : 0 < (q.val : ℝ) := by exact_mod_cast q.property.1.pos
      have hB' : 0 < B^j := pow_pos (by omega) _
      have hD : (j : ℝ)*Real.log B ≤ Real.log q.val := by
        rw [← Real.log_pow,← Nat.cast_pow]
        exact Real.log_le_log (by exact_mod_cast hB') (by exact_mod_cast (hBounds q hq).1)
      have hLog : 0 < Real.log B := Real.log_pos (by exact_mod_cast hB)
      have hE : (q.val : ℝ)^(-smoothingExponent B) ≤ Real.exp (-(j : ℝ)) := by
        rw [Real.rpow_def_of_pos hqR]
        apply Real.exp_le_exp.mpr
        unfold smoothingExponent
        have hh := (le_div_iff₀ hLog).mpr hD
        rw [mul_neg,mul_one_div]
        exact neg_le_neg hh
      unfold f
      rw [neg_add,Real.rpow_add hqR,Real.rpow_neg_one,← one_div]
      exact mul_le_mul_of_nonneg_left hE (by positivity)
    calc
      _ ≤ ∑ q ∈ R, (1/(q.val : ℝ))*Real.exp (-(j : ℝ)) := Finset.sum_le_sum hf
      _ = (∑ q ∈ R, (1 : ℝ)/(q.val : ℝ))*Real.exp (-(j : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hRec (Real.exp_nonneg _)
  change (∑ p ∈ S, f p) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hMap f]
  exact (Finset.sum_le_sum hGroup).trans (hG.sum_le_tsum K (fun _ _ => by unfold g; positivity))

/-- Changing 1/p to 1/p^(1+1/log B) below B has total absolute error at most 2. -/
theorem finite_smoothing_error {B : ℕ} (hB : 1 < B) :
    (∑ p ∈ primesThrough B, ((1 : ℝ)/p - (p : ℝ)^(-(1+smoothingExponent B)))) ≤ 2 := by
  have hlog : 0 < Real.log B := Real.log_pos (by exact_mod_cast hB)
  let δ := smoothingExponent B
  have hδ : 0 < δ := smoothingExponent_pos hB
  calc
    _ ≤ ∑ p ∈ primesThrough B, δ*(Real.log p/(p : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpR : 0 < (p : ℝ) := by exact_mod_cast (mem_primesThrough.mp hp).1.pos
      have hE := Real.add_one_le_exp (Real.log p * (-δ))
      have he : 1 - Real.exp (Real.log p*(-δ)) ≤ δ*Real.log p := by linarith
      have hx := mul_le_mul_of_nonneg_left he (show 0 ≤ (1 : ℝ)/p by positivity)
      change (1 : ℝ)/p - (p : ℝ)^(-(1+δ)) ≤ _
      rw [neg_add,Real.rpow_add hpR,Real.rpow_neg_one,Real.rpow_def_of_pos hpR]
      calc
        _ = (1/(p : ℝ))*(1-Real.exp (Real.log p*(-δ))) := by ring
        _ ≤ (1/(p : ℝ))*(δ*Real.log p) := hx
        _ = _ := by ring
    _ = δ*(∑ p ∈ primesThrough B, Real.log p/(p : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ δ*(2*Real.log B) := mul_le_mul_of_nonneg_left (weighted_harmonic_le (by omega)) hδ.le
    _ = _ := by unfold δ smoothingExponent; field_simp

end Erdos940SplitProofGaussianPrimeHarmonic

namespace Erdos940SplitProofGaussianPrimeHarmonic

open Finset

/-- Remove the smoothing from a signed prime sum at a uniformly bounded cost. -/
theorem finite_signed_le_smoothed {B : ℕ} (hB : 1 < B) (w : ℕ → ℝ)
    (hw : ∀ p, p.Prime → |w p| ≤ 1) :
    (∑ p ∈ primesThrough B, w p/(p : ℝ)) ≤
      (∑' p : Nat.Primes, w p.val*(p.val : ℝ)^(-(1+smoothingExponent B))) +
         2 + ∑' k : ℕ, 4*Real.exp (-(k : ℝ)) := by
  classical
  let e := -(1+smoothingExponent B)
  let P := (primesThrough B).subtype Nat.Prime
  let f (p : {p : ℕ // p.Prime}) := w p.val*(p.val : ℝ)^e
  have he : e < -1 := by dsimp [e]; linarith [smoothingExponent_pos hB]
  have heS : Summable (fun n : ℕ => (n : ℝ)^e) := Real.summable_nat_rpow.mpr he
  have hSf : Summable f := by
    apply (heS.comp_injective (i := @Subtype.val ℕ Nat.Prime) Subtype.val_injective).of_norm_bounded
    intro p
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p.val : ℝ)^e)]
    exact mul_le_of_le_one_left (by positivity) (hw _ p.property)
  have hEq : (∑ p ∈ P, f p) = ∑ p ∈ primesThrough B, w p*(p : ℝ)^e := by
    have hMem (p : ℕ) (hp : p ∈ primesThrough B) : p.Prime := (mem_primesThrough.mp hp).1
    have hSum := Finset.sum_subtype_eq_sum_filter (s := primesThrough B)
      (fun p : ℕ => w p*(p : ℝ)^e) (p := Nat.Prime)
    rw [Finset.filter_true_of_mem hMem] at hSum
    exact hSum
  have hBelow : (∑ p ∈ primesThrough B, w p/(p : ℝ)) ≤ (∑ p ∈ P, f p)+2 := by
    rw [hEq]
    apply sub_le_iff_le_add'.mp
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.sum_le_sum ?_) (finite_smoothing_error hB)
    intro p hp
    obtain ⟨hpPrime,_⟩ := mem_primesThrough.mp hp
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hpPrime.pos
    have hR : (p : ℝ)^e ≤ 1/(p : ℝ) := by
      rw [one_div,← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hpR he.le
    have hW : w p ≤ 1 := (le_abs_self _).trans (hw _ hpPrime)
    calc
      _ = w p*(1/(p : ℝ)-(p : ℝ)^e) := by ring
      _ ≤ _ := mul_le_of_le_one_left (sub_nonneg.mpr hR) hW
  let T := {p : {p : ℕ // p.Prime} // p ∉ P}
  let U := {p : ℕ // p.Prime ∧ B < p}
  have hP (p : {p : ℕ // p.Prime}) : p ∈ P ↔ p.val ≤ B := by
    unfold P
    rw [Finset.mem_subtype,mem_primesThrough]
    exact ⟨And.right,fun h => ⟨p.property,h⟩⟩
  let E : T ≃ U :=
    { toFun := fun p => ⟨p.val.val,p.val.property,not_le.mp (fun h => p.property ((hP _).mpr h))⟩
      invFun := fun p => ⟨⟨p.val,p.property.1⟩,fun h => (not_le_of_gt p.property.2) ((hP _).mp h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hTailS : Summable (fun p : T => (p.val.val : ℝ)^e) :=
    heS.comp_injective (Subtype.val_injective.comp Subtype.val_injective)
  have hTail : -(∑' p : T, f p.val) ≤ ∑' k : ℕ, 4*Real.exp (-(k : ℝ)) := by
    rw [← tsum_neg]
    calc
      _ ≤ ∑' p : T, (p.val.val : ℝ)^e := by
        apply ((hSf.subtype _).neg).tsum_le_tsum _ hTailS
        intro p
        change -(w p.val.val*(p.val.val : ℝ)^e) ≤ _
        rw [← neg_mul]
        have hw' : -w p.val.val ≤ 1 := (neg_le_abs _).trans (hw _ p.val.property)
        exact mul_le_of_le_one_left (by positivity) hw'
      _ = ∑' p : U, (p.val : ℝ)^e := E.tsum_eq (fun p : U => (p.val : ℝ)^e)
      _ ≤ _ := summable_tail_smoothing_bound hB
  have hs := hSf.sum_add_tsum_subtype_compl P
  change (∑ p ∈ P, f p)+(∑' p : T, f p.val) = ∑' p : {p : ℕ // p.Prime}, f p at hs
  change (∑ p ∈ primesThrough B, w p/(p : ℝ)) ≤
    (∑' p : {p : ℕ // p.Prime}, f p)+2+∑' k : ℕ, 4*Real.exp (-(k : ℝ))
  linarith

end Erdos940SplitProofGaussianPrimeHarmonic

namespace Erdos940SplitProofGaussian

open Finset Erdos940SplitProofGaussianPrimeHarmonic

noncomputable def splitGaussianWeight {m : ℕ}
    (χ : MulChar (GaussianResidue m) ℂ) (angular : Bool) (J : Nat.Primes → GaussianInt)
    (p : ℕ) : ℝ :=
  if hp : p.Prime then
    if p%4=1 then
      (weightedGaussianCharacter χ angular (J ⟨p,hp⟩)).re+
        (weightedGaussianCharacter χ angular (star (J ⟨p,hp⟩))).re
    else 0
  else 0

/-- The unsmoothed split-prime harmonic sum for a presented Gaussian
character has a conductor-uniform bound. -/
theorem gaussian_split_prime_harmonic_upper {m : ℕ} [NeZero m]
    [∀ n, Fintype (AssociateNormFiber n)]
    (hm : 2 ∣ m) (χ : MulChar (GaussianResidue m) ℂ) (angular : Bool)
    (hχ : angular=false → χ≠1)
    (hUnit : ∀ u : GaussianIntˣ, weightedGaussianCharacter χ angular u=1)
    (J : Nat.Primes → GaussianInt)
    (hJ : ∀ p : Nat.Primes, p.val%4=1 →
      Prime (J p) ∧ Prime (star (J p)) ∧ gaussianNorm (J p)=p.val) (B : ℕ) :
    (∑ p ∈ primesThrough B, splitGaussianWeight χ angular J p/(p : ℝ)) ≤
      Real.log ((9*(3+Real.log (m^2 : ℕ))+660)/4) +
        2*(∑' p : Nat.Primes, (p.val : ℝ)^(-(2 : ℝ))) + 4 +
        2*(∑' k : ℕ, 4*Real.exp (-(k : ℝ))) := by
  let w := splitGaussianWeight χ angular J
  have hW (p : ℕ) (hp : p.Prime) : |w p/2| ≤ 1 := by
    have hRe (z : GaussianInt) : |(weightedGaussianCharacter χ angular z).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (weightedGaussianCharacter_norm_le_one χ angular _)
    unfold w splitGaussianWeight
    rw [dif_pos hp]
    split
    · rw [abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      apply (div_le_iff₀ (by norm_num : (0 : ℝ)<2)).mpr
      exact (abs_add_le _ _).trans (by linarith [hRe (J ⟨p,hp⟩),hRe (star (J ⟨p,hp⟩))])
    · simp
  by_cases hB : 1 < B
  · let s := 1+smoothingExponent B
    have hs : 1 < s := by dsimp [s]; linarith [smoothingExponent_pos hB]
    have h := finite_signed_le_smoothed hB (fun n => w n/2) hW
    have hE := gaussian_split_prime_smoothed_upper hm χ angular hχ hUnit J hJ hs
    have hF : (∑ p ∈ primesThrough B, (w p/2)/(p : ℝ)) =
        (∑ p ∈ primesThrough B, w p/(p : ℝ))/2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro p _
      rw [div_div,div_div,mul_comm]
    have hA : (∑' p : Nat.Primes, (w p.val/2)*(p.val : ℝ)^(-s)) =
        (∑' p : Nat.Primes, w p.val*(p.val : ℝ)^(-s))/2 := by
      rw [← tsum_div_const]
      apply tsum_congr
      intro p
      ring
    have hS :
        (∑' p : Nat.Primes, w p.val*(p.val : ℝ)^(-s)) =
          ∑' p : Nat.Primes, if p.val%4=1 then
            ((weightedGaussianCharacter χ angular (J p)).re+
              (weightedGaussianCharacter χ angular (star (J p))).re)*(p.val : ℝ)^(-s) else 0 := by
      apply tsum_congr
      rintro ⟨p,hp⟩
      unfold w splitGaussianWeight
      rw [dif_pos hp]
      split <;> simp
    change (∑ p ∈ primesThrough B, (w p/2)/(p : ℝ)) ≤
      (∑' p : Nat.Primes, (w p.val/2)*(p.val : ℝ)^(-s))+2+
        (∑' k : ℕ, 4*Real.exp (-(k : ℝ))) at h
    rw [hF,hA,hS] at h
    change (∑ p ∈ primesThrough B, w p/(p : ℝ)) ≤ _
    linarith only [h,hE]
  · have hempty : primesThrough B=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp,hle⟩ := mem_primesThrough.mp hp
      have := hp.two_le
      omega
    rw [hempty,sum_empty]
    have hm₁ : (1 : ℝ) ≤ (m^2 : ℕ) := by
      exact_mod_cast (show 1 ≤ m^2 from Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (NeZero.ne m)))
    have hLog : 0 ≤ Real.log ((9*(3+Real.log (m^2 : ℕ))+660)/4) := by
      apply Real.log_nonneg
      linarith [Real.log_nonneg hm₁]
    have hp0 : 0 ≤ ∑' p : Nat.Primes, (p.val : ℝ)^(-(2 : ℝ)) := tsum_nonneg (fun p => by positivity)
    have hK : 0 ≤ ∑' k : ℕ, 4*Real.exp (-(k : ℝ)) := tsum_nonneg (fun k => by positivity)
    linarith

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

/-- A polynomial bound on the rational period turns the nested logarithm
into a constant plus any positive multiple of log D. -/
theorem log_period_subpower (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) (k : ℕ) :
    ∃ C : ℝ, ∀ m D : ℕ, 0 < m → 0 < D → (m : ℝ) ≤ A*(D : ℝ)^k →
      Real.log ((9*(3+Real.log (m^2 : ℕ))+660)/4) ≤ C+η*Real.log D := by
  let U := 172+5*Real.log A+5*(k : ℝ)/η
  refine ⟨Real.log U,?_⟩
  intro m D hm hD hCap
  have hA0 : 0 < A := (by norm_num : (0 : ℝ)<1).trans_le hA
  have hM0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hL := Real.log_le_log hM0 hCap
  rw [Real.log_mul hA0.ne' (pow_ne_zero k hD0.ne'),Real.log_pow] at hL
  have hM : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hDN : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  have hAN : 0 ≤ Real.log A := Real.log_nonneg hA
  have hU : 0 < U := by unfold U; positivity
  have hU' : (9/2 : ℝ)*(k : ℝ) ≤ U*η := by
    unfold U
    have hEq : (5*(k : ℝ)/η)*η = 5*k := div_mul_cancel₀ _ hη.ne'
    have hK : (0 : ℝ) ≤ k := by positivity
    nlinarith [mul_nonneg (show 0 ≤ 172+5*Real.log A by positivity) hη.le]
  have hExp := Real.add_one_le_exp (η*Real.log D)
  have hT : 0 < (9*(3+Real.log (m^2 : ℕ))+660)/4 := by
    rw [Nat.cast_pow,Real.log_pow]
    positivity
  have hTU : (9*(3+Real.log (m^2 : ℕ))+660)/4 ≤ U*Real.exp (η*Real.log D) := by
    calc
      _ ≤ U+U*η*Real.log D := by
        rw [Nat.cast_pow,Real.log_pow]
        have h₁ : (687/4 : ℝ)+(9/2:ℝ)*Real.log A ≤ U := by
          unfold U
          linarith [show 0 ≤ 5*(k : ℝ)/η by positivity]
        have h₂ := mul_le_mul_of_nonneg_right hU' hDN
        linarith [mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 9/2)]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hExp hU.le
        linarith
  exact (Real.log_le_log hT hTU).trans_eq (by
    rw [Real.log_mul hU.ne' (Real.exp_ne_zero _),Real.log_exp])

end Erdos940SplitProofGaussian

namespace Erdos940SplitProofGaussian

open Zsqrtd Complex

private abbrev ModTwoGaussian := QuadraticAlgebra (ZMod 2) (-1) 0

private def axisSign (z : ModTwoGaussian) : ℤ :=
  if z.re=z.im then 0 else if z.im=0 then 1 else -1

private theorem axisSign_mul (z w : ModTwoGaussian) :
    axisSign (z*w) = axisSign z*axisSign w := by
  rcases z with ⟨a,b⟩
  rcases w with ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private theorem axisSign_nonunit (z : ModTwoGaussian) (hz : ¬ IsUnit z) : axisSign z = 0 := by
  by_contra h
  apply hz
  apply IsUnit.of_mul_eq_one z
  rcases z with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> first | decide | exact (h (by decide)).elim

/-- The parity character on the Gaussian residues modulo two. Its value at
the imaginary unit corrects the sign of the angular weight. -/
noncomputable def angularParityChar : MulChar ModTwoGaussian ℂ where
  toFun z := (axisSign z : ℂ)
  map_one' := by norm_num [show axisSign (1 : ModTwoGaussian)=1 by decide]
  map_mul' z w := by rw [axisSign_mul,Int.cast_mul]
  map_nonunit' z hz := by rw [axisSign_nonunit z hz,Int.cast_zero]

theorem angularParityChar_imaginary :
    angularParityChar (⟨0,1⟩ : ModTwoGaussian) = (-1 : ℂ) := by
  change (axisSign (⟨0,1⟩ : ModTwoGaussian) : ℂ) = _
  rw [show axisSign (⟨0,1⟩ : ModTwoGaussian) = -1 by decide,Int.cast_neg,Int.cast_one]

theorem angularParityChar_one_of_odd_real_even_imag (z : GaussianInt)
    (hr : (z.re : ZMod 2)=1) (hi : (z.im : ZMod 2)=0) :
    angularParityChar ⟨(z.re : ZMod 2),(z.im : ZMod 2)⟩ = 1 := by
  rw [hr,hi]
  exact angularParityChar.map_one

end Erdos940SplitProofGaussian

namespace Erdos940SplitProof

open Finset Complex Erdos940SplitProofGaussianCRT Erdos940SplitProofGaussian Erdos940SplitProofReciprocity
open scoped ComplexConjugate

private theorem exists_odd_local_character {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ∃ θ : MulChar (Res q) ℂ, orderOf θ = 4 ∧ θ (-1) = 1 ∧
      ∀ (p : ℕ) [Fact p.Prime], p≠q →
        ∀ (χ : MulChar (ZMod p) ℂ), orderOf χ = 4 →
        ∀ j : GaussianInt, (j : ℂ) = jacobiSum χ χ → j.norm = (p : ℤ) →
          χ (if q%4=3 then -(q : ZMod p) else (q : ZMod p)) = θ (reduce q j) := by
  let : Fact q.Prime := ⟨hq⟩
  rcases Nat.odd_mod_four_iff.mp ((hq.mod_two_eq_one_iff_ne_two).mpr hq2) with h | h
  · obtain ⟨θ,hOrd,hNeg,hEval⟩ := split_gaussian_residue_character h
    refine ⟨θ,hOrd,hNeg,fun p hp hpq χ hχ j hj hN => ?_⟩
    rw [if_neg (by omega)]
    exact hEval p hpq χ hχ j hj hN
  · obtain ⟨θ,hOrd,hNeg,hEval⟩ := inert_gaussian_residue_character h
    refine ⟨θ,hOrd,hNeg,fun p hp hpq χ hχ j hj hN => ?_⟩
    rw [if_pos h]
    exact hEval p hpq χ hχ j hj hN

private noncomputable def oddLocal (R q : ℕ) : MulChar (Res q) ℂ :=
  if hq : q ∈ oddFactors R then
    Classical.choose (exists_odd_local_character (mem_oddFactors hq).1 (mem_oddFactors hq).2.1)
  else 1

private theorem oddLocal_spec {R q : ℕ} (hq : q ∈ oddFactors R) :
    orderOf (oddLocal R q) = 4 ∧ oddLocal R q (-1) = 1 ∧
      ∀ (p : ℕ) [Fact p.Prime], p≠q →
        ∀ (χ : MulChar (ZMod p) ℂ), orderOf χ = 4 →
        ∀ j : GaussianInt, (j : ℂ) = jacobiSum χ χ → j.norm = (p : ℤ) →
          χ (if q%4=3 then -(q : ZMod p) else (q : ZMod p)) = oddLocal R q (reduce q j) := by
  rw [oddLocal,dif_pos hq]
  exact Classical.choose_spec (exists_odd_local_character (mem_oddFactors hq).1 (mem_oddFactors hq).2.1)

private def inertMultiplicity (R : ℕ) : ℕ :=
  ∑ q ∈ oddFactors R, if q%4=3 then R.factorization q else 0

private def signedTwoExponent (R : ℕ) (negative : Bool) : ℕ :=
  R.factorization 2+2*((if negative then 1 else 0)+inertMultiplicity R)

def signedRadicand {R' : Type*} [Ring R'] (R : ℕ) (negative : Bool) : R' :=
  if negative then -(R : R') else (R : R')

private noncomputable def parityEight : MulChar (Res 8) ℂ :=
  MulChar.ofUnitHom <| angularParityChar.toUnitHom.comp
    (Units.map (restrict (by decide : 2 ∣ 8)).toMonoidHom)

private theorem parityEight_eval (z : GaussianInt) (hz : IsUnit (reduce 8 z)) :
    parityEight (reduce 8 z) = angularParityChar (reduce 2 z) := by
  rw [← hz.unit_spec]
  change MulChar.ofUnitHom _ _ = _
  rw [MulChar.ofUnitHom_coe]
  simp only [MonoidHom.comp_apply,MulChar.coe_toUnitHom,Units.coe_map]
  change angularParityChar (restrict (by decide : 2 ∣ 8) (hz.unit : Res 8)) = _
  rw [hz.unit_spec,restrict_reduce]

def imaginary : GaussianInt := ⟨0,1⟩

theorem imaginary_sq : imaginary^2 = -1 := by decide

theorem imaginary_isUnit : IsUnit imaginary :=
  IsUnit.of_mul_eq_one (-imaginary) (by rw [mul_neg,← pow_two,imaginary_sq,neg_neg])

private theorem unit_reduce_imaginary (m : ℕ) : IsUnit (reduce m imaginary) :=
  imaginary_isUnit.map (reduce m).toMonoidHom

private theorem unit_reduce_neg_one (m : ℕ) : IsUnit (reduce m (-1)) :=
  isUnit_neg_one.map (reduce m).toMonoidHom

private theorem parityEight_imaginary : parityEight (reduce 8 imaginary) = -1 := by
  rw [parityEight_eval imaginary (unit_reduce_imaginary 8)]
  exact angularParityChar_imaginary

private theorem parityEight_witness : parityEight (reduce 8 (⟨1,2⟩ : GaussianInt)) = 1 := by
  have hu : IsUnit (reduce 8 (⟨1,2⟩ : GaussianInt)) :=
    unit_reduce_of_norm_coprime _ (p := 5) (by decide) (by decide)
  rw [parityEight_eval _ hu]
  exact angularParityChar_one_of_odd_real_even_imag (⟨1,2⟩ : GaussianInt) (by decide) (by decide)

private theorem parityEight_neg_one : parityEight (reduce 8 (-1)) = 1 := by
  rw [parityEight_eval _ (unit_reduce_neg_one 8)]
  exact angularParityChar_one_of_odd_real_even_imag (-1) (by decide) (by decide)

private noncomputable def evenLocal (e b : ℕ) : MulChar (Res 8) ℂ :=
  twoPeriodicCharacter^e * parityEight^b

private theorem evenLocal_eval (e b : ℕ) (x : Res 8) (hx : IsUnit x) :
    evenLocal e b x = (twoPeriodicCharacter x)^e * (parityEight x)^b := by
  have h1 := twoPeriodicCharacter.pow_apply_coe e hx.unit
  have h2 := parityEight.pow_apply_coe b hx.unit
  rw [hx.unit_spec] at h1 h2
  rw [evenLocal, MulChar.mul_apply, h1, h2]

private theorem evenLocal_dvd_of_principal {e b : ℕ} (h : evenLocal e b = 1) : 4 ∣ e := by
  let z : GaussianInt := ⟨1,2⟩
  have hz : IsUnit (reduce 8 z) := unit_reduce_of_norm_coprime _ (p := 5) (by decide) (by decide)
  have he := evenLocal_eval e b (reduce 8 z) hz
  rw [h,MulChar.one_apply hz,parityEight_witness,one_pow,mul_one] at he
  change 1 = (twoPeriodicCharacter (⟨1,2⟩ : Res 8))^e at he
  rw [twoPeriodicCharacter_witness] at he
  exact Complex.isPrimitiveRoot_I.dvd_of_pow_eq_one e he.symm

private theorem inertMultiplicity_dvd {R : ℕ} (h : ∀ q ∈ oddFactors R, 4 ∣ R.factorization q) :
    4 ∣ inertMultiplicity R := by
  apply Finset.dvd_sum
  intro q hq
  split <;> simp [h q hq]

private theorem no_principal_local_factors {R : ℕ} (hR : R ≠ 0) (neg : Bool) (b : ℕ)
    (h : ¬ ∃ w : GaussianInt, (w : ℂ)^4 = signedRadicand R neg) :
    ¬ (evenLocal (signedTwoExponent R neg) b = 1 ∧
      ∀ q ∈ oddFactors R, (oddLocal R q)^R.factorization q = 1) := by
  rintro ⟨hTwo,hOdd⟩
  have hOdd' : ∀ q ∈ oddFactors R, 4 ∣ R.factorization q := by
    intro q hq
    rw [← (oddLocal_spec hq).1]
    exact orderOf_dvd_of_pow_eq_one (hOdd q hq)
  have he := evenLocal_dvd_of_principal hTwo
  unfold signedTwoExponent at he
  have hMinus : 4 ∣ 2*inertMultiplicity R := dvd_mul_of_dvd_right (inertMultiplicity_dvd hOdd') _
  have he' : 4 ∣ R.factorization 2+2*(if neg then 1 else 0) := by
    apply (Nat.dvd_add_iff_left hMinus).mpr
    simpa only [mul_add, ← add_assoc] using he
  exact h (gaussian_fourth_of_local_orders hR neg hOdd' he')

end Erdos940SplitProof

namespace Erdos940SplitProof

open Finset Complex Erdos940SplitProofGaussianCRT Erdos940SplitProofGaussian Erdos940SplitProofReciprocity

private theorem signed_scalar_eval {R p : ℕ} (hR : R ≠ 0) [Fact p.Prime]
    (hp1 : p%4=1) (hpR : ¬ p ∣ R) (negative : Bool)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 4)
    (j : GaussianInt) (hj : (j : ℂ) = jacobiSum χ χ) (hN : j.norm = (p : ℤ)) :
    χ (signedRadicand R negative) =
      (twoPeriodicCharacter (reduce 8 j))^signedTwoExponent R negative *
        ∏ q ∈ oddFactors R, (oddLocal R q (reduce q j))^R.factorization q := by
  let ε : ℂ := χ (-1 : ZMod p)
  have hε : ε^2=1 := by rw [←map_pow, neg_one_sq,map_one]
  have hq (q : ℕ) (hq : q ∈ oddFactors R) :
      (χ (q : ZMod p))^R.factorization q =
        ε^(if q%4=3 then R.factorization q else 0) *
          (oddLocal R q (reduce q j))^R.factorization q := by
    have hpq : p≠q := fun h => hpR (h ▸ (mem_oddFactors hq).2.2)
    have hLoc := (oddLocal_spec hq).2.2 p hpq χ hχ j hj hN
    by_cases h : q%4=3
    · rw [if_pos h, ← hLoc, if_pos h, ← neg_one_mul, map_mul]
      change (χ (q : ZMod p))^R.factorization q =
        ε^R.factorization q * (ε*χ (q : ZMod p))^R.factorization q
      rw [← mul_pow, ← mul_assoc, ← pow_two, hε,one_mul]
    · rw [if_neg h, pow_zero, one_mul, ← hLoc, if_neg h]
  have hFact : χ (R : ZMod p) =
      (χ (2 : ZMod p))^R.factorization 2 * ∏ q ∈ oddFactors R, (χ (q : ZMod p))^R.factorization q := by
    have h := congrArg (fun n : ℕ => χ (n : ZMod p)) (radicand_factorization hR)
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,map_prod,map_mul,map_pow,Nat.cast_ofNat] using h
  have hSign : χ (signedRadicand R negative) =
      ε^(if negative then 1 else 0)*χ (R : ZMod p) := by
    cases negative
    · simp [signedRadicand]
    · rw [signedRadicand, if_pos rfl, ← neg_one_mul,map_mul]
      simp [ε]
  have hProd :
      (∏ q ∈ oddFactors R, (χ (q : ZMod p))^R.factorization q) =
        ε^inertMultiplicity R * ∏ q ∈ oddFactors R, (oddLocal R q (reduce q j))^R.factorization q := by
    rw [inertMultiplicity, ← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl hq
  have hTwo : χ (2 : ZMod p) = twoPeriodicCharacter (reduce 8 j) :=
    quartic_at_two_periodic hp1 hχ j hj hN
  have hNeg : ε = (twoPeriodicCharacter (reduce 8 j))^2 :=
    quartic_at_neg_one_periodic hp1 hχ j hj hN
  rw [hSign,hFact,hProd,hTwo,hNeg, signedTwoExponent, mul_add, pow_add,pow_add,pow_mul,pow_mul]
  ac_rfl

private noncomputable def oddImagValue (R : ℕ) : ℂ :=
  ∏ q ∈ oddFactors R, (oddLocal R q (reduce q imaginary))^R.factorization q

private theorem oddImagValue_sq (R : ℕ) : (oddImagValue R)^2 = 1 := by
  unfold oddImagValue
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro q hq
  have hI : (oddLocal R q (reduce q imaginary))^2=1 := by
    rw [←map_pow, ← (reduce q).map_pow, imaginary_sq, map_neg,map_one,(oddLocal_spec hq).2.1]
  rw [← pow_mul,mul_comm, pow_mul, hI,one_pow]

private noncomputable def parityTwist (R : ℕ) (angular : Bool) : ℕ :=
  if oddImagValue R = (if angular then (-1 : ℂ) else 1) then 0 else 1

private theorem parityTwist_eval (R : ℕ) (angular : Bool) :
    (-1 : ℂ)^parityTwist R angular*oddImagValue R = if angular then -1 else 1 := by
  have h := oddImagValue_sq R
  have hval : oddImagValue R = 1 ∨ oddImagValue R = -1 := by
    exact sq_eq_one_iff.mp h
  rcases hval with h | h <;> cases angular <;> norm_num [parityTwist,h]

set_option maxHeartbeats 1000000 in
/-- A signed rational radicand gives one periodic Gaussian character.
Its values at the Gaussian units are chosen for the prescribed angular
weight without changing any Jacobi-sum evaluation. -/
theorem exists_radicand_gaussian_character {R : ℕ} (hR : 0 < R) (negative angular : Bool) :
    ∃ θ : MulChar (Res (radicandPeriod R)) ℂ,
      (θ (reduce (radicandPeriod R) (-1)) = 1) ∧
      (θ (reduce (radicandPeriod R) imaginary) = if angular then -1 else 1) ∧
      ((¬ ∃ w : GaussianInt, (w : ℂ)^4 = signedRadicand R negative) → θ≠1) ∧
      ∀ (p : ℕ) [Fact p.Prime], p%4=1 → ¬p ∣ R →
        ∀ (χ : MulChar (ZMod p) ℂ), orderOf χ=4 →
        ∀ j : GaussianInt, (j : ℂ)=jacobiSum χ χ → j.norm=(p : ℤ) →
          θ (reduce (radicandPeriod R) j) = χ (signedRadicand R negative) := by
  let e := signedTwoExponent R negative
  let b := parityTwist R angular
  let A := evenLocal e b
  let C (q : ℕ) := (oddLocal R q)^R.factorization q
  obtain ⟨θ,hθp,hθe⟩ := exists_product_character (oddFactors R) id
    (fun _ hi _ hj hne => oddFactors_coprime hi hj hne) 8 (fun _ h => oddFactors_coprime_eight h)
    A C
  change MulChar (Res (radicandPeriod R)) ℂ at θ
  have hOnUnits (z : GaussianInt) (hz : IsUnit (reduce (radicandPeriod R) z)) :
      θ (reduce (radicandPeriod R) z) =
        (twoPeriodicCharacter (reduce 8 z))^e*(parityEight (reduce 8 z))^b *
          ∏ q ∈ oddFactors R, (oddLocal R q (reduce q z))^R.factorization q := by
    have hdiv₈ : 8 ∣ radicandPeriod R := dvd_mul_left 8 (∏ q ∈ oddFactors R,q)
    have hz₈' : IsUnit (restrict hdiv₈ (reduce (radicandPeriod R) z)) :=
      hz.map (restrict hdiv₈).toMonoidHom
    have hz₈ : IsUnit (reduce 8 z) := by rwa [restrict_reduce hdiv₈ z] at hz₈'
    have hz' := hθe z hz
    change θ (reduce (radicandPeriod R) z) = A (reduce 8 z) *
      ∏ q ∈ oddFactors R, C q (reduce q z) at hz'
    rw [hz',evenLocal_eval e b _ hz₈]
    congr 1
    apply Finset.prod_congr rfl
    intro q hq
    have hqd : q ∣ radicandPeriod R :=
      dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun q : ℕ => q) hq) 8
    have hqUnit' : IsUnit (restrict hqd (reduce (radicandPeriod R) z)) :=
      hz.map (restrict hqd).toMonoidHom
    have hqUnit : IsUnit (reduce q z) := by simpa only [restrict_reduce] using hqUnit'
    have hp := (oddLocal R q).pow_apply_coe (R.factorization q) hqUnit.unit
    rwa [hqUnit.unit_spec] at hp
  refine ⟨θ,?_,?_,fun h h₁ => no_principal_local_factors hR.ne' negative b h (hθp.mp h₁),?_⟩
  · rw [hOnUnits _ (unit_reduce_neg_one _),parityEight_neg_one,one_pow,mul_one,
      map_neg,map_one,twoPeriodicCharacter_neg_one,one_pow,one_mul]
    apply Finset.prod_eq_one
    intro q hq
    rw [map_neg,map_one,(oddLocal_spec hq).2.1,one_pow]
  · rw [hOnUnits _ (unit_reduce_imaginary _),parityEight_imaginary]
    have hTwo : twoPeriodicCharacter (reduce 8 imaginary)=1 := twoPeriodicCharacter_imaginary
    rw [hTwo,one_pow,one_mul]
    exact parityTwist_eval R angular
  · intro p hp hp1 hpR χ hχ j hj hN
    have hp2 : p≠2 := by omega
    have hz := unit_reduce_of_norm_coprime j hN (radicandPeriod_coprime_prime hp.out hp2 hpR)
    have hz₈ := unit_reduce_of_norm_coprime j hN (((Nat.coprime_primes hp.out Nat.prime_two).mpr hp2).pow_right 3)
    obtain ⟨hre,him⟩ := quarticJacobi_odd_real_even_imag hp2 hχ j hj
    have hParity : parityEight (reduce 8 j)=1 := by
      rw [parityEight_eval j hz₈]
      exact angularParityChar_one_of_odd_real_even_imag j hre him
    rw [hOnUnits _ hz,hParity,one_pow,mul_one,signed_scalar_eval hR.ne' hp1 hpR negative hχ j hj hN]

end Erdos940SplitProof

namespace Erdos940SplitProof

open Finset Complex Erdos940SplitProofGaussianCRT Erdos940SplitProofGaussian
open scoped ComplexConjugate

instance fact_prime_subtype (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

noncomputable def optionalAngle (angular : Bool) (z : GaussianInt) : ℂ :=
  if angular then (z : ℂ)/conj (z : ℂ) else 1

private theorem weighted_eval {m : ℕ} (θ : MulChar (Res m) ℂ) (angular : Bool) (z : GaussianInt) :
    weightedGaussianCharacter θ angular z = optionalAngle angular z * θ (reduce m z) := by
  cases angular <;> rfl

private theorem weighted_unit_values {m : ℕ} (θ : MulChar (Res m) ℂ) (angular : Bool)
    (hNeg : θ (reduce m (-1))=1)
    (hImag : θ (reduce m imaginary) = if angular then -1 else 1)
    (u : GaussianIntˣ) : weightedGaussianCharacter θ angular u = 1 := by
  let f := weightedGaussianCharacter θ angular
  have hNeg' : f (-1)=1 := by
    rw [weighted_eval θ angular (-1),hNeg,mul_one]
    cases angular <;> simp [optionalAngle, GaussianInt.toComplex_neg, GaussianInt.toComplex_one]
  have hImag' : f imaginary=1 := by
    rw [weighted_eval θ angular imaginary,hImag]
    have hI : (imaginary : ℂ)=I := by simp [imaginary, GaussianInt.toComplex_def]
    have hDiv : I/(-I)=-1 := by
      rw [div_neg,div_self I_ne_zero]
    cases angular <;> simp [optionalAngle,hI,conj_I,hDiv]
  have hNorm : gaussianNorm (u : GaussianInt)=1 := Zsqrtd.norm_eq_one_iff.mpr u.isUnit
  change f (u : GaussianInt) = 1
  rcases norm_one_classification _ hNorm with h | h | h | h
  · rw [h,map_one]
  · rw [h,hNeg']
  · change (u : GaussianInt)=imaginary at h
    rw [h,hImag']
  · change (u : GaussianInt)= -imaginary at h
    have hMul : (-imaginary : GaussianInt)=(-1 : GaussianInt)*imaginary := (neg_one_mul _).symm
    rw [h,hMul,map_mul,hNeg',hImag',one_mul]

private theorem weighted_zero_at_period_prime {R p : ℕ} (hR : R ≠ 0) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpR : p ∣ R)
    (θ : MulChar (Res (radicandPeriod R)) ℂ) (angular : Bool)
    (j : GaussianInt) (hN : j.norm=(p : ℤ)) :
    weightedGaussianCharacter θ angular j=0 := by
  have hs : p ∈ oddFactors R :=
    Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp,hpR,hR⟩⟩
  have hd : p ∣ radicandPeriod R :=
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun q : ℕ => q) hs) 8
  have hn : ¬ IsUnit (reduce (radicandPeriod R) j) := by
    intro h
    have hj : IsUnit (restrict hd (reduce (radicandPeriod R) j)) :=
      h.map (restrict hd).toMonoidHom
    rw [restrict_reduce] at hj
    have h := hj.map QuadraticAlgebra.norm
    change IsUnit (reduce p j).norm at h
    rw [norm_reduce,hN,Int.cast_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl p)] at h
    haveI : Fact p.Prime := ⟨hp⟩
    exact not_isUnit_zero h
  rw [weighted_eval,θ.map_nonunit hn,mul_zero]

theorem jacobi_star {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ} {j : GaussianInt}
    (hj : (j : ℂ) = jacobiSum χ χ) :
    ((star j : GaussianInt) : ℂ) = jacobiSum (star χ) (star χ) := by
  rw [GaussianInt.toComplex_star,hj]
  exact (jacobiSum_ringHomComp χ χ (starRingEnd ℂ)).symm

noncomputable def signedRadicandPrimeWeight
    (χ : (p : Nat.Primes) → MulChar (ZMod p.val) ℂ) (J : Nat.Primes → GaussianInt)
    (R : ℕ) (negative angular : Bool) (p : ℕ) : ℝ :=
  if hp : p.Prime then
    if p%4=1 ∧ ¬p ∣ R then
      (optionalAngle angular (J ⟨p,hp⟩)*χ ⟨p,hp⟩ (signedRadicand R negative)).re
    else 0
  else 0

/-- A pointwise radicand character gives an unsmoothed signed sum, with a
constant uniform in the cutoff, all radicands of at most cubic growth,
and the choice of quartic orientations. -/
theorem signed_radicand_harmonic_upper (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, ∀ B D R : ℕ, 0 < R → R ≤ D^3 →
      ∀ (negative angular : Bool),
        (angular=false → ¬ ∃ w : GaussianInt, (w : ℂ)^4 = signedRadicand R negative) →
      ∀ (χ : (p : Nat.Primes) → MulChar (ZMod p.val) ℂ) (J : Nat.Primes → GaussianInt),
      (∀ p : Nat.Primes, p.val%4=1 →
        orderOf (χ p)=4 ∧ (J p : ℂ)=jacobiSum (χ p) (χ p) ∧ (J p).norm=(p.val : ℤ) ∧
        Prime (J p) ∧ Prime (star (J p))) →
      (∑ p ∈ Erdos940SplitProofPrimeHarmonic.primesThrough B,
        signedRadicandPrimeWeight χ J R negative angular p/(p : ℝ)) ≤
          C+η*Real.log D := by
  let E : ℝ := 2*(∑' p : Nat.Primes, (p.val : ℝ)^(-(2 : ℝ))) + 4 +
    2*(∑' k : ℕ, 4*Real.exp (-(k : ℝ)))
  obtain ⟨C,hC⟩ := log_period_subpower 8 (2*η) (by norm_num) (by positivity) 3
  refine ⟨(C+E)/2,?_⟩
  intro B D R hR hRD negative angular hNon χ J hJ
  obtain ⟨θ,hNeg,hImag,hPrincipal,hEval⟩ := exists_radicand_gaussian_character hR negative angular
  have hD : 0 < D := by
    by_contra h
    have h0 : D=0 := by omega
    subst D
    simp at hRD
    omega
  let m := radicandPeriod R
  have hm : 0 < m := radicandPeriod_pos R
  letI : NeZero m := ⟨hm.ne'⟩
  letI (n : ℕ) : Fintype (AssociateNormFiber n) := @Fintype.ofFinite _ (associateNormFiber_finite n)
  have hχ : angular=false → θ≠1 := fun ha => hPrincipal (hNon ha)
  have hCap : (m : ℝ) ≤ 8*(D : ℝ)^3 := by
    have h : m ≤ 8*D^3 := (radicandPeriod_le hR).trans (Nat.mul_le_mul_left 8 hRD)
    exact_mod_cast h
  have hA := gaussian_split_prime_harmonic_upper (m := m) (even_radicandPeriod R)
    θ angular hχ (weighted_unit_values θ angular hNeg hImag) J (fun p hp => by
      obtain ⟨_,_,hn,hP,hP'⟩ := hJ p hp
      exact ⟨hP,hP',by rw [gaussianNorm,hn,Int.natAbs_natCast]⟩) B
  have hSum :
      (∑ p ∈ Erdos940SplitProofGaussianPrimeHarmonic.primesThrough B,
        splitGaussianWeight θ angular J p/(p : ℝ)) =
        2*(∑ p ∈ Erdos940SplitProofPrimeHarmonic.primesThrough B,
          signedRadicandPrimeWeight χ J R negative angular p/(p : ℝ)) := by
    have hSets : Erdos940SplitProofGaussianPrimeHarmonic.primesThrough B =
        Erdos940SplitProofPrimeHarmonic.primesThrough B := by
      ext p
      simp only [Erdos940SplitProofGaussianPrimeHarmonic.mem_primesThrough,
        Erdos940SplitProofPrimeHarmonic.mem_primesThrough]
    rw [hSets, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hpMem
    have hp : p.Prime := (Erdos940SplitProofPrimeHarmonic.mem_primesThrough.mp hpMem).1
    letI : Fact p.Prime := ⟨hp⟩
    unfold splitGaussianWeight signedRadicandPrimeWeight
    rw [dif_pos hp,dif_pos hp]
    by_cases hp1 : p%4=1
    · rw [if_pos hp1]
      obtain ⟨hOrder,hJχ,hN,_,_⟩ := hJ ⟨p,hp⟩ hp1
      have hNS : (star (J ⟨p,hp⟩)).norm=(p : ℤ) := by simpa only [Zsqrtd.norm_conj] using hN
      by_cases hpR : p ∣ R
      · rw [if_neg (fun h => h.2 hpR),
          weighted_zero_at_period_prime hR.ne' hp (by omega) hpR θ angular _ hN,
          weighted_zero_at_period_prime hR.ne' hp (by omega) hpR θ angular _ hNS]
        simp
      · rw [if_pos ⟨hp1,hpR⟩]
        have hEval1 := hEval p hp1 hpR _ hOrder _ hJχ hN
        have hOrder' : orderOf (star (χ ⟨p,hp⟩))=4 := by rw [MulChar.star_eq_inv,orderOf_inv,hOrder]
        have hEval2 := hEval p hp1 hpR _ hOrder' _ (jacobi_star hJχ) hNS
        have hConj : optionalAngle angular (star (J ⟨p,hp⟩)) =
            conj (optionalAngle angular (J ⟨p,hp⟩)) := by
          cases angular <;> simp [optionalAngle, GaussianInt.toComplex_star, map_div₀]
        rw [weighted_eval,weighted_eval,hEval1,hEval2,hConj,MulChar.star_apply]
        let a := optionalAngle angular (J ⟨p,hp⟩)
        let b := χ ⟨p,hp⟩ (signedRadicand R negative)
        change ((a*b).re+(conj a*conj b).re)/(p : ℝ) = 2*((a*b).re/(p : ℝ))
        rw [← (starRingEnd ℂ).map_mul, Complex.conj_re]
        ring
    · rw [if_neg hp1,if_neg (fun h => hp1 h.1)]
      simp
  rw [hSum] at hA
  have hLog := hC m D hm hD hCap
  dsimp only [E]
  linarith

end Erdos940SplitProof

namespace Erdos940SplitProof

open Finset Complex Erdos940SplitProofPrimeHarmonic
open scoped ComplexConjugate

private theorem split_data (p : Nat.Primes) :
    ∃ (χ : MulChar (ZMod p.val) ℂ) (j : GaussianInt), p.val%4=1 →
      orderOf χ=4 ∧ (j : ℂ)=jacobiSum χ χ ∧ j.norm=(p.val : ℤ) ∧
        Prime j ∧ Prime (star j) := by
  by_cases h : p.val%4=1
  · have hD : 4 ∣ Fintype.card (ZMod p.val) - 1 := by rw [ZMod.card]; omega
    obtain ⟨χ,hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p.val) hD Complex.isPrimitiveRoot_I
    obtain ⟨j,hP,hN,hj,_⟩ := quarticJacobi_gaussian_prime_phase hχ (ZMod.isPrimitive_stdAddChar p.val)
    exact ⟨χ,j,fun _ => ⟨hχ,hj,hN,hP,
      prime_of_prime_gaussian_norm p.property (by simpa only [Zsqrtd.norm_conj] using hN)⟩⟩
  · exact ⟨1,0,fun h' => (h h').elim⟩

private noncomputable def splitChar (p : Nat.Primes) : MulChar (ZMod p.val) ℂ :=
  (split_data p).choose

private noncomputable def splitJacobi (p : Nat.Primes) : GaussianInt :=
  (split_data p).choose_spec.choose

private theorem split_choice (p : Nat.Primes) (hp : p.val%4=1) :
    orderOf (splitChar p)=4 ∧ (splitJacobi p : ℂ)=jacobiSum (splitChar p) (splitChar p) ∧
      (splitJacobi p).norm=(p.val : ℤ) ∧ Prime (splitJacobi p) ∧ Prime (star (splitJacobi p)) :=
  (split_data p).choose_spec.choose_spec hp

private def patternSign (k : Pattern) : Bool :=
  decide (shape k = (1,2,1))

private def patternAngular (k : Pattern) : Bool :=
  decide (shape k = (4,0,0) ∨ shape k = (0,0,4))

private def patternRadicand (a : Fin 4 → ℕ) (k : Pattern) : ℕ :=
  if shape k = (0,0,4) then (∏ i, a i)^3 else coefficientRadicand a k

private noncomputable def patternChar (k : Pattern) (p : Nat.Primes) : MulChar (ZMod p.val) ℂ :=
  if shape k = (0,0,4) then star (splitChar p) else splitChar p

private noncomputable def patternJacobi (k : Pattern) (p : Nat.Primes) : GaussianInt :=
  if shape k = (0,0,4) then star (splitJacobi p) else splitJacobi p

private theorem pattern_choice (k : Pattern) (p : Nat.Primes) (hp : p.val%4=1) :
    orderOf (patternChar k p)=4 ∧
      (patternJacobi k p : ℂ)=jacobiSum (patternChar k p) (patternChar k p) ∧
      (patternJacobi k p).norm=(p.val : ℤ) ∧ Prime (patternJacobi k p) ∧ Prime (star (patternJacobi k p)) := by
  obtain ⟨hOrd,hj,hN,hP,hP'⟩ := split_choice p hp
  by_cases h : shape k = (0,0,4)
  · simp only [patternChar,patternJacobi,if_pos h]
    exact ⟨by rw [MulChar.star_eq_inv,orderOf_inv,hOrd],jacobi_star hj,
      by simpa only [Zsqrtd.norm_conj] using hN,hP',by simpa using hP⟩
  · simpa only [patternChar,patternJacobi,if_neg h] using split_choice p hp

private theorem pattern_shapes {k : Pattern} (hk : k ∈ tracePatterns.erase quadraticPattern) :
    shape k = (2,0,2) ∨ shape k = (1,2,1) ∨ shape k = (4,0,0) ∨ shape k = (0,0,4) := by
  have hQ : ∀ k : Pattern, shape k = (0,4,0) → k = quadraticPattern := by decide
  obtain ⟨hne,hk⟩ := Finset.mem_erase.mp hk
  exact ((trace_shape_cases k).mp hk).resolve_left (fun h => hne (hQ k h))

private theorem patternRadicand_bounds (a : Fin 4 → ℕ) (ha : ∀ i, 0 < a i) (k : Pattern) :
    0 < patternRadicand a k ∧ patternRadicand a k ≤ (∏ i, a i)^3 := by
  unfold patternRadicand
  split
  · exact ⟨pow_pos (Finset.prod_pos (fun i _ => ha i)) _,le_rfl⟩
  · exact coefficientRadicand_bounds a ha k

private theorem patternRadicand_prime_dvd {p : ℕ} (hp : p.Prime)
    (a : Fin 4 → ℕ) (k : Pattern) :
    p ∣ patternRadicand a k ↔ p ∣ ∏ i, a i := by
  unfold patternRadicand
  split
  · exact ⟨hp.dvd_of_dvd_pow, fun h => h.trans (dvd_pow_self _ (by decide))⟩
  · simp only [coefficientRadicand, hp.prime.dvd_finsetProd_iff]
    constructor <;> rintro ⟨i,hi,hdiv⟩
    · exact ⟨i,hi,hp.dvd_of_dvd_pow hdiv⟩
    · have h := (exponent_bounds (k i)).2
      exact ⟨i,hi,hdiv.trans (dvd_pow_self _ (by omega))⟩

private theorem pattern_nonprincipal (a : Fin 4 → ℕ) (ha : ∀ i, 0 < a i)
    (hA : ¬ PrincipalType a) {k : Pattern} (hk : k ∈ tracePatterns.erase quadraticPattern)
    (ha₀ : patternAngular k = false) :
    ¬ ∃ w : GaussianInt, (w : ℂ)^4 = signedRadicand (patternRadicand a k) (patternSign k) := by
  have hshape : ¬ (shape k = (4,0,0) ∨ shape k = (0,0,4)) :=
    fun h => by simp [patternAngular,h] at ha₀
  rcases pattern_shapes hk with h | h | h | h
  · rintro ⟨w,hw⟩
    apply paired_radicand_not_gaussian_fourth a ha hA k h
    refine ⟨(w.re : ℚ),(w.im : ℚ),?_⟩
    simpa [signedRadicand,patternRadicand,patternSign,h, GaussianInt.toComplex_def] using hw
  · rintro ⟨w,hw⟩
    apply mixed_radicand_not_gaussian_fourth a ha hA k h
    refine ⟨(w.re : ℚ),(w.im : ℚ),?_⟩
    simpa [signedRadicand,patternRadicand,patternSign,h, GaussianInt.toComplex_def] using hw
  · exact (hshape (Or.inl h)).elim
  · exact (hshape (Or.inr h)).elim

private theorem jacobi_square_angle {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    {j : GaussianInt} (hj : (j : ℂ)=jacobiSum χ χ) (hN : j.norm=(p : ℤ)) :
    (jacobiSum χ χ)^2/(p : ℂ) = optionalAngle true j := by
  have hEq : (j : ℂ)*conj (j : ℂ) = (p : ℂ) := by
    rw [Complex.mul_conj,← GaussianInt.intCast_complex_norm,hN,Int.cast_natCast]
  have hj0 : (j : ℂ) ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hEq
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast hEq.symm)
  change _ = (j : ℂ)/conj (j : ℂ)
  rw [← hj,← hEq,pow_two,mul_div_mul_left _ _ hj0]

private theorem star_of_order_four {p : ℕ} {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ=4) :
    star χ=χ^3 := by
  rw [MulChar.star_eq_inv]
  apply inv_eq_of_mul_eq_one_left
  rw [← pow_succ, show (3 : ℕ)+1=4 by decide,←hχ,pow_orderOf_eq_one]

private theorem star_at_cube {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχ : orderOf χ=4) (x : ZMod p) (hx : x ≠ 0) : (star χ) (x^3) = χ x := by
  have h4 : (χ x)^4=1 := by
    rw [←χ.pow_apply' (by decide : (4 : ℕ) ≠ 0),← hχ,pow_orderOf_eq_one,MulChar.one_apply hx.isUnit]
  rw [star_of_order_four hχ, map_pow,χ.pow_apply' (by decide : (3 : ℕ) ≠ 0),← pow_mul,
    show (3 : ℕ)*3=4*2+1 by decide,pow_add,pow_mul,h4,one_pow,one_mul,pow_one]

set_option maxHeartbeats 1000000 in
private theorem patternWeight_eq (a : Fin 4 → ℕ) (p : Nat.Primes)
    (hp1 : p.val%4=1) (hpD : ¬p.val ∣ ∏ i, a i) {k : Pattern}
    (hk : k ∈ tracePatterns.erase quadraticPattern) :
    signedRadicandPrimeWeight (patternChar k) (patternJacobi k) (patternRadicand a k)
      (patternSign k) (patternAngular k) p.val =
        (traceTerm (splitChar p) (ZMod.stdAddChar (N := p.val)) (fun i => (a i : ZMod p.val)) k /
          (p.val : ℂ)^2).re := by
  obtain ⟨hOrd,hj,hN,hP,hP'⟩ := split_choice p hp1
  have hR : ¬p.val ∣ patternRadicand a k := fun h => hpD ((patternRadicand_prime_dvd p.property a k).mp h)
  have hK := normalized_traceTerm hOrd (ZMod.stdAddChar (N := p.val)) (fun i => (a i : ZMod p.val)) k
  rw [ZMod.card, ← coefficientRadicand_natCast] at hK
  unfold signedRadicandPrimeWeight
  rw [dif_pos p.property, if_pos ⟨hp1,hR⟩,hK]
  change (optionalAngle (patternAngular k) (patternJacobi k p) *
    patternChar k p (signedRadicand (patternRadicand a k) (patternSign k))).re = _
  apply congrArg Complex.re
  have hψ := ZMod.isPrimitive_stdAddChar p.val
  obtain ⟨hB,hM,hH⟩ := gaussPhase_shapes hOrd hψ k
  rcases pattern_shapes hk with h | h | h | h
  · simp [patternChar,patternJacobi,patternAngular,patternSign,patternRadicand,
      optionalAngle,signedRadicand,h,hB h]
  · simp [patternChar,patternAngular,patternSign,patternRadicand,optionalAngle,signedRadicand,h,hM h]
    rw [← neg_one_mul,map_mul,mul_comm]
  · have hPhase := hH h
    rw [ZMod.card,jacobi_square_angle hj hN] at hPhase
    simp [patternChar,patternJacobi,patternAngular,patternSign,patternRadicand,
      signedRadicand,h,hPhase,mul_comm]
  · have hUnique : ∀ k : Pattern, shape k = (0,0,4) → ∀ i, k i = 2 := by decide
    have hRad : coefficientRadicand a k = ∏ i, a i := by
      unfold coefficientRadicand
      apply Finset.prod_congr rfl
      intro i _
      rw [hUnique k h i]
      exact pow_one (a i)
    have hPhase := gaussPhase_all_threes hOrd hψ k h
    rw [ZMod.card,← star_of_order_four hOrd,
      jacobi_square_angle (jacobi_star hj) (by simpa only [Zsqrtd.norm_conj] using hN)] at hPhase
    have hx : ((∏ i, a i : ℕ) : ZMod p.val) ≠ 0 :=
      fun hz => hpD ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    have he := star_at_cube hOrd _ hx
    have hSign : patternSign k = false := by simp [patternSign,h]
    have hAngle : patternAngular k = true := by simp [patternAngular,h]
    simp only [patternChar,patternJacobi,patternRadicand,h,if_true,hSign,hAngle,
      signedRadicand,Bool.false_eq_true,if_false,hPhase,hRad,Nat.cast_pow,he]
    rw [mul_comm]

end Erdos940SplitProof

namespace Erdos940SplitProof

open Finset Complex Erdos940SplitProofPrimeHarmonic

private def goodSplitSet (B : ℕ) (a : Fin 4 → ℕ) : Finset ℕ :=
  (oddPrimesThrough B).filter (fun p => ¬p ∣ ∏ i, a i ∧ p%4=1)

private theorem goodSplitSet_subset (B : ℕ) (a : Fin 4 → ℕ) :
    goodSplitSet B a ⊆ primesThrough B := by
  intro p hp
  exact (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2

private theorem primePatternWeight_zero_off {B : ℕ} {a : Fin 4 → ℕ} {p : ℕ}
    (hp : p ∈ primesThrough B) (hBad : p ∉ goodSplitSet B a) (k : Pattern) :
    signedRadicandPrimeWeight (patternChar k) (patternJacobi k) (patternRadicand a k)
      (patternSign k) (patternAngular k) p = 0 := by
  have hpP := (mem_primesThrough.mp hp).1
  unfold signedRadicandPrimeWeight
  rw [dif_pos hpP]
  apply if_neg
  rintro ⟨hp1,hR⟩
  have hp2 : p ≠ 2 := by omega
  apply hBad
  refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2,hp⟩,?_,hp1⟩
  exact fun h => hR ((patternRadicand_prime_dvd hpP a k).mpr h)

private theorem goodSplitCorrection_eq_pattern_sums (B : ℕ) (a : Fin 4 → ℕ) :
    goodSplitCorrection B a =
      ∑ k ∈ tracePatterns.erase quadraticPattern,
        ∑ p ∈ primesThrough B,
          signedRadicandPrimeWeight (patternChar k) (patternJacobi k) (patternRadicand a k)
            (patternSign k) (patternAngular k) p/(p : ℝ) := by
  let T := tracePatterns.erase quadraticPattern
  let W (k : Pattern) (p : ℕ) := signedRadicandPrimeWeight
    (patternChar k) (patternJacobi k) (patternRadicand a k) (patternSign k) (patternAngular k) p
  change (∑ p ∈ goodSplitSet B a, (primeTrace a p-quadraticComponent a p)/(p : ℝ)) =
    ∑ k ∈ T, ∑ p ∈ primesThrough B, W k p/(p : ℝ)
  have hSwap : (∑ p ∈ goodSplitSet B a, (primeTrace a p-quadraticComponent a p)/(p : ℝ)) =
      ∑ p ∈ goodSplitSet B a, ∑ k ∈ T, W k p/(p : ℝ) := by
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hpOdd,hpD,hp1⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpP,hp2⟩ := oddPrimesThrough_odd B p hpOdd
    let q : Nat.Primes := ⟨p,hpP⟩
    let : Fact p.Prime := ⟨hpP⟩
    have hOrd := (split_choice q hp1).1
    have hψ := ZMod.isPrimitive_stdAddChar p
    rw [split_correction_eq_other_terms hp2 hOrd hψ a (odd_good_prime_of_not_dvd_product a hpD),
      Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    exact congrArg (fun x : ℝ => x/(p : ℝ)) (patternWeight_eq a q hp1 hpD hk).symm
  rw [hSwap,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_subset (goodSplitSet_subset B a)
  intro p hp hBad
  rw [show W k p=0 from primePatternWeight_zero_off hp hBad k,zero_div]

/-- The signed split-prime correction has the coefficient-uniform
bound required in the quartic reduction. -/
theorem splitCorrectionBound_general :
    ∃ C : ℝ, ∀ B : ℕ, ∀ a : Fin 4 → ℕ, (∀ i, 0 < a i) → ¬PrincipalType a →
      goodSplitCorrection B a ≤ C+(1/200)*Real.log (∏ i, a i : ℕ) := by
  obtain ⟨C,hC⟩ := signed_radicand_harmonic_upper (1/4000) (by norm_num)
  refine ⟨20*C,?_⟩
  intro B a ha hd
  let D := ∏ i, a i
  have hCard : (tracePatterns.erase quadraticPattern).card = 20 := by
    rw [Finset.card_erase_of_mem quadraticPattern_mem,tracePatterns_card]
  rw [goodSplitCorrection_eq_pattern_sums]
  calc
    _ ≤ ∑ k ∈ tracePatterns.erase quadraticPattern,
        (C+(1/4000)*Real.log D) := by
      apply Finset.sum_le_sum
      intro k hk
      exact hC B D (patternRadicand a k)
        (patternRadicand_bounds a ha k).1 (patternRadicand_bounds a ha k).2
        (patternSign k) (patternAngular k) (pattern_nonprincipal a ha hd hk)
        (patternChar k) (patternJacobi k) (pattern_choice k)
    _ = 20*C+(1/200)*Real.log D := by
      rw [Finset.sum_const,hCard,nsmul_eq_mul]
      ring

end Erdos940SplitProof

theorem OMA.solution : OMA.R_Erdos940_erdos_940_variants_large_integers_R1_H2_R1.H2 := by
  obtain ⟨C,hC⟩ := Erdos940SplitProof.splitCorrectionBound_general
  refine ⟨C,?_⟩
  intro B a ha
  dsimp
  intro h
  exact hC B a (fun i => (ha i).1) h
