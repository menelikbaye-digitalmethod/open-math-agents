import OMAStatements.S_oeis_a362722
import Mathlib

namespace DeBruijnTernary
open PowerSeries Finset
open scoped PowerSeries

noncomputable abbrev formalExp (f : ℚ⟦X⟧) : ℚ⟦X⟧ := (exp ℚ).subst f

theorem exp_coeff_sum {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (n : ℕ) :
    coeff n (formalExp f) =
      ∑ k ∈ range (n+1), (1 / (k.factorial : ℚ)) * coeff n (f^k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  simp only [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  apply mem_range.mpr
  by_contra! hn
  have hnk : (n : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show n < k by omega)
  have hd : coeff n (f^k) = 0 := PowerSeries.coeff_of_lt_order _
    (hnk.trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero _ hf))
  exact hk (by simp [hd])

theorem formalExp_constant {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    constantCoeff (formalExp f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, exp_coeff_sum hf]
  simp

theorem formalExp_derivative {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    derivative ℚ (formalExp f) = derivative ℚ f * formalExp f := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hf), derivative_exp, mul_comm]

theorem derivative_equation_unique {a f g : ℚ⟦X⟧}
    (hf : derivative ℚ f = a*f) (hg : derivative ℚ g = a*g)
    (h0 : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have h₁ := congrArg (coeff n) hf
      have h₂ := congrArg (coeff n) hg
      simp only [coeff_derivative, coeff_mul] at h₁ h₂
      have hsum : (∑ ij ∈ antidiagonal n, coeff ij.1 a * coeff ij.2 f) =
          ∑ ij ∈ antidiagonal n, coeff ij.1 a * coeff ij.2 g := by
        apply sum_congr rfl
        intro ij hij
        rw [ih ij.2 (by have := mem_antidiagonal.mp hij; omega)]
      rw [hsum, ← h₂] at h₁
      exact (mul_left_cancel₀ (by positivity : (n+1 : ℚ) ≠ 0) (by
        simpa only [mul_comm] using h₁))

theorem formalExp_add {f g : ℚ⟦X⟧} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) :
    formalExp (f+g) = formalExp f * formalExp g := by
  have hc : constantCoeff (f+g) = 0 := by simp [hf, hg]
  apply derivative_equation_unique (a := derivative ℚ f + derivative ℚ g)
  · simpa only [map_add] using formalExp_derivative hc
  · rw [Derivation.leibniz, formalExp_derivative hf, formalExp_derivative hg]
    ring
  · simp [formalExp_constant hc, formalExp_constant hf, formalExp_constant hg]

theorem formalExp_expand {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) {q : ℕ}
    (hq : q ≠ 0) :
    (formalExp f).expand q hq = formalExp (f.expand q hq) := by
  exact expand_subst q hq (HasSubst.of_constantCoeff_zero' hf) (exp ℚ)

theorem formalExp_C_nat_mul {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (c : ℕ) :
    formalExp (C (c : ℚ) * f) = formalExp f ^ c := by
  induction c with
  | zero =>
    rw [Nat.cast_zero, map_zero, zero_mul, pow_zero]
    exact (subst_zero_eq_C_constantCoeff (f := exp ℚ)).trans (by simp)
  | succ c ih =>
    rw [Nat.cast_succ, map_add, add_mul, map_one, one_mul,
      formalExp_add (by simp [hf]) hf, ih, pow_succ]

end DeBruijnTernary

namespace DeBruijnTernary
open Finset

namespace PrimeUnitFactorials

def unitIndices (p q : ℕ) : Finset ℕ :=
  (range q).filter fun i => ¬p ∣ i

theorem mem_unitIndices {p q i : ℕ} :
    i ∈ unitIndices p q ↔ i < q ∧ ¬p ∣ i := by simp [unitIndices]

def unitBlock (p q k : ℕ) : ℕ := ∏ i ∈ unitIndices p q, (i + k*q)

def unitFactorial (p n : ℕ) : ℕ := ∏ i ∈ unitIndices p n, i

theorem unitFactorial_step {p q : ℕ} (hq : p ∣ q) (k : ℕ) :
    unitFactorial p (q*(k+1)) = unitFactorial p (q*k) * unitBlock p q k := by
  have hsplit : unitIndices p (q*(k+1)) =
      unitIndices p (q*k) ∪ ((Ico (q*k) (q*(k+1))).filter (fun i => ¬p ∣ i)) := by
    ext i
    simp only [mem_unitIndices, mem_filter, mem_union, mem_Ico]
    have hle : q*k ≤ q*(k+1) := by rw [Nat.mul_succ]; omega
    omega
  have hdisj : Disjoint (unitIndices p (q*k))
      ((Ico (q*k) (q*(k+1))).filter (fun i => ¬p ∣ i)) := by
    apply disjoint_left.2
    simp only [mem_unitIndices, mem_filter, mem_Ico]
    omega
  unfold unitFactorial
  rw [hsplit, prod_union hdisj, unitBlock]
  congr 1
  rw [Nat.mul_succ]
  apply prod_nbij (fun i => i - q*k)
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    apply mem_unitIndices.mpr
    refine ⟨by omega, ?_⟩
    intro hd
    have he := Nat.sub_add_cancel hi.1.1
    exact hi.2 (he ▸ Nat.dvd_add hd (hq.mul_right k))
  · intro i hi j hj he
    have hi' := mem_Ico.mp (mem_filter.mp (Finset.mem_coe.mp hi)).1
    have hj' := mem_Ico.mp (mem_filter.mp (Finset.mem_coe.mp hj)).1
    change i - q*k = j - q*k at he
    omega
  · intro i hi
    have hi' := mem_unitIndices.mp (Finset.mem_coe.mp hi)
    refine ⟨i+q*k, ?_, by simp⟩
    simp only [Finset.mem_coe, mem_filter, mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    exact fun hd => hi'.2 ((Nat.dvd_add_iff_left (m := i) (hq.mul_right k)).2 hd)
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    rw [mul_comm k q, Nat.sub_add_cancel hi.1.1]

theorem cast_unitFactorial_multiple {p q : ℕ} (hq : p ∣ q) (k : ℕ) :
    (unitFactorial p (q*k) : ZMod q) = (unitBlock p q 0 : ZMod q)^k := by
  induction k with
  | zero => simp [unitFactorial, unitIndices]
  | succ k ih =>
    rw [unitFactorial_step hq, Nat.cast_mul, ih, pow_succ]
    have hcast (j : ℕ) : (unitBlock p q j : ZMod q) =
        ∏ i ∈ unitIndices p q, (i : ZMod q) := by
      unfold unitBlock
      rw [Nat.cast_prod]
      apply prod_congr rfl
      intro i hi
      simp [Nat.cast_add, Nat.cast_mul]
    rw [hcast k, hcast 0]

theorem unitFactorial_not_dvd {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ¬p ∣ unitFactorial p n := by
  unfold unitFactorial
  intro hd
  obtain ⟨i, hi, hid⟩ := (hp.prime.dvd_finsetProd_iff _).1 hd
  exact (mem_unitIndices.mp hi).2 hid

theorem factorial_block {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (p*(n+1)).factorial = (p*n).factorial * unitBlock p p n * (p*(n+1)) := by
  have hset : unitIndices p p = Ico 1 p := by
    ext i
    rw [mem_unitIndices, mem_Ico]
    constructor
    · rintro ⟨hi, hd⟩
      exact ⟨Nat.pos_of_ne_zero fun hz => hd (hz ▸ dvd_zero _), hi⟩
    · rintro ⟨hi, hil⟩
      exact ⟨hil, fun hd => (Nat.not_le_of_lt hil) (Nat.le_of_dvd hi hd)⟩
  have hprod : unitBlock p p n = ∏ j ∈ Ico (p*n+1) (p*(n+1)), j := by
    unfold unitBlock
    rw [hset, Nat.mul_succ]
    apply prod_nbij (fun j => j+p*n)
    · intro i hi
      have h := mem_Ico.mp hi
      exact mem_Ico.mpr (by omega)
    · intro i _ j _ he
      change i+p*n = j+p*n at he
      omega
    · intro j hj
      have h := mem_Ico.mp hj
      refine ⟨j-p*n, mem_Ico.mpr (by omega), ?_⟩
      change j-p*n+p*n = j
      omega
    · intro i _
      rw [mul_comm p n]
  let b := p*(n+1)
  have hb : b = p*n+p := Nat.mul_succ p n
  have hfirst : 1 ≤ p*n+1 := by omega
  have hsecond : p*n+1 ≤ b := by omega
  rw [hprod, ← prod_Ico_id_eq_factorial (p*n)]
  change b.factorial = (∏ j ∈ Ico 1 (p*n+1), j) * (∏ j ∈ Ico (p*n+1) b, j) * b
  rw [prod_Ico_consecutive _ hfirst hsecond,
    ← prod_Ico_succ_top (f := fun j : ℕ => j) (by omega : 1 ≤ b), prod_Ico_id_eq_factorial]

theorem factorial_factor_units {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (p*n).factorial = p^n * n.factorial * unitFactorial p (p*n) := by
  induction n with
  | zero => simp [unitFactorial, unitIndices]
  | succ n ih =>
    rw [factorial_block hp, ih, pow_succ, unitFactorial_step (dvd_refl p),
      Nat.factorial_succ]
    ring

end PrimeUnitFactorials

end DeBruijnTernary

/-! The formal Dieudonné–Dwork integrality argument at an arbitrary prime. -/

namespace DeBruijnTernary.PrimeLocal

variable {ι : Type*}

open PowerSeries Finset
open scoped PowerSeries Nat
variable {p : ℕ} [Fact p.Prime]

/-- A lower bound on the valuation, allowing zero as well. -/
def valGE (p : ℕ) (k : ℤ) (x : ℚ) : Prop := x = 0 ∨ k ≤ padicValRat p x

theorem valGE_zero (p : ℕ) (k : ℤ) : valGE p k 0 := Or.inl rfl

omit [Fact p.Prime] in
theorem valGE_mono {x : ℚ} {k l : ℤ} (hkl : k ≤ l) (hx : valGE p l x) : valGE p k x :=
  hx.imp_right (hkl.trans ·)

theorem valGE_add {x y : ℚ} {k : ℤ} (hx : valGE p k x) (hy : valGE p k y) :
    valGE p k (x+y) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · exact Or.inr (by simpa using hx)
  by_cases h : x+y = 0
  · exact Or.inl h
  · exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add h))

omit [Fact p.Prime] in
theorem valGE_neg {x : ℚ} {k : ℤ} (hx : valGE p k x) : valGE p k (-x) := by
  rcases hx with rfl | hx
  · simp [valGE]
  · exact Or.inr (by rwa [padicValRat.neg])

theorem valGE_sub {x y : ℚ} {k : ℤ} (hx : valGE p k x) (hy : valGE p k y) :
    valGE p k (x-y) := by
  simpa only [sub_eq_add_neg] using valGE_add hx (valGE_neg hy)

theorem valGE_mul {x y : ℚ} {k l : ℤ} (hx : valGE p k x) (hy : valGE p l y) :
    valGE p (k+l) (x*y) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [valGE]
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [valGE]
  exact Or.inr (by rw [padicValRat.mul hx0 hy0]; exact add_le_add (hx.resolve_left hx0) (hy.resolve_left hy0))

theorem valGE_sum {k : ℤ} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, valGE p k (f i)) :
    valGE p k (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [valGE]
  | cons i s hi ih =>
    rw [sum_cons]
    exact valGE_add (hf i (mem_cons_self _ _))
      (ih (fun j hj => hf j (mem_cons_of_mem hj)))

theorem valGE_prod (s : Finset ι) (f : ι → ℚ) (k : ι → ℤ)
    (hf : ∀ i ∈ s, valGE p (k i) (f i)) :
    valGE p (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [valGE]
  | cons i s hi ih =>
    rw [prod_cons, sum_cons]
    exact valGE_mul (hf i (mem_cons_self _ _))
      (ih (fun j hj => hf j (mem_cons_of_mem hj)))

theorem coeff_mul_valGE {f g : ℚ⟦X⟧} {u v : ℤ} {n : ℕ}
    (hf : ∀ i ≤ n, valGE p u (coeff i f))
    (hg : ∀ i ≤ n, valGE p v (coeff i g)) :
    valGE p (u+v) (coeff n (f*g)) := by
  rw [coeff_mul]
  apply valGE_sum
  intro ij hij
  have h := mem_antidiagonal.mp hij
  exact valGE_mul (hf ij.1 (by omega)) (hg ij.2 (by omega))

theorem coeff_pow_valGE {f : ℚ⟦X⟧} {u : ℤ} {n : ℕ}
    (hf : ∀ i ≤ n, valGE p u (coeff i f)) (k : ℕ) :
    valGE p ((k : ℤ)*u) (coeff n (f^k)) := by
  induction k generalizing n with
  | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul, coeff_one]
      split <;> simp [valGE]
  | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact coeff_mul_valGE (fun i hi => ih (fun j hj => hf j (hj.trans hi))) hf

/-- Exponentiating a series whose coefficients are divisible by three to order
`u ≥ 1` preserves that order after subtracting one. -/
theorem formalExp_sub_one_valGE {f : ℚ⟦X⟧} {u : ℤ}
    (hu : 1 ≤ u) (hf0 : constantCoeff f = 0) (hf : ∀ i, valGE p u (coeff i f))
    (n : ℕ) : valGE p u (coeff n (formalExp f - 1)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [coeff_zero_eq_constantCoeff, formalExp_constant hf0, valGE]
  rw [map_sub, coeff_one, if_neg hn, sub_zero, exp_coeff_sum hf0]
  apply valGE_sum
  intro k hk
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [coeff_one, hn, valGE]
  have hfact : valGE p (-(padicValNat p (k !) : ℤ)) (1 / (k ! : ℚ)) := by
    right
    rw [one_div, padicValRat.inv, padicValRat.of_nat]
  have hbound := valGE_mul hfact (coeff_pow_valGE (n := n) (fun i _ => hf i) k)
  apply valGE_mono _ hbound
  have hval := padicValNat_factorial_lt_of_ne_zero (p := p) hk0
  have hl : (padicValNat p (k !) : ℤ) ≤ (k : ℤ)-1 := by omega
  have hmul : (k : ℤ) - 1 ≤ ((k : ℤ) - 1)*u := by
    simpa using (mul_le_mul_of_nonneg_left hu (show 0 ≤ (k : ℤ)-1 by omega))
  linarith

def primeLocal (p : ℕ) [Fact p.Prime] : Subring ℚ where
  carrier := {q | valGE p 0 q}
  zero_mem' := valGE_zero p 0
  one_mem' := by simp [valGE]
  add_mem' := valGE_add
  neg_mem' := valGE_neg
  mul_mem' := by
    intro x y hx hy
    change valGE p 0 (x*y)
    simpa only [add_zero] using valGE_mul hx hy

theorem local_den {x : ℚ} (hx : valGE p 0 x) : ¬p ∣ x.den := by
  rcases hx with rfl | hx
  · simpa using (Fact.out (p := p.Prime)).not_dvd_one
  intro hd
  have hnum : ¬p ∣ x.num.natAbs := by
    intro hnum
    have hg := Nat.dvd_gcd hnum hd
    rw [x.reduced.gcd_eq_one] at hg
    exact (Fact.out (p := p.Prime)).not_dvd_one hg
  have hv := one_le_padicValNat_of_dvd x.den_ne_zero hd
  rw [padicValRat_def p x, padicValInt, padicValNat.eq_zero_of_not_dvd hnum] at hx
  omega

private def localResidue (x : primeLocal p) : ZMod p := (x.val.num : ZMod p) / (x.val.den : ZMod p)

private theorem localResidue_den (x : primeLocal p) : (x.val.den : ZMod p) ≠ 0 :=
  fun h => local_den x.property ((ZMod.natCast_eq_zero_iff _ _).1 h)

private theorem localResidue_mul (x y : primeLocal p) :
    localResidue (x*y) = localResidue x * localResidue y := by
  have he := congrArg (fun i : ℤ => (i : ZMod p)) (Rat.mul_num_den' x.val y.val)
  push_cast at he
  have h₁ := localResidue_den x
  have h₂ := localResidue_den y
  have h₃ := localResidue_den (x*y)
  change (((x.val*y.val).den : ℕ) : ZMod p) ≠ 0 at h₃
  unfold localResidue
  change (((x.val*y.val).num : ℤ) : ZMod p) / ((x.val*y.val).den : ZMod p) = _
  field_simp
  linear_combination he

private theorem localResidue_add (x y : primeLocal p) :
    localResidue (x+y) = localResidue x + localResidue y := by
  have he := congrArg (fun i : ℤ => (i : ZMod p)) (Rat.add_num_den' x.val y.val)
  push_cast at he
  have h₁ := localResidue_den x
  have h₂ := localResidue_den y
  have h₃ := localResidue_den (x+y)
  change (((x.val+y.val).den : ℕ) : ZMod p) ≠ 0 at h₃
  unfold localResidue
  change (((x.val+y.val).num : ℤ) : ZMod p) / ((x.val+y.val).den : ZMod p) = _
  field_simp
  linear_combination he

def reduction (p : ℕ) [Fact p.Prime] : primeLocal p →+* ZMod p where
  toFun := localResidue
  map_zero' := by
    change (((0 : ℚ).num : ℤ) : ZMod p) / ((0 : ℚ).den : ZMod p) = 0
    simp
  map_one' := by
    change (((1 : ℚ).num : ℤ) : ZMod p) / ((1 : ℚ).den : ZMod p) = 1
    simp
  map_add' := localResidue_add
  map_mul' := localResidue_mul

theorem reduction_of_nat_fraction {a b : ℕ} (hb : ¬p ∣ b) (x : primeLocal p)
    (hx : x.val = (a : ℚ)/(b : ℚ)) :
    reduction p x = (a : ZMod p)/(b : ZMod p) := by
  have hbQ : (b : ℚ) ≠ 0 := by
    exact_mod_cast (show b ≠ 0 from fun e => hb (e ▸ dvd_zero p))
  have hbZ : (b : ZMod p) ≠ 0 :=
    fun h => hb ((ZMod.natCast_eq_zero_iff b p).1 h)
  apply (eq_div_iff hbZ).2
  have hmul : x * (b : primeLocal p) = (a : primeLocal p) := by
    apply Subtype.ext
    change x.val*(b : ℚ) = (a : ℚ)
    rw [hx, div_mul_cancel₀ _ hbQ]
  simpa only [map_mul, map_natCast] using congrArg (reduction p) hmul

theorem valGE_one_of_reduction_zero (x : primeLocal p) (hx : reduction p x = 0) :
    valGE p 1 x.val := by
  rcases eq_or_ne x.val 0 with h0 | h0
  · exact Or.inl h0
  right
  change (x.val.num : ZMod p) / (x.val.den : ZMod p) = 0 at hx
  have hn : (x.val.num : ZMod p) = 0 := (div_eq_zero_iff.mp hx).resolve_right (localResidue_den x)
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hn
  have hna : p ∣ x.val.num.natAbs := by
    have hcast : (p : ℤ) ∣ (x.val.num.natAbs : ℤ) := Int.dvd_natAbs.mpr hd
    exact_mod_cast hcast
  have hnum : x.val.num.natAbs ≠ 0 := by
    intro hz
    exact h0 (Rat.zero_of_num_zero (Int.natAbs_eq_zero.mp hz))
  have hval := one_le_padicValNat_of_dvd hnum hna
  rw [padicValRat_def p x.val, padicValInt, padicValNat.eq_zero_of_not_dvd (local_den x.property)]
  omega

private theorem zmod_pow (x : ZMod p) : x^p = x := ZMod.pow_card x

private theorem pow_congr_expand {f : ℚ⟦X⟧} (hf : ∀ i, valGE p 0 (coeff i f)) (n : ℕ) :
    valGE p 1 (coeff n (f^p - f.expand p (Fact.out (p := p.Prime)).ne_zero)) := by
  let g : (primeLocal p)⟦X⟧ := PowerSeries.mk (fun i => ⟨coeff i f, hf i⟩)
  have hg : g.map (primeLocal p).subtype = f := by
    ext i
    simp [g]
  have h : (g^p - g.expand p (Fact.out (p := p.Prime)).ne_zero).map (reduction p) = 0 := by
    rw [map_sub, map_pow, PowerSeries.map_expand]
    have hF : ((g.map (reduction p)).expand p (Fact.out (p := p.Prime)).ne_zero).map (frobenius (ZMod p) p) =
        (g.map (reduction p))^p := by
      exact MvPowerSeries.map_frobenius_expand p (Fact.out (p := p.Prime)).ne_zero
    have hF' : frobenius (ZMod p) p = RingHom.id (ZMod p) := by
      ext x
      exact zmod_pow x
    rw [hF', PowerSeries.map_id] at hF
    change ((g.map (reduction p)).expand p (Fact.out (p := p.Prime)).ne_zero) = _ at hF
    rw [hF, sub_self]
  have hn := congrArg (coeff n) h
  rw [coeff_map, map_zero] at hn
  have ho := valGE_one_of_reduction_zero _ hn
  have hMap : (g^p - g.expand p (Fact.out (p := p.Prime)).ne_zero).map (primeLocal p).subtype =
      f^p - f.expand p (Fact.out (p := p.Prime)).ne_zero := by
    rw [map_sub, map_pow, PowerSeries.map_expand, hg]
  rw [← hMap, coeff_map]
  exact ho


/-- A coefficient at the first possible degree of the left factor sees
only the constant coefficient of the right factor. -/
private theorem coeff_mul_first {f g : ℚ⟦X⟧} {n : ℕ}
    (hf : ∀ i < n, coeff i f = 0) :
    coeff n (f*g) = coeff n f * constantCoeff g := by
  rw [coeff_mul, ← coeff_zero_eq_constantCoeff]
  apply sum_eq_single (n,0)
  · intro p hp hne
    have h := mem_antidiagonal.mp hp
    have hlt : p.1 < n := by
      by_contra! hle
      apply hne
      apply Prod.ext <;> omega
    simp [hf p.1 hlt]
  · simp


private theorem pow_first_difference {f g : ℚ⟦X⟧} {n : ℕ}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (hfg : ∀ j < n, coeff j f = coeff j g) (k : ℕ) :
    coeff n (f^k-g^k) = ((coeff n f) - (coeff n g))*(k : ℚ) := by
  rw [← (Commute.all f g).mul_geom_sum₂ k, coeff_mul_first (by
    intro j hj
    simp [hfg j hj]), map_sub]
  simp [hf, hg]

/-- The integrality direction of the formal Dieudonné–Dwork criterion
at three, expressed in terms of the multiplicative identity. -/
theorem integral_of_prime_factor {F G : ℚ⟦X⟧}
    (hF : constantCoeff F = 1)
    (hG : ∀ j, valGE p 1 (coeff j (G-1)))
    (he : F^p = F.expand p (Fact.out (p := p.Prime)).ne_zero * G)
    (n : ℕ) : valGE p 0 (coeff n F) := by
  have hp1 := (Fact.out (p := p.Prime)).one_lt
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [coeff_zero_eq_constantCoeff, hF, valGE]
    let f : ℚ⟦X⟧ := PowerSeries.mk (fun j => if j < n then coeff j F else 0)
    have hf : ∀ j, valGE p 0 (coeff j f) := by
      intro j
      by_cases hj : j < n
      · simpa [f, hj] using ih j hj
      · simp [f, hj, valGE]
    have hf0 : constantCoeff f = 1 := by
      simp [f, Nat.pos_of_ne_zero hn, coeff_zero_eq_constantCoeff, hF]
    have hf3 := pow_congr_expand hf n
    have h3eq : valGE p 1 (coeff n (F^p - F.expand p (Fact.out (p := p.Prime)).ne_zero)) := by
      rw [he, ← mul_sub_one]
      simpa only [zero_add] using coeff_mul_valGE (f := F.expand p (Fact.out (p := p.Prime)).ne_zero) (g := G-1) (n := n)
        (fun i hi => (show valGE p 0 (coeff i (F.expand p (Fact.out (p := p.Prime)).ne_zero)) from by
          rw [coeff_expand]
          split
          · exact ih (i/p) (by
              by_cases hi0 : i = 0
              · simpa [hi0] using Nat.pos_of_ne_zero hn
              exact (Nat.div_lt_self (Nat.pos_of_ne_zero hi0) hp1).trans_le hi)
          · exact valGE_zero p _)) (fun j _ => hG j)
    have hE : coeff n (F.expand p (Fact.out (p := p.Prime)).ne_zero) = coeff n (f.expand p (Fact.out (p := p.Prime)).ne_zero) := by
      rw [coeff_expand, coeff_expand]
      split <;> simp [f, Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp1]
    have hdiff := valGE_sub h3eq hf3
    simp only [map_sub, hE, sub_sub_sub_cancel_right] at hdiff
    rw [← map_sub, pow_first_difference (k := p) hF hf0 (by
      intro i hi
      simp [f, hi])] at hdiff
    simp only [f, coeff_mk, lt_irrefl, if_false, sub_zero] at hdiff
    rcases eq_or_ne (coeff n F) 0 with hc | hc
    · simpa [hc] using valGE_zero p 0
    right
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
    have hval := hdiff.resolve_left (mul_ne_zero hc hpQ)
    rw [padicValRat.mul hc hpQ, padicValRat.self hp1] at hval
    omega

end DeBruijnTernary.PrimeLocal

/-! Odd-prime unit-block congruences for the logarithmic inputs. -/

namespace DeBruijnTernary

variable {ι : Type*}

open Finset PrimeUnitFactorials

def blockOrder (p t : ℕ) : ℕ := 3*t+2 + if p = 3 then 0 else 1

private theorem sum_units_inv_sq (p : ℕ) [NeZero p] (hp : p.Prime) (hodd : 3 ≤ p) (t : ℕ) (ht : 0 < t) :
    let R := ZMod (p ^ t)
    (3 : R) * ∑ u : Rˣ, (((u⁻¹ : Rˣ) : R) ^ 2) = 0 := by
  dsimp
  let R := ZMod (p ^ t)
  have htwo : IsUnit (2 : R) := by
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp ht).2 (by
      intro hd
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega)
  let v : Rˣ := htwo.unit
  have hv : (v : R) = 2 := htwo.unit_spec
  let f : Rˣ → R := fun u => ((u : R) ^ 2)
  have hchange : (∑ u : Rˣ, f (v * u)) = ∑ u : Rˣ, f u := by
    exact sum_equiv (Equiv.mulLeft v) (by simp) (fun _ _ => rfl)
  simp only [f, Units.val_mul, hv, mul_pow, ← mul_sum] at hchange
  have h : (3 : R) * ∑ u : Rˣ, f u = 0 := by
    linear_combination hchange
  have hinv : (∑ u : Rˣ, f u⁻¹) = ∑ u : Rˣ, f u := by
    exact sum_equiv (Equiv.inv (Rˣ)) (by simp) (fun _ _ => rfl)
  rw [← hinv] at h
  exact h

private theorem sum_unitIndices_inv_sq (p : ℕ) (hp : p.Prime) (hodd : 3 ≤ p) (t : ℕ) (ht : 0 < t) :
    (3 : ZMod (p ^ t)) * ∑ i ∈ unitIndices p (p ^ t), ((i : ZMod (p ^ t))⁻¹) ^ 2 = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let q := p ^ t
  let R := ZMod q
  let unitAt (u : Rˣ) : ℕ := ((u : R)).val
  have hsum : (∑ u : Rˣ, ((u⁻¹ : Rˣ) : R)^2) =
      ∑ i ∈ unitIndices p q, ((i : R)⁻¹)^2 := by
    apply sum_nbij unitAt
    · intro u _
      apply mem_unitIndices.mpr
      refine ⟨ZMod.val_lt _, ?_⟩
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp ht).1 (by
        rw [ZMod.natCast_zmod_val]
        exact u.isUnit)
    · intro u _ v _ huv
      apply Units.ext
      change unitAt u = unitAt v at huv
      have hcast := congrArg (fun k : ℕ => (k : R)) huv
      change ((↑((u : R)).val : R)) = ((↑((v : R)).val : R)) at hcast
      rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
    · intro i hi
      obtain ⟨hin, hi3⟩ := mem_unitIndices.mp hi
      have hunit : IsUnit (i : R) :=
        (ZMod.isUnit_natCast_iff_not_dvd_pow hp ht).2 hi3
      refine ⟨hunit.unit, mem_univ _, ?_⟩
      simp only [unitAt, hunit.unit_spec, ZMod.val_natCast_of_lt hin]
    · intro u _
      change ((u⁻¹ : Rˣ) : R)^2 = ((↑((u : R)).val : R)⁻¹)^2
      rw [ZMod.natCast_zmod_val, ZMod.inv_coe_unit]
  change (3 : R) * ∑ i ∈ unitIndices p q, ((i : R)⁻¹)^2 = 0
  rw [← hsum]
  exact sum_units_inv_sq p hp hodd t ht

private theorem prod_one_add_of_square_zero {R : Type*} [CommRing R]
    (s : Finset ι) (a : ι → R) (x : R) (hx : x^2 = 0) :
    ∏ i ∈ s, (1 + x * a i) = 1 + x * ∑ i ∈ s, a i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [prod_cons, sum_cons, ih]
    linear_combination (a i * ∑ j ∈ s, a j) * hx


private theorem unitIndices_complement {p q i : ℕ} (hq : p ∣ q) (hi : i ∈ unitIndices p q) :
    q - i ∈ unitIndices p q := by
  rw [mem_unitIndices] at hi ⊢
  have hi0 : i ≠ 0 := fun h => hi.2 (h ▸ dvd_zero _)
  refine ⟨by omega, ?_⟩
  intro hd
  have h := Nat.dvd_sub hq hd
  have he : q - (q - i) = i := by omega
  exact hi.2 (he ▸ h)

private theorem prod_unitIndices_complement {R : Type*} [CommMonoid R]
    {p q : ℕ} (hq : p ∣ q) (f : ℕ → R) :
    ∏ i ∈ unitIndices p q, f (q - i) = ∏ i ∈ unitIndices p q, f i := by
  apply prod_nbij (q - ·)
  · exact fun _ => unitIndices_complement hq
  · intro i hi j hj he
    have hi' := (mem_unitIndices.mp hi).1
    have hj' := (mem_unitIndices.mp hj).1
    change q - i = q - j at he
    omega
  · intro i hi
    exact ⟨q - i, unitIndices_complement hq hi, by
      have := (mem_unitIndices.mp hi).1
      change q - (q - i) = i
      omega⟩
  · intro _ _
    rfl

private theorem not_dvd_unitBlock {p q : ℕ} (hp : p.Prime) (hq : p ∣ q) (k : ℕ) :
    ¬p ∣ unitBlock p q k := by
  unfold unitBlock
  intro hd
  obtain ⟨i, hi, hid⟩ := (hp.prime.dvd_finsetProd_iff _).1 hd
  exact (mem_unitIndices.mp hi).2
    ((Nat.dvd_add_iff_left (m := i) (hq.mul_left k)).2 hid)

private theorem inv_castHom {n m : ℕ} (hm : m ∣ n) {x : ZMod n} (hx : IsUnit x) :
    ZMod.castHom hm (ZMod m) x⁻¹ = (ZMod.castHom hm (ZMod m) x)⁻¹ := by
  obtain ⟨u, rfl⟩ := hx
  let f := ZMod.castHom hm (ZMod m)
  change f ((u : ZMod n)⁻¹) = (f ↑u)⁻¹
  rw [ZMod.inv_coe_unit]
  change ((Units.map f.toMonoidHom u)⁻¹ : (ZMod m)ˣ).val =
    ((Units.map f.toMonoidHom u).val)⁻¹
  rw [ZMod.inv_coe_unit]

private theorem mul_shift_block_squares (p : ℕ) (hp : p.Prime) (hodd : 3 ≤ p) (t k : ℕ) :
    let q := p ^ (t + 1)
    let R := ZMod (p ^ blockOrder p t)
    (unitBlock p q k : R)^2 = (unitBlock p q 0 : R)^2 := by
  dsimp
  let q := p ^ (t + 1)
  let m := p ^ blockOrder p t
  let R := ZMod m
  let Q := ZMod q
  have qprime : p ∣ q := by simp [q, pow_succ]
  have hqm : q ∣ m := pow_dvd_pow p (by dsimp [blockOrder]; split <;> omega)
  let reduce : R →+* Q := ZMod.castHom hqm Q
  let a : ℕ → R := fun i => (i : R) * ((q - i : ℕ) : R)
  let S : R := ∑ i ∈ unitIndices p q, (a i)⁻¹
  have ha : ∀ i ∈ unitIndices p q, IsUnit (a i) := by
    intro i hi
    have hn := (mem_unitIndices.mp hi).2
    have hn' := (mem_unitIndices.mp (unitIndices_complement qprime hi)).2
    exact ((ZMod.isUnit_natCast_iff_not_dvd_pow hp (by dsimp [blockOrder]; split <;> omega)).2 hn).mul
      ((ZMod.isUnit_natCast_iff_not_dvd_pow hp (by dsimp [blockOrder]; split <;> omega)).2 hn')
  have hreduce : reduce S = -∑ i ∈ unitIndices p q, ((i : Q)⁻¹)^2 := by
    rw [show S = ∑ i ∈ unitIndices p q, (a i)⁻¹ from rfl, map_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have hiq := (mem_unitIndices.mp hi).1
    have hcomp : ((q - i : ℕ) : Q) = -(i : Q) := by
      rw [Nat.cast_sub hiq.le, ZMod.natCast_self, zero_sub]
    have himul : (i : Q) * (i : Q)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_natCast_iff_not_dvd_pow
        hp (Nat.succ_pos _)).2 (mem_unitIndices.mp hi).2)
    change ZMod.castHom hqm Q (a i)⁻¹ = _
    rw [inv_castHom hqm (ha i hi)]
    unfold a
    rw [map_mul, map_natCast, map_natCast, hcomp]
    apply (ZMod.inv_eq_of_mul_eq_one q _ _)
    calc
      _ = ((i : Q) * (i : Q)⁻¹)^2 := by ring
      _ = 1 := by rw [himul, one_pow]
  have hredThree : (3 : Q) * reduce S = 0 := by
    rw [hreduce, mul_neg, sum_unitIndices_inv_sq p hp hodd t.succ (Nat.succ_pos _), neg_zero]
  have : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hv : ((S.val : ℕ) : R) = S := ZMod.natCast_zmod_val S
  have hdiv : q ∣ 3 * S.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have hr : reduce S = (S.val : Q) := by
      calc
        reduce S = reduce (S.val : R) := congrArg reduce hv.symm
        _ = _ := map_natCast reduce _
    rwa [← hr]
  let u := if p = 3 then t else t+1
  have hvsub : p^u ∣ S.val := by
    by_cases hp3 : p = 3
    · have hs : p * p ^ t ∣ p * S.val := by
        simpa only [q, pow_succ', hp3] using hdiv
      simpa [u, hp3] using Nat.dvd_of_mul_dvd_mul_left hp.pos hs
    · have hp3cop : (p^ (t+1)).Coprime 3 := by
        apply Nat.Coprime.pow_left
        apply hp.coprime_iff_not_dvd.2
        intro hd
        have hle := Nat.le_of_dvd (by decide : 0 < 3) hd
        omega
      simpa [u, hp3, q] using hp3cop.dvd_of_dvd_mul_left hdiv
  have hsqS : (q : R)^2 * S = 0 := by
    rw [← hv, ← Nat.cast_pow, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_zero_iff _ _).2
    have hm : m = q^2 * p^u := by
      dsimp [m, q, u, blockOrder]
      rw [← pow_mul, ← pow_add]
      congr 1
      split <;> omega
    obtain ⟨v, he⟩ := hvsub
    refine ⟨v, ?_⟩
    calc
      q ^ 2 * S.val = q ^ 2 * (p ^ u * v) := congrArg (fun z => q^2 * z) he
      _ = (q ^ 2 * p ^ u) * v := by ring
      _ = m * v := congrArg (fun z => z * v) hm.symm
  let x : R := (q : R)^2 * (k : R) * ((k : R) + 1)
  have hx2 : x^2 = 0 := by
    have hpow : (q : R)^4 = 0 := by
      rw [← Nat.cast_pow]
      apply (ZMod.natCast_eq_zero_iff _ _).2
      change p ^ blockOrder p t ∣ (p ^ (t+1))^4
      rw [← pow_mul]
      exact pow_dvd_pow p (by dsimp [blockOrder]; split <;> omega)
    dsimp [x]
    linear_combination ((k : R) * ((k : R) + 1))^2 * hpow
  have hxS : x * S = 0 := by
    dsimp [x]
    linear_combination ((k : R) * ((k : R) + 1)) * hsqS
  have hblock (j : ℕ) : (unitBlock p q j : R)^2 =
      ∏ i ∈ unitIndices p q, ((i : R) + (j : R) * (q : R)) *
        (((q-i : ℕ) : R) + (j : R) * (q : R)) := by
    have hcast : (unitBlock p q j : R) =
        ∏ i ∈ unitIndices p q, ((i : R) + (j : R) * (q : R)) := by
      unfold unitBlock
      rw [Nat.cast_prod]
      simp only [Nat.cast_add, Nat.cast_mul]
    rw [hcast, pow_two, prod_mul_distrib]
    rw [prod_unitIndices_complement qprime (fun i => (i : R) + (j : R) * (q : R))]
  change (unitBlock p q k : R)^2 = (unitBlock p q 0 : R)^2
  rw [hblock, hblock]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  calc
    _ = ∏ i ∈ unitIndices p q, a i * (1 + x * (a i)⁻¹) := by
      apply prod_congr rfl
      intro i hi
      have hadd : ((q-i : ℕ) : R) + (i : R) = (q : R) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (mem_unitIndices.mp hi).1.le]
      have hu := ZMod.mul_inv_of_unit (a i) (ha i hi)
      dsimp [a, x] at *
      linear_combination ((k : R) * (q : R)) * hadd -
        ((q : R)^2 * (k : R) * ((k : R) + 1)) * hu
    _ = _ := by rw [prod_mul_distrib, prod_one_add_of_square_zero _ _ _ hx2, hxS, add_zero, mul_one]

theorem cast_unitBlock_step (p : ℕ) (hp : p.Prime) (hodd : 3 ≤ p) (t k : ℕ) :
    let q := p ^ (t + 1)
    let R := ZMod (p ^ blockOrder p t)
    (unitBlock p q k : R) = (unitBlock p q 0 : R) := by
  dsimp
  let q := p ^ (t + 1)
  let m := p ^ blockOrder p t
  let R := ZMod m
  have hq : p ∣ q := by simp [q, pow_succ]
  have hmodp : (unitBlock p q k : ZMod p) = (unitBlock p q 0 : ZMod p) := by
    unfold unitBlock
    rw [Nat.cast_prod, Nat.cast_prod]
    apply prod_congr rfl
    intro i _
    push_cast
    have hz : (q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hq
    rw [hz]
    simp
  have hsum : IsUnit ((unitBlock p q k : R) + (unitBlock p q 0 : R)) := by
    rw [← Nat.cast_add]
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by dsimp [blockOrder]; split <;> omega)).2
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
    push_cast at hz
    rw [hmodp, ← two_mul] at hz
    have htwo : (2 : ZMod p) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff 2 p).1 h
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    have : Fact p.Prime := ⟨hp⟩
    have hz' := (mul_eq_zero.mp hz).resolve_left htwo
    exact not_dvd_unitBlock hp hq 0 ((ZMod.natCast_eq_zero_iff _ _).1 hz')
  have he := mul_shift_block_squares p hp hodd t k
  change (unitBlock p q k : R) = (unitBlock p q 0 : R)
  have hz : ((unitBlock p q k : R) - (unitBlock p q 0 : R)) *
      ((unitBlock p q k : R) + (unitBlock p q 0 : R)) = 0 := by
    change (unitBlock p q k : R)^2 = (unitBlock p q 0 : R)^2 at he
    linear_combination he
  exact sub_eq_zero.mp (hsum.mul_right_cancel (hz.trans (zero_mul _).symm))


private theorem cast_unitFactorial_odd (p : ℕ) (hp : p.Prime) (hodd : 3 ≤ p) (t k : ℕ) :
    let q := p^(t+1)
    let R := ZMod (p^blockOrder p t)
    (unitFactorial p (q*k) : R) = (unitBlock p q 0 : R)^k := by
  dsimp
  let q := p^(t+1)
  let R := ZMod (p^blockOrder p t)
  have hq : p ∣ q := dvd_pow_self _ (Nat.succ_ne_zero t)
  change (unitFactorial p (q*k) : R) = (unitBlock p q 0 : R)^k
  induction k with
  | zero => simp [unitFactorial, unitIndices]
  | succ k ih =>
    have hs : (unitBlock p q k : R) = (unitBlock p q 0 : R) :=
      cast_unitBlock_step p hp hodd t k
    rw [unitFactorial_step hq, Nat.cast_mul, ih, hs, pow_succ]

private theorem choose_unit_scaling {p : ℕ} (hp : 0 < p) (a b : ℕ) :
    (p*(a+b)).choose (p*a) * (unitFactorial p (p*a)*unitFactorial p (p*b)) =
      (a+b).choose a * unitFactorial p (p*(a+b)) := by
  have he := Nat.add_choose_mul_factorial_mul_factorial (p*b) (p*a)
  rw [show p*b+p*a = p*(a+b) by ring, factorial_factor_units hp a,
    factorial_factor_units hp b, factorial_factor_units hp (a+b), pow_add] at he
  have hs := Nat.add_choose_mul_factorial_mul_factorial b a
  rw [Nat.add_comm b a] at hs
  rw [← hs] at he
  have h' : (p^a*p^b*a.factorial*b.factorial) *
      ((p*(a+b)).choose (p*a) * (unitFactorial p (p*a)*unitFactorial p (p*b))) =
      (p^a*p^b*a.factorial*b.factorial) * ((a+b).choose a * unitFactorial p (p*(a+b))) := by
    linear_combination he
  have hpos : 0 < p^a*p^b*a.factorial*b.factorial := by positivity
  exact Nat.eq_of_mul_eq_mul_left hpos h'

private theorem cast_unit_choose_congruence {p t a b : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : p^t ∣ a) (hb : p^t ∣ b) :
    let R := ZMod (p^blockOrder p t)
    (unitFactorial p (p*(a+b)) : R) =
      (unitFactorial p (p*a) : R) * (unitFactorial p (p*b) : R) := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  dsimp
  have he (k : ℕ) : p*(p^t*k) = p^(t+1)*k := by rw [pow_succ']; ring
  rw [← mul_add, he, he, he, cast_unitFactorial_odd p hp hp3,
    cast_unitFactorial_odd p hp hp3, cast_unitFactorial_odd p hp hp3, pow_add]

/-- A two-parameter binomial ratio after dividing both arguments by an odd prime. -/
theorem choose_relative_scaling {p t a b : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : p^t ∣ a) (hb : p^t ∣ b) :
    PrimeLocal.valGE p (blockOrder p t)
      (((p*(a+b)).choose (p*a) : ℚ) / ((a+b).choose a : ℚ)-1) := by
  have : Fact p.Prime := ⟨hp⟩
  let A := unitFactorial p (p*(a+b))
  let B := unitFactorial p (p*a)*unitFactorial p (p*b)
  let M := p^blockOrder p t
  have hBnot : ¬p ∣ B := by
    intro hd
    exact (hp.dvd_mul.mp hd).elim (unitFactorial_not_dvd hp _) (unitFactorial_not_dvd hp _)
  have hB : B ≠ 0 := fun h => hBnot (h ▸ dvd_zero _)
  have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB
  have hs : ((a+b).choose a : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right a b)).ne'
  have he : ((p*(a+b)).choose (p*a) : ℚ) / ((a+b).choose a : ℚ) = (A : ℚ)/(B : ℚ) := by
    apply (div_eq_div_iff hs hBq).2
    exact_mod_cast (choose_unit_scaling hp.pos a b).trans (mul_comm _ _)
  have hz : (A : ZMod M) = (B : ZMod M) := by
    rw [Nat.cast_mul]
    exact cast_unit_choose_congruence hp hp3 ha hb
  have hdiv : (M : ℤ) ∣ (A : ℤ)-(B : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1
    push_cast
    exact sub_eq_zero.mpr hz
  obtain ⟨z, hz⟩ := hdiv
  have hf : (A : ℚ)/(B : ℚ)-1 = (M : ℚ)*(z : ℚ)/(B : ℚ) := by
    have hzq : (A : ℚ)-(B : ℚ) = (M : ℚ)*(z : ℚ) := by exact_mod_cast hz
    rw [← hzq, sub_div, div_self hBq]
  rw [he, hf]
  by_cases hzero : z = 0
  · simp [hzero, PrimeLocal.valGE]
  · right
    have hzq : (z : ℚ) ≠ 0 := by exact_mod_cast hzero
    have hM : (M : ℚ) ≠ 0 := by exact_mod_cast (pow_ne_zero _ hp.ne_zero : M ≠ 0)
    have hBval : padicValRat p (B : ℚ) = 0 := by
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hBnot, Nat.cast_zero]
    rw [padicValRat.div (mul_ne_zero hM hzq) hBq, padicValRat.mul hM hzq, hBval]
    have hMval : padicValRat p (M : ℚ) = (blockOrder p t : ℤ) := by
      dsimp [M]
      rw [Nat.cast_pow, padicValRat.pow, padicValRat.self hp.one_lt, mul_one]
    rw [hMval, padicValRat.of_int]
    omega

/-- The inverse squares of all units modulo a prime power sum to zero
after reduction to the prime field, for primes at least five. -/
theorem sum_reduced_inv_sq (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) {t : ℕ} (ht : 0 < t) :
    ∑ i ∈ unitIndices p (p^t), ((i : ZMod p)⁻¹)^2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let red : ZMod (p^t) →+* ZMod p := ZMod.castHom (dvd_pow_self p ht.ne') _
  have h := congrArg red (sum_unitIndices_inv_sq p hp (by omega) t ht)
  rw [map_zero, map_mul, map_ofNat, map_sum] at h
  have hmap : ∀ i ∈ unitIndices p (p^t),
      red (((i : ZMod (p^t))⁻¹)^2) = ((i : ZMod p)⁻¹)^2 := by
    intro i hi
    have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow hp ht).2 (mem_unitIndices.mp hi).2
    rw [map_pow]
    change (ZMod.castHom _ (ZMod p) ((i : ZMod (p^t))⁻¹))^2 = _
    rw [inv_castHom _ hu, map_natCast]
  rw [sum_congr rfl hmap] at h
  have hn : (3 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 3 p).1 hz
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  exact (mul_eq_zero.mp h).resolve_left hn


end DeBruijnTernary

/-! Congruences for the two binomial sums used in the odd logarithms. -/

namespace AperyOdd

open Finset
open DeBruijnTernary (blockOrder choose_relative_scaling)
open DeBruijnTernary.PrimeLocal

variable {p : ℕ} [Fact p.Prime]

def term (e n k : ℕ) : ℕ := (n.choose k)^2 * ((n+k).choose k)^e

def number (e n : ℕ) : ℕ := ∑ k ∈ range (n+1), term e n k

omit [Fact p.Prime] in
theorem nat_nonnegative (j : ℕ) : valGE p 0 (j : ℚ) :=
  Or.inr (by rw [padicValRat.of_nat]; exact Int.natCast_nonneg _)

theorem valGE_pow {u : ℤ} {x : ℚ} (hx : valGE p u x) (k : ℕ) :
    valGE p ((k : ℤ)*u) (x^k) := by
  induction k with
  | zero => simp [valGE]
  | succ k ih =>
    simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using valGE_mul ih hx

private theorem mul_sub_one {x y : ℚ} {u : ℤ} (hu : 0 ≤ u)
    (hx : valGE p u (x-1)) (hy : valGE p u (y-1)) :
    valGE p u (x*y-1) := by
  have h₀ : valGE p 0 x := by
    have he : (x-1)+1 = x := sub_add_cancel _ _
    rw [← he]
    exact valGE_add (valGE_mono hu hx) (by simp [valGE])
  have he : x*y-1 = x*(y-1)+(x-1) := by ring
  rw [he]
  exact valGE_add (by simpa only [zero_add] using valGE_mul h₀ hy) hx

private theorem pow_sub_one {x : ℚ} {u : ℤ} (hu : 0 ≤ u)
    (hx : valGE p u (x-1)) (k : ℕ) : valGE p u (x^k-1) := by
  induction k with
  | zero => simp [valGE]
  | succ k ih => rw [pow_succ]; exact mul_sub_one hu ih hx

private theorem choose_valuation {n j r : ℕ} (hn : p^r ∣ n) (hj : j ≠ 0) (hjn : j ≤ n) :
    valGE p ((r : ℤ)-padicValNat p j) (n.choose j : ℚ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have hn0 : n ≠ 0 := by omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hnz := Nat.succ_ne_zero n
  have hjz := Nat.succ_ne_zero j
  have ha := (Nat.choose_pos hjn).ne'
  have hb : n.choose j ≠ 0 := (Nat.choose_pos (by omega : j ≤ n)).ne'
  have he := congrArg (padicValNat p) (Nat.add_one_mul_choose_eq n j)
  rw [padicValNat.mul hnz hb, padicValNat.mul ha hjz] at he
  have hv := (padicValNat_dvd_iff_le hnz).1 hn
  right
  rw [padicValRat.of_nat]
  omega

private theorem scaled_term_ratio {e n k t : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hk : k ≤ n) (hn : p^t ∣ n) (hkt : p^t ∣ k) :
    valGE p (blockOrder p t) ((term e (p*n) (p*k) : ℚ) / (term e n k : ℚ) - 1) := by
  have hd := Nat.dvd_sub hn hkt
  have h₁ := choose_relative_scaling hp hp3 hkt hd
  rw [Nat.add_sub_of_le hk] at h₁
  have h₂ := choose_relative_scaling hp hp3 hkt hn
  rw [Nat.add_comm k n, mul_add] at h₂
  have hu : (0 : ℤ) ≤ (blockOrder p t : ℤ) := Int.natCast_nonneg _
  have h := mul_sub_one hu (pow_sub_one hu h₁ 2) (pow_sub_one hu h₂ e)
  have he :
      ((term e (p*n) (p*k) : ℚ) / (term e n k : ℚ)-1) =
        (((p*n).choose (p*k) : ℚ) / (n.choose k : ℚ))^2 *
          ((((p*n+p*k).choose (p*k) : ℚ) / ((n+k).choose k : ℚ))^e)-1 := by
    simp only [term, Nat.cast_mul, Nat.cast_pow, mul_div_mul_comm, div_pow]
  rwa [he]

private theorem term_valGE {e n k r : ℕ} (hn : p^r ∣ n) (hk : k ≠ 0) (hkn : k ≤ n) :
    valGE p (2*((r : ℤ)-padicValNat p k)) (term e n k : ℚ) := by
  have h := valGE_mul (valGE_pow (choose_valuation hn hk hkn) 2)
    (valGE_pow (nat_nonnegative (p := p) ((n+k).choose k)) e)
  simpa only [Nat.cast_ofNat, mul_zero, add_zero, term, Nat.cast_mul, Nat.cast_pow] using h

private theorem scaled_term_delta {e n k r t : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hk0 : k ≠ 0)
    (hk : k ≤ n) (hn : p^r ∣ n) (hnt : p^t ∣ n) (hkt : p^t ∣ k)
    (hval : padicValNat p k ≤ t ∨ r ≤ t) :
    valGE p (blockOrder p t + 2*((r : ℤ)-t))
      ((term e (p*n) (p*k) : ℚ) - (term e n k : ℚ)) := by
  have hb : valGE p (2*((r : ℤ)-t)) (term e n k : ℚ) := by
    rcases hval with ht | ht
    · exact valGE_mono (by omega) (term_valGE hn hk0 hk)
    · exact valGE_mono (by omega) (nat_nonnegative _)
  have hB : (term e n k : ℚ) ≠ 0 := by
    exact_mod_cast
     (Nat.mul_ne_zero (pow_ne_zero _ (Nat.choose_pos hk).ne')
      (pow_ne_zero _ (Nat.choose_pos (Nat.le_add_left _ _)).ne') : term e n k ≠ 0)
  have he : ((term e (p*n) (p*k) : ℚ) / (term e n k : ℚ)-1) * (term e n k : ℚ) =
      (term e (p*n) (p*k) : ℚ) - (term e n k : ℚ) := by field_simp
  rw [← he]
  exact valGE_mul (scaled_term_ratio hp hp3 hk hnt hkt) hb

/-- With `p^r ∣ n`, the paired summands at `(p*n,p*k)` and `(n,k)`
agree to order `2(r+1)`, or one power more when `p ≥ 5`. -/
theorem scaled_term_step {e n k r : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hk : k ≤ n) (hn : p^r ∣ n) :
    valGE p (2*((r : ℤ)+1) + if p = 3 then 0 else 1)
      ((term e (p*n) (p*k) : ℚ) - (term e n k : ℚ)) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [term, valGE]
  let t := min r (padicValNat p k)
  have ht : t ≤ r := min_le_left _ _
  have hdN := (pow_dvd_pow p ht).trans hn
  have hdK := (padicValNat_dvd_iff_le (p := p) hk0).2 (min_le_right r (padicValNat p k))
  have hmin : padicValNat p k ≤ t ∨ r ≤ t := by
    dsimp [t]
    by_cases h : r ≤ padicValNat p k
    · exact Or.inr (by simp [min_eq_left h])
    · exact Or.inl (by simp [min_eq_right (by omega : padicValNat p k ≤ r)])
  refine valGE_mono ?_ (scaled_term_delta hp hp3 hk0 hk hn hdN hdK hmin)
  unfold blockOrder
  push_cast
  split <;> omega

theorem multiples_sum (f : ℕ → ℚ) {p n : ℕ} (hp : 0 < p) :
    (∑ k ∈ range (p*n+1), if p ∣ k then f (k/p) else 0) = ∑ k ∈ range (n+1), f k := by
  rw [← sum_filter]
  apply sum_nbij (· / p)
  · intro k hk
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hk
    have hmul := Nat.mul_div_cancel' h₂
    have hle : k ≤ p*n := by simpa [Nat.lt_succ_iff] using mem_range.mp h₁
    apply mem_range.mpr
    rw [Nat.lt_succ_iff]
    exact Nat.le_of_mul_le_mul_left (hmul.symm ▸ hle) hp
  · intro a ha b hb he
    have ha' := Nat.mul_div_cancel' (mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb' := Nat.mul_div_cancel' (mem_filter.mp (Finset.mem_coe.mp hb)).2
    change a/p = b/p at he
    rw [← ha', ← hb', he]
  · intro k hk
    have hk' := mem_range.mp (Finset.mem_coe.mp hk)
    refine ⟨p*k, ?_, Nat.mul_div_cancel_left k hp⟩
    apply Finset.mem_coe.mpr
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.mul_le_mul_left p (Nat.le_of_lt_succ hk'))), dvd_mul_right p k⟩
  · intro k _
    rfl

/-- The base Apéry sequence has the necessary quadratic tower even at three. -/
theorem number_step {e n r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : p^r ∣ n) :
    valGE p (2*((r : ℤ)+1)) ((number e (p*n) : ℚ) - (number e n : ℚ)) := by
  simp only [number, Nat.cast_sum]
  rw [← multiples_sum (fun k => (term e n k : ℚ)) hp.pos, ← sum_sub_distrib]
  refine valGE_sum _ _ fun k hk => ?_
  have hk' : k ≤ p*n := Nat.le_of_lt_succ (mem_range.mp hk)
  by_cases hdiv : p ∣ k
  · obtain ⟨j, rfl⟩ := hdiv
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.pos]
    have hj : j ≤ n := Nat.le_of_mul_le_mul_left hk' hp.pos
    apply valGE_mono _ (scaled_term_step hp hp3 hj hn)
    split <;> omega
  · rw [if_neg hdiv, sub_zero]
    have hk0 : k ≠ 0 := fun h => hdiv (h ▸ dvd_zero _)
    have hv : padicValNat p k = 0 := padicValNat.eq_zero_of_not_dvd hdiv
    have hpn : p^(r+1) ∣ p*n := by rw [pow_succ']; exact Nat.mul_dvd_mul_left p hn
    simpa only [hv, Nat.cast_zero, sub_zero, Nat.cast_succ] using term_valGE (e := e) hpn hk0 hk'


end AperyOdd

namespace AperyOdd

open Finset
open scoped Polynomial
open DeBruijnTernary (sum_reduced_inv_sq)
open DeBruijnTernary.PrimeUnitFactorials (unitIndices mem_unitIndices)
open DeBruijnTernary.PrimeLocal

variable {p : ℕ} [Fact p.Prime]

private theorem choose_power_zero {r j : ℕ} (h₀ : 0 < j) (hj : j < p^r) :
    ((p^r).choose j : ZMod p) = 0 := by
  let x : (ZMod p)[X] := Polynomial.X
  have he : (1+x)^(p^r) = 1+x^(p^r) := by rw [add_pow_char_pow _ _ p, one_pow]
  have h := congrArg (fun f : (ZMod p)[X] => f.coeff j) he
  simp only [x, Polynomial.coeff_one_add_X_pow, Polynomial.coeff_add,
    Polynomial.coeff_one, Polynomial.coeff_X_pow, if_neg h₀.ne', if_neg hj.ne, add_zero] at h
  exact h

private theorem choose_before_power {r j : ℕ} (hj : j < p^r) :
    ((p^r-1).choose j : ZMod p) = (-1 : ZMod p)^j := by
  have hpos : 0 < p^r := pow_pos (Fact.out (p := p.Prime)).pos _
  induction j with
  | zero => simp
  | succ j ih =>
    have hzero := choose_power_zero (p := p) (r := r) (by omega : 0 < j+1) hj
    have hx : p^r = p^r-1+1 := by omega
    nth_rw 1 [hx] at hzero
    rw [Nat.choose_succ_succ, Nat.cast_add] at hzero
    rw [pow_succ, mul_neg_one, ← ih (by omega)]
    linear_combination hzero

private theorem choose_after_power {r j : ℕ} (hj : j < p^r) :
    ((p^r+j).choose j : ZMod p) = 1 := by
  let x : (ZMod p)[X] := Polynomial.X
  have he : (1+x)^(p^r+j) = (1+x)^j + x^(p^r)*(1+x)^j := by
    rw [pow_add, add_pow_char_pow _ _ p, one_pow, add_mul, one_mul]
  have h := congrArg (fun f : (ZMod p)[X] => f.coeff j) he
  simp only [x, Polynomial.coeff_one_add_X_pow, Polynomial.coeff_add,
    Polynomial.coeff_X_pow_mul', if_neg (not_le_of_gt hj), Nat.choose_self,
    Nat.cast_one, add_zero] at h
  exact h

private def numerator (e q k : ℕ) : ℕ := ((q-1).choose (k-1))^2 * ((q+k).choose k)^e

private theorem numerator_mod_pow (e : ℕ) {r k : ℕ} (hk : 0 < k) (hq : k < p^r) :
    (numerator e (p^r) k : ZMod p) = 1 := by
  simp only [numerator, Nat.cast_mul, Nat.cast_pow, choose_before_power (by omega : k-1 < p^r),
    choose_after_power hq, one_pow, mul_one]
  rw [← pow_mul, Nat.mul_comm (k-1) 2, pow_mul, neg_one_sq, one_pow]

private theorem term_normalized (e q k : ℕ) (hq : q ≠ 0) (hk : k ≠ 0) :
    (term e q k : ℚ) = (q : ℚ)^2 * ((numerator e q k : ℚ) / ((k : ℚ)^2)) := by
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  have he := Nat.add_one_mul_choose_eq n j
  have hpEq : ((n+1).choose (j+1) : ℚ) * (j+1 : ℕ) =
      (n+1 : ℕ) * (n.choose j : ℚ) := by exact_mod_cast he.symm
  have hn : ((n+1).choose (j+1) : ℚ) = (n+1 : ℕ) * (n.choose j : ℚ) / (j+1 : ℕ) :=
    (eq_div_iff hkq).2 hpEq
  simp only [term, numerator, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow]
  rw [hn]
  ring

private theorem valGE_normalized_unit_sum {r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 0 < r)
    (e : ℕ) :
    valGE p 1 (∑ k ∈ unitIndices p (p^r), (numerator e (p^r) k : ℚ) / ((k : ℚ)^2)) := by
  let q := p^r
  let f : ℕ → primeLocal p := fun k =>
    if hk : ¬p ∣ k then
      ⟨(numerator e q k : ℚ)/((k : ℚ)^2), by
        have hk0 : k ≠ 0 := fun h => hk (h ▸ dvd_zero _)
        have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk0
        have hval : padicValRat p (((k : ℚ)^2)⁻¹) = 0 := by
          rw [padicValRat.inv, padicValRat.pow, padicValRat.of_nat,
            padicValNat.eq_zero_of_not_dvd hk]
          simp
        rw [div_eq_mul_inv]
        have hh : valGE p 0 (((k : ℚ)^2)⁻¹) := Or.inr hval.ge
        exact valGE_mono (by omega) (valGE_mul (nat_nonnegative _) hh)⟩
    else 0
  let dest := ∑ k ∈ unitIndices p q, f k
  have hred : reduction p dest = 0 := by
    change reduction p (∑ k ∈ unitIndices p q, f k) = 0
    rw [map_sum, ← sum_reduced_inv_sq p hp hp5 hr]
    apply sum_congr rfl
    intro k hk
    obtain ⟨hkq,hkn⟩ := mem_unitIndices.mp hk
    have h0 : 0 < k := Nat.pos_of_ne_zero (fun h => hkn (h ▸ dvd_zero _))
    have h₂ : ¬p ∣ k^2 := fun h => hkn (hp.dvd_of_dvd_pow h)
    have hx : (f k).val = (numerator e q k : ℚ) / (↑(k^2) : ℚ) := by
      simp [f,hkn,Nat.cast_pow]
    rw [reduction_of_nat_fraction h₂ (f k) hx, Nat.cast_pow,
      numerator_mod_pow e h0 hkq, one_div, inv_pow]
  have hd := valGE_one_of_reduction_zero dest hred
  have he : dest.val = ∑ k ∈ unitIndices p q, (numerator e q k : ℚ)/((k : ℚ)^2) := by
    change (primeLocal p).subtype (∑ k ∈ unitIndices p q, f k) = _
    rw [map_sum]
    apply sum_congr rfl
    intro k hk
    simp [f, (mem_unitIndices.mp hk).2]
  rwa [he] at hd

/-- At pure prime-power indices the base sums have the extra power needed
for the odd logarithm theorem. -/
theorem number_pure_step (e : ℕ) {r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    valGE p (2*((r : ℤ)+1)+1)
      ((number e (p^(r+1)) : ℚ) - (number e (p^r) : ℚ)) := by
  let q := p^(r+1)
  have hq : 0 < q := pow_pos hp.pos _
  have hqdiv : p ∣ q := dvd_pow_self _ (Nat.succ_ne_zero _)
  have hn : p*p^r = q := (pow_succ' _ _).symm
  have hfilter : (range (q+1)).filter (fun k => ¬p ∣ k) = unitIndices p q := by
    ext k
    simp only [mem_filter, mem_range, mem_unitIndices]
    constructor
    · rintro ⟨hle, hd⟩
      refine ⟨?_, hd⟩
      by_contra! hh
      have he : k=q := by omega
      exact hd (he.symm ▸ hqdiv)
    · rintro ⟨hle,hd⟩
      exact ⟨by omega,hd⟩
  simp only [number, Nat.cast_sum]
  rw [← multiples_sum (fun k => (term e (p^r) k : ℚ)) hp.pos, hn, ← sum_sub_distrib]
  have he :
      (∑ j ∈ range (q+1), ((term e q j : ℚ) -
         (if p ∣ j then (term e (p^r) (j/p) : ℚ) else 0))) =
       (∑ j ∈ range (q+1), if p ∣ j
          then (term e q j : ℚ) - (term e (p^r) (j/p) : ℚ) else 0) +
        ∑ j ∈ unitIndices p q, (term e q j : ℚ) := by
    rw [← hfilter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : p ∣ j <;> simp [h]
  rw [he]
  apply valGE_add
  · apply valGE_sum
    intro j hj
    by_cases h : p ∣ j
    · obtain ⟨k,rfl⟩ := h
      rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.pos, ← hn]
      have hk : k ≤ p^r := by
        apply Nat.le_of_mul_le_mul_left _ hp.pos
        rw [hn]
        exact Nat.le_of_lt_succ (mem_range.mp hj)
      simpa only [if_neg (show p ≠ 3 by omega)] using
        scaled_term_step (e := e) hp (by omega) hk (dvd_refl (p^r))
    · simp [h, valGE]
  · have hf : (∑ j ∈ unitIndices p q, (term e q j : ℚ)) =
        (q : ℚ)^2 * ∑ j ∈ unitIndices p q, (numerator e q j : ℚ)/((j : ℚ)^2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have hj0 : j ≠ 0 := fun h => (mem_unitIndices.mp hj).2 (h ▸ dvd_zero _)
      exact term_normalized e q j hq.ne' hj0
    rw [hf]
    have hv : valGE p (2*((r : ℤ)+1)) ((q : ℚ)^2) := by
      right
      rw [padicValRat.pow, padicValRat.of_nat, padicValNat.pow, padicValNat_self]
      push_cast
      ring_nf
      exact le_refl _
    exact valGE_mul hv (valGE_normalized_unit_sum hp hp5 (Nat.succ_pos r) e)


end AperyOdd

/-! Valuation estimates for tuples in the odd exponential transforms. -/

namespace AperyOdd

variable {ι : Type*}

open Finset
open DeBruijnTernary.PrimeLocal

variable {p : ℕ} [Fact p.Prime]

/-- If the sum has a higher valuation, the smallest valuation occurs twice. -/
theorem exists_second_minimum (s : Finset ι) (a : ι → ℕ) {i : ι} (hi : i ∈ s)
    (hn : ∀ j ∈ s, a j ≠ 0)
    (hmin : ∀ j ∈ s, padicValNat p (a i) ≤ padicValNat p (a j))
    (hdiv : p^(padicValNat p (a i) + 1) ∣ ∑ j ∈ s, a j) :
    ∃ j ∈ s, j ≠ i ∧ padicValNat p (a j) = padicValNat p (a i) := by
  classical
  by_contra! h
  have hd : p^(padicValNat p (a i) + 1) ∣ ∑ j ∈ s.erase i, a j := by
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨hne, hj'⟩ := mem_erase.mp hj
    exact (padicValNat_dvd_iff_le (hn j hj')).2
      (by have := hmin j hj'; have := h j hj' hne; omega)
  rw [← sum_erase_add _ _ hi] at hdiv
  have hdi := (Nat.dvd_add_iff_right hd).2 hdiv
  have := (padicValNat_dvd_iff_le (hn i hi)).1 hdi
  omega

/-- The part sizes supply at least two copies of the largest deficit. -/
theorem deficit_sum_bound (s : Finset ι) (a : ι → ℕ) {i : ι} (hi : i ∈ s)
    (hn : ∀ j ∈ s, a j ≠ 0) (r : ℕ)
    (hlt : ∀ j ∈ s, padicValNat p (a j) < r)
    (hmin : ∀ j ∈ s, padicValNat p (a i) ≤ padicValNat p (a j))
    (hdiv : p^r ∣ ∑ j ∈ s, a j) :
    2 * (r - padicValNat p (a i)) + s.card - 2 ≤
      ∑ j ∈ s, (r - padicValNat p (a j)) := by
  classical
  obtain ⟨j, hj, hne, hje⟩ := exists_second_minimum s a hi hn hmin
    ((pow_dvd_pow p (by have := hlt i hi; omega)).trans hdiv)
  have hji : j ∈ s.erase i := mem_erase.mpr ⟨hne, hj⟩
  let f : ι → ℕ := fun j => r - padicValNat p (a j)
  have hl : ∀ k ∈ (s.erase i).erase j, 1 ≤ f k := by
    intro k hk
    have := hlt k (mem_of_mem_erase (mem_of_mem_erase hk))
    dsimp [f]
    omega
  have hsum : ((s.erase i).erase j).card ≤ ∑ k ∈ (s.erase i).erase j, f k := by
    simpa using sum_le_sum hl
  rw [card_erase_of_mem hji, card_erase_of_mem hi] at hsum
  change _ ≤ ∑ k ∈ s, f k
  rw [← sum_erase_add s f hi, ← sum_erase_add (s.erase i) f hji]
  dsimp [f] at *
  omega

/-- Twice the Apéry coefficient at odd indices. -/
def oddInput (e j : ℕ) : ℕ := if j%2 = 1 then 2*number e j else 0

omit [Fact p.Prime] in
private theorem odd_prime_mod_two (hp : p.Prime) (hp3 : 3 ≤ p) : p%2 = 1 := by
  exact Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))

omit [Fact p.Prime] in
private theorem odd_input_prime_case (e j : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    oddInput e (p*j) = if j%2 = 1 then 2 * number e (p*j) else 0 := by
  unfold oddInput
  rw [Nat.mul_mod, odd_prime_mod_two hp hp3, one_mul, Nat.mod_mod]

theorem oddInput_step {e n r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : p^r ∣ n) :
    valGE p (2*((r : ℤ)+1)) ((oddInput e (p*n) : ℚ) - (oddInput e n : ℚ)) := by
  rw [odd_input_prime_case e n hp hp3, oddInput]
  by_cases h : n%2 = 1
  · simp only [h, if_true, Nat.cast_mul, Nat.cast_ofNat, ← mul_sub]
    simpa only [zero_add, Nat.cast_ofNat] using valGE_mul
      (nat_nonnegative (p := p) 2) (number_step (e := e) hp hp3 hn)
  · simp [h, valGE]

theorem oddInput_pure_step {e r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    valGE p (2*((r : ℤ)+1)+1)
      ((oddInput e (p^(r+1)) : ℚ) - (oddInput e (p^r) : ℚ)) := by
  have h : p^r % 2 = 1 := by
    exact Nat.odd_iff.mp ((hp.odd_of_ne_two (by omega)).pow)
  rw [pow_succ' p r, odd_input_prime_case e (p^r) hp (by omega : 3 ≤ p), oddInput]
  simp only [h, if_true, Nat.cast_mul, Nat.cast_ofNat, ← mul_sub]
  have hv := number_pure_step e (r := r) hp hp5
  rw [pow_succ' p r] at hv
  simpa only [zero_add, Nat.cast_ofNat] using valGE_mul (nat_nonnegative (p := p) 2) hv

theorem oddInput_step_at_valuation {e j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hj0 : j ≠ 0) (hj : p ∣ j) :
    valGE p (2*(padicValNat p j : ℤ))
      ((oddInput e j : ℚ) - (oddInput e (j/p) : ℚ)) := by
  obtain ⟨k, rfl⟩ := hj
  have hk : k ≠ 0 := right_ne_zero_of_mul hj0
  rw [Nat.mul_div_cancel_left _ hp.pos,
    padicValNat.mul hp.ne_zero hk, padicValNat_self]
  have h := oddInput_step (e := e) (n := k) hp hp3 (pow_padicValNat_dvd (p := p))
  simpa only [Nat.cast_add, Nat.cast_one, add_comm 1] using h

/-- The normalization in a logarithm coefficient at degree j. -/
def scale (p n r j : ℕ) : ℚ := (n : ℚ) * (p : ℚ)^r / (j : ℚ)

theorem scale_valuation {n r j : ℕ} (_hj : j ≠ 0) :
    valGE p ((r : ℤ)-padicValNat p j) (scale p n r j) := by
  have hp := Fact.out (p := p.Prime)
  have hpv : valGE p (r : ℤ) ((p : ℚ)^r) := by
    right
    rw [padicValRat.pow, padicValRat.self hp.one_lt, mul_one]
  have hjv : valGE p (-(padicValNat p j : ℤ)) (j : ℚ)⁻¹ := by
    right
    rw [padicValRat.inv, padicValRat.of_nat]
  unfold scale
  rw [div_eq_mul_inv]
  simpa only [zero_add, sub_eq_add_neg] using valGE_mul
    (valGE_mul (nat_nonnegative (p := p) n) hpv) hjv

def alpha (e p n r j : ℕ) : ℚ := scale p n r j * (oddInput e j : ℚ)

def beta (e p n r j : ℕ) : ℚ :=
  if p ∣ j then scale p n r j * (oddInput e (j/p) : ℚ) else 0

theorem alpha_bound {e n r j : ℕ} (hj : j ≠ 0) :
    valGE p ((r : ℤ)-padicValNat p j) (alpha e p n r j) := by
  simpa only [alpha, add_zero] using valGE_mul (scale_valuation (p := p) (n := n) (r := r) hj)
    (nat_nonnegative (p := p) (oddInput e j))

theorem beta_bound {e n r j : ℕ} (hj : j ≠ 0) :
    valGE p ((r : ℤ)-padicValNat p j) (beta e p n r j) := by
  unfold beta
  split
  · simpa only [add_zero] using valGE_mul (scale_valuation (p := p) (n := n) (r := r) hj)
      (nat_nonnegative (p := p) (oddInput e (j/p)))
  · exact valGE_zero _ _

theorem alpha_beta_bound {e n r j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hj : j ≠ 0)
    (hJ : p ∣ j) :
    valGE p ((r : ℤ)+padicValNat p j) (alpha e p n r j - beta e p n r j) := by
  unfold alpha beta
  rw [if_pos hJ, ← mul_sub]
  have h := valGE_mul (scale_valuation (n := n) (r := r) hj)
    (oddInput_step_at_valuation (e := e) hp hp3 hj hJ)
  convert h using 1
  ring

theorem prod_difference {s : Finset ι} {A B : ι → ℚ} {w : ι → ℤ} {t : ℤ}
    (ha : ∀ i ∈ s, valGE p (w i) (A i))
    (hb : ∀ i ∈ s, valGE p (w i) (B i))
    (hd : ∀ i ∈ s, valGE p (w i+t) (A i-B i)) :
    valGE p ((∑ i ∈ s, w i)+t) ((∏ i ∈ s, A i)-(∏ i ∈ s, B i)) := by
  induction s using cons_induction with
  | empty => simp [valGE]
  | cons i s hi ih =>
    let a := ∏ j ∈ s, A j
    let b := ∏ j ∈ s, B j
    rw [prod_cons, prod_cons, sum_cons]
    change valGE p _ (A i*a-B i*b)
    have he : A i*a-B i*b = (A i-B i)*a+B i*(a-b) := by ring
    rw [he]
    have h1 := valGE_mul (hd i (mem_cons_self _ _))
      (valGE_prod s A w (fun j hj => ha j (mem_cons_of_mem hj)))
    have h2 := valGE_mul (hb i (mem_cons_self _ _))
      (ih (fun j hj => ha j (mem_cons_of_mem hj)) (fun j hj => hb j (mem_cons_of_mem hj))
        (fun j hj => hd j (mem_cons_of_mem hj)))
    exact valGE_add
      (by simpa only [add_right_comm] using h1)
      (by simpa only [add_assoc] using h2)

/-- Tuple estimate before dividing by the exponential factorial. -/
theorem low_tuple_delta {e n r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (s : Finset ι) (a : ι → ℕ)
    (hpos : ∀ j ∈ s, a j ≠ 0) (hsum : 0 < ∑ j ∈ s, a j)
    (hdiv : p^r ∣ ∑ j ∈ s, a j) (hlow : ∀ j ∈ s, padicValNat p (a j) < r) :
    valGE p (2*(r : ℤ)+(s.card : ℤ)-2)
      ((∏ j ∈ s, alpha e p n r (a j)) - (∏ j ∈ s, beta e p n r (a j))) := by
  classical
  have hs : s.Nonempty := by
    by_contra! h
    simp [h] at hsum
  let v : ι → ℕ := fun j => padicValNat p (a j)
  obtain ⟨i, hi, hmin⟩ := exists_min_image s v hs
  let t := v i
  have ht : t < r := hlow i hi
  have hmin' : ∀ j ∈ s, t ≤ padicValNat p (a j) := hmin
  let A : ι → ℚ := fun j => alpha e p n r (a j)
  let B : ι → ℚ := fun j => beta e p n r (a j)
  let w : ι → ℤ := fun j => (r : ℤ)-padicValNat p (a j)
  have hdef := deficit_sum_bound (p := p) s a hi hpos r hlow hmin hdiv
  change 2*(r-t)+s.card-2 ≤ ∑ j ∈ s, (r-v j) at hdef
  have hcast : (↑(∑ j ∈ s, (r-v j)) : ℤ) = ∑ j ∈ s, w j := by
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro j hj
    exact Nat.cast_sub (Nat.le_of_lt (hlow j hj))
  have hdefI := Int.ofNat_le.mpr hdef
  have h2 : 2 ≤ 2*(r-t)+s.card := by omega
  rw [hcast, Nat.cast_sub h2, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt ht)] at hdefI
  have ha : ∀ j ∈ s, valGE p (w j) (A j) := fun j hj => alpha_bound (hpos j hj)
  have hb : ∀ j ∈ s, valGE p (w j) (B j) := fun j hj => beta_bound (hpos j hj)
  change valGE p _ ((∏ j ∈ s, A j)-(∏ j ∈ s, B j))
  by_cases ht0 : t = 0
  · have hbi : B i = 0 := by
      have hnd : ¬p ∣ a i := by
        intro h
        have hval := one_le_padicValNat_of_dvd (hpos i hi) h
        change 1 ≤ t at hval
        omega
      simp [B, beta, hnd]
    rw [prod_eq_zero hi hbi, sub_zero]
    apply valGE_mono _ (valGE_prod s A w ha)
    push_cast at hdefI
    omega
  · have hh : ∀ j ∈ s, valGE p (w j+2*(t : ℤ)) (A j-B j) := by
      intro j hj
      have hv := hmin' j hj
      have hJ : p ∣ a j := by
        have hd : p^1 ∣ a j := (padicValNat_dvd_iff_le (hpos j hj)).2 (by omega)
        simpa using hd
      exact valGE_mono (by dsimp [w]; omega) (alpha_beta_bound hp hp3 (hpos j hj) hJ)
    apply valGE_mono _ (prod_difference ha hb hh)
    push_cast at hdefI
    omega


end AperyOdd

/-! Integral exponential factors and the logarithmic terms at the largest dilation. -/

namespace AperyOdd

open PowerSeries Finset
open scoped PowerSeries
open DeBruijnTernary
  (formalExp formalExp_add formalExp_expand formalExp_constant formalExp_C_nat_mul)
open DeBruijnTernary.PrimeLocal

variable {p : ℕ} [Fact p.Prime]

def logarithm (e : ℕ) : ℚ⟦X⟧ := mk fun j => (oddInput e j : ℚ) / (j : ℚ)

@[simp] theorem logarithm_constant (e : ℕ) : constantCoeff (logarithm e) = 0 := by
  simp [logarithm]

private theorem oddInput_gauss {e j : ℕ} (hp : p.Prime) (hj : p ∣ j) (hj0 : j ≠ 0) :
    valGE p (padicValNat p j : ℤ)
      ((oddInput e j : ℚ)-(oddInput e (j/p) : ℚ)) := by
  by_cases hh : p = 2
  · subst p
    obtain ⟨k,rfl⟩ := hj
    have h := Nat.mul_div_cancel_left k (by decide : 0 < 2)
    have hk : k ≠ 0 := right_ne_zero_of_mul hj0
    rw [h, padicValNat.mul (by decide : (2 : ℕ) ≠ 0) hk, padicValNat_self]
    unfold oddInput
    have ht : (2*k)%2 ≠ 1 := by simp
    rw [if_neg ht]
    by_cases hodd : k%2 = 1
    · rw [if_pos hodd, Nat.cast_zero, zero_sub, Nat.cast_mul]
      have hd : ¬2 ∣ k := by
        intro hdiv
        have := Nat.mod_eq_zero_of_dvd hdiv
        omega
      rw [padicValNat.eq_zero_of_not_dvd hd, add_zero, Nat.cast_one]
      have hv : valGE 2 1 (2 : ℚ) := by
        right
        exact (padicValRat.self (p := 2) (by decide)).ge
      have ht := valGE_mul hv (nat_nonnegative (p := 2) (number e k))
      exact valGE_neg (by simpa only [add_zero,Nat.cast_ofNat] using ht)
    · simp [hodd, valGE]
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    exact valGE_mono (by omega) (oddInput_step_at_valuation hp hp3 hj0 hj)

private theorem log_gauss_difference (e j : ℕ) :
    valGE p 1 (coeff j
      (C (p : ℚ)*logarithm e -
        (logarithm e).expand p (Fact.out (p := p.Prime)).ne_zero)) := by
  have hp := Fact.out (p := p.Prime)
  rcases eq_or_ne j 0 with rfl | hj
  · simp [coeff_zero_eq_constantCoeff,valGE]
  rw [map_sub, coeff_C_mul, coeff_expand]
  by_cases hd : p ∣ j
  · obtain ⟨m,rfl⟩ := hd
    have hm : m ≠ 0 := right_ne_zero_of_mul hj
    have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.pos]
    simp only [logarithm, coeff_mk, Nat.cast_mul]
    have he : (p : ℚ)*((oddInput e (p*m) : ℚ)/((p : ℚ)*(m : ℚ))) -
        (oddInput e m : ℚ)/(m : ℚ) =
        ((oddInput e (p*m) : ℚ)-(oddInput e m : ℚ)) * (m : ℚ)⁻¹ := by
      field_simp
    rw [he]
    have hs := oddInput_gauss (e := e) hp (dvd_mul_right p m) hj
    rw [Nat.mul_div_cancel_left _ hp.pos,
      padicValNat.mul hp.ne_zero hm, padicValNat_self, Nat.cast_add, Nat.cast_one] at hs
    have hv : valGE p (-(padicValNat p m : ℤ)) (m : ℚ)⁻¹ := by
      right
      rw [padicValRat.inv, padicValRat.of_nat]
    exact valGE_mono (by omega) (valGE_mul hs hv)
  · rw [if_neg hd, sub_zero]
    simp only [logarithm, coeff_mk, div_eq_mul_inv]
    have hv : valGE p 0 (j : ℚ)⁻¹ := by
      right
      rw [padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hd]
      simp
    have hprime : valGE p 1 (p : ℚ) := Or.inr (padicValRat.self hp.one_lt).ge
    simpa only [add_zero] using
      valGE_mul hprime (valGE_mul (nat_nonnegative (p := p) (oddInput e j)) hv)

theorem exp_integral (e n : ℕ) : valGE p 0 (coeff n (formalExp (logarithm e))) := by
  have hp := Fact.out (p := p.Prime)
  let L := logarithm e
  let d := C (p : ℚ)*L - L.expand p hp.ne_zero
  have hd : constantCoeff d = 0 := by simp [d,L]
  refine integral_of_prime_factor (F := formalExp L) (G := formalExp d)
    (formalExp_constant (logarithm_constant e))
    (fun j => formalExp_sub_one_valGE (by decide) hd (log_gauss_difference e) j) ?_ n
  rw [← formalExp_C_nat_mul (logarithm_constant e) p,
    formalExp_expand (logarithm_constant e),
    ← formalExp_add (by simp) hd]
  congr 1
  dsimp only [d,L]
  ring

noncomputable def sequence (e n : ℕ) : ℚ := coeff n (formalExp (logarithm e) ^ n)

private theorem integral_of_valuations {x : ℚ}
    (h : ∀ p : ℕ, p.Prime → valGE p 0 x) : ∃ z : ℤ, x = (z : ℚ) := by
  refine ⟨x.num, (Rat.den_eq_one_iff x).mp ?_ |>.symm⟩
  by_contra! hd
  obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd hd
  have : Fact p.Prime := ⟨hp⟩
  exact local_den (h p hp) hpdiv

theorem sequence_integral (e n : ℕ) : ∃ z : ℤ, sequence e n = (z : ℚ) := by
  apply integral_of_valuations
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  simpa only [sequence, mul_zero] using coeff_pow_valGE
    (n := n) (u := 0) (fun j _ => exp_integral (p := p) e j) n

private theorem oddInput_iterate {e j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (k : ℕ) :
    valGE p (2*((padicValNat p j : ℤ)+1))
      ((oddInput e (p^k*j) : ℚ)-(oddInput e j : ℚ)) := by
  induction k with
  | zero => simp [valGE]
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    have h := oddInput_step (e := e) hp hp3
      ((pow_padicValNat_dvd (p := p) (n := j)).mul_left (p^k))
    convert valGE_add h ih using 1
    ring

def highCore (e p n r : ℕ) : ℚ⟦X⟧ :=
  mk fun j => (n : ℚ) * (oddInput e (p^r*j) : ℚ) / (j : ℚ)

@[simp] theorem highCore_constant (e p n r : ℕ) : constantCoeff (highCore e p n r) = 0 := by
  simp [highCore]

theorem highCore_step (e n r j : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    valGE p (2*((r : ℤ)+1)) (coeff j (highCore e p n (r+1)-highCore e p n r)) := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp [coeff_zero_eq_constantCoeff,valGE]
  simp only [map_sub,highCore,coeff_mk,pow_succ',mul_assoc]
  have he : (n : ℚ)*(oddInput e (p*(p^r*j)) : ℚ)/(j : ℚ) -
      (n : ℚ)*(oddInput e (p^r*j) : ℚ)/(j : ℚ) =
      (n : ℚ)*((oddInput e (p*(p^r*j)) : ℚ)-(oddInput e (p^r*j) : ℚ))*(j : ℚ)⁻¹ := by
    simp only [div_eq_mul_inv]
    ring
  rw [he]
  have hd : p^(r+padicValNat p j) ∣ p^r*j := by
    rw [pow_add]
    exact Nat.mul_dvd_mul_left _ pow_padicValNat_dvd
  have h := oddInput_step (e := e) hp hp3 hd
  have hv : valGE p (-(padicValNat p j : ℤ)) (j : ℚ)⁻¹ := by
    right
    rw [padicValRat.inv, padicValRat.of_nat]
  have hh := valGE_mul (valGE_mul (nat_nonnegative (p := p) n) h) hv
  rw [Nat.cast_add] at hh
  exact valGE_mono (by omega) hh

theorem highCore_log_difference (e n r j : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    valGE p 1 (coeff j (highCore e p n r - C (n : ℚ)*logarithm e)) := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp [coeff_zero_eq_constantCoeff,valGE]
  simp only [map_sub, highCore, coeff_mk, coeff_C_mul, logarithm]
  have he : (n : ℚ)*(oddInput e (p^r*j) : ℚ)/(j : ℚ) -
      (n : ℚ)*((oddInput e j : ℚ)/(j : ℚ)) =
      (n : ℚ)*((oddInput e (p^r*j) : ℚ)-(oddInput e j : ℚ))*(j : ℚ)⁻¹ := by
    simp only [div_eq_mul_inv]
    ring
  rw [he]
  have hv : valGE p (-(padicValNat p j : ℤ)) (j : ℚ)⁻¹ := by
    right
    rw [padicValRat.inv, padicValRat.of_nat]
  exact valGE_mono (by omega) (valGE_mul (valGE_mul (nat_nonnegative (p := p) n)
    (oddInput_iterate (e := e) (j := j) hp hp3 r)) hv)

theorem formalExp_integral_of_positive {f : ℚ⟦X⟧} {u : ℤ}
    (hu : 1 ≤ u) (hf0 : constantCoeff f = 0) (hf : ∀ i, valGE p u (coeff i f))
    (n : ℕ) : valGE p 0 (coeff n (formalExp f)) := by
  have hd := valGE_mono (by omega : 0 ≤ u) (formalExp_sub_one_valGE hu hf0 hf n)
  have h1 : valGE p 0 (coeff n (1 : ℚ⟦X⟧)) := by
    by_cases he : n = 0 <;> simp [coeff_one,he,valGE]
  rw [map_sub] at hd
  have h := valGE_add hd h1
  rwa [sub_add_cancel] at h

theorem formalExp_congr_of_integral {f g : ℚ⟦X⟧} {u : ℤ}
    (hu : 1 ≤ u) (hf0 : constantCoeff f = 0) (hg0 : constantCoeff g = 0)
    (hg : ∀ i, valGE p 0 (coeff i (formalExp g)))
    (h : ∀ i, valGE p u (coeff i (f-g)))
    (n : ℕ) : valGE p u (coeff n (formalExp f - formalExp g)) := by
  have hd0 : constantCoeff (f-g) = 0 := by simp [hf0,hg0]
  have hd : formalExp f = formalExp (f-g)*formalExp g := by
    rw [← formalExp_add hd0 hg0, sub_add_cancel]
  rw [hd, ← sub_one_mul]
  simpa only [add_zero] using coeff_mul_valGE
    (fun i _ => formalExp_sub_one_valGE hu hd0 h i)
    (fun i _ => hg i) (n := n)

theorem highCore_integral (e n r j : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    valGE p 0 (coeff j (formalExp (highCore e p n r))) := by
  let L := C (n : ℚ)*logarithm e
  let d := highCore e p n r - L
  have hL : constantCoeff L = 0 := by simp [L]
  have hd : constantCoeff d = 0 := by simp [d,hL]
  have he : formalExp (highCore e p n r) = formalExp d * formalExp L := by
    rw [← formalExp_add hd hL]
    simp [d]
  rw [he]
  have hpow (j : ℕ) : valGE p 0 (coeff j (formalExp L)) := by
    rw [formalExp_C_nat_mul (logarithm_constant e)]
    simpa only [mul_zero] using coeff_pow_valGE
      (n := j) (u := 0) (fun i _ => exp_integral (p := p) e i) n
  simpa only [add_zero] using coeff_mul_valGE (n := j)
    (fun i _ => formalExp_integral_of_positive (by decide) hd
      (fun k => highCore_log_difference e n r k hp hp3) i)
    (fun i _ => hpow i)


end AperyOdd

namespace AperyOdd

variable {ι : Type*}

open PowerSeries Finset
open scoped PowerSeries Nat
open DeBruijnTernary
  (formalExp formalExp_add formalExp_expand formalExp_constant formalExp_C_nat_mul exp_coeff_sum)
open DeBruijnTernary.PrimeLocal

variable {p : ℕ} [Fact p.Prime]

def lowAlpha (e p n r : ℕ) : ℚ⟦X⟧ :=
  mk fun j => if p^r ∣ j then 0 else alpha e p n r j

def lowBeta (e p n r : ℕ) : ℚ⟦X⟧ :=
  mk fun j => if p^r ∣ j then 0 else beta e p n r j

@[simp] theorem lowAlpha_constant (e p n r : ℕ) : constantCoeff (lowAlpha e p n r) = 0 := by
  simp [lowAlpha]

@[simp] theorem lowBeta_constant (e p n r : ℕ) : constantCoeff (lowBeta e p n r) = 0 := by
  simp [lowBeta]

private theorem oddInput_zero_if_even (e : ℕ) {j : ℕ} (hj : j%2 = 0) :
    oddInput e j = 0 := by simp [oddInput,hj]

omit [Fact p.Prime] in
private theorem alpha_beta_even (e n r j : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hj : j%2 = 0) :
    alpha e p n r j = 0 ∧ beta e p n r j = 0 := by
  constructor
  · simp [alpha,oddInput_zero_if_even e hj]
  · unfold beta
    split_ifs with h
    · obtain ⟨m,rfl⟩ := h
      have hpodd : p%2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      rw [Nat.mul_mod,hpodd,one_mul,Nat.mod_mod] at hj
      simp [Nat.mul_div_cancel_left _ hp.pos,oddInput_zero_if_even e hj]
    · rfl

private theorem two_minimum_indices {s : Finset ι} {a : ι → ℕ} {r : ℕ}
    (hpos : ∀ j ∈ s, a j ≠ 0) (hsum : 0 < ∑ j ∈ s, a j)
    (hdiv : p^r ∣ ∑ j ∈ s, a j) (hlow : ∀ j ∈ s, padicValNat p (a j) < r) :
    2 ≤ s.card := by
  classical
  have hs : s.Nonempty := by
    by_contra! h
    simp [h] at hsum
  obtain ⟨i,hi,hmin⟩ := exists_min_image s (fun j => padicValNat p (a j)) hs
  have ht := hlow i hi
  obtain ⟨j,hj,hji,_⟩ := exists_second_minimum s a hi hpos hmin
    ((pow_dvd_pow p (by omega : padicValNat p (a i)+1 ≤ r)).trans hdiv)
  exact one_lt_card.mpr ⟨j,hj,i,hi,hji⟩

private theorem card_odd_of_all_odd {s : Finset ι} {a : ι → ℕ}
    (ha : ∀ i ∈ s, a i % 2 = 1) (h : (∑ i ∈ s, a i)%2 = 1) :
    s.card % 2 = 1 := by
  have hcast (x : ℕ) (hx : x%2=1) : (x : ZMod 2) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    exact hx
  have he : ((∑ i ∈ s, a i : ℕ) : ZMod 2) = (s.card : ZMod 2) := by
    rw [Nat.cast_sum]
    trans ∑ _i ∈ s, (1 : ZMod 2)
    · exact sum_congr rfl (fun i hi => hcast (a i) (ha i hi))
    · simp
  rw [hcast _ h] at he
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at he
  omega

private theorem factorial_loss {M ε : ℕ} (hp3 : 3 ≤ p) (hM : 2 ≤ M)
    (hε : ε ≤ 1) (hsharp : ε = 1 → 5 ≤ p ∧ 3 ≤ M) :
    (padicValNat p (M !) : ℤ) + ε ≤ (M : ℤ)-2 := by
  have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (show M ≠ 0 by omega)
  have htwo : 2*padicValNat p (M !) ≤ (p-1)*padicValNat p (M !) :=
    Nat.mul_le_mul_right _ (by omega)
  rcases eq_or_ne ε 1 with rfl | hne
  · obtain ⟨hp5,hM3⟩ := hsharp rfl
    have hfour : 4*padicValNat p (M !) ≤ (p-1)*padicValNat p (M !) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · omega

private theorem coefficients_on_range
    {e n r D : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hq : p^r ∣ D)
    {ε : ℕ} (hε : ε ≤ 1) (hsharp : ε = 1 → 5 ≤ p ∧ D%2 = 1) :
    valGE p (2*(r : ℤ)+ε) (coeff D (formalExp (lowAlpha e p n r)) -
      coeff D (formalExp (lowBeta e p n r))) := by
  by_cases hD : D = 0
  · subst D
    simp [coeff_zero_eq_constantCoeff,formalExp_constant, valGE]
  rw [exp_coeff_sum (lowAlpha_constant e p n r), exp_coeff_sum (lowBeta_constant e p n r),
    ← sum_sub_distrib]
  apply valGE_sum
  intro M _
  rw [PowerSeries.coeff_pow, PowerSeries.coeff_pow, mul_sum, mul_sum, ← sum_sub_distrib]
  apply valGE_sum
  intro a ha
  let s := range M
  have hd : ∑ j ∈ s, a j = D := (mem_finsuppAntidiag.mp ha).1
  by_cases hbad : ∃ j ∈ s, p^r ∣ a j ∨ a j%2 = 0
  · obtain ⟨j,hj,hj0⟩ := hbad
    have hα : coeff (a j) (lowAlpha e p n r) = 0 := by
      rcases hj0 with h | h
      · simp [lowAlpha,h]
      · simp [lowAlpha,(alpha_beta_even e n r (a j) hp hp3 h).1]
    have hβ : coeff (a j) (lowBeta e p n r) = 0 := by
      rcases hj0 with h | h
      · simp [lowBeta,h]
      · simp [lowBeta,(alpha_beta_even e n r (a j) hp hp3 h).2]
    rw [prod_eq_zero hj hα,prod_eq_zero hj hβ,mul_zero,sub_zero]
    exact valGE_zero _ _
  · push Not at hbad
    have hpos : ∀ j ∈ s, a j ≠ 0 := fun j hj h => (hbad j hj).1 (h ▸ dvd_zero _)
    have hlow : ∀ j ∈ s, padicValNat p (a j) < r := by
      intro j hj
      by_contra! hh
      exact (hbad j hj).1 ((padicValNat_dvd_iff_le (hpos j hj)).2 hh)
    have h1 : 0 < ∑ j ∈ s, a j := hd.symm ▸ Nat.pos_of_ne_zero hD
    have h2 : p^r ∣ ∑ j ∈ s, a j := hd.symm ▸ hq
    have hM : 2 ≤ M := by
      simpa [s] using two_minimum_indices hpos h1 h2 hlow
    have hM3 : ε=1 → 5 ≤ p ∧ 3 ≤ M := by
      intro h
      obtain ⟨hp5,hDodd⟩ := hsharp h
      have hall : ∀ j ∈ s, a j%2 = 1 := fun j hj => by
        have := (hbad j hj).2
        omega
      have hM_odd : M%2 = 1 := by
        simpa [s] using card_odd_of_all_odd hall (hd.symm ▸ hDodd)
      exact ⟨hp5,by omega⟩
    have hf := factorial_loss hp3 hM hε hM3
    have hΔ := low_tuple_delta (e := e) (n := n) hp hp3 s a hpos h1 h2 hlow
    have hA : (∏ j ∈ range M, coeff (a j) (lowAlpha e p n r)) =
        ∏ j ∈ s, alpha e p n r (a j) := by
      apply prod_congr rfl
      intro j hj
      simp [lowAlpha,(hbad j hj).1]
    have hB : (∏ j ∈ range M, coeff (a j) (lowBeta e p n r)) =
        ∏ j ∈ s, beta e p n r (a j) := by
      apply prod_congr rfl
      intro j hj
      simp [lowBeta,(hbad j hj).1]
    rw [hA,hB,← mul_sub]
    have hinv : valGE p (-(padicValNat p (M !) : ℤ)) (1/(M ! : ℚ)) := by
      right
      rw [one_div,padicValRat.inv,padicValRat.of_nat]
    apply valGE_mono _ (valGE_mul hinv hΔ)
    simp only [s,card_range]
    omega

theorem low_exp_quadratic {e n r D : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hq : p^r ∣ D) :
    valGE p (2*(r : ℤ)) (coeff D (formalExp (lowAlpha e p n r)) -
      coeff D (formalExp (lowBeta e p n r))) := by
  simpa only [Nat.cast_zero,add_zero] using
    coefficients_on_range (e := e) (n := n) hp hp3 hq (ε := 0) (by decide) (by omega)

theorem low_exp_sharp {e n r D : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hD : D%2 = 1) (hq : p^r ∣ D) :
    valGE p (2*(r : ℤ)+1) (coeff D (formalExp (lowAlpha e p n r)) -
      coeff D (formalExp (lowBeta e p n r))) :=
  coefficients_on_range hp (by omega) hq (ε := 1) (by decide) (fun _ => ⟨hp5,hD⟩)

theorem lowAlpha_integral (e n r D : ℕ) :
    valGE p 0 (coeff D (formalExp (lowAlpha e p n r))) := by
  apply formalExp_integral_of_positive (u := 1) (by decide) (lowAlpha_constant e p n r)
  intro j
  simp only [lowAlpha, coeff_mk]
  split_ifs with hd
  · exact valGE_zero _ _
  have hj : j ≠ 0 := fun h => hd (h ▸ dvd_zero _)
  have hv : padicValNat p j < r := by
    by_contra! h
    exact hd ((padicValNat_dvd_iff_le hj).2 h)
  exact valGE_mono (by omega) (alpha_bound hj)


end AperyOdd

namespace AperyOdd

open PowerSeries Finset
open scoped PowerSeries Nat
open DeBruijnTernary
  (formalExp formalExp_add formalExp_expand formalExp_constant formalExp_C_nat_mul exp_coeff_sum)
open DeBruijnTernary.PrimeLocal

variable {p : ℕ} [Fact p.Prime]

private def fullAlpha (e p n r : ℕ) : ℚ⟦X⟧ := mk (alpha e p n r)

private def fullBeta (e p n r : ℕ) : ℚ⟦X⟧ := mk (beta e p n r)

omit [Fact p.Prime] in
private theorem fullAlpha_eq_log (e n r : ℕ) :
    fullAlpha e p n r = C ((n*p^r : ℕ) : ℚ) * logarithm e := by
  ext j
  simp only [fullAlpha,alpha,scale,logarithm,coeff_mk,coeff_C_mul,Nat.cast_mul,Nat.cast_pow,div_eq_mul_inv]
  ring

private theorem fullBeta_eq_expand (e n r : ℕ) :
    fullBeta e p n (r+1) = (fullAlpha e p n r).expand p (Fact.out (p := p.Prime)).ne_zero := by
  have hp := Fact.out (p := p.Prime)
  ext j
  simp only [coeff_expand,fullBeta,fullAlpha,coeff_mk,beta,alpha,scale]
  split_ifs with h
  · obtain ⟨m,rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ hp.pos,Nat.cast_mul,pow_succ]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
  · rfl

private theorem alpha_at_multiple (e n r j : ℕ) :
    alpha e p n r (p^r*j) = coeff j (highCore e p n r) := by
  simp only [alpha,scale,highCore,coeff_mk,Nat.cast_mul,Nat.cast_pow]
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast hj
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
  field_simp

private theorem beta_at_multiple (e n r j : ℕ) :
    beta e p n (r+1) (p^(r+1)*j) = coeff j (highCore e p n r) := by
  have h := congrArg (coeff (p*(p^r*j))) (fullBeta_eq_expand (p := p) e n r)
  rw [coeff_expand_mul] at h
  rw [pow_succ',mul_assoc]
  simp only [fullBeta,fullAlpha,coeff_mk] at h
  rw [h]
  exact alpha_at_multiple e n r j

private theorem fullAlpha_split (e n r : ℕ) :
    fullAlpha e p n r =
      (highCore e p n r).expand (p^r) (pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero)
         + lowAlpha e p n r := by
  ext j
  simp only [fullAlpha,map_add,coeff_expand,lowAlpha,coeff_mk]
  split_ifs with hd
  · rw [← alpha_at_multiple, Nat.mul_div_cancel' hd,add_zero]
  · simp

private theorem fullBeta_split (e n r : ℕ) :
    fullBeta e p n (r+1) =
      (highCore e p n r).expand (p^(r+1)) (pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero)
        + lowBeta e p n (r+1) := by
  ext j
  simp only [fullBeta,map_add,coeff_expand,lowBeta,coeff_mk]
  split_ifs with hd
  · rw [← beta_at_multiple, Nat.mul_div_cancel' hd,add_zero]
  · simp

private theorem convolution_at_multiple {H A B : ℚ⟦X⟧} {q d : ℕ} {v : ℤ}
    (hq : q ≠ 0) (hd : q ∣ d)
    (hH : ∀ i, valGE p 0 (coeff i H))
    (hAB : ∀ j, q ∣ j → valGE p v (coeff j (A-B))) :
    valGE p v (coeff d (H.expand q hq*(A-B))) := by
  rw [coeff_mul]
  apply valGE_sum
  intro ij hij
  have ht := mem_antidiagonal.mp hij
  rw [coeff_expand]
  split_ifs with hi
  · have hj : q ∣ ij.2 := by
      rw [← ht] at hd
      exact (Nat.dvd_add_iff_right hi).2 hd
    simpa only [zero_add] using valGE_mul (hH _) (hAB _ hj)
  · simp [valGE]

private theorem full_exp_quadratic (e n r D : ℕ)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hD : p^(r+1) ∣ D) :
    valGE p (2*((r : ℤ)+1)) (coeff D
      (formalExp (fullAlpha e p n (r+1)) - formalExp (fullBeta e p n (r+1)))) := by
  let q := p^(r+1)
  have hq : q ≠ 0 := pow_ne_zero _ hp.ne_zero
  let a := highCore e p n (r+1)
  let b := highCore e p n r
  let f := lowAlpha e p n (r+1)
  let g := lowBeta e p n (r+1)
  have ha : constantCoeff a = 0 := highCore_constant _ _ _ _
  have hb : constantCoeff b = 0 := highCore_constant _ _ _ _
  have hf : constantCoeff f = 0 := lowAlpha_constant _ _ _ _
  have hg : constantCoeff g = 0 := lowBeta_constant _ _ _ _
  rw [fullAlpha_split,fullBeta_split]
  change valGE p _ (coeff D (formalExp (a.expand q hq+f)-formalExp (b.expand q hq+g)))
  rw [formalExp_add (by simp [ha]) hf, formalExp_add (by simp [hb]) hg,
    ← formalExp_expand ha,← formalExp_expand hb]
  let A := formalExp a
  let B := formalExp b
  let F := formalExp f
  let G := formalExp g
  have he : A.expand q hq*F-B.expand q hq*G =
      (A-B).expand q hq*F+B.expand q hq*(F-G) := by
    rw [map_sub]
    ring
  change valGE p _ (coeff D (A.expand q hq*F-B.expand q hq*G))
  rw [he,map_add]
  apply valGE_add
  · have hv (j : ℕ) : valGE p (2*((r : ℤ)+1)) (coeff j ((A-B).expand q hq)) := by
      rw [coeff_expand]
      split
      · exact formalExp_congr_of_integral (by omega) ha hb
          (fun i => highCore_integral e n r i hp hp3)
          (fun i => highCore_step e n r i hp hp3) _
      · exact valGE_zero _ _
    simpa only [add_zero] using coeff_mul_valGE (n := D)
      (fun i _ => hv i) (fun j _ => lowAlpha_integral (p := p) e n (r+1) j)
  · refine convolution_at_multiple hq hD (fun j => highCore_integral e n r j hp hp3) (fun j hj => ?_)
    have h := low_exp_quadratic (e := e) (n := n) hp hp3 hj
    simpa only [F,G,f,g,Nat.cast_add,Nat.cast_one,map_sub] using h

private theorem coeff_at_first_dilation {H L : ℚ⟦X⟧} {q : ℕ} (hq : q ≠ 0)
    (hH : constantCoeff H = 1) (hL : constantCoeff L = 1) :
    coeff q (H.expand q hq*L) = coeff q L + coeff 1 H := by
  rw [coeff_mul]
  let s := antidiagonal q
  let w : ℕ×ℕ → ℚ := fun ij => coeff ij.1 (H.expand q hq)*coeff ij.2 L
  change ∑ ij ∈ s,w ij = _
  have h0 : (0,q) ∈ s := mem_antidiagonal.mpr (zero_add _)
  have h1 : (q,0) ∈ s.erase (0,q) := by
    apply mem_erase.mpr
    refine ⟨?_,mem_antidiagonal.mpr (add_zero _)⟩
    intro h
    exact hq (congrArg Prod.fst h)
  rw [← sum_erase_add s w h0,sum_eq_single (q,0)]
  · have he : coeff q (H.expand q hq) = coeff 1 H := by
      simpa only [mul_one] using coeff_expand_mul q hq H 1
    simp only [w,he,coeff_zero_eq_constantCoeff,constantCoeff_expand,hH,hL,mul_one,one_mul]
    exact add_comm _ _
  · intro ij hij hne
    have hm := mem_antidiagonal.mp (mem_erase.mp hij).2
    have hk := (mem_erase.mp hij).1
    have hz : ¬q ∣ ij.1 := by
      intro hd
      have hpos : 0 < ij.1 := by
        by_contra! h
        apply hk
        apply Prod.ext <;> omega
      have hbound := Nat.le_of_dvd hpos hd
      apply hne
      apply Prod.ext <;> omega
    simp [w,coeff_expand_of_not_dvd q hq H hz]
  · exact fun h => (h h1).elim

private theorem exp_coeff_one {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    coeff 1 (formalExp f) = coeff 1 f := by
  rw [exp_coeff_sum hf]
  simp [Finset.sum_range_succ]

private theorem full_exp_sharp (e r : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    valGE p (2*((r : ℤ)+1)+1) (coeff (p^(r+1))
      (formalExp (fullAlpha e p 1 (r+1)) - formalExp (fullBeta e p 1 (r+1)))) := by
  let q := p^(r+1)
  have hq : q ≠ 0 := pow_ne_zero _ hp.ne_zero
  let a := highCore e p 1 (r+1)
  let b := highCore e p 1 r
  let f := lowAlpha e p 1 (r+1)
  let g := lowBeta e p 1 (r+1)
  have ha : constantCoeff a = 0 := highCore_constant _ _ _ _
  have hb : constantCoeff b = 0 := highCore_constant _ _ _ _
  have hf : constantCoeff f = 0 := lowAlpha_constant _ _ _ _
  have hg : constantCoeff g = 0 := lowBeta_constant _ _ _ _
  rw [fullAlpha_split,fullBeta_split]
  change valGE p _ (coeff q (formalExp (a.expand q hq+f)-formalExp (b.expand q hq+g)))
  rw [formalExp_add (by simp [ha]) hf,formalExp_add (by simp [hb]) hg,
    ← formalExp_expand ha,← formalExp_expand hb,map_sub,
    coeff_at_first_dilation hq (formalExp_constant ha) (formalExp_constant hf),
    coeff_at_first_dilation hq (formalExp_constant hb) (formalExp_constant hg),
    exp_coeff_one ha,exp_coeff_one hb]
  rw [show coeff q (formalExp f)+coeff 1 a-(coeff q (formalExp g)+coeff 1 b) =
    (coeff q (formalExp f)-coeff q (formalExp g))+(coeff 1 a-coeff 1 b) by ring]
  apply valGE_add
  · have hodd : q%2 = 1 := Nat.odd_iff.mp ((hp.odd_of_ne_two (by omega)).pow)
    simpa only [f,g,Nat.cast_add,Nat.cast_one] using
      low_exp_sharp (e := e) (n := 1) hp hp5 hodd (dvd_refl q)
  · change valGE p _ (coeff 1 (highCore e p 1 (r+1))-coeff 1 (highCore e p 1 r))
    simpa [highCore] using oddInput_pure_step (e := e) (r := r) hp hp5

private theorem sequence_step_eq_coeff (e n r : ℕ) :
    sequence e (n*p^(r+1))-sequence e (n*p^r) =
      coeff (n*p^(r+1)) (formalExp (fullAlpha e p n (r+1)) -
        formalExp (fullBeta e p n (r+1))) := by
  have hp := Fact.out (p := p.Prime)
  have he (f : ℚ⟦X⟧) :
      coeff (n*p^(r+1)) (f.expand p hp.ne_zero) = coeff (n*p^r) f := by
    rw [show n*p^(r+1)=p*(n*p^r) by rw [pow_succ']; ring, coeff_expand_mul]
  rw [map_sub,fullBeta_eq_expand,← formalExp_expand (by simp [fullAlpha_eq_log]),
     he,fullAlpha_eq_log,fullAlpha_eq_log,formalExp_C_nat_mul (logarithm_constant e),
     formalExp_C_nat_mul (logarithm_constant e)]
  rfl

private theorem integer_witness_of_valGE {e i j k : ℕ}
    (h : valGE p (k : ℤ) (sequence e i-sequence e j)) :
    ∃ m : ℤ, sequence e i-sequence e j = (p : ℚ)^k*(m : ℚ) := by
  obtain ⟨a,ha⟩ := sequence_integral e i
  obtain ⟨b,hb⟩ := sequence_integral e j
  rw [ha,hb,← Int.cast_sub] at h ⊢
  rcases eq_or_ne (a-b) 0 with hz | hz
  · simp [hz]
  have hq : ((a-b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hz
  have hval := h.resolve_left hq
  have hn : (a-b).natAbs ≠ 0 := fun he => hz (Int.natAbs_eq_zero.mp he)
  rw [padicValRat.of_int,padicValInt] at hval
  have hd := (padicValNat_dvd_iff_le hn).2 (by exact_mod_cast hval)
  have hd' : (p : ℤ)^k ∣ a-b := by
    apply Int.dvd_natAbs.mp
    exact_mod_cast hd
  obtain ⟨m,hm⟩ := hd'
  exact ⟨m,by exact_mod_cast hm⟩

/-- The full quadratic tower for both odd exponential sequences. -/
theorem quadratic_congruence (e n r : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hr : 0 < r) :
    ∃ m : ℤ, sequence e (n*p^r)-sequence e (n*p^(r-1)) = (p : ℚ)^(2*r)*(m : ℚ) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simp only [Nat.succ_sub_one]
  apply integer_witness_of_valGE
  rw [sequence_step_eq_coeff]
  simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_succ] using
    full_exp_quadratic e n r (n*p^(r+1)) hp hp3 (dvd_mul_left _ _)

/-- The extra power at consecutive powers of primes at least five. -/
theorem pure_power_congruence (e r : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 0 < r) :
    ∃ m : ℤ, sequence e (p^r)-sequence e (p^(r-1)) = (p : ℚ)^(2*r+1)*(m : ℚ) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simp only [Nat.succ_sub_one]
  apply integer_witness_of_valGE
  have he := sequence_step_eq_coeff (p := p) e 1 r
  simp only [one_mul] at he
  rw [he]
  simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,Nat.cast_succ] using
    full_exp_sharp e r hp hp5


end AperyOdd

namespace AperyOdd

open PowerSeries
open scoped PowerSeries
open DeBruijnTernary (formalExp formalExp_add formalExp_constant)

private def baseLog (e : ℕ) : ℚ⟦X⟧ := mk fun j => (number e j : ℚ)/(j : ℚ)

private noncomputable def reflectedLog (e : ℕ) : ℚ⟦X⟧ := mk fun j => (-1 : ℚ)^j * coeff j (baseLog e)

private theorem odd_log_identity (e : ℕ) :
    logarithm e = baseLog e-reflectedLog e := by
  ext j
  simp only [logarithm,baseLog,reflectedLog,oddInput,map_sub,coeff_mk]
  by_cases h : j%2 = 1
  · rw [if_pos h,(Nat.odd_iff.mpr h).neg_one_pow,Nat.cast_mul,Nat.cast_ofNat]
    ring
  · have he : Even j := Nat.even_iff.mpr (by omega)
    rw [if_neg h,he.neg_one_pow,Nat.cast_zero,zero_div,one_mul,sub_self]

/-- The odd logarithm gives the exact ratio of the two source series. -/
theorem exp_odd_log_identity (e : ℕ) :
    formalExp (logarithm e) = formalExp (baseLog e)*(formalExp (reflectedLog e))⁻¹ := by
  have hL : constantCoeff (baseLog e) = 0 := by simp [baseLog]
  have hR : constantCoeff (reflectedLog e) = 0 := by
    simp [reflectedLog,coeff_zero_eq_constantCoeff,hL]
  have hn : constantCoeff (-reflectedLog e) = 0 := by simp [hR]
  have h₀ : formalExp (0 : ℚ⟦X⟧) = 1 :=
    (subst_zero_eq_C_constantCoeff (f := exp ℚ)).trans (by simp)
  have hd : formalExp (reflectedLog e)*formalExp (-reflectedLog e) = 1 := by
    rw [← formalExp_add hR hn,add_neg_cancel,h₀]
  have hc : constantCoeff (formalExp (reflectedLog e)) ≠ 0 := by simp [formalExp_constant hR]
  have hi : formalExp (-reflectedLog e) = (formalExp (reflectedLog e))⁻¹ := by
    apply mul_left_cancel₀ (show formalExp (reflectedLog e) ≠ 0 by
      intro h
      exact hc (by rw [h,map_zero]))
    exact hd.trans ((formalExp (reflectedLog e)).mul_inv_cancel hc).symm
  rw [odd_log_identity,sub_eq_add_neg,formalExp_add hL hn,hi]

theorem a362722_eq_sequence (n : ℕ) : OMA.S_oeis_a362722.a n = sequence 1 n := by
  have hL : OMA.S_oeis_a362722.L = baseLog 1 := by
    ext j
    by_cases hj : j = 0 <;>
      simp [OMA.S_oeis_a362722.L,OMA.S_oeis_a362722.apery,baseLog,number,term,hj]
  have hR : OMA.S_oeis_a362722.Lneg = reflectedLog 1 := by
    ext j
    simp [OMA.S_oeis_a362722.Lneg,reflectedLog,hL]
  unfold OMA.S_oeis_a362722.a OMA.S_oeis_a362722.E OMA.S_oeis_a362722.Eneg sequence
  rw [hL,hR,exp_odd_log_identity]

end AperyOdd

open AperyOdd in
theorem OMA.solution : type_of% @OMA.S_oeis_a362722.main := by
  refine ⟨?_,?_,?_⟩
  · intro p hp hp5 r hr
    have : Fact p.Prime := ⟨hp⟩
    simpa only [a362722_eq_sequence] using pure_power_congruence 1 r hp hp5 hr
  · intro p hp hp3 n hn
    have : Fact p.Prime := ⟨hp⟩
    simpa [a362722_eq_sequence] using quadratic_congruence 1 n 1 hp hp3 (by decide)
  · intro p hp hp3 n hn r hr
    have : Fact p.Prime := ⟨hp⟩
    simpa only [a362722_eq_sequence] using quadratic_congruence 1 n r hp hp3 (by omega)
