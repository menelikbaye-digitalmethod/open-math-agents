import FormalConjectures.OEIS.«115257»
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Field.ZMod

-- Credit: @perturbedmuffin

/-!
The reciprocal polynomials are monic and integral. A monic factor over
the integers stays monic of exactly the same degree over each finite
field. A different prime may be used to eliminate each candidate
degree. This allows the modular polynomials themselves to be reducible.
-/

namespace OMA.R_OeisA115257_conjecture_R2

open Polynomial

private noncomputable def truncate {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), C (a k) * X ^ k

private def integerCoeff (catalanWeight : Bool) (k : ℕ) : ℤ :=
  if catalanWeight then (Nat.centralBinom k : ℤ) * (catalan k : ℤ)
  else (Nat.centralBinom k : ℤ) ^ 2

private noncomputable def reciprocal (catalanWeight : Bool) (n : ℕ) : ℤ[X] :=
  truncate (fun k => integerCoeff catalanWeight (n - k)) n

private def excludesOverPrime (f : ℤ[X]) (d : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∀ g : (ZMod p)[X], g.Monic → g.natDegree = d →
    ¬ g ∣ f.map (Int.castRingHom (ZMod p))

private theorem coeff_truncate {R : Type*} [Semiring R] (a : ℕ → R) (n i : ℕ) :
    (truncate a n).coeff i = if i ≤ n then a i else 0 := by
  classical
  rw [truncate, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

private theorem degree_truncate {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ)
    (hn : a n ≠ 0) : (truncate a n).natDegree = n := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_truncate, if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    simp [coeff_truncate, hn]

private theorem coeff_at_zero (q : Bool) : integerCoeff q 0 = 1 := by
  cases q <;> norm_num [integerCoeff, catalan_zero, Nat.centralBinom]

private theorem coeff_ne_zero (q : Bool) (k : ℕ) : integerCoeff q k ≠ 0 := by
  have hbin := Nat.centralBinom_ne_zero k
  have hcat : catalan k ≠ 0 := by
    intro h
    have hh := succ_mul_catalan_eq_centralBinom k
    simp [h] at hh
    exact hbin hh.symm
  cases q <;> simp [integerCoeff, hbin, hcat]

private theorem reciprocal_degree (q : Bool) (n : ℕ) : (reciprocal q n).natDegree = n :=
  degree_truncate _ _ (by simp [coeff_at_zero])

private theorem reciprocal_monic (q : Bool) (n : ℕ) : (reciprocal q n).Monic := by
  unfold Monic
  rw [leadingCoeff, reciprocal_degree, reciprocal, coeff_truncate]
  simp [coeff_at_zero]

private theorem q_coeff (k : ℕ) :
    ((integerCoeff true k : ℤ) : ℚ) = (Nat.centralBinom k : ℚ) ^ 2 / ((k : ℚ) + 1) := by
  have h : ((k : ℚ) + 1) * (catalan k : ℚ) = (Nat.centralBinom k : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom k
  simp only [integerCoeff, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
  apply (eq_div_iff (by positivity : (k : ℚ) + 1 ≠ 0)).mpr
  linear_combination (Nat.centralBinom k : ℚ) * h

private theorem family_eq (q : Bool) (n : ℕ) :
    truncate (fun k => (integerCoeff q k : ℚ)) n =
      if q then OeisA115257.polyQ n else OeisA115257.polyP n := by
  cases q
  · simp [truncate, integerCoeff, OeisA115257.polyP]
  · simp [truncate, q_coeff, OeisA115257.polyQ]

-- The Gauss and reversal transfers are also used in the first reduction.
private theorem reverse_eq (q : Bool) (n : ℕ) :
    (truncate (fun k => (integerCoeff q k : ℚ)) n).reverse =
      (reciprocal q n).map (Int.castRingHom ℚ) := by
  ext i
  have hdeg := degree_truncate (fun k => (integerCoeff q k : ℚ)) n
    (by exact_mod_cast coeff_ne_zero q n)
  rw [coeff_reverse, hdeg, coeff_map, reciprocal,
    coeff_truncate (fun k => integerCoeff q (n - k)) n i]
  by_cases hi : i ≤ n
  · rw [revAt_le hi, coeff_truncate, if_pos (by omega), if_pos hi]
    rfl
  · rw [if_neg hi, map_zero, revAt_eq_self_of_lt (Nat.lt_of_not_ge hi), coeff_truncate, if_neg hi]

private theorem irreducible_of_reverse {f : ℚ[X]} (h0 : f.coeff 0 ≠ 0)
    (hirr : Irreducible f.reverse) : Irreducible f := by
  rw [irreducible_iff] at hirr ⊢
  constructor
  · intro hu
    have he := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu)
    rw [he, reverse_C] at hirr
    exact hirr.1 (isUnit_C.mpr (IsUnit.mk0 _ h0))
  · intro a b hab
    have h0' : a.coeff 0 * b.coeff 0 ≠ 0 := by rwa [hab, mul_coeff_zero] at h0
    have ha : a.coeff 0 ≠ 0 := left_ne_zero_of_mul h0'
    have hb : b.coeff 0 ≠ 0 := right_ne_zero_of_mul h0'
    have hh : f.reverse = a.reverse * b.reverse := by rw [hab, reverse_mul_of_domain]
    rcases hirr.2 hh with h | h
    · left
      have hdeg := natDegree_eq_zero_of_isUnit h
      rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr ha), Nat.sub_zero] at hdeg
      rw [eq_C_of_natDegree_eq_zero hdeg, isUnit_C]
      exact IsUnit.mk0 _ ha
    · right
      have hdeg := natDegree_eq_zero_of_isUnit h
      rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr hb), Nat.sub_zero] at hdeg
      rw [eq_C_of_natDegree_eq_zero hdeg, isUnit_C]
      exact IsUnit.mk0 _ hb

private theorem prove_family (q : Bool) (n : ℕ) (hn : 1 ≤ n)
    (cert : ∀ d : ℕ, 0 < d → d ≤ n / 2 → excludesOverPrime (reciprocal q n) d) :
    Irreducible (if q then OeisA115257.polyQ n else OeisA115257.polyP n) := by
  have hm := reciprocal_monic q n
  have hne : reciprocal q n ≠ 1 := by
    intro h
    have hd := reciprocal_degree q n
    rw [h, natDegree_one] at hd
    omega
  have hirr : Irreducible (reciprocal q n) := by
    rw [hm.irreducible_iff_lt_natDegree_lt hne]
    intro g hg hd hdiv
    rw [reciprocal_degree] at hd
    obtain ⟨hp, hhalf⟩ := Finset.mem_Ioc.mp hd
    obtain ⟨p, hpr, forbid⟩ := cert g.natDegree hp hhalf
    let : Fact p.Prime := ⟨hpr⟩
    let mapTo := Int.castRingHom (ZMod p)
    apply forbid (g.map mapTo) (hg.map mapTo) (hg.natDegree_map mapTo)
    obtain ⟨h, hh⟩ := hdiv
    exact ⟨h.map mapTo, by rw [hh, Polynomial.map_mul]⟩
  rw [← family_eq]
  apply irreducible_of_reverse (by simp [coeff_truncate, coeff_at_zero])
  rw [reverse_eq]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hirr

/-- For each proper smaller degree, a finite-field certificate excludes
that degree for the squared-binomial reciprocal. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ d : ℕ, 0 < d → d ≤ n / 2 →
  excludesOverPrime (reciprocal false n) d

/-- The corresponding certificates for the Catalan-weighted reciprocal. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ d : ℕ, 0 < d → d ≤ n / 2 →
  excludesOverPrime (reciprocal true n) d

theorem main : H1 → H2 → type_of% @OeisA115257.conjecture := by
  intro hP hQ n hn
  exact ⟨prove_family false n hn (hP n hn), prove_family true n hn (hQ n hn)⟩

end OMA.R_OeisA115257_conjecture_R2
