import OMAStatements.S_mo_105403
import Mathlib

open Finset MvPolynomial OMA.S_mo_105403

private theorem mass_sum (n : ℕ) (q : Fin n → ℕ) (P : Fin n → Fin n → ℝ)
    (hP : ∀ i, ∑ j, P i j = 1) :
    (∑ f : Active q → Fin n, routeMass q P f) = 1 := by
  classical
  unfold routeMass
  rw [← Fintype.prod_sum]
  simp [hP]
private theorem prod_mono {ι σ : Type} [DecidableEq ι] [DecidableEq σ]
    (s : Finset ι) (d : ι → σ →₀ ℕ) (c : ι → ℝ) :
    (∏ i ∈ s, monomial (d i) (c i)) = monomial (∑ i ∈ s, d i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih, monomial_mul]

private theorem pgf_eq (n : ℕ) (q : Fin n → ℕ) (P : Fin n → Fin n → ℝ) :
    stepPGF q P = ∑ f : Active q → Fin n, monomial (routeNext q f) (routeMass q P f) := by
  classical
  unfold stepPGF routeNext routeMass
  rw [Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f hf
  rw [prod_mono, monomial_mul]
  simp

private theorem pgf_coeff (n : ℕ) (q : Fin n → ℕ) (P : Fin n → Fin n → ℝ)
    (s : Fin n →₀ ℕ) : (stepPGF q P).coeff s = transition q P s := by
  classical
  rw [pgf_eq]
  simp [transition, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_filter]
private theorem marginal (n : ℕ) (q : Fin n → ℕ) (P : Fin n → Fin n → ℝ)
    (hP : ∀ i, ∑ j, P i j = 1) (i : Active q) (j : Fin n) :
    (∑ f : Active q → Fin n, (if f i = j then (1 : ℝ) else 0) * routeMass q P f) = P i.val j := by
  classical
  unfold routeMass
  calc
    _ = ∑ f : Active q → Fin n, ∏ a : Active q,
        (if a = i then (if f a = j then (1 : ℝ) else 0) else 1) * P a.val (f a) := by
          apply Finset.sum_congr rfl
          intro f hf
          rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
    _ = ∏ a : Active q, ∑ b : Fin n,
        (if a = i then (if b = j then (1 : ℝ) else 0) else 1) * P a.val b := by
          rw [Fintype.prod_sum]
    _ = ∏ a : Active q, (if a = i then P i.val j else 1) := by
          apply Finset.prod_congr rfl
          intro a ha
          by_cases h : a = i
          · subst a; simp
          · simp [h, hP]
    _ = P i.val j := by simp
private theorem mean_eq (n : ℕ) (q : Fin n → ℕ) (P : Fin n → Fin n → ℝ)
    (hP : ∀ i, ∑ j, P i j = 1) (j : Fin n) :
    mean q P j = ((q j - 1 : ℕ) : ℝ) + ∑ i : Active q, P i.val j := by
  classical
  unfold mean routeNext
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp_rw [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, mass_sum n q P hP, mul_one, remainder,
    Finsupp.onFinset_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simpa only [ite_mul, one_mul, zero_mul] using marginal n q P hP i j
theorem OMA.solution : type_of% @OMA.S_mo_105403.main := by
  intro n q P hnonneg hP
  classical
  refine ⟨?_, mass_sum n q P hP, mean_eq n q P hP⟩
  intro s
  refine ⟨pgf_coeff n q P s, ?_⟩
  unfold transition routeMass
  exact Finset.sum_nonneg fun f _ => Finset.prod_nonneg fun i _ => hnonneg i.val (f i)