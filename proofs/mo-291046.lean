import OMAStatements.S_mo_291046

section
open Polynomial Finset
open scoped BigOperators
namespace OMA.S_mo_291046
noncomputable section

lemma gegen_zero (a : ℂ) : gegen a 0 = 1 := by simp [gegen,weight,rising]

lemma leading_ne_zero {a : ℂ} (ha : ∀ i : ℕ, a+i≠0) (n : ℕ) :
    weight a n 0 ≠ 0 := by
  simp only [weight, pow_zero, one_mul, add_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
  exact div_ne_zero (mul_ne_zero (by norm_num) (prod_ne_zero_iff.mpr fun i _ => ha i))
    (by exact_mod_cast n.factorial_ne_zero)

lemma transform (a : ℂ) (L : ℂ[X] →ₗ[ℂ] ℂ) (n : ℕ) :
    L (gegen a n) = ∑ j ∈ range (n/2+1), weight a (n-2*j) j * L (X^(n-2*j)) := by
  simp [gegen, map_sum]

theorem recover_moments {a : ℂ} (ha : ∀ i : ℕ, a+i≠0)
    (L : ℂ[X] →ₗ[ℂ] ℂ) (n : ℕ) :
    recover a (fun k => L (gegen a k)) n = L (X^n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [recover, gegen_zero, pow_zero]
    | succ n =>
      rw [recover, transform, sum_range_succ']
      simp only [Nat.mul_zero, Nat.sub_zero]
      have step (j : ℕ) := ih (n+1-2*(j+1)) (by omega)
      simp_rw [step]
      field_simp [leading_ne_zero ha]
      ring

theorem extract_correct {a : ℂ} (ha : ∀ i : ℕ, a+i≠0) (b : ℂ)
    (L : ℂ[X] →ₗ[ℂ] ℂ) (n : ℕ) :
    extract a b (fun k => L (gegen a k)) n = L (gegen b n) := by
  rw [extract, transform]
  simp_rw [recover_moments ha]

end
end OMA.S_mo_291046
end

section
open Polynomial Finset
open scoped BigOperators
namespace OMA.S_mo_291046
noncomputable section

private lemma scalarIdentity (a : ℂ) (m j : ℕ) :
    ((-1)^(m+j)*rising a (m+j)/((m+j).factorial:ℂ)) *
      ((-2)^m*((m+j).choose j:ℂ)) = weight a m j := by
  have e : ((m+j).choose j:ℂ)*(j.factorial:ℂ)*(m.factorial:ℂ) =
      ((m+j).factorial:ℂ) := by
    exact_mod_cast (by simpa using (Nat.choose_mul_factorial_mul_factorial (n:=m+j) (k:=j) (by omega)) :
      (m+j).choose j * j.factorial * m.factorial = (m+j).factorial)
  have sign : (-1:ℂ)^(m+j) * (-2)^m = (-1)^j*2^m := by
    rw [pow_add,mul_right_comm,←mul_pow]
    norm_num
    ring
  unfold weight
  have fj : (j.factorial:ℂ)≠0 := by exact_mod_cast j.factorial_ne_zero
  have fm : (m.factorial:ℂ)≠0 := by exact_mod_cast m.factorial_ne_zero
  have fn : ((m+j).factorial:ℂ)≠0 := by exact_mod_cast (m+j).factorial_ne_zero
  calc
    _ = (((-1:ℂ)^(m+j)*(-2)^m)*rising a (m+j)) *
        (((m+j).choose j:ℂ)/((m+j).factorial:ℂ)) := by ring
    _ = _ := by
      rw [sign]
      have comb : ((m+j).choose j:ℂ)/((m+j).factorial:ℂ) =
          1/((m.factorial:ℂ)*j.factorial) := by
        apply (div_eq_div_iff fn (mul_ne_zero fm fj)).mpr
        simpa only [one_mul,mul_assoc,mul_comm (m.factorial:ℂ) (j.factorial:ℂ)] using e
      rw [comb]
      ring

lemma jetTerm_coeff (a : ℂ) (m j : ℕ) : (jetTerm a (m+j)).coeff (m+2*j) =
    weight a m j • (X^m:ℂ[X]) := by
  rw [jetTerm,coeff_C_mul,show m+2*j=j+(m+j) by omega,coeff_X_pow_mul,coeff_X_add_C_pow,
    show m+j-j=m by omega,mul_pow,←map_pow,←C_eq_natCast,smul_eq_C_mul,←scalarIdentity]
  simp only [map_mul]
  ring

lemma jetTerm_zero (a : ℂ) {n k : ℕ} (hk : k≤n) (hn : 2*k<n) :
    (jetTerm a k).coeff n=0 := by
  rw [jetTerm,coeff_C_mul,coeff_X_pow_mul',if_pos hk,coeff_X_add_C_pow,
    Nat.choose_eq_zero_of_lt (by omega : k<n-k)]
  simp

theorem kernel_coefficient (a : ℂ) (n : ℕ) : (kernelJet a n).coeff n = gegen a n := by
  rw [kernelJet,finsetSum_coeff,←sum_flip,gegen]
  symm
  apply Finset.sum_subset_zero_on_sdiff (by apply range_mono; omega)
  · intro j hj
    obtain ⟨hi,lo⟩ := mem_sdiff.mp hj
    simp only [mem_range,not_lt] at hi lo
    exact jetTerm_zero a (by omega) (by omega)
  · intro j hj
    have hj' := mem_range.mp hj
    have eq1 : n-j=(n-2*j)+j := by omega
    have eq2 : (n-2*j)+2*j=n := by omega
    have term := jetTerm_coeff a (n-2*j) j
    rw [eq2,←eq1] at term
    exact term.symm

end
end OMA.S_mo_291046
end

section
open Polynomial Finset
open scoped BigOperators
namespace OMA.S_mo_291046
noncomputable section

lemma rising_succ_right (a : ℂ) (n : ℕ) :
    rising a (n+1) = rising a n * (a+n) := by
  simp [rising, prod_range_succ]

lemma rising_succ_left (a : ℂ) (n : ℕ) :
    a * rising (a+1) n = rising a (n+1) := by
  unfold rising
  rw [prod_range_succ']
  simp only [Nat.cast_succ, Nat.cast_zero,add_zero]
  rw [mul_comm]
  congr 1
  apply prod_congr rfl
  intro i _
  ring

lemma weight_top (a : ℂ) (m : ℕ) :
    ((m:ℂ)+a) * weight a m 0 = a * weight (a+1) m 0 := by
  unfold weight
  simp only [pow_zero,one_mul, Nat.add_zero, Nat.factorial_zero,Nat.cast_one,mul_one]
  have h := (rising_succ_left a m).trans (rising_succ_right a m)
  linear_combination -((2:ℂ)^m/(m.factorial:ℂ)) * h

lemma weight_lower (a : ℂ) (m j : ℕ) :
    ((m:ℂ)+2*((j:ℂ)+1)+a) * weight a m (j+1) =
      a * (weight (a+1) m (j+1) - weight (a+1) m j) := by
  have h1 := rising_succ_left a (m+j)
  have h2 := (rising_succ_left a (m+j+1)).trans (rising_succ_right a (m+j+1))
  have h3 : (j:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
  unfold weight
  simp only [Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ] at *
  have fm : (m.factorial:ℂ)≠0 := by exact_mod_cast m.factorial_ne_zero
  have fj : (j.factorial:ℂ)≠0 := by exact_mod_cast j.factorial_ne_zero
  field_simp [fm,fj,h3]
  ring_nf at h1 h2 ⊢
  grind

lemma split_row (a : ℂ) (n : ℕ) :
    gegen a (n+2) = weight a (n+2) 0 • (X^(n+2):ℂ[X]) +
      ∑ j ∈ range (n/2+1), weight a (n-2*j) (j+1) • (X^(n-2*j):ℂ[X]) := by
  unfold gegen
  rw [show (n+2)/2+1 = (n/2+1)+1 by omega, sum_range_succ',add_comm]
  simp only [Nat.mul_zero,Nat.sub_zero]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [show n+2-2*(j+1)=n-2*j by omega]

theorem adjacent (a : ℂ) (n : ℕ) :
    ((n+2:ℕ)+a) • gegen a (n+2) = a • (gegen (a+1) (n+2) - gegen (a+1) n) := by
  rw [split_row,split_row,gegen,add_sub_assoc,←sum_sub_distrib,
    smul_add,smul_add,Finset.smul_sum,Finset.smul_sum]
  congr 1
  · simp only [smul_smul,weight_top]
  · apply sum_congr rfl
    intro j hj
    rw [←sub_smul,smul_smul,smul_smul]
    have e : (n+2:ℕ) = (n-2*j)+2*(j+1) := by have := mem_range.mp hj; omega
    have ee : ((n+2:ℕ):ℂ) = (n-2*j:ℕ) + 2*((j:ℂ)+1) := by exact_mod_cast e
    rw [ee,weight_lower]

theorem adjacent_after_linear (a : ℂ) (L : ℂ[X] →ₗ[ℂ] ℂ) (n : ℕ) :
    (((n+2:ℕ):ℂ)+a)*L (gegen a (n+2)) =
      a*(L (gegen (a+1) (n+2)) - L (gegen (a+1) n)) := by
  simpa using congrArg L (adjacent a n)

end
end OMA.S_mo_291046
end

theorem OMA.solution : type_of% @OMA.S_mo_291046.main := by
  intro a ha b L n
  refine ⟨OMA.S_mo_291046.kernel_coefficient a n, ?_, OMA.S_mo_291046.adjacent_after_linear b L n⟩
  simp_rw [OMA.S_mo_291046.kernel_coefficient]
  exact OMA.S_mo_291046.extract_correct ha b L n
