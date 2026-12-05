import OMAStatements.S_mo_298479

namespace OMA.P_mo_298479

open OMA.S_mo_298479

/-- Integer-valued inner sum of the left-hand side of the quoted equality. -/
def G {d m : ℕ} (x x' : Fin m → Fin d) : ℤ :=
  ∑ j : Fin m, ((K1 x : ℤ) - (K1 (Function.update x j (x' j)) : ℤ)) ^ 2

/-- Integer-valued pair sum of the right-hand side of the quoted equality. -/
def T {d n : ℕ} (y : Fin n → Fin d) : ℤ :=
  ∑ i : Fin d, ∑ j : Fin d,
    ((if B y i = 0 ∧ 0 < B y j then (1 : ℤ) else 0) +
      (if B y j = 0 ∧ 0 < B y i then (1 : ℤ) else 0))

/-- With constant weights the expectation is the weight power times the plain sum. -/
theorem expect_const {d n : ℕ} (c : ℝ) (f : (Fin n → Fin d) → ℝ) :
    expect n (fun _ : Fin d => c) f = c ^ n * ∑ x : Fin n → Fin d, f x := by
  unfold expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

/-- Two bins, two samples: the double sum over `(x, x')` of the squared differences is `64`. -/
theorem sumG : ∑ x : Fin 2 → Fin 2, ∑ x' : Fin 2 → Fin 2, G x x' = 64 := by decide +kernel

/-- Two bins, one sample: the sum over `y` of the pair sums is `4`. -/
theorem sumT : ∑ y : Fin (2 - 1) → Fin 2, T y = 4 := by decide +kernel

/-! Controls, cross-checked against an exact Python enumeration. -/

theorem control_K1 : K1 (![0, 1, 1] : Fin 3 → Fin 2) = 1 := by decide +kernel

theorem control_G_d2_m3 :
    ∑ x : Fin 3 → Fin 2, ∑ x' : Fin 3 → Fin 2, G x x' = 48 := by decide +kernel

theorem control_G_d3_m2 :
    ∑ x : Fin 2 → Fin 3, ∑ x' : Fin 2 → Fin 3, G x x' = 288 := by decide +kernel

theorem control_T_d3_m2 : ∑ y : Fin 1 → Fin 3, T y = 12 := by decide +kernel

/-- The weights of `expect` sum to one for a probability vector `p`: the total mass is `1`, so
`expect` is an expectation. -/
theorem expect_one {d : ℕ} (n : ℕ) (p : Fin d → ℝ) (hp : ∑ i, p i = 1) :
    expect n p (fun _ => 1) = 1 := by
  unfold expect
  simp only [mul_one]
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin d))) (fun _ i => p i)
  rw [Fintype.piFinset_univ] at h
  simpa [hp] using h.symm

/-- The pointwise form of the identity also fails at `d = m = 2`, uniform `p`, `x₁ = 0`: the sum
over `(X₂, X₂') = (a, b)` of the squared differences is `8`, so the conditional expectation is
`8 / 4 = 2`, while the pair sum of the right-hand side is `2` and gives `2 / 4 = 1/2`. -/
theorem control_pointwise_lhs : ∑ a : Fin 2, ∑ b : Fin 2,
    ((K1 (![0, a] : Fin 2 → Fin 2) : ℤ) - (K1 (![0, b] : Fin 2 → Fin 2) : ℤ)) ^ 2 = 8 := by
  decide +kernel

theorem control_pointwise_rhs : T (![0] : Fin 1 → Fin 2) = 2 := by decide +kernel

/-- The left-hand side of the quoted equality at `d = 2`, `m = 2`, uniform `p`, equals `2`. -/
theorem lhs_eq : (1 / 2 : ℝ) * expect 2 (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun x =>
      expect 2 (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun x' =>
        ∑ j : Fin 2, ((K1 x : ℝ) - (K1 (Function.update x j (x' j)) : ℝ)) ^ 2)) = 2 := by
  have hc : ∀ x x' : Fin 2 → Fin 2,
      (∑ j : Fin 2, ((K1 x : ℝ) - (K1 (Function.update x j (x' j)) : ℝ)) ^ 2) = (G x x' : ℝ) := by
    intro x x'
    simp [G]
  have h64 : (∑ x : Fin 2 → Fin 2, ∑ x' : Fin 2 → Fin 2, (G x x' : ℝ)) = 64 := by
    exact_mod_cast sumG
  simp only [expect_const, hc]
  simp only [← Finset.mul_sum]
  rw [h64]
  norm_num

/-- The right-hand side of the quoted equality at `d = 2`, `m = 2`, uniform `p`, equals `1/2`. -/
theorem rhs_eq : (((2 : ℕ) : ℝ) / 2) * expect (2 - 1) (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun y =>
      ∑ i : Fin 2, ∑ j : Fin 2, (1 / 2 : ℝ) * (1 / 2 : ℝ) *
        ((if B y i = 0 ∧ 0 < B y j then (1 : ℝ) else 0) +
          (if B y j = 0 ∧ 0 < B y i then (1 : ℝ) else 0))) = 1 / 2 := by
  have hc : ∀ y : Fin (2 - 1) → Fin 2,
      (∑ i : Fin 2, ∑ j : Fin 2, (1 / 2 : ℝ) * (1 / 2 : ℝ) *
        ((if B y i = 0 ∧ 0 < B y j then (1 : ℝ) else 0) +
          (if B y j = 0 ∧ 0 < B y i then (1 : ℝ) else 0))) = (1 / 2) * (1 / 2) * (T y : ℝ) := by
    intro y
    simp only [T]
    push_cast
    simp only [← Finset.mul_sum]
  have h4 : (∑ y : Fin (2 - 1) → Fin 2, (T y : ℝ)) = 4 := by
    exact_mod_cast sumT
  simp only [expect_const, hc]
  simp only [← Finset.mul_sum]
  rw [h4]
  norm_num

end OMA.P_mo_298479

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298479.main) := by
  intro h
  have e := h 2 2 (fun _ => 1 / 2) (fun _ => by norm_num) (by norm_num [Fin.sum_univ_two])
    (by norm_num)
  have e2 := OMA.P_mo_298479.lhs_eq.symm.trans (e.trans OMA.P_mo_298479.rhs_eq)
  norm_num at e2
