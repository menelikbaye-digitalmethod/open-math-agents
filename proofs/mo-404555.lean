import OMAStatements.S_mo_404555

open OMA.S_mo_404555
open scoped BigOperators Matrix

private theorem bit_total (ρ : ℝ) : (∑ b : Bool, bitMass ρ b) = 1 := by
  simp [bitMass]

private theorem bit_mean (ρ : ℝ) : (∑ b : Bool, bitMass ρ b * bitCentered ρ b) = 0 := by
  simp [bitMass, bitCentered]
  ring

private theorem bit_variance (ρ : ℝ) :
    (∑ b : Bool, bitMass ρ b * (bitCentered ρ b * bitCentered ρ b)) = ρ*(1-ρ) := by
  simp [bitMass, bitCentered]
  ring

section

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem product_expectation (ρ : ℝ) (f : V → Bool → ℝ) :
    (∑ η : Config V, productMass ρ η * ∏ x, f x (η x)) =
      ∏ x, ∑ b : Bool, bitMass ρ b * f x b := by
  classical
  simp only [productMass, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun x b => bitMass ρ b * f x b)).symm

private theorem total_mass (ρ : ℝ) : (∑ η : Config V, productMass ρ η) = 1 := by
  simpa only [Finset.prod_const_one, mul_one, bit_total] using
    (product_expectation (V := V) ρ (fun _ _ => 1))

private theorem mean_zero (ρ : ℝ) (x : V) :
    (∑ η : Config V, productMass ρ η * coordinate ρ η x) = 0 := by
  let f (z : V) (b : Bool) := if z = x then bitCentered ρ b else 1
  have he (η : Config V) : (∏ z, f z (η z)) = coordinate ρ η x := by
    simp [f, coordinate]
  have h := product_expectation ρ f
  simp only [he] at h
  rw [h]
  apply Finset.prod_eq_zero (Finset.mem_univ x)
  simpa only [f, if_pos rfl] using bit_mean ρ

private theorem moment_at_sites (ρ : ℝ) (x y : V) :
    (∑ η : Config V, productMass ρ η * (coordinate ρ η x * coordinate ρ η y)) =
      if x = y then ρ*(1-ρ) else 0 := by
  let f (z : V) (b : Bool) :=
    (if z = x then bitCentered ρ b else 1) * (if z = y then bitCentered ρ b else 1)
  have he (η : Config V) : (∏ z, f z (η z)) = coordinate ρ η x * coordinate ρ η y := by
    unfold f
    rw [Finset.prod_mul_distrib]
    simp [coordinate]
  have h := product_expectation ρ f
  simp only [he] at h
  rw [h]
  by_cases hxy : x = y
  · subst y
    rw [if_pos rfl]
    calc
      _ = ∏ z : V, if z = x then ρ*(1-ρ) else 1 := by
        apply Finset.prod_congr rfl
        intro z _
        by_cases hz : z = x
        · simpa only [f, hz, if_true] using bit_variance ρ
        · simpa only [f, if_neg hz, one_mul, mul_one] using bit_total ρ
      _ = _ := by simp
  · rw [if_neg hxy]
    apply Finset.prod_eq_zero (Finset.mem_univ x)
    simpa only [f, if_true, if_neg hxy, mul_one] using bit_mean ρ

private theorem stirring_covariance (ρ : ℝ) (w : Equiv.Perm V → ℝ) (x y : V) :
    (∑ σ : Equiv.Perm V, w σ *
      ∑ η : Config V, productMass ρ η * (coordinate ρ η (σ x) * coordinate ρ η y)) =
    ρ*(1-ρ) * ∑ σ : Equiv.Perm V, w σ * (if σ x = y then 1 else 0) := by
  simp_rw [moment_at_sites]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  split <;> simp [mul_comm]

end

private theorem jump_action {A I D : Type*} [Fintype A] [Fintype I]
    (rate : I → ℝ) (move : I → A → A) (C : Matrix A D ℝ) (a : A) (d : D) :
    (jump rate move * C) a d = ∑ i, rate i * (C (move i a) d - C a d) := by
  classical
  rw [Matrix.mul_apply]
  unfold jump
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  congr 1
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem generator_powers {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (ρ : ℝ) (rate : I → ℝ) (σ : I → Equiv.Perm V) (n : ℕ) :
    let L := jump rate (fun i (η : Config V) => η ∘ σ i);
    let Q := jump rate (fun i (x : V) => σ i x);
    L^n * coordinate ρ = coordinate ρ * (Qᵀ)^n := by
  let L := jump rate (fun i (η : Config V) => η ∘ σ i)
  let Q := jump rate (fun i (x : V) => σ i x)
  let C : Matrix (Config V) V ℝ := coordinate ρ
  have h : L*C = C*Qᵀ := by
    ext η x
    have hr : (C*Qᵀ) η x = (Q*Cᵀ) x η := by
      rw [← Matrix.transpose_apply (Q*Cᵀ), Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hr]
    change (jump rate (fun i (η : Config V) => η ∘ σ i) * C) η x =
      (jump rate (fun i (x : V) => σ i x) * Cᵀ) x η
    rw [jump_action, jump_action]
    rfl
  change L^n*C = C*(Qᵀ)^n
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      L^(n+1)*C = L*(C*(Qᵀ)^n) := by rw [pow_succ', Matrix.mul_assoc, ih]
      _ = C*(Qᵀ*(Qᵀ)^n) := by rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
      _ = C*(Qᵀ)^(n+1) := by rw [pow_succ']

theorem OMA.solution : type_of% @OMA.S_mo_404555.main := by
  intro V _ _ ρ
  exact ⟨total_mass ρ, fun σ η => Equiv.prod_comp σ (fun i => bitMass ρ (η i)), mean_zero ρ,
    stirring_covariance ρ, fun I _ rate σ n => generator_powers ρ rate σ n⟩
