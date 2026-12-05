import OMAStatements.S_arxiv_1803_00792
import Mathlib

open OMA.S_arxiv_1803_00792

theorem OMA.flip_prod {N : ℕ} (η : Config N) (i x y : Site N) (hxy : x ≠ y) :
    (OMA.S_arxiv_1803_00792.flip η i x - η x) * (OMA.S_arxiv_1803_00792.flip η i y - η y) = 0 := by
  unfold OMA.S_arxiv_1803_00792.flip
  split_ifs with h1 h2 <;> subst_vars <;> simp_all

theorem OMA.res {N : ℕ} (p : ℤ → ℝ) (Z : Set ℤ) (ρ : ℝ) (η : Config N) (x y : Site N)
    (hxy : x ≠ y) :
    reservoir p Z ρ (fun ξ : Config N => ξ x * ξ y) η =
      η x * reservoir p Z ρ (fun ξ : Config N => ξ y) η +
      η y * reservoir p Z ρ (fun ξ : Config N => ξ x) η := by
  unfold reservoir
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h := OMA.flip_prod η i x y hxy
  linear_combination ((∑' z : Z, p (siteNumber i - z.val)) *
    (η i * (1 - ρ) + (1 - η i) * ρ)) * h

theorem OMA.exch_prod {N : ℕ} (η : Config N) (i j x y : Site N) (hxy : x ≠ y) :
    (exchange η i j x - η x) * (exchange η i j y - η y) =
      (if i = x then (if j = y then -(η y - η x)^2 else 0) else 0) +
      (if i = y then (if j = x then -(η y - η x)^2 else 0) else 0) := by
  unfold exchange
  split_ifs <;> subst_vars <;> first | (exfalso; simp_all; done) | ring1

theorem OMA.ker_symm (γ c : ℝ) (z : ℤ) : kernel γ c (-z) = kernel γ c z := by
  unfold kernel; simp [abs_neg]

theorem OMA.blk {N : ℕ} (p : ℤ → ℝ) (hp : ∀ z, p (-z) = p z) (η : Config N) (x y : Site N)
    (hxy : x ≠ y) :
    bulk p (fun ξ : Config N => ξ x * ξ y) η =
      η x * bulk p (fun ξ : Config N => ξ y) η +
      η y * bulk p (fun ξ : Config N => ξ x) η -
      p (siteNumber y - siteNumber x) * (η y - η x) ^ 2 := by
  unfold bulk
  have key : ∀ i j : Site N, p (siteNumber i - siteNumber j) *
      (exchange η i j x * exchange η i j y - η x * η y) =
      η x * (p (siteNumber i - siteNumber j) * (exchange η i j y - η y)) +
      η y * (p (siteNumber i - siteNumber j) * (exchange η i j x - η x)) +
      p (siteNumber i - siteNumber j) * ((exchange η i j x - η x) * (exchange η i j y - η y)) := by
    intros; ring
  have h3 : ∑ i : Site N, ∑ j : Site N, p (siteNumber i - siteNumber j) *
      ((exchange η i j x - η x) * (exchange η i j y - η y)) =
      -2 * (p (siteNumber y - siteNumber x) * (η y - η x) ^ 2) := by
    simp only [OMA.exch_prod η _ _ x y hxy, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib]
    simp [Finset.sum_ite_irrel]
    have : p (siteNumber x - siteNumber y) = p (siteNumber y - siteNumber x) := by
      rw [show siteNumber x - siteNumber y = -(siteNumber y - siteNumber x) by ring, hp]
    rw [this]; ring
  simp_rw [key, Finset.sum_add_distrib, ← Finset.mul_sum, h3]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_00792.main := by
  intro N _ γ c α β _ _ _ _ _ _ η _ x y hxy
  exact ⟨OMA.blk _ (OMA.ker_symm γ c) η x y hxy, OMA.res _ _ _ η x y hxy,
    OMA.res _ _ _ η x y hxy⟩
