import FormalConjectures.GreensOpenProblems.«100»

namespace Green100

/-- The permutation matrix of `σ` as a complex matrix: the `(i, j)` entry is `1` iff `σ j = i`. -/
private def pm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if σ j = i then 1 else 0

private lemma pm_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : pm (σ * τ) = pm σ * pm τ := by
  ext i j
  simp only [pm, Matrix.mul_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (τ j)]
  · simp only [if_true, mul_one]
    congr
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

private lemma pm_one {n : ℕ} : pm (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i j
  simp [pm, Matrix.one_apply, eq_comm]

private lemma pm_star_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) : star (pm σ) * pm σ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, pm, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ j)]
  · by_cases h : i = j <;> simp [h, σ.injective.eq_iff]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

/-- The permutation matrix of `σ` as a unitary matrix. -/
private def pu {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨pm σ, by rw [Matrix.mem_unitaryGroup_iff']; exact pm_star_mul σ⟩

private lemma pu_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : pu (σ * τ) = pu σ * pu τ :=
  Subtype.ext (pm_mul σ τ)

private lemma pu_one {n : ℕ} : pu (1 : Equiv.Perm (Fin n)) = 1 :=
  Subtype.ext pm_one

private lemma sum_norm_sq {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    ∑ i, ∑ j, ‖pm σ i j - pm τ i j‖ ^ 2 = 2 * (hammingDist (⇑σ) (⇑τ) : ℝ) := by
  have hd : (hammingDist (⇑σ) (⇑τ) : ℝ) = ∑ j, if σ j ≠ τ j then (1 : ℝ) else 0 := by
    unfold hammingDist
    rw [Finset.sum_boole]
  rw [Finset.sum_comm, hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : σ j = τ j
  · simp [pm, h]
  · have hterm : ∀ i, ‖pm σ i j - pm τ i j‖ ^ 2 =
        (if σ j = i then (1 : ℝ) else 0) + (if τ j = i then (1 : ℝ) else 0) := by
      intro i
      by_cases h1 : σ j = i
      · by_cases h2 : τ j = i
        · exact absurd (h1.trans h2.symm) h
        · simp [pm, h1, h2]
      · by_cases h2 : τ j = i
        · simp [pm, h1, h2]
        · simp [pm, h1, h2]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp [h]
    norm_num

private lemma hsDist_pu {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    hsDist (pu σ) (pu τ) = Real.sqrt (2 * hammingDistNorm σ τ) := by
  unfold hsDist hammingDistNorm
  have : (∑ i, ∑ j, ‖((pu σ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j -
      ((pu τ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2) =
      2 * (hammingDist (⇑σ) (⇑τ) : ℝ) := sum_norm_sq σ τ
  rw [this, mul_div_assoc]

theorem solution (G : Type*) [Group G] (hG : IsSofic G) :
    IsHyperlinear G := by
  intro F ε hε
  obtain ⟨n, θ, h1, h2, h3⟩ := hG F (ε ^ 2 / 2) (by positivity)
  refine ⟨n, fun g => pu (θ g), ?_, ?_, ?_⟩
  · intro g hg h hh hgh
    show hsDist (pu (θ g) * pu (θ h)) (pu (θ (g * h))) < ε
    rw [← pu_mul, hsDist_pu, Real.sqrt_lt' hε]
    linarith [h1 g hg h hh hgh]
  · intro h1F
    show hsDist (pu (θ 1)) 1 < ε
    have := hsDist_pu (θ 1) 1
    rw [pu_one] at this
    rw [this, Real.sqrt_lt' hε]
    linarith [h2 h1F]
  · intro x hx y hy hxy
    show (1 / 4 : ℝ) ≤ hsDist (pu (θ x)) (pu (θ y))
    rw [hsDist_pu, Real.le_sqrt' (by norm_num)]
    linarith [h3 x hx y hy hxy]

end Green100

theorem OMA.solution : type_of% @Green100.green_100.variants.sofic_isHyperlinear := @Green100.solution
