import OMAStatements.S_arxiv_2605_30823

namespace OMA.P_arxiv_2605_30823

open Matrix OMA.S_arxiv_2605_30823

theorem cs (s r p : ℝ) (hp : 0 ≤ p) (h : ∀ t : ℝ, 0 ≤ s + 2 * t * r + t ^ 2 * p) :
    r ^ 2 ≤ p * s := by
  rcases hp.eq_or_lt with hp0 | hp0
  · have hr : r = 0 := by
      by_contra hr
      have h1 := h (-(s + 1) / (2 * r))
      have e : 2 * (-(s + 1) / (2 * r)) * r = -(s + 1) := by field_simp
      rw [← hp0, e] at h1
      linarith
    have h0 := h 0
    rw [hr, ← hp0]
    simp
  · have h1 := h (-r / p)
    have e : s + 2 * (-r / p) * r + (-r / p) ^ 2 * p = s - r ^ 2 / p := by
      field_simp
      ring
    rw [e] at h1
    have h2 : r ^ 2 / p ≤ s := by linarith
    rw [div_le_iff₀ hp0] at h2
    linarith

theorem aux (ρ P r κ : ℝ) (hρ : 0 ≤ ρ) (hP : 0 ≤ P) (hcs : r ^ 2 ≤ ρ * P) (hη : 0 < 1 - ρ) :
    0 ≤ (1 - ρ) * P - (1 - ρ) * r ^ 2 - 2 * (1 - ρ) * r * κ + κ ^ 2 * ρ := by
  rcases hρ.eq_or_lt with hρ0 | hρ0
  · subst hρ0
    have hr : r = 0 := by
      have : r ^ 2 ≤ 0 := by simpa using hcs
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg r))
    subst hr
    simpa using hP
  · have e : ρ * ((1 - ρ) * P - (1 - ρ) * r ^ 2 - 2 * (1 - ρ) * r * κ + κ ^ 2 * ρ)
        = (1 - ρ) * (ρ * P - r ^ 2) + ((1 - ρ) * r - κ * ρ) ^ 2 := by ring
    have h1 : 0 ≤ ρ * ((1 - ρ) * P - (1 - ρ) * r ^ 2 - 2 * (1 - ρ) * r * κ + κ ^ 2 * ρ) := by
      rw [e]
      have := mul_nonneg hη.le (sub_nonneg.2 hcs)
      positivity
    exact nonneg_of_mul_nonneg_right h1 hρ0

theorem low (P r c α β γ : ℝ) (hγ : 0 < γ)
    (hG : ∀ a s k : ℝ, 0 ≤ a ^ 2 * P + s ^ 2 * α + k ^ 2 * γ + 2 * a * s * r + 2 * a * k * c
      + 2 * s * k * β) :
    (0 < 1 - α + β ^ 2 / γ → c ^ 2 * (1 - α) / (γ * (1 - α) + β ^ 2) ≤ P - r ^ 2) ∧
    (1 - α + β ^ 2 / γ = 0 → β * c = 0 → c ^ 2 / γ ≤ P - r ^ 2) := by
  have hρ : 0 ≤ α - β ^ 2 / γ := by
    have h1 := hG 0 1 (-β / γ)
    have e : (0:ℝ) ^ 2 * P + 1 ^ 2 * α + (-β / γ) ^ 2 * γ + 2 * 0 * 1 * r + 2 * 0 * (-β / γ) * c
      + 2 * 1 * (-β / γ) * β = α - β ^ 2 / γ := by
      field_simp
      ring
    linarith
  have hP : 0 ≤ P - c ^ 2 / γ := by
    have h1 := hG 1 0 (-c / γ)
    have e : (1:ℝ) ^ 2 * P + 0 ^ 2 * α + (-c / γ) ^ 2 * γ + 2 * 1 * 0 * r + 2 * 1 * (-c / γ) * c
      + 2 * 0 * (-c / γ) * β = P - c ^ 2 / γ := by
      field_simp
      ring
    linarith
  have hcs : (r - c * β / γ) ^ 2 ≤ (α - β ^ 2 / γ) * (P - c ^ 2 / γ) := by
    refine cs _ _ _ hρ (fun t => ?_)
    have h1 := hG 1 t (-(c + t * β) / γ)
    have e : (1:ℝ) ^ 2 * P + t ^ 2 * α + (-(c + t * β) / γ) ^ 2 * γ + 2 * 1 * t * r
      + 2 * 1 * (-(c + t * β) / γ) * c + 2 * t * (-(c + t * β) / γ) * β
      = (P - c ^ 2 / γ) + 2 * t * (r - c * β / γ) + t ^ 2 * (α - β ^ 2 / γ) := by
      field_simp
      ring
    linarith
  constructor
  · intro hη
    have hD : γ * (1 - α) + β ^ 2 = γ * (1 - α + β ^ 2 / γ) := by
      field_simp
    have hDpos : 0 < γ * (1 - α) + β ^ 2 := by
      rw [hD]
      exact mul_pos hγ hη
    have hE := aux (α - β ^ 2 / γ) (P - c ^ 2 / γ) (r - c * β / γ) (c * β / γ) hρ hP hcs
      (by linarith)
    rw [div_le_iff₀ hDpos]
    have e : (P - r ^ 2) * (γ * (1 - α) + β ^ 2) - c ^ 2 * (1 - α)
        = γ * ((1 - (α - β ^ 2 / γ)) * (P - c ^ 2 / γ) - (1 - (α - β ^ 2 / γ)) * (r - c * β / γ) ^ 2
          - 2 * (1 - (α - β ^ 2 / γ)) * (r - c * β / γ) * (c * β / γ)
          + (c * β / γ) ^ 2 * (α - β ^ 2 / γ)) := by
      field_simp
      ring
    have := mul_nonneg hγ.le hE
    linarith
  · intro hη hβc
    have hκ : c * β / γ = 0 := by rw [mul_comm, hβc, zero_div]
    have hρ1 : α - β ^ 2 / γ = 1 := by linarith
    rw [hκ, hρ1] at hcs
    have : (r - 0) ^ 2 = r ^ 2 := by ring
    linarith

theorem unb (m q0 B a : ℝ) (ha : a < 0) (h : ∀ t : ℝ, m ≤ q0 + B * t + a * t ^ 2) : False := by
  have h0 := h 0
  have hK : 0 ≤ (q0 - m) / (-a) := div_nonneg (by linarith) (by linarith)
  have h1 := h ((q0 - m) / (-a) + 1)
  have h2 := h (-((q0 - m) / (-a) + 1))
  have e : a * ((q0 - m) / (-a)) = -(q0 - m) := by
    have : a ≠ 0 := ha.ne
    field_simp
  nlinarith [mul_nonneg hK hK]

theorem expand (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (b d : Fin n → ℝ)
    (α β γ : ℝ) (hα : α = b ⬝ᵥ A⁻¹ *ᵥ b) (hβ : β = b ⬝ᵥ A⁻¹ *ᵥ d) (hγ : γ = d ⬝ᵥ A⁻¹ *ᵥ d)
    (x : Fin n → ℝ) (a s k : ℝ) :
    (a • x + s • (A⁻¹ *ᵥ b) + k • (A⁻¹ *ᵥ d)) ⬝ᵥ A *ᵥ (a • x + s • (A⁻¹ *ᵥ b) + k • (A⁻¹ *ᵥ d))
      = a ^ 2 * (x ⬝ᵥ A *ᵥ x) + s ^ 2 * α + k ^ 2 * γ + 2 * a * s * (b ⬝ᵥ x)
        + 2 * a * k * (d ⬝ᵥ x) + 2 * s * k * β ∧
    b ⬝ᵥ (a • x + s • (A⁻¹ *ᵥ b) + k • (A⁻¹ *ᵥ d)) = a * (b ⬝ᵥ x) + s * α + k * β ∧
    d ⬝ᵥ (a • x + s • (A⁻¹ *ᵥ b) + k • (A⁻¹ *ᵥ d)) = a * (d ⬝ᵥ x) + s * β + k * γ ∧
    0 ≤ (a • x + s • (A⁻¹ *ᵥ b) + k • (A⁻¹ *ᵥ d)) ⬝ᵥ
      A *ᵥ (a • x + s • (A⁻¹ *ᵥ b) + k • (A⁻¹ *ᵥ d)) ∧
    (d ≠ 0 → 0 < γ) := by
  subst hα hβ hγ
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA.isUnit
  have hu : A *ᵥ (A⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have hv : A *ᵥ (A⁻¹ *ᵥ d) = d := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have hT : Aᵀ = A := by
    have := hA.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hsym : ∀ y z : Fin n → ℝ, y ⬝ᵥ A *ᵥ z = (A *ᵥ y) ⬝ᵥ z := fun y z => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT]
  have hdu : d ⬝ᵥ A⁻¹ *ᵥ b = b ⬝ᵥ A⁻¹ *ᵥ d := by
    calc d ⬝ᵥ A⁻¹ *ᵥ b = (A *ᵥ (A⁻¹ *ᵥ d)) ⬝ᵥ A⁻¹ *ᵥ b := by rw [hv]
      _ = (A⁻¹ *ᵥ d) ⬝ᵥ A *ᵥ (A⁻¹ *ᵥ b) := (hsym _ _).symm
      _ = b ⬝ᵥ A⁻¹ *ᵥ d := by rw [hu, dotProduct_comm]
  have hstar : ∀ w : Fin n → ℝ, star w = w := fun w => by
    ext i
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e1 : (A⁻¹ *ᵥ b) ⬝ᵥ A *ᵥ x = b ⬝ᵥ x := by rw [hsym, hu]
    have e2 : (A⁻¹ *ᵥ d) ⬝ᵥ A *ᵥ x = d ⬝ᵥ x := by rw [hsym, hv]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hu, hv, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, e1, e2]
    rw [dotProduct_comm x b, dotProduct_comm x d, dotProduct_comm (A⁻¹ *ᵥ b) b,
      dotProduct_comm (A⁻¹ *ᵥ b) d, dotProduct_comm (A⁻¹ *ᵥ d) b, dotProduct_comm (A⁻¹ *ᵥ d) d,
      hdu]
    ring
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hdu]
  · have := hA.posSemidef.dotProduct_mulVec_nonneg (a • x + s • (A⁻¹ *ᵥ b) + k • (A⁻¹ *ᵥ d))
    rwa [hstar] at this
  · intro hd
    have hv0 : A⁻¹ *ᵥ d ≠ 0 := by
      intro h0
      apply hd
      rw [← hv, h0, Matrix.mulVec_zero]
    have := hA.dotProduct_mulVec_pos hv0
    rw [hstar, hv, dotProduct_comm] at this
    exact this

theorem core (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (b d : Fin n → ℝ)
    (hd : d ≠ 0) (c : ℝ)
    (α β γ : ℝ) (hα : α = b ⬝ᵥ A⁻¹ *ᵥ b) (hβ : β = b ⬝ᵥ A⁻¹ *ᵥ d) (hγ : γ = d ⬝ᵥ A⁻¹ *ᵥ d) :
    0 < γ ∧
    (BddBelow (values A b d c) ↔ (0 < 1 - α + β ^ 2 / γ ∨ (1 - α + β ^ 2 / γ = 0 ∧ β * c = 0))) ∧
    (0 < 1 - α + β ^ 2 / γ →
      IsLeast (values A b d c) (c ^ 2 * (1 - α) / (γ * (1 - α) + β ^ 2))) ∧
    (1 - α + β ^ 2 / γ = 0 ∧ β * c = 0 → IsLeast (values A b d c) (c ^ 2 / γ)) := by
  have E := expand n A hA b d α β γ hα hβ hγ
  have hγpos : 0 < γ := (E 0 0 0 0).2.2.2.2 hd
  have hγne : γ ≠ 0 := ne_of_gt hγpos
  have hlow : ∀ x : Fin n → ℝ, d ⬝ᵥ x = c →
      (0 < 1 - α + β ^ 2 / γ → c ^ 2 * (1 - α) / (γ * (1 - α) + β ^ 2) ≤ q A b x) ∧
      (1 - α + β ^ 2 / γ = 0 → β * c = 0 → c ^ 2 / γ ≤ q A b x) := by
    intro x hx
    refine low (x ⬝ᵥ A *ᵥ x) (b ⬝ᵥ x) c α β γ hγpos (fun a s k => ?_)
    have h1 := (E x a s k).2.2.2.1
    rw [(E x a s k).1, hx] at h1
    exact h1
  have hpt : ∀ s k : ℝ, s * β + k * γ = c →
      (s ^ 2 * α + k ^ 2 * γ + 2 * s * k * β - (s * α + k * β) ^ 2) ∈ values A b d c := by
    intro s k h
    refine ⟨(0:ℝ) • (0 : Fin n → ℝ) + s • (A⁻¹ *ᵥ b) + k • (A⁻¹ *ᵥ d), ?_, ?_⟩
    · show d ⬝ᵥ _ = c
      rw [(E 0 0 s k).2.2.1, ← h]
      ring
    · show _ ⬝ᵥ A *ᵥ _ - (b ⬝ᵥ _) ^ 2 = _
      rw [(E 0 0 s k).1, (E 0 0 s k).2.1]
      ring
  have hmin1 : 0 < 1 - α + β ^ 2 / γ →
      IsLeast (values A b d c) (c ^ 2 * (1 - α) / (γ * (1 - α) + β ^ 2)) := by
    intro hη
    have hD : γ * (1 - α) + β ^ 2 = γ * (1 - α + β ^ 2 / γ) := by
      field_simp
    have hDpos : 0 < γ * (1 - α) + β ^ 2 := by
      rw [hD]
      exact mul_pos hγpos hη
    have hDne : γ * (1 - α) + β ^ 2 ≠ 0 := ne_of_gt hDpos
    constructor
    · obtain ⟨D, hDe⟩ : ∃ D : ℝ, D = γ * (1 - α) + β ^ 2 := ⟨_, rfl⟩
      rw [← hDe] at hDne ⊢
      have h1 := hpt (c * β / D) (c * (1 - α) / D) (by field_simp; subst hDe; ring)
      have e : c ^ 2 * (1 - α) / D
          = (c * β / D) ^ 2 * α + (c * (1 - α) / D) ^ 2 * γ
            + 2 * (c * β / D) * (c * (1 - α) / D) * β
            - ((c * β / D) * α + (c * (1 - α) / D) * β) ^ 2 := by
        field_simp
        subst hDe
        ring
      rw [e]
      exact h1
    · rintro _ ⟨x, hx, rfl⟩
      exact (hlow x hx).1 hη
  have hmin2 : 1 - α + β ^ 2 / γ = 0 ∧ β * c = 0 → IsLeast (values A b d c) (c ^ 2 / γ) := by
    rintro ⟨hη, hβc⟩
    constructor
    · have h1 := hpt 0 (c / γ) (by field_simp; ring)
      have hκ : c / γ * β = 0 := by rw [div_mul_eq_mul_div, mul_comm, hβc, zero_div]
      have e : c ^ 2 / γ = (0:ℝ) ^ 2 * α + (c / γ) ^ 2 * γ + 2 * 0 * (c / γ) * β
          - (0 * α + c / γ * β) ^ 2 := by
        rw [hκ]
        field_simp
        ring
      rw [e]
      exact h1
    · rintro _ ⟨x, hx, rfl⟩
      exact (hlow x hx).2 hη hβc
  refine ⟨hγpos, ⟨?_, ?_⟩, hmin1, hmin2⟩
  · rintro ⟨m, hm⟩
    by_contra hneg
    push Not at hneg
    obtain ⟨hη, hne⟩ := hneg
    have hq : ∀ t : ℝ, m ≤ (c ^ 2 / γ - (c * β / γ) ^ 2)
        + (-2 * (α - β ^ 2 / γ) * (c * β / γ)) * t
        + ((α - β ^ 2 / γ) * (1 - α + β ^ 2 / γ)) * t ^ 2 := by
      intro t
      have h1 := hm (hpt t ((c - t * β) / γ) (by field_simp; ring))
      have e : t ^ 2 * α + ((c - t * β) / γ) ^ 2 * γ + 2 * t * ((c - t * β) / γ) * β
          - (t * α + (c - t * β) / γ * β) ^ 2
          = (c ^ 2 / γ - (c * β / γ) ^ 2) + (-2 * (α - β ^ 2 / γ) * (c * β / γ)) * t
            + ((α - β ^ 2 / γ) * (1 - α + β ^ 2 / γ)) * t ^ 2 := by
        field_simp
        ring
      rw [e] at h1
      exact h1
    rcases hη.lt_or_eq with hlt | heq
    · exact unb _ _ _ _ (mul_neg_of_pos_of_neg (by linarith) hlt) hq
    · have hβc := hne heq
      have hκ : c * β / γ ≠ 0 := div_ne_zero (by rwa [mul_comm]) hγne
      have hρ1 : α - β ^ 2 / γ = 1 := by linarith
      rw [heq, hρ1] at hq
      generalize c * β / γ = κ at hq hκ
      generalize c ^ 2 / γ = q0 at hq
      have h1 := hq ((q0 - κ ^ 2 - m + 1) / (2 * κ))
      have e : -2 * 1 * κ * ((q0 - κ ^ 2 - m + 1) / (2 * κ)) = -(q0 - κ ^ 2 - m + 1) := by
        field_simp
      rw [e] at h1
      linarith
  · rintro (h | h)
    · exact ⟨_, (hmin1 h).2⟩
    · exact ⟨_, (hmin2 h).2⟩

end OMA.P_arxiv_2605_30823

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30823.main := by
  intro n A hA b d hd c α β γ η
  exact OMA.P_arxiv_2605_30823.core n A hA b d hd c α β γ rfl rfl rfl
