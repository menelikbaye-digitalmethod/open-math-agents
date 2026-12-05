import OMAStatements.S_mo_383076

open MeasureTheory OMA.S_mo_383076

theorem OMA.solution : type_of% @OMA.S_mo_383076.main := by
  classical
  refine ⟨?_, ?_, inferInstance, ?_⟩
  · intro G V _ _ _ K D
    constructor
    · intro h f g hf hg x k
      rw [hf x k, hg x k]
      exact h k⁻¹ (f x) (g x)
    · intro h k u v
      let F (u : V) (x : G) : V :=
        if hx : x ∈ K then D ((⟨x, hx⟩ : K)⁻¹) u else 0
      have hF (u : V) : EquivariantOnRight D (F u) := by
        intro x j
        by_cases hx : x ∈ K
        · have hxj : x * (j : G) ∈ K := K.mul_mem hx j.property
          have hsub : (⟨x * (j : G), hxj⟩ : K) = (⟨x, hx⟩ : K) * j := rfl
          dsimp only [F]
          rw [dif_pos hxj, dif_pos hx, hsub, mul_inv_rev, map_mul, LinearEquiv.mul_apply]
        · have hxj : x * (j : G) ∉ K := by
            intro hp
            have hh := K.mul_mem hp (K.inv_mem j.property)
            exact hx (by simpa using hh)
          simp [F, hx, hxj]
      have h1 (w : V) : F w 1 = w := by
        have hone : (⟨1, K.one_mem⟩ : K) = 1 := rfl
        simp only [F, dif_pos K.one_mem, hone, inv_one, map_one]
        rfl
      have hk (w : V) : F w (k⁻¹ : K) = D k w := by
        have hmem : (↑(k⁻¹ : K) : G) ∈ K := (k⁻¹).property
        have he : (⟨(↑(k⁻¹ : K) : G), hmem⟩ : K) = k⁻¹ := rfl
        simp only [F, dif_pos hmem, he, inv_inv]
      have hh := h (F u) (F v) (hF u) (hF v) 1 k⁻¹
      rw [one_mul, h1, h1, hk, hk] at hh
      exact hh
  · intro G V _ _ _ K _ D f g s t μ h hf hg hs ht
    apply integral_congr_ae
    filter_upwards [] with q
    have heq : (t q : G ⧸ K) = s q := (ht q).trans (hs q).symm
    let k : K := ⟨(t q)⁻¹ * s q, QuotientGroup.eq.mp heq⟩
    have hs' : s q = t q * (k : G) := by simp [k]
    rw [hs', hf (t q) k, hg (t q) k]
    exact h k⁻¹ _ _
  · intro h
    have hm := congrArg (fun m : Measure ℝ => m (Set.Icc (0 : ℝ) 1)) h.map_eq
    rw [Measure.map_apply h.measurable measurableSet_Icc] at hm
    have hpre : (fun x : ℝ => x + x) ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc 0 (1 / 2) := by
      ext x
      change (0 ≤ x + x ∧ x + x ≤ 1) ↔ (0 ≤ x ∧ x ≤ 1 / 2)
      constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
    rw [hpre, Real.volume_Icc, Real.volume_Icc] at hm
    have hreal := congrArg ENNReal.toReal hm
    norm_num at hreal
