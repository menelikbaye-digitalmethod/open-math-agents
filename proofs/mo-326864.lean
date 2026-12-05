import OMAStatements.S_mo_326864
import Mathlib
noncomputable section
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326864.main) := by
  intro h
  let e : C(Fin 2, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (0 : Fin 2) - ContinuousMap.evalCLM ℝ (1 : Fin 2)
  let v : C(Fin 2, ℝ) := ContinuousMap.const (Fin 2) 1
  let K : C(Fin 2, ℝ) →L[ℝ] C(Fin 2, ℝ) := e.smulRight v
  have hkval (f : C(Fin 2, ℝ)) (i : Fin 2) : (K f) i = f 0 - f 1 := by
    simp [K, e, v]
  have hk : ∀ f, K (K f) = 0 := by
    intro f
    ext i
    simp only [hkval]
    simp
  have hc (c : ℝ) : OMA.S_mo_326864.Fixed (Fin 2) K (ContinuousMap.const (Fin 2) c) := by
    refine ⟨ContinuousMap.const (Fin 2) (c^2), 0, ?_, ?_, ?_⟩
    · intro i; simp
    · intro i; simp [hkval]
    · intro i; simp
  let ξ : C(Fin 2, ℝ) := ⟨fun i => if i = 0 then 1 else 2, continuous_of_discreteTopology⟩
  have hb : ∀ i, (1 : ℝ) ≤ ξ i ∧ ξ i ≤ 2 := by
    intro i
    dsimp [ξ]
    split_ifs <;> norm_num
  obtain ⟨g, s, hs, hr, hg⟩ := h (Fin 2) K hk ξ 1 2 (by norm_num) hb (hc 1) (hc 2)
  have h0 := hr (0 : Fin 2)
  have h1 := hr (1 : Fin 2)
  rw [hkval] at h0 h1
  have se : s 0 = s 1 := by nlinarith [hs 0, hs 1]
  have g0 := hg (0 : Fin 2)
  have g1 := hg (1 : Fin 2)
  norm_num [ξ] at g0 g1
  rw [← se] at g1
  nlinarith [sq_nonneg (s 0), hs 0]
