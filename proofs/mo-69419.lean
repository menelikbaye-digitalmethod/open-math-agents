import OMAStatements.S_mo_69419
import Mathlib

namespace Aux69419

open Filter Topology

lemma coord_tendsto (f : lp (fun _ : ℕ => ℝ) 2) :
    Tendsto (fun i => f i) atTop (𝓝 0) := by
  have h := ((lp.memℓp f).summable (by simp)).tendsto_atTop_zero
  have h2 : Tendsto (fun i => ‖f i‖ ^ 2) atTop (𝓝 0) := by
    refine h.congr fun i => ?_
    simp
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h3 := h2.sqrt
  simp only [Real.sqrt_zero] at h3
  refine h3.congr fun i => ?_
  rw [Real.sqrt_sq (norm_nonneg _)]

lemma part1 (a : ℕ → ℝ) (T : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2)
    (hT : ∀ i j : ℕ, T (lp.single 2 j 1) i = a (Int.natAbs ((i : ℤ) - (j : ℤ)))) :
    IsCompactOperator T ↔ ∀ k, a k = 0 := by
  constructor
  · intro hc k
    obtain ⟨K, hK, hKs⟩ := hc.image_closedBall_subset_compact 1
    have hx : ∀ n : ℕ, T (lp.single 2 n 1) ∈ K := by
      intro n
      apply hKs
      refine ⟨_, ?_, rfl⟩
      rw [mem_closedBall_zero_iff, lp.norm_single (by norm_num)]
      simp
    obtain ⟨y, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hx
    have hy : y = 0 := by
      apply lp.ext
      funext i
      have h1 : Tendsto (fun n => (T (lp.single 2 (φ n) 1)) i) atTop (𝓝 (y i)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
        refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
        have := lp.norm_apply_le_norm (p := 2) (by norm_num)
          ((T ∘ fun n => lp.single 2 n (1:ℝ)) (φ n) - y) i
        simpa using this
      have h2 : Tendsto (fun n => (T (lp.single 2 (φ n) 1)) i) atTop (𝓝 0) := by
        have h3 := (coord_tendsto (T (lp.single 2 i 1))).comp hφ.tendsto_atTop
        refine h3.congr fun n => ?_
        simp only [Function.comp]
        rw [hT, hT]
        congr 1
        omega
      simpa using tendsto_nhds_unique h1 h2
    subst hy
    have h4 : Tendsto (fun n => ‖T (lp.single 2 (φ n) 1)‖) atTop (𝓝 0) := by
      have := hlim.norm
      simpa using this
    have h5 : ∀ n, |a k| ≤ ‖T (lp.single 2 (φ n) 1)‖ := by
      intro n
      have := lp.norm_apply_le_norm (p := 2) (by norm_num) (T (lp.single 2 (φ n) 1)) (φ n + k)
      rw [hT] at this
      have e : Int.natAbs (((φ n + k : ℕ) : ℤ) - ((φ n : ℕ) : ℤ)) = k := by omega
      rw [e] at this
      simpa using this
    have h6 : |a k| ≤ 0 := ge_of_tendsto' h4 h5
    exact abs_eq_zero.mp (le_antisymm h6 (abs_nonneg _))
  · intro ha
    have h0 : ∀ j, T (lp.single 2 j 1) = 0 := by
      intro j
      apply lp.ext
      funext i
      rw [hT, ha]
      rfl
    have hT0 : T = 0 := by
      ext x
      have hs := lp.hasSum_single (p := 2) (by norm_num) x
      have hs2 := hs.map T T.continuous
      have hz : (⇑T ∘ fun i => lp.single 2 i (x i)) = fun _ => 0 := by
        funext i
        simp only [Function.comp]
        have : lp.single (E := fun _ : ℕ => ℝ) 2 i (x i) = (x i) • lp.single 2 i (1:ℝ) := by
          rw [← lp.single_smul]
          simp
        rw [this, map_smul, h0, smul_zero]
      rw [hz] at hs2
      have := hs2.unique hasSum_zero
      rw [this]
      rfl
    rw [hT0]
    exact isCompactOperator_zero

end Aux69419

theorem OMA.solution : type_of% @OMA.S_mo_69419.main := by
  refine ⟨Aux69419.part1, ?_⟩
  intro h
  have hc := h (Pi.single 0 1) (summable_of_ne_finset_zero (s := {0}) (by
      intro b hb
      have : b ≠ 0 := by simpa using hb
      simp [Pi.single_eq_of_ne this]))
    (ContinuousLinearMap.id ℝ _) (by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp
      · rw [ContinuousLinearMap.id_apply, lp.single_apply_ne _ _ _ hij]
        have : Int.natAbs ((i : ℤ) - (j : ℤ)) ≠ 0 := by omega
        simp [Pi.single_eq_of_ne this])
  have := (Aux69419.part1 (Pi.single 0 1) (ContinuousLinearMap.id ℝ _) (by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp
      · rw [ContinuousLinearMap.id_apply, lp.single_apply_ne _ _ _ hij]
        have : Int.natAbs ((i : ℤ) - (j : ℤ)) ≠ 0 := by omega
        simp [Pi.single_eq_of_ne this])).mp hc 0
  simp at this
