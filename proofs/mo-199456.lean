import OMAStatements.S_mo_199456
import Mathlib

namespace OMA.P_mo_199456

open Finset OMA.S_mo_199456

/-- the squarefree monomial with support s -/
noncomputable def mono (n : ℕ) (s : Finset (Fin n)) : EuclideanSpace ℂ (Fin n) → ℂ :=
  fun z => ∏ j ∈ s, z j

lemma hasF (n : ℕ) (s : Finset (Fin n)) (z : EuclideanSpace ℂ (Fin n)) :
    HasFDerivAt (mono n s)
      (∑ j ∈ s, (∏ k ∈ s.erase j, z k) •
        (EuclideanSpace.proj j : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ)) z := by
  have h := HasFDerivAt.finset_prod (u := s)
    (g := fun j (w : EuclideanSpace ℂ (Fin n)) => w j)
    (g' := fun j => (EuclideanSpace.proj j : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ)) (x := z)
    (fun j _ => (EuclideanSpace.proj j : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).hasFDerivAt)
  exact h

lemma pd_mono (n : ℕ) (s : Finset (Fin n)) (i : Fin n) (hi : i ∈ s) :
    pd n i (mono n s) = mono n (s.erase i) := by
  funext z
  simp only [pd, (hasF n s z).fderiv]
  rw [ContinuousLinearMap.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp [mono]
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd hi h

lemma fold (n : ℕ) (s : Finset (Fin n)) (l : List (Fin n)) (hl : l.Nodup) :
    l.foldr (fun i h => (pd n i)^[if i ∈ s then 1 else 0] h) (mono n s)
      = mono n (s \ l.toFinset) := by
  induction l with
  | nil => simp
  | cons i t ih =>
    rw [List.foldr_cons, ih hl.of_cons]
    have hit : i ∉ t := (List.nodup_cons.1 hl).1
    by_cases hi : i ∈ s
    · simp only [hi, if_true, Function.iterate_one]
      rw [pd_mono _ _ _ (by simp [hi, hit])]
      congr 1
      ext j
      simp only [mem_erase, mem_sdiff, List.mem_toFinset, List.toFinset_cons, mem_insert]
      tauto
    · simp only [hi, if_false, Function.iterate_zero, id]
      congr 1
      ext j
      simp only [mem_sdiff, List.mem_toFinset, List.toFinset_cons, mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rintro (h3 | h3)
        · exact hi (h3 ▸ h1)
        · exact h2 h3
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun h3 => h2 (Or.inr h3)⟩

lemma mpd_mono (n : ℕ) (s : Finset (Fin n)) :
    mpd n (fun i => if i ∈ s then 1 else 0) (mono n s) 0 = 1 := by
  unfold mpd
  rw [fold n s _ (List.nodup_finRange n)]
  have : s \ (List.finRange n).toFinset = ∅ := by
    ext j
    simp [List.mem_finRange]
  rw [this]
  simp [mono]

lemma key (n : ℕ) (C : ℝ)
    (h : ∀ f : EuclideanSpace ℂ (Fin n) → ℂ,
      (∃ U : Set (EuclideanSpace ℂ (Fin n)), IsOpen U ∧
        Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1 ⊆ U ∧ DifferentiableOn ℂ f U) →
      ∀ α : Fin n → ℕ,
        ‖mpd n α f 0‖ / (∏ i, ((α i).factorial : ℝ)) ≤
          C ^ (∑ i, α i : ℕ) *
            sSup ((fun z => ‖f z‖) '' Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1))
    (s : Finset (Fin n)) :
    1 ≤ C ^ s.card *
      sSup ((fun z => ‖mono n s z‖) '' Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) := by
  have h1 := h (mono n s) ⟨Set.univ, isOpen_univ, Set.subset_univ _,
    fun z _ => (hasF n s z).differentiableAt.differentiableWithinAt⟩
    (fun i => if i ∈ s then 1 else 0)
  rw [mpd_mono] at h1
  have e1 : (∏ i : Fin n, (((if i ∈ s then 1 else 0 : ℕ)).factorial : ℝ)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    split_ifs <;> simp
  have e2 : (∑ i : Fin n, (if i ∈ s then 1 else 0 : ℕ)) = s.card := by
    simp
  rw [e1, e2] at h1
  simpa using h1

lemma bound (n : ℕ) (hn : 1 ≤ n) (z : EuclideanSpace ℂ (Fin n)) (hz : ‖z‖ ≤ 1) :
    ‖mono n univ z‖ ^ 2 ≤ (1 / (n : ℝ)) ^ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : ∑ i, ‖z i‖ ^ 2 ≤ 1 := by
    rw [← EuclideanSpace.norm_sq_eq]
    nlinarith [norm_nonneg z]
  have am := Real.geom_mean_le_arith_mean_weighted (univ : Finset (Fin n))
    (fun _ => 1 / (n : ℝ)) (fun i => ‖z i‖ ^ 2)
    (fun i _ => by positivity) (by simp; field_simp) (fun i _ => by positivity)
  rw [Real.finset_prod_rpow _ _ (fun i _ => by positivity), ← Finset.mul_sum] at am
  have hP : ‖mono n univ z‖ ^ 2 = ∏ i, ‖z i‖ ^ 2 := by
    simp [mono, norm_prod, Finset.prod_pow]
  rw [hP]
  set P := ∏ i, ‖z i‖ ^ 2 with hPdef
  have hP0 : 0 ≤ P := Finset.prod_nonneg (fun i _ => by positivity)
  have h2 : P ^ (1 / (n : ℝ)) ≤ 1 / n := by
    calc P ^ (1 / (n : ℝ)) ≤ 1 / (n : ℝ) * ∑ i, ‖z i‖ ^ 2 := am
      _ ≤ 1 / (n : ℝ) * 1 := by gcongr
      _ = 1 / n := by ring
  have h3 : (P ^ (1 / (n : ℝ))) ^ n ≤ (1 / (n : ℝ)) ^ n :=
    pow_le_pow_left₀ (Real.rpow_nonneg hP0 _) h2 n
  have h4 : (P ^ (1 / (n : ℝ))) ^ n = P := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP0]
    rw [one_div, inv_mul_cancel₀ hn0.ne', Real.rpow_one]
  rw [h4] at h3
  exact h3

end OMA.P_mo_199456

theorem OMA.solution : type_of% @OMA.S_mo_199456.main := by
  intro n hn C h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- positivity of C from the monomial z_0
  have k1 := OMA.P_mo_199456.key n C h {(⟨0, hn⟩ : Fin n)}
  rw [Finset.card_singleton, pow_one] at k1
  have hS1 : 0 ≤ sSup ((fun z => ‖OMA.P_mo_199456.mono n {(⟨0, hn⟩ : Fin n)} z‖) ''
      Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) := by
    apply Real.sSup_nonneg
    rintro x ⟨z, _, rfl⟩
    exact norm_nonneg _
  have hC : 0 < C := by
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_nonneg (neg_nonneg.2 hneg) hS1]
  -- the full monomial
  have k2 := OMA.P_mo_199456.key n C h Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at k2
  set M : ℝ := Real.sqrt ((1 / (n : ℝ)) ^ n) with hM
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hS2 : sSup ((fun z => ‖OMA.P_mo_199456.mono n Finset.univ z‖) ''
      Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) ≤ M := by
    apply Real.sSup_le _ hM0
    rintro x ⟨z, hz, rfl⟩
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz
    apply Real.le_sqrt_of_sq_le
    exact OMA.P_mo_199456.bound n hn z hz1
  have hCn : 0 < C ^ n := pow_pos hC n
  have k3 : 1 ≤ C ^ n * M := le_trans k2 (mul_le_mul_of_nonneg_left hS2 hCn.le)
  have k4 : (1 : ℝ) ≤ (C ^ n * M) ^ 2 := by nlinarith
  have hM2 : M ^ 2 = (1 / (n : ℝ)) ^ n := Real.sq_sqrt (by positivity)
  have k5 : (n : ℝ) ^ n ≤ (C ^ 2) ^ n := by
    have e : (C ^ n * M) ^ 2 = (C ^ 2) ^ n * (1 / (n : ℝ)) ^ n := by
      rw [mul_pow, hM2]; ring
    rw [e, one_div, inv_pow] at k4
    have hnn : (0 : ℝ) < (n : ℝ) ^ n := pow_pos hn0 n
    have := mul_le_mul_of_nonneg_right k4 hnn.le
    rw [one_mul, mul_assoc, inv_mul_cancel₀ hnn.ne', mul_one] at this
    exact this
  have k6 : (n : ℝ) ≤ C ^ 2 := by
    by_contra hlt
    push_neg at hlt
    have := pow_lt_pow_left₀ hlt (by positivity) (by omega : n ≠ 0)
    linarith
  rw [Real.sqrt_le_left hC.le]
  exact k6
