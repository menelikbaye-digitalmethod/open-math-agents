import OMAStatements.S_mo_397935

namespace OMA.S_mo_397935

open scoped NNReal ENNReal
open Metric Set

private abbrev Grid (n : ℕ) (t : ℝ) := Fin n → Fin (⌊t⌋₊ + 1)

private noncomputable def site {n : ℕ} {t : ℝ} (ht : 0 < t) (a : Grid n t) : Cube n :=
  fun i ↦ ⟨(a i).val / t, by
    have h : ((a i).val : ℝ) ≤ ⌊t⌋₊ := by
      exact_mod_cast Nat.le_of_lt_succ (a i).isLt
    exact ⟨le_trans (by norm_num : (-1 : ℝ) ≤ 0) (div_nonneg (Nat.cast_nonneg _) ht.le),
      (div_le_one ht).2 (h.trans (Nat.floor_le ht.le))⟩⟩

private lemma site_sep {n : ℕ} {t : ℝ} (ht : 0 < t) {a b : Grid n t} (hne : a ≠ b) :
    1 / t ≤ dist (site ht a) (site ht b) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  refine le_trans ?_ (dist_le_pi_dist (site ht a) (site ht b) i)
  change 1 / t ≤ |(a i).val / t - (b i).val / t|
  rw [← sub_div, abs_div, abs_of_pos ht]
  apply (div_le_div_iff_of_pos_right ht).2
  rcases lt_or_gt_of_ne (show (a i).val ≠ (b i).val from fun h ↦ hi (Fin.ext h)) with h | h
  · have h' : ((a i).val : ℝ) + 1 ≤ (b i).val := by exact_mod_cast h
    exact le_trans (by linarith : (1 : ℝ) ≤ -((a i).val - ((b i).val : ℝ))) (neg_le_abs _)
  · have h' : ((b i).val : ℝ) + 1 ≤ (a i).val := by exact_mod_cast h
    exact le_trans (by linarith : (1 : ℝ) ≤ (a i).val - ((b i).val : ℝ)) (le_abs_self _)

section Bumps

variable {X : Type*} [MetricSpace X]

/-- A clipped distance function which is one on the active sites. -/
private noncomputable def bump (t : ℝ) (S : Set X) (x : X) : ℝ := by
  classical
  exact if S.Nonempty then max (1 - t * infDist x S) 0 else 0

private lemma continuous_bump (t : ℝ) (S : Set X) : Continuous (bump t S) := by
  classical
  change Continuous (fun x ↦ if S.Nonempty then max (1 - t * infDist x S) 0 else 0)
  by_cases h : S.Nonempty <;> simp only [h, ↓reduceIte] <;> fun_prop

private lemma bump_bounds {t : ℝ} (ht : 0 ≤ t) (S : Set X) (x : X) :
    0 ≤ bump t S x ∧ bump t S x ≤ 1 := by
  classical
  by_cases h : S.Nonempty
  · simp only [bump, if_pos h]
    exact ⟨le_max_right .., max_le (sub_le_self _ (mul_nonneg ht infDist_nonneg)) zero_le_one⟩
  · simp [bump, h]

private lemma bump_holder {t α : ℝ} (ht : 0 ≤ t) (hα : 0 < α) (hα' : α ≤ 1)
    (S : Set X) (x y : X) :
    |bump t S x - bump t S y| ≤ t ^ α * dist x y ^ α := by
  classical
  rw [← Real.mul_rpow ht dist_nonneg]
  have hnon : 0 ≤ t * dist x y := mul_nonneg ht dist_nonneg
  by_cases hsmall : t * dist x y ≤ 1
  · refine le_trans ?_ (show t * dist x y ≤ (t * dist x y) ^ α by
      simpa using Real.rpow_le_rpow_of_exponent_ge' hnon hsmall hα.le hα')
    by_cases hS : S.Nonempty
    · simp only [bump, if_pos hS]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      have hp := (lipschitz_infDist_pt S).dist_le_mul x y
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hp
      calc
        |(1 - t * infDist x S) - (1 - t * infDist y S)| =
            t * |infDist x S - infDist y S| := by
              rw [show (1 - t * infDist x S) - (1 - t * infDist y S) =
                -(t * (infDist x S - infDist y S)) by ring, abs_neg, abs_mul, abs_of_nonneg ht]
        _ ≤ _ := mul_le_mul_of_nonneg_left hp ht
    · simpa [bump, hS] using hnon
  · refine le_trans ?_ (Real.one_le_rpow (le_of_not_ge hsmall) hα.le)
    have hx := bump_bounds ht S x
    have hy := bump_bounds ht S y
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma bump_sample {I : Type*} {t : ℝ} (ht : 0 < t) (z : I → X)
    (hz : ∀ ⦃a b⦄, a ≠ b → 1 / t ≤ dist (z a) (z b)) (b : I → Bool) (i : I) :
    bump t (z '' {a | b a = true}) (z i) = if b i = true then 1 else 0 := by
  classical
  let S := z '' {a | b a = true}
  change bump t S (z i) = _
  by_cases hi : b i = true
  · have hm : z i ∈ S := ⟨i, hi, rfl⟩
    simp [bump, hi, Set.nonempty_of_mem hm, infDist_zero_of_mem hm]
  · rw [if_neg hi]
    by_cases hS : S.Nonempty
    · have hd : 1 / t ≤ infDist (z i) S := (le_infDist hS).2 (by
        rintro _ ⟨j, hj, rfl⟩
        exact hz (fun e ↦ hi (e ▸ hj)))
      have hmul := (div_le_iff₀ ht).1 hd
      simp [bump, hS, max_eq_right (show 1 - t * infDist (z i) S ≤ 0 by
        linarith [mul_comm t (infDist (z i) S)])]
    · simp [bump, hS]

end Bumps

private theorem lower_bound (n m : ℕ) (α L r : ℝ) (hα : 0 < α) (hα' : α ≤ 1)
    (hL : 0 < L) (ε : ℝ≥0) (hε : 0 < ε) (hr : 3 * (ε : ℝ) ≤ r)
    (hsize : 6 * (ε : ℝ) ≤ L) :
    (2 : ℕ∞) ^ (m * (⌊(L / (6 * (ε : ℝ))) ^ α⁻¹⌋₊ + 1) ^ n) ≤
      externalCoveringNumber ε (holderBall n m α L r) := by
  classical
  have he : 0 < (ε : ℝ) := hε
  let A : ℝ := 3 * ε
  have hA : 0 < A := by dsimp [A]; positivity
  let t : ℝ := (L / (6 * (ε : ℝ))) ^ α⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have hcoef : A * t ^ α = L / 2 := by
    dsimp [A, t]
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne', Real.rpow_one]
    field_simp
    <;> ring
  let Code := Fin m × Grid n t → Bool
  let active (b : Code) (j : Fin m) : Set (Cube n) :=
    site ht '' {i | b (j, i) = true}
  let F (b : Code) : C(Cube n, Fin m → ℝ) :=
    ⟨fun x j ↦ A * bump t (active b j) x,
      continuous_pi fun j ↦ continuous_const.mul (continuous_bump t (active b j))⟩
  have hcoord (b : Code) (x : Cube n) (j : Fin m) : |F b x j| ≤ A := by
    have h := bump_bounds ht.le (active b j) x
    change |A * bump t (active b j) x| ≤ A
    rw [abs_of_nonneg (mul_nonneg hA.le h.1)]
    exact mul_le_of_le_one_right hA.le h.2
  have hsub : Set.range F ⊆ holderBall n m α L r := by
    rintro _ ⟨b, rfl⟩
    refine ⟨fun x j ↦ (hcoord b x j).trans hr, L / 2, by positivity, ?_, ?_⟩
    · have hb : ‖F b‖ ≤ A := (ContinuousMap.norm_le _ hA.le).2 (fun x ↦
        (pi_norm_le_iff_of_nonneg hA.le).2 fun j ↦ hcoord b x j)
      dsimp [A] at hb
      linarith
    · intro x y
      refine (dist_pi_le_iff (by positivity)).2 fun j ↦ ?_
      change |A * bump t (active b j) x - A * bump t (active b j) y| ≤ _
      rw [← mul_sub, abs_mul, abs_of_pos hA, ← hcoef, mul_assoc A (t ^ α) (dist x y ^ α)]
      exact mul_le_mul_of_nonneg_left (bump_holder ht.le hα hα' (active b j) x y) hA.le
  have hsamp (b : Code) (j : Fin m) (i : Grid n t) :
      F b (site ht i) j = A * (if b (j, i) = true then 1 else 0) := by
    exact congrArg (A * ·) (bump_sample ht (site ht) (fun _ _ ↦ site_sep ht)
      (fun k ↦ b (j, k)) i)
  have hsep {b c : Code} (h : b ≠ c) : 2 * (ε : ℝ) < dist (F b) (F c) := by
    obtain ⟨⟨j, i⟩, hj⟩ := Function.ne_iff.mp h
    have hpoint : dist (F b (site ht i) j) (F c (site ht i) j) = A := by
      rw [Real.dist_eq, hsamp, hsamp]
      cases hb : b (j, i) <;> cases hc : c (j, i) <;> simp [hb, hc, abs_of_pos hA] at hj ⊢
    have hle := (dist_le_pi_dist (F b (site ht i)) (F c (site ht i)) j).trans
      (ContinuousMap.dist_apply_le_dist (f := F b) (g := F c) (site ht i))
    rw [hpoint] at hle
    dsimp [A] at hle
    linarith
  have hinj : Function.Injective F := by
    intro b c h
    by_contra hne
    have hlt := hsep hne
    rw [h, dist_self] at hlt
    linarith
  have hseparated : Metric.IsSeparated ((2 * ε : ℝ≥0) : ℝ≥0∞) (Set.range F) := by
    rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ hne
    rw [edist_nndist, ENNReal.coe_lt_coe]
    change ((2 * ε : ℝ≥0) : ℝ) < dist (F b) (F c)
    simpa using hsep (fun e ↦ hne (congrArg F e))
  calc
    (2 : ℕ∞) ^ (m * (⌊t⌋₊ + 1) ^ n) = ENat.card Code := by
      simp [Code, Grid, ENat.card_eq_coe_fintype_card]
    _ ≤ (Set.range F).encard := hinj.encard_range
    _ ≤ packingNumber (2 * ε) (holderBall n m α L r) :=
      le_iSup_of_le (Set.range F) <| le_iSup_of_le hsub <| le_iSup_of_le hseparated le_rfl
    _ ≤ _ := packingNumber_two_mul_le_externalCoveringNumber _ _

end OMA.S_mo_397935

theorem OMA.solution : type_of% @OMA.S_mo_397935.main := by
  intro n m _ _ α L r hα hα' hL _ ε hε hr hsize
  exact OMA.S_mo_397935.lower_bound n m α L r hα hα' hL ε hε hr hsize
