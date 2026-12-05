import OMAStatements.S_mo_349074

namespace Proof_S_mo_349074

open Matrix

/-- Turn row sums into matching weighted column sums by taking a left null vector. -/
private lemma balanced_weights {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (hC : ∀ i j, 0 ≤ C i j) :
    ∃ w : ι → ℝ, w ≠ 0 ∧ (∀ i, 0 ≤ w i) ∧
      ∀ i, ∑ j, C j i * w j = (∑ j, C i j) * w i := by
  let u (i : ι) := ∑ j, C i j
  let L : Matrix ι ι ℝ := Matrix.diagonal u - C
  have hones : (fun _ : ι => (1 : ℝ)) ≠ 0 := by
    intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hi := congrFun h i
    exact one_ne_zero hi
  have hL : L *ᵥ (fun _ => (1 : ℝ)) = 0 := by
    unfold L
    rw [Matrix.sub_mulVec]
    funext i
    rw [Pi.sub_apply, Matrix.mulVec_diagonal]
    simp [u, Matrix.mulVec, dotProduct]
  have hdet := Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hones, hL⟩
  obtain ⟨v, hv, hvL⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  let w (i : ι) := |v i|
  have hw : w ≠ 0 := by
    intro hz
    apply hv
    ext i
    exact abs_eq_zero.mp (congrFun hz i)
  have hle (i : ι) : u i * w i ≤ ∑ j, C j i * w j := by
    have heq : u i * v i = ∑ j, C j i * v j := by
      have hv' : v ᵥ* Matrix.diagonal u - v ᵥ* C = 0 := by
        simpa only [L, Matrix.vecMul_sub] using hvL
      have h := congrFun hv' i
      change (v ᵥ* Matrix.diagonal u) i - (v ᵥ* C) i = 0 at h
      rw [sub_eq_zero, Matrix.vecMul_diagonal] at h
      simpa only [Matrix.vecMul, dotProduct, mul_comm] using h
    have hu : 0 ≤ u i := Finset.sum_nonneg fun j _ => hC i j
    calc
      u i * w i = |u i * v i| := by rw [abs_mul, abs_of_nonneg hu]
      _ = |∑ j, C j i * v j| := by rw [heq]
      _ ≤ ∑ j, C j i * w j := by
        simpa only [w, abs_mul, abs_of_nonneg (hC _ _)] using
          (Finset.abs_sum_le_sum_abs (fun j => C j i * v j) Finset.univ)
  have hs : (∑ i, ∑ j, C j i * w j) = ∑ i, u i * w i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul ..).symm
  refine ⟨w, hw, fun i => abs_nonneg _, fun i => ?_⟩
  apply le_antisymm _ (hle i)
  by_contra! hlt
  exact (ne_of_lt (Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hlt⟩))
    hs.symm

private def sign (s : Bool) : ℝ := if s then 1 else -1

private lemma sign_sq (s : Bool) : sign s ^ 2 = 1 := by cases s <;> norm_num [sign]

private lemma sign_abs (s : Bool) : |sign s| = 1 := by cases s <;> norm_num [sign]

private lemma sign_not (s : Bool) : sign (!s) = -sign s := by cases s <;> norm_num [sign]

/-- Maximizing the squared norm of the signed sum gives a lower bound in each row. -/
private lemma signed_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (w : ι → ℝ) :
    ∃ s : ι → Bool, ∃ x : ι → ℝ,
      (∀ j, x j = ∑ i, sign (s i) * w i * B i j) ∧
      ∀ i, 0 < w i → w i * (∑ j, B i j ^ 2) ≤ sign (s i) * B.mulVec x i := by
  let X (s : ι → Bool) (j : ι) := ∑ i, sign (s i) * w i * B i j
  let energy (s : ι → Bool) := ∑ j, X s j ^ 2
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image Finset.univ energy
    ⟨fun _ => true, Finset.mem_univ _⟩
  refine ⟨s, X s, fun _ => rfl, fun i hwi => ?_⟩
  let t := Function.update s i (!s i)
  have hchange (j : ι) : X t j = X s j - 2 * (sign (s i) * w i * B i j) := by
    unfold X
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have he : (∑ k ∈ Finset.univ.erase i, sign (t k) * w k * B k j) =
        ∑ k ∈ Finset.univ.erase i, sign (s k) * w k * B k j := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [show t k = s k from Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _]
    rw [he, show t i = !s i from Function.update_self _ _ _, sign_not]
    ring
  have hdiff : energy t - energy s =
      4 * w i * (w i * (∑ j, B i j ^ 2) - sign (s i) * B.mulVec (X s) i) := by
    unfold energy
    rw [← Finset.sum_sub_distrib]
    simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hchange]
    ring_nf
    simp only [sign_sq, one_mul]
  have hnonpos : 4 * w i *
      (w i * (∑ j, B i j ^ 2) - sign (s i) * B.mulVec (X s) i) ≤ 0 := by
    rw [← hdiff]
    exact sub_nonpos.mpr (hs t (Finset.mem_univ _))
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hnonpos (by positivity : 0 < 4 * w i))

private lemma shifted_bound {l u w t : ℝ} (hl : |l| ≤ 1)
    (h : |t - l * u * w| ≤ u * w) :
    |t| - l * t ≤ (1 - l ^ 2) * u * w := by
  have hl₁ := (abs_le.mp hl).1
  have hl₂ := (abs_le.mp hl).2
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    have hb : t ≤ (1 + l) * u * w := by nlinarith only [hhi]
    calc
      t - l * t = (1 - l) * t := by ring
      _ ≤ (1 - l) * ((1 + l) * u * w) :=
        mul_le_mul_of_nonneg_left hb (by linarith)
      _ = _ := by ring
  · rw [abs_of_nonpos (le_of_not_ge ht)]
    have hb : -t ≤ (1 - l) * u * w := by nlinarith only [hlo]
    calc
      -t - l * t = (1 + l) * (-t) := by ring
      _ ≤ (1 + l) * ((1 - l) * u * w) :=
        mul_le_mul_of_nonneg_left hb (by linarith)
      _ = _ := by ring

lemma solve (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hn : 1 < n)
    (hrows : ∀ i, ∑ j, A i j ^ 2 = (n : ℝ) - 1) :
    ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i, |x i| ≤ |A.mulVec x i| := by
  classical
  by_cases hdiag : ∃ i, 1 ≤ |A i i|
  · obtain ⟨i, hi⟩ := hdiag
    refine ⟨Pi.single i 1, ?_, fun j => ?_⟩
    · intro h
      have h' := congrFun h i
      simp at h'
    · by_cases hj : j = i
      · subst j
        simpa [Matrix.mulVec_single] using hi
      · simp [Pi.single_eq_of_ne hj]
  push Not at hdiag
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let r : ℝ := (n : ℝ) - 1
  have hr : 1 ≤ r := by
    have hcast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    dsimp [r]
    linarith
  have hrpos : 0 < r := by linarith
  let a (i : Fin n) := A i i
  let C : Matrix (Fin n) (Fin n) ℝ := fun i j => if j = i then 0 else |A i j|
  let u (i : Fin n) := ∑ j, C i j
  have hC (i j : Fin n) : 0 ≤ C i j := by unfold C; split <;> positivity
  have hu (i : Fin n) : 0 ≤ u i := Finset.sum_nonneg fun j _ => hC i j
  have hu_erase (i : Fin n) : u i = ∑ j ∈ Finset.univ.erase i, |A i j| := by
    unfold u
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [C, if_pos rfl, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    simp [Finset.ne_of_mem_erase hj]
  have hrow_erase (i : Fin n) : (∑ j ∈ Finset.univ.erase i, A i j ^ 2) = r - a i ^ 2 := by
    have h := Finset.sum_erase_add Finset.univ (fun j => A i j ^ 2) (Finset.mem_univ i)
    rw [hrows] at h
    exact eq_sub_of_add_eq h
  have hcard (i : Fin n) : ((Finset.univ.erase i).card : ℝ) = r := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  have huSq (i : Fin n) : u i ^ 2 ≤ r * (r - a i ^ 2) := by
    rw [hu_erase]
    calc
      _ ≤ ((Finset.univ.erase i).card : ℝ) *
          ∑ j ∈ Finset.univ.erase i, |A i j| ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      _ = _ := by simp only [sq_abs, hcard, hrow_erase]
  have hur (i : Fin n) : u i ≤ r := by
    by_contra! h
    have hbad := mul_pos (sub_pos.mpr h) (show 0 < u i + r by linarith)
    nlinarith [huSq i, mul_nonneg hrpos.le (sq_nonneg (a i))]
  have hgap (i : Fin n) : a i ^ 2 ≤ (r - u i) * (1 + u i) := by
    have hp := mul_nonneg (mul_nonneg (sub_nonneg.mpr (hur i)) (hu i))
      (sub_nonneg.mpr hr)
    have h : r * (a i ^ 2) ≤ r * ((r - u i) * (1 + u i)) := by
      nlinarith only [huSq i, hp]
    exact le_of_mul_le_mul_left h hrpos
  -- The new diagonal is l i * u i, so the two endpoints of the
  -- signed coordinate interval give the same upper bound.
  let l (i : Fin n) := a i / (1 + u i)
  have hden (i : Fin n) : 0 < 1 + u i := by linarith [hu i]
  have hfactor (i : Fin n) : a i = l i * (1 + u i) := by
    dsimp [l]
    exact (div_mul_cancel₀ _ (ne_of_gt (hden i))).symm
  have hl (i : Fin n) : |l i| ≤ 1 := by
    rw [show l i = a i / (1 + u i) from rfl, abs_div, abs_of_pos (hden i),
      div_le_iff₀ (hden i), one_mul]
    exact (hdiag i).le.trans (by linarith [hu i])
  let B : Matrix (Fin n) (Fin n) ℝ := A - Matrix.diagonal l
  have hBdiag (i : Fin n) : B i i = l i * u i := by
    have he : B i i = a i - l i := by simp [B, a]
    rw [he]
    nlinarith only [hfactor i]
  have hBoff {i j : Fin n} (h : i ≠ j) : B i j = A i j := by
    simp [B, Matrix.diagonal_apply_ne _ h]
  have hBrow (i : Fin n) : (∑ j, B i j ^ 2) = r - a i ^ 2 + (l i * u i) ^ 2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hBdiag, ← hrow_erase]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [hBoff (Finset.ne_of_mem_erase hj).symm]
  have hBbound (i : Fin n) : (1 - l i ^ 2) * u i ≤ ∑ j, B i j ^ 2 := by
    have h : (1 + u i) * l i ^ 2 ≤ r - u i := by
      apply le_of_mul_le_mul_right _ (hden i)
      calc
        ((1 + u i) * l i ^ 2) * (1 + u i) = a i ^ 2 := by rw [hfactor]; ring
        _ ≤ (r - u i) * (1 + u i) := hgap i
    rw [hBrow, hfactor i]
    nlinarith only [h]
  obtain ⟨w, hw, hwnonneg, hbalance⟩ := balanced_weights C hC
  obtain ⟨s, x, hx, hbang⟩ := signed_sum B w
  have hoff (i : Fin n) :
      |sign (s i) * x i - l i * u i * w i| ≤ u i * w i := by
    have hx' : x i =
        (∑ j ∈ Finset.univ.erase i, sign (s j) * w j * A j i) +
          sign (s i) * w i * (l i * u i) := by
      rw [hx, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), hBdiag]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by rw [hBoff (Finset.ne_of_mem_erase hj)]
    have hc' : u i * w i = ∑ j ∈ Finset.univ.erase i, |A j i| * w j := by
      rw [show u i * w i = ∑ j, C j i * w j from (hbalance i).symm,
        ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp only [C, if_pos rfl, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun j hj => by simp [Ne.symm (Finset.ne_of_mem_erase hj)]
    rw [hx', hc', mul_add, show sign (s i) * (sign (s i) * w i * (l i * u i)) =
        l i * u i * w i by
          calc
            _ = sign (s i) ^ 2 * (l i * u i * w i) := by ring
            _ = _ := by rw [sign_sq, one_mul],
      add_sub_cancel_right, abs_mul, sign_abs, one_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [abs_mul, abs_mul, sign_abs, one_mul, abs_of_nonneg (hwnonneg j), mul_comm])
  have habs (i : Fin n) : |sign (s i) * x i| = |x i| := by rw [abs_mul, sign_abs, one_mul]
  have hAz (i : Fin n) : A.mulVec x i = B.mulVec x i + l i * x i := by
    have he : A = B + Matrix.diagonal l := by simp [B]
    nth_rw 1 [he]
    rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
  refine ⟨x, ?_, fun i => ?_⟩
  · intro hz
    have hpos : ∃ i, 0 < w i := by
      by_contra! h
      apply hw
      ext i
      exact le_antisymm (h i) (hwnonneg i)
    obtain ⟨i, hi⟩ := hpos
    have hb := hbang i hi
    rw [hz, Matrix.mulVec_zero, Pi.zero_apply, mul_zero] at hb
    have haa : a i ^ 2 < 1 := by
      have h := hdiag i
      change |a i| < 1 at h
      rw [← sq_abs (a i)]
      nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1 + |a i| by positivity)]
    have hrowPos : 0 < ∑ j, B i j ^ 2 := by
      rw [hBrow]
      linarith [sq_nonneg (l i * u i)]
    exact (not_lt_of_ge hb) (mul_pos hi hrowPos)
  · by_cases hi : 0 < w i
    · have hs := shifted_bound (hl i) (hoff i)
      rw [habs] at hs
      have hb := hbang i hi
      have hbr := mul_le_mul_of_nonneg_left (hBbound i) (hwnonneg i)
      calc
        |x i| ≤ sign (s i) * A.mulVec x i := by
          rw [hAz]
          nlinarith only [hs, hb, hbr]
        _ ≤ |A.mulVec x i| := by
          have h := le_abs_self (sign (s i) * A.mulVec x i)
          rwa [abs_mul, sign_abs, one_mul] at h
    · have hzero : w i = 0 := le_antisymm (le_of_not_gt hi) (hwnonneg i)
      have h := hoff i
      rw [hzero, mul_zero, mul_zero, sub_zero, habs] at h
      exact h.trans (abs_nonneg _)

end Proof_S_mo_349074

theorem OMA.solution : type_of% @OMA.S_mo_349074.main := by
  exact Proof_S_mo_349074.solve
