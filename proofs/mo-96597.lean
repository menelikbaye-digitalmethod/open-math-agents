import OMAStatements.S_mo_96597
import Mathlib

/-!
* Upper bound: query `Wᵀ e_j` for `j < n - 1`; this gives the rows `j < n - 1` of `W`, and the
  last row's squares follow from the unit columns: `W_{n-1,i}² = 1 - ∑_{j<n-1} W_{j,i}²`.
* Lower bound: run the strategy on `W = 1`; its at most `n - 2` query vectors `q_t` span a
  space whose orthogonal complement `K` has dimension at least 2, so `K` contains `u` with two
  nonzero coordinates. The reflection `R = 1 - (2/‖u‖²) u uᵀ` is orthogonal and symmetric and
  fixes every `q_t`, so the strategy sees the same answers for `R` as for `1`. For `i` maximizing
  `σ_i²` on the support of `u`, the column norm of `Σ R` at `i` is a weighted average of the
  `σ_j²` that puts positive weight on some `j` with `σ_j² < σ_i²`, so it differs from `|σ_i|`.
-/

open Matrix OMA.S_mo_96597

namespace PF39_mo_96597

/-- The basis vector `e_j`, indexed by a natural number. -/
def ev (n j : ℕ) : Fin n → ℝ := fun i => if (i : ℕ) = j then 1 else 0

/-- Query `Wᵀ e_j` where `j` is the number of answers so far. -/
def stepU (n : ℕ) : List (Fin n → ℝ) → Bool × (Fin n → ℝ) := fun L => (true, ev n L.length)

/-- Rebuild the column norms from the first `n - 1` rows. -/
noncomputable def outU (n : ℕ) (σ : Fin n → ℝ) : List (Fin n → ℝ) → Fin n → ℝ := fun L i =>
  Real.sqrt (∑ j : Fin n, σ j ^ 2 * (if (j : ℕ) < n - 1 then (L.getD j 0 i) ^ 2
     else 1 - ∑ l : Fin n, if (l : ℕ) < n - 1 then (L.getD l 0 i) ^ 2 else 0))

lemma transcript_stepU {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    transcript W (stepU n) t = (List.range t).map (fun j => Wᵀ *ᵥ ev n j) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [transcript, ih, List.range_succ, List.map_append]
    simp [stepU, answer]

lemma mulVec_ev {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (l : Fin n) (i : Fin n) :
    (Wᵀ *ᵥ ev n l) i = W l i := by
  have h : ∀ m : Fin n, ((m : ℕ) = (l : ℕ)) ↔ m = l := fun m => by simp [Fin.ext_iff]
  simp only [mulVec, dotProduct, ev, transpose_apply, h, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma col_unit {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (hW : W ∈ orthogonalGroup (Fin n) ℝ)
    (i : Fin n) : ∑ l, W l i ^ 2 = 1 := by
  have h := (mem_orthogonalGroup_iff' (A := W)).1 hW
  have h2 := congrFun (congrFun h i) i
  simp only [mul_apply, star_apply, star_trivial, one_apply_eq] at h2
  rw [← h2]
  exact Finset.sum_congr rfl (fun l _ => by rw [transpose_apply]; ring)

lemma upper (n : ℕ) (σ : Fin n → ℝ) : Computes σ (n - 1) (stepU n) (outU n σ) := by
  intro W hW
  funext i
  unfold colNorms outU
  congr 1
  have hget : ∀ l : Fin n, (l : ℕ) < n - 1 →
      (transcript W (stepU n) (n - 1)).getD l 0 i = W l i := by
    intro l hl
    rw [transcript_stepU]
    simp [List.getD_eq_getElem?_getD, hl, mulVec_ev]
  apply Finset.sum_congr rfl
  intro j _
  rw [diagonal_mul, mul_pow]
  congr 1
  by_cases hj : (j : ℕ) < n - 1
  · rw [if_pos hj, hget j hj]
  · rw [if_neg hj]
    have hs : ∑ l : Fin n, (if (l : ℕ) < n - 1 then
        ((transcript W (stepU n) (n - 1)).getD l 0 i) ^ 2 else 0) =
        ∑ l : Fin n, (if (l : ℕ) < n - 1 then W l i ^ 2 else 0) := by
      apply Finset.sum_congr rfl
      intro l _
      split_ifs with hl
      · rw [hget l hl]
      · rfl
    have e1 : ∀ l : Fin n, W l i ^ 2 =
        (if (l : ℕ) < n - 1 then W l i ^ 2 else 0) + (if l = j then W l i ^ 2 else 0) := by
      intro l
      split_ifs with h1 h2 h2
      · subst h2; exact absurd h1 hj
      · ring
      · ring
      · exfalso
        apply h2
        apply Fin.ext
        have := l.2
        have := j.2
        omega
    have hsum := col_unit W hW i
    rw [Finset.sum_congr rfl (fun l _ => e1 l), Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
    simp only [Finset.mem_univ, if_true] at hsum
    rw [hs]
    linarith

lemma two_support {n k : ℕ} (hk : k + 2 ≤ n) (Q : Matrix (Fin k) (Fin n) ℝ) :
    ∃ u : Fin n → ℝ, Q *ᵥ u = 0 ∧ ∃ i1 i2, i1 ≠ i2 ∧ u i1 ≠ 0 ∧ u i2 ≠ 0 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Q)
  set K := LinearMap.ker (Matrix.mulVecLin Q)
  have hr : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin Q)) ≤ k := by
    have := Submodule.finrank_le (LinearMap.range (Matrix.mulVecLin Q))
    simpa using this
  rw [Module.finrank_fin_fun] at hrn
  have hK : 2 ≤ Module.finrank ℝ K := by omega
  by_contra hno
  push Not at hno
  have hno' : ∀ w : K, ∀ i j : Fin n, i ≠ j → (w : Fin n → ℝ) i ≠ 0 → (w : Fin n → ℝ) j = 0 := by
    intro w i j hij hi
    have hw : Q *ᵥ (w : Fin n → ℝ) = 0 := by
      have := w.2
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
      exact this
    exact hno _ hw i j hij hi
  have : Module.finrank ℝ K ≤ 1 := by
    rw [finrank_le_one_iff]
    by_cases hz : ∀ w : K, w = 0
    · exact ⟨0, fun w => ⟨0, by rw [hz w, zero_smul]⟩⟩
    · push Not at hz
      obtain ⟨w0, hw0⟩ := hz
      have : (w0 : Fin n → ℝ) ≠ 0 := by
        intro h; apply hw0; exact Subtype.ext h
      obtain ⟨i, hi0⟩ := Function.ne_iff.1 this
      have hi : (w0 : Fin n → ℝ) i ≠ 0 := by simpa using hi0
      refine ⟨w0, fun w => ⟨(w : Fin n → ℝ) i / (w0 : Fin n → ℝ) i, ?_⟩⟩
      apply Subtype.ext
      funext l
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hl : l = i
      · subst hl
        field_simp
      · have h0 : (w0 : Fin n → ℝ) l = 0 := hno' w0 i l (Ne.symm hl) hi
        rw [h0, mul_zero]
        by_contra hwl
        have hwi : (w : Fin n → ℝ) i = 0 := hno' w l i hl (Ne.symm hwl)
        have h2 := hno' (w + w0) l i hl (by
          simp only [Submodule.coe_add, Pi.add_apply, h0, add_zero]; exact Ne.symm hwl)
        simp only [Submodule.coe_add, Pi.add_apply, hwi, zero_add] at h2
        exact hi h2
  omega

lemma main_lower (n : ℕ) (σ : Fin n → ℝ) (hσ : Function.Injective (fun i => σ i ^ 2)) (k : ℕ)
    (hk : k + 2 ≤ n) (step : List (Fin n → ℝ) → Bool × (Fin n → ℝ))
    (output : List (Fin n → ℝ) → Fin n → ℝ) : ¬ Computes σ k step output := by
  intro hC
  set q : ℕ → (Fin n → ℝ) := fun t => (step (transcript 1 step t)).2 with hq
  set Q : Matrix (Fin k) (Fin n) ℝ := Matrix.of fun t j => q t j with hQ
  obtain ⟨u, hQu, i1, i2, h12, hu1, hu2⟩ := two_support hk Q
  have horth : ∀ t < k, u ⬝ᵥ q t = 0 := by
    intro t ht
    have := congrFun hQu ⟨t, ht⟩
    simp only [mulVec, hQ, Pi.zero_apply] at this
    rw [dotProduct_comm]
    exact this
  set N : ℝ := u ⬝ᵥ u with hN
  have hNpos : 0 < N := by
    rw [hN, dotProduct]
    apply Finset.sum_pos' (fun j _ => mul_self_nonneg _)
    exact ⟨i1, Finset.mem_univ _, mul_self_pos.2 hu1⟩
  set c : ℝ := 2 / N with hc
  have hc0 : c ≠ 0 := by positivity
  set R : Matrix (Fin n) (Fin n) ℝ := 1 - c • vecMulVec u u with hR
  have hRij : ∀ j i, R j i = (if j = i then 1 else 0) - c * (u j * u i) := by
    intro j i
    simp [hR, Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply]
  have hRv : ∀ v, u ⬝ᵥ v = 0 → R *ᵥ v = v := by
    intro v hv
    rw [hR, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, hv]
    simp
  have hRT : Rᵀ = R := by
    rw [hR, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
  have hMM : vecMulVec u u * vecMulVec u u = N • vecMulVec u u := by
    rw [vecMulVec_mul_vecMulVec]
    ext a b
    simp only [vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hRR : R * R = 1 := by
    have e : R * R = 1 - (2 * c - c ^ 2 * N) • vecMulVec u u := by
      rw [hR]
      simp only [mul_sub, sub_mul, one_mul, mul_one, smul_mul_smul_comm, hMM, smul_smul]
      module
    have hcN : c * N = 2 := by
      rw [hc]; field_simp
    have hz : 2 * c - c ^ 2 * N = 0 := by
      linear_combination (-c) * hcN
    rw [e, hz, zero_smul, sub_zero]
  have hRorth : R ∈ orthogonalGroup (Fin n) ℝ := by
    rw [mem_orthogonalGroup_iff]
    simp only [conjTranspose_eq_transpose_of_trivial, hRT, hRR]
  have htr : ∀ t ≤ k, transcript R step t = transcript 1 step t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [transcript, transcript, ih (by omega)]
      congr 2
      have hqt := hRv (q t) (horth t (by omega))
      unfold answer
      split_ifs
      · rw [hRT, transpose_one, one_mulVec]; exact hqt
      · rw [one_mulVec]; exact hqt
  have heq : colNorms σ R = colNorms σ 1 := by
    rw [← hC R hRorth, ← hC 1 (one_mem _), htr k le_rfl]
  -- the index maximizing σ² on the support of u
  set S := Finset.univ.filter (fun j => u j ≠ 0) with hS
  obtain ⟨i, hiS, hmax⟩ := S.exists_max_image (fun j => σ j ^ 2)
    ⟨i1, by simp [hS, hu1]⟩
  have hui : u i ≠ 0 := by simpa [hS] using hiS
  obtain ⟨j0, hj0i, hj0⟩ : ∃ j0, j0 ≠ i ∧ u j0 ≠ 0 := by
    by_cases h : i1 = i
    · exact ⟨i2, fun h' => h12 (h.trans h'.symm), hu2⟩
    · exact ⟨i1, h, hu1⟩
  have hcol : ∑ j, R j i ^ 2 = 1 := by
    have h2 := congrFun (congrFun hRR i) i
    simp only [mul_apply, one_apply_eq] at h2
    rw [← h2]
    apply Finset.sum_congr rfl
    intro j _
    have : R i j = R j i := by
      have := congrFun (congrFun hRT j) i
      simpa [transpose_apply] using this
    rw [this]; ring
  have hlt : ∑ j, ((diagonal σ * R) j i) ^ 2 <
      ∑ j, ((diagonal σ * (1 : Matrix (Fin n) (Fin n) ℝ)) j i) ^ 2 := by
    have r1 : ∑ j, ((diagonal σ * (1 : Matrix (Fin n) (Fin n) ℝ)) j i) ^ 2 = σ i ^ 2 := by
      simp only [mul_one, diagonal_apply, ite_pow, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have r2 : ∑ j, ((diagonal σ * R) j i) ^ 2 =
        σ i ^ 2 * ∑ j, R j i ^ 2 - ∑ j, (σ i ^ 2 - σ j ^ 2) * R j i ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [diagonal_mul]
      ring
    rw [r1, r2, hcol, mul_one]
    have hpos : 0 < ∑ j, (σ i ^ 2 - σ j ^ 2) * R j i ^ 2 := by
      apply Finset.sum_pos'
      · intro j _
        by_cases hj : u j = 0
        · by_cases hji : j = i
          · subst hji; simp
          · rw [hRij, if_neg hji, hj]; simp
        · have := hmax j (by simp [hS, hj])
          exact mul_nonneg (by linarith) (sq_nonneg _)
      · refine ⟨j0, Finset.mem_univ _, ?_⟩
        have hle := hmax j0 (by simp [hS, hj0])
        have hne : σ j0 ^ 2 ≠ σ i ^ 2 := fun h => hj0i (hσ h)
        have hlt : σ j0 ^ 2 < σ i ^ 2 := lt_of_le_of_ne hle hne
        have hR0 : R j0 i ≠ 0 := by
          rw [hRij, if_neg hj0i, zero_sub, neg_ne_zero]
          exact mul_ne_zero hc0 (mul_ne_zero hj0 hui)
        exact mul_pos (by linarith) (by positivity)
    linarith
  have hne := congrFun heq i
  unfold colNorms at hne
  have := Real.sqrt_lt_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg _)) hlt
  rw [hne] at this
  exact lt_irrefl _ this

end PF39_mo_96597

theorem OMA.solution : type_of% @OMA.S_mo_96597.main := by
  intro n σ hσ
  exact ⟨⟨_, _, PF39_mo_96597.upper n σ⟩,
    fun k hk step output => PF39_mo_96597.main_lower n σ hσ k hk step output⟩
