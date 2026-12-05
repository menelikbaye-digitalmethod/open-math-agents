import OMAStatements.S_mo_508775

/-!
# Proof of the Minkowski Gram matrix characterization of spacelike simplices (MO 508775)
-/

namespace OMA.P_mo_508775

open OMA.S_mo_508775 BigOperators

private lemma minkowski_comm {d : ℕ} (u v : Fin (d + 1) → ℝ) :
    minkowski u v = minkowski v u := by
  unfold minkowski
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma minkowski_sum_left {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Fin (d + 1) → ℝ) (v : Fin (d + 1) → ℝ) :
    minkowski (∑ k ∈ s, f k) v = ∑ k ∈ s, minkowski (f k) v := by
  unfold minkowski
  simp only [Finset.sum_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

private lemma minkowski_sum_right {d : ℕ} {ι : Type*} (s : Finset ι)
    (u : Fin (d + 1) → ℝ) (g : ι → Fin (d + 1) → ℝ) :
    minkowski u (∑ k ∈ s, g k) = ∑ k ∈ s, minkowski u (g k) := by
  rw [minkowski_comm, minkowski_sum_left]
  refine Finset.sum_congr rfl fun k _ => minkowski_comm _ _

private lemma minkowski_smul_left {d : ℕ} (c : ℝ) (u v : Fin (d + 1) → ℝ) :
    minkowski (c • u) v = c * minkowski u v := by
  unfold minkowski
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ => by ring

private lemma minkowski_smul_right {d : ℕ} (c : ℝ) (u v : Fin (d + 1) → ℝ) :
    minkowski u (c • v) = c * minkowski u v := by
  rw [minkowski_comm, minkowski_smul_left, minkowski_comm]

private lemma minkowski_linear_comb {d m : ℕ} (x : Fin (m + 1) → Fin (d + 1) → ℝ)
    (c : Fin m → ℝ) :
    minkowski (∑ i : Fin m, c i • (x i.succ - x 0)) (∑ j : Fin m, c j • (x j.succ - x 0)) =
      star c ⬝ᵥ (edgeGram x).mulVec c := by
  rw [minkowski_sum_left]
  simp_rw [minkowski_sum_right, minkowski_smul_left, minkowski_smul_right]
  simp only [dotProduct, Matrix.mulVec, edgeGram, Matrix.of_apply, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma edgeGram_isHermitian {d m : ℕ} (x : Fin (m + 1) → Fin (d + 1) → ℝ) :
    (edgeGram x).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, edgeGram, Matrix.of_apply]
  exact minkowski_comm _ _

private lemma convexHull_mem_of_weights {d m : ℕ} (x : Fin (m + 1) → Fin (d + 1) → ℝ)
    (w : Fin (m + 1) → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) :
    (∑ k : Fin (m + 1), w k • x k) ∈ convexHull ℝ (Set.range x) := by
  have hcm : Finset.univ.centerMass w x = ∑ k : Fin (m + 1), w k • x k := by
    simp [Finset.centerMass, hw1]
  rw [← hcm]
  exact (convex_convexHull ℝ (Set.range x)).centerMass_mem
    (fun k _ => hw0 k) (by rw [hw1]; norm_num)
    (fun k _ => subset_convexHull ℝ (Set.range x) (Set.mem_range_self k))

private lemma exists_weights_of_mem_convexHull {d m : ℕ} (x : Fin (m + 1) → Fin (d + 1) → ℝ)
    {u : Fin (d + 1) → ℝ} (hu : u ∈ convexHull ℝ (Set.range x)) :
    ∃ w : Fin (m + 1) → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      u = ∑ k : Fin (m + 1), w k • x k := by
  rw [convexHull_range_eq_exists_affineCombination] at hu
  rcases hu with ⟨s, w, hw0, hw1, rfl⟩
  refine ⟨fun k => if k ∈ s then w k else 0, ?_, ?_, ?_⟩
  · intro k
    dsimp only
    split_ifs with hk
    · exact hw0 k hk
    · exact le_rfl
  · simp [Finset.univ_inter, hw1]
  · rw [Finset.affineCombination_eq_linear_combination s x _ hw1]
    simp [Finset.univ_inter]

theorem proof_main : ∀ (d m : ℕ) (x : Fin (m + 1) → Fin (d + 1) → ℝ),
    (∀ u ∈ convexHull ℝ (Set.range x), ∀ v ∈ convexHull ℝ (Set.range x),
      0 ≤ minkowski (u - v) (u - v)) ↔
    (edgeGram x).PosSemidef := by
  intro d m x
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro hsp
    refine ⟨edgeGram_isHermitian x, fun c => ?_⟩
    let S : ℝ := 1 + ∑ i : Fin m, |c i|
    have hS_pos : 0 < S := by
      have : 0 ≤ ∑ i : Fin m, |c i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    let t : ℝ := 1 / (((m : ℝ) + 1) * S)
    have ht_pos : 0 < t := by positivity
    let w0 : Fin (m + 1) → ℝ := fun _ => 1 / ((m : ℝ) + 1)
    have hw0_nonneg : ∀ k, 0 ≤ w0 k := fun _ => by positivity
    have hw0_sum : ∑ k : Fin (m + 1), w0 k = 1 := by
      simp only [w0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
    let bary : Fin (d + 1) → ℝ := ∑ k : Fin (m + 1), w0 k • x k
    have hbary : bary ∈ convexHull ℝ (Set.range x) :=
      convexHull_mem_of_weights x w0 hw0_nonneg hw0_sum
    let w : Fin (m + 1) → ℝ :=
      Fin.cases (1 / ((m : ℝ) + 1) - t * ∑ i : Fin m, c i)
        (fun i => 1 / ((m : ℝ) + 1) + t * c i)
    have hw_nonneg : ∀ k, 0 ≤ w k := by
      intro k
      refine Fin.cases ?_ ?_ k
      · simp only [w, Fin.cases_zero]
        have habs : ∑ i : Fin m, c i ≤ ∑ i : Fin m, |c i| :=
          Finset.sum_le_sum fun i _ => le_abs_self (c i)
        have hlt : t * ∑ i : Fin m, c i ≤ 1 / ((m : ℝ) + 1) := by
          calc t * ∑ i : Fin m, c i
              ≤ t * ∑ i : Fin m, |c i| := mul_le_mul_of_nonneg_left habs (le_of_lt ht_pos)
            _ ≤ t * S := mul_le_mul_of_nonneg_left (by simp [S]) (le_of_lt ht_pos)
            _ = 1 / ((m : ℝ) + 1) := by
                simp only [t]
                field_simp
        linarith
      · intro i
        simp only [w, Fin.cases_succ]
        have hle : |c i| ≤ ∑ j : Fin m, |c j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i)
        have hneg : -(t * c i) ≤ 1 / ((m : ℝ) + 1) := by
          calc -(t * c i) = t * (-c i) := by ring
            _ ≤ t * |c i| := mul_le_mul_of_nonneg_left (neg_le_abs (c i)) (le_of_lt ht_pos)
            _ ≤ t * S := mul_le_mul_of_nonneg_left (by linarith [show S = 1 + ∑ j : Fin m, |c j| from rfl])
                (le_of_lt ht_pos)
            _ = 1 / ((m : ℝ) + 1) := by
                simp only [t]
                field_simp
        linarith
    have hw_sum : ∑ k : Fin (m + 1), w k = 1 := by
      rw [Fin.sum_univ_succ]
      simp only [w, Fin.cases_zero, Fin.cases_succ, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have : (1 / ((m : ℝ) + 1) - t * ∑ i : Fin m, c i) +
          ((m : ℝ) * (1 / ((m : ℝ) + 1)) + t * ∑ i : Fin m, c i) =
          ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1)) := by ring
      rw [this]
      field_simp
    let u : Fin (d + 1) → ℝ := ∑ k : Fin (m + 1), w k • x k
    have hu : u ∈ convexHull ℝ (Set.range x) :=
      convexHull_mem_of_weights x w hw_nonneg hw_sum
    have hdiff : u - bary = t • ∑ i : Fin m, c i • (x i.succ - x 0) := by
      ext r
      simp only [u, bary, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [w, w0, Fin.cases_zero, Fin.cases_succ, Finset.mul_sum]
      have h1 : ∑ i : Fin m, (1 / ((m : ℝ) + 1) + t * c i) * x i.succ r =
          (∑ i : Fin m, 1 / ((m : ℝ) + 1) * x i.succ r) +
          ∑ i : Fin m, t * c i * x i.succ r := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1]
      have h2 : ∑ i : Fin m, t * (c i * (x i.succ r - x 0 r)) =
          (∑ i : Fin m, t * c i * x i.succ r) - (t * ∑ i : Fin m, c i) * x 0 r := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h2, ← Finset.mul_sum]
      ring
    have hge := hsp u hu bary hbary
    rw [hdiff, minkowski_smul_left, minkowski_smul_right, minkowski_linear_comb] at hge
    have ht2 : 0 < t * t := mul_pos ht_pos ht_pos
    have : 0 ≤ (t * t) * (star c ⬝ᵥ (edgeGram x).mulVec c) := by linarith
    exact nonneg_of_mul_nonneg_right this ht2
  · intro hpsd u hu v hv
    obtain ⟨α, _, hα1, rfl⟩ := exists_weights_of_mem_convexHull x hu
    obtain ⟨β, _, hβ1, rfl⟩ := exists_weights_of_mem_convexHull x hv
    let c : Fin m → ℝ := fun i => α i.succ - β i.succ
    have hdiff : (∑ k : Fin (m + 1), α k • x k) - (∑ k : Fin (m + 1), β k • x k) =
        ∑ i : Fin m, c i • (x i.succ - x 0) := by
      have h0 : α 0 - β 0 = -(∑ i : Fin m, c i) := by
        have hα' : α 0 + ∑ i : Fin m, α i.succ = 1 := by rwa [← Fin.sum_univ_succ]
        have hβ' : β 0 + ∑ i : Fin m, β i.succ = 1 := by rwa [← Fin.sum_univ_succ]
        have hcsum : ∑ i : Fin m, c i = (∑ i : Fin m, α i.succ) - (∑ i : Fin m, β i.succ) := by
          simp [c, Finset.sum_sub_distrib]
        linarith
      ext r
      simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h1 : ∑ i : Fin m, c i * (x i.succ r - x 0 r) =
          (∑ i : Fin m, α i.succ * x i.succ r) - (∑ i : Fin m, β i.succ * x i.succ r) -
          (∑ i : Fin m, c i) * x 0 r := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp only [c]; ring
      rw [h1]
      linear_combination x 0 r * h0
    rw [hdiff, minkowski_linear_comb]
    exact hpsd.2 c

end OMA.P_mo_508775

theorem OMA.solution : type_of% @OMA.S_mo_508775.main := OMA.P_mo_508775.proof_main
