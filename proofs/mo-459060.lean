import OMAStatements.S_mo_459060
import Mathlib
namespace OMA.P459060
open Matrix OMA.S_mo_459060

def K (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := fun i j => if i = j then 0 else 1

lemma K_graph (m : ℕ) : IsWeightedGraph (K m) := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i => ?_⟩ <;> simp only [K]
  · by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  · split_ifs <;> norm_num
  · simp

lemma rowsum (m : ℕ) (i : Fin m) (u : Fin m → ℝ) :
    ∑ j, K m i j * u j = (∑ j, u j) - u i := by
  have : ∀ j, K m i j * u j = u j - (if i = j then u j else 0) := by
    intro j; simp only [K]; split_ifs <;> ring
  simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma lap (m : ℕ) (u : Fin m → ℝ) :
    laplacian (K m) *ᵥ u = fun i => (m : ℝ) * u i - ∑ j, u j := by
  ext i
  have h1 := rowsum m i u
  have h2 := rowsum m i (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  simp only [laplacian, Matrix.sub_mulVec, Matrix.mulVec_diagonal, Pi.sub_apply]
  have h3 : (K m *ᵥ u) i = ∑ j, K m i j * u j := rfl
  rw [h3, h1, h2]
  ring

lemma cut (m : ℕ) (x : Fin m → ℝ) (hx : IsSignVector x) :
    cutValue (K m) x = (m : ℝ) ^ 2 - (∑ i, x i) ^ 2 := by
  have : ∀ i j, K m i j * (1 - x i * x j) = 1 - x i * x j := by
    intro i j
    simp only [K]
    split_ifs with h
    · subst h; rcases hx i with h | h <;> rw [h] <;> ring
    · ring
  simp only [cutValue, this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

lemma q2 : ¬ Question2 := by
  rintro ⟨α, hα, h⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / α)
  have hk1 : (1 : ℝ) ≤ k := by
    have : 0 < 2 / α := by positivity
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast (Nat.one_le_cast.mpr (by exact_mod_cast this : 0 < k) : (1:ℝ) ≤ k)
  have hkα : 2 < α * k := by
    rw [div_lt_iff₀ hα] at hk; linarith
  set m := 2 * k with hm
  have hkpos : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
  have hm0 : 0 < m := by omega
  let i0 : Fin m := ⟨0, hm0⟩
  let v : Fin m → ℝ := fun i => if i = i0 then -((m : ℝ) - 1) else 1
  have hmR : (m : ℝ) = 2 * k := by rw [hm]; push_cast; ring
  have hsumv : ∑ i, v i = 0 := by
    have : ∀ i, v i = 1 - (if i = i0 then (m : ℝ) else 0) := by
      intro i; simp only [v]; split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  have hv0 : ∀ i, v i ≠ 0 := by
    intro i; simp only [v]; split_ifs
    · rw [hmR]; intro h; linarith
    · norm_num
  have hdom : IsDominantEigenvector (K m) v := by
    refine ⟨fun h => hv0 i0 (congrFun h i0), (m : ℝ), ?_, ?_⟩
    · rw [lap, hsumv]; ext i; simp
    · intro ν u hu hνu
      rw [lap] at hνu
      by_contra hlt
      push Not at hlt
      have he : ∀ i, (m : ℝ) * u i - ∑ j, u j = ν * u i := fun i => by
        have := congrFun hνu i; simpa using this
      have hs : ∑ j, u j = 0 := by
        have hsum := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => he i)
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
        have hν : 0 < ν := by
          have : (0 : ℝ) ≤ m := by positivity
          linarith
        have : ν * ∑ j, u j = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · exact h
      apply hu; ext i
      have := he i
      rw [hs] at this
      have : ((m : ℝ) - ν) * u i = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · simpa using h
  let y : Fin m → ℝ := fun i => (-1) ^ i.val
  have hy : IsSignVector y := by
    intro i; simp only [y]
    rcases neg_one_pow_eq_or ℝ i.val with h | h <;> simp [h]
  have hsumy : ∑ i, y i = 0 := by
    simp only [y]
    rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℝ) ^ i) m, hm]
    clear hk hkα hk1 hkpos hm hm0 i0 v hmR hsumv hv0 hdom hy
    induction k with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, pow_succ]
      ring
  have hsr : signRound v = fun i => if i = i0 then -1 else 1 := by
    ext i
    simp only [signRound, v]
    split_ifs with h1 h2 h2 <;> try rfl
    · rw [hmR] at h2; linarith
    · exact absurd (by norm_num : (0:ℝ) < 1) h2
  have hsr2 : IsSignVector (signRound v) := by
    intro i; rw [hsr]; simp only; split_ifs <;> simp
  have hsums : ∑ i, signRound v i = (m : ℝ) - 2 := by
    rw [hsr]
    have : ∀ i, (if i = i0 then (-1 : ℝ) else 1) = 1 - (if i = i0 then (2 : ℝ) else 0) := by
      intro i; split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have key := h m (K m) (K_graph m) v hdom hv0 y hy
  rw [cut m y hy, cut m _ hsr2, hsumy, hsums, hmR] at key
  nlinarith

lemma q1 : Question1 := by
  refine ⟨3, !![0, 1, 0; 1, 0, 1; 0, 1, 0], ?_, ?_⟩
  · refine ⟨fun i j => ?_, fun i j => ?_, fun i => ?_⟩ <;> fin_cases i <;>
      (try fin_cases j) <;> simp
  · have hE : 9 ≤ eigenvalueBound !![(0:ℝ), 1, 0; 1, 0, 1; 0, 1, 0] := by
      unfold eigenvalueBound
      have hmem : (3 : ℝ) ∈ ((fun x : Fin 3 → ℝ => (x ⬝ᵥ (laplacian
          !![(0:ℝ), 1, 0; 1, 0, 1; 0, 1, 0] *ᵥ x)) / (x ⬝ᵥ x)) '' {x | x ≠ 0}) := by
        refine ⟨![1, -2, 1], ?_, ?_⟩
        · intro h; have := congrFun h 0; simp at this
        · simp [laplacian, dotProduct, Fin.sum_univ_three, Matrix.mulVec, Matrix.diagonal]
          norm_num
      have hbdd : BddAbove ((fun x : Fin 3 → ℝ => (x ⬝ᵥ (laplacian
          !![(0:ℝ), 1, 0; 1, 0, 1; 0, 1, 0] *ᵥ x)) / (x ⬝ᵥ x)) '' {x | x ≠ 0}) := by
        refine ⟨4, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have hp : 0 < x ⬝ᵥ x := by
          simp only [dotProduct, Fin.sum_univ_three]
          by_contra hc
          apply hx
          have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
          have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
          have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
          ext i; fin_cases i <;> simp [h0, h1, h2]
        simp only
        rw [div_le_iff₀ hp]
        simp only [laplacian, dotProduct, Fin.sum_univ_three, Matrix.mulVec, Matrix.diagonal,
          Matrix.sub_apply, Matrix.of_apply] at hp ⊢
        simp
        nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2), sq_nonneg (x 0), sq_nonneg (x 2)]
      have := le_csSup hbdd hmem
      norm_num
      linarith
    have hS : sdpBound !![(0:ℝ), 1, 0; 1, 0, 1; 0, 1, 0] ≤ 8 := by
      unfold sdpBound
      have : -4 ≤ sInf ((fun X : Matrix (Fin 3) (Fin 3) ℝ => ∑ i, ∑ j,
          !![(0:ℝ), 1, 0; 1, 0, 1; 0, 1, 0] i j * X i j) ''
            {X | (∀ i, X i i = 1) ∧ X.PosSemidef}) := by
        apply le_csInf
        · exact ⟨_, ⟨1, ⟨fun i => by simp, Matrix.PosSemidef.one⟩, rfl⟩⟩
        · rintro _ ⟨X, ⟨hd, hX⟩, rfl⟩
          have h1 := hX.dotProduct_mulVec_nonneg ![1, 1, 0]
          have h2 := hX.dotProduct_mulVec_nonneg ![0, 1, 1]
          simp [dotProduct, Fin.sum_univ_three, Matrix.mulVec] at h1 h2 ⊢
          have d0 := hd 0
          have d1 := hd 1
          have d2 := hd 2
          linarith
      have hw : (∑ i, ∑ j, !![(0:ℝ), 1, 0; 1, 0, 1; 0, 1, 0] i j) = 4 := by
        simp [Fin.sum_univ_three]; norm_num
      rw [hw]
      linarith
    intro h
    linarith

end OMA.P459060

theorem OMA.solution : type_of% @OMA.S_mo_459060.main := ⟨OMA.P459060.q1, OMA.P459060.q2⟩

