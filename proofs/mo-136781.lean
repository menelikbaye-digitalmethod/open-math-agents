import OMAStatements.S_mo_136781
import Mathlib

-- Take any optimal nonempty S (finitely many subsets), with A = ∑ a, B = ∑ b, s = A / B^γ and
-- K = γ B^(γ-1). The tangent bound y^γ ≤ B^γ + K (y - B) of the concave power gives, from
-- optimality against S ∪ {j}, a_j ≤ s K b_j, and against S \ {i} (or directly if S = {i}),
-- a_i ≥ s K b_i. Hence a_j / b_j ≤ s K ≤ a_i / b_i.

namespace OMA.P_mo_136781

theorem tang (x y γ : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    y ^ γ ≤ x ^ γ + γ * x ^ (γ - 1) * (y - x) := by
  have ht : -1 ≤ (y - x) / x := by
    rw [le_div_iff₀ hx]; linarith
  have h1 := rpow_one_add_le_one_add_mul_self ht hγ0 hγ1
  have hy' : y = x * (1 + (y - x) / x) := by field_simp; ring
  have hxg : 0 < x ^ γ := Real.rpow_pos_of_pos hx γ
  calc y ^ γ = x ^ γ * (1 + (y - x) / x) ^ γ := by
        rw [hy', Real.mul_rpow hx.le (by linarith)]; congr 2; field_simp; ring
    _ ≤ x ^ γ * (1 + γ * ((y - x) / x)) := mul_le_mul_of_nonneg_left h1 hxg.le
    _ = x ^ γ + γ * x ^ (γ - 1) * (y - x) := by
        rw [Real.rpow_sub_one hx.ne']; field_simp

end OMA.P_mo_136781

open OMA.P_mo_136781 OMA.S_mo_136781 in
theorem OMA.solution : type_of% @OMA.S_mo_136781.main := by
  intro ι _ _ _ a b γ hγ0 hγ1 ha hb
  classical
  have hne : ((Finset.univ : Finset ι).powerset.filter (fun T => T.Nonempty)).Nonempty := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    exact ⟨{i}, by simp⟩
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image _ (score a b γ) hne
  have hSne : S.Nonempty := (Finset.mem_filter.1 hSmem).2
  have hopt : ∀ T : Finset ι, T.Nonempty → score a b γ T ≤ score a b γ S := fun T hT =>
    hSmax T (by simp [hT])
  refine ⟨S, hSne, hopt, fun i hi j hj => ?_⟩
  set A := ∑ k ∈ S, a k with hA
  set B := ∑ k ∈ S, b k with hB
  have hBpos : 0 < B := Finset.sum_pos (fun k _ => hb k) hSne
  have hApos : 0 < A := Finset.sum_pos (fun k _ => ha k) hSne
  have hBg : 0 < B ^ γ := Real.rpow_pos_of_pos hBpos γ
  set s := A / B ^ γ with hs
  set K := γ * B ^ (γ - 1) with hK
  have hspos : 0 < s := div_pos hApos hBg
  have hKpos : 0 < K := mul_pos hγ0 (Real.rpow_pos_of_pos hBpos _)
  have hsB : s * B ^ γ = A := by rw [hs]; field_simp
  -- adding j
  have hj1 : a j ≤ s * K * b j := by
    have h := hopt (insert j S) (Finset.insert_nonempty j S)
    simp only [score, Finset.sum_insert hj] at h
    rw [← hA, ← hB] at h
    have hpos : 0 < (b j + B) ^ γ := Real.rpow_pos_of_pos (by linarith [hb j]) γ
    rw [div_le_iff₀ hpos] at h
    have ht := tang B (b j + B) γ hBpos (by linarith [hb j]) hγ0.le hγ1.le
    have : (a j + A) ≤ s * (B ^ γ + K * b j) := by
      calc a j + A ≤ A / B ^ γ * (b j + B) ^ γ := h
        _ ≤ s * (B ^ γ + K * b j) := by
          rw [← hs]; apply mul_le_mul_of_nonneg_left _ hspos.le
          rw [hK]; linarith
    nlinarith
  -- removing i
  have hi1 : s * K * b i ≤ a i := by
    by_cases hS1 : S.erase i = ∅
    · have hSi : S = {i} := by
        rw [Finset.erase_eq_empty_iff] at hS1
        rcases hS1 with h | h
        · exact absurd h hSne.ne_empty
        · exact h
      have hA1 : A = a i := by rw [hA, hSi, Finset.sum_singleton]
      have hB1 : B = b i := by rw [hB, hSi, Finset.sum_singleton]
      have hKb : K * b i = γ * B ^ γ := by
        rw [hK, hB1, mul_assoc, ← Real.rpow_add_one (hb i).ne']; ring_nf
      calc s * K * b i = γ * (s * B ^ γ) := by rw [mul_assoc, hKb]; ring
        _ = γ * a i := by rw [hsB, hA1]
        _ ≤ a i := by nlinarith [ha i]
    · have hne' : (S.erase i).Nonempty := Finset.nonempty_iff_ne_empty.2 hS1
      have h := hopt (S.erase i) hne'
      simp only [score, Finset.sum_erase_eq_sub hi] at h
      rw [← hA, ← hB] at h
      have hBi : 0 < B - b i := by
        have := Finset.sum_pos (fun k _ => hb k) hne'
        rw [Finset.sum_erase_eq_sub hi] at this
        exact this
      have hpos : 0 < (B - b i) ^ γ := Real.rpow_pos_of_pos hBi γ
      rw [div_le_iff₀ hpos] at h
      have ht := tang B (B - b i) γ hBpos hBi.le hγ0.le hγ1.le
      have : A - a i ≤ s * (B ^ γ - K * b i) := by
        calc A - a i ≤ A / B ^ γ * (B - b i) ^ γ := h
          _ ≤ s * (B ^ γ - K * b i) := by
            rw [← hs]; apply mul_le_mul_of_nonneg_left _ hspos.le
            rw [hK]; linarith
      nlinarith
  rw [div_le_div_iff₀ (hb j) (hb i)]
  nlinarith [hb i, hb j, mul_le_mul_of_nonneg_right hj1 (hb i).le,
    mul_le_mul_of_nonneg_right hi1 (hb j).le]
