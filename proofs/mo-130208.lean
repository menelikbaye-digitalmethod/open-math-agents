import OMAStatements.S_mo_130208
import Mathlib

open OMA.S_mo_130208

theorem OMA.solution : type_of% @OMA.S_mo_130208.main := by
  have p1 (N n : ℕ) (hN : 0 < N) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
      (f : (Fin N → ZMod 2) → (Fin n → ZMod 2)) (c : ℝ) (hp : PreservesChain N n ε f c) :
      (1 - ε) * N ≤ (1 + ε) * n := by
    obtain ⟨hc, h⟩ := hp
    obtain ⟨a1, a2⟩ := h 0 ⟨1, by omega⟩
    obtain ⟨b1, -⟩ := h 0 (Fin.last N)
    have d01 : hammingDist (prefixWord N 0) (prefixWord N ⟨1, by omega⟩) = 1 := by
      unfold hammingDist; rw [show (Finset.univ.filter fun k : Fin N => prefixWord N 0 k ≠ prefixWord N ⟨1, by omega⟩ k) = {⟨0, hN⟩} by
        ext k; simp [prefixWord, Fin.ext_iff]]; rfl
    have d0N : hammingDist (prefixWord N 0) (prefixWord N (Fin.last N)) = N := by
      unfold hammingDist; rw [show (Finset.univ.filter fun k : Fin N => prefixWord N 0 k ≠ prefixWord N (Fin.last N) k) = Finset.univ by
        ext k; simp [prefixWord], Finset.card_univ, Fintype.card_fin]
    rw [d01] at a1 a2; rw [d0N] at b1
    have hd : 1 ≤ (hammingDist (f (prefixWord N 0)) (f (prefixWord N ⟨1, by omega⟩)) : ℝ) := by
      rcases Nat.eq_zero_or_pos (hammingDist (f (prefixWord N 0)) (f (prefixWord N ⟨1, by omega⟩))) with h0 | h0
      · rw [h0] at a1; push_cast at a1; linarith
      · exact_mod_cast h0
    have hc1 : c ≤ 1 + ε := by push_cast at a2; nlinarith
    have hle : (hammingDist (f (prefixWord N 0)) (f (prefixWord N (Fin.last N))) : ℝ) ≤ n := by
      simpa using (mod_cast hammingDist_le_card_fintype (x := f (prefixWord N 0)) (y := f (prefixWord N (Fin.last N))) :
        (hammingDist _ _ : ℝ) ≤ Fintype.card (Fin n))
    exact b1.trans ((mul_le_mul_of_nonneg_left hle hc.le).trans (mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg n)))
  refine ⟨p1, fun C hC => ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (6 * C + 2)
  refine ⟨M ^ 2 + M, by have : 1 ≤ M := mod_cast (by linarith : (1 : ℝ) ≤ M); positivity, fun n hn ⟨f, c, hfc⟩ => ?_⟩
  have h1 := p1 (M ^ 2 + M) n (by have : 1 ≤ M := mod_cast (by linarith : (1 : ℝ) ≤ M); positivity) (1 / 2) (by norm_num) (by norm_num) f c hfc
  push_cast at h1 hn
  have hpos : (0 : ℝ) < M ^ 2 + M + 1 := by positivity
  have hlg := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hpos)
  rw [Real.log_sqrt hpos.le] at hlg
  have hsq : Real.sqrt ((M : ℝ) ^ 2 + M + 1) ≤ M + 1 := (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
  nlinarith
