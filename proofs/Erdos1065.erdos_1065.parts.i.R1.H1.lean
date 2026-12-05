import OMAReductions.R_Erdos1065_erdos_1065_parts_i_R1
import Mathlib

-- Step Erdos1065.erdos_1065.parts.i.R1.H1: hypothesis H1 of reduction Erdos1065.erdos_1065.parts.i.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_Erdos1065_erdos_1065_parts_i_R1.H1 := by
  intro h
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨p, hNp, h5, hp, ht⟩ := h (M + 1)
  dsimp only at ht
  have hdec : 2 ^ (p - 1).factorization 2 * ((p - 1) / 2 ^ (p - 1).factorization 2) = p - 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (p - 1) 2
  generalize (p - 1).factorization 2 = a at hdec ht
  generalize (p - 1) / 2 ^ a = t at hdec ht
  have hmem : p ∈ {p | ∃ q k, p.Prime ∧ q.Prime ∧ p = 2^k * q + 1} := by
    rcases ht with ht | ht
    · subst ht
      rcases a with _ | _ | k
      · simp at hdec; omega
      · simp at hdec; omega
      · refine ⟨2, k + 1, hp, Nat.prime_two, ?_⟩
        rw [pow_succ] at hdec ⊢
        rw [pow_succ] at hdec
        omega
    · exact ⟨t, a, hp, ht, by omega⟩
  have := hM hmem
  omega
