import OMAStatements.S_mo_90741
import Mathlib

-- Problem mo-90741: the Stirling numbers of the second kind are log-concave in k:
-- S(n,k-1) * S(n,k+1) <= S(n,k)^2 for k >= 1.
-- Upstream: statements/mo-90741.lean (declaration OMA.S_mo_90741.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof: by induction on n we prove the stronger statement
--     (*)  S(n,i) * S(n,j+1) <= S(n,i+1) * S(n,j)   for all i <= j
-- (the case j = i + 1 is the claim). For n = 0 the left side is 0. For n + 1: if i = 0 the left side is 0, and
-- if i = j the two sides are equal. Otherwise write i = I, j = J with 1 <= I < J and
--     a, b, c = S(n,I-1), S(n,I), S(n,I+1),      d, e, f = S(n,J-1), S(n,J), S(n,J+1).
-- By the recurrence S(n+1,k) = k S(n,k) + S(n,k-1), the claim for n + 1 reads
--     (I b + a) ((J+1) f + e) <= ((I+1) c + b) (J e + d),
-- and the difference of the two sides is
--     (b d - a e) + (J+1) (b e - a f) + I (J+1) (c e - b f) + (I+1) (c d - b e) + (J - I) c e,
-- in which every bracket is nonnegative by (*) for n.

private theorem tp2 : ∀ n i j : ℕ, i ≤ j →
    Nat.stirlingSecond n i * Nat.stirlingSecond n (j + 1) ≤
      Nat.stirlingSecond n (i + 1) * Nat.stirlingSecond n j := by
  intro n
  induction n with
  | zero =>
    intro i j _
    simp
  | succ n ih =>
    intro i j hij
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hij' : i' ≤ j' := by omega
      rcases Nat.eq_or_lt_of_le hij' with rfl | hlt
      · exact le_of_eq (Nat.mul_comm _ _)
      · have h1 := ih i' j' hij'
        have h2 := ih (i' + 1) (j' + 1) (by omega)
        have h3 := ih i' (j' + 1) (by omega)
        have h4 := ih (i' + 1) j' (by omega)
        simp only [Nat.stirlingSecond_succ_succ]
        generalize Nat.stirlingSecond n i' = a at *
        generalize Nat.stirlingSecond n (i' + 1) = b at *
        generalize Nat.stirlingSecond n (i' + 1 + 1) = c at *
        generalize Nat.stirlingSecond n j' = d at *
        generalize Nat.stirlingSecond n (j' + 1) = e at *
        generalize Nat.stirlingSecond n (j' + 1 + 1) = f at *
        zify at h1 h2 h3 h4 hlt ⊢
        have hi0 : (0 : ℤ) ≤ (i' : ℤ) := Int.natCast_nonneg i'
        have hj0 : (0 : ℤ) ≤ (j' : ℤ) := Int.natCast_nonneg j'
        have hc0 : (0 : ℤ) ≤ (c : ℤ) := Int.natCast_nonneg c
        have he0 : (0 : ℤ) ≤ (e : ℤ) := Int.natCast_nonneg e
        nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ (j' : ℤ) + 1 + 1) (sub_nonneg.mpr h3),
          mul_nonneg (mul_nonneg (by linarith : (0 : ℤ) ≤ (i' : ℤ) + 1)
            (by linarith : (0 : ℤ) ≤ (j' : ℤ) + 1 + 1)) (sub_nonneg.mpr h2),
          mul_nonneg (by linarith : (0 : ℤ) ≤ (i' : ℤ) + 1 + 1) (sub_nonneg.mpr h4),
          mul_nonneg (mul_nonneg (by linarith : (0 : ℤ) ≤ (j' : ℤ) - i') hc0) he0, h1]

theorem OMA.solution : type_of% @OMA.S_mo_90741.main := by
  intro n k hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h := tp2 n k' (k' + 1) (by omega)
  rw [Nat.add_sub_cancel, sq]
  exact h
