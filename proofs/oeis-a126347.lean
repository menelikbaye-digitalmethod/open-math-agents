import OMAStatements.S_oeis_a126347

/-! Proof of Kurkov's conjecture for A126347 (a q-analogue of the Bell triangle).
With rev(m) = reflect (C(m,2)) B(m), the row recurrence gives
rev(n+1) = Sum_j C(n,j) x^(C(n+1,2) - C(j+1,2)) rev(j). The array has the closed form
R(n,k) = Sum_{i<=k} C(k,i) x^(C(n+1,2) - C(n-i+1,2)) rev(n-i) for k <= n (Pascal's rule
gives the step in k, the row recurrence gives the start of each row), and k = n gives rev(n+1). -/

namespace OMA.S_oeis_a126347

open Polynomial

open Finset

lemma B_succ (n : ℕ) :
    B (n + 1) = ∑ k ∈ range (n + 1), (n.choose k : ℕ[X]) * B k * X ^ k := by
  rw [B, Fin.sum_univ_eq_sum_range (fun k => (n.choose k : ℕ[X]) * B k * X ^ k)]

lemma degB : ∀ m : ℕ, (B m).natDegree ≤ m.choose 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | n
    · simp [B]
    · rw [B_succ]
      apply natDegree_sum_le_of_forall_le
      intro k hk
      have hk' := mem_range.mp hk
      calc ((n.choose k : ℕ[X]) * B k * X ^ k).natDegree
          ≤ ((n.choose k : ℕ[X]) * B k).natDegree + (X ^ k : ℕ[X]).natDegree := natDegree_mul_le
        _ ≤ ((n.choose k : ℕ[X]).natDegree + (B k).natDegree) + k := by
            gcongr
            · exact natDegree_mul_le
            · exact natDegree_X_pow_le k
        _ ≤ (0 + k.choose 2) + k := by
            gcongr
            · simp
            · exact ih k (by omega)
        _ ≤ (n + 1).choose 2 := by
            have h1 : (k + 1).choose 2 = k + k.choose 2 := by
              rw [Nat.choose_succ_succ, Nat.choose_one_right]
            have h2 : (k + 1).choose 2 ≤ (n + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
            omega

/-- Reversed rows. -/
noncomputable def rev (m : ℕ) : ℕ[X] := (B m).reflect (m.choose 2)

lemma reflect_sum' (s : Finset ℕ) (f : ℕ → ℕ[X]) (N : ℕ) :
    (∑ i ∈ s, f i).reflect N = ∑ i ∈ s, (f i).reflect N := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, reflect_add, ih]

lemma rev_succ (n : ℕ) :
    rev (n + 1) = ∑ j ∈ range (n + 1),
      (n.choose j : ℕ[X]) * X ^ ((n + 1).choose 2 - (j + 1).choose 2) * rev j := by
  rw [rev, B_succ, reflect_sum']
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  have h1 : (k + 1).choose 2 = k + k.choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  have h2 : (k + 1).choose 2 ≤ (n + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
  have hN : (n + 1).choose 2 = k.choose 2 + ((n + 1).choose 2 - k.choose 2) := by omega
  have hM : k ≤ (n + 1).choose 2 - k.choose 2 := by omega
  rw [mul_assoc, show ((n.choose k : ℕ) : ℕ[X]) = C (n.choose k : ℕ) from
    (map_natCast C _).symm, reflect_C_mul, hN,
    reflect_mul _ _ (degB k) (le_trans (natDegree_X_pow_le k) hM), reflect_monomial,
    revAt_le hM, ← hN]
  have h3 : (n + 1).choose 2 - k.choose 2 - k = (n + 1).choose 2 - (k + 1).choose 2 := by omega
  rw [h3, show (C (n.choose k : ℕ) : ℕ[X]) = ((n.choose k : ℕ) : ℕ[X]) from map_natCast C _, rev]
  ring

/-- Closed form of the array. -/
noncomputable def G (n k : ℕ) : ℕ[X] :=
  ∑ i ∈ range (k + 1), (k.choose i : ℕ[X]) * X ^ ((n + 1).choose 2 - (n - i + 1).choose 2)
    * rev (n - i)

lemma G_diag (n : ℕ) : G n n = rev (n + 1) := by
  rw [rev_succ, G, ← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [show n - (n + 1 - 1 - j) = j by omega, show n + 1 - 1 - j = n - j by omega,
    Nat.choose_symm (by omega)]

lemma G_step (n k : ℕ) (hk : k ≤ n) :
    G (n + 1) (k + 1) = G (n + 1) k + X ^ (n + 1) * G n k := by
  have e0 : G (n + 1) k = rev (n + 1) + ∑ i ∈ range (k + 1), (k.choose (i + 1) : ℕ[X]) *
      X ^ ((n + 1 + 1).choose 2 - (n + 1 - (i + 1) + 1).choose 2) * rev (n + 1 - (i + 1)) := by
    rw [G, sum_range_succ' _ k, sum_range_succ _ k]
    simp [Nat.choose_succ_self]
    ring
  rw [e0, G, sum_range_succ', G, mul_sum]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, tsub_self, pow_zero]
  rw [add_comm _ (rev (n + 1)), add_assoc (rev (n + 1)), ← sum_add_distrib]
  refine congrArg (rev (n + 1) + ·) (sum_congr rfl ?_)
  intro i hi
  have hi' := mem_range.mp hi
  have h1 : (n + (1 + 1)).choose 2 = (n + 1) + (n + 1).choose 2 := by
    rw [show n + (1 + 1) = (n + 1) + 1 by ring, Nat.choose_succ_succ, Nat.choose_one_right]
  have h2 : (n - i + 1).choose 2 ≤ (n + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
  rw [Nat.choose_succ_succ', Nat.cast_add, show n + 1 - (i + 1) = n - i by omega,
    show (n + (1 + 1)).choose 2 - (n - i + 1).choose 2
      = (n + 1) + ((n + 1).choose 2 - (n - i + 1).choose 2) by omega, pow_add]
  ring

lemma RG : ∀ n k, k ≤ n → R n k = G n k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simp [R, G, rev, B]
  | succ n ih =>
    intro k hk
    induction k with
    | zero =>
      simp only [R, sum_range_zero, mul_zero, add_zero]
      rw [ih n le_rfl, G_diag]
      simp [G]
    | succ k ihk =>
      have hR : R (n + 1) (k + 1) = R (n + 1) k + X ^ (n + 1) * R n k := by
        simp only [R, sum_range_succ]
        ring
      rw [hR, ihk (by omega), ih k (by omega), G_step n k (by omega)]

theorem solution_main : ∀ n : ℕ, R n n = (B (n + 1)).reflect ((n + 1).choose 2) := by
  intro n
  rcases n with _ | n
  · simp [R, B]
  · rw [RG _ _ le_rfl, G_diag, rev]

end OMA.S_oeis_a126347

theorem OMA.solution : type_of% @OMA.S_oeis_a126347.main := OMA.S_oeis_a126347.solution_main
