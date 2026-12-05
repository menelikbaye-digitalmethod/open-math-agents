import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R4

namespace FiveAdicCount

private theorem residue (a : ℕ) : a % 4 = 2 ↔ 5 ∣ 2 ^ a + 1 := by
  have period : (2 : ℕ) ^ a ≡ 2 ^ (a % 4) [MOD 5] := calc
    2 ^ a = 2 ^ (a % 4) * (2 ^ 4) ^ (a / 4) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2 ^ (a % 4) * 1 ^ (a / 4) [MOD 5] :=
      ((by decide : (2 : ℕ) ^ 4 ≡ 1 [MOD 5]).pow _).mul_left _
    _ = _ := by simp
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, show 2 ^ a % 5 = 2 ^ (a % 4) % 5 from period]
  have h := Nat.mod_lt a (by decide : 0 < 4)
  interval_cases a % 4 <;> decide

end FiveAdicCount

open FiveAdicCount in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R4.H1 := by
  classical
  intro n hn h₅ balance
  let a := padicValNat 2 n
  let S := (n.primeFactors.erase 2).erase 5
  let T := S.filter (fun p => p ^ n.factorization p % 5 = 4)
  let v (p : ℕ) := (1 + p ^ n.factorization p).factorization 5
  have prime : Nat.Prime 5 := by decide
  refine ⟨prime.factorization_pos_of_dvd hn.2.ne' h₅, residue a, ?_⟩
  have counted : T.card ≤ ∑ p ∈ S, v p := calc
    T.card = ∑ _p ∈ T, 1 := by simp
    _ ≤ ∑ p ∈ T, v p := Finset.sum_le_sum (by
      intro p hp
      have h := (Finset.mem_filter.mp hp).2
      apply prime.factorization_pos_of_dvd (by positivity)
      apply Nat.dvd_of_mod_eq_zero
      omega)
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have extra : (if a % 4 = 2 then 1 else 0) ≤ (1 + 2 ^ a).factorization 5 := by
    split_ifs with h
    · exact prime.factorization_pos_of_dvd (by positivity) (by simpa [add_comm] using (residue a).mp h)
    · exact Nat.zero_le _
  change n.factorization 5 = (1 + 2 ^ a).factorization 5 + ∑ p ∈ S, v p at balance
  change T.card + (if a % 4 = 2 then 1 else 0) ≤ n.factorization 5
  omega
