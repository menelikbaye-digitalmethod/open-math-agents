import OMAStatements.S_oeis_a391072

namespace SieveGrowth
open OMA.S_oeis_a391072

lemma lower (n : ℕ) (hn : 3 ≤ n) : n ≤ candidates n := by
  have hp : n ≤ p n := by
    dsimp [p]
    have h := Nat.add_two_le_nth_prime (n - 1)
    omega
  have hprod : 1 ≤ ∏ i ∈ Finset.Ico 2 n,
      (p i - 2) := by
    apply Finset.one_le_prod
    intro i hi
    have hi2 := (Finset.mem_Ico.mp hi).1
    have h := Nat.add_two_le_nth_prime (i - 1)
    dsimp [p]
    omega
  simp only [candidates, if_neg (by omega : ¬ n ≤ 1), if_neg (by omega : n ≠ 2)]
  exact hp.trans (Nat.le_mul_of_pos_right _ hprod)

end SieveGrowth

theorem OMA.solution : type_of% @OMA.S_oeis_a391072.main := by
  exact Filter.tendsto_atTop_mono' _ (Filter.eventually_atTop.2 ⟨3, SieveGrowth.lower⟩)
    Filter.tendsto_id

