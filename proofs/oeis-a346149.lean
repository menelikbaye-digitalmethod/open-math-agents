import OMAStatements.S_oeis_a346149

namespace OMA.A346149

abbrev n : ℕ := 951606924227890904759488566726512397343902
abbrev m : ℕ := 475801894518721986382778359349702743105555

lemma period : Nat.ModEq m (n ^ 84) 1 := by decide +kernel

set_option maxRecDepth 4096 in
lemma cover : ∀ r : Fin 84, 1 < Nat.gcd (n ^ (r : ℕ) + n + 1) m := by
  decide +kernel

lemma reducePower (k : ℕ) : Nat.ModEq m (n ^ k) (n ^ (k % 84)) := by
  calc
    n ^ k = n ^ (k % 84 + 84 * (k / 84)) := congrArg (n ^ ·) (Nat.mod_add_div k 84).symm
    _ = n ^ (k % 84) * (n ^ 84) ^ (k / 84) := by rw [pow_add, pow_mul]
    _ ≡ n ^ (k % 84) * 1 ^ (k / 84) [MOD m] := (period.pow (k / 84)).mul_left _
    _ = n ^ (k % 84) := by simp

end OMA.A346149

open OMA.A346149

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a346149.main) := by
  intro h
  obtain ⟨k, _, hp⟩ := h n (by decide) (Or.inr (by decide))
  let d := Nat.gcd (n ^ k + n + 1) m
  have hd : 1 < d := by
    change 1 < Nat.gcd (n ^ k + n + 1) m
    rw [(((reducePower k).add_right n).add_right 1).gcd_eq]
    exact cover ⟨k % 84, Nat.mod_lt _ (by decide)⟩
  have hm : d ≤ m := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
  have hmn : m < n := by decide
  rcases hp.eq_one_or_self_of_dvd d (Nat.gcd_dvd_left _ _) with h₁ | h₂ <;> omega
