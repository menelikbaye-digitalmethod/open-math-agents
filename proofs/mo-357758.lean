import OMAStatements.S_mo_357758

namespace OMA.P_mo_357758

open OMA.S_mo_357758

/-- Use six heavy edges inside the two triples and nine light edges between them.
The idea of separating these two classes of weights was suggested by Gerhard Paseman
in MathOverflow comment 899576. Powers of two ensure distinct matching totals. -/
def weight (a b : Fin 6) : ℕ :=
  let edge := 6 * min a.val b.val + max a.val b.val
  2 ^ (edge + if (a.val < 3 ∧ b.val < 3) ∨ (3 ≤ a.val ∧ 3 ≤ b.val) then 36 else 0)

theorem weight_symm (a b : Fin 6) : weight a b = weight b a := by
  unfold weight
  simp only [min_comm, max_comm, and_comm]

theorem weights_distinct :
    ∀ a b c d : Fin 6, a < b → c < d → (a ≠ c ∨ b ≠ d) → weight a b ≠ weight c d := by
  decide +kernel

theorem unique_max :
    ∀ a b c d : Fin 6, DistinctFour a b c d →
      Wins weight a b c d ∨ Wins weight a c b d ∨ Wins weight a d b c := by
  decide +kernel

theorem cross_survives :
    ∀ a b : Fin 6, a.val < 3 → 3 ≤ b.val →
      ∀ c d, DistinctFour a b c d → Wins weight a b c d → ¬ weight c d < weight a b := by
  decide +kernel

theorem wins_cast (a b c d : Fin 6) :
    Wins (fun i j => (weight i j : ℝ)) a b c d ↔ Wins weight a b c d := by
  simp only [Wins, ← Nat.cast_add, Nat.cast_lt]

end OMA.P_mo_357758

open OMA.S_mo_357758 OMA.P_mo_357758

theorem OMA.solution : type_of% @OMA.S_mo_357758.main := by
  refine ⟨fun a b => (weight a b : ℝ), ?_, ?_, ?_, ?_⟩
  · exact fun a b => congrArg Nat.cast (weight_symm a b)
  · intro a b c d hab hcd hne he
    change (weight a b : ℝ) = (weight c d : ℝ) at he
    exact weights_distinct a b c d hab hcd hne (by exact_mod_cast he)
  · intro a b c d hd
    simpa only [wins_cast] using unique_max a b c d hd
  · intro a b ha hb h
    obtain ⟨c, d, hd, hmax, hheavy⟩ := h
    change (weight c d : ℝ) < (weight a b : ℝ) at hheavy
    exact cross_survives a b ha hb c d hd ((wins_cast a b c d).mp hmax)
      (by exact_mod_cast hheavy)
