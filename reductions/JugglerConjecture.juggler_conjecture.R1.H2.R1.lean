import OMAReductions.R_JugglerConjecture_juggler_conjecture_R1
import Mathlib.Order.Filter.Cofinite

/-! A reduction to bounded returns and descent within odd periodic orbits. -/

namespace OMA.R_JugglerConjecture_juggler_conjecture_R1_H2_R1

open JugglerConjecture

/-- Every orbit starting above 1000 visits some bounded interval arbitrarily late. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n →
    ∃ B : ℕ, ∀ t : ℕ, ∃ k : ℕ, t ≤ k ∧ jugglerStep^[k] n ≤ B

/-- Every odd periodic point above 1 has a smaller value within its period. -/
def H2 : Prop :=
  ∀ n p : ℕ, 1 < n → Odd n → 0 < p → jugglerStep^[p] n = n →
    ∃ k < p, jugglerStep^[k] n < n

private theorem step_pos {n : ℕ} (hn : 0 < n) : 0 < jugglerStep n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_iff.mpr hn)
  unfold jugglerStep
  split <;> exact (Nat.one_le_floor_iff _).2 (Real.one_le_rpow hn' (by norm_num))

private theorem iterate_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < jugglerStep^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step_pos ih

private theorem even_step_lt {n : ℕ} (hn : 1 < n) (he : Even n) :
    jugglerStep n < n := by
  unfold jugglerStep
  rw [if_pos he, ← Real.sqrt_eq_rpow]
  apply (Nat.floor_lt' (by omega : n ≠ 0)).2
  apply Real.sqrt_lt_self_iff.2
  exact_mod_cast hn

theorem main : H1 → H2 → OMA.R_JugglerConjecture_juggler_conjecture_R1.H2 := by
  classical
  intro h1 h2 n hn
  obtain ⟨B, hB⟩ := h1 n hn
  have hrepeat : ∃ i j : ℕ, i < j ∧ jugglerStep^[i] n = jugglerStep^[j] n := by
    by_contra h
    have hinj : Function.Injective (fun k : ℕ => jugglerStep^[k] n) := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h ⟨i, j, hlt, hij⟩
      · exact h ⟨j, i, hgt, hij.symm⟩
    obtain ⟨t, ht⟩ := Filter.eventually_atTop.1
      (Filter.tendsto_atTop.1 hinj.nat_tendsto_atTop (B + 1))
    obtain ⟨k, htk, hk⟩ := hB t
    exact (Nat.not_succ_le_self B) (le_trans (ht k htk) hk)
  obtain ⟨i, j, hij, heq⟩ := hrepeat
  let x := jugglerStep^[i] n
  have hxperiod : jugglerStep^[j - i] x = x := by
    dsimp [x]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
    exact heq.symm
  have hex : ∃ y : ℕ, ∃ t : ℕ, jugglerStep^[t] x = y := ⟨x, 0, rfl⟩
  let y := Nat.find hex
  obtain ⟨t, ht⟩ : ∃ t : ℕ, jugglerStep^[t] x = y := Nat.find_spec hex
  have hymin (k : ℕ) : y ≤ jugglerStep^[k] y := by
    change Nat.find hex ≤ jugglerStep^[k] y
    apply Nat.find_le
    exact ⟨k + t, by rw [Function.iterate_add_apply, ht]⟩
  have hypos : 0 < y := ht ▸ iterate_pos (iterate_pos (by omega : 0 < n) i) t
  have hyperiod : jugglerStep^[j - i] y = y := by
    rw [← ht, ← Function.iterate_add_apply, Nat.add_comm (j - i) t,
      Function.iterate_add_apply, hxperiod]
  have hyone : y = 1 := by
    by_contra hy
    have hygt : 1 < y := by omega
    rcases Nat.even_or_odd y with heven | hodd
    · exact (even_step_lt hygt heven).not_ge (by simpa using hymin 1)
    · obtain ⟨k, _, hk⟩ := h2 y (j - i) hygt hodd (by omega) hyperiod
      exact hk.not_ge (hymin k)
  refine ⟨t + i, ?_⟩
  rw [Function.iterate_add_apply]
  change jugglerStep^[t] x = 1
  exact ht.trans hyone

end OMA.R_JugglerConjecture_juggler_conjecture_R1_H2_R1
