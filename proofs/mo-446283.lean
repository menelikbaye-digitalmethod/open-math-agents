import OMAStatements.S_mo_446283
import Mathlib
open OMA.S_mo_446283
private theorem bounds (a b : ℕ) (ha : 0<a) (hb : 0<b) (hc : a.Coprime b) : a+b ≤ 2^(cost a b + 1) ∧ cost a b + 2 ≤ a+b := by
  unfold cost
  split
  · rename_i h
    have e : a=b := by omega
    subst b
    have : a=1 := by simpa [Nat.Coprime] using hc
    simp [this]
  · split
    · rename_i h
      have cg : (a-b).Coprime b := by simpa [Nat.Coprime, Nat.gcd_sub_self_left (Nat.le_of_lt h)] using hc
      obtain ⟨hl,hu⟩ := bounds (a-b) b (by omega) hb cg
      rw [pow_succ]; constructor <;> omega
    · have h : a ≤ b := by omega
      have cg : a.Coprime (b-a) := by simpa [Nat.Coprime, Nat.gcd_sub_self_right h] using hc
      obtain ⟨hl,hu⟩ := bounds a (b-a) ha (by omega) cg
      rw [pow_succ]; constructor <;> omega
termination_by a+b
decreasing_by all_goals omega

theorem OMA.solution : type_of% @OMA.S_mo_446283.main := by
  intro n hn k hk
  have hm : 1 ∈ choices n := by simp [choices, show 1<n by omega]
  have hp : (0:ℚ) < (choices n).card := by exact_mod_cast Finset.card_pos.mpr ⟨1,hm⟩
  apply (le_div_iff₀ hp).2
  calc
    _ = ∑ a ∈ choices n, (k:ℚ) := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun a h => by
      have aux : a+(n-a) ≤ 2^(cost a (n-a)+1) := by
        obtain ⟨⟨ha, hb⟩,hc⟩ := (show (1≤a ∧ a<n) ∧ a.Coprime (n-a) by simpa [choices] using h)
        simpa [Nat.add_sub_of_le (Nat.le_of_lt hb)] using (bounds a (n-a) ha (by omega) hc).1
      have hcost : k ≤ cost a (n-a) := by
        by_contra hnot
        have hle : cost a (n-a)+1 ≤ k := by omega
        have hpw := Nat.pow_le_pow_right (by decide : 0<2) hle
        omega
      exact_mod_cast hcost
