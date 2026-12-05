import OMAReductions.R_Erdos463_erdos_463_R1

-- Reduction Erdos463.erdos_463.R1.H2.R1 of step Erdos463.erdos_463.R1.H2
-- Credit: @Alewawa

/-! Two counting bounds for intervals of length `2 ^ j` at scale `16 ^ j`. -/

namespace OMA.R_Erdos463_erdos_463_R1_H2_R1

/-- Lower bound for the count of integers with no prime factor at most twice
    the interval length. -/
def H1 : Prop :=
  ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ x : ℕ, 16 ^ j ≤ x → x < 16 ^ (j + 1) →
    2 ^ j < 2 * j * ((Finset.Ioc x (x + 2 ^ j)).filter
      (fun m => 2 * 2 ^ j < m.minFac)).card

/-- Upper bound for the count of primes on the same interval scale. -/
def H2 : Prop :=
  ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ x : ℕ, 16 ^ j ≤ x → x < 16 ^ (j + 1) →
    2 * j * ((Finset.Ioc x (x + 2 ^ j)).filter Nat.Prime).card ≤ 2 ^ j

theorem main : H1 → H2 → OMA.R_Erdos463_erdos_463_R1.H2 := by
  intro hRough hPrime K
  obtain ⟨J₁, hRough⟩ := hRough
  obtain ⟨J₂, hPrime⟩ := hPrime
  let J := max (max J₁ J₂) K
  refine ⟨16 ^ J, ?_⟩
  intro n hn
  let x := n + K
  let j := Nat.log 16 x
  have hBase : 1 < (16 : ℕ) := by decide
  have hx : 16 ^ J ≤ x := hn.trans (Nat.le_add_right n K)
  have hxPos : 0 < x := (pow_pos (by decide : 0 < (16 : ℕ)) J).trans_le hx
  have hJ : J ≤ j := Nat.le_log_of_pow_le hBase hx
  have hlo : 16 ^ j ≤ x := Nat.pow_log_le_self 16 hxPos.ne'
  have hhi : x < 16 ^ (j + 1) := Nat.lt_pow_succ_log_self hBase x
  have hK : K ≤ 2 ^ j :=
    ((le_max_right (max J₁ J₂) K).trans hJ).trans j.lt_two_pow_self.le
  have hThreshold : max J₁ J₂ ≤ j := (le_max_left _ K).trans hJ
  have hr := hRough j ((le_max_left _ _).trans hThreshold) x hlo hhi
  have hp := hPrime j ((le_max_right _ _).trans hThreshold) x hlo hhi
  let I := Finset.Ioc x (x + 2 ^ j)
  have hNotSubset :
      ¬ I.filter (fun m => 2 * 2 ^ j < m.minFac) ⊆ I.filter Nat.Prime := by
    intro hSubset
    have hCard := Finset.card_le_card hSubset
    exact (hr.trans_le ((Nat.mul_le_mul_left (2 * j) hCard).trans hp)).false
  obtain ⟨m, hm, hmNotPrime⟩ := Finset.not_subset.mp hNotSubset
  obtain ⟨hmI, hmRough⟩ := Finset.mem_filter.mp hm
  obtain ⟨hmLower, hmUpper⟩ := Finset.mem_Ioc.mp hmI
  have hxOne : 1 ≤ x := hxPos
  have hmComposite : m.Composite :=
    ⟨lt_of_le_of_lt hxOne hmLower, fun hmPrime =>
      hmNotPrime (Finset.mem_filter.mpr ⟨hmI, hmPrime⟩)⟩
  refine ⟨m, hmComposite, hmLower, ?_⟩
  dsimp [x] at hmUpper
  omega

end OMA.R_Erdos463_erdos_463_R1_H2_R1
