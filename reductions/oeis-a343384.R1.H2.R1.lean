import OMAReductions.R_oeis_a343384_R1

-- Reduction oeis-a343384.R1.H2.R1 of step oeis-a343384.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a343384_R1_H2_R1

private def IsTernarySum (m : ℕ) : Prop :=
  ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    a ^ 3 / 3 + b ^ 3 / 4 + c ^ 3 / 5 = m

private noncomputable def ternaryDensity (n : ℕ) : ℚ := by
  classical
  exact (((Finset.range (n + 1)).filter IsTernarySum).card : ℚ) / ((n : ℚ) + 1)

private def sexticBases (n : ℕ) : Finset ℕ :=
  Finset.Icc 1 (Nat.nthRoot 6 (6 * n + 5))

private noncomputable def successfulBases (n : ℕ) : Finset ℕ := by
  classical
  exact (sexticBases n).filter fun d => IsTernarySum (n - d ^ 6 / 6)

private noncomputable def sampledDensity (n : ℕ) : ℚ :=
  ((successfulBases n).card : ℚ) / ((sexticBases n).card : ℚ)

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → (7 : ℚ) / 8 ≤ ternaryDensity n

def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → ternaryDensity n - (4 : ℚ) / 5 ≤ sampledDensity n

theorem main : H1 → H2 → OMA.R_oeis_a343384_R1.H2 := by
  classical
  intro hDensity hSample n hn
  have hPositive : 0 < sampledDensity n := by
    linarith only [hDensity n hn, hSample n hn]
  have hNonempty : (successfulBases n).Nonempty := by
    by_contra hEmpty
    have hCard : (successfulBases n).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hEmpty)
    simp [sampledDensity, hCard] at hPositive
  obtain ⟨d, hd⟩ := hNonempty
  have hFiltered : d ∈ (sexticBases n).filter
      (fun e => IsTernarySum (n - e ^ 6 / 6)) := hd
  obtain ⟨hdBase, hTernary⟩ := Finset.mem_filter.mp hFiltered
  obtain ⟨hdLower, hdUpper⟩ := Finset.mem_Icc.mp
    (show d ∈ Finset.Icc 1 (Nat.nthRoot 6 (6 * n + 5)) from hdBase)
  have hPow : d ^ 6 ≤ 6 * n + 5 :=
    (Nat.le_nthRoot_iff (by decide : (6 : ℕ) ≠ 0)).mp hdUpper
  have hBudget : d ^ 6 / 6 ≤ n := by omega
  obtain ⟨a, b, c, ha, hb, hc, hSum⟩ := hTernary
  refine ⟨a, b, c, d, ha, hb, hc, hdLower, ?_⟩
  rw [hSum, Nat.sub_add_cancel hBudget]

end OMA.R_oeis_a343384_R1_H2_R1
