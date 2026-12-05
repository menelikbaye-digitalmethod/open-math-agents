import OMAStatements.S_oeis_a344185

open OMA.S_oeis_a344185 Polynomial

private theorem no_root_of_irreducible {p : Polynomial (ZMod 2)} (h : Irreducible p)
    (hd : p.natDegree = 2) {r : ZMod 2} : ¬ IsRoot p r := by
  have hz := (irreducible_iff_roots_eq_zero_of_degree_le_three
    (by omega : 2 ≤ p.natDegree) (by omega : p.natDegree ≤ 3)).mp h
  intro hr
  have hm := (mem_roots h.ne_zero).mpr hr
  simp [hz] at hm

private theorem bin_zero : binaryPoly 0 = 0 := by
  simp [binaryPoly, show Nat.log2 0 = 0 by decide]

private theorem bin_one : binaryPoly 1 = 1 := by
  simp [binaryPoly, show Nat.log2 1 = 0 by decide]

private theorem bin_two : binaryPoly 2 = X := by
  have h₀ : (2 : ℕ).testBit 0 = false := by decide
  have h₁ : (2 : ℕ).testBit 1 = true := by decide
  simp [binaryPoly, show Nat.log2 2 = 1 by decide, Finset.sum_range_succ, h₀, h₁]

private theorem bin_three : binaryPoly 3 = X + 1 := by
  have h₀ : (3 : ℕ).testBit 0 = true := by decide
  have h₁ : (3 : ℕ).testBit 1 = true := by decide
  simp [binaryPoly, show Nat.log2 3 = 1 by decide, Finset.sum_range_succ, h₀, h₁,
    add_comm]

private theorem term_two : a 2 = 3 := by
  let good := {v | v < 2 ^ 2 ∧ Irreducible ((X : Polynomial (ZMod 2)) ^ 2 + binaryPoly v)}
  have hg : 3 ∈ good := by
    refine ⟨by decide, ?_⟩
    rw [bin_three]
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have hd : ((X : Polynomial (ZMod 2)) ^ 2 + (X + 1)).natDegree = 2 := by
        compute_degree!
      rw [hd]
      decide
    · intro r
      fin_cases r
      · change ¬ IsRoot (X ^ 2 + (X + 1)) (0 : ZMod 2)
        simp [IsRoot]
      · change ¬ IsRoot (X ^ 2 + (X + 1)) (1 : ZMod 2)
        simp [IsRoot, show (1 + 1 : ZMod 2) = 0 by decide]
  have hmin : sInf good ∈ good := Nat.sInf_mem ⟨3, hg⟩
  have hle : sInf good ≤ 3 := Nat.sInf_le hg
  change sInf good = 3
  by_contra! h
  have hlt : sInf good < 3 := by omega
  let v := sInf good
  change v < 3 at hlt
  have hi : Irreducible ((X : Polynomial (ZMod 2)) ^ 2 + binaryPoly v) := hmin.2
  interval_cases v
  · rw [bin_zero] at hi
    exact no_root_of_irreducible hi (by compute_degree!) (r := 0) (by simp [IsRoot])
  · rw [bin_one] at hi
    exact no_root_of_irreducible hi (by compute_degree!) (r := 1)
      (by simp [IsRoot, show (1 + 1 : ZMod 2) = 0 by decide])
  · rw [bin_two] at hi
    exact no_root_of_irreducible hi (by compute_degree!) (r := 0) (by simp [IsRoot])

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a344185.main) := by
  intro h
  exact h 2 (by decide) 1 1 (by decide) (term_two.trans (by decide))
