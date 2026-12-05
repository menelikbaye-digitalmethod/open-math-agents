import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_R2_H2_R1

/-! A finite pigeonhole bound for shifts by consecutive tetrahedral numbers. -/

open PollocksConjecture

private theorem tetrahedral_strictMono : StrictMono tetrahedral := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h : k * (k + 1) * (k + 2) + 6 ≤ (k + 1) * (k + 2) * (k + 3) := by
    nlinarith [Nat.zero_le k, Nat.zero_le (k * k)]
  calc
    tetrahedral k < (k * (k + 1) * (k + 2) + 6) / 6 := by
      unfold tetrahedral
      omega
    _ ≤ tetrahedral (k + 1) := Nat.div_le_div_right h

-- Credit: @alexbesp18. Adapted from the Open Proof Network interval-count proof.
theorem OMA.solution : OMA.R_PollocksConjecture_pollock_tetrahedral_R2_H2_R1.H1 := by
  intro n lo hi start _hlo hhi hfirst hlast
  classical
  by_contra h
  let exceptions := Set.Icc lo hi ∩ NotSumOfFourTetrahedral
  let k := exceptions.ncard
  have hfirst' : n - hi ≤ tetrahedral start := by omega
  have hlast' : tetrahedral (start + k) ≤ n - lo := by
    change lo + tetrahedral (start + k) ≤ n at hlast
    omega
  have ht (i : ℕ) (hi' : i < k + 1) :
      n - hi ≤ tetrahedral (start + i) ∧ tetrahedral (start + i) ≤ n - lo := by
    constructor
    · exact hfirst'.trans (tetrahedral_strictMono.monotone (by omega))
    · exact (tetrahedral_strictMono.monotone (by omega : start + i ≤ start + k)).trans hlast'
  have hfin : exceptions.Finite := (Set.finite_Icc _ _).inter_of_left _
  have hcard : k + 1 ≤ exceptions.ncard := by
    apply Set.le_ncard_of_inj_on_range (fun i => n - tetrahedral (start + i)) _ _ hfin
    · intro i hi'
      obtain ⟨himin, himax⟩ := ht i hi'
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      intro f hf
      apply h
      refine ⟨Fin.snoc f (start + i), ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      omega
    · intro i hi' j hj hij
      have himax := (ht i hi').2
      have hjmax := (ht j hj).2
      have heq := tetrahedral_strictMono.injective (show
        tetrahedral (start + i) = tetrahedral (start + j) by omega)
      omega
  change k + 1 ≤ k at hcard
  omega
