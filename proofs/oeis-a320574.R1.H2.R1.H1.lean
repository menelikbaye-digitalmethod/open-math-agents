import OMAReductions.R_oeis_a320574_R1_H2_R1

-- Credit: @mathceo

open OMA.S_oeis_a320574

private lemma central {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * σ * Fin.revPerm = σ) (i : Fin n) :
    σ i.rev = (σ i).rev := by
  have e := DFunLike.congr_fun h i.rev
  change (σ i.rev.rev).rev = σ i.rev at e
  rw [Fin.rev_rev] at e
  exact e.symm

-- A half-turn determines the last two columns from the first two.
-- Only the first two values of the permutation have to be enumerated.
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private lemma four (σ : Equiv.Perm (Fin 4)) (h : Fin.revPerm * σ * Fin.revPerm = σ) :
    ∃ τ : Equiv.Perm (Fin 4), numD 4 σ < numD 4 τ := by
  let score := fun f : Fin 4 → Fin 4 =>
    ((Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2)).image
      (fun p => ((p.1 : ℤ) - p.2)^2 + ((f p.1 : ℤ) - f p.2)^2)).card
  have bound : ∀ a b : Fin 4, a ≠ b → score ![a, b, b.rev, a.rev] ≤ 3 := by
    decide +kernel
  have shape : ⇑σ = ![σ 0, σ 1, (σ 1).rev, (σ 0).rev] := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact central h 1
    · exact central h 0
  refine ⟨Equiv.swap 1 2 * Equiv.swap 2 3, lt_of_le_of_lt (b := 3) ?_ ?_⟩
  · change score σ ≤ 3
    rw [shape]
    exact bound _ _ (σ.injective.ne (by decide))
  · decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private lemma five (σ : Equiv.Perm (Fin 5)) (h : Fin.revPerm * σ * Fin.revPerm = σ) :
    ∃ τ : Equiv.Perm (Fin 5), numD 5 σ < numD 5 τ := by
  let score := fun f : Fin 5 → Fin 5 =>
    ((Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2)).image
      (fun p => ((p.1 : ℤ) - p.2)^2 + ((f p.1 : ℤ) - f p.2)^2)).card
  have bound : ∀ a b : Fin 5, a ≠ b → a ≠ b.rev → a ≠ 2 → b ≠ 2 →
      score ![a, b, 2, b.rev, a.rev] ≤ 4 := by
    decide +kernel
  have mid : σ 2 = 2 := by
    have e : σ 2 = (σ 2).rev := central h 2
    have he := congrArg Fin.val e
    rw [Fin.val_rev] at he
    apply Fin.ext
    change (σ 2).val = 2
    omega
  have shape : ⇑σ = ![σ 0, σ 1, 2, (σ 1).rev, (σ 0).rev] := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact mid
    · exact central h 1
    · exact central h 0
  refine ⟨Equiv.swap 3 4, lt_of_le_of_lt (b := 4) ?_ ?_⟩
  · change score σ ≤ 4
    rw [shape]
    apply bound
    · exact σ.injective.ne (by decide)
    · rw [← central h 1]
      exact σ.injective.ne (by decide)
    · rw [← mid]
      exact σ.injective.ne (by decide)
    · rw [← mid]
      exact σ.injective.ne (by decide)
  · decide +kernel

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1.H1 := by
  intro n hn h6 σ hσ
  interval_cases n
  · exact four σ hσ
  · exact five σ hσ
