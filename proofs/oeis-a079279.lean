import OMAStatements.S_oeis_a079279

-- Verify the witness sequence through index 97 by a single bounded strong induction; each row certifies the first admissible successor.
open OMA.S_oeis_a079279 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a079279.main) := by
  intro h
  have H : ∀ j g {x y z}, a (j + 1) = x → a (j + 2) = y → a (j + 3) = z →
      (shared (z + g + 1) x y z = 1 ∨ shared (z + g + 1) x y z = 2) ∧
        (∀ d, d < g → ¬ (shared (z + 1 + d) x y z = 1 ∨ shared (z + 1 + d) x y z = 2)) →
      a (j + 4) = z + g + 1 := by
    intro j g x y z hx hy hz ⟨h2, h3⟩
    rw [show a (j + 4) = next x y z by subst hx hy hz; rfl]
    apply le_antisymm
    · exact Nat.sInf_le ⟨by omega, h2⟩
    · refine le_csInf ⟨_, by omega, h2⟩ ?_
      rintro m ⟨hm, hg⟩
      by_contra hlt
      exact h3 (m - z - 1) (by omega) (by rwa [show z + 1 + (m - z - 1) = m by omega])
  let term (n : ℕ) := ([0, 1, 2, 3, 4, 8, 9, 10, 14, 15, 16, 21, 22, 26, 27, 28, 32, 33, 34, 38, 39, 40, 44, 45, 46, 51, 52, 56, 57, 58, 62, 63, 64, 68, 69, 70, 74, 75, 76, 81, 82, 86, 87, 88, 92, 93, 94, 98, 99, 100, 104, 105, 106, 111, 112, 116, 117, 118, 122, 123, 124, 128, 129, 130, 134, 135, 136, 141, 142, 146, 147, 148, 152, 153, 154, 158, 159, 160, 164, 165, 166, 171, 172, 176, 177, 178, 182, 183, 184, 188, 189, 190, 194, 195, 196, 201, 202, 203] : List ℕ).getD n 0
  let gap (j : ℕ) := term (j+4) - term (j+3) - 1
  let good (j m : ℕ) := shared m (term (j+1)) (term (j+2)) (term (j+3)) ∈ ([1,2] : List ℕ)
  have checks : ∀ i : Fin 94, let j := i.val
      term (j+4) = term (j+3) + gap j + 1 ∧ good j (term (j+3) + gap j + 1) ∧
        ∀ d < gap j, ¬ good j (term (j+3) + 1 + d) := by decide +kernel
  have correct (n : ℕ) : n ≤ 97 → a n = term n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro bound
      rcases n with _ | _ | _ | _ | j
      · rfl
      · rfl
      · rfl
      · rfl
      · obtain ⟨value, hit, firstHit⟩ := checks ⟨j, by omega⟩
        rw [value]
        apply H j (gap j) (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))
        simpa [good] using And.intro hit firstHit
  have key := h 97 (by decide)
  rw [correct 97 (by decide), correct (97-1) (by decide), correct (97-14) (by decide),
    correct (97-15) (by decide)] at key
  exact absurd key (by decide +kernel)
