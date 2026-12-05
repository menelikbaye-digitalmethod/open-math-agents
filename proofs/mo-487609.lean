import OMAStatements.S_mo_487609
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487609.main := by
  classical
  intro K _ _ _ a b d e ha hb
  let R := MvPolynomial (Fin 4) K
  have singleHom {f : R} {n : ℕ} (hf : f.IsHomogeneous n) (i k : Fin 4) :
      ((Pi.single i f : Fin 4 → R) k).IsHomogeneous n := by
    by_cases h : k = i
    · subst k
      simpa using hf
    · simpa [Pi.single_eq_of_ne h] using MvPolynomial.isHomogeneous_zero (Fin 4) K n
  let D (i j : Fin 4) := a i * b j - a j * b i
  have hD (i j : Fin 4) : (D i j).IsHomogeneous (d + e) :=
    ((ha i).mul (hb j)).sub ((ha j).mul (hb i))
  by_cases h : ∃ i j, D i j ≠ 0
  · obtain ⟨i, j, hij⟩ := h
    have aux : ∀ i j : Fin 4, ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by decide
    obtain ⟨k, hki, hkj⟩ := aux i j
    let v : Fin 4 → R := Pi.single i (D j k) + Pi.single j (D k i) + Pi.single k (D i j)
    refine ⟨d+e, le_rfl, v, ?_, ?_, ?_, ?_⟩
    · intro hv
      apply hij
      simpa [v, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj] using congrFun hv k
    · intro l
      exact ((singleHom (hD j k) i l).add (singleHom (hD k i) j l)).add (singleHom (hD i j) k l)
    all_goals simp [v, dotProduct_add, D]; ring
  push Not at h
  have row (u w : Fin 4 → R) (n : ℕ) (hu : ∀ i, (u i).IsHomogeneous n)
      (nz : ∃ i, u i ≠ 0) (hw : ∀ i j, w i * u j - w j * u i = 0) :
      ∃ v : Fin 4 → R, v ≠ 0 ∧ (∀ i, (v i).IsHomogeneous n) ∧
        dotProduct u v = 0 ∧ dotProduct w v = 0 := by
    obtain ⟨i, hi⟩ := nz
    have aux : ∀ i : Fin 4, ∃ j : Fin 4, j ≠ i := by decide
    obtain ⟨j, hj⟩ := aux i
    let v : Fin 4 → R := Pi.single i (u j) + Pi.single j (-u i)
    refine ⟨v, ?_, fun k => (singleHom (hu j) i k).add (singleHom (hu i).neg j k), ?_, ?_⟩
    · intro hv
      apply hi
      simpa [v, Pi.single_eq_of_ne hj] using congrFun hv j
    · simp [v, dotProduct_add]; ring
    · simp only [v, dotProduct_add, dotProduct_single]
      linear_combination hw i j
  by_cases na : ∃ i, a i ≠ 0
  · refine ⟨d, by omega, row a b d ha na (fun i j => ?_)⟩
    simpa [D, mul_comm] using h j i
  by_cases nb : ∃ i, b i ≠ 0
  · obtain ⟨v, hn, hv, h1, h2⟩ := row b a e hb nb h
    exact ⟨e, by omega, v, hn, hv, h2, h1⟩
  push Not at na nb
  refine ⟨0, Nat.zero_le _, Pi.single 0 1, ?_, singleHom (MvPolynomial.isHomogeneous_one (Fin 4) K) 0, ?_, ?_⟩
  · intro hv
    simpa using congrFun hv 0
  all_goals simp [na, nb]
