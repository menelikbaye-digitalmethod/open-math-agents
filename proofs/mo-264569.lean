import OMAStatements.S_mo_264569
import Mathlib

open Matrix Module OMA.S_mo_264569
open scoped BigOperators

private theorem det_matches (K L R : Type) [Field K] [Fintype L] [DecidableEq L]
    (E : L → R → Prop) (j : L ↪ R) :
    ((biadjacency K L R E).submatrix id j).det = (signedMatchingSum E j : K) := by
  classical
  rw [Matrix.det_apply, signedMatchingSum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro σ _
  change (Equiv.Perm.sign σ) • (∏ i : L, biadjacency K L R E (σ i) (j i)) =
    ((if IsMatching E j σ then (Equiv.Perm.sign σ : ℤ) else 0 : ℤ) : K)
  by_cases hm : IsMatching E j σ
  · have hp : (∏ i : L, biadjacency K L R E (σ i) (j i)) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      simp [biadjacency, hm i]
    simp [hm, hp, Units.smul_def, zsmul_eq_mul]
  · obtain ⟨i, hi⟩ : ∃ i, ¬ E (σ i) (j i) := by simpa [IsMatching] using hm
    have hp : (∏ i : L, biadjacency K L R E (σ i) (j i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [biadjacency, hi])
    simp [hm, hp]

private theorem exists_square_minor (K L R : Type) [Field K] [Fintype L] [DecidableEq L]
    [Fintype R] (A : Matrix L R K) (h : A.rank = Fintype.card L) :
    ∃ j : L ↪ R, (A.submatrix id j).det ≠ 0 := by
  classical
  obtain ⟨I, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.col
  let _ : Fintype I := Fintype.ofInjective a ha
  have hcard : Fintype.card L = Fintype.card I := by
    rw [← h, A.rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  let e : L ≃ I := Fintype.equivOfCardEq hcard
  let j : L ↪ R := ⟨a ∘ e, ha.comp e.injective⟩
  have hcol : LinearIndependent K (A.submatrix id j).col := by
    change LinearIndependent K ((A.col ∘ a) ∘ e)
    exact hli.comp e e.injective
  exact ⟨j, Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.Nonsingular.of_linearIndependent_col hcol)⟩

private theorem full_rank_of_minor (K L R : Type) [Field K] [Fintype L] [DecidableEq L]
    [Fintype R] (A : Matrix L R K) (j : L ↪ R) (h : (A.submatrix id j).det ≠ 0) :
    A.rank = Fintype.card L := by
  refine le_antisymm A.rank_le_card_height ?_
  rw [← Matrix.rank_of_det_ne_zero h]
  exact Matrix.rank_submatrix_le A id j

theorem OMA.solution : type_of% @OMA.S_mo_264569.main := by
  classical
  intro K L R _ _ _ _ E
  let A := biadjacency K L R E
  have hcriterion : A.rank = Fintype.card L ↔ ∃ j : L ↪ R, (signedMatchingSum E j : K) ≠ 0 := by
    constructor
    · intro h
      obtain ⟨j, hj⟩ := exists_square_minor K L R A h
      exact ⟨j, by simpa only [A, det_matches] using hj⟩
    · rintro ⟨j, hj⟩
      apply full_rank_of_minor K L R A j
      simpa only [A, det_matches] using hj
  refine ⟨hcriterion, ?_⟩
  intro j σ hσ hu
  apply hcriterion.mpr
  refine ⟨j, ?_⟩
  have hsum : signedMatchingSum E j = (Equiv.Perm.sign σ : ℤ) := by
    rw [signedMatchingSum, Finset.sum_eq_single σ]
    · simp [hσ]
    · intro τ _ hn
      simp [show ¬ IsMatching E j τ from fun hm => hn (hu τ hm)]
    · simp
  rw [hsum]
  let u : Kˣ := Units.map (Int.castRingHom K) (Equiv.Perm.sign σ)
  exact u.ne_zero
