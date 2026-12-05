import OMAStatements.S_mo_333837

-- Problem: The number of non-singular n x n matrices over F_2 with exactly k non-zero entries
-- Upstream: formal-conjectures statements/mo-333837.lean:0 (declaration OMA.S_mo_333837.main)
-- Credit: @longlongsakana
--
-- Idea. Expanding the n-th power of rowPoly S over the choice of the n rows gives the sum of
-- X^(ones A) over all matrices A whose kernel contains S. Summing (-1)^|S| over the subsets S of
-- the nonzero vectors therefore weights A by the alternating sum over the subsets of
-- (ker A) minus 0, which is 1 when that set is empty and 0 otherwise. The set is empty exactly
-- when det A is nonzero, so the sum is the sum of X^(ones A) over the invertible A.

open Matrix Polynomial OMA.S_mo_333837

namespace OMA.P_mo_333837

lemma sum_pow_eq {n : ℕ} (f : Row n → Polynomial ℤ) :
    (∑ r : Row n, f r) ^ n = ∑ A : Mat n, ∏ i, f (A i) := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Row n)))
    (fun (_ : Fin n) (r : Row n) => f r)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.piFinset_univ] at h
  exact h

lemma rowPoly_pow {n : ℕ} (S : Finset (Row n)) :
    (rowPoly S) ^ n =
      ∑ A : Mat n, if ∀ v ∈ S, A *ᵥ v = 0 then (X : Polynomial ℤ) ^ (ones A) else 0 := by
  unfold rowPoly
  rw [sum_pow_eq]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hA : ∀ v ∈ S, A *ᵥ v = 0
  · rw [if_pos hA]
    have h1 : ∀ i, ∀ v ∈ S, A i ⬝ᵥ v = 0 := fun i v hv => congrFun (hA v hv) i
    have h2 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (if ∀ v ∈ S, A i ⬝ᵥ v = 0 then (X : Polynomial ℤ) ^ (weight (A i)) else 0)
          = X ^ (weight (A i)) := fun i _ => if_pos (h1 i)
    rw [Finset.prod_congr rfl h2, Finset.prod_pow_eq_pow_sum]
    rfl
  · rw [if_neg hA]
    obtain ⟨v, hv, hne⟩ : ∃ v ∈ S, A *ᵥ v ≠ 0 := by
      by_contra hcon
      exact hA (fun v hv => by_contra (fun h => hcon ⟨v, hv, h⟩))
    obtain ⟨i, hi⟩ : ∃ i, (A *ᵥ v) i ≠ 0 := by
      by_contra hcon
      exact hne (funext fun i => by_contra (fun h => hcon ⟨i, h⟩))
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [if_neg]
    intro hall
    exact hi (hall v hv)

lemma alt_sum {n : ℕ} (K : Finset (Row n)) :
    ∑ S ∈ K.powerset, (-1 : Polynomial ℤ) ^ S.card = if K = ∅ then 1 else 0 := by
  have h := congrArg (Int.cast : ℤ → Polynomial ℤ) (Finset.sum_powerset_neg_one_pow_card (x := K))
  rw [Int.cast_sum] at h
  rw [apply_ite (Int.cast : ℤ → Polynomial ℤ)] at h
  simpa using h

lemma inner_sum {n : ℕ} (A : Mat n) :
    ∑ S ∈ (Finset.univ.erase (0 : Row n)).powerset,
        (-1 : Polynomial ℤ) ^ S.card *
          (if ∀ v ∈ S, A *ᵥ v = 0 then (X : Polynomial ℤ) ^ (ones A) else 0)
      = if A.det ≠ 0 then (X : Polynomial ℤ) ^ (ones A) else 0 := by
  classical
  set K : Finset (Row n) := (Finset.univ.erase (0 : Row n)).filter (fun v => A *ᵥ v = 0) with hK
  have hfilter : (Finset.univ.erase (0 : Row n)).powerset.filter (fun S => ∀ v ∈ S, A *ᵥ v = 0)
      = K.powerset := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, hK, Finset.subset_iff]
    constructor
    · rintro ⟨h1, h2⟩ v hv
      exact ⟨h1 hv, h2 v hv⟩
    · intro h
      exact ⟨fun v hv => (h hv).1, fun v hv => (h hv).2⟩
  have hsum : ∑ S ∈ (Finset.univ.erase (0 : Row n)).powerset,
        (-1 : Polynomial ℤ) ^ S.card *
          (if ∀ v ∈ S, A *ᵥ v = 0 then (X : Polynomial ℤ) ^ (ones A) else 0)
      = ∑ S ∈ K.powerset, (-1 : Polynomial ℤ) ^ S.card * (X : Polynomial ℤ) ^ (ones A) := by
    rw [← hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S _
    split_ifs <;> simp
  rw [hsum, ← Finset.sum_mul, alt_sum]
  have hKdet : K = ∅ ↔ A.det ≠ 0 := by
    rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff, Finset.eq_empty_iff_forall_notMem]
    constructor
    · rintro h ⟨v, hv0, hv⟩
      exact h v (by simp [hK, hv0, hv])
    · intro h v hv
      simp only [hK, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hv
      exact h ⟨v, hv.1, hv.2⟩
  by_cases hd : A.det ≠ 0
  · rw [if_pos (hKdet.mpr hd), if_pos hd, one_mul]
  · rw [if_neg (fun h => hd (hKdet.mp h)), if_neg hd, zero_mul]

end OMA.P_mo_333837

open OMA.P_mo_333837 in
theorem OMA.solution : type_of% @OMA.S_mo_333837.main := by
  intro n k
  have key : (∑ S ∈ (Finset.univ.erase (0 : Row n)).powerset,
        (-1 : Polynomial ℤ) ^ S.card * (rowPoly S) ^ n)
      = ∑ A : Mat n, if A.det ≠ 0 then (X : Polynomial ℤ) ^ (ones A) else 0 := by
    simp_rw [rowPoly_pow, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro A _
    exact inner_sum A
  rw [key, Polynomial.finsetSum_coeff, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hd : A.det ≠ 0
  · by_cases hk : ones A = k
    · simp [hd, hk]
    · simp [hd, hk, Polynomial.coeff_X_pow, Ne.symm hk]
  · simp [hd]
