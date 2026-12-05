import OMAStatements.S_mo_196442

open Polynomial Finset

-- We specialize the roots-of-unity identity (2.3) in Bruce Reznick,
-- Linearly dependent powers of binary quadratic forms (arXiv:1903.11569),
-- to exponent d and modulus d - 1. Only the middle binomial term survives.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_196442.main) := by
  classical
  intro h
  obtain ⟨D, hD⟩ := h 2
  let r := 2 * D + 3
  let m := D + 2
  let ζ := Complex.exp (2 * Real.pi * Complex.I / r)
  have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp _ (by dsimp [r]; omega)
  let f : Fin (r + 1) → Polynomial ℂ :=
    Fin.cons X (fun i : Fin r => C (ζ ^ (i : ℕ)) * X ^ 2 + 1)
  have hf : ∀ i, f i ≠ 0 ∧ (f i).natDegree ≤ 2 := by
    intro i
    refine Fin.cases (by simp [f]) (fun j => ?_) i
    simp only [f, Fin.cons_succ]
    constructor
    · intro he
      have := congrArg (fun p : Polynomial ℂ => p.eval 0) he
      simp at this
    · apply natDegree_add_le_of_degree_le
      · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
      · simp
  have hdist : ∀ i j, ∀ c : ℂ, f i = c • f j → i = j := by
    intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · intro j
      refine Fin.cases (by simp) (fun b c he => ?_) j
      have := congrArg (fun p : Polynomial ℂ => p.coeff 1) he
      simp [f, -map_pow, coeff_C_mul_X_pow, coeff_one] at this
    · intro j
      refine Fin.cases (fun c he => ?_) (fun b c he => ?_) j
      · have := congrArg (fun p : Polynomial ℂ => p.eval 0) he
        simp [f, eval_smul] at this
      · have hc := congrArg (fun p : Polynomial ℂ => p.eval 0) he
        simp [f, eval_smul] at hc
        have hab := congrArg (fun p : Polynomial ℂ => p.coeff 2) he
        simp [f, ← hc, -map_pow, coeff_C_mul_X_pow, coeff_one] at hab
        exact congrArg Fin.succ (Fin.ext (hζ.pow_inj a.isLt b.isLt hab))
  have hLI := hD (r + 1) (by dsimp [r]; omega) f hf hdist
  -- The sum of the character of exponent D + 1 + k vanishes except at k = m.
  have filterSum (k : ℕ) (hk : k ≤ r + 1) :
      ∑ i : Fin r, (ζ ^ (D + 1 + k)) ^ (i : ℕ) = if k = m then (r : ℂ) else 0 := by
    by_cases he : k = m
    · subst k
      have hm : D + 1 + m = r := by dsimp [m, r]; omega
      simp [hm, hζ.pow_eq_one]
    · rw [if_neg he, Fin.sum_univ_eq_sum_range]
      have hn : ζ ^ (D + 1 + k) ≠ 1 := by
        intro ho
        have hd := hζ.dvd_of_pow_eq_one _ ho
        have := Nat.eq_of_dvd_of_lt_two_mul (by omega : D + 1 + k ≠ 0) hd
          (by dsimp [r] at *; omega)
        dsimp [m, r] at *
        omega
      have hp : (ζ ^ (D + 1 + k)) ^ r = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      have hg := geom_sum_mul (ζ ^ (D + 1 + k)) r
      rw [hp, sub_self] at hg
      exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hn)
  let A : ℂ := r * ((r + 1).choose m : ℂ)
  let g : Fin (r + 1) → ℂ :=
    Fin.cons (-A) (fun i : Fin r => (ζ ^ (i : ℕ)) ^ (D + 1))
  have relation : ∑ i, g i • f i ^ (r + 1) = 0 := by
    apply Polynomial.funext
    intro x
    rw [Fin.sum_univ_succ]
    simp only [g, f, Fin.cons_zero, Fin.cons_succ, eval_add, eval_finsetSum,
      eval_smul, eval_pow, eval_X, eval_mul, eval_C, eval_one, eval_zero, smul_eq_mul]
    have expansion (i : Fin r) :
        (ζ ^ (i : ℕ)) ^ (D + 1) * (ζ ^ (i : ℕ) * x ^ 2 + 1) ^ (r + 1) =
        ∑ k ∈ range (r + 2), (ζ ^ (D + 1 + k)) ^ (i : ℕ) *
          ((x ^ 2) ^ k * ((r + 1).choose k : ℂ)) := by
      rw [add_pow, Finset.mul_sum]
      apply sum_congr rfl
      intro k _
      rw [mul_pow, one_pow, mul_one, mul_assoc, ← mul_assoc, ← mul_assoc]
      rw [← pow_add, ← pow_mul, Nat.mul_comm, pow_mul]
      rw [mul_assoc]
    simp_rw [expansion]
    rw [sum_comm]
    simp_rw [← sum_mul]
    have hs : ∑ k ∈ range (r + 2), (∑ i : Fin r, (ζ ^ (D + 1 + k)) ^ (i : ℕ)) *
        ((x ^ 2) ^ k * ((r + 1).choose k : ℂ)) =
        (r : ℂ) * ((x ^ 2) ^ m * ((r + 1).choose m : ℂ)) := by
      rw [sum_eq_single m]
      · rw [filterSum m (by dsimp [m, r]; omega), if_pos rfl]
      · intro k hk hkm
        rw [filterSum k (by have := mem_range.mp hk; omega), if_neg hkm, zero_mul]
      · simp [mem_range, m, r]; omega
    rw [hs, ← pow_mul, show 2 * m = r + 1 by dsimp [r, m]; omega]
    dsimp [A]
    ring
  let j : Fin r := ⟨0, by dsimp [r]; omega⟩
  have hz := Fintype.linearIndependent_iff.mp hLI g relation j.succ
  simpa [g, j] using hz
