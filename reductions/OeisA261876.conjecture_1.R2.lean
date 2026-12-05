import FormalConjectures.OEIS.«261876»

/-!
# A squarefree reduction of A261876

A representation of a squarefree part extends to the original integer by scaling each
coordinate. In the exceptional residue class, two explicit constructions give representations
with first three coordinates proportional to either `(2 * r * s, v, v)` or `(2, 1, 3)`.
-/

-- Reduction OeisA261876.conjecture_1.R2 of Refining Lagrange's four-square theorem with $(5x^2 + 7y^2 + 9z^2)yz$ a square — conjecture 1
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_OeisA261876_conjecture_1_R2

open OeisA261876

private lemma le_of_sq_le {x n : ℕ} (h : x ^ 2 ≤ n) : x ≤ n := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · exact Nat.zero_le n
  · exact (le_self_pow₀ hx (by norm_num)).trans h

-- The finite-sum witness argument is adapted from @JamesSlash in
-- reductions/OeisA261876.conjecture_1.R1.lean.
private lemma pos_of_rep {n x y z w : ℕ} (heq : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n)
    (hz : 0 < z) (hsq : IsSquare ((5 * x ^ 2 + 7 * y ^ 2 + 9 * z ^ 2) * y * z)) :
    0 < a n := by
  have hx : x ≤ n := le_of_sq_le (by omega)
  have hy : y ≤ n := le_of_sq_le (by omega)
  have hzn : z ≤ n := le_of_sq_le (by omega)
  have hw : w ≤ n := le_of_sq_le (by omega)
  unfold a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨x, Finset.mem_range.mpr (by omega), ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨y, Finset.mem_range.mpr (by omega), ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨z, Finset.mem_Ico.mpr ⟨hz, by omega⟩, ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨w, Finset.mem_range.mpr (by omega), ?_⟩
  obtain ⟨t, ht⟩ := hsq
  simp [heq, isSquare, ht, Nat.sqrt_eq', ← sq]

private lemma pos_of_scaled_rep {n d x y z w : ℕ} (hd : 0 < d)
    (heq : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n) (hz : 0 < z)
    (hsq : IsSquare ((5 * x ^ 2 + 7 * y ^ 2 + 9 * z ^ 2) * y * z)) :
    0 < a (d ^ 2 * n) := by
  apply pos_of_rep (x := d * x) (y := d * y) (z := d * z) (w := d * w)
  · rw [← heq]
    ring
  · exact Nat.mul_pos hd hz
  · obtain ⟨t, ht⟩ := hsq
    refine ⟨d ^ 2 * t, ?_⟩
    calc
      (5 * (d * x) ^ 2 + 7 * (d * y) ^ 2 + 9 * (d * z) ^ 2) * (d * y) * (d * z)
          = d ^ 4 * ((5 * x ^ 2 + 7 * y ^ 2 + 9 * z ^ 2) * y * z) := by ring
      _ = (d ^ 2 * t) * (d ^ 2 * t) := by rw [ht]; ring

private lemma rep_of_three_squares {n x y z : ℕ} (hn : 0 < n)
    (h : n = x ^ 2 + y ^ 2 + z ^ 2) :
    ∃ p q r s : ℕ, p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 = n ∧ 0 < r ∧
      IsSquare ((5 * p ^ 2 + 7 * q ^ 2 + 9 * r ^ 2) * q * r) := by
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · rcases Nat.eq_zero_or_pos y with rfl | hy
    · refine ⟨0, 0, x, 0, by simpa using h.symm, ?_, by simp⟩
      by_contra! hx
      simp [Nat.eq_zero_of_le_zero hx] at h
      omega
    · exact ⟨x, 0, y, 0, by simpa using h.symm, hy, by simp⟩
  · exact ⟨x, 0, z, y, by simpa [add_comm, add_left_comm, add_assoc] using h.symm, hz, by simp⟩

private lemma diagonal_identity {r s v : ℕ}
    (h : r ^ 2 + 4 * v = 5 * s ^ 2 ∨ 5 * s ^ 2 + 4 * v = r ^ 2) :
    5 * (2 * (r * s)) ^ 2 + 7 * v ^ 2 + 9 * v ^ 2 = (r ^ 2 + 5 * s ^ 2) ^ 2 := by
  calc
    _ = 4 * r ^ 2 * (5 * s ^ 2) + (4 * v) ^ 2 := by ring
    _ = _ := by rcases h with h | h <;> rw [← h] <;> ring

private lemma rep_of_diagonal {n r s d v w : ℕ} (hd : 0 < d) (hv : 0 < v)
    (h : r ^ 2 + 4 * v = 5 * s ^ 2 ∨ 5 * s ^ 2 + 4 * v = r ^ 2)
    (heq : n = d ^ 2 * (4 * (r * s) ^ 2 + 2 * v ^ 2) + w ^ 2) :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ 0 < z ∧
      IsSquare ((5 * x ^ 2 + 7 * y ^ 2 + 9 * z ^ 2) * y * z) := by
  refine ⟨d * (2 * (r * s)), d * v, d * v, w, ?_, Nat.mul_pos hd hv, ?_⟩
  · rw [heq]
    ring
  · refine ⟨d ^ 2 * (r ^ 2 + 5 * s ^ 2) * v, ?_⟩
    calc
      _ = d ^ 4 * ((5 * (2 * (r * s)) ^ 2 + 7 * v ^ 2 + 9 * v ^ 2) * v * v) := by ring
      _ = _ := by rw [diagonal_identity h]; ring

private lemma rep_of_fourteen {n d w : ℕ} (hd : 0 < d)
    (heq : n = 14 * d ^ 2 + w ^ 2) :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ 0 < z ∧
      IsSquare ((5 * x ^ 2 + 7 * y ^ 2 + 9 * z ^ 2) * y * z) := by
  refine ⟨2 * d, d, 3 * d, w, ?_, by positivity, ⟨18 * d ^ 2, by ring⟩⟩
  rw [heq]
  ring

/-- The squarefree case of the Gauss–Legendre three-square theorem.
See A. M. Legendre, Essai sur la théorie des nombres (1798). -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → n % 8 ≠ 7 →
    ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2

/-- Squarefree integers congruent to 7 modulo 8 outside both explicit families. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → n % 8 = 7 →
    ¬ (∃ r s d v w : ℕ, 0 < d ∧ 0 < v ∧
      (r ^ 2 + 4 * v = 5 * s ^ 2 ∨ 5 * s ^ 2 + 4 * v = r ^ 2) ∧
      n = d ^ 2 * (4 * (r * s) ^ 2 + 2 * v ^ 2) + w ^ 2) →
    ¬ (∃ d w : ℕ, 0 < d ∧ n = 14 * d ^ 2 + w ^ 2) →
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ 0 < z ∧
      IsSquare ((5 * x ^ 2 + 7 * y ^ 2 + 9 * z ^ 2) * y * z)

theorem main : H1 → H2 → type_of% @OeisA261876.conjecture_1 := by
  intro h1 h2 n hn
  obtain ⟨m, k, hm, hk, rfl, hsf⟩ := Nat.sq_mul_squarefree_of_pos hn
  suffices ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = m ∧ 0 < z ∧
      IsSquare ((5 * x ^ 2 + 7 * y ^ 2 + 9 * z ^ 2) * y * z) by
    obtain ⟨x, y, z, w, heq, hz, hsq⟩ := this
    exact pos_of_scaled_rep hk heq hz hsq
  by_cases h7 : m % 8 = 7
  · by_cases hd : ∃ r s d v w : ℕ, 0 < d ∧ 0 < v ∧
        (r ^ 2 + 4 * v = 5 * s ^ 2 ∨ 5 * s ^ 2 + 4 * v = r ^ 2) ∧
        m = d ^ 2 * (4 * (r * s) ^ 2 + 2 * v ^ 2) + w ^ 2
    · obtain ⟨r, s, d, v, w, hd, hv, h, heq⟩ := hd
      exact rep_of_diagonal hd hv h heq
    · by_cases hf : ∃ d w : ℕ, 0 < d ∧ m = 14 * d ^ 2 + w ^ 2
      · obtain ⟨d, w, hd, heq⟩ := hf
        exact rep_of_fourteen hd heq
      · exact h2 m hsf h7 hd hf
  · obtain ⟨x, y, z, heq⟩ := h1 m hsf h7
    exact rep_of_three_squares hm heq

end OMA.R_OeisA261876_conjecture_1_R2
