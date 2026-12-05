import OMAStatements.S_oeis_a383440
import Mathlib

/-!
Proof of the Wildberger-Rubine conjecture recorded in OEIS A383440: the main diagonal of the
Geode Bi-Tri array is `(5n+3)! / ((8n^2+10n+3) (n!)^2 (3n+2)!)`.

We prove the closed form of the whole array (the formula of A383453),
`G[m2, m3] = (2 m2 + 3 m3 + 3)! / ((2 m2 + 2 m3 + 3) (m2 + m3 + 1) (m2 + 2 m3 + 2)! m2! m3!)`,
written below as `F` with `(2a+3b+3)! = (2a+3b+3) (2a+3b+2)!`.

* `F a 0 = C[a+1, 0]`, `F 0 b = C[0, b+1]` and `F a (b+1) + F (a+1) b = C[a+1, b+1]`:
  after peeling off factorials these are identities of rational functions.
  So `F` satisfies the Geode equations (existence).
* Any array `g` satisfying the Geode equations equals `F`, by induction on `m3`, using the
  equations at `(a+1, 0)` and `(a+1, b+1)` (uniqueness).
* On the diagonal, `F n n = a n` since `8n^2 + 10n + 3 = (2n+1)(4n+3)`.
-/

namespace OMA.A383440Proof

open OMA.S_oeis_a383440

/-- The closed form of the Geode Bi-Tri array. -/
def F (a b : ℕ) : ℚ :=
  ((2 * a + 3 * b + 3) * (2 * a + 3 * b + 2).factorial : ℚ) /
    (a.factorial * b.factorial * (a + 2 * b + 2).factorial * (2 * a + 2 * b + 3) * (a + b + 1))

theorem F_row (a : ℕ) : F a 0 = hyperCatalan (a + 1) 0 := by
  unfold F hyperCatalan
  rw [show 2 * (a + 1) + 3 * 0 = 2 * a + 2 by ring, show 1 + (a + 1) + 2 * 0 = a + 2 by ring,
    show 2 * a + 3 * 0 + 2 = 2 * a + 2 by ring, show a + 2 * 0 + 2 = a + 2 by ring,
    Nat.factorial_succ a]
  simp only [Nat.factorial_zero]
  have p1 : ((2 * a + 2).factorial : ℚ) ≠ 0 := by positivity
  have p2 : ((a + 2).factorial : ℚ) ≠ 0 := by positivity
  have p3 : (a.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem F_col (b : ℕ) : F 0 b = hyperCatalan 0 (b + 1) := by
  unfold F hyperCatalan
  have h1 : (2 * 0 + 3 * (b + 1)).factorial = (3 * b + 3) * (3 * b + 2).factorial := by
    rw [show 2 * 0 + 3 * (b + 1) = (3 * b + 2) + 1 by ring, Nat.factorial_succ]
  have h2 : (1 + 0 + 2 * (b + 1)).factorial = (2 * b + 3) * (2 * b + 2).factorial := by
    rw [show 1 + 0 + 2 * (b + 1) = (2 * b + 2) + 1 by ring, Nat.factorial_succ]
  rw [h1, h2, show 2 * 0 + 3 * b + 2 = 3 * b + 2 by ring, show 0 + 2 * b + 2 = 2 * b + 2 by ring,
    Nat.factorial_succ b]
  simp only [Nat.factorial_zero]
  have p1 : ((3 * b + 2).factorial : ℚ) ≠ 0 := by positivity
  have p2 : ((2 * b + 2).factorial : ℚ) ≠ 0 := by positivity
  have p3 : (b.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem F_rec (a b : ℕ) : F a (b + 1) + F (a + 1) b = hyperCatalan (a + 1) (b + 1) := by
  unfold F hyperCatalan
  have h1 : (2 * a + 3 * (b + 1) + 2).factorial
      = (2 * a + 3 * b + 5) * (2 * a + 3 * b + 4).factorial := by
    rw [show 2 * a + 3 * (b + 1) + 2 = (2 * a + 3 * b + 4) + 1 by ring, Nat.factorial_succ]
  have h2 : (2 * (a + 1) + 3 * b + 2) = 2 * a + 3 * b + 4 := by ring
  have h3 : (2 * (a + 1) + 3 * (b + 1)).factorial
      = (2 * a + 3 * b + 5) * (2 * a + 3 * b + 4).factorial := by
    rw [show 2 * (a + 1) + 3 * (b + 1) = (2 * a + 3 * b + 4) + 1 by ring, Nat.factorial_succ]
  have h4 : (a + 2 * (b + 1) + 2).factorial = (a + 2 * b + 4) * (a + 2 * b + 3).factorial := by
    rw [show a + 2 * (b + 1) + 2 = (a + 2 * b + 3) + 1 by ring, Nat.factorial_succ]
  have h5 : (a + 1 + 2 * b + 2) = a + 2 * b + 3 := by ring
  have h6 : (1 + (a + 1) + 2 * (b + 1)).factorial
      = (a + 2 * b + 4) * (a + 2 * b + 3).factorial := by
    rw [show 1 + (a + 1) + 2 * (b + 1) = (a + 2 * b + 3) + 1 by ring, Nat.factorial_succ]
  rw [h1, h2, h3, h4, h5, h6, Nat.factorial_succ a, Nat.factorial_succ b]
  have p1 : ((2 * a + 3 * b + 4).factorial : ℚ) ≠ 0 := by positivity
  have p2 : ((a + 2 * b + 3).factorial : ℚ) ≠ 0 := by positivity
  have p3 : (a.factorial : ℚ) ≠ 0 := by positivity
  have p4 : (b.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem F_isGeode : IsGeode F := by
  intro m2 m3 h
  rcases m2 with _ | a <;> rcases m3 with _ | b
  · exact absurd rfl h
  · simp [F_col]
  · simp [F_row]
  · simp only [Nat.succ_pos, if_true, Nat.add_sub_cancel]
    have := F_rec a b
    linarith

theorem eq_F (g : ℕ → ℕ → ℚ) (hg : IsGeode g) : ∀ b a, g a b = F a b := by
  intro b
  induction b with
  | zero =>
    intro a
    have h := hg (a + 1) 0 (by simp)
    simp only [Nat.succ_pos, if_true, Nat.add_sub_cancel, lt_irrefl, if_false, add_zero] at h
    rw [← h, F_row]
  | succ b ih =>
    intro a
    have h := hg (a + 1) (b + 1) (by simp)
    simp only [Nat.succ_pos, if_true, Nat.add_sub_cancel] at h
    have h2 := F_rec a b
    rw [ih (a + 1)] at h
    linarith

theorem F_diag (n : ℕ) : F n n = a n := by
  unfold F a
  have h1 : (5 * n + 3).factorial = (5 * n + 3) * (5 * n + 2).factorial := by
    rw [show 5 * n + 3 = (5 * n + 2) + 1 by ring, Nat.factorial_succ]
  rw [h1, show 2 * n + 3 * n + 2 = 5 * n + 2 by ring, show n + 2 * n + 2 = 3 * n + 2 by ring]
  have p1 : ((5 * n + 2).factorial : ℚ) ≠ 0 := by positivity
  have p2 : ((3 * n + 2).factorial : ℚ) ≠ 0 := by positivity
  have p3 : (n.factorial : ℚ) ≠ 0 := by positivity
  have p4 : (8 * (n : ℚ) ^ 2 + 10 * n + 3) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

end OMA.A383440Proof

open OMA.A383440Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a383440.main := by
  refine ⟨⟨F, F_isGeode⟩, ?_⟩
  intro g hg n
  rw [eq_F g hg n n, F_diag]
