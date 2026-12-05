import OMAStatements.S_oeis_a271485

/-!
# A271485: the maximal term of the TRIP-Stern sequence (e,13,e)

Let `F0 (x, y, z) = (x + z, z, y)` and `F1 (x, y, z) = (x, y, x + z)` (the two steps of `T`).
Every triple of every level satisfies `y ≤ x`. For a dual vector `f` put `f · t` for the dot
product; then `f · F0 t = G0 f · t` and `f · F1 t = G1 f · t`, where `G0 (p, q, r) = (p, r, p + q)`
and `G1 (p, q, r) = (p + r, q, r)`.

Let `B` be the integer sequence with `B (n + 5) = A(n)` (Barker's recurrence, run backwards to
negative indices). We give five explicit dual vectors `psi j m` for every budget `m` (closed forms
in `B` for `m ≥ 1`, and `(1,0,0)`, `(0,0,1)` for `m = 0`) such that
* `G0 (psi j m)` and `G1 (psi j m)` are each dominated by some `psi k (m + 1)` in the order
  `f ≤ g ↔ f.1 ≤ g.1 ∧ f.1 + f.2.1 ≤ g.1 + g.2.1 ∧ f.2.2 ≤ g.2.2`, which compares dot products
  with vectors satisfying `y ≤ x`;
* the entries of `psi j m` sum to at most `B (m + 5)`.
By induction on the level, every triple `t` of level `n` satisfies `psi j m · t ≤ B (n + m + 5)`;
with `m = 0` all entries are at most `B (n + 5)`. Every needed inequality between closed forms is
a combination of `B` satisfying the same recurrence, so it follows from three initial values.
The value is attained on the paths `(10)^k` from `1` and from `2`, so `a n = B (n + 5)`.
-/

namespace OMA.A271485Pf

open OMA.S_oeis_a271485

/-- `B (n + 5)` is the conjectured closed form of `a n`. -/
def B : ℕ → ℤ
  | 0 => 0
  | 1 => -1
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | 5 => 1
  | (n + 6) => 2 * B (n + 4) + B (n + 2) - B n

theorem B_rec (n : ℕ) : B (n + 6) = 2 * B (n + 4) + B (n + 2) - B n := by
  rw [B]

theorem B_rec7 (n : ℕ) : B (n + 7) = 2 * B (n + 5) + B (n + 3) - B (n + 1) :=
  B_rec (n + 1)

/-- A combination of six consecutive values of `B`. -/
def L (c0 c1 c2 c3 c4 c5 : ℤ) (p : ℕ) : ℤ :=
  c0 * B p + c1 * B (p + 1) + c2 * B (p + 2) + c3 * B (p + 3) + c4 * B (p + 4) + c5 * B (p + 5)

theorem L_rec (c0 c1 c2 c3 c4 c5 : ℤ) (p : ℕ) :
    L c0 c1 c2 c3 c4 c5 (p + 6) =
      2 * L c0 c1 c2 c3 c4 c5 (p + 4) + L c0 c1 c2 c3 c4 c5 (p + 2) - L c0 c1 c2 c3 c4 c5 p := by
  have h0 := B_rec p
  have h1 := B_rec (p + 1)
  have h2 := B_rec (p + 2)
  have h3 := B_rec (p + 3)
  have h4 := B_rec (p + 4)
  have h5 := B_rec (p + 5)
  simp only [L, add_assoc, Nat.reduceAdd] at *
  linear_combination c0 * h0 + c1 * h1 + c2 * h2 + c3 * h3 + c4 * h4 + c5 * h5

/-- Positivity along one parity class from three nondecreasing nonnegative initial values. -/
theorem pos_L (s : ℕ → ℤ) (hs : ∀ p, s (p + 6) = 2 * s (p + 4) + s (p + 2) - s p) (r : ℕ)
    (hlow : ∀ p < r, p % 2 = r % 2 → 0 ≤ s p) (h0 : 0 ≤ s r) (h1 : s r ≤ s (r + 2))
    (h2 : s (r + 2) ≤ s (r + 4)) (p : ℕ) (hp : p % 2 = r % 2) : 0 ≤ s p := by
  have key : ∀ q, 0 ≤ s (r + 2 * q) ∧ s (r + 2 * q) ≤ s (r + 2 * q + 2) ∧
      s (r + 2 * q + 2) ≤ s (r + 2 * q + 4) := by
    intro q
    induction q with
    | zero => simpa using ⟨h0, h1, h2⟩
    | succ q ih =>
      obtain ⟨a, b, c⟩ := ih
      have e := hs (r + 2 * q)
      have e1 : r + 2 * (q + 1) = r + 2 * q + 2 := by ring
      have e2 : r + 2 * q + 2 + 2 = r + 2 * q + 4 := by ring
      have e3 : r + 2 * q + 2 + 4 = r + 2 * q + 6 := by ring
      rw [e1, e2, e3]
      exact ⟨by linarith, c, by linarith⟩
  rcases lt_or_ge p r with h | h
  · exact hlow p h hp
  · obtain ⟨q, rfl⟩ : ∃ q, p = r + 2 * q := ⟨(p - r) / 2, by omega⟩
    exact (key q).1

/-- Transposes of the two steps. -/
def G0 (f : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (f.1, f.2.2, f.1 + f.2.1)

def G1 (f : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (f.1 + f.2.2, f.2.1, f.2.2)

def dot (f : ℤ × ℤ × ℤ) (t : ℕ × ℕ × ℕ) : ℤ := f.1 * t.1 + f.2.1 * t.2.1 + f.2.2 * t.2.2

/-- The domination order on dual vectors (valid against triples with `y ≤ x`). -/
def dom (f g : ℤ × ℤ × ℤ) : Prop := f.1 ≤ g.1 ∧ f.1 + f.2.1 ≤ g.1 + g.2.1 ∧ f.2.2 ≤ g.2.2

theorem dot_le (f g : ℤ × ℤ × ℤ) (t : ℕ × ℕ × ℕ) (h : dom f g) (ht : t.2.1 ≤ t.1) :
    dot f t ≤ dot g t := by
  obtain ⟨h1, h2, h3⟩ := h
  have ht' : (t.2.1 : ℤ) ≤ t.1 := by exact_mod_cast ht
  have a : (0 : ℤ) ≤ t.2.1 := by positivity
  have c : (0 : ℤ) ≤ t.2.2 := by positivity
  unfold dot
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr ht'),
    mul_nonneg (sub_nonneg.mpr h2) a, mul_nonneg (sub_nonneg.mpr h3) c]

/-- The dual functional number `j` at budget `p + 1` (closed form in `B`). -/
def psiF (j p : ℕ) : ℤ × ℤ × ℤ :=
  match j with
  | 0 => (- B (p + 2) - B (p + 4) + B (p + 6), B (p + 2), B (p + 4))
  | 1 => (B (p + 1) + B (p + 2) + 2 * B (p + 3) - 2 * B (p + 4) - B (p + 5) + B (p + 6), B (p + 2) + B (p + 3) + B (p + 5) - B (p + 6), B (p + 1) + 2 * B (p + 2) + 3 * B (p + 3) - 3 * B (p + 4) - B (p + 5) + B (p + 6))
  | 2 => (B (p + 1) - B (p + 2) - 2 * B (p + 3) + B (p + 4) - 2 * B (p + 5) + 2 * B (p + 6), B (p + 1), - B (p + 1) + B (p + 2) + B (p + 3) + 3 * B (p + 5) - 2 * B (p + 6))
  | 3 => (- B (p + 2) + B (p + 3) + B (p + 4), B (p + 4) + B (p + 5) - B (p + 6), B (p + 3))
  | _ => (- B (p + 1) + 2 * B (p + 2) + B (p + 3), B (p + 3) + B (p + 4) - B (p + 5), B (p + 2))

theorem closeF0 (j p : ℕ) (hj : j < 5) : ∃ k, k < 5 ∧ dom (G0 (psiF j p)) (psiF k (p + 1)) := by
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · interval_cases j
    · refine ⟨0, by norm_num, ?_, ?_, ?_⟩
      · have h := pos_L (L (1) (-1) (0) (0) (-1) (1)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (1) (-1) (0) (1) (-2) (1)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (1) (0) (-1) (0) (-1) (1)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
    · refine ⟨0, by norm_num, ?_, ?_, ?_⟩
      · have h := pos_L (L (1) (-2) (-2) (-2) (0) (2)) (L_rec _ _ _ _ _ _) 2 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (2) (-3) (-5) (-4) (1) (3)) (L_rec _ _ _ _ _ _) 6 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (0) (-1) (-2) (-3) (2) (1)) (L_rec _ _ _ _ _ _) 2 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
    · refine ⟨0, by norm_num, ?_, ?_, ?_⟩
      · have h := pos_L (L (2) (-2) (-1) (2) (-5) (3)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (0) (-1) (0) (2) (-1) (0)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (2) (-2) (-1) (2) (-5) (3)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
    · refine ⟨1, by norm_num, ?_, ?_, ?_⟩
      · have h := pos_L (L (1) (-1) (1) (1) (-1) (0)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (0) (0) (2) (0) (2) (-2)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (0) (-1) (2) (2) (1) (-2)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
    · refine ⟨2, by norm_num, ?_, ?_, ?_⟩
      · have h := pos_L (L (2) (-1) (-3) (0) (-6) (5)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (2) (-1) (-3) (0) (-6) (5)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (-3) (3) (0) (-3) (6) (-3)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
  · interval_cases j
    · refine ⟨0, by norm_num, ?_, ?_, ?_⟩
      · have h := pos_L (L (1) (-1) (0) (0) (-1) (1)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (1) (-1) (0) (1) (-2) (1)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (1) (0) (-1) (0) (-1) (1)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
    · refine ⟨0, by norm_num, ?_, ?_, ?_⟩
      · have h := pos_L (L (1) (-2) (-2) (-2) (0) (2)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (2) (-3) (-5) (-4) (1) (3)) (L_rec _ _ _ _ _ _) 5 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (0) (-1) (-2) (-3) (2) (1)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
    · refine ⟨0, by norm_num, ?_, ?_, ?_⟩
      · have h := pos_L (L (2) (-2) (-1) (2) (-5) (3)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (0) (-1) (0) (2) (-1) (0)) (L_rec _ _ _ _ _ _) 3 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (2) (-2) (-1) (2) (-5) (3)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
    · refine ⟨0, by norm_num, ?_, ?_, ?_⟩
      · have h := pos_L (L (0) (-1) (1) (-1) (-1) (1)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (0) (-1) (1) (-1) (-1) (1)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (-1) (0) (2) (-1) (0) (0)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
    · refine ⟨1, by norm_num, ?_, ?_, ?_⟩
      · have h := pos_L (L (1) (0) (-2) (1) (0) (0)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (0) (1) (-2) (1) (3) (-2)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (1) (0) (-2) (1) (0) (0)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G0, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]

theorem closeF1 (j p : ℕ) (hj : j < 5) : ∃ k, k < 5 ∧ dom (G1 (psiF j p)) (psiF k (p + 1)) := by
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · interval_cases j
    · refine ⟨3, by norm_num, ?_, ?_, ?_⟩
      · have h := pos_L (L (1) (0) (0) (-1) (-1) (1)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (0) (1) (0) (-2) (1) (0)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (0) (0) (0) (0) (0) (0)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
    · refine ⟨3, by norm_num, ?_, ?_, ?_⟩
      · have h := pos_L (L (2) (-2) (-5) (-6) (2) (3)) (L_rec _ _ _ _ _ _) 6 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (0) (-1) (-4) (-8) (6) (1)) (L_rec _ _ _ _ _ _) 6 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (1) (-1) (-3) (-3) (2) (1)) (L_rec _ _ _ _ _ _) 6 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
    · refine ⟨3, by norm_num, ?_, ?_, ?_⟩
      · have h := pos_L (L (0) (0) (0) (0) (0) (0)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (-1) (0) (1) (-1) (2) (-1)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (-2) (1) (1) (-1) (5) (-3)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
    · refine ⟨4, by norm_num, ?_, ?_, ?_⟩
      · have h := pos_L (L (0) (0) (0) (0) (0) (0)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (0) (0) (0) (0) (0) (0)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (0) (0) (0) (0) (0) (0)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
    · refine ⟨3, by norm_num, ?_, ?_, ?_⟩
      · have h := pos_L (L (0) (1) (-3) (-2) (1) (1)) (L_rec _ _ _ _ _ _) 2 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (-1) (2) (-2) (-4) (2) (1)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (0) (0) (-1) (0) (1) (0)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
  · interval_cases j
    · refine ⟨2, by norm_num, ?_, ?_, ?_⟩
      · have h := pos_L (L (3) (-2) (-1) (1) (-8) (5)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (3) (-2) (-1) (1) (-8) (5)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (-3) (2) (2) (-1) (6) (-4)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
    · refine ⟨2, by norm_num, ?_, ?_, ?_⟩
      · have h := pos_L (L (4) (-4) (-6) (-4) (-5) (7)) (L_rec _ _ _ _ _ _) 9 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (3) (-4) (-5) (-5) (-3) (6)) (L_rec _ _ _ _ _ _) 9 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (-2) (1) (-1) (-4) (8) (-3)) (L_rec _ _ _ _ _ _) 5 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
    · refine ⟨3, by norm_num, ?_, ?_, ?_⟩
      · have h := pos_L (L (0) (0) (0) (0) (0) (0)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (-1) (0) (1) (-1) (2) (-1)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (-2) (1) (1) (-1) (5) (-3)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
    · refine ⟨4, by norm_num, ?_, ?_, ?_⟩
      · have h := pos_L (L (0) (0) (0) (0) (0) (0)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (0) (0) (0) (0) (0) (0)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (0) (0) (0) (0) (0) (0)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
    · refine ⟨2, by norm_num, ?_, ?_, ?_⟩
      · have h := pos_L (L (2) (-1) (-4) (0) (-6) (5)) (L_rec _ _ _ _ _ _) 5 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (2) (-1) (-3) (-1) (-7) (6)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]
      · have h := pos_L (L (-3) (2) (1) (-1) (7) (-4)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
        simp only [L] at h
        simp only [psiF, G1, add_assoc, Nat.reduceAdd]
        linarith [B_rec p, B_rec7 p]

theorem sumF (j p : ℕ) (hj : j < 5) : (psiF j p).1 + (psiF j p).2.1 + (psiF j p).2.2 ≤ B (p + 6) := by
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · interval_cases j
    · have h := pos_L (L (0) (0) (0) (0) (0) (0)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
      simp only [L] at h
      simp only [psiF]
      linarith [B_rec p]
    · have h := pos_L (L (0) (-2) (-4) (-6) (5) (1)) (L_rec _ _ _ _ _ _) 6 (by decide) (by decide) (by decide) (by decide) p (by omega)
      simp only [L] at h
      simp only [psiF]
      linarith [B_rec p]
    · have h := pos_L (L (-1) (-1) (1) (1) (1) (-1)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
      simp only [L] at h
      simp only [psiF]
      linarith [B_rec p]
    · have h := pos_L (L (-2) (0) (3) (-2) (2) (-1)) (L_rec _ _ _ _ _ _) 4 (by decide) (by decide) (by decide) (by decide) p (by omega)
      simp only [L] at h
      simp only [psiF]
      linarith [B_rec p]
    · have h := pos_L (L (-1) (1) (-2) (-2) (1) (1)) (L_rec _ _ _ _ _ _) 0 (by decide) (by decide) (by decide) (by decide) p (by omega)
      simp only [L] at h
      simp only [psiF]
      linarith [B_rec p]
  · interval_cases j
    · have h := pos_L (L (0) (0) (0) (0) (0) (0)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
      simp only [L] at h
      simp only [psiF]
      linarith [B_rec p]
    · have h := pos_L (L (0) (-2) (-4) (-6) (5) (1)) (L_rec _ _ _ _ _ _) 9 (by decide) (by decide) (by decide) (by decide) p (by omega)
      simp only [L] at h
      simp only [psiF]
      linarith [B_rec p]
    · have h := pos_L (L (-1) (-1) (1) (1) (1) (-1)) (L_rec _ _ _ _ _ _) 3 (by decide) (by decide) (by decide) (by decide) p (by omega)
      simp only [L] at h
      simp only [psiF]
      linarith [B_rec p]
    · have h := pos_L (L (-2) (0) (3) (-2) (2) (-1)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
      simp only [L] at h
      simp only [psiF]
      linarith [B_rec p]
    · have h := pos_L (L (-1) (1) (-2) (-2) (1) (1)) (L_rec _ _ _ _ _ _) 1 (by decide) (by decide) (by decide) (by decide) p (by omega)
      simp only [L] at h
      simp only [psiF]
      linarith [B_rec p]

/-- The dual vectors for every budget `m`. -/
def psi (j m : ℕ) : ℤ × ℤ × ℤ :=
  match m with
  | 0 => if j = 0 then (1, 0, 0) else (0, 0, 1)
  | p + 1 => psiF j p

theorem close0 (j m : ℕ) (hj : j < 5) : ∃ k, k < 5 ∧ dom (G0 (psi j m)) (psi k (m + 1)) := by
  cases m with
  | zero =>
    refine ⟨0, by norm_num, ?_⟩
    by_cases h : j = 0
    · simp only [psi, psiF, h, if_true, G0, dom]
      norm_num [B]
    · simp only [psi, psiF, h, if_false, G0, dom]
      norm_num [B]
  | succ p => exact closeF0 j p hj

theorem close1 (j m : ℕ) (hj : j < 5) : ∃ k, k < 5 ∧ dom (G1 (psi j m)) (psi k (m + 1)) := by
  cases m with
  | zero =>
    refine ⟨0, by norm_num, ?_⟩
    by_cases h : j = 0
    · simp only [psi, psiF, h, if_true, G1, dom]
      norm_num [B]
    · simp only [psi, psiF, h, if_false, G1, dom]
      norm_num [B]
  | succ p => exact closeF1 j p hj

theorem sum_psi (j m : ℕ) (hj : j < 5) :
    (psi j m).1 + (psi j m).2.1 + (psi j m).2.2 ≤ B (m + 5) := by
  cases m with
  | zero =>
    by_cases h : j = 0
    · simp only [psi, h, if_true]
      norm_num [B]
    · simp only [psi, h, if_false]
      norm_num [B]
  | succ p =>
    have := sumF j p hj
    simp only [psi]
    simpa only [add_assoc, Nat.reduceAdd] using this

/-- The invariant of the triples of level `n`. -/
def Inv (n : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  t.2.1 ≤ t.1 ∧ ∀ m j, j < 5 → dot (psi j m) t ≤ B (n + m + 5)

theorem T_one : T 1 = (1, 1, 1) := by
  rw [T, dif_pos (le_refl 1)]

theorem T_step (l : ℕ) (hl : 2 ≤ l) : T l = if l % 2 = 0 then
    ((T (l / 2)).1 + (T (l / 2)).2.2, (T (l / 2)).2.2, (T (l / 2)).2.1) else
    ((T (l / 2)).1, (T (l / 2)).2.1, (T (l / 2)).1 + (T (l / 2)).2.2) := by
  rw [T, dif_neg (by omega)]

theorem inv_level (n : ℕ) : ∀ l, 2 ^ n ≤ l → l ≤ 2 ^ (n + 1) - 1 → Inv n (T l) := by
  induction n with
  | zero =>
    intro l h1 h2
    have hl : l = 1 := by simp at h1 h2; omega
    subst hl
    rw [T_one]
    refine ⟨le_refl _, fun m j hj => ?_⟩
    have := sum_psi j m hj
    simp only [dot, Nat.cast_one, mul_one, zero_add]
    exact this
  | succ n ih =>
    intro l h1 h2
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hp2 : 2 ^ (n + 1 + 1) = 4 * 2 ^ n := by ring
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    obtain ⟨hi1, hi2⟩ := ih (l / 2) (by omega) (by omega)
    rw [T_step l (by omega)]
    split_ifs with hl
    · refine ⟨by simp, fun m j hj => ?_⟩
      obtain ⟨k, hk, hd⟩ := close0 j m hj
      calc dot (psi j m) ((T (l / 2)).1 + (T (l / 2)).2.2, (T (l / 2)).2.2, (T (l / 2)).2.1)
          = dot (G0 (psi j m)) (T (l / 2)) := by simp only [dot, G0]; push_cast; ring
        _ ≤ dot (psi k (m + 1)) (T (l / 2)) := dot_le _ _ _ hd hi1
        _ ≤ B (n + (m + 1) + 5) := hi2 (m + 1) k hk
        _ = B (n + 1 + m + 5) := by ring_nf
    · refine ⟨hi1, fun m j hj => ?_⟩
      obtain ⟨k, hk, hd⟩ := close1 j m hj
      calc dot (psi j m) ((T (l / 2)).1, (T (l / 2)).2.1, (T (l / 2)).1 + (T (l / 2)).2.2)
          = dot (G1 (psi j m)) (T (l / 2)) := by simp only [dot, G1]; push_cast; ring
        _ ≤ dot (psi k (m + 1)) (T (l / 2)) := dot_le _ _ _ hd hi1
        _ ≤ B (n + (m + 1) + 5) := hi2 (m + 1) k hk
        _ = B (n + 1 + m + 5) := by ring_nf

/-- The indices of the paths `s (10)^k`. -/
def idx (s : ℕ) : ℕ → ℕ
  | 0 => s
  | k + 1 => 4 * idx s k + 2

theorem idx_ge (s : ℕ) (hs : 1 ≤ s) (k : ℕ) : 1 ≤ idx s k := by
  cases k with
  | zero => exact hs
  | succ k => simp only [idx]; omega

theorem T_idx (s : ℕ) (hs : 1 ≤ s) (k : ℕ) : T (idx s (k + 1)) =
    (2 * (T (idx s k)).1 + (T (idx s k)).2.2, (T (idx s k)).1 + (T (idx s k)).2.2,
      (T (idx s k)).2.1) := by
  have h1 := idx_ge s hs k
  simp only [idx]
  rw [T_step _ (by omega), if_pos (by omega)]
  have e1 : (4 * idx s k + 2) / 2 = 2 * idx s k + 1 := by omega
  rw [e1, T_step _ (by omega), if_neg (by omega)]
  have e2 : (2 * idx s k + 1) / 2 = idx s k := by omega
  rw [e2]
  ext <;> simp <;> ring

theorem idx_val (s e : ℕ) (hs : 1 ≤ s)
    (h0 : ((T s).1 : ℤ) = B (e + 5) ∧ ((T s).2.1 : ℤ) = B (e + 5) - B (e + 3) ∧
      ((T s).2.2 : ℤ) = B (e + 3) - B (e + 1)) (k : ℕ) :
    ((T (idx s k)).1 : ℤ) = B (2 * k + e + 5) ∧
      ((T (idx s k)).2.1 : ℤ) = B (2 * k + e + 5) - B (2 * k + e + 3) ∧
      ((T (idx s k)).2.2 : ℤ) = B (2 * k + e + 3) - B (2 * k + e + 1) := by
  induction k with
  | zero =>
    simp only [idx, mul_zero, zero_add]
    exact h0
  | succ k ih =>
    rw [T_idx s hs k, show 2 * (k + 1) + e = 2 * k + e + 2 by ring]
    have r := B_rec7 (2 * k + e)
    simp only [add_assoc, Nat.reduceAdd] at ih r ⊢
    obtain ⟨a1, a2, a3⟩ := ih
    refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> linarith

theorem idx_lvl (s e : ℕ) (h1 : 2 ^ e ≤ s) (h2 : s ≤ 2 ^ (e + 1) - 1) (k : ℕ) :
    2 ^ (2 * k + e) ≤ idx s k ∧ idx s k ≤ 2 ^ (2 * k + e + 1) - 1 := by
  induction k with
  | zero => simpa using ⟨h1, h2⟩
  | succ k ih =>
    obtain ⟨a1, a2⟩ := ih
    have p1 : 2 ^ (2 * (k + 1) + e) = 4 * 2 ^ (2 * k + e) := by ring
    have p2 : 2 ^ (2 * (k + 1) + e + 1) = 4 * 2 ^ (2 * k + e + 1) := by ring
    have p3 : 1 ≤ 2 ^ (2 * k + e + 1) := Nat.one_le_two_pow
    simp only [idx]
    omega

theorem attained (n : ℕ) : ∃ l, 2 ^ n ≤ l ∧ l ≤ 2 ^ (n + 1) - 1 ∧ ((T l).1 : ℤ) = B (n + 5) := by
  obtain ⟨k, e, he, rfl⟩ : ∃ k e, e < 2 ∧ n = 2 * k + e := ⟨n / 2, n % 2, by omega, by omega⟩
  interval_cases e
  · have h0 : ((T 1).1 : ℤ) = B (5 + 0) ∧ ((T 1).2.1 : ℤ) = B (5 + 0) - B (3 + 0) ∧
        ((T 1).2.2 : ℤ) = B (3 + 0) - B (1 + 0) := by
      rw [T_one]; norm_num [B]
    obtain ⟨l1, l2⟩ := idx_lvl 1 0 (by norm_num) (by norm_num) k
    refine ⟨idx 1 k, l1, l2, ?_⟩
    exact (idx_val 1 0 (le_refl 1) h0 k).1
  · have hT2 : T 2 = (2, 1, 1) := by
      rw [T_step 2 (le_refl 2), if_pos (by norm_num)]
      norm_num [T_one]
    have h0 : ((T 2).1 : ℤ) = B (1 + 5) ∧ ((T 2).2.1 : ℤ) = B (1 + 5) - B (1 + 3) ∧
        ((T 2).2.2 : ℤ) = B (1 + 3) - B (1 + 1) := by
      rw [hT2]; norm_num [B]
    obtain ⟨l1, l2⟩ := idx_lvl 2 1 (by norm_num) (by norm_num) k
    refine ⟨idx 2 k, l1, l2, ?_⟩
    exact (idx_val 2 1 (by norm_num) h0 k).1

theorem a_eq (n : ℕ) : (a n : ℤ) = B (n + 5) := by
  obtain ⟨l, hl1, hl2, hT⟩ := attained n
  have hup : a n ≤ (T l).1 := by
    unfold a
    apply Finset.sup_le
    intro l' hl'
    rw [Finset.mem_Icc] at hl'
    obtain ⟨i1, i2⟩ := inv_level n l' hl'.1 hl'.2
    have e1 := i2 0 0 (by norm_num)
    have e3 := i2 0 1 (by norm_num)
    simp only [psi, if_true, dot, one_mul, zero_mul, add_zero, zero_add,
      one_ne_zero, if_false] at e1 e3
    rw [← hT] at e1 e3
    have f1 : (T l').1 ≤ (T l).1 := by exact_mod_cast e1
    have f3 : (T l').2.2 ≤ (T l).1 := by exact_mod_cast e3
    simp only [max_le_iff]
    exact ⟨f1, by omega, f3⟩
  have hlo : (T l).1 ≤ a n := by
    unfold a
    exact le_trans (le_max_left _ _) (Finset.le_sup (f := fun l =>
      max (T l).1 (max (T l).2.1 (T l).2.2)) (Finset.mem_Icc.mpr ⟨hl1, hl2⟩))
  rw [← hT]
  exact_mod_cast le_antisymm hup hlo

end OMA.A271485Pf

open OMA.S_oeis_a271485 OMA.A271485Pf PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a271485.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    rw [a_eq, a_eq, a_eq, a_eq]
    rw [show k + 6 - 2 = k + 4 by omega, show k + 6 - 4 = k + 2 by omega,
      show k + 6 - 6 = k by omega]
    have := B_rec (k + 5)
    simp only [add_assoc, Nat.reduceAdd] at this ⊢
    linarith
  · have hfun : (fun n => (a n : ℤ)) = fun n => B (n + 5) := funext a_eq
    rw [hfun]
    rw [show ∀ A : PowerSeries ℤ, A * (1 - 2 * X ^ 2 - X ^ 4 + X ^ 6) =
      A - C 2 * (A * X ^ 2) - A * X ^ 4 + A * X ^ 6 by intro; simp; ring,
      show ((1 + X) * (1 + X - X ^ 2) * (1 + X ^ 2) : PowerSeries ℤ) =
        1 + X ^ 1 * C 2 + X ^ 2 + X ^ 3 - X ^ 5 by simp; ring]
    ext n
    simp only [map_sub, map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_mk, coeff_one,
      coeff_X_pow]
    rcases n with _ | _ | _ | _ | _ | _ | n
    · norm_num [B]
    · norm_num [B]
    · norm_num [B]
    · norm_num [B]
    · norm_num [B]
    · norm_num [B]
    · have h1 : ¬ (n + 6 = 0) := by omega
      have := B_rec (n + 5)
      simp only [add_assoc, Nat.reduceAdd] at this
      simp only [show 2 ≤ n + 6 by omega, show 4 ≤ n + 6 by omega, show 6 ≤ n + 6 by omega,
        if_true, show n + 6 - 2 = n + 4 by omega, show n + 6 - 4 = n + 2 by omega,
        show n + 6 - 6 = n by omega, show ¬ (n + 6 = 1) by omega, show ¬ (n + 6 = 2) by omega,
        show ¬ (n + 6 = 3) by omega, show ¬ (n + 6 = 5) by omega, h1, if_false]
      simp only [add_assoc, Nat.reduceAdd]
      linarith
