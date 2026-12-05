import Mathlib

/-!
# A344321 — Linear intervals in type D Cambrian lattices

Source: https://oeis.org/A344321
See also Chenevière, thesis, Conjecture 7.3.7 (7.2), with t = 1.
Credit: @romechenko

Following Reading (https://arxiv.org/abs/math/0512339), use the right
weak order on the sortable elements for each Coxeter word. Singleton
intervals count as linear. The rank starts at two, as in the formula
for type D in the entry.
-/

namespace OMA.S_oeis_a344321

/-- Use a fork with leaves 0 and 1 meeting at 2, followed by a chain. -/
def typeD (d : ℕ) : CoxeterMatrix (Fin d) where
  M := Matrix.of fun i j =>
    if i = j then 1 else
      if (min i.val j.val = 0 ∧ max i.val j.val = 2) ∨
          (1 ≤ min i.val j.val ∧ min i.val j.val + 1 = max i.val j.val)
      then 3 else 2
  isSymm := by
    unfold Matrix.IsSymm
    ext i j
    by_cases h : i = j
    · subst j
      rfl
    · simp only [Matrix.transpose_apply, Matrix.of_apply, if_neg h, if_neg (Ne.symm h),
        min_comm j.val i.val, max_comm j.val i.val]
  diagonal i := by simp
  off_diagonal i j hij := by
    simp only [Matrix.of_apply, if_neg hij]
    split <;> decide

abbrev W (d : ℕ) := (typeD d).Group

abbrev coxeter (d : ℕ) := (typeD d).toCoxeterSystem

/-- The letters selected at positions in the infinite repetition of the Coxeter word. -/
def subword {n : ℕ} (c : Equiv.Perm (Fin (n + 2))) (p : List ℕ) : List (Fin (n + 2)) :=
  p.map fun i => c ⟨i % (n + 2), Nat.mod_lt _ (by omega)⟩

def ReducedPositions {n : ℕ} (c : Equiv.Perm (Fin (n + 2)))
    (w : W (n + 2)) (p : List ℕ) : Prop :=
  p.Pairwise (· < ·) ∧ (coxeter (n + 2)).wordProd (subword c p) = w ∧
    (coxeter (n + 2)).IsReduced (subword c p)

def Sortable {n : ℕ} (c : Equiv.Perm (Fin (n + 2))) (w : W (n + 2)) : Prop :=
  ∃ p : List ℕ, ReducedPositions c w p ∧
    (∀ q, ReducedPositions c w q → ¬ List.Lex (· < ·) q p) ∧
    ∀ k r : ℕ, (∃ i ∈ p, i / (n + 2) = k + 1 ∧ i % (n + 2) = r) →
      ∃ i ∈ p, i / (n + 2) = k ∧ i % (n + 2) = r

def WeakLE {d : ℕ} (a b : W d) : Prop :=
  (coxeter d).length a + (coxeter d).length (a⁻¹ * b) = (coxeter d).length b

def InInterval {n : ℕ} (c : Equiv.Perm (Fin (n + 2)))
    (a b w : W (n + 2)) : Prop :=
  Sortable c w ∧ WeakLE a w ∧ WeakLE w b

def LinearInterval {n : ℕ} (c : Equiv.Perm (Fin (n + 2))) (a b : W (n + 2)) : Prop :=
  Sortable c a ∧ Sortable c b ∧ WeakLE a b ∧
    ∀ w z, InInterval c a b w → InInterval c a b z → WeakLE w z ∨ WeakLE z w

noncomputable def intervalCount {n : ℕ} (c : Equiv.Perm (Fin (n + 2))) : ℕ :=
  Nat.card {p : W (n + 2) × W (n + 2) // LinearInterval c p.1 p.2}

/-- The half-integer binomial prefactor in A344321 is one half times
the central binomial coefficient with lower index d - 2. -/
def conjecturedCount (d : ℕ) : ℚ :=
  let x : ℚ := d
  (Nat.choose (2 * (d - 2)) (d - 2) : ℚ) *
    (36 * x ^ 4 - 78 * x ^ 3 + 54 * x ^ 2 - 48 * x + 24) /
      (2 * (x + 1) * x * (x - 1))

theorem main :
    ∀ (n : ℕ) (c : Equiv.Perm (Fin (n + 2))),
      (intervalCount c : ℚ) = conjecturedCount (n + 2) := by
  sorry

end OMA.S_oeis_a344321
