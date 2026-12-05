import Mathlib

/-!
# Linkage shapes with six joints

Source: https://mathoverflow.net/questions/365035
Credit: @t1c1

A linkage shape with n joints is a closed chain of n struts in the plane: no strut has length
zero, no joint is straightened, and two struts meet only at a joint they share. Two shapes are
equivalent when one can be moved continuously into the other while obeying these rules (angles,
lengths, translations and rotations may change; reflection is not allowed). The asker believes
there are exactly 8 equivalence classes with 6 struts; `main` states that belief.
Conventions: a shape is `p : Fin n → ℝ × ℝ`, joint `i` joined to joint `i + 1` (indices mod n);
straightened means strictly between its two neighbours (`Sbtw`); a motion is a continuous map
from `ℝ` whose values on `[0, 1]` are shapes; the end may be any renumbering of the target by a
rotation or reversal of the cycle, so shapes are unlabeled.
-/

namespace OMA.S_mo_365035

/-- The strut from joint `i` to joint `i + 1`. -/
def strut {n : ℕ} [NeZero n] (p : Fin n → ℝ × ℝ) (i : Fin n) : Set (ℝ × ℝ) :=
  segment ℝ (p i) (p (i + 1))

/-- Rules (1)-(4): joint `i` is joined to joint `i + 1` (indices mod `n`), no strut has length
zero, no joint is straightened (joint `i + 1` is not strictly between its neighbours), and two
different struts meet only at a joint that belongs to both. -/
def IsLinkage {n : ℕ} [NeZero n] (p : Fin n → ℝ × ℝ) : Prop :=
  (∀ i, p i ≠ p (i + 1)) ∧
  (∀ i, ¬ Sbtw ℝ (p i) (p (i + 1)) (p (i + 2))) ∧
  (∀ i j, i ≠ j → ∀ x ∈ strut p i ∩ strut p j,
    ∃ k, x = p k ∧ (k = i ∨ k = i + 1) ∧ (k = j ∨ k = j + 1))

/-- The same shape with its joints renumbered: start at joint `k` and go forward, or backward
when `r` is true. -/
def relabel {n : ℕ} (q : Fin n → ℝ × ℝ) (k : Fin n) (r : Bool) : Fin n → ℝ × ℝ :=
  fun i => q (if r then k - i else k + i)

/-- `p` can be moved continuously onto `q` (up to renumbering the joints of `q`), staying a
linkage shape at every time of the motion. -/
def LinkEquiv {n : ℕ} [NeZero n] (p q : Fin n → ℝ × ℝ) : Prop :=
  ∃ (k : Fin n) (r : Bool) (m : ℝ → Fin n → ℝ × ℝ), Continuous m ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, IsLinkage (m t)) ∧ m 0 = p ∧ m 1 = relabel q k r

theorem main : ∃ L : Fin 8 → Fin 6 → ℝ × ℝ, (∀ i, IsLinkage (L i)) ∧
    (∀ q : Fin 6 → ℝ × ℝ, IsLinkage q → ∃ i, LinkEquiv q (L i)) ∧
    (∀ i j, LinkEquiv (L i) (L j) → i = j) := by
  sorry

end OMA.S_mo_365035
