import Mathlib

/-!
# First strict contraction of the one-dimensional parallel Schwarz method

Source: https://arxiv.org/abs/1912.10971
Ciaramella, Hassan and Stamm, Theorem 1.1(a) and the boundary propagation in Lemma 2.

For the equal-length overlapping decomposition, the infinity norm of every
power of the iteration matrix is attained on the all-ones vector and is at
most one. The first power with norm strictly less than one is the ceiling
of half the number of subdomains.

Formalization notes:
* There are `n + 2` subdomains, indexed from zero. The first and last have
  the end blocks from the source, so at least two subdomains are used.
  The Boolean index selects the first or second trace in each block.
* The overlap fraction `r = δ / ℓ` is strictly between zero and one.
  `advance` is multiplication by the block iteration matrix displayed
  before Theorem 1.1.
* `power` iterates the trace operator from an arbitrary vector. The norm
  is the sup norm on the finite product of copies of the real numbers.
  The induced norm is characterized by its greatest value on the closed
  unit ball, with `ones` attaining it.
* Integer division `(n + 3) / 2` is the ceiling of half of `n + 2`.
-/

namespace OMA.S_arxiv_1912_10971

noncomputable section

abbrev Trace (n : ℕ) := Fin (n + 2) × Bool → ℝ

def previous {n : ℕ} (i : Fin (n + 2)) : Fin (n + 2) :=
  ⟨i.val - 1, by omega⟩

def advance {n : ℕ} (r : ℝ) (v : Trace n) : Trace n := fun (i, second) =>
  if i.val = 0 then
    if second then (1 - r) * v (⟨1, by omega⟩, false) else 0
  else if h : i.val + 1 < n + 2 then
    if second then r * v (previous i, true) + (1 - r) * v (⟨i.val + 1, h⟩, false)
    else (1 - r) * v (previous i, true) + r * v (⟨i.val + 1, h⟩, false)
  else
    if second then 0 else (1 - r) * v (previous i, true)

def power {n : ℕ} (r : ℝ) (v : Trace n) : ℕ → Trace n
  | 0 => v
  | k + 1 => advance r (power r v k)

def ones (n : ℕ) : Trace n := fun _ => 1

theorem main :
    ∀ (n : ℕ) (r : ℝ), 0 < r → r < 1 → ∀ k : ℕ,
      let s := ‖power r (ones n) k‖
      IsGreatest {a : ℝ | ∃ v : Trace n, ‖v‖ ≤ 1 ∧ a = ‖power r v k‖} s ∧
      s ≤ 1 ∧ (s < 1 ↔ (n + 3) / 2 ≤ k) := by
  sorry

end

end OMA.S_arxiv_1912_10971
