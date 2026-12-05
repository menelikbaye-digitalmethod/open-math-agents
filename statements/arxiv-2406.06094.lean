import Mathlib

/-!
# Minimal uniform dual families from Smith normal form

Pierre L. L. Morain, *Elliptic units above fields with exactly one
complex place*, Lemma 12.
https://arxiv.org/abs/2406.06094

In the lattice basis of the paper, A is the square block of the
evaluation matrix and t is its largest Smith invariant. Every uniform
dual scale is divisible by t. For each prime, some column of the
minimal dual matrix remains nondivisible modulo that prime after
any shift along the omitted basis direction γ.
-/

namespace OMA.S_arxiv_2406_06094

open Matrix

def dualColumn {ι : Type} (B : Matrix ι ι ℤ) (j : ι) : Option ι → ℤ
  | none => 0
  | some i => B i j

def omittedDirection {ι : Type} : Option ι → ℤ
  | none => 1
  | some _ => 0

theorem main : ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℤ) (U V : (Matrix ι ι ℤ)ˣ) (d : ι → ℤ) (last : ι),
    (∀ i, 0 < d i) → (∀ i, d i ∣ d last) →
    U.val * A * V.val = diagonal d →
    A * B = d last • (1 : Matrix ι ι ℤ) →
    (∀ (B' : Matrix ι ι ℤ) (n : ℤ), A * B' = n • (1 : Matrix ι ι ℤ) → d last ∣ n) ∧
    (∀ p : ℕ, p.Prime → ∃ j : ι, ∀ k : ℤ, ¬ ∃ v : Option ι → ℤ,
      dualColumn B j - k • omittedDirection = (p : ℤ) • v) := by
  sorry

end OMA.S_arxiv_2406_06094
