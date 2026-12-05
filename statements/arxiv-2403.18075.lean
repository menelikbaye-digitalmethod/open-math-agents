import Mathlib

/-!
# Zhao's finite and symmetric Euler sum conjecture

Source: https://arxiv.org/html/2403.18075
Credit: @romechenko

Conjecture 1.1 in the stuffle normalization. The regularized value is the
constant coefficient of the asymptotic polynomial in log(N) + γ.
In the product of residue fields modulo the direct sum, an integer
combination vanishes exactly when its reductions vanish for all sufficiently
large primes. Clearing denominators reduces the rational kernel comparison
to these integer combinations. The span equality expresses surjectivity
onto the space of ordinary Euler sums modulo the lower-weight products.
-/

namespace OMA.S_arxiv_2403_18075

open Filter
open scoped BigOperators Topology

abbrev SignedIndex := ℕ+ × Bool
abbrev EulerWord := List SignedIndex

def weight (s : EulerWord) : ℕ := (s.map fun a => (a.1 : ℕ)).sum

def admissible : EulerWord → Prop
  | [] => True
  | a :: _ => (a.1 : ℕ) ≠ 1 ∨ a.2 = true

def sign (R : Type) [One R] [Neg R] (a : SignedIndex) : R :=
  if a.2 then -1 else 1

/-- The sum over decreasing positive indices strictly below the cutoff. -/
def truncated (R : Type) [Field R] : EulerWord → ℕ → R
  | [], _ => 1
  | a :: s, N =>
    ∑ n ∈ Finset.Ico 1 N,
      ((sign R a) ^ n / (n : R) ^ (a.1 : ℕ)) * truncated R s n

noncomputable def stuffle (s : EulerWord) : ℝ :=
  sSup {c : ℝ | ∃ P : Polynomial ℝ, c = P.coeff 0 ∧
    Tendsto (fun N : ℕ => truncated ℝ s N -
      P.eval (Real.log (N : ℝ) + Real.eulerMascheroniConstant)) atTop (𝓝 0)}

noncomputable def symmetric (s : EulerWord) : ℝ :=
  ∑ i ∈ Finset.range (s.length + 1),
    let initial := s.take i
    ((-1 : ℝ) ^ weight initial * (initial.map (sign ℝ)).prod) *
      stuffle initial.reverse * stuffle (s.drop i)

noncomputable def ordinarySpan (w : ℤ) (factor : ℝ) : Submodule ℚ ℝ :=
  Submodule.span ℚ {v | ∃ s : EulerWord, (weight s : ℤ) = w ∧
    admissible s ∧ v = factor * stuffle s}

noncomputable def symmetricSpan (w : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ {v | ∃ s : EulerWord, weight s = w ∧ v = symmetric s}

noncomputable def reduceCombination (p : ℕ) (hp : p.Prime) (c : EulerWord →₀ ℤ) :
    ZMod p := by
  letI : Fact p.Prime := ⟨hp⟩
  exact c.sum fun s a => (a : ZMod p) * truncated (ZMod p) s p

theorem main :
    ∀ (w : ℕ), 0 < w →
      let products := ordinarySpan ((w : ℤ) - 2) (Real.pi ^ 2 / 6)
      ordinarySpan w 1 = symmetricSpan w ⊔ products ∧
      ∀ c : EulerWord →₀ ℤ, (∀ s ∈ c.support, weight s = w) →
        ((∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, reduceCombination p hp c = 0) ↔
          (c.sum fun s a => (a : ℝ) * symmetric s) ∈ products) := by
  sorry

end OMA.S_arxiv_2403_18075
