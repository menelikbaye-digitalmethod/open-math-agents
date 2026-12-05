import Mathlib

/-!
# Primary pseudoperfect numbers divisible by 6

Source: https://arxiv.org/abs/1812.06566 (Jonathan Sondow and others, "Primary Pseudoperfect
Numbers, Arithmetic Progressions, and the Erdős-Moser Equation"), the first result of the
abstract.

A primary pseudoperfect number (PPN) is an integer K > 1 such that the reciprocals of K and of
its prime factors sum to 1:

  1/K + ∑_{p ∣ K, p prime} 1/p = 1.

The known PPNs are 2, 6, 42, 1806, 47058, 2214502422, 52495396602, … . The abstract states:
"Here we show K ≡ 6 (mod 6²) if 6 ∣ K." This file states exactly that congruence. The
conjectured 7-term arithmetic progression of residues modulo 6²·8 and the conditional bound for
the Erdős–Moser equation are not part of this statement.
-/

namespace OMA.S_arxiv_1812_06566

/-- `K` is a primary pseudoperfect number: `K > 1` and `1/K + ∑_{p ∣ K prime} 1/p = 1`. -/
def IsPrimaryPseudoperfect (K : ℕ) : Prop :=
  1 < K ∧ (1 : ℚ) / K + ∑ p ∈ K.primeFactors, (1 : ℚ) / p = 1

theorem main : ∀ K : ℕ, IsPrimaryPseudoperfect K → 6 ∣ K → K ≡ 6 [MOD 36] := by
  sorry

end OMA.S_arxiv_1812_06566
