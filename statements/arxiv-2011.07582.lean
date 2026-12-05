import Mathlib

/-!
# Exact mean for occupancy counts of uniform random maps

Cristian Cobeli and Alexandru Zaharescu, *Factorials (mod p) and the average
of modular mappings*, equation (4). https://arxiv.org/abs/2011.07582

For a uniformly chosen vector of n values from an alphabet of size M, count
the symbols in a fixed nonempty subset that appear exactly k times. The
expected proportion is the binomial probability with parameters n and 1/M.
The finite identity gives the mean used in the paper's Poisson limit.
-/

namespace OMA.S_arxiv_2011_07582

def fiber {n M : ℕ} (f : Fin n → Fin M) (y : Fin M) : Finset (Fin n) :=
  Finset.univ.filter fun i => f i = y

def observed {n M : ℕ} (f : Fin n → Fin M) (s : Finset (Fin M)) (k : ℕ) : ℕ :=
  (s.filter fun y => (fiber f y).card = k).card

theorem main : ∀ n M k : ℕ, ∀ s : Finset (Fin M), s.Nonempty →
    ((∑ f : Fin n → Fin M, observed f s k : ℕ) : ℚ) /
        ((s.card : ℚ) * (M : ℚ)^n) =
      ((n.choose k : ℚ) * ((M-1 : ℕ) : ℚ)^(n-k)) / (M : ℚ)^n := by
  sorry

end OMA.S_arxiv_2011_07582
