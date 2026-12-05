import Mathlib

namespace OMA.S_arxiv_2610_14893

theorem main :
    ∀ (a b : ℂ) (n : ℕ),
      (a + b) ^ n =
        (Finset.range (n + 1)).sum
          (fun k => (Nat.choose n k : ℂ) * a ^ k * b ^ (n - k)) := by sorry

end OMA.S_arxiv_2610_14893
