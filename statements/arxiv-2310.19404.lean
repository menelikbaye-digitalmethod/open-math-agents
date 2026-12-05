import Mathlib

/-!
# Linear independence of homogeneous sine and cosine monomials

Gavin Ball, Jesse Madnick, and Uwe Semmelmann, *The Morse index of quartic minimal
hypersurfaces*, Lemma 3.5.
https://arxiv.org/abs/2310.19404

At each nonnegative degree k the paper separates the functions by even and odd
cosine exponent. A single index j from 0 through k lists the same family, with
cosine exponent k − j and sine exponent j.
-/

namespace OMA.S_arxiv_2310_19404

theorem main : ∀ k : ℕ,
    LinearIndependent ℝ (fun (j : Fin (k + 1)) (t : ℝ) =>
      Real.sin t ^ (j : ℕ) * Real.cos t ^ (k - (j : ℕ))) := by
  sorry

end OMA.S_arxiv_2310_19404
