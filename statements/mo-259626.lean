import Mathlib

/-!
# Local value distributions of integer polynomials
Source: https://mathoverflow.net/questions/259626
Credit: @RGerhardt-Pressmind.

The question asks for results at different scales. We state a uniform
quantitative local distribution for arbitrary integer polynomials on integer
points of Euclidean balls. We also state the failure of short-interval
coverage for the absolutely irreducible polynomial 1+x²+y².
-/
namespace OMA.S_mo_259626

noncomputable def ball (k R : ℕ) : Finset (Fin k → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin k => Finset.Icc (-(R : ℤ)) R).filter
    (fun v => ∑ i, (v i)^2 ≤ (R : ℤ)^2)

noncomputable def LocalBound : Prop := by
  classical
  exact ∀ (k R q : ℕ), 0 < k → 0 < q →
  ∀ (P : MvPolynomial (Fin k) ℤ) (S : Finset (Fin q)),
    let good (u : Fin k → ℤ) := ∃ i ∈ S, MvPolynomial.eval u P % (q : ℤ) = i.val
    let ν := (Finset.univ.filter (fun v : Fin k → Fin q =>
      ∃ i ∈ S, MvPolynomial.eval (fun j => (v j : ℤ)) P % (q : ℤ) = i.val)).card
    let T := ball k R
    |(q : ℤ)^k * (T.filter good).card - (ν : ℤ)*T.card| ≤
      (q : ℤ)^k * min ν (q^k-ν) * k * (q-1) * (2*(R : ℤ)+1)^(k-1)

def ValueGaps : Prop := ∀ L B : ℕ, ∃ N : ℕ, B ≤ N ∧
  ∀ i : Fin L, ∀ x y : ℤ, (N : ℤ) + i.val + 1 ≠ 1 + x^2 + y^2

theorem main : LocalBound ∧ ValueGaps := by
  sorry

end OMA.S_mo_259626
