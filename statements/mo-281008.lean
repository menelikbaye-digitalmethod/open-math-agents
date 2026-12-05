import Mathlib
/-!
Unrestricted multiplicative Chernoff inequality for sampling without replacement.
Source: https://mathoverflow.net/questions/281008
Credit: @jaredwilder

READING CHOICES:
- The population is any m weights in [0,1], and 0<n<=m.
- Sampling is uniform over all n-element subsets, not independent draws.
- sampleTail is exactly the favorable-set count divided by choose(m,n).
- sampleMean is (n/m) times the sum of weights, i.e. the exact expectation.
- An absolute c>0 must work for every epsilon>0; the question does not
  state a bounded range such as epsilon<=1.
- The unrestricted claim is false: one draw from m weights with exactly
  one unit weight and epsilon=m-1 has tail 1/m, not exp(-Omega(m)).
- This counterexample does not refute a restricted epsilon<=1 Chernoff bound.
-/
namespace OMA.S_mo_281008
noncomputable def sampleMean (m n : ℕ) (x : Fin m → ℝ) : ℝ :=
  (n:ℝ) / (m:ℝ) * (∑ i, x i)

noncomputable def sampleTail (m n : ℕ) (x : Fin m → ℝ) (ε : ℝ) : ℝ :=
  (((Finset.univ : Finset (Fin m)).powersetCard n).filter
    (fun S => (1+ε) * sampleMean m n x ≤ S.sum x)).card /
       ((m.choose n) : ℝ)

theorem main : ∃ c : ℝ, 0 < c ∧ ∀ (m n : ℕ) (x : Fin m → ℝ),
  0 < n → n ≤ m → (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
  ∀ ε : ℝ, 0 < ε → sampleTail m n x ε ≤ Real.exp (-c * ε^2 * sampleMean m n x) := by
  sorry
end OMA.S_mo_281008
