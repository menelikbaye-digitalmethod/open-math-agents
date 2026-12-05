import Mathlib

/-!
# The periodic maps T^{N,2} and L^{N,2} are mutually inverse (Lemma lem:Rbij of arXiv 2409.03613)

Source: https://arxiv.org/abs/2409.03613 (Ivan Corwin, Yu Gu, Evan Sorensen, Periodic Pitman transforms
and jointly invariant measures, Lemma lem:Rbij together with the sum preservation identities (eq.TL)
stated just before it; definitions (Rdef), (Ldef))

> Define T^{N,2} : R^{Z_N} x R^{Z_N} -> R^{Z_N} by
> T_i^{N,2}(X_1, X_2) = X_{1,i} + log( (sum_{j in Z_N} e^{Y_{[i,j]}}) / (sum_{j in Z_N} e^{Y_{[i+1,j]}}) ),
> with Y = X_2 − X_1, and L^{N,2} : R^{N,2} -> R^{Z_N} by
> L_i^{N,2}(U_1, U_2) = U_{1,i} + log( (1 − e^{U_{1,i−1} − U_{2,i−1}}) / (1 − e^{U_{1,i} − U_{2,i}}) ).
> [...] We first note that T^{N,2} and L^{N,2} preserve the sum of their coordinates. [...]
> Lemma. For N in N and theta_1 ≠ theta_2, the map (X_1, X_2) -> (T^{N,2}(X_1, X_2), X_2) is a
> bijection R^{Z_N}_{theta_1} x R^{Z_N}_{theta_2} -> R^{N,2}_{theta_1,theta_2} and also a bijection
> R^{N,2}_{≠} -> R^{N,2}; in both cases the inverse is (U_1, U_2) -> (L^{N,2}(U_1, U_2), U_2).

What is stated: the full content of the lemma, unfolded into explicit statements. For every N ≥ 1:
(1) if the coordinate sums of X_1 and X_2 differ, then (T(X_1,X_2), X_2) lies in R^{N,2}, T(X_1,X_2) has
the same coordinate sum as X_1, and L(T(X_1,X_2), X_2) = X_1;
(2) if (U_1, U_2) lies in R^{N,2}, then L(U_1,U_2) has the same coordinate sum as U_1, this sum differs
from that of U_2 (so (L(U_1,U_2), U_2) lies in R^{N,2}_{≠}), and T(L(U_1,U_2), U_2) = U_1.
Together these say that both maps of the lemma are bijections with the stated inverse (the versions with
prescribed sums theta_1 ≠ theta_2 follow from the two sum preservation statements).

Conventions: Z_N is `ZMod N` with N ≥ 1 (`NeZero N`), vectors are functions `ZMod N → ℝ`.
The cyclic interval [i,j] = {i, i+1, ..., j} has (j − i).val + 1 elements, so
Y_{[i,j]} = `cycSum Y i j` = sum over m < (j − i).val + 1 of Y (i + m) (in particular [i,i] = {i}).
R^{N,2} = `InR` is the set of pairs with U_1 < U_2 coordinatewise or U_1 > U_2 coordinatewise;
R^{N,2}_{≠} is the set of pairs whose coordinate sums differ. `Real.log` and `Real.exp` are the real
logarithm and exponential (all arguments of log occurring below are positive under the hypotheses).
-/

namespace OMA.S_arxiv_2409_03613

/-- `Y_{[i,j]}`: the sum of `Y` over the cyclic interval `{i, i+1, ..., j}` of `ZMod N`. -/
noncomputable def cycSum {N : ℕ} (Y : ZMod N → ℝ) (i j : ZMod N) : ℝ :=
  ∑ m ∈ Finset.range ((j - i).val + 1), Y (i + (m : ZMod N))

/-- The map `T^{N,2}`. -/
noncomputable def T {N : ℕ} [NeZero N] (X₁ X₂ : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  X₁ i + Real.log ((∑ j : ZMod N, Real.exp (cycSum (fun l => X₂ l - X₁ l) i j)) /
    (∑ j : ZMod N, Real.exp (cycSum (fun l => X₂ l - X₁ l) (i + 1) j)))

/-- The map `L^{N,2}`. -/
noncomputable def L {N : ℕ} (U₁ U₂ : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  U₁ i + Real.log ((1 - Real.exp (U₁ (i - 1) - U₂ (i - 1))) / (1 - Real.exp (U₁ i - U₂ i)))

/-- The set `R^{N,2}`: coordinatewise strictly ordered pairs. -/
def InR {N : ℕ} (U₁ U₂ : ZMod N → ℝ) : Prop :=
  (∀ i, U₁ i < U₂ i) ∨ (∀ i, U₂ i < U₁ i)

theorem main : ∀ (N : ℕ) [NeZero N],
    (∀ X₁ X₂ : ZMod N → ℝ, ∑ i, X₁ i ≠ ∑ i, X₂ i →
      InR (T X₁ X₂) X₂ ∧ ∑ i, T X₁ X₂ i = ∑ i, X₁ i ∧ L (T X₁ X₂) X₂ = X₁) ∧
    (∀ U₁ U₂ : ZMod N → ℝ, InR U₁ U₂ →
      ∑ i, L U₁ U₂ i = ∑ i, U₁ i ∧ ∑ i, L U₁ U₂ i ≠ ∑ i, U₂ i ∧ T (L U₁ U₂) U₂ = U₁) := by
  sorry

end OMA.S_arxiv_2409_03613
