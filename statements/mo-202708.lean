import Mathlib

/-!
# Asymptotic Behavior of a q-Series Sequence

Source: https://mathoverflow.net/questions/202708
Problem on MathOverflow (CC BY-SA 4.0).

For `n ≥ 1` and `q ∈ (0, 1)`, define
$$f_n(q) = \sum_{i_1, \dots, i_n = 1}^{\infty}
  \frac{q^{i_1 + \dots + i_n}}{(1 - q^{i_1 + i_2})(1 - q^{i_2 + i_3}) \cdots (1 - q^{i_n + i_1})}.$$

Recognizing `f_n(q) = Tr(K_q^n)` for the positive Hilbert-Schmidt Hankel operator
`(K_q)_{i,j} = q^{(i + j + 2)/2} / (1 - q^{i + j + 2})` on `ℓ²(ℕ)`, we formalize
the sharp exponential asymptotic behavior of `f_n(q)` as `n → ∞`:
for every `q ∈ (0, 1)`, the series defining `f_n(q)` converges for all `n ≥ 1`, and
there exist `λ₁ > q / (1 - q)`, `0 ≤ λ₂ < λ₁`, and `C ≥ 0` such that
`λ₁^n ≤ f_n(q) ≤ λ₁^n + C λ₂^(n - 2)` for all `n ≥ 2`, hence
`f_n(q) / λ₁^n → 1` and `f_n(q)^(1/n) → λ₁` as `n → ∞`.
-/

namespace OMA.S_mo_202708

/-- Cyclic successor on `Fin n`, sending `k` to `(k + 1) mod n`. -/
def cycSucc {n : ℕ} (k : Fin n) : Fin n :=
  ⟨(k.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt)⟩

/-- The `(i_0 + 1, ..., i_{n-1} + 1)` summand of `f_n(q)`. -/
noncomputable def seqTerm (n : ℕ) (q : ℝ) (i : Fin n → ℕ) : ℝ :=
  q ^ (∑ k : Fin n, (i k + 1)) /
    ∏ k : Fin n, (1 - q ^ ((i k + 1) + (i (cycSucc k) + 1)))

/-- The sequence of functions `f_n(q)` from MathOverflow 202708. -/
noncomputable def seqFun (n : ℕ) (q : ℝ) : ℝ :=
  ∑' i : Fin n → ℕ, seqTerm n q i

theorem main :
    ∀ q : ℝ, 0 < q → q < 1 →
      (∀ n : ℕ, 1 ≤ n → Summable (seqTerm n q)) ∧
      ∃ (lam₁ lam₂ C : ℝ),
        q / (1 - q) < lam₁ ∧
        0 ≤ lam₂ ∧ lam₂ < lam₁ ∧ 0 ≤ C ∧
        (∀ n : ℕ, 2 ≤ n →
          lam₁ ^ n ≤ seqFun n q ∧ seqFun n q ≤ lam₁ ^ n + C * lam₂ ^ (n - 2)) ∧
        Filter.Tendsto (fun n : ℕ => seqFun n q / lam₁ ^ n) Filter.atTop (nhds 1) ∧
        Filter.Tendsto (fun n : ℕ => (seqFun n q) ^ ((1 : ℝ) / n)) Filter.atTop (nhds lam₁) := by
  sorry

end OMA.S_mo_202708
