import Mathlib

/-!
# Steele's sequence comparison statistic: the mean, and a limit used for its growth

Source: https://arxiv.org/abs/1803.04052, Theorem 2.1 (first assertion) and Lemma 5.1 (second
assertion) (Ümit Işlak and Alperen Y. Özdemir, "On an Alternative Sequence Comparison Statistic
of Steele")

Let X_1, ..., X_n and Y_1, ..., Y_n be independent words whose letters are independent and uniform
over an alphabet of size a. For k in {1, ..., n} Steele's statistic T_{n,k} counts the pairs of
index tuples i_1 < ... < i_k and j_1 < ... < j_k in {1, ..., n} with X_{i_l} = Y_{j_l} for every l.

* Theorem 2.1, expectation formula: E[T_{n,k}] = C(n,k)^2 / a^k.
* Lemma 5.1, final sentence: for a constant a > 0 and α in (1,2), the quantity
  (1 + 1/sqrt(a n^α))^(2n/(1 + sqrt(a n^α))) is asymptotic to 1 as n → ∞, that is, it tends to 1.

Modelling notes. The alphabet is `Fin a` and a word is a function `Fin n → Fin a`; an increasing
index tuple is a strictly monotone function `Fin k → Fin n`. Since the pair (X, Y) is uniform over
the a^(2n) pairs of words, the expectation formula is stated without probability as the equivalent
counting identity: the sum of T_{n,k}(X, Y) over all pairs of words equals C(n,k)^2 * a^(2n-k)
(divide by a^(2n) to recover the mean). In the second part the powers are real powers
(`Real.rpow`), n ranges over the natural numbers, and asymptotic to 1 is stated as convergence to 1.

Only these two assertions are formalized: the asymptotic form of the mean and the second moment
bounds of Theorem 2.1, and the first assertion of Lemma 5.1 (for α in (2/3,2)), are not stated
here. The paper's results on the variance and the central limit theorem, and the open questions
it mentions, are not what is stated.
-/

namespace OMA.S_arxiv_1803_04052

/-- Steele's statistic `T_{n,k}` of two words `X`, `Y` of length `n` over the alphabet `Fin a`:
the number of pairs of increasing index tuples `i_1 < ... < i_k`, `j_1 < ... < j_k` with
`X_{i_l} = Y_{j_l}` for all `l`. -/
def steeleT {a n : ℕ} (k : ℕ) (X Y : Fin n → Fin a) : ℕ :=
  (Finset.univ.filter (fun p : (Fin k → Fin n) × (Fin k → Fin n) =>
    StrictMono p.1 ∧ StrictMono p.2 ∧ ∀ l, X (p.1 l) = Y (p.2 l))).card

theorem main :
    (∀ a n k : ℕ, 1 ≤ a → 1 ≤ k → k ≤ n →
      ∑ X : Fin n → Fin a, ∑ Y : Fin n → Fin a, steeleT k X Y =
        n.choose k ^ 2 * a ^ (2 * n - k)) ∧
    (∀ a α : ℝ, 0 < a → 1 < α → α < 2 →
      Filter.Tendsto
        (fun n : ℕ => (1 + 1 / Real.sqrt (a * (n : ℝ) ^ α)) ^
          (2 * (n : ℝ) / (1 + Real.sqrt (a * (n : ℝ) ^ α))))
        Filter.atTop (nhds 1)) := by
  sorry

end OMA.S_arxiv_1803_04052
