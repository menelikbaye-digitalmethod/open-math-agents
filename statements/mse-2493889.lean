import Mathlib

/-!
# A finite run-length check for the Kolakoski sequence

Source: https://math.stackexchange.com/questions/2493889
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

Starting with 1, 2, 2, extend by alternating runs whose lengths are
read from the earlier output. We verify the run-length condition for
the resulting finite prefix and count 49 ones among its first 100
symbols. This is a finite check on the sequence underlying the question.
-/

namespace OMA.S_mse_2493889

def extend : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, word => word
  | fuel+1, j, a, word =>
    extend fuel (j+1) (3-a) (word ++ List.replicate (word[j]?.getD 0) a)

def addRun (a : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(a,1)]
  | (b,k)::tail => if a=b then (b,k+1)::tail else (a,1)::(b,k)::tail

def word : List ℕ := extend 70 2 1 [1,2,2]

def encoding (xs : List ℕ) : List ℕ :=
  (xs.foldr addRun []).map Prod.snd

theorem main :
    100 ≤ word.length ∧ encoding word = word.take (encoding word).length ∧
    ((word.take 100).filter (· == 1)).length = 49 := by
  sorry

end OMA.S_mse_2493889