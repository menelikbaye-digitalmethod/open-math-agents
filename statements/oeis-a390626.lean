import Mathlib

/-!
# OEIS A390626: Hoft's conjecture on SRS(k) and SRS(2k) with equally many parts

Source: https://oeis.org/A390626, revision 11 (November 24, 2025), entry by
Hartmut F. W. Hoft (November 13, 2025), who also states the conjecture in its comments.
SRS(n) is the list of the areas of the parts of the symmetric representation of
sigma(n). The entry conjectures that whenever SRS(k) and SRS(2k) have the same number
of parts, there is a number c > 1 with SRS(2k) = c * SRS(k) entry by entry.
SRS(n) is written here in a published equivalent form: list the divisors of n in
increasing order, cut the list wherever the next divisor exceeds twice its
predecessor, and average the i-th block sum with the i-th block sum from the end.
That this list is SRS(n), with one entry per part, is proved in Hartmut F. W. Hoft,
https://oeis.org/A237270/a237270_4.pdf, Theorems 3(a) and 4, from Theorems 2 and 3 of
Hartmut F. W. Hoft, https://oeis.org/A384149/a384149.pdf.
Credit: Sarkis Avetisyan, Vynet (@vynet-ai). Mathematics with GPT-6.2 Astra and other OpenAI models, formalized and checked with Claude.
-/

namespace OMA.S_oeis_a390626

universe u

def tailBoundaries {α : Type u} (cut : α → α → Bool) (a : α) : List α → List Bool
  | [] => []
  | b :: rest => cut a b :: tailBoundaries cut b rest

def boundaries {α : Type u} (cut : α → α → Bool) : List α → List Bool
  | [] => []
  | a :: rest => tailBoundaries cut a rest

def assemble {α : Type u} (a : α) : List α → List Bool → List α × List (List α)
  | [], _ => ([a], [])
  | b :: rest, [] => (a :: b :: rest, [])
  | b :: rest, cut :: cuts =>
    let later := assemble b rest cuts
    if cut then ([a], later.1 :: later.2) else (a :: later.1, later.2)

def blocks {α : Type u} (cut : α → α → Bool) : List α → List (List α)
  | [] => []
  | a :: rest =>
    let assembled := assemble a rest (boundaries cut (a :: rest))
    assembled.1 :: assembled.2

def ratioCut (T d e : ℕ) : Bool := decide (T * d < e)

def groupByThreshold (T : ℕ) (ds : List ℕ) : List (List ℕ) :=
  blocks (ratioCut T) ds

def divisors (n : ℕ) : List ℕ :=
  (List.range (n + 1)).filter fun d => decide (0 < d ∧ d ∣ n)

def twoDenseSums (n : ℕ) : List ℕ :=
  (groupByThreshold 2 (divisors n)).map List.sum

def parts (n : ℕ) : List ℕ :=
  List.zipWith (fun left right => (left + right) / 2)
    (twoDenseSums n) (twoDenseSums n).reverse

theorem main :
    ∀ k : ℕ, 0 < k → (parts k).length = (parts (2 * k)).length →
      ∃ c : ℚ, 1 < c ∧
        (parts (2 * k)).map (fun x => (x : ℚ)) =
          (parts k).map (fun x => c * (x : ℚ)) := by
  sorry

end OMA.S_oeis_a390626
