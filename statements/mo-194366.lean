import Mathlib

/-!
# Joint distribution of consecutive color triples in urn draws

Source: https://mathoverflow.net/questions/194366
Credit: @marcusbuffett

A color is true for red and false for blue. The distribution records the
number of occurrences of each of the eight ordered triples, including
overlaps. The recurrence counts completions by the remaining quantities,
the last two colors in reverse order, and the counts accumulated so far.
Dividing by the number of equally likely draw words gives the probability.
-/

namespace OMA.S_mo_194366

abbrev Counts := (Bool × Bool × Bool) → ℕ

def advance (recent : List Bool) (c : Bool) (counts : Counts) : Counts :=
  match recent with
  | a :: b :: _ => Function.update counts (b, a, c) (counts (b, a, c) + 1)
  | _ => counts

def consume (recent : List Bool) (counts : Counts) : List Bool → Counts
  | [] => counts
  | c :: rest => consume (c :: recent.take 1) (advance recent c counts) rest

def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (words n).map (true :: ·) ++ (words n).map (false :: ·)

def fits (r b : ℕ) (recent : List Bool) (counts target : Counts) (w : List Bool) : Bool :=
  decide (w.count true = r ∧ w.count false = b ∧ consume recent counts w = target)

def ways (target : Counts) : ℕ → ℕ → ℕ → List Bool → Counts → ℕ
  | 0, r, b, _, counts => if r = 0 ∧ b = 0 ∧ counts = target then 1 else 0
  | n + 1, r, b, recent, counts =>
      (if r = 0 then 0 else
        ways target n (r - 1) b (true :: recent.take 1) (advance recent true counts)) +
      (if b = 0 then 0 else
        ways target n r (b - 1) (false :: recent.take 1) (advance recent false counts))

def probability (r b : ℕ) (target : Counts) : ℚ :=
  ((((words (r + b)).toFinset.filter (fun w => fits r b [] 0 target w)).card : ℕ) : ℚ) /
    ((r + b).choose r : ℚ)

theorem main : ∀ (r b : ℕ) (target : Counts),
    probability r b target =
      (ways target (r + b) r b [] 0 : ℚ) / ((r + b).choose r : ℚ) := by sorry

end OMA.S_mo_194366
