import Mathlib

/-!
# The three tails of the weighted remainder sequence A372865

Peter Bala defined the weighted remainder recurrence and conjectured three
possible behaviors. A linear tail below has six positive integer increments
per block of six, in a cyclic rotation of (3,1,6,1,3,4). A bounded nonconstant
tail has least period six. The finite list corrects the source examples at
seeds 1, 5, and 15. Indices in the original recurrence start at one.
-/
namespace OMA.S_oeis_a372865

/-- Partial weighted sum before index n. The remainder at index one is replaced
by the prescribed seed. -/
def total (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total s n + n * (if n=1 then s else total s n % n)

def seq (s n : ℕ) : ℕ := if n=1 then s else total s n % n

def pattern : ℕ → ℕ
  | 0 => 3 | 1 => 1 | 2 => 6 | 3 => 1 | 4 => 3 | _ => 4

def flat (s : ℕ) : Prop := ∃ N : ℕ, ∀ n ≥ N, seq s (n+6) = seq s n

def growing (s : ℕ) : Prop := ∃ N phase : ℕ, ∀ i < 6, ∀ k : ℕ,
  seq s (N+i+6*k) = seq s (N+i) + k*pattern ((phase+i)%6)

def constantTail (s : ℕ) : Prop := ∃ N m : ℕ, ∀ n ≥ N, seq s n=m
def hasPeriod (s p : ℕ) : Prop := ∃ N : ℕ, ∀ n ≥ N, seq s (n+p)=seq s n
def leastSix (s : ℕ) : Prop := flat s ∧ ∀ p, 0<p → p<6 → ¬ hasPeriod s p

/-- Corrected list of positive seeds through 100 with six linear constituents. -/
def linearSeeds : List ℕ := [1,2,15,20,21,22,31,33,34,35,36,40,42,60,65,85,87,88,92,93,97,98,100]

theorem main :
    (∀ s, seq s 1=s ∧ ∀ n≥2, seq s n=(∑ k ∈ Finset.range n, k*seq s k)%n) ∧
    (∀ s, constantTail s ∨ leastSix s ∨ growing s) ∧
    (∀ s, 0<s → s≤100 → if s∈linearSeeds then growing s
      else if s=8 ∨ s=38 then constantTail s else leastSix s) ∧
    (∀ n≥3, seq 8 n=2) ∧ (∀ n≥5, seq 38 n=4) ∧
    (∀ n≥2, seq 3 (n+6)=seq 3 n) ∧ (∀ n≥2, seq 5 (n+6)=seq 5 n) ∧ ¬growing 5 := by
  sorry

end OMA.S_oeis_a372865
