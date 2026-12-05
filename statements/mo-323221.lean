import Mathlib

/-!
# Period lengths for greedy permutations with periodic exclusions

`A n` is the set of allowable offsets at time `n`. Thus its complement is
`Yₙ - n` in the original mex rule. The offsets `-a` and `b` bracket the
forbidden band. The width is `a + b`.

The structural bound uses the least common multiple of cycle lengths with
total at most the width and at most `min a b` cycles. The finite computation
enumerates the profiles, evolves their occupied windows, and finds the least
period of each output cycle. It gives the optimal bound both for a prescribed
enclosing band and for prescribed attained extreme forbidden offsets. The
constant full-band profile gives the sharp period `a + b` when `p = 1`.

Question and published period analysis by Jens Askgaard.
See https://mathoverflow.net/questions/323221 and https://math.colgate.edu/~integers/vg3/vg3.pdf.
Formalization by Maurizio Parton with Codex.
-/

namespace OMA.S_mo_323221

def AdditivePeriod (g : ℕ → ℕ) (p : ℕ) : Prop :=
  0 < p ∧ ∃ N : ℕ, ∀ n ≥ N, g (n + p) = g n + p

def shift (S : Finset ℕ) : Finset ℕ := (S.erase 0).image Nat.pred

def windowStep (P : Finset ℕ) (x : ℕ) : Finset ℕ := shift (insert x P)

structure GreedyRun (A : ℕ → Set ℤ) (g : ℕ → ℕ) : Prop where
  allowed : ∀ n : ℕ, (g n : ℤ) - n ∈ A n
  fresh : ∀ n i : ℕ, i < n → g i ≠ g n
  le_of_fresh : ∀ n k : ℕ, (k : ℤ) - n ∈ A n →
    (∀ i < n, g i ≠ k) → g n ≤ k

def cutoff (a b p : ℕ) : ℕ := p * 2 ^ (a + b)

abbrev Profile (w p : ℕ) := Fin p → Finset (Fin (w - 1))

def forbiddenColumns {w p : ℕ} [NeZero p] (F : Profile w p) (t : ℕ) : Finset ℕ :=
  (F (Fin.ofNat p t)).image fun i => i.val + 1

def profileAllowed {a b p : ℕ} [NeZero p] (F : Profile (a + b) p) (t : ℕ) : Set ℤ :=
  {z | ¬ ∃ i ∈ forbiddenColumns F t, z = (i : ℤ) - a}

def permissible (w : ℕ) (B S : Finset ℕ) : Finset ℕ :=
  Finset.range (w + 1) \ (B ∪ S)

def nextOutput (w : ℕ) (B S : Finset ℕ) : ℕ :=
  if h : (permissible w B S).Nonempty then (permissible w B S).min' h else w

def simState (a b p : ℕ) [NeZero p] (F : Profile (a + b) p) : ℕ → Finset ℕ
  | 0 => Finset.range a
  | t + 1 =>
    let S := simState a b p F t
    windowStep S (nextOutput (a + b) (forbiddenColumns F t) S)

def simOutput (a b p : ℕ) [NeZero p] (F : Profile (a + b) p) (t : ℕ) : ℕ :=
  nextOutput (a + b) (forbiddenColumns F t) (simState a b p F t)

def returnCandidates (a b p : ℕ) [NeZero p] (F : Profile (a + b) p) : Finset ℕ :=
  (Finset.Icc 1 (2 ^ (a + b))).filter fun k =>
    simState a b p F (cutoff a b p + p * k) = simState a b p F (cutoff a b p)

def profileCycleLength (a b p : ℕ) [NeZero p] (F : Profile (a + b) p) : ℕ :=
  if h : (returnCandidates a b p F).Nonempty then (returnCandidates a b p F).min' h else 1

def periodCandidates (a b p : ℕ) [NeZero p] (F : Profile (a + b) p) : Finset ℕ :=
  let D := p * profileCycleLength a b p F
  (Finset.Icc 1 D).filter fun k => ∀ t ∈ Finset.range D,
      simOutput a b p F (cutoff a b p + (t + k)) = simOutput a b p F (cutoff a b p + t)

def profileOptimum (a b p : ℕ) [NeZero p] (F : Profile (a + b) p) : ℕ :=
  if h : (periodCandidates a b p F).Nonempty then (periodCandidates a b p F).min' h else 1

def bandOptimum (a b p : ℕ) [NeZero p] : ℕ :=
  (Finset.univ : Finset (Profile (a + b) p)).sup (profileOptimum a b p)

def HasExtrema (A : ℕ → Set ℤ) (a b : ℕ) : Prop :=
  (∃ n, 1 - (a : ℤ) ∉ A n) ∧ ∃ n, (b : ℤ) - 1 ∉ A n

def extremaProfiles (a b p : ℕ) [NeZero p] : Finset (Profile (a + b) p) :=
  Finset.univ.filter fun F =>
    (∃ n ∈ Finset.range p, 1 ∈ forbiddenColumns F n) ∧
    (∃ n ∈ Finset.range p, a + b - 1 ∈ forbiddenColumns F n)

def extremaOptimum (a b p : ℕ) [NeZero p] : ℕ :=
  (extremaProfiles a b p).sup (profileOptimum a b p)

theorem main :
    (∀ (a b p : ℕ) (A : ℕ → Set ℤ) (g : ℕ → ℕ),
      GreedyRun A g → (∀ n, -(a : ℤ) ∈ A n) → (∀ n, (b : ℤ) ∈ A n) →
      0 < p → Function.Periodic A p →
      ∃ q : ℕ, 0 < q ∧ AdditivePeriod g (p * q) ∧
        ∃ L : Multiset ℕ, L.sum ≤ a + b ∧ L.card ≤ min a b ∧
          0 < L.lcm ∧ q ∣ L.lcm) ∧
    (∀ (a b p : ℕ) [NeZero p],
      (∀ (A : ℕ → Set ℤ) (g : ℕ → ℕ), GreedyRun A g →
        (∀ n, -(a : ℤ) ∈ A n) → (∀ n, (b : ℤ) ∈ A n) → Function.Periodic A p →
        ∃ k ≤ bandOptimum a b p, AdditivePeriod g k) ∧
      ∃ (F : Profile (a + b) p) (g : ℕ → ℕ), GreedyRun (profileAllowed F) g ∧
        AdditivePeriod g (bandOptimum a b p) ∧
        ∀ k, AdditivePeriod g k → bandOptimum a b p ≤ k) ∧
    (∀ (a b p : ℕ) [NeZero p], 0 < a → 0 < b →
      (∀ (A : ℕ → Set ℤ) (g : ℕ → ℕ), GreedyRun A g →
        (∀ n, -(a : ℤ) ∈ A n) → (∀ n, (b : ℤ) ∈ A n) → Function.Periodic A p →
        HasExtrema A a b → ∃ k ≤ extremaOptimum a b p, AdditivePeriod g k) ∧
      ∃ (F : Profile (a + b) p) (g : ℕ → ℕ), GreedyRun (profileAllowed F) g ∧
        HasExtrema (profileAllowed F) a b ∧ AdditivePeriod g (extremaOptimum a b p) ∧
        ∀ k, AdditivePeriod g k → extremaOptimum a b p ≤ k) ∧
    (∀ (a b : ℕ), 0 < a → 0 < b →
      ∃ g : ℕ → ℕ, GreedyRun (fun _ => {z | z ≤ -(a : ℤ) ∨ (b : ℤ) ≤ z}) g ∧
        AdditivePeriod g (a + b) ∧ ∀ k, AdditivePeriod g k → a + b ≤ k) ∧
    (∀ (A : ℕ → Set ℤ) (g : ℕ → ℕ), GreedyRun A g → (∀ n, 0 ∈ A n) → g = id) := by
  sorry

end OMA.S_mo_323221
