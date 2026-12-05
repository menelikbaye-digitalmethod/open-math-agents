import Mathlib

namespace OMA.S_arxiv_2610_33032

/-- Left neighbor of seat `i` in a row of `S` sages (`none` at seat `0`). -/
def leftNeighborRow {S : ℕ} (π : Equiv.Perm (Fin S)) (i : Fin S) : Option (Fin S) :=
  if h : 0 < i.val then some (π ⟨i.val - 1, by omega⟩) else none

/-- Right neighbor of seat `i` in a row of `S` sages (`none` at seat `S - 1`). -/
def rightNeighborRow {S : ℕ} (π : Equiv.Perm (Fin S)) (i : Fin S) : Option (Fin S) :=
  if h : i.val + 1 < S then some (π ⟨i.val + 1, h⟩) else none

/-- Left (counterclockwise) neighbor of seat `i` on a circle of `S` sages. -/
def leftNeighborCirc {S : ℕ} (π : Equiv.Perm (Fin S)) (i : Fin S) : Fin S :=
  π ⟨(i.val + S - 1) % S, Nat.mod_lt _ (Fin.pos i)⟩

/-- Right (clockwise) neighbor of seat `i` on a circle of `S` sages. -/
def rightNeighborCirc {S : ℕ} (π : Equiv.Perm (Fin S)) (i : Fin S) : Fin S :=
  π ⟨(i.val + 1) % S, Nat.mod_lt _ (Fin.pos i)⟩

/-- Two circular seatings are rotation-equivalent. -/
def CircEquiv {S : ℕ} (π₁ π₂ : Equiv.Perm (Fin S)) : Prop :=
  ∃ d : ℕ, ∀ i : Fin S, π₂ i = π₁ ⟨(i.val + d) % S, Nat.mod_lt _ (Fin.pos i)⟩

/-- Anonymous public histogram (multiset counts) of symbols written by the `S` sages. -/
def slipCounts {S n : ℕ} (slips : Fin S → Fin n) : Fin n → ℕ :=
  fun c => (Finset.univ.filter fun i : Fin S => slips i = c).card

/-- Solvability of the `S`-sage row problem with `n` symbols and no seat labels (`SRnE`). -/
def SolvableRowE (S n : ℕ) : Prop :=
  ∃ proto : Fin S → Option (Fin S) → Option (Fin S) → Fin n,
    ∀ π₁ π₂ : Equiv.Perm (Fin S),
      slipCounts (fun i => proto (π₁ i) (leftNeighborRow π₁ i) (rightNeighborRow π₁ i)) =
      slipCounts (fun i => proto (π₂ i) (leftNeighborRow π₂ i) (rightNeighborRow π₂ i)) →
      ∀ x : Fin S,
        leftNeighborRow π₁ (π₁.symm x) = leftNeighborRow π₂ (π₂.symm x) →
        rightNeighborRow π₁ (π₁.symm x) = rightNeighborRow π₂ (π₂.symm x) →
        π₁ = π₂

/-- Solvability of the `S`-sage row problem with `n` symbols and labeled seats (`SRnL`). -/
def SolvableRowL (S n : ℕ) : Prop :=
  ∃ proto : Fin S → Fin S → Option (Fin S) → Option (Fin S) → Fin n,
    ∀ π₁ π₂ : Equiv.Perm (Fin S),
      slipCounts (fun i => proto i (π₁ i) (leftNeighborRow π₁ i) (rightNeighborRow π₁ i)) =
      slipCounts (fun i => proto i (π₂ i) (leftNeighborRow π₂ i) (rightNeighborRow π₂ i)) →
      ∀ i : Fin S,
        π₁ i = π₂ i →
        leftNeighborRow π₁ i = leftNeighborRow π₂ i →
        rightNeighborRow π₁ i = rightNeighborRow π₂ i →
        π₁ = π₂

/-- Solvability of the `S`-sage circle problem with `n` symbols and no seat labels (`SCnE`). -/
def SolvableCircE (S n : ℕ) : Prop :=
  ∃ proto : Fin S → Fin S → Fin S → Fin n,
    ∀ π₁ π₂ : Equiv.Perm (Fin S),
      slipCounts (fun i => proto (π₁ i) (leftNeighborCirc π₁ i) (rightNeighborCirc π₁ i)) =
      slipCounts (fun i => proto (π₂ i) (leftNeighborCirc π₂ i) (rightNeighborCirc π₂ i)) →
      ∀ x : Fin S,
        leftNeighborCirc π₁ (π₁.symm x) = leftNeighborCirc π₂ (π₂.symm x) →
        rightNeighborCirc π₁ (π₁.symm x) = rightNeighborCirc π₂ (π₂.symm x) →
        CircEquiv π₁ π₂

/-- Solvability of the `S`-sage circle problem with `n` symbols and labeled seats (`SCnL`). -/
def SolvableCircL (S n : ℕ) : Prop :=
  ∃ proto : Fin S → Fin S → Fin S → Fin S → Fin n,
    ∀ π₁ π₂ : Equiv.Perm (Fin S),
      slipCounts (fun i => proto i (π₁ i) (leftNeighborCirc π₁ i) (rightNeighborCirc π₁ i)) =
      slipCounts (fun i => proto i (π₂ i) (leftNeighborCirc π₂ i) (rightNeighborCirc π₂ i)) →
      ∀ i : Fin S,
        π₁ i = π₂ i →
        leftNeighborCirc π₁ i = leftNeighborCirc π₂ i →
        rightNeighborCirc π₁ i = rightNeighborCirc π₂ i →
        π₁ = π₂

/-- Main results of Khovanova & Knop, *Sages and Their Anonymous Slips* (arXiv:2610.33032):
    1. Any `E`-protocol solves the corresponding `L`-problem.
    2. Counting lower bounds (Proposition 1): `(S - 2)! ≤ C(n + S - 2, S - 1)` for rows and
       `(S - 3)! ≤ C(n + S - 2, S - 1)` for circles.
    3. General pair-encoding upper bound (Theorem 2): `C(S, 2)` symbols suffice for all `S ≥ 3`.
    4. Complete 2-symbol classification (Propositions 3–4, Theorems 5–6):
       rows with 2 symbols are solvable iff `S ≤ 4`; circles with 2 symbols are solvable iff `S ≤ 5`.
    5. Six sages on a circle need exactly 3 symbols (`c_E(6) = c_L(6) = 3`, Theorem 5 & Prop. 7).
    6. Five sages in a row: 2 symbols are impossible, 3 suffice with labeled seats (`r_L(5) = 3`),
       and 4 suffice without seat labels (`3 ≤ r_E(5) ≤ 4`, Proposition 8). -/
theorem main :
    (∀ S n : ℕ, (SolvableRowE S n → SolvableRowL S n) ∧ (SolvableCircE S n → SolvableCircL S n)) ∧
    (∀ S n : ℕ, 3 ≤ S → 1 ≤ n → SolvableRowL S n → Nat.factorial (S - 2) ≤ Nat.choose (n + S - 2) (S - 1)) ∧
    (∀ S n : ℕ, 3 ≤ S → 1 ≤ n → SolvableCircL S n → Nat.factorial (S - 3) ≤ Nat.choose (n + S - 2) (S - 1)) ∧
    (∀ S : ℕ, 3 ≤ S → SolvableRowE S (Nat.choose S 2) ∧ SolvableCircE S (Nat.choose S 2)) ∧
    (∀ S : ℕ, 3 ≤ S → (SolvableRowE S 2 ↔ S ≤ 4) ∧ (SolvableRowL S 2 ↔ S ≤ 4)) ∧
    (∀ S : ℕ, 3 ≤ S → (SolvableCircE S 2 ↔ S ≤ 5) ∧ (SolvableCircL S 2 ↔ S ≤ 5)) ∧
    (¬ SolvableCircL 6 2 ∧ SolvableCircE 6 3 ∧ SolvableCircL 6 3) ∧
    (¬ SolvableRowL 5 2 ∧ SolvableRowL 5 3 ∧ SolvableRowE 5 4) := by
  sorry

end OMA.S_arxiv_2610_33032
