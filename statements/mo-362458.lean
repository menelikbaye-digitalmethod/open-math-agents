import Mathlib

/-!
# Random walk with cyclic randomness

Source: https://mathoverflow.net/questions/362458

The binary string is fixed before the distribution on periods is chosen. Given the period,
each Boolean hash function is sampled independently and uniformly. Here polylogarithmic means
an upper bound by a power of the logarithm, with the period bound tending to infinity as
suggested by the source's contrast with constant period bounds.
-/

open Filter BigOperators

namespace OMA.S_mo_362458

abbrev HashTable (r : ℕ) := Fin r → Bool → Bool

/-- Number of symbols read after the indicated number of steps. The first step uses phase `1 % r`. -/
def numRead {n r : ℕ} (s : Fin n → Bool) (hr : 0 < r) (hash : HashTable r) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    let i := numRead s hr hash t
    if hi : i < n then
      if hash ⟨(t + 1) % r, Nat.mod_lt _ hr⟩ (s ⟨i, hi⟩) then i + 1 else i
    else i

/-- The walk processes the whole string at some finite time. -/
def Finishes {n r : ℕ} (s : Fin n → Bool) (hr : 0 < r) (hash : HashTable r) : Prop :=
  ∃ t, numRead s hr hash t = n

/-- The final symbol is processed at a positive time divisible by the period. -/
def AlignedFinish {n r : ℕ} (s : Fin n → Bool) (hr : 0 < r) (hash : HashTable r) : Prop :=
  ∃ t, numRead s hr hash t < n ∧ numRead s hr hash (t + 1) = n ∧ r ∣ t + 1

/-- Probability of an event for a uniform hash table with `r` entries. -/
noncomputable def eventProbability {r : ℕ} (event : HashTable r → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter event).card : ℝ) / Fintype.card (HashTable r)

/-- Probability after first choosing period `i + 1` with probability `mass i`. -/
noncomputable def periodMixture {R : ℕ} (mass : Fin R → ℝ)
    (event : (r : ℕ) → 0 < r → HashTable r → Prop) : ℝ :=
  ∑ i : Fin R, mass i * eventProbability (event (i.val + 1) (Nat.succ_pos i.val))

theorem main :
    ∃ (R : ℕ → ℕ) (a c K C : ℝ),
      0 < a ∧ 0 < c ∧ 0 < K ∧ 0 < C ∧ Tendsto R atTop atTop ∧
      ∀ᶠ n in atTop,
        0 < R n ∧ (R n : ℝ) ≤ K * Real.log (n : ℝ) ^ a ∧
        ∀ s : Fin n → Bool, ∃ mass : Fin (R n) → ℝ,
          (∀ i, 0 ≤ mass i) ∧ (∑ i, mass i) = 1 ∧
          let finishes := periodMixture mass (fun _ hr => Finishes s hr)
          let aligned := periodMixture mass (fun _ hr => AlignedFinish s hr)
          0 < finishes ∧ aligned / finishes ≤ C / (R n : ℝ) ^ c := by
  sorry

end OMA.S_mo_362458
