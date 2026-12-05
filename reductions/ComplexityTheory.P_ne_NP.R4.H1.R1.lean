import OMAReductions.R_ComplexityTheory_P_ne_NP_R4

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R1 of step ComplexityTheory.P_ne_NP.R4.H1

/-!
# Yao's Averaging Principle for Uniform One-Way Function Inverters

Reduces `ComplexityTheory.P_ne_NP.R4.H1` (existence of a polynomial-time one-way function secure
against uniform probabilistic inverters using `coins.eval n` random bits) to deterministic
polynomial-advice security by fixing the random coin tape `r : Fin (coins.eval n) → Bool`:

* `H1`: averaging over fixed random tapes `r : Fin m → Bool` transfers a strict uniform upper bound
  `< q` on every deterministic inversion probability over `Fin n → Bool` to the joint randomized
  inversion probability over `(Fin n → Bool) × (Fin m → Bool)` with denominator `2 ^ (n + m)`.
* `H2`: existence of a polynomial-time one-way function whose deterministic inversion probability
  over `Fin n → Bool` is strictly below `1 / n ^ k` for every fixed polynomial-length advice tape
  `r : Fin (coins.eval n) → Bool` and all sufficiently large `n`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1

/-- Averaging principle for randomized inversion: if every fixed coin string `r` has deterministic
inversion probability strictly below `q`, then the randomized inversion probability is strictly
below `q`. -/
def H1 : Prop :=
  ∀ (f : List Bool → List Bool) (invert : ℕ × List Bool × List Bool → List Bool)
    (n m : ℕ) (q : ℚ),
    (∀ r : Fin m → Bool,
      (((Finset.univ.filter fun x : Fin n → Bool =>
        let y := f (List.ofFn x)
        f (invert (n, y, List.ofFn r)) = y).card : ℚ) / (2 : ℚ) ^ n) < q) →
    (((Finset.univ.filter fun sample : (Fin n → Bool) × (Fin m → Bool) =>
      let y := f (List.ofFn sample.1)
      f (invert (n, y, List.ofFn sample.2)) = y).card : ℚ) / (2 : ℚ) ^ (n + m)) < q

/-- Existence of a polynomial-time one-way function secure against deterministic polynomial-advice
inverters for every fixed coin string of length `coins.eval n`. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ f : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
    ∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
      Nonempty (Turing.TM2ComputableInPolyTime enc id invert) →
      ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ r : Fin (coins.eval n) → Bool,
        (((Finset.univ.filter fun x : Fin n → Bool =>
          let y := f (List.ofFn x)
          f (invert (n, y, List.ofFn r)) = y).card : ℚ) / (2 : ℚ) ^ n) < 1 / (n : ℚ) ^ k

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4.H1 := by
  rintro havg ⟨f, hf, hsec⟩
  refine ⟨f, hf, fun invert coins hi k => ?_⟩
  obtain ⟨N, hN, hbound⟩ := hsec invert coins hi k
  exact ⟨N, hN, fun n hn => havg f invert n (coins.eval n) (1 / (n : ℚ) ^ k) (hbound n hn)⟩

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1
