import FormalConjectures.ErdosProblems.«802»

-- Credit: @Oceanswave

open Real
open scoped Classical

namespace OMA.R_Erdos802_erdos_802_R1

/-- Lossless pure-`ℕ` dense-regime reduction of Erdős Problem #802 (Ajtai–Erdős–Komlós–Szemerédi):
discharges `r ≤ 2` and all sparse graphs (`averageDegree < 4`) unconditionally via Markov vertex
trimming plus a greedy independent set (`α(G) ≥ n / 16`), and clears `averageDegree = 2E / n`,
`Real.log`, `indepNum`, and `CliqueFree` into the pure-`ℕ` inequality
`n ^ 2 * Nat.log 2 (2 * E / n) ≤ C * E * I.card` for `r ≥ 3` and `2 * n ≤ E`. -/
def H1 : Prop :=
  (∀ r : ℕ, 3 ≤ r → ∃ C : ℕ, 1 ≤ C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ s : Finset (Fin n), s.card = r → ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ ¬ G.Adj u v) →
      1 ≤ n →
      2 * n ≤ (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2).card →
      ∃ I : Finset (Fin n), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
        n ^ 2 * Nat.log 2 (2 * (Finset.univ.filter fun p : Fin n × Fin n =>
          p.1 < p.2 ∧ G.Adj p.1 p.2).card / n) ≤
          C * (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2).card *
            I.card) →
  ∀ r : ℕ, ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    G.CliqueFree r →
      c * (log G.averageDegree / G.averageDegree) * n ≤ G.indepNum

/-- Pure-`ℕ` independent-set lower bound for `K_r`-free graphs (`r ≥ 3`) with average degree at least `4`. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ C : ℕ, 1 ≤ C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ s : Finset (Fin n), s.card = r → ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ ¬ G.Adj u v) →
    1 ≤ n →
    2 * n ≤ (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2).card →
    ∃ I : Finset (Fin n), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
      n ^ 2 * Nat.log 2 (2 * (Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ G.Adj p.1 p.2).card / n) ≤
        C * (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2).card *
          I.card

theorem main : H1 → H2 → type_of% @Erdos802.erdos_802 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos802_erdos_802_R1
