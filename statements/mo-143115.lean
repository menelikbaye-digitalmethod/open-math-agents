import Mathlib

/-!
# Concentration inequality for independent Bernoulli graph edges

Source: https://mathoverflow.net/questions/143115
Credit: @jaredwilder

READING CHOICES:
- Vertices are Fin n. Vertex zero represents the question's vertex 1.
- Edges are unordered non-loop edges, represented by an ordered pair i < j.
- A graph outcome is the Boolean vector of its edges.
- The finite joint success probability condition for every edge subset encodes
  mutually independent Bernoulli variables with probabilities p_ij.
- The source's H_d is the number of nonbacktracking-to-source walks starting
  at vertex 1, summed over lengths 1 through d, counting each walk once.
  Only walks whose positive-time vertices differ from the source are counted.
- The desired H_d concentration bound is explicitly singled out by the
  author as the central inequality. Its failure also refutes the pair of
  proposed inequalities involving Z_d and H_d.
- The optional range d = O(log n) is read as 1 <= d <= log n, since failure
  at d = 1 disproves any uniform bound on that range.
- Edge probabilities are allowed to vary across graphs as in the source.
  The intended disproof has just one possible edge and its probability
  tends to zero as n grows, even under the optional sparse-regime condition.
-/

namespace OMA.S_mo_143115

def Edge (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

def adj {n : ℕ} (G : Edge n → Bool) (i j : Fin n) : Bool :=
  if hij : i < j then G ⟨(i, j), hij⟩
  else if hji : j < i then G ⟨(j, i), hji⟩ else false

def walkLevel {n : ℕ} (G : Edge n → Bool) : ℕ → Fin n → ℝ
  | 0, j => if j.val = 0 then 1 else 0
  | k + 1, j =>
      if j.val = 0 then 0
      else ∑ i : Fin n, walkLevel G k i * (if adj G i j then 1 else 0)

def Hd {n : ℕ} (G : Edge n → Bool) (d : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 d, ∑ j : Fin n, walkLevel G k j

noncomputable def IsIndependentBernoulliLaw {n : ℕ}
    (Ω : Type*) [Fintype Ω] [DecidableEq Ω]
    (weights : Ω → ℝ) (G : Ω → Edge n → Bool)
    (p : Edge n → ℝ) : Prop := by
  classical
  exact
    (∀ ω, 0 ≤ weights ω) ∧
    (∑ ω : Ω, weights ω) = 1 ∧
    (∀ e, 0 ≤ p e ∧ p e ≤ 1) ∧
    (∀ S : Finset (Edge n),
      (∑ ω : Ω, if (∀ e ∈ S, G ω e = true) then weights ω else 0) =
      ∏ e ∈ S, p e)

noncomputable def MeanHd {n : ℕ} (Ω : Type*) [Fintype Ω] [DecidableEq Ω]
    (weights : Ω → ℝ) (G : Ω → Edge n → Bool) (d : ℕ) : ℝ :=
  ∑ ω : Ω, weights ω * Hd (G ω) d

noncomputable def TailHd {n : ℕ} (Ω : Type*) [Fintype Ω] [DecidableEq Ω]
    (weights : Ω → ℝ) (G : Ω → Edge n → Bool) (d : ℕ)
    (c : ℝ) : ℝ :=
  ∑ ω : Ω, if c * MeanHd Ω weights G d * Real.log (n : ℝ) <
      Hd (G ω) d then weights ω else 0

/-- The requested uniform O(1/n) upper tail estimate for H_d. -/
theorem main :
    ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧
      ∀ (n : ℕ), 3 ≤ n →
        ∀ (d : ℕ), 1 ≤ d → (d : ℝ) ≤ Real.log (n : ℝ) →
          ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω]
            (weights : Ω → ℝ) (G : Ω → Edge n → Bool)
            (p : Edge n → ℝ),
            IsIndependentBernoulliLaw Ω weights G p →
              TailHd Ω weights G d c ≤ c' / (n : ℝ) := by
  sorry

end OMA.S_mo_143115
