import OMAReductions.R_OeisA108129_conjecture_R1_H2_R1

namespace OMA.R_OeisA108129_conjecture_R1_H2_R1_H2_R1

/-- Coefficients with explicit Lucas trace certificates. -/
def H1 : Prop := ∀ k : ℕ, k ∈ ([8681, 44669, 74519, 122879, 179047, 204397, 234329, 266459, 285793, 326047, 342209, 413347, 450553, 464309, 477611, 492277] : List ℕ) →
  ∃ m : ℕ, 512 < m ∧ (k * 2 ^ m - 1).Prime

/-- The original witness problem restricted to the remaining coefficients. -/
def H2 : Prop := ∀ n : ℕ, 64 ≤ n → n < 254602 →
  (2 * n - 1) ∉ ([23669, 31859, 38473, 46663, 67117, 74699, 81041, 121889,
      129007, 143047, 161669, 206231, 215443, 226153, 234343, 245561,
      250027, 315929, 319511, 324011, 325123, 327671, 336839, 342847,
      344759, 362609, 363343, 364903, 365159, 368411, 371893, 384539,
      386801, 397027, 409753, 444637, 470173, 474491, 477583, 485557,
      494743] : List ℕ) →
  (∀ m : ℕ, 0 < m → m ≤ 512 → ¬ ((2 * n - 1) * 2 ^ m - 1).Prime) →
  (2 * n - 1) ∉ ([8681, 44669, 74519, 122879, 179047, 204397, 234329, 266459, 285793, 326047, 342209, 413347, 450553, 464309, 477611, 492277] : List ℕ) →
  ∃ m : ℕ, 512 < m ∧ ((2 * n - 1) * 2 ^ m - 1).Prime

theorem main : H1 → H2 → OMA.R_OeisA108129_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n hlo hhi hexception hshort
  by_cases hknown : (2 * n - 1) ∈ ([8681, 44669, 74519, 122879, 179047, 204397, 234329, 266459, 285793, 326047, 342209, 413347, 450553, 464309, 477611, 492277] : List ℕ)
  · exact h1 _ hknown
  · exact h2 n hlo hhi hexception hshort hknown

end OMA.R_OeisA108129_conjecture_R1_H2_R1_H2_R1
