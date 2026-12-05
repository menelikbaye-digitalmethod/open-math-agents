import OMAStatements.S_arxiv_2510_19508

namespace OMA.R_arxiv_2510_19508_R1

open OMA.S_arxiv_2510_19508

/-- The conjectured purity value is maximal among APPT spectra. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → IsGreatest {p : ℝ | ∃ l, IsAPPTSpectrum n l ∧ p = purity n l} (conjValue n)

/-- The conjectured spectrum realizes the conjectured purity value. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → IsAPPTSpectrum n (conjSpectrum n) ∧ purity n (conjSpectrum n) = conjValue n

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2510_19508.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_arxiv_2510_19508_R1
