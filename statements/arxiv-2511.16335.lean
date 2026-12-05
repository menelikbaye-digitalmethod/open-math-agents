import Mathlib

namespace OMA.S_arxiv_2511_16335

/-- Cantor's theorem: no set admits a surjection onto its power set. -/
theorem main : ∀ {α : Type*}, ¬ ∃ f : α → Set α, Function.Surjective f := by sorry

end OMA.S_arxiv_2511_16335
