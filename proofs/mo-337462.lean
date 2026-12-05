import OMAStatements.S_mo_337462
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337462.main := by
  intro h
  obtain ⟨s, hs⟩ := h (fun n => Finsupp.single n (1 : ℚ))
  obtain ⟨n, hn⟩ := Finset.exists_notMem s.support
  have hz : s n = 0 := Finsupp.notMem_support_iff.mp hn
  have he := congrArg (fun f : ℕ → (ℕ →₀ ℚ) => f n n) hs
  simpa [OMA.S_mo_337462.comparison, hz] using he
