import FormalConjectures.ErdosProblems.«878»
open Erdos878 Finset
theorem OMA.solution : type_of% @Erdos878.erdos_878.parts.iii_all := by
  intro h
  let A : Finset ℕ := {125, 128, 189}
  have hd : ∀ a ∈ A, a ∣ 210 ^ 7 := by decide
  have b : 442 ≤ F 210 := le_trans (by decide) (le_sup (b := A) (by
    simp only [mem_filter, mem_powerset]
    exact ⟨by decide, by decide, by decide, fun a ha p hp hpa => hp.dvd_of_dvd_pow (hpa.trans (hd a ha))⟩))
  have s : maxUpTo f 210 = 383 := by decide +kernel
  rw [h] at s
  have : F 210 ≤ maxUpTo F 210 := le_sup (by decide)
  omega
