import OMAStatements.S_mo_443260
import Mathlib

open scoped BigOperators

private def rk (s : Finset (Fin 5)) : ℕ :=
  (#[0, 1, 2, 3, 4, 5, 7, 10, 6, 8, 11, 13, 14, 15, 19, 22,
     9, 12, 16, 17, 18, 20, 23, 25, 21, 24, 26, 27, 28, 29, 30, 31] : Array ℕ)[∑ i ∈ s, 2 ^ i.1]!

private lemma rk_inj : Function.Injective rk := by
  change ∀ s t : Finset (Fin 5), rk s = rk t → s = t; decide +kernel

private def ord : LinearOrder (Finset (Fin 5)) := LinearOrder.lift' rk rk_inj

private lemma rk_compat : ∀ A B : Finset (Fin 5), Disjoint A B →
    ∀ A' B' : Finset (Fin 5), Disjoint A' B' →
      rk A < rk A' → rk B ≤ rk B' → rk (A ∪ B) < rk (A' ∪ B') := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443260.main) := by
  intro h
  obtain ⟨f, hf⟩ := h 5 ord fun A A' B B' hA hB dAB dA'B' => rk_compat A B dAB A' B' dA'B' hA hB
  have h1 := (hf {0, 1} {2}).mp (by decide +kernel)
  have h2 := (hf {1, 2} {0, 3}).mp (by decide +kernel)
  have h3 := (hf {0, 2, 3} {1, 4}).mp (by decide +kernel)
  have h4 := (hf {4} {0, 1, 2}).mp (by decide +kernel)
  simp only [Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({1} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({3} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({2, 3} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({4} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({1, 2} : Finset (Fin 5))),
    Finset.sum_singleton] at h1 h2 h3 h4
  linarith
