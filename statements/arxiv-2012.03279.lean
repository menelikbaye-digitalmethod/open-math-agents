import Mathlib

/-!
# Fundamental group of Galois covers of degree six surfaces

Source: https://arxiv.org/abs/2012.03279, Conjecture 4.1.
The degeneration (U_{0,5,1}) is one of the cases in the conjecture.
Its Galois-cover fundamental group is the kernel of the natural map to
(S_6) in equation (2). Here the source group uses exactly the presentation
(141)–(143) from the proof of Theorem B.2.
-/
namespace OMA.S_arxiv_2012_03279

def edges : Finset (Fin 5 × Fin 5) :=
  {(0, 1), (1, 2), (1, 3), (2, 3), (3, 4)}

def nonedges : Finset (Fin 5 × Fin 5) :=
  {(0, 2), (0, 3), (0, 4), (1, 4), (2, 4)}

def relators : Set (FreeGroup (Fin 5)) :=
  (Set.range fun i => FreeGroup.of i ^ 2) ∪
  ((fun p : Fin 5 × Fin 5 => (FreeGroup.of p.1 * FreeGroup.of p.2) ^ 3) '' ↑edges) ∪
  ((fun p : Fin 5 × Fin 5 => (FreeGroup.of p.1 * FreeGroup.of p.2) ^ 2) '' ↑nonedges)

abbrev CoverPresentation := PresentedGroup relators

def planePair : Fin 5 → Fin 6 × Fin 6 :=
  ![(0, 1), (1, 2), (2, 3), (2, 4), (4, 5)]

def transposition (i : Fin 5) : Equiv.Perm (Fin 6) :=
  Equiv.swap (planePair i).1 (planePair i).2

def monodromy : CoverPresentation →* Equiv.Perm (Fin 6) :=
  PresentedGroup.toGroup (f := transposition) (by
    intro r hr
    rcases hr with (⟨i, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
    · simp only [map_pow, FreeGroup.lift_apply_of]
      ext u
      fin_cases i <;> fin_cases u <;> decide
    · rcases p with ⟨i, j⟩
      simp only [Finset.mem_coe, edges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
      simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
      ext u
      rcases hp with h | h | h | h | h <;>
        obtain ⟨rfl, rfl⟩ := h <;> fin_cases u <;> decide
    · rcases p with ⟨i, j⟩
      simp only [Finset.mem_coe, nonedges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
      simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
      ext u
      rcases hp with h | h | h | h | h <;>
        obtain ⟨rfl, rfl⟩ := h <;> fin_cases u <;> decide)

/-- The free abelian group claim in Conjecture 4.1 for the degeneration
(U_{0,5,1}). -/
theorem main : ∃ ι : Type, Nonempty (monodromy.ker ≃* Multiplicative (FreeAbelianGroup ι)) := by sorry

end OMA.S_arxiv_2012_03279
