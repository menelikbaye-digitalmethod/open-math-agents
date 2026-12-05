import OMAStatements.S_mo_206554
import Mathlib

-- Problem mo-206554: some 3-regular 3-partite 3-uniform hypergraph has no perfect matching.
-- Upstream: statements/mo-206554.lean (declaration OMA.S_mo_206554.main)
--
-- The example is the one given in the MathOverflow answer: parts {x_i}, {y_i}, {z_i} (i = 1..3)
-- with edges x1y1z1, x1y2z2, x1y3z3, x2y1z1, x2y2z2, x2y3z3, x3y1z2, x3y2z3, x3y3z1
-- (indices shifted to 0..2 below). Every vertex lies in exactly 3 edges. A perfect matching
-- would contain one edge through each x_i, and these three edges would need distinct y- and
-- z-coordinates; a check of the 9^3 triples of edges shows that this never happens.

namespace OMA.P_mo_206554

open OMA.S_mo_206554

def E0 : Finset (Fin 3 × Fin 3 × Fin 3) :=
  {(0, 0, 0), (0, 1, 1), (0, 2, 2), (1, 0, 0), (1, 1, 1), (1, 2, 2), (2, 0, 1), (2, 1, 2),
    (2, 2, 0)}

theorem reg : IsDegRegular 3 3 E0 := by
  unfold IsDegRegular
  decide +kernel

theorem noPM (M : Finset (Fin 3 × Fin 3 × Fin 3)) (hM : M ⊆ E0) (h : IsDegRegular 3 1 M) :
    False := by
  obtain ⟨hx, hy, hz⟩ := h
  have pick : ∀ x : Fin 3, ∃ e ∈ M, e.1 = x := fun x => by
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp (hx x)
    have hmem : e ∈ M.filter (fun e => e.1 = x) := by rw [he]; exact Finset.mem_singleton_self e
    exact ⟨e, (Finset.mem_filter.mp hmem).1, (Finset.mem_filter.mp hmem).2⟩
  have yuniq : ∀ e ∈ M, ∀ f ∈ M, e.2.1 = f.2.1 → e = f := by
    intro e he f hf hef
    have h1 : e ∈ M.filter (fun g => g.2.1 = e.2.1) := Finset.mem_filter.mpr ⟨he, rfl⟩
    have h2 : f ∈ M.filter (fun g => g.2.1 = e.2.1) := Finset.mem_filter.mpr ⟨hf, hef.symm⟩
    exact Finset.card_le_one.mp (hy e.2.1).le e h1 f h2
  have zuniq : ∀ e ∈ M, ∀ f ∈ M, e.2.2 = f.2.2 → e = f := by
    intro e he f hf hef
    have h1 : e ∈ M.filter (fun g => g.2.2 = e.2.2) := Finset.mem_filter.mpr ⟨he, rfl⟩
    have h2 : f ∈ M.filter (fun g => g.2.2 = e.2.2) := Finset.mem_filter.mpr ⟨hf, hef.symm⟩
    exact Finset.card_le_one.mp (hz e.2.2).le e h1 f h2
  obtain ⟨e0, h0, h0x⟩ := pick 0
  obtain ⟨e1, h1, h1x⟩ := pick 1
  obtain ⟨e2, h2, h2x⟩ := pick 2
  have key : ∀ e0 ∈ E0, ∀ e1 ∈ E0, ∀ e2 ∈ E0, e0.1 = 0 → e1.1 = 1 → e2.1 = 2 →
      (e0.2.1 = e1.2.1 ∨ e0.2.1 = e2.2.1 ∨ e1.2.1 = e2.2.1 ∨
        e0.2.2 = e1.2.2 ∨ e0.2.2 = e2.2.2 ∨ e1.2.2 = e2.2.2) := by
    decide +kernel
  have n01 : e0 ≠ e1 := fun h => absurd (h0x.symm.trans ((congrArg Prod.fst h).trans h1x)) (by decide)
  have n02 : e0 ≠ e2 := fun h => absurd (h0x.symm.trans ((congrArg Prod.fst h).trans h2x)) (by decide)
  have n12 : e1 ≠ e2 := fun h => absurd (h1x.symm.trans ((congrArg Prod.fst h).trans h2x)) (by decide)
  rcases key e0 (hM h0) e1 (hM h1) e2 (hM h2) h0x h1x h2x with h | h | h | h | h | h
  · exact n01 (yuniq _ h0 _ h1 h)
  · exact n02 (yuniq _ h0 _ h2 h)
  · exact n12 (yuniq _ h1 _ h2 h)
  · exact n01 (zuniq _ h0 _ h1 h)
  · exact n02 (zuniq _ h0 _ h2 h)
  · exact n12 (zuniq _ h1 _ h2 h)

end OMA.P_mo_206554

theorem OMA.solution : type_of% @OMA.S_mo_206554.main := by
  refine ⟨3, OMA.P_mo_206554.E0, OMA.P_mo_206554.reg, ?_⟩
  rintro ⟨M, hM, hreg⟩
  exact OMA.P_mo_206554.noPM M hM hreg
