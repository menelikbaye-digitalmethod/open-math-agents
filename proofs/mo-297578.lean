import OMAStatements.S_mo_297578
import Mathlib

-- Problem: 2,3-flows on 4-edge-connected graphs
-- Counterexample: the 5-regular multigraph on {0,1,2,3} with edge multiplicities
-- 01:1, 02:1, 03:3, 12:3, 13:1, 23:1 (4-edge-connected, by decide).
-- Reduce a flow mod 5: values 2, -2, 3, -3 become 2 or 3, so only 2^10 residue patterns remain,
-- and none is conservative at every vertex (kernel check).

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297578.main) := by
  intro h
  let t : Fin 10 → Fin 4 := ![0, 0, 0, 0, 0, 1, 1, 1, 1, 2]
  let d : Fin 10 → Fin 4 := ![1, 2, 3, 3, 3, 2, 2, 2, 3, 3]
  obtain ⟨f, hf, hb⟩ := h (Fin 4) (Fin 10) t d (by decide) (by unfold OMA.S_mo_297578.FourEdgeConnected; decide)
  have key : ∀ r : Fin 10 → Bool, ∃ v, ∑ e, ((if t e = v then (if r e then (2 : ZMod 5) else 3)
      else 0) - (if d e = v then (if r e then (2 : ZMod 5) else 3) else 0)) ≠ 0 := by
    decide +kernel
  have c : ∀ e, ((f e : ℤ) : ZMod 5) = if decide (((f e : ℤ) : ZMod 5) = 2) = true then 2 else 3 :=
    fun e => by rcases hf e with h | h | h | h <;> rw [h] <;> decide
  obtain ⟨v, hv⟩ := key fun e => decide (((f e : ℤ) : ZMod 5) = 2)
  apply hv
  have := congrArg (Int.cast : ℤ → ZMod 5) (hb v)
  push_cast at this
  simp only [← c]
  exact this
