import OMAStatements.S_mo_498438
import Mathlib

open Finset OMA.S_mo_498438

-- Each component has eight vertices on each side. Remove four disjoint copies of K₂,₂.
private abbrev B := Bool × Fin 8
private abbrev V := Fin 4 × B

private def G : SimpleGraph V where
  Adj u v := u.1 = v.1 ∧ u.2.1 ≠ v.2.1 ∧ u.2.2.val / 2 ≠ v.2.2.val / 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.1 rfl⟩

private instance : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private def bit (z : Bool) : ℕ := if z then 1 else 0

set_option maxHeartbeats 4000000 in

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498438.main) := by
  intro h
  have deg : ∀ v, G.degree v = 6 := by decide +kernel
  have edges : G.edgeFinset.card = 192 := by
    have t := G.sum_degrees_eq_twice_card_edges
    simp [deg, V, B] at t
    omega
  obtain ⟨arc, ho, count⟩ := h V G 6 5 (by decide) (by decide) deg
    (fun v => v.2.1) (fun ⦃_ _⦄ e => e.2.1) (by decide +kernel)
  have off {u v : V} (ne : u.1 ≠ v.1) : arc u v = false := by
    cases e : arc u v
    · rfl
    · exact (ne (ho.support e).1).elim
  have inside (i : Fin 4) (v : B) :
      orientationInDegree arc (i,v) = ∑ u : B, bit (arc (i,u) (i,v)) := by
    rw [orientationInDegree, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · rfl
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro u _
      simp [off (u := (j,u)) (v := (i,v)) hj]
    · simp
  -- On an edge the two incidence indicators sum to one. On a nonedge both vanish.
  have pair (i : Fin 4) (u v : B) :
      bit (arc (i,u) (i,v)) + bit (arc (i,v) (i,u)) =
        if G.Adj (i,u) (i,v) then 1 else 0 := by
    by_cases e : G.Adj (i,u) (i,v)
    · have he := ho.alternate e
      cases h₁ : arc (i,u) (i,v) <;> cases h₂ : arc (i,v) (i,u) <;> simp_all [bit]
    · have he := @ho.support (i,u) (i,v)
      have hf := @ho.support (i,v) (i,u)
      cases h₁ : arc (i,u) (i,v) <;> cases h₂ : arc (i,v) (i,u) <;> simp_all [bit, G.adj_comm]
  let score (i : Fin 4) := ∑ v : B, if 5 ≤ orientationInDegree arc (i,v) then 1 else 0
  -- Forty-eight edges per component can fund at most nine indegrees of size five.
  have bound (i : Fin 4) : score i ≤ 9 := by
    let s := ∑ u : B, ∑ v : B, bit (arc (i,u) (i,v))
    have total : s + s = 96 := by
      change s + (∑ u : B, ∑ v : B, bit (arc (i,u) (i,v))) = 96
      rw [Finset.sum_comm]
      simp only [s, ← Finset.sum_add_distrib, pair]
      exact (show ∀ t : Fin 4, (∑ u : B, ∑ v : B, if G.Adj (t,u) (t,v) then 1 else 0) = 96 by decide +kernel) i
    have cap : 5 * score i ≤ s := by
      unfold score s
      rw [Finset.mul_sum, Finset.sum_comm]
      apply Finset.sum_le_sum
      intro v _
      rw [← inside]
      split_ifs <;> omega
    omega
  have lim := Finset.sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ => bound i)
  rw [Finset.card_filter, Fintype.sum_prod_type, edges] at count
  change (∑ i, score i) = 38 at count
  simp at lim
  omega


