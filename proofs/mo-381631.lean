import OMAStatements.S_mo_381631
import Mathlib
namespace OMA.S_mo_381631

def mk5 (l : List (ℕ × ℕ)) : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel (fun u v => (u.val, v.val) ∈ l)

instance (l : List (ℕ × ℕ)) : DecidableRel (mk5 l).Adj := by
  unfold mk5; infer_instance

lemma hd (l : List (ℕ × ℕ)) (d : Fin 5 → ℕ)
    (h : ∀ v, (Finset.univ.filter (fun w => (mk5 l).Adj v w)).card = d v) :
    HasDegrees (mk5 l) d :=
  fun v => ⟨Finset.univ.filter (fun w => (mk5 l).Adj v w), by simp, h v⟩

end OMA.S_mo_381631

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381631.main) := by
  intro H
  obtain ⟨Ga, Gb, hd', ha, hb⟩ := H 5 ![2,1,1,0,0] ![1,3,0,2,2]
    ⟨OMA.S_mo_381631.mk5 [(0,1),(0,2)], OMA.S_mo_381631.hd _ _ (by decide)⟩
    ⟨OMA.S_mo_381631.mk5 [(0,1),(1,3),(1,4),(3,4)], OMA.S_mo_381631.hd _ _ (by decide)⟩
    ⟨OMA.S_mo_381631.mk5 [(0,1),(0,3),(0,4),(1,2),(1,3),(1,4)], OMA.S_mo_381631.hd _ _ (by decide)⟩
  have z : ∀ (G : SimpleGraph (Fin 5)) (d : Fin 5 → ℕ), OMA.S_mo_381631.HasDegrees G d → ∀ v, d v = 0 → ∀ w, ¬ G.Adj v w := by
    intro G d h v hv w hw
    obtain ⟨s, hs, hc⟩ := h v
    rw [hv, Finset.card_eq_zero] at hc
    have := (hs w).2 hw
    simp [hc] at this
  have h1 : Ga.Adj 0 1 := by
    by_contra hn
    obtain ⟨s, hs, hc⟩ := ha 0
    have : s ⊆ {2} := by
      intro w hw
      have hA := (hs w).1 hw
      simp only [Finset.mem_singleton]
      fin_cases w
      · exact absurd hA (Ga.loopless.irrefl 0)
      · exact absurd hA hn
      · rfl
      · exact absurd hA.symm (z Ga _ ha 3 (by decide) 0)
      · exact absurd hA.symm (z Ga _ ha 4 (by decide) 0)
    have := Finset.card_le_card this
    simp at hc this
    omega
  have h2 : Gb.Adj 1 0 := by
    by_contra hn
    obtain ⟨s, hs, hc⟩ := hb 1
    have : s ⊆ {3, 4} := by
      intro w hw
      have hA := (hs w).1 hw
      simp only [Finset.mem_insert, Finset.mem_singleton]
      fin_cases w
      · exact absurd hA hn
      · exact absurd hA (Gb.loopless.irrefl 1)
      · exact absurd hA.symm (z Gb _ hb 2 (by decide) 1)
      · simp
      · simp
    have := Finset.card_le_card this
    have h34 : ({3, 4} : Finset (Fin 5)).card = 2 := by decide
    simp at hc
    omega
  have e : Ga ⊓ Gb = ⊥ := disjoint_iff.1 hd'
  have : (Ga ⊓ Gb).Adj 0 1 := (SimpleGraph.inf_adj _ _ _ _).2 ⟨h1, h2.symm⟩
  rw [e] at this
  exact this
