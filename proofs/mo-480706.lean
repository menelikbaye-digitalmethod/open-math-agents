import OMAStatements.S_mo_480706
import Mathlib

namespace OMA.W222b

variable {V : Type} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (dest : V)

def paths : ℕ → V → Finset V → Finset (List V)
  | 0, u, _ => if u = dest then {[]} else ∅
  | k + 1, u, S => (S.filter (adj u)).biUnion
      (fun v => (paths k v (S.erase v)).map ⟨List.cons v, List.cons_injective⟩)

theorem card_paths : ∀ k u S, (paths adj dest k u S).card =
    OMA.S_mo_480706.continuations adj dest k u S
  | 0, u, S => by
    simp only [paths, OMA.S_mo_480706.continuations]
    split_ifs <;> simp
  | k + 1, u, S => by
    simp only [paths, OMA.S_mo_480706.continuations]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.card_map, card_paths k]
    · intro v _ w _ hvw
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro l hl hl'
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hl hl'
      obtain ⟨a, -, rfl⟩ := hl
      obtain ⟨b, -, hb⟩ := hl'
      exact hvw (List.cons.inj hb).1.symm

def P (k : ℕ) (u : V) (S : Finset V) (l : List V) : Prop :=
  l.length = k ∧ l.Nodup ∧ (∀ x ∈ l, x ∈ S) ∧ (u :: l).IsChain adj ∧ l.getLastD u = dest

theorem mem_paths : ∀ k u S l, l ∈ paths adj dest k u S ↔ P adj dest k u S l
  | 0, u, S, l => by
    simp only [paths, P]
    split_ifs with h
    · constructor
      · intro hl; simp at hl; subst hl; simp [h]
      · rintro ⟨hl, -⟩; simp [List.length_eq_zero_iff.mp hl]
    · simp only [Finset.notMem_empty, false_iff]
      rintro ⟨hl, -, -, -, hd⟩
      rw [List.length_eq_zero_iff.mp hl] at hd
      exact h (by simpa using hd)
  | k + 1, u, S, l => by
    simp only [paths, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_map,
      Function.Embedding.coeFn_mk, mem_paths k, P]
    constructor
    · rintro ⟨v, ⟨hvS, huv⟩, l', ⟨hlen, hnd, hS, hch, hd⟩, rfl⟩
      refine ⟨by simp [hlen], ?_, ?_, ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨fun hv => ?_, hnd⟩
        have := hS v hv
        simp at this
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hvS
        · exact Finset.mem_of_mem_erase (hS x hx)
      · exact List.IsChain.cons_cons huv hch
      · rw [List.getLastD_cons]; exact hd
    · rintro ⟨hlen, hnd, hS, hch, hd⟩
      cases l with
      | nil => simp at hlen
      | cons v l' =>
        refine ⟨v, ⟨hS v (by simp), ?_⟩, l', ⟨by simpa using hlen, ?_, ?_, ?_, ?_⟩, rfl⟩
        · exact (List.isChain_cons_cons.mp hch).1
        · exact (List.nodup_cons.mp hnd).2
        · intro x hx
          refine Finset.mem_erase.mpr ⟨?_, hS x (by simp [hx])⟩
          rintro rfl
          exact (List.nodup_cons.mp hnd).1 hx
        · exact (List.isChain_cons_cons.mp hch).2
        · rw [List.getLastD_cons] at hd; exact hd

end OMA.W222b

theorem OMA.solution : type_of% @OMA.S_mo_480706.main := by
  intro n _
  rw [← OMA.W222b.card_paths, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquivRight (fun l => ?_))
  rw [OMA.W222b.mem_paths, OMA.W222b.P, List.getLastD_cons, List.nodup_cons]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
    exact ⟨h1, h3, fun x hx hx0 => h2 (hx0 ▸ hx), h4, h5⟩
  · rintro ⟨h1, h3, h2, h4, h5⟩
    exact ⟨h1, ⟨fun h0 => h2 _ h0 rfl, h3⟩, h4, h5⟩

