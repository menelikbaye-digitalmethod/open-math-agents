import FormalConjectures.Wikipedia.RamseyNumbers

/-!
The 101-vertex Paley graph used by Kalbfleisch, *Chromatic Graphs and Ramsey's
Theorem* (1966). See Rowley, https://ajc.maths.uq.edu.au/pdf/68/ajc_v68_p385.pdf.

The previous formalization, shortened in Left to Solve PR #62216, checks cliques
through a fixed vertex in each color. An affine normalization of two vertices
sends either color of clique to a Paley clique containing 0 and 1. The remaining
finite certificate checks the four-element subsets of their 24 common neighbors.
-/

open SimpleGraph Finset

namespace OMA.Paley101

private def res (x : Fin 101) := Nat.testBit 1550432784880709368503235994226 x.val

set_option maxHeartbeats 2000000 in
private def paley : SimpleGraph (Fin 101) where
  Adj x y := res (y - x) = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

local instance : DecidableRel paley.Adj := fun _ _ => inferInstanceAs (Decidable (res _ = true))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private lemma scale : ∀ d : Fin 101, d ≠ 0 → ∃ k, d * k = 1 ∧
    ∀ t, t ≠ 0 → res t = res d → res (t * k) = true := by decide +kernel

private def common := univ.filter fun x => paley.Adj 0 x ∧ paley.Adj 1 x

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private lemma cert :
    ((common.powersetCard 4).filter (paley.IsNClique 4)) = ∅ := by
  decide +kernel

private lemma free (G : SimpleGraph (Fin 101)) (c : Bool)
    (hc : ∀ ⦃x y⦄, G.Adj x y → res (y - x) = c) : G.CliqueFree 6 := by
  intro s h
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (h.card_eq ▸ (by decide : 1 < 6))
  obtain ⟨k, hk, hres⟩ := scale (b - a) (sub_ne_zero.mpr hab.symm)
  let f : Fin 101 ↪ Fin 101 := ⟨fun x => (x - a) * k, by
    intro x y hxy
    have hinv : k * (b - a) = 1 := (mul_comm _ _).trans hk
    simpa only [mul_assoc, hinv, mul_one, sub_left_inj] using
      congrArg (fun z : Fin 101 => z * (b - a)) hxy⟩
  have hm : G.map f ≤ paley := by
    intro u v h'
    obtain ⟨x, y, hxy, rfl, rfl⟩ := (map_adj f G u v).mp h'
    change res ((y - a) * k - (x - a) * k) = true
    rw [← sub_mul, sub_sub_sub_cancel_right]
    exact hres _ (sub_ne_zero.mpr hxy.ne.symm) ((hc hxy).trans (hc (h.isClique ha hb hab)).symm)
  have ht := h.map.mono hm
  have h0 : 0 ∈ s.map f := mem_map.mpr ⟨a, ha, by
    change (a - a) * k = 0
    simp⟩
  have h1 : 1 ∈ (s.map f).erase 0 := mem_erase.mpr ⟨by decide, mem_map.mpr ⟨b, hb, hk⟩⟩
  have hz := (ht.erase_of_mem h0).erase_of_mem h1
  refine filter_eq_empty_iff.mp cert (mem_powersetCard.mpr ⟨?_, hz.card_eq⟩) hz
  intro x hx
  obtain ⟨hx1, hx⟩ := mem_erase.mp hx
  obtain ⟨hx0, hx⟩ := mem_erase.mp hx
  exact mem_filter.mpr ⟨mem_univ _, ht.isClique h0 hx hx0.symm,
    ht.isClique (mem_of_mem_erase h1) hx hx1.symm⟩

end OMA.Paley101

open OMA.Paley101 in
theorem OMA.solution : type_of% @RamseyNumbers.ramsey_number_six_six_lower_bound :=
  ⟨paley, free paley true (fun _ _ h => h),
    free paleyᶜ false (fun _ _ ⟨_, h⟩ => by
      simpa only [paley, Bool.not_eq_true] using h)⟩
