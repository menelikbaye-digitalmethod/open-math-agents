import OMAStatements.S_mo_419579
import Mathlib

/-!
MathOverflow 419579. A list is a deletion order of `s` exactly when it has no repetition, its
set of entries is `s`, and it is valid. For nonempty `s` such a list is `v :: vs` with `v ∈ s` and
`vs` a deletion order of `s.erase v`, and it exists only if the induced graph on `s` is connected.
So the counts satisfy the recurrence; since the recurrence expresses the value at `s` through
values at proper subsets, it has only one solution. For the parity: a one-element set has exactly
one order, so a connected two-element set has two, and for larger sets every term of the
recurrence is even by induction.
-/

namespace OMA.MO419579

open OMA.S_mo_419579

variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

lemma mem_orders (s : Finset V) (l : List V) :
    l ∈ deletionOrders G s ↔ l.Nodup ∧ l.toFinset = s ∧ ValidDeletionOrder G l := by
  classical
  unfold deletionOrders
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
  constructor
  · rintro ⟨hp, hv⟩
    refine ⟨(hp.nodup_iff).mpr (Finset.nodup_toList s), ?_, hv⟩
    rw [List.toFinset_eq_of_perm _ _ hp, Finset.toList_toFinset]
  · rintro ⟨hn, hf, hv⟩
    refine ⟨List.perm_of_nodup_nodup_toFinset_eq hn (Finset.nodup_toList s) ?_, hv⟩
    rw [hf, Finset.toList_toFinset]

lemma valid_cons (v : V) (vs : List V) :
    ValidDeletionOrder G (v :: vs) ↔
      (G.induce (↑(v :: vs).toFinset : Set V)).Connected ∧ ValidDeletionOrder G vs := Iff.rfl

lemma orders_empty : deletionOrders G (∅ : Finset V) = {[]} := by
  ext l
  rw [mem_orders, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hf, _⟩
    exact (List.toFinset_eq_empty_iff l).mp hf
  · rintro rfl
    exact ⟨List.nodup_nil, rfl, trivial⟩

lemma orders_cons_iff (s : Finset V) (hs : s ≠ ∅) (l : List V) :
    l ∈ deletionOrders G s ↔ (G.induce (↑s : Set V)).Connected ∧
      ∃ v ∈ s, ∃ vs ∈ deletionOrders G (s.erase v), l = v :: vs := by
  rw [mem_orders]
  constructor
  · rintro ⟨hn, hf, hv⟩
    cases l with
    | nil =>
      exfalso
      apply hs
      rw [← hf]
      rfl
    | cons v vs =>
      rw [valid_cons] at hv
      rw [List.nodup_cons] at hn
      have hvs : v ∈ s := by
        rw [← hf]
        simp
      have hnot : v ∉ vs.toFinset := fun h => hn.1 (List.mem_toFinset.mp h)
      have hfe : vs.toFinset = s.erase v := by
        rw [← hf, List.toFinset_cons, Finset.erase_insert hnot]
      refine ⟨by rw [← hf]; exact hv.1, v, hvs, vs, ?_, rfl⟩
      rw [mem_orders]
      exact ⟨hn.2, hfe, hv.2⟩
  · rintro ⟨hc, v, hvs, vs, hmem, rfl⟩
    rw [mem_orders] at hmem
    obtain ⟨hn, hfe, hv⟩ := hmem
    have hnot : v ∉ vs := by
      intro h
      have h1 : v ∈ vs.toFinset := List.mem_toFinset.mpr h
      rw [hfe] at h1
      simp at h1
    have hf : (v :: vs).toFinset = s := by
      rw [List.toFinset_cons, hfe, Finset.insert_erase hvs]
    refine ⟨List.nodup_cons.mpr ⟨hnot, hn⟩, hf, ?_⟩
    rw [valid_cons, hf]
    exact ⟨hc, hv⟩

lemma c_rec (s : Finset V) :
    (deletionOrders G s).card = deletionStep G (fun t => (deletionOrders G t).card) s := by
  classical
  unfold deletionStep
  by_cases hs : s = ∅
  · subst hs
    rw [if_pos rfl, orders_empty, Finset.card_singleton]
  · rw [if_neg hs]
    by_cases hc : (G.induce (↑s : Set V)).Connected
    · rw [if_pos hc]
      have heq : deletionOrders G s =
          s.biUnion (fun v => (deletionOrders G (s.erase v)).image (List.cons v)) := by
        ext l
        rw [orders_cons_iff G s hs, Finset.mem_biUnion]
        constructor
        · rintro ⟨_, v, hv, vs, hvs, rfl⟩
          exact ⟨v, hv, Finset.mem_image.mpr ⟨vs, hvs, rfl⟩⟩
        · rintro ⟨v, hv, hl⟩
          obtain ⟨vs, hvs, rfl⟩ := Finset.mem_image.mp hl
          exact ⟨hc, v, hv, vs, hvs, rfl⟩
      rw [heq, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro v _
        exact Finset.card_image_of_injective _ (List.cons_injective)
      · intro v _ w _ hvw
        show Disjoint ((deletionOrders G (s.erase v)).image (List.cons v))
          ((deletionOrders G (s.erase w)).image (List.cons w))
        rw [Finset.disjoint_left]
        intro l hl1 hl2
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hl1
        obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hl2
        exact hvw (List.cons.inj hb).1.symm
    · rw [if_neg hc, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro l hl
      rw [orders_cons_iff G s hs] at hl
      exact hc hl.1

lemma conn_single (v : V) : (G.induce (↑({v} : Finset V) : Set V)).Connected := by
  haveI : Nonempty (↑(↑({v} : Finset V) : Set V)) := ⟨⟨v, by simp⟩⟩
  refine ⟨fun a b => ?_⟩
  have hab : a = b := by
    apply Subtype.ext
    have ha := a.2
    have hb := b.2
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    rw [ha, hb]
  rw [hab]

lemma c_single (t : Finset V) (ht : t.card = 1) : (deletionOrders G t).card = 1 := by
  classical
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp ht
  rw [c_rec]
  unfold deletionStep
  rw [if_neg (Finset.singleton_ne_empty v), if_pos (conn_single G v), Finset.sum_singleton,
    Finset.erase_singleton]
  show (deletionOrders G (∅ : Finset V)).card = 1
  rw [orders_empty, Finset.card_singleton]

end OMA.MO419579

open OMA.S_mo_419579 OMA.MO419579 in
theorem OMA.solution : type_of% @OMA.S_mo_419579.main := by
  intro V _ G
  have hrec := c_rec G
  have huniq : ∀ f : Finset V → ℕ, (∀ s, f s = deletionStep G f s) →
      ∀ s, f s = (deletionOrders G s).card := by
    intro f hf s
    induction s using Finset.strongInduction with
    | H s ih =>
      classical
      rw [hf s, hrec s]
      unfold deletionStep
      by_cases hs : s = ∅
      · rw [if_pos hs, if_pos hs]
      · rw [if_neg hs, if_neg hs]
        by_cases hc : (G.induce (↑s : Set V)).Connected
        · rw [if_pos hc, if_pos hc]
          apply Finset.sum_congr rfl
          intro v hv
          exact ih (s.erase v) (Finset.erase_ssubset hv)
        · rw [if_neg hc, if_neg hc]
  refine ⟨?_, ?_⟩
  · intro f
    constructor
    · intro hf
      funext s
      exact huniq f hf s
    · rintro rfl s
      exact hrec s
  · intro s
    induction s using Finset.strongInduction with
    | H s ih =>
      classical
      intro h2
      rw [hrec s]
      unfold deletionStep
      have hs : s ≠ ∅ := by
        intro h
        rw [h] at h2
        simp at h2
      rw [if_neg hs]
      by_cases hc : (G.induce (↑s : Set V)).Connected
      · rw [if_pos hc]
        rcases Nat.lt_or_ge s.card 3 with h3 | h3
        · have hcard : s.card = 2 := by omega
          have hterm : ∀ v ∈ s, (deletionOrders G (s.erase v)).card = 1 := by
            intro v hv
            apply c_single
            rw [Finset.card_erase_of_mem hv]
            omega
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard]
          decide
        · apply Finset.even_sum
          intro v hv
          apply ih (s.erase v) (Finset.erase_ssubset hv)
          rw [Finset.card_erase_of_mem hv]
          omega
      · rw [if_neg hc]
        exact Even.zero
