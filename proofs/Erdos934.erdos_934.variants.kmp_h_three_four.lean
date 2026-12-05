import FormalConjectures.ErdosProblems.«934»

/-! Lower bound 71 for `h 3 4` via the odd graph O4 = KG(7,3) of Kumar, Mohar and Pragada.

Reused from the incumbent proof (credit: @Genbox): the overall plan (`le_csInf` with a crude finite
bound for nonemptiness, and KG(7,3) on `Fin 35` as witness via `fromRel` on 7-bit masks), reading
distance at least 3 through `two_lt_edist_iff`, kernel-decided 4-regularity with the handshake lemma
for the 70 edges, the criterion that two triples are at distance 3 exactly when they share one
element (a kernel-decided vertex-pair check), the kernel-decided check that no edge pair has all
four endpoint pairs far, and the biUnion ball count leaving an edge outside.

New here: the masks are the mod-127 rotations of five base triples, replacing the table of 35;
the mask criterion is `M a &&& M b ∣ 64`, replacing the Boolean search; distance at least 3 is stated
as disjointness of closed neighbourhoods; and the count is a single lemma for closed neighbourhoods
iterated four times from one vertex (at most 5^4 edges, so 626), with no incidence sets, degree
conversions or radius-two neighbourhood sets. -/

open SimpleGraph Finset

theorem t {V} {G : SimpleGraph V} {a b} : 3 ≤ G.edist a b ↔ ∀ c, c = a ∨ G.Adj a c → ¬(c = b ∨ G.Adj b c) := by
  rw [← two_add_one_eq_three (R := ℕ∞), ENat.add_one_le_iff (by simp), two_lt_edist_iff]
  simp [Set.ext_iff, mem_commonNeighbors]
  grind [adj_comm]

def M (i : ℕ) := [7, 11, 19, 21, 35][i % 5]! * 2 ^ (i % 7) % 127

abbrev K : SimpleGraph (Fin 35) := .fromRel fun i j => M i &&& M j = 0

theorem OMA.solution : type_of% @Erdos934.erdos_934.variants.kmp_h_three_four := by
  refine le_csInf ⟨626, fun n G d e => ?_⟩ fun m h => not_lt.1 fun l => ?_
  · classical
    choose C c m using fun a => show ∃ s : Finset _, #s ≤ 5 ∧ ∀ b, b = a ∨ G.Adj a b → b ∈ s from
      ⟨(insert a (G.neighborSet a)).toFinset, (Set.ncard_eq_toFinset_card' _).ge.trans
        ((Set.ncard_insert_le ..).trans (Nat.succ_le_succ (d a))), by simp⟩
    have q {α} [DecidableEq α] {k} {t : Fin n → Finset α} (h : ∀ a, #(t a) ≤ k) a : #((C a).biUnion t) ≤ 5 * k :=
      (card_biUnion_le_card_mul _ _ _ fun a _ => h a).trans (Nat.mul_le_mul_right _ (c a))
    obtain ⟨⟨⟨u, v⟩⟩, i⟩ := G.edgeSet.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨⟨⟨w, x⟩⟩, j, z⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (t := G.edgeSet)
      (s := (C u).biUnion fun a => (C a).biUnion fun c => (C c).biUnion fun b => (C b).image (s(b, ·))) (by
        rw [Set.ncard_coe_finset]
        exact (q (q (q fun _ => card_image_le.trans (c _))) u).trans_lt e)
    refine ⟨u, v, w, x, i, j, fun a A b B => t.2 fun c f g => ?_⟩
    simp at z A B
    have i : G.Adj u v := i
    have j : G.Adj w x := j
    have := z a (m _ _ (by grind)) c (m _ _ f) b (m _ _ (by grind [adj_comm]))
    grind [adj_comm]
  · have d : ∀ v, K.degree v = 4 := by decide +kernel
    have e := K.sum_degrees_eq_twice_card_edges
    simp [d] at e
    obtain ⟨u, v, w, x, p, q, r⟩ := h 35 K (fun v => (Set.ncard_eq_toFinset_card' _).trans_le (d v).le)
      ((by omega : m ≤ #K.edgeFinset).trans (Set.ncard_eq_toFinset_card' _).ge)
    have f {a b} (h : 3 ≤ K.edist a b) : M a &&& M b ∣ 64 :=
      (by decide +kernel : ∀ a b, (∀ c, c = a ∨ K.Adj a c → ¬(c = b ∨ K.Adj b c)) → M a &&& M b ∣ 64) a b (t.1 h)
    simp at r
    exact (by decide +kernel : ∀ u v, K.Adj u v → ∀ w : Fin 35, M u &&& M w ∣ 64 → M v &&& M w ∣ 64 →
      ∀ x, K.Adj w x → M u &&& M x ∣ 64 → ¬M v &&& M x ∣ 64)
      u v p w (f r.1.1) (f r.2.1) x q (f r.1.2) (f r.2.2)
