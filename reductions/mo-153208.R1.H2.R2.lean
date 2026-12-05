import OMAReductions.R_mo_153208_R1

namespace OMA.R_mo_153208_R1_H2_R2

open OMA.S_mo_153208

def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ G H : SimpleGraph (Fin n),
    let extensions := fun (base : SimpleGraph (Fin n)) (size : ℕ) =>
      ∃ family : Fin size → SimpleGraph (Fin n),
        Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
        ∀ index, (family index).edgeSet.ncard = base.edgeSet.ncard + 1 ∧ Sub base (family index)
    G.edgeSet.ncard = H.edgeSet.ncard → G.edgeSet.ncard ≤ 3 →
    (∀ probe : SimpleGraph (Fin n), probe.edgeSet.ncard < G.edgeSet.ncard →
      (Sub probe G ↔ Sub probe H)) →
    (∀ size : ℕ, extensions G size ↔ extensions H size) → Nonempty (G ≃g H)

def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ G H : SimpleGraph (Fin n),
    G.edgeSet.ncard = H.edgeSet.ncard → 4 ≤ G.edgeSet.ncard →
    G.edgeSet.ncard ≤ Gᶜ.edgeSet.ncard →
    (∀ probe : SimpleGraph (Fin n), probe.edgeSet.ncard < G.edgeSet.ncard →
      (Sub probe G ↔ Sub probe H) ∧ (Sub probe Gᶜ ↔ Sub probe Hᶜ)) → Nonempty (G ≃g H)

theorem subIso {n : ℕ} {G H G' H' : SimpleGraph (Fin n)}
    (left : G ≃g G') (right : H ≃g H') : Sub G H ↔ Sub G' H' := by
  constructor
  · rintro ⟨embedding, injective⟩
    exact ⟨right.toHom.comp (embedding.comp left.symm.toHom),
      right.injective.comp (injective.comp left.symm.injective)⟩
  · rintro ⟨embedding, injective⟩
    exact ⟨right.symm.toHom.comp (embedding.comp left.toHom),
      right.symm.injective.comp (injective.comp left.injective)⟩

theorem reverseSub {n : ℕ} {G H : SimpleGraph (Fin n)} (sub : Sub G H) : Sub Hᶜ Gᶜ := by
  classical
  obtain ⟨embedding, injective⟩ := sub
  let perm := Equiv.ofBijective embedding injective.bijective_of_finite
  refine ⟨⟨perm.symm, ?_⟩, perm.symm.injective⟩
  intro left right adjacent
  obtain ⟨distinct, absent⟩ := (SimpleGraph.compl_adj H left right).mp adjacent
  refine (SimpleGraph.compl_adj G _ _).mpr ⟨fun equal => distinct (perm.symm.injective equal), ?_⟩
  intro edge
  have mapped : H.Adj (perm (perm.symm left)) (perm (perm.symm right)) := embedding.map_rel' edge
  exact absent (by simpa only [Equiv.apply_symm_apply] using mapped)

theorem subComplement {n : ℕ} (G H : SimpleGraph (Fin n)) : Sub G H ↔ Sub Hᶜ Gᶜ :=
  ⟨reverseSub, fun sub => by simpa only [compl_compl] using reverseSub sub⟩

theorem isoComplement {n : ℕ} {G H : SimpleGraph (Fin n)}
    (iso : Nonempty (G ≃g H)) : Nonempty (Gᶜ ≃g Hᶜ) := by
  obtain ⟨equiv⟩ := iso
  refine ⟨{ toEquiv := equiv.toEquiv, map_rel_iff' := ?_ }⟩
  intro left right
  change Hᶜ.Adj (equiv left) (equiv right) ↔ Gᶜ.Adj left right
  simp only [SimpleGraph.compl_adj, ne_eq, equiv.injective.eq_iff, equiv.map_rel_iff]

theorem rankSum {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard + Gᶜ.edgeSet.ncard = (⊤ : SimpleGraph (Fin n)).edgeSet.ncard := by
  rw [← Set.ncard_union_eq (SimpleGraph.disjoint_edgeSet.mpr disjoint_compl_right),
    ← SimpleGraph.edgeSet_sup, sup_compl_eq_top]

theorem extensionInvariant {n : ℕ} (transform : SimpleGraph (Fin n) → SimpleGraph (Fin n))
    (order : ∀ G H, Sub G H ↔ Sub (transform G) (transform H))
    (hits : ∀ H : SimpleGraph (Fin n), ∃ G, Nonempty (transform G ≃g H))
    (rank : ∀ G, (transform G).edgeSet.ncard = G.edgeSet.ncard)
    (base : SimpleGraph (Fin n)) (size : ℕ) :
    let extensions := fun (graph : SimpleGraph (Fin n)) =>
      ∃ family : Fin size → SimpleGraph (Fin n),
        Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
        ∀ index, (family index).edgeSet.ncard = graph.edgeSet.ncard + 1 ∧ Sub graph (family index)
    extensions base ↔ extensions (transform base) := by
  classical
  constructor
  · rintro ⟨family, separate, covers⟩
    refine ⟨fun index => transform (family index), ?_, ?_⟩
    · intro left right different sub
      exact separate different ((order _ _).mpr sub)
    · intro index
      exact ⟨by rw [rank, rank, (covers index).1], (order _ _).mp (covers index).2⟩
  · rintro ⟨family, separate, covers⟩
    choose preimage identification using hits
    let back := fun index => preimage (family index)
    let equiv := fun index => (identification (family index)).some
    refine ⟨back, ?_, ?_⟩
    · intro left right different sub
      exact separate different ((subIso (equiv left) (equiv right)).mp ((order _ _).mp sub))
    · intro index
      have card := Set.ncard_congr' (equiv index).mapEdgeSet
      have image : Sub (transform base) (transform (back index)) :=
        (subIso (.refl : transform base ≃g transform base) (equiv index)).mpr (covers index).2
      exact ⟨(rank (back index)).symm.trans (card.trans ((covers index).1.trans (by rw [rank]))),
        (order _ _).mpr image⟩

theorem sparseFixed (small : H1) (reconstruct : H2) {n : ℕ} (vertices : 5 ≤ n)
    (transform : SimpleGraph (Fin n) → SimpleGraph (Fin n))
    (order : ∀ G H, Sub G H ↔ Sub (transform G) (transform H))
    (hits : ∀ H : SimpleGraph (Fin n), ∃ G, Nonempty (transform G ≃g H))
    (rank : ∀ G, (transform G).edgeSet.ncard = G.edgeSet.ncard)
    (G : SimpleGraph (Fin n)) (sparse : G.edgeSet.ncard ≤ Gᶜ.edgeSet.ncard)
    (outside : ∀ probe : SimpleGraph (Fin n), probe.edgeSet.ncard < G.edgeSet.ncard →
      Nonempty (transform probe ≃g probe) ∧ Nonempty (transform (probeᶜ) ≃g probeᶜ)) :
    Nonempty (transform G ≃g G) := by
  classical
  have lower (probe : SimpleGraph (Fin n)) (fewer : probe.edgeSet.ncard < G.edgeSet.ncard) :
      Sub probe G ↔ Sub probe (transform G) :=
    (order probe G).trans (subIso (outside probe fewer).1.some (.refl : transform G ≃g transform G))
  by_cases tiny : G.edgeSet.ncard ≤ 3
  · exact ⟨(small n vertices G (transform G) (rank G).symm tiny lower
      (extensionInvariant transform order hits rank G)).some.symm⟩
  · apply Nonempty.map (fun equiv : G ≃g transform G => equiv.symm)
    apply reconstruct n vertices G (transform G) (rank G).symm (by omega) sparse
    intro probe fewer
    refine ⟨lower probe fewer, ?_⟩
    have upper : Sub G probeᶜ ↔ Sub (transform G) probeᶜ :=
      (order G probeᶜ).trans (subIso (.refl : transform G ≃g transform G) (outside probe fewer).2.some)
    calc
      Sub probe Gᶜ ↔ Sub G probeᶜ := by simpa only [compl_compl] using subComplement probe Gᶜ
      _ ↔ Sub (transform G) probeᶜ := upper
      _ ↔ Sub probe (transform G)ᶜ := by simpa only [compl_compl] using subComplement (transform G) probeᶜ

theorem main : H1 → H2 → OMA.R_mo_153208_R1.H2 := by
  classical
  intro small reconstruct n vertices
  let depth := fun graph : SimpleGraph (Fin n) => min graph.edgeSet.ncard graphᶜ.edgeSet.ncard
  have layer : ∀ radius : ℕ, ∀ transform : SimpleGraph (Fin n) → SimpleGraph (Fin n),
      (∀ G H, Sub G H ↔ Sub (transform G) (transform H)) →
      (∀ H : SimpleGraph (Fin n), ∃ G, Nonempty (transform G ≃g H)) →
      (∀ G, (transform G).edgeSet.ncard = G.edgeSet.ncard) →
      ∀ G, depth G = radius → Nonempty (transform G ≃g G) := by
    intro radius
    induction radius using Nat.strong_induction_on with
    | h radius previous =>
      have solveSparse (transform : SimpleGraph (Fin n) → SimpleGraph (Fin n))
          (order : ∀ G H, Sub G H ↔ Sub (transform G) (transform H))
          (hits : ∀ H : SimpleGraph (Fin n), ∃ G, Nonempty (transform G ≃g H))
          (rank : ∀ G, (transform G).edgeSet.ncard = G.edgeSet.ncard)
          (G : SimpleGraph (Fin n)) (edgeLayer : G.edgeSet.ncard = radius)
          (sparse : G.edgeSet.ncard ≤ Gᶜ.edgeSet.ncard) : Nonempty (transform G ≃g G) := by
        apply sparseFixed small reconstruct vertices transform order hits rank G sparse
        intro probe fewer
        rw [edgeLayer] at fewer
        have low : depth probe < radius := lt_of_le_of_lt (min_le_left _ _) fewer
        have high : depth probeᶜ < radius := by
          simpa only [depth, compl_compl] using lt_of_le_of_lt (min_le_right probeᶜ.edgeSet.ncard _) fewer
        exact ⟨previous _ low transform order hits rank probe rfl,
          previous _ high transform order hits rank probeᶜ rfl⟩
      intro transform order hits rank G edgeLayer
      by_cases sparse : G.edgeSet.ncard ≤ Gᶜ.edgeSet.ncard
      · exact solveSparse transform order hits rank G (by simpa only [depth, min_eq_left sparse] using edgeLayer) sparse
      · let dual := fun graph : SimpleGraph (Fin n) => (transform graphᶜ)ᶜ
        have dualOrder (left right : SimpleGraph (Fin n)) : Sub left right ↔ Sub (dual left) (dual right) :=
          (subComplement left right).trans ((order rightᶜ leftᶜ).trans (subComplement _ _))
        have dualHits (target : SimpleGraph (Fin n)) : ∃ source, Nonempty (dual source ≃g target) := by
          obtain ⟨source, iso⟩ := hits targetᶜ
          exact ⟨sourceᶜ, by simpa only [dual, compl_compl] using isoComplement iso⟩
        have dualRank (graph : SimpleGraph (Fin n)) : (dual graph).edgeSet.ncard = graph.edgeSet.ncard := by
          have first := rankSum (transform graphᶜ)
          rw [rank] at first
          have second := rankSum graph
          dsimp [dual]
          omega
        have other : Gᶜ.edgeSet.ncard ≤ G.edgeSet.ncard := by omega
        have solved := solveSparse dual dualOrder dualHits dualRank Gᶜ
          (by simpa only [depth, min_eq_right other] using edgeLayer)
          (by simpa only [compl_compl] using other)
        simpa only [dual, compl_compl] using isoComplement solved
  intro transform order hits rank G
  exact layer (depth G) transform order hits rank G rfl

end OMA.R_mo_153208_R1_H2_R2
