import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R3
import Mathlib

/-!
# A Hall obstruction for rainbow linear forests

Apply Hall's marriage theorem to two copies of every colour. If all subfamilies expand
by a factor of two, the resulting rainbow matching works for every prescribed point.
In a minimal deficient subfamily of size `k`, deleting a colour leaves at least
`2(k-1)` points. Its union consequently has exactly `2k-2` or `2k-1` points.
In the first case every colour has zero private points, and in the second it has at
most one. The remaining hypotheses only concern families with one of these obstructions.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R3_H2_R1

open SimpleGraph

/-- A minimal deficient subfamily with one missing point. -/
def H1 : Prop :=
  ∀ (T B : Type) [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B] (A : T → Finset B),
    (∀ S : Finset B, (Finset.univ.filter (fun t : T => ((A t) \ S).card ≤ 1)).card ≤ S.card) →
    (∃ U : Finset T, U.Nonempty ∧ (U.biUnion A).card + 1 = 2 * U.card ∧
      (∀ W ⊂ U, 2 * W.card ≤ (W.biUnion A).card) ∧
      ∀ t ∈ U, ((A t) \ ((U.erase t).biUnion A)).card + 1 ≤ 2) → ∀ v : B,
    ∃ e : T → B × B,
      (∀ t, (e t).1 ∈ A t ∧ (e t).2 ∈ A t ∧ (e t).1 ≠ (e t).2) ∧
      Function.Injective (fun t => s((e t).1, (e t).2)) ∧
      (let G := fromRel (fun x y : B => ∃ t : T, e t = (x, y))
       G.IsAcyclic ∧
       (∀ x a b c, G.Adj x a → G.Adj x b → G.Adj x c → a = b ∨ a = c ∨ b = c) ∧
       (∀ a b, G.Adj v a → G.Adj v b → a = b))

/-- A minimal deficient subfamily with two missing points. -/
def H2 : Prop :=
  ∀ (T B : Type) [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B] (A : T → Finset B),
    (∀ S : Finset B, (Finset.univ.filter (fun t : T => ((A t) \ S).card ≤ 1)).card ≤ S.card) →
    (∃ U : Finset T, U.Nonempty ∧ (U.biUnion A).card + 2 = 2 * U.card ∧
      (∀ W ⊂ U, 2 * W.card ≤ (W.biUnion A).card) ∧
      ∀ t ∈ U, ((A t) \ ((U.erase t).biUnion A)).card + 2 ≤ 2) → ∀ v : B,
    ∃ e : T → B × B,
      (∀ t, (e t).1 ∈ A t ∧ (e t).2 ∈ A t ∧ (e t).1 ≠ (e t).2) ∧
      Function.Injective (fun t => s((e t).1, (e t).2)) ∧
      (let G := fromRel (fun x y : B => ∃ t : T, e t = (x, y))
       G.IsAcyclic ∧
       (∀ x a b c, G.Adj x a → G.Adj x b → G.Adj x c → a = b ∨ a = c ∨ b = c) ∧
       (∀ a b, G.Adj v a → G.Adj v b → a = b))

private theorem matching_acyclic {B : Type} (G : SimpleGraph B)
    (hn : ∀ x a b, G.Adj x a → G.Adj x b → a = b) : G.IsAcyclic := by
  intro u p hp
  have hlen := hp.three_le_length
  cases p with
  | nil => simp at hlen
  | @cons _ x _ h q =>
    cases q with
    | nil => simp at hlen
    | @cons _ y _ h' r =>
      have hy := hn x u y h.symm h'
      subst y
      have htrail := hp.isTrail.edges_nodup
      simp [Walk.edges_cons, Sym2.eq_swap] at htrail

theorem choice_of_double_hall {T B : Type} [Fintype T] [DecidableEq T] [DecidableEq B]
    (A : T → Finset B) (hall : ∀ U : Finset T, 2 * U.card ≤ (U.biUnion A).card)
    (v : B) : 
    ∃ e : T → B × B,
      (∀ t, (e t).1 ∈ A t ∧ (e t).2 ∈ A t ∧ (e t).1 ≠ (e t).2) ∧
      Function.Injective (fun t => s((e t).1, (e t).2)) ∧
      (let G := fromRel (fun x y : B => ∃ t : T, e t = (x, y))
       G.IsAcyclic ∧
       (∀ x a b c, G.Adj x a → G.Adj x b → G.Adj x c → a = b ∨ a = c ∨ b = c) ∧
       (∀ a b, G.Adj v a → G.Adj v b → a = b)) := by
  classical
  obtain ⟨f, hf, mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun p : T × Bool => A p.1)).mp (by
      intro Q
      let U := Q.image Prod.fst
      have hsub : Q ⊆ U ×ˢ (Finset.univ : Finset Bool) := by
        intro x hx
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_univ _⟩
      have hu : U.biUnion A = Q.biUnion (fun p => A p.1) := by
        ext b
        simp [U]
      calc
        Q.card ≤ (U ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_le_card hsub
        _ = 2 * U.card := by simp [Nat.mul_comm]
        _ ≤ _ := hu ▸ hall U)
  let e := fun t : T => (f (t, false), f (t, true))
  let G := fromRel (fun x y : B => ∃ t : T, e t = (x, y))
  have slots (x a : B) (ha : G.Adj x a) :
      ∃ t : T, ∃ b : Bool, f (t,b) = x ∧ f (t,!b) = a := by
    obtain ⟨_, ⟨t, h⟩ | ⟨t, h⟩⟩ := ha
    · exact ⟨t, false, congrArg Prod.fst h, congrArg Prod.snd h⟩
    · exact ⟨t, true, congrArg Prod.snd h, congrArg Prod.fst h⟩
  have unique (x a b : B) (ha : G.Adj x a) (hb : G.Adj x b) : a = b := by
    obtain ⟨t, i, h, h'⟩ := slots x a ha
    obtain ⟨s, j, k, k'⟩ := slots x b hb
    have heq := hf (h.trans k.symm)
    cases heq
    exact h'.symm.trans k'
  refine ⟨e, ?_, ?_, matching_acyclic G unique, fun x a b _ ha hb _ =>
    Or.inl (unique x a b ha hb), unique v⟩
  · intro t
    exact ⟨mem _, mem _, fun h => Bool.false_ne_true (congrArg Prod.snd (hf h))⟩
  · intro t s h
    rcases Sym2.eq_iff.mp h with h | h
    · exact congrArg Prod.fst (hf h.1)
    · exact congrArg Prod.fst (hf h.1)

theorem core_of_failure {T B : Type} [Fintype T] [DecidableEq T] [DecidableEq B]
    (A : T → Finset B) (h : ¬ ∀ W : Finset T, 2 * W.card ≤ (W.biUnion A).card) :
    (∃ U : Finset T, U.Nonempty ∧ (U.biUnion A).card + 1 = 2 * U.card ∧
      (∀ W ⊂ U, 2 * W.card ≤ (W.biUnion A).card) ∧
      ∀ t ∈ U, ((A t) \ ((U.erase t).biUnion A)).card + 1 ≤ 2) ∨ (∃ U : Finset T, U.Nonempty ∧ (U.biUnion A).card + 2 = 2 * U.card ∧
      (∀ W ⊂ U, 2 * W.card ≤ (W.biUnion A).card) ∧
      ∀ t ∈ U, ((A t) \ ((U.erase t).biUnion A)).card + 2 ≤ 2) := by
  classical
  push Not at h
  obtain ⟨W, hW⟩ := h
  let bad := Finset.univ.filter (fun U : Finset T => (U.biUnion A).card < 2 * U.card)
  obtain ⟨U, hU, hmin⟩ := bad.exists_min_image Finset.card
    ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩⟩
  have hlt := (Finset.mem_filter.mp hU).2
  have hn : U.Nonempty := by
    by_contra! he
    simp [he] at hlt
  have good (S : Finset T) (hs : S ⊂ U) : 2 * S.card ≤ (S.biUnion A).card := by
    by_contra! hbad
    have := hmin S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩)
    have := Finset.card_lt_card hs
    omega
  have bounds (t : T) (ht : t ∈ U) :
      2 * U.card + ((A t) \ ((U.erase t).biUnion A)).card ≤ (U.biUnion A).card + 2 := by
    have hgood := good (U.erase t) (Finset.erase_ssubset ht)
    have hcard := Finset.card_erase_add_one ht
    have hun : (U.biUnion A) = (A t) ∪ ((U.erase t).biUnion A) := by
      conv_lhs => rw [← Finset.insert_erase ht, Finset.biUnion_insert]
    have heq := Finset.card_sdiff_add_card (A t) ((U.erase t).biUnion A)
    rw [← hun] at heq
    omega
  obtain ⟨t, ht⟩ := hn
  have := bounds t ht
  by_cases h1 : (U.biUnion A).card + 1 = 2 * U.card
  · exact Or.inl ⟨U, ⟨t, ht⟩, h1, good, fun t ht => by have := bounds t ht; omega⟩
  · exact Or.inr ⟨U, ⟨t, ht⟩, by omega, good, fun t ht => by have := bounds t ht; omega⟩

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R3.H2 := by
  intro h1 h2 T B _ _ _ _ A hp v
  classical
  by_cases hall : ∀ U : Finset T, 2 * U.card ≤ (U.biUnion A).card
  · exact choice_of_double_hall A hall v
  · rcases core_of_failure A hall with h | h
    · exact h1 T B A hp h v
    · exact h2 T B A hp h v

end OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R3_H2_R1

