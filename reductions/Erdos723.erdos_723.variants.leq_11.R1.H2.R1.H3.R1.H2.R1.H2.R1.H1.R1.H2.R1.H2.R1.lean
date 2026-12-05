import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-! Normalize the two-triple weight-16 configuration on exterior graph 0x35a5807:
index the 16 codeword points and 72 two-secants, pin the unique matchings of both
exterior triples {2,4,7} and {3,5,6}, and reduce the 8 matchings of the exterior
double point {0,1} modulo Aut(0x35a5807) into four canonical orbit cases. -/
-- Credit: @LordMike
-- Port of reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.lean by @catyeo18 (PR #68017) onto the identical hypothesis statement Erdos723.erdos_723.variants.leq_11.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Finset

section
open scoped Classical

def H1 : Prop :=
  let P := Fin 111
  let R := Fin 8 ⊕ Fin 72
  let A (M : R → P → Bool) (p : P) := univ.filter fun l : Fin 8 => M (.inl l) p = true
  let B (M : R → P → Bool) (p : P) := univ.filter fun l : Fin 72 => M (.inr l) p = true
  let E : List (Fin 8 × Fin 8) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
  let C := (E.zipIdx.filter fun x => !(0x35a5807 : Nat).testBit x.2).map Prod.fst
  ¬ ∃ (M : R → P → Bool) (S : Finset P) (c : Fin 16 ≃ ↥S) (r : Fin 72 → Fin 16 × Fin 16) (t1 t2 q : P),
    S.card = 16 ∧ (∀ l, (univ.filter fun p => M l p).card = 11) ∧
    (∀ a : Fin 8, (S.filter fun p => M (.inl a) p).card = 4) ∧
    (∀ b : Fin 72, (S.filter fun p => M (.inr b) p).card = 2) ∧
    (∀ p ∈ S, (A M p).card = 2 ∧ (B M p).card = 9) ∧
    (∀ p ∉ S, 2 * (A M p).card + (B M p).card = 8) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∀ l m, M l p = true → M l q = true → M m p = true → M m q = true → l = m) ∧
    (∀ p ∉ S, (A M p).card ≤ 3) ∧ (univ.filter fun p => p ∉ S ∧ (A M p).card = 3).card = 2 ∧
    ((E.zipIdx.map fun ((a,b),i) => if decide (b ≠ a ∧ ∃ x ∉ S, M (.inl a) x = true ∧ M (.inl b) x = true) then 2^i else 0).foldr Nat.lor 0) = 0x35a5807 ∧
    Function.Injective r ∧ (∀ b, (r b).1 < (r b).2) ∧
    (∀ i, A M (c i).val = {C[i.val]!.1, C[i.val]!.2}) ∧
    (∀ b i, M (.inr b) (c i).val = true ↔ i = (r b).1 ∨ i = (r b).2) ∧
    t1 ∉ S ∧ A M t1 = {2,4,7} ∧ (B M t1).image r = {(1,5),(2,7)} ∧
    t2 ∉ S ∧ A M t2 = {3,5,6} ∧ (B M t2).image r = {(0,4),(3,6)} ∧
    q ∉ S ∧ A M q = {0,1} ∧ (B M q).image r = {(8,13),(9,12),(10,14),(11,15)}

def H2 : Prop :=
  let P := Fin 111
  let R := Fin 8 ⊕ Fin 72
  let A (M : R → P → Bool) (p : P) := univ.filter fun l : Fin 8 => M (.inl l) p = true
  let B (M : R → P → Bool) (p : P) := univ.filter fun l : Fin 72 => M (.inr l) p = true
  let E : List (Fin 8 × Fin 8) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
  let C := (E.zipIdx.filter fun x => !(0x35a5807 : Nat).testBit x.2).map Prod.fst
  ¬ ∃ (M : R → P → Bool) (S : Finset P) (c : Fin 16 ≃ ↥S) (r : Fin 72 → Fin 16 × Fin 16) (t1 t2 q : P),
    S.card = 16 ∧ (∀ l, (univ.filter fun p => M l p).card = 11) ∧
    (∀ a : Fin 8, (S.filter fun p => M (.inl a) p).card = 4) ∧
    (∀ b : Fin 72, (S.filter fun p => M (.inr b) p).card = 2) ∧
    (∀ p ∈ S, (A M p).card = 2 ∧ (B M p).card = 9) ∧
    (∀ p ∉ S, 2 * (A M p).card + (B M p).card = 8) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∀ l m, M l p = true → M l q = true → M m p = true → M m q = true → l = m) ∧
    (∀ p ∉ S, (A M p).card ≤ 3) ∧ (univ.filter fun p => p ∉ S ∧ (A M p).card = 3).card = 2 ∧
    ((E.zipIdx.map fun ((a,b),i) => if decide (b ≠ a ∧ ∃ x ∉ S, M (.inl a) x = true ∧ M (.inl b) x = true) then 2^i else 0).foldr Nat.lor 0) = 0x35a5807 ∧
    Function.Injective r ∧ (∀ b, (r b).1 < (r b).2) ∧
    (∀ i, A M (c i).val = {C[i.val]!.1, C[i.val]!.2}) ∧
    (∀ b i, M (.inr b) (c i).val = true ↔ i = (r b).1 ∨ i = (r b).2) ∧
    t1 ∉ S ∧ A M t1 = {2,4,7} ∧ (B M t1).image r = {(1,5),(2,7)} ∧
    t2 ∉ S ∧ A M t2 = {3,5,6} ∧ (B M t2).image r = {(0,4),(3,6)} ∧
    q ∉ S ∧ A M q = {0,1} ∧ (B M q).image r = {(8,13),(9,15),(10,12),(11,14)}

def H3 : Prop :=
  let P := Fin 111
  let R := Fin 8 ⊕ Fin 72
  let A (M : R → P → Bool) (p : P) := univ.filter fun l : Fin 8 => M (.inl l) p = true
  let B (M : R → P → Bool) (p : P) := univ.filter fun l : Fin 72 => M (.inr l) p = true
  let E : List (Fin 8 × Fin 8) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
  let C := (E.zipIdx.filter fun x => !(0x35a5807 : Nat).testBit x.2).map Prod.fst
  ¬ ∃ (M : R → P → Bool) (S : Finset P) (c : Fin 16 ≃ ↥S) (r : Fin 72 → Fin 16 × Fin 16) (t1 t2 q : P),
    S.card = 16 ∧ (∀ l, (univ.filter fun p => M l p).card = 11) ∧
    (∀ a : Fin 8, (S.filter fun p => M (.inl a) p).card = 4) ∧
    (∀ b : Fin 72, (S.filter fun p => M (.inr b) p).card = 2) ∧
    (∀ p ∈ S, (A M p).card = 2 ∧ (B M p).card = 9) ∧
    (∀ p ∉ S, 2 * (A M p).card + (B M p).card = 8) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∀ l m, M l p = true → M l q = true → M m p = true → M m q = true → l = m) ∧
    (∀ p ∉ S, (A M p).card ≤ 3) ∧ (univ.filter fun p => p ∉ S ∧ (A M p).card = 3).card = 2 ∧
    ((E.zipIdx.map fun ((a,b),i) => if decide (b ≠ a ∧ ∃ x ∉ S, M (.inl a) x = true ∧ M (.inl b) x = true) then 2^i else 0).foldr Nat.lor 0) = 0x35a5807 ∧
    Function.Injective r ∧ (∀ b, (r b).1 < (r b).2) ∧
    (∀ i, A M (c i).val = {C[i.val]!.1, C[i.val]!.2}) ∧
    (∀ b i, M (.inr b) (c i).val = true ↔ i = (r b).1 ∨ i = (r b).2) ∧
    t1 ∉ S ∧ A M t1 = {2,4,7} ∧ (B M t1).image r = {(1,5),(2,7)} ∧
    t2 ∉ S ∧ A M t2 = {3,5,6} ∧ (B M t2).image r = {(0,4),(3,6)} ∧
    q ∉ S ∧ A M q = {0,1} ∧ (B M q).image r = {(8,15),(9,11),(10,14),(12,13)}

def H4 : Prop :=
  let P := Fin 111
  let R := Fin 8 ⊕ Fin 72
  let A (M : R → P → Bool) (p : P) := univ.filter fun l : Fin 8 => M (.inl l) p = true
  let B (M : R → P → Bool) (p : P) := univ.filter fun l : Fin 72 => M (.inr l) p = true
  let E : List (Fin 8 × Fin 8) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
  let C := (E.zipIdx.filter fun x => !(0x35a5807 : Nat).testBit x.2).map Prod.fst
  ¬ ∃ (M : R → P → Bool) (S : Finset P) (c : Fin 16 ≃ ↥S) (r : Fin 72 → Fin 16 × Fin 16) (t1 t2 q : P),
    S.card = 16 ∧ (∀ l, (univ.filter fun p => M l p).card = 11) ∧
    (∀ a : Fin 8, (S.filter fun p => M (.inl a) p).card = 4) ∧
    (∀ b : Fin 72, (S.filter fun p => M (.inr b) p).card = 2) ∧
    (∀ p ∈ S, (A M p).card = 2 ∧ (B M p).card = 9) ∧
    (∀ p ∉ S, 2 * (A M p).card + (B M p).card = 8) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∀ l m, M l p = true → M l q = true → M m p = true → M m q = true → l = m) ∧
    (∀ p ∉ S, (A M p).card ≤ 3) ∧ (univ.filter fun p => p ∉ S ∧ (A M p).card = 3).card = 2 ∧
    ((E.zipIdx.map fun ((a,b),i) => if decide (b ≠ a ∧ ∃ x ∉ S, M (.inl a) x = true ∧ M (.inl b) x = true) then 2^i else 0).foldr Nat.lor 0) = 0x35a5807 ∧
    Function.Injective r ∧ (∀ b, (r b).1 < (r b).2) ∧
    (∀ i, A M (c i).val = {C[i.val]!.1, C[i.val]!.2}) ∧
    (∀ b i, M (.inr b) (c i).val = true ↔ i = (r b).1 ∨ i = (r b).2) ∧
    t1 ∉ S ∧ A M t1 = {2,4,7} ∧ (B M t1).image r = {(1,5),(2,7)} ∧
    t2 ∉ S ∧ A M t2 = {3,5,6} ∧ (B M t2).image r = {(0,4),(3,6)} ∧
    q ∉ S ∧ A M q = {0,1} ∧
    ((B M q).image r = {(8,15),(9,11),(10,12),(13,14)} ∨
     (B M q).image r = {(8,15),(9,13),(10,12),(11,14)})

end

lemma foldr_lor_testBit (ws : List Nat) (k : Nat) :
    (ws.foldr Nat.lor 0).testBit k = true ↔ ∃ n ∈ ws, n.testBit k = true := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    change (w ||| ws.foldr Nat.lor 0).testBit k = true ↔ _
    simp only [Nat.testBit_lor, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨n, hn, h⟩)
      · exact ⟨w, Or.inl rfl, h⟩
      · exact ⟨n, Or.inr hn, h⟩
    · rintro ⟨n, rfl | hn, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨n, hn, h⟩

lemma bitMask_getElem (xs : List (Fin 8 × Fin 8)) (f : Fin 8 → Fin 8 → Bool) (i : Nat) (hi : i < xs.length) :
    ((xs.zipIdx.map fun ((a, b), j) => if f a b = true then 2^j else 0).foldr Nat.lor 0).testBit i = f xs[i].1 xs[i].2 := by
  apply Bool.eq_iff_iff.mpr
  rw [foldr_lor_testBit]
  constructor
  · rintro ⟨n, hn, hbit⟩
    obtain ⟨⟨⟨a, b⟩, j⟩, hxj, rfl⟩ := List.mem_map.mp hn
    dsimp only at hbit
    cases hfx : f a b with
    | false => simp [hfx] at hbit
    | true =>
      have hji : j = i := by simpa [hfx, Nat.testBit_two_pow] using hbit
      subst hji
      have hget := List.mk_mem_zipIdx_iff_getElem?.mp hxj
      rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hget
      rw [hget]
      exact hfx
  · intro hfx
    refine ⟨2^i, ?_, Nat.testBit_two_pow_self⟩
    apply List.mem_map.mpr
    exact ⟨(xs[i], i), List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi), by simp [hfx]⟩

lemma card_filter_relabel {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (P : Y → Prop) [DecidablePred P] :
    (univ.filter fun x => P (e x)).card = (univ.filter P).card := by
  have mapped := filter_map (s := univ) (p := P) (f := e.toEmbedding)
  rw [map_univ_equiv] at mapped
  rw [mapped, card_map]
  rfl

lemma saturated_col (M : Fin 8 ⊕ Fin 72 → Fin 111 → Bool)
    (rows : ∀ l, (univ.filter fun q => M l q = true).card = 11)
    (colPairs : ∀ p q, p ≠ q → ∀ l m, M l p = true → M l q = true → M m p = true → M m q = true → l = m)
    (p : Fin 111) (deg : (univ.filter fun l => M l p = true).card = 11)
    (q : Fin 111) (hne : p ≠ q) :
    ∃! l, M l p = true ∧ M l q = true := by
  let on := univ.filter fun l => M l p = true
  let ray (l : Fin 8 ⊕ Fin 72) := (univ.filter fun x => M l x = true).erase p
  have hdisj : (on : Set (Fin 8 ⊕ Fin 72)).PairwiseDisjoint ray := by
    intro a ha b hb hab
    change Disjoint (ray a) (ray b)
    rw [disjoint_left]
    intro x hxa hxb
    obtain ⟨hne', hax⟩ := mem_erase.mp hxa
    obtain ⟨_, hbx⟩ := mem_erase.mp hxb
    exact hab (colPairs p x hne'.symm a b
      (mem_filter.mp (mem_coe.mp ha)).2 (mem_filter.mp hax).2
      (mem_filter.mp (mem_coe.mp hb)).2 (mem_filter.mp hbx).2)
  have hray (l : Fin 8 ⊕ Fin 72) (hl : l ∈ on) : (ray l).card = 10 := by
    have hp : p ∈ univ.filter fun x => M l x = true := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2⟩
    rw [card_erase_of_mem hp, rows l]
  have hcov : (on.biUnion ray).card = 110 := by
    rw [card_biUnion hdisj, sum_congr rfl hray, sum_const, smul_eq_mul, deg]
  have hsub : on.biUnion ray ⊆ univ.erase p := by
    intro x hx
    obtain ⟨l, _, hxl⟩ := mem_biUnion.mp hx
    exact mem_erase.mpr ⟨(mem_erase.mp hxl).1, mem_univ _⟩
  have hfull : on.biUnion ray = univ.erase p := by
    apply eq_of_subset_of_card_le hsub
    rw [card_erase_of_mem (mem_univ p), card_univ, Fintype.card_fin, hcov]
  have hq : q ∈ on.biUnion ray := hfull.symm ▸ mem_erase.mpr ⟨hne.symm, mem_univ _⟩
  obtain ⟨l, hl, hql⟩ := mem_biUnion.mp hq
  have hlp := (mem_filter.mp hl).2
  have hlq := (mem_filter.mp (mem_erase.mp hql).2).2
  exact ⟨l, ⟨hlp, hlq⟩, fun m hm => colPairs p q hne m l hm.1 hm.2 hlp hlq⟩

lemma only_two_triangles_0x35a5807 :
    let E : List (Fin 8 × Fin 8) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
    ∀ a b c : Fin 8, a < b → b < c →
      (∃ i : Fin 28, E[i.val]! = (a, b) ∧ (0x35a5807 : Nat).testBit i.val = true) →
      (∃ i : Fin 28, E[i.val]! = (a, c) ∧ (0x35a5807 : Nat).testBit i.val = true) →
      (∃ i : Fin 28, E[i.val]! = (b, c) ∧ (0x35a5807 : Nat).testBit i.val = true) →
      (a = 2 ∧ b = 4 ∧ c = 7) ∨ (a = 3 ∧ b = 5 ∧ c = 6) := by
  decide

lemma C_list_exact :
    let E : List (Fin 8 × Fin 8) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
    let C := (E.zipIdx.filter fun x => !(0x35a5807 : Nat).testBit x.2).map Prod.fst
    C = [(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5),(2,6),(3,4),(3,7),(4,6),(5,7),(6,7)] := by
  decide

lemma pair_in_E_iff :
    let E : List (Fin 8 × Fin 8) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
    ∀ a b : Fin 8, a < b → ∃ i : Fin 28, E[i.val]! = (a, b) := by
  decide

lemma C_pair_lt :
    let C : List (Fin 8 × Fin 8) := [(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5),(2,6),(3,4),(3,7),(4,6),(5,7),(6,7)]
    let E : List (Fin 8 × Fin 8) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
    (∀ i : Fin 16, C[i.val]!.1 < C[i.val]!.2 ∧
      ∀ k : Fin 28, E[k.val]! = C[i.val]! → (0x35a5807 : Nat).testBit k.val = false) ∧
    (∀ k : Fin 28, (0x35a5807 : Nat).testBit k.val = false → ∃ i : Fin 16, C[i.val]! = E[k.val]!) ∧
    (∀ i j : Fin 16, ({C[i.val]!.1, C[i.val]!.2} : Finset (Fin 8)) = {C[j.val]!.1, C[j.val]!.2} → i = j) := by
  decide

lemma match_01_classify :
    let C : List (Fin 8 × Fin 8) := [(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5),(2,6),(3,4),(3,7),(4,6),(5,7),(6,7)]
    let disj (i j : Fin 16) : Bool :=
      decide (C[i.val]!.1 ≠ C[j.val]!.1 ∧ C[i.val]!.1 ≠ C[j.val]!.2 ∧
              C[i.val]!.2 ≠ C[j.val]!.1 ∧ C[i.val]!.2 ≠ C[j.val]!.2)
    let sh (k : Fin 5) : Fin 16 := ⟨k.val + 11, by omega⟩
    ∀ a b c d e : Fin 5,
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d < e →
      disj 8 (sh a) = true → disj 9 (sh b) = true → disj 10 (sh c) = true → disj (sh d) (sh e) = true →
      ({(8, sh a),(9, sh b),(10, sh c),(sh d, sh e)} : Finset (Fin 16 × Fin 16)) ∈
        ({{(8,13),(9,12),(10,14),(11,15)},
          {(8,13),(9,15),(10,12),(11,14)},
          {(8,14),(9,13),(10,12),(11,15)},
          {(8,14),(9,15),(10,11),(12,13)},
          {(8,15),(9,11),(10,12),(13,14)},
          {(8,15),(9,11),(10,14),(12,13)},
          {(8,15),(9,12),(10,11),(13,14)},
          {(8,15),(9,13),(10,12),(11,14)}} : Finset (Finset (Fin 16 × Fin 16))) := by
  decide

lemma aut1_preserves_0x35a5807 :
    let E : List (Fin 8 × Fin 8) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
    let f : Equiv.Perm (Fin 8) := (Equiv.swap 2 3).trans ((Equiv.swap 4 5).trans (Equiv.swap 6 7))
    ∀ i : Fin 28, ∀ j : Fin 28,
      ({f E[i.val]!.1, f E[i.val]!.2} : Finset (Fin 8)) = {E[j.val]!.1, E[j.val]!.2} →
      (0x35a5807 : Nat).testBit i.val = (0x35a5807 : Nat).testBit j.val := by
  decide

lemma aut2_preserves_0x35a5807 :
    let E : List (Fin 8 × Fin 8) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
    let f : Equiv.Perm (Fin 8) := (Equiv.swap 0 1).trans ((Equiv.swap 2 6).trans ((Equiv.swap 3 7).trans (Equiv.swap 4 5)))
    ∀ i : Fin 28, ∀ j : Fin 28,
      ({f E[i.val]!.1, f E[i.val]!.2} : Finset (Fin 8)) = {E[j.val]!.1, E[j.val]!.2} →
      (0x35a5807 : Nat).testBit i.val = (0x35a5807 : Nat).testBit j.val := by
  decide

lemma aut1_action_match :
    let C : List (Fin 8 × Fin 8) := [(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5),(2,6),(3,4),(3,7),(4,6),(5,7),(6,7)]
    let f : Equiv.Perm (Fin 8) := (Equiv.swap 2 3).trans ((Equiv.swap 4 5).trans (Equiv.swap 6 7))
    let p16 (i : Fin 16) : Fin 16 := ([1,0,3,2,5,4,7,6,8,11,12,9,10,14,13,15] : List (Fin 16))[i.val]!
    let ord (e : Fin 16 × Fin 16) : Fin 16 × Fin 16 :=
      if p16 e.1 < p16 e.2 then (p16 e.1, p16 e.2) else (p16 e.2, p16 e.1)
    (∀ i : Fin 16, p16 (p16 i) = i ∧
      ({f C[i.val]!.1, f C[i.val]!.2} : Finset (Fin 8)) = {C[(p16 i).val]!.1, C[(p16 i).val]!.2}) ∧
    (({(8,14),(9,15),(10,11),(12,13)} : Finset (Fin 16 × Fin 16)).image ord = {(8,13),(9,12),(10,14),(11,15)}) ∧
    (({(8,14),(9,13),(10,12),(11,15)} : Finset (Fin 16 × Fin 16)).image ord = {(8,13),(9,15),(10,12),(11,14)}) ∧
    (({(1,5),(2,7)} : Finset (Fin 16 × Fin 16)).image ord = {(0,4),(3,6)}) ∧
    (({(0,4),(3,6)} : Finset (Fin 16 × Fin 16)).image ord = {(1,5),(2,7)}) := by
  decide

lemma aut2_action_match :
    let C : List (Fin 8 × Fin 8) := [(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5),(2,6),(3,4),(3,7),(4,6),(5,7),(6,7)]
    let f : Equiv.Perm (Fin 8) := (Equiv.swap 0 1).trans ((Equiv.swap 2 6).trans ((Equiv.swap 3 7).trans (Equiv.swap 4 5)))
    let p16 (i : Fin 16) : Fin 16 := ([7,6,4,5,2,3,1,0,15,13,10,14,12,9,11,8] : List (Fin 16))[i.val]!
    let ord (e : Fin 16 × Fin 16) : Fin 16 × Fin 16 :=
      if p16 e.1 < p16 e.2 then (p16 e.1, p16 e.2) else (p16 e.2, p16 e.1)
    (∀ i : Fin 16, p16 (p16 i) = i ∧
      ({f C[i.val]!.1, f C[i.val]!.2} : Finset (Fin 8)) = {C[(p16 i).val]!.1, C[(p16 i).val]!.2}) ∧
    (({(8,15),(9,12),(10,11),(13,14)} : Finset (Fin 16 × Fin 16)).image ord = {(8,15),(9,11),(10,14),(12,13)}) ∧
    (({(1,5),(2,7)} : Finset (Fin 16 × Fin 16)).image ord = {(0,4),(3,6)}) ∧
    (({(0,4),(3,6)} : Finset (Fin 16 × Fin 16)).image ord = {(1,5),(2,7)}) := by
  decide

lemma triple_edge_dec :
    let C : List (Fin 8 × Fin 8) := [(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5),(2,6),(3,4),(3,7),(4,6),(5,7),(6,7)]
    (∀ u v : Fin 16, u < v → (1 = u ∨ 1 = v) →
      Disjoint ({C[u.val]!.1, C[u.val]!.2} : Finset (Fin 8)) {C[v.val]!.1, C[v.val]!.2} →
      Disjoint ({C[u.val]!.1, C[u.val]!.2} : Finset (Fin 8)) {2, 4, 7} →
      Disjoint ({C[v.val]!.1, C[v.val]!.2} : Finset (Fin 8)) {2, 4, 7} → (u, v) = (1, 5)) ∧
    (∀ u v : Fin 16, u < v → (2 = u ∨ 2 = v) → u ≠ 5 → v ≠ 5 →
      Disjoint ({C[u.val]!.1, C[u.val]!.2} : Finset (Fin 8)) {C[v.val]!.1, C[v.val]!.2} →
      Disjoint ({C[u.val]!.1, C[u.val]!.2} : Finset (Fin 8)) {2, 4, 7} →
      Disjoint ({C[v.val]!.1, C[v.val]!.2} : Finset (Fin 8)) {2, 4, 7} → (u, v) = (2, 7)) ∧
    (∀ u v : Fin 16, u < v → (0 = u ∨ 0 = v) →
      Disjoint ({C[u.val]!.1, C[u.val]!.2} : Finset (Fin 8)) {C[v.val]!.1, C[v.val]!.2} →
      Disjoint ({C[u.val]!.1, C[u.val]!.2} : Finset (Fin 8)) {3, 5, 6} →
      Disjoint ({C[v.val]!.1, C[v.val]!.2} : Finset (Fin 8)) {3, 5, 6} → (u, v) = (0, 4)) ∧
    (∀ u v : Fin 16, u < v → (3 = u ∨ 3 = v) → u ≠ 4 → v ≠ 4 →
      Disjoint ({C[u.val]!.1, C[u.val]!.2} : Finset (Fin 8)) {C[v.val]!.1, C[v.val]!.2} →
      Disjoint ({C[u.val]!.1, C[u.val]!.2} : Finset (Fin 8)) {3, 5, 6} →
      Disjoint ({C[v.val]!.1, C[v.val]!.2} : Finset (Fin 8)) {3, 5, 6} → (u, v) = (3, 6)) ∧
    (∀ u v : Fin 16,
      Disjoint ({C[u.val]!.1, C[u.val]!.2} : Finset (Fin 8)) {C[v.val]!.1, C[v.val]!.2} →
      Disjoint ({C[u.val]!.1, C[u.val]!.2} : Finset (Fin 8)) {0, 1} →
      Disjoint ({C[v.val]!.1, C[v.val]!.2} : Finset (Fin 8)) {0, 1} →
      u ∈ ({8,9,10,11,12,13,14,15} : Finset (Fin 16)) ∧
      v ∈ ({8,9,10,11,12,13,14,15} : Finset (Fin 16)) ∧
      decide (C[u.val]!.1 ≠ C[v.val]!.1 ∧ C[u.val]!.1 ≠ C[v.val]!.2 ∧
              C[u.val]!.2 ≠ C[v.val]!.1 ∧ C[u.val]!.2 ≠ C[v.val]!.2) = true) := by
  intro C
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or]
    decide
  · simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or]
    decide
  · simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or]
    decide
  · simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or]
    decide
  · intro u v h1 h2 h3
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · clear h1 h3 v; revert u h2; decide
    · clear h1 h2 u; revert v h3; decide
    · simp only [decide_eq_true_eq, ne_eq]; exact ⟨h1.1.1, h1.1.2, h1.2.1, h1.2.2⟩

section
open scoped Classical

lemma extract_normalized
    {M : (Fin 8 ⊕ Fin 72) → Fin 111 → Bool} {S : Finset (Fin 111)}
    (cardS : S.card = 16)
    (rows : ∀ l, (univ.filter fun p => M l p = true).card = 11)
    (_heavyS : ∀ l : Fin 8, (S.filter fun p => M (.inl l) p = true).card = 4)
    (lightS : ∀ b : Fin 72, (S.filter fun p => M (.inr b) p = true).card = 2)
    (inside : ∀ p ∈ S, (univ.filter fun a : Fin 8 => M (.inl a) p = true).card = 2 ∧
      (univ.filter fun b : Fin 72 => M (.inr b) p = true).card = 9)
    (outside : ∀ p ∉ S, 2 * (univ.filter fun a : Fin 8 => M (.inl a) p = true).card +
      (univ.filter fun b : Fin 72 => M (.inr b) p = true).card = 8)
    (rowPairs : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (colPairs : ∀ p q, p ≠ q → ∀ l m, M l p = true → M l q = true → M m p = true → M m q = true → l = m)
    (max3 : ∀ p ∉ S, (univ.filter fun a : Fin 8 => M (.inl a) p = true).card ≤ 3)
    (twoT : (univ.filter fun p => p ∉ S ∧ (univ.filter fun a : Fin 8 => M (.inl a) p = true).card = 3).card = 2)
    (hword :
      let E : List (Fin 8 × Fin 8) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
      ((E.zipIdx.map fun ((a,b),i) => if decide (b ≠ a ∧ ∃ x ∉ S, M (.inl a) x = true ∧ M (.inl b) x = true) then 2^i else 0).foldr Nat.lor 0) = 0x35a5807) :
    let A (p : Fin 111) := univ.filter fun l : Fin 8 => M (.inl l) p = true
    let B (p : Fin 111) := univ.filter fun l : Fin 72 => M (.inr l) p = true
    let C : List (Fin 8 × Fin 8) := [(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5),(2,6),(3,4),(3,7),(4,6),(5,7),(6,7)]
    ∃ (c : Fin 16 ≃ ↥S) (r : Fin 72 → Fin 16 × Fin 16) (t1 t2 q : Fin 111),
      Function.Injective r ∧ (∀ b, (r b).1 < (r b).2) ∧
      (∀ i, A (c i).val = {C[i.val]!.1, C[i.val]!.2}) ∧
      (∀ b i, M (.inr b) (c i).val = true ↔ i = (r b).1 ∨ i = (r b).2) ∧
      t1 ∉ S ∧ A t1 = {2,4,7} ∧ (B t1).image r = {(1,5),(2,7)} ∧
      t2 ∉ S ∧ A t2 = {3,5,6} ∧ (B t2).image r = {(0,4),(3,6)} ∧
      q ∉ S ∧ A q = {0,1} ∧
      (B q).image r ∈
        ({{(8,13),(9,12),(10,14),(11,15)},
          {(8,13),(9,15),(10,12),(11,14)},
          {(8,14),(9,13),(10,12),(11,15)},
          {(8,14),(9,15),(10,11),(12,13)},
          {(8,15),(9,11),(10,12),(13,14)},
          {(8,15),(9,11),(10,14),(12,13)},
          {(8,15),(9,12),(10,11),(13,14)},
          {(8,15),(9,13),(10,12),(11,14)}} : Finset (Finset (Fin 16 × Fin 16))) := by
  let A (p : Fin 111) : Finset (Fin 8) := univ.filter fun l : Fin 8 => M (.inl l) p = true
  let B (p : Fin 111) : Finset (Fin 72) := univ.filter fun l : Fin 72 => M (.inr l) p = true
  let E : List (Fin 8 × Fin 8) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
  let C : List (Fin 8 × Fin 8) := [(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5),(2,6),(3,4),(3,7),(4,6),(5,7),(6,7)]
  have hE_len : E.length = 28 := by decide
  have edge_bit (k : Fin 28) :
      (0x35a5807 : Nat).testBit k.val =
      decide (E[k.val]!.2 ≠ E[k.val]!.1 ∧ ∃ x ∉ S, M (.inl E[k.val]!.1) x = true ∧ M (.inl E[k.val]!.2) x = true) := by
    rw [← hword]
    have hlt : k.val < E.length := by rw [hE_len]; exact k.isLt
    have hbg := bitMask_getElem E (fun a b => decide (b ≠ a ∧ ∃ x ∉ S, M (.inl a) x = true ∧ M (.inl b) x = true)) k.val hlt
    have hEk : E[k.val] = E[k.val]! := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [hEk] at hbg
    exact hbg
  have edge_iff (k : Fin 28) (a b : Fin 8) (hE : E[k.val]! = (a, b)) (hab : a < b) :
      (0x35a5807 : Nat).testBit k.val = true ↔ ∃ x ∉ S, M (.inl a) x = true ∧ M (.inl b) x = true := by
    rw [edge_bit k, hE]
    simp [ne_of_gt hab]
  have row_uniq (l m : Fin 8 ⊕ Fin 72) (h : l ≠ m) (x y : Fin 111)
      (hx : M l x = true ∧ M m x = true) (hy : M l y = true ∧ M m y = true) : x = y := by
    obtain ⟨_, _, u⟩ := rowPairs l m h
    exact (u x hx).trans (u y hy).symm
  -- Build c : Fin 16 ≃ ↥S
  have c_ex (i : Fin 16) : ∃ x ∈ S, A x = {C[i.val]!.1, C[i.val]!.2} := by
    have hlt := (C_pair_lt.1 i).1
    obtain ⟨k, hk⟩ := pair_in_E_iff C[i.val]!.1 C[i.val]!.2 hlt
    have hbit0 := (C_pair_lt.1 i).2 k hk
    obtain ⟨x, hx, _⟩ := rowPairs (.inl C[i.val]!.1) (.inl C[i.val]!.2) (fun h => ne_of_lt hlt (Sum.inl.inj h))
    have hxS : x ∈ S := by
      by_contra hnot
      have ht := (edge_iff k _ _ hk hlt).mpr ⟨x, hnot, hx⟩
      rw [hbit0] at ht; cases ht
    have hsub : ({C[i.val]!.1, C[i.val]!.2} : Finset (Fin 8)) ⊆ A x := by
      intro d hd
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hx.1⟩
      · exact mem_filter.mpr ⟨mem_univ _, hx.2⟩
    have hcA : (A x).card = 2 := (inside x hxS).1
    have hcp : ({C[i.val]!.1, C[i.val]!.2} : Finset (Fin 8)).card = 2 := card_pair (ne_of_lt hlt)
    exact ⟨x, hxS, (eq_of_subset_of_card_le hsub (by omega)).symm⟩
  let cFn (i : Fin 16) : ↥S := ⟨Classical.choose (c_ex i), (Classical.choose_spec (c_ex i)).1⟩
  have cFn_spec (i : Fin 16) : A (cFn i).val = {C[i.val]!.1, C[i.val]!.2} :=
    (Classical.choose_spec (c_ex i)).2
  have cFn_inj : Function.Injective cFn := by
    intro i j heq
    have hA : ({C[i.val]!.1, C[i.val]!.2} : Finset (Fin 8)) = {C[j.val]!.1, C[j.val]!.2} := by
      rw [← cFn_spec i, ← cFn_spec j, heq]
    exact C_pair_lt.2.2 i j hA
  let c : Fin 16 ≃ ↥S := Equiv.ofBijective cFn
    ((Fintype.bijective_iff_injective_and_card cFn).mpr
      ⟨cFn_inj, by rw [Fintype.card_fin, Fintype.card_coe, cardS]⟩)
  have hc_spec (i : Fin 16) : A (c i).val = {C[i.val]!.1, C[i.val]!.2} := cFn_spec i
  -- Build r : Fin 72 → Fin 16 × Fin 16
  have r_ex (b : Fin 72) : ∃ e : Fin 16 × Fin 16, e.1 < e.2 ∧
      ∀ i : Fin 16, M (.inr b) (c i).val = true ↔ i = e.1 ∨ i = e.2 := by
    let onB : Finset (Fin 16) := univ.filter fun i => M (.inr b) (c i).val = true
    have honB : onB.card = 2 := by
      rw [← lightS b]
      apply card_bij (fun i _ => (c i).val)
      · intro i hi; exact mem_filter.mpr ⟨(c i).2, (mem_filter.mp hi).2⟩
      · intro i _ j _ h; exact c.injective (Subtype.ext h)
      · intro x hx
        obtain ⟨hxS, hbx⟩ := mem_filter.mp hx
        refine ⟨c.symm ⟨x, hxS⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · have heq : (c (c.symm ⟨x, hxS⟩)).val = x := congrArg Subtype.val (c.apply_symm_apply _)
          rwa [heq]
        · exact congrArg Subtype.val (c.apply_symm_apply _)
    obtain ⟨i, j, hij, hpair⟩ := card_eq_two.mp honB
    have hiff (k : Fin 16) : M (.inr b) (c k).val = true ↔ k = i ∨ k = j := by
      have hm : k ∈ onB ↔ M (.inr b) (c k).val = true := by simp [onB]
      rw [← hm, hpair, mem_insert, mem_singleton]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨(i, j), hlt, hiff⟩
    · exact ⟨(j, i), hgt, fun k => (hiff k).trans or_comm⟩
  let r (b : Fin 72) : Fin 16 × Fin 16 := Classical.choose (r_ex b)
  have hr_lt (b : Fin 72) : (r b).1 < (r b).2 := (Classical.choose_spec (r_ex b)).1
  have hr_iff (b : Fin 72) (i : Fin 16) : M (.inr b) (c i).val = true ↔ i = (r b).1 ∨ i = (r b).2 :=
    (Classical.choose_spec (r_ex b)).2 i
  have hr_inj : Function.Injective r := by
    intro b1 b2 heq
    have hne : (c (r b1).1).val ≠ (c (r b1).2).val :=
      fun h => ne_of_lt (hr_lt b1) (c.injective (Subtype.ext h))
    have h1 := (hr_iff b1 (r b1).1).mpr (Or.inl rfl)
    have h2 := (hr_iff b1 (r b1).2).mpr (Or.inr rfl)
    have h3 := (hr_iff b2 (r b1).1).mpr (Or.inl (congrArg Prod.fst heq))
    have h4 := (hr_iff b2 (r b1).2).mpr (Or.inr (congrArg Prod.snd heq))
    exact Sum.inr.inj (colPairs _ _ hne (.inr b1) (.inr b2) h1 h2 h3 h4)
  -- Helper: exterior matching property at any q ∉ S
  have ext_edge_prop (q : Fin 111) (hq : q ∉ S) (b : Fin 72) (hb : b ∈ B q) :
      Disjoint (A (c (r b).1).val) (A (c (r b).2).val) ∧
      Disjoint (A (c (r b).1).val) (A q) ∧ Disjoint (A (c (r b).2).val) (A q) := by
    have hbq : M (.inr b) q = true := (mem_filter.mp hb).2
    have hb1 : M (.inr b) (c (r b).1).val = true := (hr_iff b (r b).1).mpr (Or.inl rfl)
    have hb2 : M (.inr b) (c (r b).2).val = true := (hr_iff b (r b).2).mpr (Or.inr rfl)
    refine ⟨?_, ?_, ?_⟩
    · rw [disjoint_left]; intro a ha1 ha2
      have hne : (c (r b).1).val ≠ (c (r b).2).val :=
        fun h => ne_of_lt (hr_lt b) (c.injective (Subtype.ext h))
      cases colPairs _ _ hne (.inl a) (.inr b) (mem_filter.mp ha1).2 (mem_filter.mp ha2).2 hb1 hb2
    · rw [disjoint_left]; intro a ha1 haq
      have hne : (c (r b).1).val ≠ q := fun h => hq (h ▸ (c (r b).1).2)
      cases colPairs _ _ hne (.inl a) (.inr b) (mem_filter.mp ha1).2 (mem_filter.mp haq).2 hb1 hbq
    · rw [disjoint_left]; intro a ha2 haq
      have hne : (c (r b).2).val ≠ q := fun h => hq (h ▸ (c (r b).2).2)
      cases colPairs _ _ hne (.inl a) (.inr b) (mem_filter.mp ha2).2 (mem_filter.mp haq).2 hb2 hbq
  have ext_cover (q : Fin 111) (hq : q ∉ S) (i : Fin 16) (hdisj : Disjoint (A (c i).val) (A q)) :
      ∃! b : Fin 72, b ∈ B q ∧ (i = (r b).1 ∨ i = (r b).2) := by
    have hdeg : (univ.filter fun l : Fin 8 ⊕ Fin 72 => M l (c i).val = true).card = 11 := by
      have hsplit : (univ.filter fun l : Fin 8 ⊕ Fin 72 => M l (c i).val = true) =
          (A (c i).val).disjSum (B (c i).val) := by
        ext l; cases l <;> simp [A, B]
      rw [hsplit, card_disjSum, (inside _ (c i).2).1, (inside _ (c i).2).2]
    have hne : (c i).val ≠ q := fun h => hq (h ▸ (c i).2)
    obtain ⟨l, ⟨hl1, hl2⟩, huniq⟩ := saturated_col M rows colPairs (c i).val hdeg q hne
    cases l with
    | inl a =>
      exact False.elim (disjoint_left.mp hdisj (mem_filter.mpr ⟨mem_univ _, hl1⟩) (mem_filter.mpr ⟨mem_univ _, hl2⟩))
    | inr b =>
      refine ⟨b, ⟨mem_filter.mpr ⟨mem_univ _, hl2⟩, (hr_iff b i).mp hl1⟩, ?_⟩
      rintro b' ⟨hb', hi'⟩
      exact Sum.inr.inj (huniq (.inr b') ⟨(hr_iff b' i).mpr hi', (mem_filter.mp hb').2⟩)
  -- Identify the two exterior triple points t1 ({2,4,7}) and t2 ({3,5,6})
  have triple_sup (x : Fin 111) (hx : x ∉ S) (h3 : (A x).card = 3) :
      A x = {2, 4, 7} ∨ A x = {3, 5, 6} := by
    obtain ⟨a1, a2, a3, h12, h13, h23, heq⟩ := card_eq_three.mp h3
    have memA (u : Fin 8) (hu : u ∈ ({a1, a2, a3} : Finset (Fin 8))) : M (.inl u) x = true := by
      have hux : u ∈ A x := heq ▸ hu
      exact (mem_filter.mp hux).2
    have hpair_edge (u v : Fin 8) (hu : u ∈ ({a1, a2, a3} : Finset (Fin 8)))
        (hv : v ∈ ({a1, a2, a3} : Finset (Fin 8))) (huv : u < v) :
        ∃ k : Fin 28, E[k.val]! = (u, v) ∧ (0x35a5807 : Nat).testBit k.val = true := by
      obtain ⟨k, hk⟩ := pair_in_E_iff u v huv
      exact ⟨k, hk, (edge_iff k u v hk huv).mpr ⟨x, hx, memA u hu, memA v hv⟩⟩
    -- Sort {a1, a2, a3}
    let s : Finset (Fin 8) := {a1, a2, a3}
    have hs_card : s.card = 3 := by
      change ({a1, a2, a3} : Finset (Fin 8)).card = 3
      rw [← heq]; exact h3
    have hmin_ex : s.Nonempty := card_pos.mp (by omega)
    let u0 := s.min' hmin_ex
    have hu0 : u0 ∈ s := min'_mem s hmin_ex
    have hs1_ne : (s.erase u0).Nonempty := card_pos.mp (by rw [card_erase_of_mem hu0, hs_card]; omega)
    let u1 := (s.erase u0).min' hs1_ne
    have hu1e : u1 ∈ s.erase u0 := min'_mem _ hs1_ne
    have hu1 : u1 ∈ s := (mem_erase.mp hu1e).2
    have h01 : u0 < u1 := lt_of_le_of_ne (min'_le s u1 hu1) (mem_erase.mp hu1e).1.symm
    have hs2_card : ((s.erase u0).erase u1).card = 1 := by
      rw [card_erase_of_mem hu1e, card_erase_of_mem hu0, hs_card]
    obtain ⟨u2, hu2s⟩ := card_eq_one.mp hs2_card
    have hu2e : u2 ∈ (s.erase u0).erase u1 := hu2s ▸ mem_singleton_self u2
    have hu2e0 : u2 ∈ s.erase u0 := (mem_erase.mp hu2e).2
    have hu2 : u2 ∈ s := (mem_erase.mp hu2e0).2
    have h12' : u1 < u2 := lt_of_le_of_ne (min'_le _ u2 hu2e0) (mem_erase.mp hu2e).1.symm
    have h02' : u0 < u2 := lt_trans h01 h12'
    have hs_eq : s = {u0, u1, u2} := by
      apply eq_of_subset_of_card_le
      · intro z hz
        simp only [mem_insert, mem_singleton]
        by_cases hz0 : z = u0
        · exact Or.inl hz0
        by_cases hz1 : z = u1
        · exact Or.inr (Or.inl hz1)
        · have : z ∈ (s.erase u0).erase u1 := mem_erase.mpr ⟨hz1, mem_erase.mpr ⟨hz0, hz⟩⟩
          rw [hu2s, mem_singleton] at this
          exact Or.inr (Or.inr this)
      · rw [hs_card, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [ne_of_lt h12']
        · simp [ne_of_lt h01, ne_of_lt h02']
    have htri := only_two_triangles_0x35a5807 u0 u1 u2 h01 h12'
      (hpair_edge u0 u1 hu0 hu1 h01) (hpair_edge u0 u2 hu0 hu2 h02') (hpair_edge u1 u2 hu1 hu2 h12')
    rw [heq]
    change s = {2, 4, 7} ∨ s = {3, 5, 6}
    rw [hs_eq]
    rcases htri with ⟨hu0', hu1', hu2'⟩ | ⟨hu0', hu1', hu2'⟩
    · left; rw [hu0', hu1', hu2']
    · right; rw [hu0', hu1', hu2']
  let Tset := univ.filter fun p => p ∉ S ∧ (A p).card = 3
  obtain ⟨x1, x2, hx12, hTpair⟩ := card_eq_two.mp twoT
  have hTpair' : Tset = {x1, x2} := hTpair
  have hx1m : x1 ∈ Tset := hTpair' ▸ mem_insert_self _ _
  have hx2m : x2 ∈ Tset := hTpair' ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨hx1S, hx13⟩ := (mem_filter.mp hx1m).2
  obtain ⟨hx2S, hx23⟩ := (mem_filter.mp hx2m).2
  have hneA : A x1 ≠ A x2 := by
    intro heq
    have h1 := triple_sup x1 hx1S hx13
    rcases h1 with h1 | h1
    · have ha : M (.inl 2) x1 = true ∧ M (.inl 4) x1 = true :=
        ⟨(mem_filter.mp (h1 ▸ by decide : (2 : Fin 8) ∈ A x1)).2,
         (mem_filter.mp (h1 ▸ by decide : (4 : Fin 8) ∈ A x1)).2⟩
      have hb : M (.inl 2) x2 = true ∧ M (.inl 4) x2 = true :=
        ⟨(mem_filter.mp (heq ▸ h1 ▸ by decide : (2 : Fin 8) ∈ A x2)).2,
         (mem_filter.mp (heq ▸ h1 ▸ by decide : (4 : Fin 8) ∈ A x2)).2⟩
      exact hx12 (row_uniq (.inl 2) (.inl 4) (by decide) x1 x2 ha hb)
    · have ha : M (.inl 3) x1 = true ∧ M (.inl 5) x1 = true :=
        ⟨(mem_filter.mp (h1 ▸ by decide : (3 : Fin 8) ∈ A x1)).2,
         (mem_filter.mp (h1 ▸ by decide : (5 : Fin 8) ∈ A x1)).2⟩
      have hb : M (.inl 3) x2 = true ∧ M (.inl 5) x2 = true :=
        ⟨(mem_filter.mp (heq ▸ h1 ▸ by decide : (3 : Fin 8) ∈ A x2)).2,
         (mem_filter.mp (heq ▸ h1 ▸ by decide : (5 : Fin 8) ∈ A x2)).2⟩
      exact hx12 (row_uniq (.inl 3) (.inl 5) (by decide) x1 x2 ha hb)
  have ht12_ex : ∃ t1 t2 : Fin 111, t1 ∉ S ∧ A t1 = {2, 4, 7} ∧ t2 ∉ S ∧ A t2 = {3, 5, 6} := by
    rcases triple_sup x1 hx1S hx13 with h1 | h1 <;> rcases triple_sup x2 hx2S hx23 with h2 | h2
    · exact False.elim (hneA (h1.trans h2.symm))
    · exact ⟨x1, x2, hx1S, h1, hx2S, h2⟩
    · exact ⟨x2, x1, hx2S, h2, hx1S, h1⟩
    · exact False.elim (hneA (h1.trans h2.symm))
  obtain ⟨t1, t2, ht1S, ht1A, ht2S, ht2A⟩ := ht12_ex
  -- Unique matching at t1 ({2,4,7}): {(1,5),(2,7)}
  have ht1B : (B t1).image r = {(1, 5), (2, 7)} := by
    have hcardB : (B t1).card = 2 := by
      have ho := outside t1 ht1S
      change 2 * (A t1).card + (B t1).card = 8 at ho
      have h3 : (A t1).card = 3 := by rw [ht1A]; decide
      omega
    have hdisj1 : Disjoint (A (c 1).val) (A t1) := by rw [hc_spec 1, ht1A]; decide
    have hdisj2 : Disjoint (A (c 2).val) (A t1) := by rw [hc_spec 2, ht1A]; decide
    obtain ⟨b1, ⟨hb1, hi1⟩, _⟩ := ext_cover t1 ht1S 1 hdisj1
    obtain ⟨b2, ⟨hb2, hi2⟩, _⟩ := ext_cover t1 ht1S 2 hdisj2
    have hr1 : r b1 = (1, 5) := by
      obtain ⟨hd12, hd1, hd2⟩ := ext_edge_prop t1 ht1S b1 hb1
      have hlt := hr_lt b1
      rw [hc_spec, hc_spec] at hd12
      rw [hc_spec, ht1A] at hd1 hd2
      exact triple_edge_dec.1 (r b1).1 (r b1).2 hlt hi1 hd12 hd1 hd2
    have hr2 : r b2 = (2, 7) := by
      have hb12 : b1 ≠ b2 := by
        intro h; rw [← h, hr1] at hi2; exact (by decide : ¬ ((2 : Fin 16) = 1 ∨ (2 : Fin 16) = 5)) hi2
      have hdisj5 : Disjoint (A (c 5).val) (A t1) := by rw [hc_spec 5, ht1A]; decide
      obtain ⟨_, _, hu5⟩ := ext_cover t1 ht1S 5 hdisj5
      have hne5 : (r b2).1 ≠ 5 ∧ (r b2).2 ≠ 5 := by
        constructor <;> intro h5
        · exact hb12 ((hu5 b1 ⟨hb1, Or.inr (congrArg Prod.snd hr1).symm⟩).trans (hu5 b2 ⟨hb2, Or.inl h5.symm⟩).symm)
        · exact hb12 ((hu5 b1 ⟨hb1, Or.inr (congrArg Prod.snd hr1).symm⟩).trans (hu5 b2 ⟨hb2, Or.inr h5.symm⟩).symm)
      obtain ⟨hd12, hd1, hd2⟩ := ext_edge_prop t1 ht1S b2 hb2
      have hlt := hr_lt b2
      rw [hc_spec, hc_spec] at hd12
      rw [hc_spec, ht1A] at hd1 hd2
      exact triple_edge_dec.2.1 (r b2).1 (r b2).2 hlt hi2 hne5.1 hne5.2 hd12 hd1 hd2
    have hsub : ({(1, 5), (2, 7)} : Finset (Fin 16 × Fin 16)) ⊆ (B t1).image r := by
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact mem_image.mpr ⟨b1, hb1, hr1⟩
      · exact mem_image.mpr ⟨b2, hb2, hr2⟩
    exact (eq_of_subset_of_card_le hsub (by rw [card_image_of_injective _ hr_inj, hcardB]; decide)).symm
  -- Unique matching at t2 ({3,5,6}): {(0,4),(3,6)}
  have ht2B : (B t2).image r = {(0, 4), (3, 6)} := by
    have hcardB : (B t2).card = 2 := by
      have ho := outside t2 ht2S
      change 2 * (A t2).card + (B t2).card = 8 at ho
      have h3 : (A t2).card = 3 := by rw [ht2A]; decide
      omega
    have hdisj0 : Disjoint (A (c 0).val) (A t2) := by rw [hc_spec 0, ht2A]; decide
    have hdisj3 : Disjoint (A (c 3).val) (A t2) := by rw [hc_spec 3, ht2A]; decide
    obtain ⟨b0, ⟨hb0, hi0⟩, _⟩ := ext_cover t2 ht2S 0 hdisj0
    obtain ⟨b3, ⟨hb3, hi3⟩, _⟩ := ext_cover t2 ht2S 3 hdisj3
    have hr0 : r b0 = (0, 4) := by
      obtain ⟨hd12, hd1, hd2⟩ := ext_edge_prop t2 ht2S b0 hb0
      have hlt := hr_lt b0
      rw [hc_spec, hc_spec] at hd12
      rw [hc_spec, ht2A] at hd1 hd2
      exact triple_edge_dec.2.2.1 (r b0).1 (r b0).2 hlt hi0 hd12 hd1 hd2
    have hr3 : r b3 = (3, 6) := by
      have hb03 : b0 ≠ b3 := by
        intro h; rw [← h, hr0] at hi3; exact (by decide : ¬ ((3 : Fin 16) = 0 ∨ (3 : Fin 16) = 4)) hi3
      have hdisj4 : Disjoint (A (c 4).val) (A t2) := by rw [hc_spec 4, ht2A]; decide
      obtain ⟨_, _, hu4⟩ := ext_cover t2 ht2S 4 hdisj4
      have hne4 : (r b3).1 ≠ 4 ∧ (r b3).2 ≠ 4 := by
        constructor <;> intro h4
        · exact hb03 ((hu4 b0 ⟨hb0, Or.inr (congrArg Prod.snd hr0).symm⟩).trans (hu4 b3 ⟨hb3, Or.inl h4.symm⟩).symm)
        · exact hb03 ((hu4 b0 ⟨hb0, Or.inr (congrArg Prod.snd hr0).symm⟩).trans (hu4 b3 ⟨hb3, Or.inr h4.symm⟩).symm)
      obtain ⟨hd12, hd1, hd2⟩ := ext_edge_prop t2 ht2S b3 hb3
      have hlt := hr_lt b3
      rw [hc_spec, hc_spec] at hd12
      rw [hc_spec, ht2A] at hd1 hd2
      exact triple_edge_dec.2.2.2.1 (r b3).1 (r b3).2 hlt hi3 hne4.1 hne4.2 hd12 hd1 hd2
    have hsub : ({(0, 4), (3, 6)} : Finset (Fin 16 × Fin 16)) ⊆ (B t2).image r := by
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact mem_image.mpr ⟨b0, hb0, hr0⟩
      · exact mem_image.mpr ⟨b3, hb3, hr3⟩
    exact (eq_of_subset_of_card_le hsub (by rw [card_image_of_injective _ hr_inj, hcardB]; decide)).symm
  -- Locate exterior double point q with A q = {0, 1}
  obtain ⟨q, hqS, hq0, hq1⟩ := (edge_iff 0 0 1 rfl (by decide)).mp (by decide)
  have hqA : A q = {0, 1} := by
    have hsub : ({0, 1} : Finset (Fin 8)) ⊆ A q := by
      intro d hd; simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hq0⟩
      · exact mem_filter.mpr ⟨mem_univ _, hq1⟩
    have hle : (A q).card ≤ 3 := max3 q hqS
    have hge : 2 ≤ (A q).card := by
      have := card_le_card hsub; rwa [card_pair (by decide)] at this
    have hne3 : (A q).card ≠ 3 := by
      intro h3
      rcases triple_sup q hqS h3 with ht | ht
      · have : (0 : Fin 8) ∈ ({2, 4, 7} : Finset (Fin 8)) := ht ▸ mem_filter.mpr ⟨mem_univ _, hq0⟩
        exact (by decide : (0 : Fin 8) ∉ ({2, 4, 7} : Finset (Fin 8))) this
      · have : (0 : Fin 8) ∈ ({3, 5, 6} : Finset (Fin 8)) := ht ▸ mem_filter.mpr ⟨mem_univ _, hq0⟩
        exact (by decide : (0 : Fin 8) ∉ ({3, 5, 6} : Finset (Fin 8))) this
    exact (eq_of_subset_of_card_le hsub (by rw [card_pair (by decide)]; omega)).symm
  have hqB_card : (B q).card = 4 := by
    have ho := outside q hqS
    change 2 * (A q).card + (B q).card = 8 at ho
    have h2 : (A q).card = 2 := by rw [hqA]; decide
    omega
  -- Classify (B q).image r into the 8 valid matchings of {0, 1}
  have hq_edge_in_free (b : Fin 72) (hb : b ∈ B q) :
      (r b).1 ∈ ({8,9,10,11,12,13,14,15} : Finset (Fin 16)) ∧
      (r b).2 ∈ ({8,9,10,11,12,13,14,15} : Finset (Fin 16)) ∧
      decide (C[(r b).1.val]!.1 ≠ C[(r b).2.val]!.1 ∧ C[(r b).1.val]!.1 ≠ C[(r b).2.val]!.2 ∧
              C[(r b).1.val]!.2 ≠ C[(r b).2.val]!.1 ∧ C[(r b).1.val]!.2 ≠ C[(r b).2.val]!.2) = true := by
    obtain ⟨hd12, hd1, hd2⟩ := ext_edge_prop q hqS b hb
    rw [hc_spec, hc_spec] at hd12
    rw [hc_spec, hqA] at hd1 hd2
    exact triple_edge_dec.2.2.2.2 (r b).1 (r b).2 hd12 hd1 hd2
  have hdisj8 : Disjoint (A (c 8).val) (A q) := by rw [hc_spec 8, hqA]; decide
  have hdisj9 : Disjoint (A (c 9).val) (A q) := by rw [hc_spec 9, hqA]; decide
  have hdisj10 : Disjoint (A (c 10).val) (A q) := by rw [hc_spec 10, hqA]; decide
  obtain ⟨b8, ⟨hb8, hi8⟩, hu8⟩ := ext_cover q hqS 8 hdisj8
  obtain ⟨b9, ⟨hb9, hi9⟩, hu9⟩ := ext_cover q hqS 9 hdisj9
  obtain ⟨b10, ⟨hb10, hi10⟩, hu10⟩ := ext_cover q hqS 10 hdisj10
  have h8_fst : (r b8).1 = 8 := by
    have hlt := hr_lt b8; have hf := (hq_edge_in_free b8 hb8).1
    rcases hi8 with h1 | h2
    · exact h1.symm
    · rw [← h2] at hlt
      have hdec : ∀ u : Fin 16, u < 8 → u ∈ ({8,9,10,11,12,13,14,15} : Finset (Fin 16)) → False := by decide
      exact False.elim (hdec (r b8).1 hlt hf)
  have h9_fst : (r b9).1 = 9 := by
    have hlt := hr_lt b9; have hf := (hq_edge_in_free b9 hb9).1
    have hd := (hq_edge_in_free b9 hb9).2.2
    rcases hi9 with h1 | h2
    · exact h1.symm
    · rw [← h2] at hlt hd
      have hdec : ∀ u : Fin 16, u < 9 → u ∈ ({8,9,10,11,12,13,14,15} : Finset (Fin 16)) →
          decide (C[u.val]!.1 ≠ C[(9 : Fin 16).val]!.1 ∧ C[u.val]!.1 ≠ C[(9 : Fin 16).val]!.2 ∧
                  C[u.val]!.2 ≠ C[(9 : Fin 16).val]!.1 ∧ C[u.val]!.2 ≠ C[(9 : Fin 16).val]!.2) = true → False := by decide
      exact False.elim (hdec (r b9).1 hlt hf hd)
  have h10_fst : (r b10).1 = 10 := by
    have hlt := hr_lt b10; have hf := (hq_edge_in_free b10 hb10).1
    have hd := (hq_edge_in_free b10 hb10).2.2
    rcases hi10 with h1 | h2
    · exact h1.symm
    · rw [← h2] at hlt hd
      have hdec : ∀ u : Fin 16, u < 10 → u ∈ ({8,9,10,11,12,13,14,15} : Finset (Fin 16)) →
          decide (C[u.val]!.1 ≠ C[(10 : Fin 16).val]!.1 ∧ C[u.val]!.1 ≠ C[(10 : Fin 16).val]!.2 ∧
                  C[u.val]!.2 ≠ C[(10 : Fin 16).val]!.1 ∧ C[u.val]!.2 ≠ C[(10 : Fin 16).val]!.2) = true → False := by decide
      exact False.elim (hdec (r b10).1 hlt hf hd)
  have hb89 : b8 ≠ b9 := fun h => by rw [h, h9_fst] at h8_fst; cases h8_fst
  have hb810 : b8 ≠ b10 := fun h => by rw [h, h10_fst] at h8_fst; cases h8_fst
  have hb910 : b9 ≠ b10 := fun h => by rw [h, h10_fst] at h9_fst; cases h9_fst
  have hrem_card : ((B q \ {b8, b9, b10}) : Finset (Fin 72)).card = 1 := by
    have hsub : ({b8, b9, b10} : Finset (Fin 72)) ⊆ B q := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    rw [card_sdiff_of_subset hsub, hqB_card, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hb910]
    · simp [hb89, hb810]
  obtain ⟨b4, hb4s⟩ := card_eq_one.mp hrem_card
  have hb4m : b4 ∈ B q \ {b8, b9, b10} := hb4s ▸ mem_singleton_self b4
  obtain ⟨hb4, hb4ne⟩ := mem_sdiff.mp hb4m
  simp only [mem_insert, mem_singleton, not_or] at hb4ne
  obtain ⟨hb48, hb49, hb410⟩ := hb4ne
  have hBq_eq : B q = {b8, b9, b10, b4} := by
    apply eq_of_subset_of_card_le
    · intro x hx
      by_cases h1 : x ∈ ({b8, b9, b10} : Finset (Fin 72))
      · simp only [mem_insert, mem_singleton] at h1 ⊢
        rcases h1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · have hx' : x ∈ B q \ {b8, b9, b10} := mem_sdiff.mpr ⟨hx, h1⟩
        rw [hb4s, mem_singleton] at hx'
        simp [hx']
    · rw [hqB_card, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [Ne.symm hb410]
      · simp [hb910, Ne.symm hb49]
      · simp [hb89, hb810, Ne.symm hb48]
  -- Endpoints of b8, b9, b10, b4 are pairwise distinct and all in {11..15} for the 5 non-{8,9,10} vertices
  have hdisj_end (x y : Fin 72) (hx : x ∈ B q) (hy : y ∈ B q) (hxy : x ≠ y)
      (u : Fin 16) (hux : u = (r x).1 ∨ u = (r x).2) (huy : u = (r y).1 ∨ u = (r y).2) : False := by
    have hdu : Disjoint (A (c u).val) (A q) := by
      rcases hux with rfl | rfl
      · exact (ext_edge_prop q hqS x hx).2.1
      · exact (ext_edge_prop q hqS x hx).2.2
    obtain ⟨_, _, hu⟩ := ext_cover q hqS u hdu
    exact hxy ((hu x ⟨hx, hux⟩).trans (hu y ⟨hy, huy⟩).symm)
  have hge11_of_free (u : Fin 16) (hf : u ∈ ({8,9,10,11,12,13,14,15} : Finset (Fin 16)))
      (h8 : u ≠ 8) (h9 : u ≠ 9) (h10 : u ≠ 10) : 11 ≤ u.val := by
    have hdec : ∀ v : Fin 16, v ∈ ({8,9,10,11,12,13,14,15} : Finset (Fin 16)) →
        v ≠ 8 → v ≠ 9 → v ≠ 10 → 11 ≤ v.val := by decide
    exact hdec u hf h8 h9 h10
  have ha_ge : 11 ≤ (r b8).2.val :=
    hge11_of_free (r b8).2 (hq_edge_in_free b8 hb8).2.1
      (fun h => ne_of_lt (hr_lt b8) (h8_fst.trans h.symm))
      (fun h => hdisj_end b8 b9 hb8 hb9 hb89 9 (Or.inr h.symm) (Or.inl h9_fst.symm))
      (fun h => hdisj_end b8 b10 hb8 hb10 hb810 10 (Or.inr h.symm) (Or.inl h10_fst.symm))
  have hb_ge : 11 ≤ (r b9).2.val :=
    hge11_of_free (r b9).2 (hq_edge_in_free b9 hb9).2.1
      (fun h => hdisj_end b9 b8 hb9 hb8 hb89.symm 8 (Or.inr h.symm) (Or.inl h8_fst.symm))
      (fun h => ne_of_lt (hr_lt b9) (h9_fst.trans h.symm))
      (fun h => hdisj_end b9 b10 hb9 hb10 hb910 10 (Or.inr h.symm) (Or.inl h10_fst.symm))
  have hc_ge : 11 ≤ (r b10).2.val :=
    hge11_of_free (r b10).2 (hq_edge_in_free b10 hb10).2.1
      (fun h => hdisj_end b10 b8 hb10 hb8 hb810.symm 8 (Or.inr h.symm) (Or.inl h8_fst.symm))
      (fun h => hdisj_end b10 b9 hb10 hb9 hb910.symm 9 (Or.inr h.symm) (Or.inl h9_fst.symm))
      (fun h => ne_of_lt (hr_lt b10) (h10_fst.trans h.symm))
  have hd1_ge : 11 ≤ (r b4).1.val :=
    hge11_of_free (r b4).1 (hq_edge_in_free b4 hb4).1
      (fun h => hdisj_end b4 b8 hb4 hb8 hb48 8 (Or.inl h.symm) (Or.inl h8_fst.symm))
      (fun h => hdisj_end b4 b9 hb4 hb9 hb49 9 (Or.inl h.symm) (Or.inl h9_fst.symm))
      (fun h => hdisj_end b4 b10 hb4 hb10 hb410 10 (Or.inl h.symm) (Or.inl h10_fst.symm))
  have hd2_ge : 11 ≤ (r b4).2.val :=
    hge11_of_free (r b4).2 (hq_edge_in_free b4 hb4).2.1
      (fun h => hdisj_end b4 b8 hb4 hb8 hb48 8 (Or.inr h.symm) (Or.inl h8_fst.symm))
      (fun h => hdisj_end b4 b9 hb4 hb9 hb49 9 (Or.inr h.symm) (Or.inl h9_fst.symm))
      (fun h => hdisj_end b4 b10 hb4 hb10 hb410 10 (Or.inr h.symm) (Or.inl h10_fst.symm))
  let a5 : Fin 5 := ⟨(r b8).2.val - 11, by omega⟩
  let b5 : Fin 5 := ⟨(r b9).2.val - 11, by omega⟩
  let c5 : Fin 5 := ⟨(r b10).2.val - 11, by omega⟩
  let d1_5 : Fin 5 := ⟨(r b4).1.val - 11, by omega⟩
  let d2_5 : Fin 5 := ⟨(r b4).2.val - 11, by omega⟩
  let sh (k : Fin 5) : Fin 16 := ⟨k.val + 11, by omega⟩
  have ha5 : sh a5 = (r b8).2 := Fin.ext (by dsimp [sh, a5]; omega)
  have hb5 : sh b5 = (r b9).2 := Fin.ext (by dsimp [sh, b5]; omega)
  have hc5 : sh c5 = (r b10).2 := Fin.ext (by dsimp [sh, c5]; omega)
  have hd1_5_eq : sh d1_5 = (r b4).1 := Fin.ext (by dsimp [sh, d1_5]; omega)
  have hd2_5_eq : sh d2_5 = (r b4).2 := Fin.ext (by dsimp [sh, d2_5]; omega)
  have hImg_eq : (B q).image r = {(8, sh a5), (9, sh b5), (10, sh c5), (sh d1_5, sh d2_5)} := by
    rw [hBq_eq]
    simp only [image_insert, image_singleton]
    have e8 : r b8 = (8, sh a5) := Prod.ext h8_fst ha5.symm
    have e9 : r b9 = (9, sh b5) := Prod.ext h9_fst hb5.symm
    have e10 : r b10 = (10, sh c5) := Prod.ext h10_fst hc5.symm
    have e4 : r b4 = (sh d1_5, sh d2_5) := Prod.ext hd1_5_eq.symm hd2_5_eq.symm
    rw [e8, e9, e10, e4]
  have hsh_inj : Function.Injective sh := fun u v h => Fin.ext (by have := congrArg Fin.val h; dsimp [sh] at this; omega)
  have hmem8 := match_01_classify a5 b5 c5 d1_5 d2_5
    (fun h => hdisj_end b8 b9 hb8 hb9 hb89 (r b8).2 (Or.inr rfl) (Or.inr (ha5.symm.trans ((congrArg sh h).trans hb5))))
    (fun h => hdisj_end b8 b10 hb8 hb10 hb810 (r b8).2 (Or.inr rfl) (Or.inr (ha5.symm.trans ((congrArg sh h).trans hc5))))
    (fun h => hdisj_end b8 b4 hb8 hb4 (Ne.symm hb48) (r b8).2 (Or.inr rfl) (Or.inl (ha5.symm.trans ((congrArg sh h).trans hd1_5_eq))))
    (fun h => hdisj_end b8 b4 hb8 hb4 (Ne.symm hb48) (r b8).2 (Or.inr rfl) (Or.inr (ha5.symm.trans ((congrArg sh h).trans hd2_5_eq))))
    (fun h => hdisj_end b9 b10 hb9 hb10 hb910 (r b9).2 (Or.inr rfl) (Or.inr (hb5.symm.trans ((congrArg sh h).trans hc5))))
    (fun h => hdisj_end b9 b4 hb9 hb4 (Ne.symm hb49) (r b9).2 (Or.inr rfl) (Or.inl (hb5.symm.trans ((congrArg sh h).trans hd1_5_eq))))
    (fun h => hdisj_end b9 b4 hb9 hb4 (Ne.symm hb49) (r b9).2 (Or.inr rfl) (Or.inr (hb5.symm.trans ((congrArg sh h).trans hd2_5_eq))))
    (fun h => hdisj_end b10 b4 hb10 hb4 (Ne.symm hb410) (r b10).2 (Or.inr rfl) (Or.inl (hc5.symm.trans ((congrArg sh h).trans hd1_5_eq))))
    (fun h => hdisj_end b10 b4 hb10 hb4 (Ne.symm hb410) (r b10).2 (Or.inr rfl) (Or.inr (hc5.symm.trans ((congrArg sh h).trans hd2_5_eq))))
    (by have := hr_lt b4; change d1_5.val < d2_5.val; dsimp [d1_5, d2_5]; omega)
    (by have hd := (hq_edge_in_free b8 hb8).2.2; rw [h8_fst, ← ha5] at hd; exact hd)
    (by have hd := (hq_edge_in_free b9 hb9).2.2; rw [h9_fst, ← hb5] at hd; exact hd)
    (by have hd := (hq_edge_in_free b10 hb10).2.2; rw [h10_fst, ← hc5] at hd; exact hd)
    (by have hd := (hq_edge_in_free b4 hb4).2.2; rw [← hd1_5_eq, ← hd2_5_eq] at hd; exact hd)
  rw [← hImg_eq] at hmem8
  exact ⟨c, r, t1, t2, q, hr_inj, hr_lt, hc_spec, hr_iff, ht1S, ht1A, ht1B, ht2S, ht2A, ht2B, hqS, hqA, hmem8⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2
  dsimp only
  rintro ⟨M0, S, cardS, rows0, heavyS0, lightS0, inside0, outside0, rowPairs0, colPairs0, max3_0, twoT0, _, e, hword0⟩
  -- Relabel heavy rows by e so word M S (Equiv.refl _) = 0x35a5807
  let rPerm (f : Equiv.Perm (Fin 8)) : Equiv.Perm (Fin 8 ⊕ Fin 72) := Equiv.sumCongr f (Equiv.refl (Fin 72))
  let M : Fin 8 ⊕ Fin 72 → Fin 111 → Bool := fun l p => M0 (rPerm e l) p
  have M_card_A (p : Fin 111) :
      (univ.filter fun a : Fin 8 => M (.inl a) p = true).card =
      (univ.filter fun a : Fin 8 => M0 (.inl a) p = true).card :=
    card_filter_relabel e (fun a => M0 (.inl a) p = true)
  have M_rows (l) : (univ.filter fun p => M l p = true).card = 11 := rows0 (rPerm e l)
  have M_heavyS (a : Fin 8) : (S.filter fun p => M (.inl a) p = true).card = 4 := heavyS0 (e a)
  have M_lightS (b : Fin 72) : (S.filter fun p => M (.inr b) p = true).card = 2 := lightS0 b
  have M_inside (p : Fin 111) (hp : p ∈ S) :
      (univ.filter fun a : Fin 8 => M (.inl a) p = true).card = 2 ∧
      (univ.filter fun b : Fin 72 => M (.inr b) p = true).card = 9 := by
    rw [M_card_A]; exact inside0 p hp
  have M_outside (p : Fin 111) (hp : p ∉ S) :
      2 * (univ.filter fun a : Fin 8 => M (.inl a) p = true).card +
      (univ.filter fun b : Fin 72 => M (.inr b) p = true).card = 8 := by
    rw [M_card_A]; exact outside0 p hp
  have M_rowPairs (l m) (hne : l ≠ m) : ∃! p, M l p = true ∧ M m p = true :=
    rowPairs0 (rPerm e l) (rPerm e m) (fun h => hne ((rPerm e).injective h))
  have M_colPairs (p q) (hne : p ≠ q) (l m) (hlp : M l p = true) (hlq : M l q = true)
      (hmp : M m p = true) (hmq : M m q = true) : l = m :=
    (rPerm e).injective (colPairs0 p q hne (rPerm e l) (rPerm e m) hlp hlq hmp hmq)
  have M_max3 (p : Fin 111) (hp : p ∉ S) :
      (univ.filter fun a : Fin 8 => M (.inl a) p = true).card ≤ 3 := by
    rw [M_card_A]; exact max3_0 p hp
  have M_twoT : (univ.filter fun p => p ∉ S ∧ (univ.filter fun a : Fin 8 => M (.inl a) p = true).card = 3).card = 2 := by
    simpa only [M_card_A] using twoT0
  have M_word :
      let E : List (Fin 8 × Fin 8) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
      ((E.zipIdx.map fun ((a,b),i) => if decide (b ≠ a ∧ ∃ x ∉ S, M (.inl a) x = true ∧ M (.inl b) x = true) then 2^i else 0).foldr Nat.lor 0) = 0x35a5807 :=
    hword0
  obtain ⟨c, r, t1, t2, q, hr_inj, hr_lt, hc_spec, hr_iff, ht1S, ht1A, ht1B, ht2S, ht2A, ht2B, hqS, hqA, hq8⟩ :=
    extract_normalized cardS M_rows M_heavyS M_lightS M_inside M_outside M_rowPairs M_colPairs M_max3 M_twoT M_word
  dsimp only at hc_spec ht1A ht1B ht2A ht2B hqA hq8
  -- Helper to transport a normalized configuration by an involution automorphism f of 0x35a5807
  let E : List (Fin 8 × Fin 8) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
  let C0 : List (Fin 8 × Fin 8) := [(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5),(2,6),(3,4),(3,7),(4,6),(5,7),(6,7)]
  have apply_aut (f : Equiv.Perm (Fin 8)) (hf_inv : ∀ a, f (f a) = a)
      (hf_edge : ∀ i j : Fin 28,
        ({f E[i.val]!.1, f E[i.val]!.2} : Finset (Fin 8)) = {E[j.val]!.1, E[j.val]!.2} →
        (0x35a5807 : Nat).testBit i.val = (0x35a5807 : Nat).testBit j.val)
      (p16 : Fin 16 → Fin 16)
      (hp16 : ∀ i : Fin 16, p16 (p16 i) = i ∧
        ({f C0[i.val]!.1, f C0[i.val]!.2} : Finset (Fin 8)) = {C0[(p16 i).val]!.1, C0[(p16 i).val]!.2})
      (hf_t1 : ({2, 4, 7} : Finset (Fin 8)).image f = {3, 5, 6})
      (hf_t2 : ({3, 5, 6} : Finset (Fin 8)).image f = {2, 4, 7})
      (hf_q : ({0, 1} : Finset (Fin 8)).image f = {0, 1}) :
      let ord (e : Fin 16 × Fin 16) : Fin 16 × Fin 16 :=
        if p16 e.1 < p16 e.2 then (p16 e.1, p16 e.2) else (p16 e.2, p16 e.1)
      ∃ (N : Fin 8 ⊕ Fin 72 → Fin 111 → Bool) (c' : Fin 16 ≃ ↥S) (r' : Fin 72 → Fin 16 × Fin 16),
        (∀ l, (univ.filter fun p => N l p = true).card = 11) ∧
        (∀ a : Fin 8, (S.filter fun p => N (.inl a) p = true).card = 4) ∧
        (∀ b : Fin 72, (S.filter fun p => N (.inr b) p = true).card = 2) ∧
        (∀ p ∈ S, (univ.filter fun a : Fin 8 => N (.inl a) p = true).card = 2 ∧
          (univ.filter fun b : Fin 72 => N (.inr b) p = true).card = 9) ∧
        (∀ p ∉ S, 2 * (univ.filter fun a : Fin 8 => N (.inl a) p = true).card +
          (univ.filter fun b : Fin 72 => N (.inr b) p = true).card = 8) ∧
        (∀ l m, l ≠ m → ∃! p, N l p = true ∧ N m p = true) ∧
        (∀ p q, p ≠ q → ∀ l m, N l p = true → N l q = true → N m p = true → N m q = true → l = m) ∧
        (∀ p ∉ S, (univ.filter fun a : Fin 8 => N (.inl a) p = true).card ≤ 3) ∧
        (univ.filter fun p => p ∉ S ∧ (univ.filter fun a : Fin 8 => N (.inl a) p = true).card = 3).card = 2 ∧
        ((E.zipIdx.map fun ((a,b),i) => if decide (b ≠ a ∧ ∃ x ∉ S, N (.inl a) x = true ∧ N (.inl b) x = true) then 2^i else 0).foldr Nat.lor 0) = 0x35a5807 ∧
        Function.Injective r' ∧ (∀ b, (r' b).1 < (r' b).2) ∧
        (∀ i, (univ.filter fun a : Fin 8 => N (.inl a) (c' i).val = true) = {C0[i.val]!.1, C0[i.val]!.2}) ∧
        (∀ b i, N (.inr b) (c' i).val = true ↔ i = (r' b).1 ∨ i = (r' b).2) ∧
        (univ.filter fun a : Fin 8 => N (.inl a) t2 = true) = {2, 4, 7} ∧
        (univ.filter fun b : Fin 72 => N (.inr b) t2 = true).image r' = ({(0,4),(3,6)} : Finset (Fin 16 × Fin 16)).image ord ∧
        (univ.filter fun a : Fin 8 => N (.inl a) t1 = true) = {3, 5, 6} ∧
        (univ.filter fun b : Fin 72 => N (.inr b) t1 = true).image r' = ({(1,5),(2,7)} : Finset (Fin 16 × Fin 16)).image ord ∧
        (univ.filter fun a : Fin 8 => N (.inl a) q = true) = {0, 1} ∧
        (univ.filter fun b : Fin 72 => N (.inr b) q = true).image r' = ((univ.filter fun b : Fin 72 => M (.inr b) q = true).image r).image ord := by
    let ord (e : Fin 16 × Fin 16) : Fin 16 × Fin 16 :=
      if p16 e.1 < p16 e.2 then (p16 e.1, p16 e.2) else (p16 e.2, p16 e.1)
    let N : Fin 8 ⊕ Fin 72 → Fin 111 → Bool := fun l p => M (rPerm f l) p
    let ep16 : Equiv.Perm (Fin 16) := ⟨p16, p16, fun i => (hp16 i).1, fun i => (hp16 i).1⟩
    let c' : Fin 16 ≃ ↥S := ep16.trans c
    let r' : Fin 72 → Fin 16 × Fin 16 := fun b => ord (r b)
    have N_A_eq (x : Fin 111) :
        (univ.filter fun a : Fin 8 => N (.inl a) x = true) =
        (univ.filter fun a : Fin 8 => M (.inl a) x = true).image f := by
      ext a
      simp only [N, rPerm, Equiv.sumCongr_apply, Sum.map_inl, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro h; exact ⟨f a, h, hf_inv a⟩
      · rintro ⟨b, hb, rfl⟩; rwa [hf_inv b]
    have N_card_A (x : Fin 111) :
        (univ.filter fun a : Fin 8 => N (.inl a) x = true).card =
        (univ.filter fun a : Fin 8 => M (.inl a) x = true).card :=
      card_filter_relabel f (fun a => M (.inl a) x = true)
    have hE_len : E.length = 28 := by decide
    have N_word :
        ((E.zipIdx.map fun ((a,b),i) => if decide (b ≠ a ∧ ∃ x ∉ S, N (.inl a) x = true ∧ N (.inl b) x = true) then 2^i else 0).foldr Nat.lor 0) = 0x35a5807 := by
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : k < 28
      · have hlt : k < E.length := by rw [hE_len]; exact hk
        rw [bitMask_getElem E (fun a b => decide (b ≠ a ∧ ∃ x ∉ S, N (.inl a) x = true ∧ N (.inl b) x = true)) k hlt]
        let ki : Fin 28 := ⟨k, hk⟩
        have hab : E[ki.val]!.1 < E[ki.val]!.2 := by
          have : ∀ i : Fin 28, E[i.val]!.1 < E[i.val]!.2 := by decide
          exact this ki
        have hfne : f E[ki.val]!.1 ≠ f E[ki.val]!.2 := fun h => ne_of_lt hab (f.injective h)
        have hex_j : ∃ j : Fin 28, ({f E[ki.val]!.1, f E[ki.val]!.2} : Finset (Fin 8)) = {E[j.val]!.1, E[j.val]!.2} := by
          rcases lt_or_gt_of_ne hfne with h1 | h2
          · obtain ⟨j, hj⟩ := pair_in_E_iff _ _ h1
            exact ⟨j, by rw [hj]⟩
          · obtain ⟨j, hj⟩ := pair_in_E_iff _ _ h2
            exact ⟨j, by rw [hj, pair_comm]⟩
        obtain ⟨j, hj⟩ := hex_j
        have hf_eq : (0x35a5807 : Nat).testBit k = (0x35a5807 : Nat).testBit j.val := hf_edge ki j hj
        rw [hf_eq]
        have hlt_j : j.val < E.length := by rw [hE_len]; exact j.isLt
        have hMj : (0x35a5807 : Nat).testBit j.val =
            decide (E[j.val]!.2 ≠ E[j.val]!.1 ∧ ∃ x ∉ S, M (.inl E[j.val]!.1) x = true ∧ M (.inl E[j.val]!.2) x = true) := by
          rw [← M_word]
          have hbg := bitMask_getElem E (fun a b => decide (b ≠ a ∧ ∃ x ∉ S, M (.inl a) x = true ∧ M (.inl b) x = true)) j.val hlt_j
          have hEj : E[j.val] = E[j.val]! := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt_j]
          rw [hEj] at hbg
          exact hbg
        rw [hMj]
        apply Bool.eq_iff_iff.mpr
        have hEk : E[k] = E[ki.val]! := by simp [ki, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        rw [hEk]
        have hEj_lt : E[j.val]!.1 < E[j.val]!.2 := by
          have : ∀ i : Fin 28, E[i.val]!.1 < E[i.val]!.2 := by decide
          exact this j
        simp only [decide_eq_true_eq, N, rPerm, Equiv.sumCongr_apply, Sum.map_inl]
        have hpair_eq : (E[j.val]!.1 = f E[ki.val]!.1 ∧ E[j.val]!.2 = f E[ki.val]!.2) ∨
            (E[j.val]!.1 = f E[ki.val]!.2 ∧ E[j.val]!.2 = f E[ki.val]!.1) := by
          have hm1 : E[j.val]!.1 ∈ ({f E[ki.val]!.1, f E[ki.val]!.2} : Finset (Fin 8)) := by rw [hj]; simp
          have hm2 : E[j.val]!.2 ∈ ({f E[ki.val]!.1, f E[ki.val]!.2} : Finset (Fin 8)) := by rw [hj]; simp
          simp only [mem_insert, mem_singleton] at hm1 hm2
          rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
          · exact False.elim (ne_of_lt hEj_lt (h1.trans h2.symm))
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact False.elim (ne_of_lt hEj_lt (h1.trans h2.symm))
        rcases hpair_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
          exact and_congr (iff_of_true (ne_of_gt hab) hfne.symm) Iff.rfl
        · rw [h1, h2]
          refine and_congr (iff_of_true (ne_of_gt hab) hfne) ?_
          constructor <;> rintro ⟨x, hx, ha, hb⟩ <;> exact ⟨x, hx, hb, ha⟩
      · have h0 : (0x35a5807 : Nat).testBit k = false :=
          Nat.testBit_lt_two_pow ((by decide : (0x35a5807 : Nat) < 2^28).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hk)))
        rw [h0]
        cases hv : ((E.zipIdx.map fun ((a,b),i) => if decide (b ≠ a ∧ ∃ x ∉ S, N (.inl a) x = true ∧ N (.inl b) x = true) then 2^i else 0).foldr Nat.lor 0).testBit k with
        | false => rfl
        | true =>
          obtain ⟨n, hn, hb⟩ := (foldr_lor_testBit _ _).mp hv
          obtain ⟨⟨⟨a, b⟩, j⟩, hj, rfl⟩ := List.mem_map.mp hn
          dsimp only at hb
          split_ifs at hb with hc
          · have hjk : j = k := by simpa [Nat.testBit_two_pow] using hb
            have hget := List.mk_mem_zipIdx_iff_getElem?.mp hj
            have hlt : j < E.length := by
              by_contra hge
              rw [List.getElem?_eq_none (Nat.le_of_not_gt hge)] at hget
              cases hget
            omega
          · simp at hb
    refine ⟨N, c', r', fun l => M_rows _, fun a => M_heavyS _, M_lightS,
      fun p hp => by rw [N_card_A]; exact M_inside p hp,
      fun p hp => by rw [N_card_A]; exact M_outside p hp,
      fun l m hne => M_rowPairs _ _ (fun h => hne ((rPerm f).injective h)),
      fun p q hne l m h1 h2 h3 h4 => (rPerm f).injective (M_colPairs p q hne _ _ h1 h2 h3 h4),
      fun p hp => by rw [N_card_A]; exact M_max3 p hp,
      by simpa only [N_card_A] using M_twoT,
      N_word, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b1 b2 heq
      apply hr_inj
      have hp_inj : Function.Injective p16 := ep16.injective
      have h1 : p16 (r b1).1 ≠ p16 (r b1).2 := fun h => ne_of_lt (hr_lt b1) (hp_inj h)
      have h2 : p16 (r b2).1 ≠ p16 (r b2).2 := fun h => ne_of_lt (hr_lt b2) (hp_inj h)
      dsimp only [r', ord] at heq
      split_ifs at heq with c1 c2 c2
      · exact Prod.ext (hp_inj (congrArg Prod.fst heq)) (hp_inj (congrArg Prod.snd heq))
      · have e1 := hp_inj (congrArg Prod.fst heq); have e2 := hp_inj (congrArg Prod.snd heq)
        have := hr_lt b1; rw [e1, e2] at this; exact False.elim (lt_asymm this (hr_lt b2))
      · have e1 := hp_inj (congrArg Prod.fst heq); have e2 := hp_inj (congrArg Prod.snd heq)
        have := hr_lt b2; rw [← e1, ← e2] at this; exact False.elim (lt_asymm this (hr_lt b1))
      · exact Prod.ext (hp_inj (congrArg Prod.snd heq)) (hp_inj (congrArg Prod.fst heq))
    · intro b
      dsimp only [r', ord]
      have hne : p16 (r b).1 ≠ p16 (r b).2 := fun h => ne_of_lt (hr_lt b) (ep16.injective h)
      split_ifs with hlt
      · exact hlt
      · exact lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
    · intro i
      rw [N_A_eq]
      change (univ.filter fun a : Fin 8 => M (.inl a) (c (p16 i)).val = true).image f = _
      rw [hc_spec (p16 i), image_insert, image_singleton]
      have h1 := (hp16 (p16 i)).2
      rw [(hp16 i).1] at h1
      exact h1
    · intro b i
      change M (.inr b) (c (p16 i)).val = true ↔ i = (ord (r b)).1 ∨ i = (ord (r b)).2
      rw [hr_iff b (p16 i)]
      dsimp only [ord]
      split_ifs
      · constructor
        · rintro (h | h)
          · left; have := congrArg p16 h; rwa [(hp16 i).1] at this
          · right; have := congrArg p16 h; rwa [(hp16 i).1] at this
        · rintro (rfl | rfl)
          · left; exact (hp16 _).1
          · right; exact (hp16 _).1
      · constructor
        · rintro (h | h)
          · right; have := congrArg p16 h; rwa [(hp16 i).1] at this
          · left; have := congrArg p16 h; rwa [(hp16 i).1] at this
        · rintro (rfl | rfl)
          · right; exact (hp16 _).1
          · left; exact (hp16 _).1
    · rw [N_A_eq, ht2A, hf_t2]
    · change (univ.filter fun b : Fin 72 => M (.inr b) t2 = true).image (ord ∘ r) = _
      rw [← Finset.image_image, ht2B]
    · rw [N_A_eq, ht1A, hf_t1]
    · change (univ.filter fun b : Fin 72 => M (.inr b) t1 = true).image (ord ∘ r) = _
      rw [← Finset.image_image, ht1B]
    · rw [N_A_eq, hqA, hf_q]
    · change (univ.filter fun b : Fin 72 => M (.inr b) q = true).image (ord ∘ r) = _
      rw [← Finset.image_image]
  have hC_eq : (E.zipIdx.filter fun x => !(0x35a5807 : Nat).testBit x.2).map Prod.fst = C0 := C_list_exact
  have hc_spec' : ∀ i : Fin 16,
      (univ.filter fun l : Fin 8 => M (.inl l) (c i).val = true) =
      {((E.zipIdx.filter fun x => !(0x35a5807 : Nat).testBit x.2).map Prod.fst)[i.val]!.1,
       ((E.zipIdx.filter fun x => !(0x35a5807 : Nat).testBit x.2).map Prod.fst)[i.val]!.2} := by
    intro i; rw [hC_eq]; exact hc_spec i
  simp only [mem_insert, mem_singleton] at hq8
  rcases hq8 with hm | hm | hm | hm | hm | hm | hm | hm
  · exact h1 ⟨M, S, c, r, t1, t2, q, cardS, M_rows, M_heavyS, M_lightS, M_inside, M_outside,
      M_rowPairs, M_colPairs, M_max3, M_twoT, M_word, hr_inj, hr_lt, hc_spec',
      hr_iff, ht1S, ht1A, ht1B, ht2S, ht2A, ht2B, hqS, hqA, hm⟩
  · exact h2 ⟨M, S, c, r, t1, t2, q, cardS, M_rows, M_heavyS, M_lightS, M_inside, M_outside,
      M_rowPairs, M_colPairs, M_max3, M_twoT, M_word, hr_inj, hr_lt, hc_spec',
      hr_iff, ht1S, ht1A, ht1B, ht2S, ht2A, ht2B, hqS, hqA, hm⟩
  · -- m[2] -> m[1] via aut1
    let f1 : Equiv.Perm (Fin 8) := (Equiv.swap 2 3).trans ((Equiv.swap 4 5).trans (Equiv.swap 6 7))
    let p1 (i : Fin 16) : Fin 16 := ([1,0,3,2,5,4,7,6,8,11,12,9,10,14,13,15] : List (Fin 16))[i.val]!
    obtain ⟨N, c', r', r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20⟩ :=
      apply_aut f1 (by decide) aut1_preserves_0x35a5807 p1 aut1_action_match.1 (by decide) (by decide) (by decide)
    rw [hm, aut1_action_match.2.2.1] at r20
    rw [aut1_action_match.2.2.2.2] at r16
    rw [aut1_action_match.2.2.2.1] at r18
    exact h2 ⟨N, S, c', r', t2, t1, q, cardS, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12,
      fun i => by rw [hC_eq]; exact r13 i, r14, ht2S, r15, r16, ht1S, r17, r18, hqS, r19, r20⟩
  · -- m[3] -> m[0] via aut1
    let f1 : Equiv.Perm (Fin 8) := (Equiv.swap 2 3).trans ((Equiv.swap 4 5).trans (Equiv.swap 6 7))
    let p1 (i : Fin 16) : Fin 16 := ([1,0,3,2,5,4,7,6,8,11,12,9,10,14,13,15] : List (Fin 16))[i.val]!
    obtain ⟨N, c', r', r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20⟩ :=
      apply_aut f1 (by decide) aut1_preserves_0x35a5807 p1 aut1_action_match.1 (by decide) (by decide) (by decide)
    rw [hm, aut1_action_match.2.1] at r20
    rw [aut1_action_match.2.2.2.2] at r16
    rw [aut1_action_match.2.2.2.1] at r18
    exact h1 ⟨N, S, c', r', t2, t1, q, cardS, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12,
      fun i => by rw [hC_eq]; exact r13 i, r14, ht2S, r15, r16, ht1S, r17, r18, hqS, r19, r20⟩
  · exact h4 ⟨M, S, c, r, t1, t2, q, cardS, M_rows, M_heavyS, M_lightS, M_inside, M_outside,
      M_rowPairs, M_colPairs, M_max3, M_twoT, M_word, hr_inj, hr_lt, hc_spec',
      hr_iff, ht1S, ht1A, ht1B, ht2S, ht2A, ht2B, hqS, hqA, Or.inl hm⟩
  · exact h3 ⟨M, S, c, r, t1, t2, q, cardS, M_rows, M_heavyS, M_lightS, M_inside, M_outside,
      M_rowPairs, M_colPairs, M_max3, M_twoT, M_word, hr_inj, hr_lt, hc_spec',
      hr_iff, ht1S, ht1A, ht1B, ht2S, ht2A, ht2B, hqS, hqA, hm⟩
  · -- m[6] -> m[5] via aut2
    let f2 : Equiv.Perm (Fin 8) := (Equiv.swap 0 1).trans ((Equiv.swap 2 6).trans ((Equiv.swap 3 7).trans (Equiv.swap 4 5)))
    let p2 (i : Fin 16) : Fin 16 := ([7,6,4,5,2,3,1,0,15,13,10,14,12,9,11,8] : List (Fin 16))[i.val]!
    obtain ⟨N, c', r', r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20⟩ :=
      apply_aut f2 (by decide) aut2_preserves_0x35a5807 p2 aut2_action_match.1 (by decide) (by decide) (by decide)
    rw [hm, aut2_action_match.2.1] at r20
    rw [aut2_action_match.2.2.2] at r16
    rw [aut2_action_match.2.2.1] at r18
    exact h3 ⟨N, S, c', r', t2, t1, q, cardS, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12,
      fun i => by rw [hC_eq]; exact r13 i, r14, ht2S, r15, r16, ht1S, r17, r18, hqS, r19, r20⟩
  · exact h4 ⟨M, S, c, r, t1, t2, q, cardS, M_rows, M_heavyS, M_lightS, M_inside, M_outside,
      M_rowPairs, M_colPairs, M_max3, M_twoT, M_word, hr_inj, hr_lt, hc_spec',
      hr_iff, ht1S, ht1A, ht1B, ht2S, ht2A, ht2B, hqS, hqA, Or.inr hm⟩

end

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
