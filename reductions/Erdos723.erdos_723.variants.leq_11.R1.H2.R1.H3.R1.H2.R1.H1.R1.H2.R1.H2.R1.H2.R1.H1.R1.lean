import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise

-- Credit: @LordMike
-- Port of reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean by its author onto the identical hypothesis statement Erdos723.erdos_723.variants.leq_11.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.

/-! Project Carter's fourth sparse weight-16 starting matrix (0x3da1087, Scales)
to an unordered 95-block packing of partitions of the 16-point support, split on
whether the pivot two-secant {(0,4),(1,5)} lies in a 6-block. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  let Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
  let P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
  let pt (i j : Fin 8) (h : i < j) : P := .inl (.inl ⟨(i,j),h⟩)
  let S := ((univ : Finset Q).filter (fun e =>
    (0x3da1087 : ℕ).testBit (e.1.1.val*(15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1) = false)).image
    (fun e => (Sum.inl (Sum.inl e) : P))
  let star (a : Fin 8) := S.filter (fun p => Sum.elim (Sum.elim
    (fun e : Q => decide (a = e.1.1 ∨ a = e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a = t.1))) (fun _ => false) p = true)
  let C := S.powersetCard 2 \ (univ : Finset (Fin 8)).biUnion (fun a => (star a).powersetCard 2)
  let row : Fin 8 ⊕ ↥C → Finset P := Sum.elim star Subtype.val
  ¬ ∃ b : ↥C, b.val = {pt 0 4 (by decide), pt 1 5 (by decide)} ∧
    ∃ F : Finset (Finset (Fin 8 ⊕ ↥C)), F.card = 95 ∧
      (∀ t ∈ F, ∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ row l) ∧
      (∀ t ∈ F, ∀ u ∈ F, t ≠ u → (t ∩ u).card ≤ 1) ∧
      (∀ l m, l ≠ m → Disjoint (row l) (row m) → ∃! t, t ∈ F ∧ l ∈ t ∧ m ∈ t) ∧
      (F.filter (fun t => t.card = 6)).card = 12 ∧
      (F.filter (fun t => t.card = 7)).card = 32 ∧
      (F.filter (fun t => t.card = 8)).card = 51 ∧
      ∃ t ∈ F, t.card = 6 ∧ Sum.inr b ∈ t

def H2 : Prop :=
  let Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
  let P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
  let pt (i j : Fin 8) (h : i < j) : P := .inl (.inl ⟨(i,j),h⟩)
  let S := ((univ : Finset Q).filter (fun e =>
    (0x3da1087 : ℕ).testBit (e.1.1.val*(15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1) = false)).image
    (fun e => (Sum.inl (Sum.inl e) : P))
  let star (a : Fin 8) := S.filter (fun p => Sum.elim (Sum.elim
    (fun e : Q => decide (a = e.1.1 ∨ a = e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a = t.1))) (fun _ => false) p = true)
  let C := S.powersetCard 2 \ (univ : Finset (Fin 8)).biUnion (fun a => (star a).powersetCard 2)
  let row : Fin 8 ⊕ ↥C → Finset P := Sum.elim star Subtype.val
  ¬ ∃ b : ↥C, b.val = {pt 0 4 (by decide), pt 1 5 (by decide)} ∧
    ∃ F : Finset (Finset (Fin 8 ⊕ ↥C)), F.card = 95 ∧
      (∀ t ∈ F, ∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ row l) ∧
      (∀ t ∈ F, ∀ u ∈ F, t ≠ u → (t ∩ u).card ≤ 1) ∧
      (∀ l m, l ≠ m → Disjoint (row l) (row m) → ∃! t, t ∈ F ∧ l ∈ t ∧ m ∈ t) ∧
      (F.filter (fun t => t.card = 6)).card = 12 ∧
      (F.filter (fun t => t.card = 7)).card = 32 ∧
      (F.filter (fun t => t.card = 8)).card = 51 ∧
      ∀ t ∈ F, t.card = 6 → Sum.inr b ∉ t

lemma foldr_lor_testBit (ws : List ℕ) (k : ℕ) :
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

lemma pairs_idx_eq : ∀ e : {e : Fin 8 × Fin 8 // e.1 < e.2},
    ([(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),
      (2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)] :
      List (Fin 8 × Fin 8))[e.1.1.val*(15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1]? = some e.1 := by
  decide +kernel

lemma card_canon_col (p : ({e : Fin 8 × Fin 8 // e.1 < e.2} ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51) :
    (univ.filter fun a : Fin 8 => Sum.elim (Sum.elim (fun e => decide (a = e.1.1 ∨ a = e.1.2))
      (fun t : Fin 8 × Fin 4 => decide (a = t.1))) (fun _ => false) p = true).card =
    Sum.elim (Sum.elim (fun _ => 2) (fun _ => 1)) (fun _ => 0) p := by
  rcases p with ((⟨⟨u,v⟩, huv⟩ | ⟨b,i⟩) | j)
  · have hne : u ≠ v := ne_of_lt huv
    have hset : (univ.filter fun a : Fin 8 => decide (a = u ∨ a = v) = true) = {u, v} := by
      ext a; simp
    change (univ.filter fun a : Fin 8 => decide (a = u ∨ a = v) = true).card = 2
    rw [hset]
    exact Finset.card_pair hne
  · have hset : (univ.filter fun a : Fin 8 => decide (a = b) = true) = {b} := by
      ext a; simp
    change (univ.filter fun a : Fin 8 => decide (a = b) = true).card = 1
    rw [hset]
    exact Finset.card_singleton b
  · simp

lemma abstract_packing {P R : Type} [Fintype P] [Fintype R] [DecidableEq P] [DecidableEq R]
    (S : Finset P) (M : R → P → Bool) (row : R → Finset P) (tag : P → ℕ)
    (onS : ∀ l p, p ∈ S → (M l p = true ↔ p ∈ row l))
    (codePair : ∀ p ∈ S, ∀ q, p ≠ q → ∃! l, M l p = true ∧ M l q = true)
    (linePair : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (colPair : ∀ p q, p ≠ q → ∀ l m, M l p = true → M l q = true → M m p = true → M m q = true → l = m)
    (htag : ∀ p ∉ S, (univ.filter fun l => M l p = true).card = tag p)
    (hge2 : ∀ p ∉ S, 2 ≤ tag p) :
    ∃ F : Finset (Finset R),
      F.card = (univ \ S).card ∧
      (∀ t ∈ F, ∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ row l) ∧
      (∀ t ∈ F, ∀ u ∈ F, t ≠ u → (t ∩ u).card ≤ 1) ∧
      (∀ l m, l ≠ m → Disjoint (row l) (row m) → ∃! t, t ∈ F ∧ l ∈ t ∧ m ∈ t) ∧
      ∀ k, (F.filter fun t => t.card = k).card = ((univ \ S).filter fun p => tag p = k).card := by
  let col (p : P) : Finset R := univ.filter fun l => M l p = true
  let out : Finset P := univ \ S
  have hcompat (p q : P) (hpq : p ≠ q) : (col p ∩ col q).card ≤ 1 := by
    apply card_le_one.mpr
    intro l hl m hm
    exact colPair p q hpq l m (mem_filter.mp (mem_inter.mp hl).1).2 (mem_filter.mp (mem_inter.mp hl).2).2
      (mem_filter.mp (mem_inter.mp hm).1).2 (mem_filter.mp (mem_inter.mp hm).2).2
  have hinj : Set.InjOn col (out : Set P) := by
    intro p hp q _ heq
    by_contra hne
    have h1 := hcompat p q hne
    rw [← heq, inter_self] at h1
    have hp' : p ∉ S := (mem_sdiff.mp hp).2
    have hc := htag p hp'
    have hg := hge2 p hp'
    change (col p).card = tag p at hc
    omega
  refine ⟨out.image col, card_image_of_injOn hinj, ?_, ?_, ?_, ?_⟩
  · intro t ht s hs
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    have hsp : s ≠ p := fun eq => (mem_sdiff.mp hp).2 (eq ▸ hs)
    obtain ⟨l, ⟨hls, hlp⟩, huniq⟩ := codePair s hs p hsp
    refine ⟨l, ⟨mem_filter.mpr ⟨mem_univ _, hlp⟩, (onS l s hs).mp hls⟩, ?_⟩
    rintro m ⟨hm1, hm2⟩
    exact huniq m ⟨(onS m s hs).mpr hm2, (mem_filter.mp hm1).2⟩
  · intro t ht u hu hne
    obtain ⟨p, _, rfl⟩ := mem_image.mp ht
    obtain ⟨q, _, rfl⟩ := mem_image.mp hu
    exact hcompat p q (fun eq => hne (congrArg col eq))
  · intro l m hne hdis
    obtain ⟨p, ⟨hlp, hmp⟩, huniq⟩ := linePair l m hne
    have hpout : p ∈ out := mem_sdiff.mpr ⟨mem_univ _, fun hpS =>
      Finset.disjoint_left.mp hdis ((onS l p hpS).mp hlp) ((onS m p hpS).mp hmp)⟩
    refine ⟨col p, ⟨mem_image_of_mem col hpout, mem_filter.mpr ⟨mem_univ _, hlp⟩, mem_filter.mpr ⟨mem_univ _, hmp⟩⟩, ?_⟩
    rintro t ⟨ht, hlt, hmt⟩
    obtain ⟨q, _, rfl⟩ := mem_image.mp ht
    exact congrArg col (huniq q ⟨(mem_filter.mp hlt).2, (mem_filter.mp hmt).2⟩)
  · intro k
    rw [Finset.filter_image, card_image_of_injOn (hinj.mono (fun p hp => (mem_filter.mp hp).1))]
    congr 1; ext p
    by_cases hp : p ∈ out
    · have hc := htag p (mem_sdiff.mp hp).2
      change (col p).card = tag p at hc
      simp [hp, hc, out]
    · simp [hp, out]

lemma filter_sum_card {α β γ : Type} [Fintype α] [Fintype β] (f : α → γ → Bool) (g : β → γ → Bool) (p : γ) :
    (univ.filter fun l : α ⊕ β => Sum.elim f g l p = true).card =
    (univ.filter fun a => f a p = true).card + (univ.filter fun b => g b p = true).card := by
  rw [← Finset.card_disjSum]
  congr 1
  ext l
  cases l <;> simp

lemma counts_0x3da1087 :
    let Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
    let P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
    let S := ((univ : Finset Q).filter (fun e =>
      (0x3da1087 : ℕ).testBit (e.1.1.val*(15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1) = false)).image
      (fun e => (Sum.inl (Sum.inl e) : P))
    let tag : P → ℕ := Sum.elim (Sum.elim (fun _ => 6) (fun _ => 7)) (fun _ => 8)
    (univ \ S).card = 95 ∧
    ((univ \ S).filter fun p => tag p = 6).card = 12 ∧
    ((univ \ S).filter fun p => tag p = 7).card = 32 ∧
    ((univ \ S).filter fun p => tag p = 8).card = 51 := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro noWith noWithout
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1
  dsimp only
  rintro ⟨S, A, sCard, heavy, paired, priv, hid, B, rows, sec, inside, outside, linePair, colPair, codePair, hw⟩
  let Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
  let P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
  let canonA : Fin 8 → P → Bool := fun a => Sum.elim (Sum.elim
    (fun e : Q => decide (a = e.1.1 ∨ a = e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a = t.1))) (fun _ => false)
  have hA : A = canonA := by
    funext a p
    rcases p with ((q | ⟨b,i⟩) | j)
    · exact paired a q
    · exact priv a b i
    · exact hid a j
  let star (a : Fin 8) := S.filter (fun p => A a p = true)
  let C := S.powersetCard 2 \ (univ : Finset (Fin 8)).biUnion (fun a => (star a).powersetCard 2)
  let row : Fin 8 ⊕ ↥C → Finset P := Sum.elim star Subtype.val
  let tag : P → ℕ := Sum.elim (Sum.elim (fun _ => 6) (fun _ => 7)) (fun _ => 8)
  have htag (p : P) (hp : p ∉ S) :
      (univ.filter fun l : Fin 8 ⊕ ↥C => Sum.elim A B l p = true).card = tag p := by
    have hsplit : (univ.filter fun l : Fin 8 ⊕ ↥C => Sum.elim A B l p = true).card =
        (univ.filter fun a : Fin 8 => A a p = true).card +
        (univ.filter fun b : ↥C => B b p = true).card :=
      filter_sum_card A B p
    rw [hsplit]
    have hout : 2 * (univ.filter fun a : Fin 8 => A a p = true).card +
        (univ.filter fun b : ↥C => B b p = true).card = 8 := outside p hp
    have hca : (univ.filter fun a : Fin 8 => A a p = true).card =
        Sum.elim (Sum.elim (fun _ => 2) (fun _ => 1)) (fun _ => 0) p := by
      rw [hA]; exact card_canon_col p
    rw [hca] at hout ⊢
    rcases p with ((q | ⟨b,i⟩) | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, tag] at hout ⊢ <;> omega
  have hge2 (p : P) (_ : p ∉ S) : 2 ≤ tag p := by
    rcases p with ((_ | _) | _) <;> simp [tag]
  have honS (l : Fin 8 ⊕ ↥C) (p : P) (hp : p ∈ S) : Sum.elim A B l p = true ↔ p ∈ row l := by
    cases l with
    | inl a => simp [row, star, hp]
    | inr b => exact sec b p hp
  obtain ⟨F, hFcard, hpart, hlin, hmeet, hhist⟩ :=
    abstract_packing S (Sum.elim A B) row tag honS codePair linePair colPair htag hge2
  let pairs : List (Fin 8 × Fin 8) :=
    [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),
     (2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
  let mkS : Finset P := ((univ : Finset Q).filter (fun e =>
    (0x3da1087 : ℕ).testBit (e.1.1.val*(15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1) = false)).image
    (fun e => (Sum.inl (Sum.inl e) : P))
  have hS : S = mkS := by
    ext p
    constructor
    · intro hp
      have hc2 : (univ.filter fun a : Fin 8 => A a p = true).card = 2 := (inside p hp).1
      rw [hA, card_canon_col p] at hc2
      rcases p with ((e | ⟨b,i⟩) | j)
      · apply mem_image.mpr
        refine ⟨e, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
        rw [Bool.eq_false_iff]
        intro hbit
        rw [← hw, foldr_lor_testBit] at hbit
        obtain ⟨n, hn, hnb⟩ := hbit
        obtain ⟨⟨⟨u,v⟩, idx⟩, hmem, rfl⟩ := List.mem_map.mp hn
        split at hnb
        · rename_i hG
          have hidx : idx = e.1.1.val*(15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1 := by
            simpa [Nat.testBit_two_pow] using hnb
          have hget := List.mk_mem_zipIdx_iff_getElem?.mp hmem
          rw [hidx, pairs_idx_eq e] at hget
          have huv : (u, v) = e.1 := Option.some.inj hget.symm
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj huv
          obtain ⟨_, q, hqS, hqu, hqv⟩ := of_decide_eq_true hG
          have huniq := linePair (.inl e.1.1) (.inl e.1.2) (fun eq => (ne_of_lt e.2) (Sum.inl.inj eq))
          have hpeq : q = .inl (.inl e) := huniq.unique ⟨hqu, hqv⟩ (by simp [hA, canonA])
          exact hqS (hpeq ▸ hp)
        · simp at hnb
      · simp at hc2
      · simp at hc2
    · intro hp
      obtain ⟨e, he, rfl⟩ := mem_image.mp hp
      have hbit := (mem_filter.mp he).2
      by_contra hnotS
      have hG : decide (e.1.2 ≠ e.1.1 ∧ ∃ p ∉ S, A e.1.1 p = true ∧ A e.1.2 p = true) = true :=
        decide_eq_true ⟨(ne_of_lt e.2).symm, .inl (.inl e), hnotS, by simp [hA, canonA]⟩
      have hmem : ((e.1.1, e.1.2), e.1.1.val*(15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1) ∈ pairs.zipIdx :=
        List.mk_mem_zipIdx_iff_getElem?.mpr (pairs_idx_eq e)
      have htrue : (0x3da1087 : ℕ).testBit (e.1.1.val*(15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1) = true := by
        rw [← hw, foldr_lor_testBit]
        refine ⟨2^(e.1.1.val*(15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1), ?_, Nat.testBit_two_pow_self⟩
        exact List.mem_map.mpr ⟨_, hmem, by rw [if_pos hG]⟩
      rw [htrue] at hbit
      cases hbit
  have hPack : ∀ (S' : Finset P) (A' : Fin 8 → P → Bool),
      S' = S → A' = A →
      let star' (a : Fin 8) := S'.filter (fun p => A' a p = true)
      let C' := S'.powersetCard 2 \ (univ : Finset (Fin 8)).biUnion (fun a => (star' a).powersetCard 2)
      let row' : Fin 8 ⊕ ↥C' → Finset P := Sum.elim star' Subtype.val
      ∃ F' : Finset (Finset (Fin 8 ⊕ ↥C')), F'.card = (univ \ S').card ∧
        (∀ t ∈ F', ∀ s ∈ S', ∃! l, l ∈ t ∧ s ∈ row' l) ∧
        (∀ t ∈ F', ∀ u ∈ F', t ≠ u → (t ∩ u).card ≤ 1) ∧
        (∀ l m, l ≠ m → Disjoint (row' l) (row' m) → ∃! t, t ∈ F' ∧ l ∈ t ∧ m ∈ t) ∧
        ∀ k, (F'.filter fun t => t.card = k).card = ((univ \ S').filter fun p => tag p = k).card := by
    rintro _ _ rfl rfl
    exact ⟨F, hFcard, hpart, hlin, hmeet, hhist⟩
  obtain ⟨F', hF'c, hF'p, hF'l, hF'm, hF'h⟩ := hPack mkS canonA hS.symm hA.symm
  obtain ⟨hc95, hc6, hc7, hc8⟩ := counts_0x3da1087
  let pt (i j : Fin 8) (h : i < j) : P := .inl (.inl ⟨(i,j),h⟩)
  let star0 (a : Fin 8) := mkS.filter (fun p => canonA a p = true)
  let C0 := mkS.powersetCard 2 \ (univ : Finset (Fin 8)).biUnion (fun a => (star0 a).powersetCard 2)
  let base : ↥C0 := ⟨{pt 0 4 (by decide), pt 1 5 (by decide)}, by
    dsimp +zetaDelta only [pt, C0, star0, canonA, mkS, P, Q]
    decide +kernel⟩
  by_cases hpiv : ∃ t ∈ F', t.card = 6 ∧ Sum.inr base ∈ t
  · exact noWith ⟨base, rfl, F', hF'c.trans hc95, hF'p, hF'l, hF'm,
      (hF'h 6).trans hc6, (hF'h 7).trans hc7, (hF'h 8).trans hc8, hpiv⟩
  · exact noWithout ⟨base, rfl, F', hF'c.trans hc95, hF'p, hF'l, hF'm,
      (hF'h 6).trans hc6, (hF'h 7).trans hc7, (hF'h 8).trans hc8,
      fun t ht h6t hmem => hpiv ⟨t, ht, h6t, hmem⟩⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
