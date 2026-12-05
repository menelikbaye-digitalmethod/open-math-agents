import OMAStatements.S_oeis_a396493
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Sym.NatCard
import Mathlib.Data.Fintype.Lattice

/-!
An unsatisfiable four-clause formula uses at most seven variables by Hall's
theorem. Relabeling gives a binomial expansion by support size. Finite
truth-mask checks handle the first five totals. At supports of size six and
seven an unsatisfiable formula contains opposite unit clauses. At size five,
the other unsatisfiable formulas consist of an unsatisfiable three-clause
core on two variables and a separate clause on the other three. These
cases give the three remaining coefficients. Subtracting from the total
number of formula multisets yields the stated satisfiable count.

Source of the conjecture: https://oeis.org/A396493
-/

namespace OMA.A396493

def maskSet (w m : ℕ) : Finset (Fin w) :=
  Finset.univ.filter fun i => m.testBit i.val

theorem mem_maskSet {w m : ℕ} {i : Fin w} :
    i ∈ maskSet w m ↔ m.testBit i.val = true := by simp [maskSet]

private theorem maskSet_zero_iff (w m : ℕ) :
    (maskSet w m).card = 0 ↔ m % 2^w = 0 := by
  rw [Finset.card_eq_zero]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < w
    · have hbit : m.testBit i = false := by
        cases hb : m.testBit i
        · rfl
        · have hm : (⟨i,hi⟩ : Fin w) ∈ maskSet w m := mem_maskSet.2 hb
          simp [h] at hm
      simp [hi, hbit]
    · simp [hi]
  · intro h
    ext i
    rw [mem_maskSet]
    have hb := Nat.testBit_mod_two_pow m w i.val
    rw [h] at hb
    simpa [i.isLt] using hb.symm

private def maskDiff (m a : ℕ) := m &&& (m ^^^ a)

private theorem maskSet_diff (w m a : ℕ) :
    maskSet w (maskDiff m a) = maskSet w m \ maskSet w a := by
  ext i
  simp only [mem_maskSet, Finset.mem_sdiff, maskDiff, Nat.testBit_and, Nat.testBit_xor]
  cases m.testBit i.val <;> cases a.testBit i.val <;> decide

def scanMasks {α : Type} (mask size : α → ℕ) (r need required : ℕ)
    (next : List α → ℕ → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => if r * size x < required then 0 else
      next (x :: xs) (maskDiff need (mask x)) + scanMasks mask size r need required next xs

def countMasks {α : Type} (w : ℕ) (mask size : α → ℕ) (pop : ℕ → ℕ) :
    ℕ → List α → ℕ → ℕ
  | 0, _, need => if need % 2^w = 0 then 1 else 0
  | r + 1, xs, need =>
      let p := pop need
      if p = 0 then Nat.fast_choose (xs.length + r) (r + 1)
      else scanMasks mask size (r + 1) need p (countMasks w mask size pop r) xs

def Covers {α β : Type} (mask : α → Finset β) {r : ℕ}
    (need : Finset β) (m : Sym α r) : Prop :=
  ∀ i ∈ need, ∃ x ∈ m, i ∈ mask x

section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable (mask : α → Finset β)

omit [DecidableEq α] in
private theorem covers_cons {r : ℕ} (need : Finset β) (x : α) (m : Sym α r) :
    Covers mask need (Sym.cons x m) ↔ Covers mask (need \ mask x) m := by
  unfold Covers
  simp only [Finset.mem_sdiff, Sym.mem_cons]
  constructor
  · intro h i hi
    obtain ⟨y, hy, hiy⟩ := h i hi.1
    rcases hy with rfl | hy
    · exact (hi.2 hiy).elim
    · exact ⟨y, hy, hiy⟩
  · intro h i hi
    by_cases hx : i ∈ mask x
    · exact ⟨x, Or.inl rfl, hx⟩
    · obtain ⟨y, hy, hiy⟩ := h i ⟨hi, hx⟩
      exact ⟨y, Or.inr hy, hiy⟩

noncomputable def covering (s : Finset α) (r : ℕ) (need : Finset β) :
    Finset (Sym α r) := by classical exact (s.sym r).filter (Covers mask need)

omit [DecidableEq β] in
theorem mem_covering {s : Finset α} {r : ℕ} {need : Finset β} {m : Sym α r} :
    m ∈ covering mask s r need ↔ (∀ a ∈ m, a ∈ s) ∧ Covers mask need m := by
  classical
  simp [covering]

private theorem sym_card (s : Finset α) (r : ℕ) :
    (s.sym r).card = Nat.multichoose s.card r := by
  let e : s ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  have he : (Finset.univ : Finset s).map e = s := by
    ext x
    simp [e]
  rw [← he, Finset.sym_map, Finset.card_map, Finset.sym_univ, Finset.card_univ,
    Sym.card_sym_eq_multichoose, Fintype.card_coe, he]

omit [DecidableEq β] in
private theorem covering_empty_need (s : Finset α) (r : ℕ) :
    (covering mask s r ∅).card = Nat.multichoose s.card r := by
  suffices covering mask s r ∅ = s.sym r by rw [this, sym_card]
  ext x
  simp [mem_covering, Covers]

omit [DecidableEq β] in
private theorem covering_zero (s : Finset α) (need : Finset β) :
    (covering mask s 0 need).card = if need.card = 0 then 1 else 0 := by
  split
  · rename_i h
    rw [Finset.card_eq_zero.mp h, covering_empty_need]
    simp
  · rename_i h
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro m hm
    have hm' := (mem_covering mask).1 hm
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨x, hx, _⟩ := hm'.2 i hi
    exact Sym.notMem_nil x (Sym.eq_nil_of_card_zero m ▸ hx)

omit [DecidableEq α] in
private theorem cover_bound_aux {r b : ℕ} (m : Sym α r) (need : Finset β)
    (hb : ∀ x ∈ m, (mask x).card ≤ b) (h : Covers mask need m) :
    need.card ≤ r * b := by
  induction r generalizing need with
  | zero =>
    suffices need = ∅ by simp [this]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨x, hx, _⟩ := h i hi
    exact Sym.notMem_nil x (Sym.eq_nil_of_card_zero m ▸ hx)
  | succ r ih =>
    obtain ⟨x, m, rfl⟩ := m.exists_eq_cons_of_succ
    have hsize := hb x (Sym.mem_cons_self x m)
    have hrest := ih m (need \ mask x)
      (fun y hy => hb y (Sym.mem_cons_of_mem hy)) ((covers_cons mask need x m).1 h)
    have hsub : need ⊆ mask x ∪ (need \ mask x) := by
      intro i hi
      by_cases hx : i ∈ mask x
      · exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hi, hx⟩)
    calc
      need.card ≤ (mask x ∪ (need \ mask x)).card := Finset.card_le_card hsub
      _ ≤ (mask x).card + (need \ mask x).card := Finset.card_union_le _ _
      _ ≤ (r + 1) * b := by rw [Nat.add_mul]; omega

private theorem covering_over_bound (s : Finset α) (r b : ℕ) (need : Finset β)
    (hb : ∀ x ∈ s, (mask x).card ≤ b) (hsize : r * b < need.card) :
    (covering mask s r need).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro m hm
  have h := (mem_covering mask).1 hm
  exact (not_le_of_gt hsize) (cover_bound_aux mask m need (fun x hx => hb x (h.1 x hx)) h.2)

private theorem covering_cons (s : Finset α) {x : α} (hx : x ∉ s) (r : ℕ)
    (need : Finset β) :
    (covering mask (insert x s) (r + 1) need).card =
      (covering mask (insert x s) r (need \ mask x)).card +
        (covering mask s (r + 1) need).card := by
  let e : Sym α r ↪ Sym α (r + 1) := ⟨Sym.cons x, fun _ _ => Sym.cons_inj_right _ _ _ |>.1⟩
  let a := (covering mask (insert x s) r (need \ mask x)).map e
  let b := covering mask s (r + 1) need
  have hd : Disjoint a b := by
    apply Finset.disjoint_left.mpr
    intro m hm hn
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.1 hm
    exact hx ((mem_covering mask).1 hn |>.1 x (Sym.mem_cons_self x v))
  have he : covering mask (insert x s) (r + 1) need = a ∪ b := by
    ext m
    constructor
    · intro hm
      obtain ⟨hmS, hmC⟩ := (mem_covering mask).1 hm
      by_cases hxm : x ∈ m
      · let v := m.erase x hxm
        have hv : Sym.cons x v = m := Sym.cons_erase hxm
        apply Finset.mem_union_left
        refine Finset.mem_map.2 ⟨v, (mem_covering mask).2 ⟨?_, ?_⟩, hv⟩
        · intro y hy
          exact hmS y (hv ▸ Sym.mem_cons_of_mem hy)
        · apply (covers_cons mask need x v).1
          rwa [hv]
      · apply Finset.mem_union_right
        exact (mem_covering mask).2
          ⟨fun y hy => (Finset.mem_insert.1 (hmS y hy)).resolve_left
            (fun eq => hxm (eq ▸ hy)), hmC⟩
    · intro hm
      rcases Finset.mem_union.1 hm with hm | hm
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hm
        have h := (mem_covering mask).1 hv
        refine (mem_covering mask).2 ⟨?_, (covers_cons mask need x v).2 h.2⟩
        intro y hy
        rcases Sym.mem_cons.1 hy with rfl | hy
        · exact Finset.mem_insert_self _ _
        · exact h.1 y hy
      · have h := (mem_covering mask).1 hm
        exact (mem_covering mask).2 ⟨fun y hy => Finset.mem_insert_of_mem (h.1 y hy), h.2⟩
  rw [he, Finset.card_union_of_disjoint hd]
  simp [a, b]

end

theorem countMasks_sound {α : Type} [DecidableEq α] {w : ℕ}
    (mask size : α → ℕ) (pop : ℕ → ℕ)
    (hpop : ∀ m, pop m = (maskSet w m).card)
    (hsize : ∀ x, size x = pop (mask x))
    (r : ℕ) (xs : List α) (need : ℕ) (hx : xs.Nodup)
    (hs : xs.Pairwise fun x y => size y ≤ size x) :
    countMasks w mask size pop r xs need =
      (covering (maskSet w ∘ mask) xs.toFinset r (maskSet w need)).card := by
  induction r generalizing xs need with
  | zero => simp only [countMasks, covering_zero, maskSet_zero_iff]
  | succ r ih =>
    rw [countMasks]
    split
    · rename_i h
      have h' := Finset.card_eq_zero.mp ((hpop need).symm.trans h)
      rw [h', covering_empty_need, List.toFinset_card_of_nodup hx, Nat.multichoose_eq,
        Nat.choose_eq_fast_choose]
      congr 1
    · induction xs with
      | nil => simp [scanMasks, covering]
      | cons x xs scanIH =>
        rw [scanMasks]
        obtain ⟨hn, hx⟩ := List.nodup_cons.1 hx
        obtain ⟨htop, hs⟩ := List.pairwise_cons.1 hs
        simp only [List.toFinset_cons]
        split
        · rename_i h
          symm
          apply covering_over_bound (maskSet w ∘ mask) _ _ (size x)
          · intro y hy
            simp only [Function.comp_apply, ← hpop, ← hsize]
            rcases Finset.mem_insert.1 hy with rfl | hy
            · rfl
            · exact htop y (List.mem_toFinset.1 hy)
          · exact h.trans_eq (hpop need)
        · rw [ih (x :: xs) (maskDiff need (mask x))
                (List.nodup_cons.2 ⟨hn, hx⟩) (List.pairwise_cons.2 ⟨htop, hs⟩),
              scanIH hx hs, maskSet_diff, List.toFinset_cons]
          symm
          exact covering_cons (maskSet w ∘ mask) _ (by simpa using hn) r _


theorem countMasks_map {α : Type} (w : ℕ) (mask size : α → ℕ) (pop : ℕ → ℕ)
    (r : ℕ) (xs : List α) (need : ℕ) :
    countMasks w Prod.fst Prod.snd pop r (xs.map fun x => (mask x, size x)) need =
      countMasks w mask size pop r xs need := by
  induction r generalizing xs need with
  | zero => rfl
  | succ r ih =>
    simp only [countMasks, List.length_map]
    split
    · rfl
    · induction xs with
      | nil => rfl
      | cons x xs is =>
        simp only [List.map_cons, scanMasks]
        split
        · rfl
        · exact congrArg₂ (· + ·) (ih (x :: xs) _) is

end OMA.A396493

namespace OMA.A396493
open scoped BigOperators

private def slowBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r+1, m => (m.testBit 0).toNat + slowBits r (m >>> 1)

private theorem slowBits_congr (r m n : ℕ)
    (h : ∀ i < r, m.testBit i = n.testBit i) : slowBits r m = slowBits r n := by
  induction r generalizing m n with
  | zero => rfl
  | succ r ih =>
    rw [slowBits, slowBits, h 0 (Nat.zero_lt_succ _)]
    congr 1
    apply ih
    intro i hi
    simp only [Nat.testBit_shiftRight]
    exact h _ (by omega)

private theorem slowBits_split (p q m : ℕ) :
    slowBits (p+q) m = slowBits p m + slowBits q (m >>> p) := by
  induction p generalizing m with
  | zero => simp [slowBits]
  | succ p ih =>
    rw [Nat.succ_add, slowBits, slowBits, ih]
    simp only [← Nat.shiftRight_add, Nat.add_comm 1 p, Nat.add_assoc]

private theorem slowBits_card (r m : ℕ) :
    slowBits r m = ((Finset.univ : Finset (Fin r)).filter fun x => m.testBit x.val).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  induction r generalizing m with
  | zero => simp [slowBits]
  | succ r ih =>
    rw [slowBits, Fin.sum_univ_succ, ih]
    congr 1
    · change (m.testBit 0).toNat = (if m.testBit 0 = true then 1 else 0)
      cases m.testBit 0 <;> rfl
    · apply Finset.sum_congr rfl
      intro i _
      simp [Fin.val_succ, Nat.add_comm, Nat.testBit_shiftRight]

def popByte (m : ℕ) : ℕ :=
  (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4 * (m % 256))) % 16

private theorem popByte_small (m : Fin 256) : popByte m.val = slowBits 8 m.val := by
  revert m
  decide +kernel

private theorem popByte_sound (m : ℕ) : popByte m = slowBits 8 m := by
  calc
    _ = popByte (m % 256) := by simp [popByte]
    _ = slowBits 8 (m % 256) := popByte_small ⟨m % 256, Nat.mod_lt _ (by decide)⟩
    _ = slowBits 8 m := by
      refine slowBits_congr _ _ _ ?_
      intro i hi
      change (m % 2^8).testBit i = _
      rw [Nat.testBit_mod_two_pow m 8 i]
      simp [hi]

def popBytes : ℕ → ℕ → ℕ
  | 0, _ => 0
  | c+1, m => if m = 0 then 0 else popByte m + popBytes c (m >>> 8)

private theorem slowBits_zero (r : ℕ) : slowBits r 0 = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [slowBits, ih]

private theorem popBytes_sound (c m : ℕ) : popBytes c m = slowBits (8*c) m := by
  induction c generalizing m with
  | zero => rfl
  | succ c ih =>
    rw [popBytes]
    split
    · rename_i h
      simp [h, slowBits_zero]
    · rw [popByte_sound, ih, Nat.mul_succ, Nat.add_comm (8*c) 8, slowBits_split]

def popWidth (w m : ℕ) : ℕ :=
  slowBits (w % 8) m + popBytes (w/8) (m >>> (w % 8))

theorem popWidth_sound (w m : ℕ) :
    popWidth w m = ((Finset.univ : Finset (Fin w)).filter fun x => m.testBit x.val).card := by
  rw [popWidth, popBytes_sound, ← slowBits_split, Nat.mod_add_div, slowBits_card]

end OMA.A396493

namespace OMA.A396493
open OMA.S_oeis_a396493

private def encodeBits (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | w+1 => (if p w then 2^w else 0) ||| encodeBits p w

private theorem encodeBits_bit (p : ℕ → Bool) (w i : ℕ) :
    (encodeBits p w).testBit i = (decide (i < w) && p i) := by
  induction w with
  | zero => simp [encodeBits]
  | succ w ih =>
    rw [encodeBits, Nat.testBit_or, ih]
    rcases lt_trichotomy i w with hi | rfl | hi
    · cases p w <;> simp [hi, Nat.ne_of_gt hi,
        Nat.lt_succ_of_lt hi]
    · cases p i <;> simp
    · cases p w <;> simp [Nat.ne_of_lt hi,
        Nat.not_lt_of_ge (Nat.le_of_lt hi), Nat.not_lt_of_ge (Nat.succ_le_of_lt hi)]

private theorem encodeBits_lt (p : ℕ → Bool) (w : ℕ) : encodeBits p w < 2^w := by
  induction w with
  | zero => simp [encodeBits]
  | succ w ih =>
    rw [encodeBits]
    apply Nat.or_lt_two_pow
    · cases p w <;> simp [Nat.pow_succ]
    · exact ih.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

private def assignment {n : ℕ} (i : Fin (2^n)) (j : Fin n) : Bool :=
  i.val.testBit j.val

private theorem assignment_surj (n : ℕ) : Function.Surjective (@assignment n) := by
  intro σ
  let p (v : ℕ) : Bool := if h : v < n then σ ⟨v,h⟩ else false
  refine ⟨⟨encodeBits p n, encodeBits_lt p n⟩, ?_⟩
  funext j
  change (encodeBits p n).testBit j.val = σ j
  rw [encodeBits_bit]
  simp [p, j.isLt]

private def finTwoBool : Fin 2 ≃ Bool where
  toFun i := i.val == 1
  invFun b := ⟨b.toNat, by cases b <;> decide⟩
  left_inv i := by
    apply Fin.ext
    have h : i.val = 0 ∨ i.val = 1 := by omega
    rcases h with h | h <;> simp [h]
  right_inv b := by cases b <;> rfl

private def literal (n : ℕ) : Fin (n*2) ≃ Fin n × Bool :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoBool)

private abbrev Raw (n : ℕ) := Fin (n*2) × Fin (n*2) × Fin (n*2)

private def sortedTriple {n : ℕ} (t : Raw n) : Prop :=
  t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2

private instance {n : ℕ} : DecidablePred (@sortedTriple n) :=
  fun t => inferInstanceAs (Decidable (t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2))

private abbrev Ordered (n : ℕ) := {t : Raw n // sortedTriple t}

private def orderedList (n : ℕ) : List (Ordered n) :=
  let vals := List.finRange (n*2)
  let ts := (vals.product (vals.product vals)).filter fun t => decide (sortedTriple t)
  ts.attach.map fun ⟨t,h⟩ => ⟨t, of_decide_eq_true (List.mem_filter.1 h).2⟩

private theorem orderedList_nodup (n : ℕ) : (orderedList n).Nodup := by
  apply List.Nodup.map
  · intro a b h
    apply Subtype.ext
    exact congrArg (fun x : Ordered n => x.val) h
  · apply List.Nodup.attach
    exact ((List.nodup_finRange _).product
      ((List.nodup_finRange _).product (List.nodup_finRange _))).filter _

private theorem mem_orderedList {n : ℕ} (t : Ordered n) : t ∈ orderedList n := by
  simp only [orderedList, List.mem_map, List.mem_attach, true_and]
  refine ⟨⟨t.val, ?_⟩, rfl⟩
  apply List.mem_filter.2
  exact ⟨List.mem_product.2
    ⟨List.mem_finRange _, List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩⟩,
    decide_eq_true t.property⟩

private def rawClause {n : ℕ} (t : Raw n) : Sym (Fin (n*2)) 3 :=
  ⟨([t.1,t.2.1,t.2.2] : List (Fin (n*2))), rfl⟩

private theorem orderedClause_bijective (n : ℕ) :
    Function.Bijective (fun t : Ordered n => rawClause t.val) := by
  constructor
  · intro a b h
    have hp := Multiset.coe_eq_coe.1 (congrArg Sym.toMultiset h)
    have hs (t : Ordered n) :
        ([t.val.1,t.val.2.1,t.val.2.2]).Pairwise (· ≤ ·) := by
      have h := t.property
      simp [sortedTriple] at h
      simp [h, h.1.trans h.2]
    have ht := hp.eq_of_pairwise' (hs a) (hs b)
    apply Subtype.ext
    simpa only [Prod.ext_iff, List.cons.injEq, and_true] using ht
  · intro c
    let s := (c : Multiset (Fin (n*2))).sort
    have hsm : (s : Multiset (Fin (n*2))) = (c : Multiset (Fin (n*2))) :=
      Multiset.sort_eq _ _
    have hlen : s.length = 3 := by
      change (↑s : Multiset (Fin (n*2))).card = 3
      simp [hsm]
    obtain ⟨i,j,k,he⟩ := List.length_eq_three.1 hlen
    have hs : s.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
    rw [he] at hs
    have ho : sortedTriple (i,j,k) :=
      ⟨(List.pairwise_cons.1 hs).1 j (by simp),
       (List.pairwise_cons.1 (List.pairwise_cons.1 hs).2).1 k (by simp)⟩
    refine ⟨⟨(i,j,k),ho⟩, Subtype.ext ?_⟩
    change (↑([i,j,k] : List (Fin (n*2))) : Multiset (Fin (n*2))) = c.val
    rw [← he]
    exact hsm

private def clauseOf {n : ℕ} (t : Ordered n) : Sym (Fin n × Bool) 3 :=
  Sym.map (literal n) (rawClause t.val)

private noncomputable def orderedEquiv (n : ℕ) :
    Ordered n ≃ Sym (Fin n × Bool) 3 :=
  (Equiv.ofBijective _ (orderedClause_bijective n)).trans (Sym.equivCongr (literal n))

private def literalMask {n : ℕ} (l : Fin (n*2)) : ℕ :=
  encodeBits (fun a => a.testBit (literal n l).1.val != (literal n l).2) (2^n)

private def literalMasks (n : ℕ) : Array ℕ :=
  ((List.finRange (n*2)).map literalMask).toArray

private def cachedLiteral {n : ℕ} (l : Fin (n*2)) : ℕ :=
  (literalMasks n)[l.val]'(by simp [literalMasks])

private theorem cachedLiteral_eq {n : ℕ} (l : Fin (n*2)) :
    cachedLiteral l = literalMask l := by
  simp [cachedLiteral, literalMasks, List.getElem_finRange]

private def clauseMask {n : ℕ} (t : Ordered n) : ℕ :=
  cachedLiteral t.val.1 &&& cachedLiteral t.val.2.1 &&& cachedLiteral t.val.2.2

private theorem mem_clauseMask {n : ℕ} (t : Ordered n) (a : Fin (2^n)) :
    a ∈ maskSet (2^n) (clauseMask t) ↔
      ∀ l ∈ (clauseOf t : Multiset (Fin n × Bool)), assignment a l.1 ≠ l.2 := by
  simp [clauseMask, cachedLiteral_eq, mem_maskSet, literalMask, encodeBits_bit, a.isLt,
    clauseOf, rawClause, assignment, Sym.map, and_assoc, or_imp,
    forall_and]

private abbrev Ranked (n : ℕ) :=
  {x : Ordered n × ℕ × ℕ //
    x.2.1 = clauseMask x.1 ∧ x.2.2 = popWidth (2^n) x.2.1}

private def rank {n : ℕ} (t : Ordered n) : Ranked n :=
  let m := clauseMask t
  ⟨(t,m,popWidth (2^n) m), rfl, rfl⟩

private def rankEquiv (n : ℕ) : Ordered n ≃ Ranked n where
  toFun := rank
  invFun x := x.val.1
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    change (x.val.1, clauseMask x.val.1, popWidth (2^n) (clauseMask x.val.1)) = x.val
    refine Prod.ext ?_ ?_
    · rfl
    · exact Prod.ext x.property.1.symm (by rw [x.property.2,x.property.1])

private def rankedList (n : ℕ) : List (Ranked n) :=
  ((orderedList n).map rank).insertionSort (fun a b => a.val.2.2 >= b.val.2.2)

private theorem rankedList_nodup (n : ℕ) : (rankedList n).Nodup :=
  ((List.perm_insertionSort _ _).nodup_iff).2
    ((orderedList_nodup n).map (rankEquiv n).injective)

private theorem mem_rankedList {n : ℕ} (x : Ranked n) : x ∈ rankedList n := by
  simp only [rankedList, List.mem_insertionSort, List.mem_map]
  exact ⟨(rankEquiv n).symm x, mem_orderedList _, (rankEquiv n).apply_symm_apply x⟩

private theorem rankedList_sorted (n : ℕ) :
    (rankedList n).Pairwise fun a b => b.val.2.2 ≤ a.val.2.2 := by
  let r (a b : Ranked n) := b.val.2.2 ≤ a.val.2.2
  let _ : IsTrans (Ranked n) r := ⟨fun _ _ _ hab hbc => hbc.trans hab⟩
  let _ : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  exact List.pairwise_insertionSort (r := r) _

def computeUnsat (n : ℕ) : ℕ :=
  countMasks (2^n) (fun x : Ranked n => x.val.2.1) (fun x => x.val.2.2)
    (popWidth (2^n)) 4 (rankedList n) (2^(2^n)-1)

def numericMaskList (n : ℕ) : List (ℕ × ℕ) :=
  (rankedList n).map fun x => (x.val.2.1, x.val.2.2)

theorem computeUnsat_eq_numeric (n : ℕ) :
    computeUnsat n =
      countMasks (2^n) Prod.fst Prod.snd (popWidth (2^n)) 4
        (numericMaskList n) (2^(2^n)-1) := by
  symm
  exact countMasks_map _ _ _ _ _ _ _

private theorem all_bits (w : ℕ) : maskSet w (2^w-1) = Finset.univ := by
  ext i
  simp [mem_maskSet, i.isLt]

private noncomputable def maskedClauseEquiv (n : ℕ) :
    Ranked n ≃ Sym (Fin n × Bool) 3 :=
  (rankEquiv n).symm.trans (orderedEquiv n)

private theorem maskedClauseEquiv_apply {n : ℕ} (x : Ranked n) :
    maskedClauseEquiv n x = clauseOf x.val.1 := rfl

private theorem sat_iff_fails_covers {n : ℕ} (f : Sym (Ranked n) 4) :
    ¬ Covers (fun x : Ranked n => maskSet (2^n) x.val.2.1) Finset.univ f ↔
      Satisfiable (Sym.equivCongr (maskedClauseEquiv n) f) := by
  classical
  unfold Covers Satisfiable
  simp only [Finset.mem_univ, true_implies, not_forall]
  constructor
  · rintro ⟨a,h⟩
    refine ⟨assignment a, ?_⟩
    intro c hc
    change c ∈ Sym.map (maskedClauseEquiv n) f at hc
    obtain ⟨x, hx, rfl⟩ := Sym.mem_map.1 hc
    have hmx : a ∉ maskSet (2^n) x.val.2.1 := fun ha => h ⟨x,hx,ha⟩
    rw [x.property.1, mem_clauseMask] at hmx
    by_contra hsat
    apply hmx
    intro l hl heq
    exact hsat ⟨l, by simpa only [maskedClauseEquiv_apply] using hl, heq⟩
  · rintro ⟨σ,h⟩
    obtain ⟨a,rfl⟩ := assignment_surj n σ
    refine ⟨a, ?_⟩
    rintro ⟨x,hx,hax⟩
    have hmem : maskedClauseEquiv n x ∈ Sym.map (maskedClauseEquiv n) f :=
      Sym.mem_map.2 ⟨x,hx,rfl⟩
    obtain ⟨l,hl,heq⟩ := h _ hmem
    rw [x.property.1, mem_clauseMask] at hax
    exact hax l (by simpa [maskedClauseEquiv_apply] using hl) heq

theorem computeUnsat_sound (n : ℕ) :
    computeUnsat n =
      Nat.card {f : Sym (Sym (Fin n × Bool) 3) 4 // ¬ Satisfiable f} := by
  classical
  rw [computeUnsat, countMasks_sound _ _ _
    (fun _ => popWidth_sound _ _) (fun x => x.property.2) _ _ _
    (rankedList_nodup _) (rankedList_sorted _), all_bits]
  let cov := covering (fun x : Ranked n => maskSet (2^n) x.val.2.1)
    (rankedList n).toFinset 4 Finset.univ
  change cov.card = _
  rw [← Fintype.card_coe cov, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Sym.equivCongr (maskedClauseEquiv n))
  intro f
  rw [mem_covering]
  simp only [List.mem_toFinset, mem_rankedList, implies_true, true_and]
  exact not_not.symm.trans (not_congr (sat_iff_fails_covers f))

end OMA.A396493

open OMA.A396493
def numericData4 : List (ℕ × ℕ) := [
  (43690,8), (21845,8), (52428,8), (13107,8), (61680,8), (3855,8), (65280,8), (255,8),
  (34952,4), (8738,4), (41120,4), (2570,4), (43520,4), (170,4), (34952,4), (8738,4),
  (41120,4), (2570,4), (43520,4), (170,4), (17476,4), (4369,4), (20560,4), (1285,4),
  (21760,4), (85,4), (17476,4), (4369,4), (20560,4), (1285,4), (21760,4), (85,4),
  (49344,4), (3084,4), (52224,4), (204,4), (49344,4), (3084,4), (52224,4), (204,4),
  (12336,4), (771,4), (13056,4), (51,4), (12336,4), (771,4), (13056,4), (51,4),
  (61440,4), (240,4), (61440,4), (240,4), (3840,4), (15,4), (3840,4), (15,4),
  (32896,2), (2056,2), (34816,2), (136,2), (8224,2), (514,2), (8704,2), (34,2),
  (40960,2), (160,2), (2560,2), (10,2), (16448,2), (1028,2), (17408,2), (68,2),
  (4112,2), (257,2), (4352,2), (17,2), (20480,2), (80,2), (1280,2), (5,2),
  (49152,2), (192,2), (3072,2), (12,2), (12288,2), (48,2), (768,2), (3,2),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]

namespace OMA.A396493
open OMA.S_oeis_a396493

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem numericData4_spec : numericMaskList 4 = numericData4 := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem count4_verified :
    countMasks 16 Prod.fst Prod.snd (popWidth 16) 4 numericData4 65535 = 50018 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem computeUnsat_small (n : Fin 5) :
    computeUnsat n.val = (![0,10,831,9641,50018] : Fin 5 → ℕ) n := by
  fin_cases n
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [computeUnsat_eq_numeric, numericData4_spec]
    exact count4_verified

theorem finite_unsat_card_le_four (n : Fin 5) :
    Nat.card {f : Sym (Sym (Fin n.val × Bool) 3) 4 // ¬ Satisfiable f} =
      (![0,10,831,9641,50018] : Fin 5 → ℕ) n :=
  (computeUnsat_sound _).symm.trans (computeUnsat_small n)

end OMA.A396493

namespace OMA.A396493

open OMA.S_oeis_a396493

abbrev ClauseOn (V : Type*) := Sym (V × Bool) 3
abbrev FormulaOn (V : Type*) := Sym (ClauseOn V) 4
abbrev Clause (n : ℕ) := ClauseOn (Fin n)
abbrev Formula (n : ℕ) := FormulaOn (Fin n)

def clauseSupport {V : Type*} [DecidableEq V] (c : ClauseOn V) : Finset V :=
  (c : Multiset (V × Bool)).toFinset.image Prod.fst

def formulaSupport {V : Type*} [DecidableEq V] (f : FormulaOn V) : Finset V :=
  (f : Multiset (ClauseOn V)).toFinset.biUnion clauseSupport

abbrev AllUnsat (n : ℕ) := {f : Formula n // ¬ Satisfiable f}
abbrev FullUnsat (n : ℕ) :=
  {f : Formula n // ¬ Satisfiable f ∧ formulaSupport f = Finset.univ}

theorem mem_clauseSupport {V : Type*} [DecidableEq V] {c : ClauseOn V} {x : V} :
    x ∈ clauseSupport c ↔ ∃ l ∈ (c : Multiset (V × Bool)), l.1 = x := by
  simp [clauseSupport, Finset.mem_image]

theorem mem_formulaSupport {V : Type*} [DecidableEq V] {f : FormulaOn V} {x : V} :
    x ∈ formulaSupport f ↔
      ∃ c ∈ (f : Multiset (ClauseOn V)), ∃ l ∈ (c : Multiset (V × Bool)), l.1 = x := by
  simp [formulaSupport, Finset.mem_biUnion, mem_clauseSupport]

private theorem clause_count {V : Type*} [DecidableEq V] (c : ClauseOn V) :
    (clauseSupport c).card ≤ 3 :=
  (Finset.card_image_le.trans (Multiset.toFinset_card_le _)).trans_eq (by rw [Sym.card_coe])

private theorem clause_nonempty {V : Type*} [DecidableEq V] (c : ClauseOn V) :
    (clauseSupport c).Nonempty := by
  have h : 0 < (c : Multiset (V × Bool)).card := by rw [Sym.card_coe]; decide
  obtain ⟨l, hl⟩ := Multiset.card_pos_iff_exists_mem.mp h
  exact ⟨l.1, mem_clauseSupport.mpr ⟨l, hl, rfl⟩⟩

theorem formulaSupport_nonempty {V : Type*} [DecidableEq V] (f : FormulaOn V) :
    (formulaSupport f).Nonempty := by
  have h : 0 < (f : Multiset (ClauseOn V)).card := by rw [Sym.card_coe]; decide
  obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.mp h
  obtain ⟨x, hx⟩ := clause_nonempty c
  exact ⟨x, Finset.mem_biUnion.mpr ⟨c, Multiset.mem_toFinset.mpr hc, hx⟩⟩

/-- If every subfamily of distinct clauses has enough variables, Hall's theorem
gives separate variables on which to satisfy all clauses. -/
private theorem sat_of_hall {n : ℕ} (f : Formula n)
    (h : ∀ s : Finset ((f : Multiset (Clause n)).toFinset),
      s.card ≤ (s.biUnion fun c => clauseSupport c.val).card) : Satisfiable f := by
  classical
  obtain ⟨representative, hrep, hr⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun c : (f : Multiset (Clause n)).toFinset => clauseSupport c.val)).mp h
  choose literal hlits hvar using fun c => mem_clauseSupport.mp (hr c)
  let assignment (v : Fin n) :=
    if h : ∃ c, representative c = v then (literal (Classical.choose h)).2 else false
  refine ⟨assignment, ?_⟩
  intro c hc
  let i : (f : Multiset (Clause n)).toFinset := ⟨c, Multiset.mem_toFinset.mpr hc⟩
  refine ⟨literal i, hlits i, ?_⟩
  rw [hvar i]
  have hex : ∃ j, representative j = representative i := ⟨i, rfl⟩
  have heq : Classical.choose hex = i := hrep (Classical.choose_spec hex)
  change (if h : ∃ j, representative j = representative i then
    (literal (Classical.choose h)).2 else false) = (literal i).2
  rw [dif_pos hex, heq]

theorem support_card_le_seven {n : ℕ} (f : Formula n) (h : ¬ Satisfiable f) :
    (formulaSupport f).card ≤ 7 := by
  classical
  let clauses := (f : Multiset (Clause n)).toFinset
  let vars (c : clauses) := clauseSupport c.val
  have hHall : ¬ ∀ s : Finset clauses, s.card ≤ (s.biUnion vars).card :=
    fun hs => h (sat_of_hall f hs)
  push Not at hHall
  obtain ⟨s, hbad⟩ := hHall
  have hs : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c, hc⟩ := hs
  have hvars : 0 < (s.biUnion vars).card :=
    (Finset.card_pos.mpr (clause_nonempty c.val)).trans_le
      (Finset.card_le_card (Finset.subset_biUnion_of_mem vars hc))
  have hTwo : 2 ≤ s.card := by omega
  have hAll : (Finset.univ : Finset clauses).card ≤ 4 := by
    rw [Finset.card_univ, Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans_eq (by rw [Sym.card_coe])
  have hsFour : s.card ≤ 4 := (Finset.card_le_card (Finset.subset_univ s)).trans hAll
  have hComplement : ((Finset.univ : Finset clauses) \ s).card ≤ 4 - s.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s)]
    omega
  have hSplit : formulaSupport f = s.biUnion vars ∪ ((Finset.univ : Finset clauses) \ s).biUnion vars := by
    have hSupport : formulaSupport f = (Finset.univ : Finset clauses).biUnion vars := by
      ext x
      simp only [formulaSupport, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨c, hc, hx⟩ => ⟨⟨c, hc⟩, hx⟩, fun ⟨c, hx⟩ => ⟨c.val, c.property, hx⟩⟩
    rw [hSupport, ← Finset.union_biUnion, Finset.union_sdiff_of_subset (Finset.subset_univ s)]
  have hRest : (((Finset.univ : Finset clauses) \ s).biUnion vars).card ≤ 3 * (4 - s.card) := by
    refine (Finset.card_biUnion_le_card_mul _ _ 3 (fun c _ => clause_count c.val)).trans ?_
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left 3 hComplement
  rw [hSplit]
  have hu := Finset.card_union_le (s.biUnion vars) (((Finset.univ : Finset clauses) \ s).biUnion vars)
  omega

end OMA.A396493

namespace OMA.A396493

open OMA.S_oeis_a396493
open scoped BigOperators

private def renameClause {V W : Type*} (g : V → W) (c : ClauseOn V) : ClauseOn W :=
  c.map fun l => (g l.1, l.2)

private def renameFormula {V W : Type*} (g : V → W) (f : FormulaOn V) : FormulaOn W :=
  f.map (renameClause g)

private theorem rename_comp {V W X : Type*} (g : V → W) (h : W → X) (f : FormulaOn V) :
    renameFormula h (renameFormula g f) = renameFormula (h ∘ g) f := by
  unfold renameFormula
  rw [Sym.map_map]
  apply Sym.map_congr
  intro c _
  simp [renameClause]

private theorem rename_injective {V W : Type*} (g : V ↪ W) :
    Function.Injective (renameFormula g) := by
  apply Sym.map_injective _ 4
  apply Sym.map_injective _ 3
  intro a b h
  exact Prod.ext (g.injective (congrArg Prod.fst h)) (congrArg (fun l : W × Bool => l.2) h)

private theorem rename_eq_of_fixing_support {V : Type*} [DecidableEq V]
    {f : FormulaOn V} {g : V → V} (h : ∀ x ∈ formulaSupport f, g x = x) :
    renameFormula g f = f := by
  calc
    renameFormula g f = Sym.map id f := by
      unfold renameFormula
      apply Sym.map_congr
      intro c hc
      calc
        renameClause g c = Sym.map id c := by
          unfold renameClause
          apply Sym.map_congr
          intro l hl
          exact Prod.ext (h l.1 (mem_formulaSupport.mpr ⟨c, hc, l, hl, rfl⟩)) rfl
        _ = c := Sym.map_id c
    _ = f := Sym.map_id f

private theorem rename_support {V W : Type*} [DecidableEq V] [DecidableEq W]
    (g : V → W) (f : FormulaOn V) :
    formulaSupport (renameFormula g f) = (formulaSupport f).image g := by
  ext y
  rw [mem_formulaSupport, Finset.mem_image]
  constructor
  · rintro ⟨c, hc, l, hl, hy⟩
    change c ∈ f.map (renameClause g) at hc
    obtain ⟨c₀, hc₀, rfl⟩ := Sym.mem_map.mp hc
    change l ∈ c₀.map (fun l => (g l.1, l.2)) at hl
    obtain ⟨l₀, hl₀, rfl⟩ := Sym.mem_map.mp hl
    exact ⟨l₀.1, mem_formulaSupport.mpr ⟨c₀, hc₀, l₀, hl₀, rfl⟩, hy⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, hc, l, hl, rfl⟩ := mem_formulaSupport.mp hx
    refine ⟨renameClause g c, ?_, (g l.1, l.2), ?_, rfl⟩
    · exact Sym.mem_map.mpr ⟨c, hc, rfl⟩
    · exact Sym.mem_map.mpr ⟨l, hl, rfl⟩

private theorem rename_sat_iff {n m : ℕ} (g : Fin n ↪ Fin m) (f : Formula n) :
    Satisfiable (renameFormula g f) ↔ Satisfiable f := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ ∘ g, ?_⟩
    intro c hc
    have hg : renameClause g c ∈ (renameFormula g f : Multiset (Clause m)) :=
      Sym.mem_map.mpr ⟨c, hc, rfl⟩
    obtain ⟨l, hl, heq⟩ := hσ _ hg
    change l ∈ c.map (fun l => (g l.1, l.2)) at hl
    obtain ⟨l₀, hl₀, rfl⟩ := Sym.mem_map.mp hl
    exact ⟨l₀, hl₀, heq⟩
  · classical
    rintro ⟨σ, hσ⟩
    let τ (x : Fin m) := if hx : ∃ y : Fin n, g y = x then σ (Classical.choose hx) else false
    have hτ (y : Fin n) : τ (g y) = σ y := by
      have he : ∃ x, g x = g y := ⟨y, rfl⟩
      change (if h : ∃ x, g x = g y then σ (Classical.choose h) else false) = σ y
      rw [dif_pos he, g.injective (Classical.choose_spec he)]
    refine ⟨τ, ?_⟩
    intro c hc
    change c ∈ f.map (renameClause g) at hc
    obtain ⟨c₀, hc₀, rfl⟩ := Sym.mem_map.mp hc
    obtain ⟨l, hl, heq⟩ := hσ c₀ hc₀
    exact ⟨(g l.1, l.2), Sym.mem_map.mpr ⟨l, hl, rfl⟩, (hτ l.1).trans heq⟩

abbrev SupportFiber {n : ℕ} (s : Finset (Fin n)) :=
  {f : Formula n // ¬ Satisfiable f ∧ formulaSupport f = s}

/-- Relabel a formula using exactly the variables indexed by a given support. -/
noncomputable def supportFiberEquiv {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) :
    FullUnsat k ≃ SupportFiber s := by
  classical
  let e := (s.orderIsoOfFin hs).toEquiv
  let g : Fin k ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  have heval (x : Fin k) : g x = (e x).val := rfl
  have heimage : (Finset.univ : Finset (Fin k)).image g = s := by
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨y, _, rfl⟩
      exact (e y).property
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, by rw [heval, e.apply_symm_apply]⟩
  let toFiber (f : FullUnsat k) : SupportFiber s :=
    ⟨renameFormula g f.val,
      (fun h => f.property.1 ((rename_sat_iff g f.val).mp h)),
      by rw [rename_support, f.property.2, heimage]⟩
  apply Equiv.ofBijective toFiber
  constructor
  · intro f₁ f₂ heq
    apply Subtype.ext
    exact rename_injective g (congrArg Subtype.val heq)
  · intro f
    have hne : s.Nonempty := f.property.2 ▸ formulaSupport_nonempty f.val
    let defaultIndex := e.symm ⟨hne.choose, hne.choose_spec⟩
    let inverse (x : Fin n) : Fin k :=
      if hx : x ∈ s then e.symm ⟨x, hx⟩ else defaultIndex
    have hback : ∀ x ∈ s, g (inverse x) = x := by
      intro x hx
      rw [heval]
      change (e (if hx : x ∈ s then e.symm ⟨x, hx⟩ else defaultIndex)).val = x
      rw [dif_pos hx, e.apply_symm_apply]
    let small := renameFormula inverse f.val
    have hmap : renameFormula g small = f.val := by
      change renameFormula g (renameFormula inverse f.val) = f.val
      rw [rename_comp]
      apply rename_eq_of_fixing_support
      intro x hx
      exact hback x (f.property.2 ▸ hx)
    have hunsat : ¬ Satisfiable small := by
      intro h
      apply f.property.1
      rw [← hmap]
      exact (rename_sat_iff g small).mpr h
    have hfull : formulaSupport small = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro x
      have hsx : g x ∈ (formulaSupport small).image g := by
        rw [← rename_support, hmap, f.property.2]
        exact (e x).property
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hsx
      exact g.injective hyx ▸ hy
    refine ⟨⟨small, hunsat, hfull⟩, Subtype.ext ?_⟩
    exact hmap

private abbrev SizedSupport (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

private def bySupportEquiv (n : ℕ) :
    AllUnsat n ≃ Σ k : Fin 8, Σ s : SizedSupport n k.val, SupportFiber s.val where
  toFun f := ⟨⟨(formulaSupport f.val).card, Nat.lt_succ_of_le (support_card_le_seven _ f.property)⟩,
    ⟨⟨formulaSupport f.val, rfl⟩, ⟨f.val, f.property, rfl⟩⟩⟩
  invFun p := ⟨p.2.2.val, p.2.2.property.1⟩
  left_inv f := by cases f; rfl
  right_inv := by
    rintro ⟨⟨k, hk⟩, ⟨⟨s, hs⟩, ⟨f, hf, hfs⟩⟩⟩
    change s.card = k at hs
    change formulaSupport f = s at hfs
    subst s
    subst k
    rfl

private theorem sizedSupport_card (n k : ℕ) : Nat.card (SizedSupport n k) = n.choose k := by
  have e : SizedSupport n k ≃ ↥((Finset.univ : Finset (Fin n)).powersetCard k) :=
    Equiv.subtypeEquivRight (fun s => Finset.mem_powersetCard_univ.symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard]
  simp

private theorem fixedSize_card (n k : ℕ) :
    Nat.card (Σ s : SizedSupport n k, SupportFiber s.val) = n.choose k * Nat.card (FullUnsat k) := by
  classical
  rw [Nat.card_sigma]
  simp_rw [← fun s : SizedSupport n k => Nat.card_congr (supportFiberEquiv s.val s.property)]
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card, sizedSupport_card]

/-- Every unsatisfiable formula has a unique support with at most seven variables. -/
theorem unsat_card_expansion (n : ℕ) :
    Nat.card (AllUnsat n) = ∑ k ∈ Finset.range 8, n.choose k * Nat.card (FullUnsat k) := by
  classical
  rw [Nat.card_congr (bySupportEquiv n), Nat.card_sigma]
  simp_rw [fixedSize_card]
  exact Fin.sum_univ_eq_sum_range (fun k => n.choose k * Nat.card (FullUnsat k)) 8

end OMA.A396493

namespace OMA.A396493

open OMA.S_oeis_a396493
open scoped BigOperators

def supportCount (k : ℕ) : ℕ := [0, 10, 811, 7178, 16400, 22000, 15360, 4480].getD k 0

abbrev finiteCounts : Fin 8 → ℕ := ![0, 10, 831, 9641, 50018, 183940, 549145, 1416331]

theorem finiteCounts_expansion : ∀ n : Fin 8,
    (∑ k ∈ Finset.range 8, n.val.choose k * supportCount k) = finiteCounts n := by
  decide +kernel

/-- Binomial coefficients make the system triangular, with diagonal entries one. -/
theorem coefficients_unique {bound : ℕ} (hb : bound ≤ 8) (u v : ℕ → ℕ)
    (h : ∀ n < bound,
      (∑ k ∈ Finset.range 8, n.choose k * u k) = ∑ k ∈ Finset.range 8, n.choose k * v k) :
    ∀ n < bound, u n = v n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have htruncate (g : ℕ → ℕ) :
        (∑ k ∈ Finset.range 8, n.choose k * g k) =
          ∑ k ∈ Finset.range (n + 1), n.choose k * g k := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
      intro k _ hk
      have hlt : n < k := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
      rw [Nat.choose_eq_zero_of_lt hlt, zero_mul]
    have hlast := h n hn
    rw [htruncate u, htruncate v, Finset.sum_range_succ, Finset.sum_range_succ,
      Nat.choose_self, one_mul, one_mul] at hlast
    have hearly : (∑ k ∈ Finset.range n, n.choose k * u k) =
        ∑ k ∈ Finset.range n, n.choose k * v k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkn := Finset.mem_range.mp hk
      rw [ih k hkn (hkn.trans hn)]
    omega

private theorem support_counts_of_finite
    (h : ∀ n : Fin 8, Nat.card (AllUnsat n.val) = finiteCounts n) :
    ∀ k < 8, Nat.card (FullUnsat k) = supportCount k := by
  apply coefficients_unique (le_refl 8)
  intro n hn
  calc
    (∑ k ∈ Finset.range 8, n.choose k * Nat.card (FullUnsat k)) = Nat.card (AllUnsat n) :=
      (unsat_card_expansion n).symm
    _ = finiteCounts ⟨n, hn⟩ := h ⟨n, hn⟩
    _ = ∑ k ∈ Finset.range 8, n.choose k * supportCount k :=
      (finiteCounts_expansion ⟨n, hn⟩).symm

private theorem choose_as_polynomial (n k : ℕ) :
    (n.choose k : ℚ) = (∏ i ∈ Finset.range k, ((n : ℚ) - i)) / (k.factorial : ℚ) := by
  by_cases h : k ≤ n
  · have hprod : (n.descFactorial k : ℚ) = ∏ i ∈ Finset.range k, ((n : ℚ) - i) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro i hi
      exact Nat.cast_sub ((Finset.mem_range.mp hi).le.trans h)
    apply (eq_div_iff (by positivity : (k.factorial : ℚ) ≠ 0)).mpr
    rw [← hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm]
  · have hn : n ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    rw [Nat.choose_eq_zero_of_lt (by omega : n < k), Finset.prod_eq_zero hn (sub_self _)]
    simp

private theorem unsat_polynomial (n : ℕ) :
    (∑ k ∈ Finset.range 8, (n.choose k : ℚ) * (supportCount k : ℚ)) =
      (n : ℚ) * (16 * (n : ℚ) ^ 6 + 48 * n ^ 5 + 340 * n ^ 4 + 180 * n ^ 3 + 2818 * n ^ 2
        - 10011 * n + 6789) / 18 := by
  norm_num [Finset.sum_range_succ, choose_as_polynomial, Finset.prod_range_succ,
    supportCount, Nat.factorial]
  ring

private theorem partition_count (n : ℕ) :
    a n + Nat.card (AllUnsat n) = ((2 * n + 2).choose 3 + 3).choose 4 := by
  classical
  let : Fintype {f : Formula n // Satisfiable f} := Fintype.ofFinite _
  let : Fintype (AllUnsat n) := Fintype.ofFinite _
  have hsat : Fintype.card {f : Formula n // Satisfiable f} = a n := by
    unfold a
    exact Fintype.card_of_subtype _ (by simp)
  have hunsat : Nat.card (AllUnsat n) =
      Fintype.card (Formula n) - Fintype.card {f : Formula n // Satisfiable f} := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_compl (fun f : Formula n => Satisfiable f)
  have hle : Fintype.card {f : Formula n // Satisfiable f} ≤ Fintype.card (Formula n) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have htotal : Fintype.card (Formula n) = ((2 * n + 2).choose 3 + 3).choose 4 := by
    simp only [Formula, FormulaOn, ClauseOn, Sym.card_sym_eq_choose, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    rw [show n * 2 + 3 - 1 = 2 * n + 2 by omega]
    congr 1
  omega

theorem exact_from_finite_counts
    (h : ∀ n : Fin 8, Nat.card (AllUnsat n.val) = finiteCounts n) :
    type_of% @OMA.S_oeis_a396493.main := by
  intro n _
  have hcount := partition_count n
  have hcast : (a n : ℚ) + (Nat.card (AllUnsat n) : ℚ) =
      (((2 * n + 2).choose 3 + 3).choose 4 : ℚ) := by exact_mod_cast hcount
  have hunsat : (Nat.card (AllUnsat n) : ℚ) =
      ∑ k ∈ Finset.range 8, (n.choose k : ℚ) * (supportCount k : ℚ) := by
    rw [unsat_card_expansion, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.cast_mul, support_counts_of_finite h k (Finset.mem_range.mp hk)]
  rw [hunsat, unsat_polynomial] at hcast
  linarith

end OMA.A396493

namespace OMA.A396493

open scoped BigOperators

abbrev fiveCounts : Fin 5 → ℕ := ![0, 10, 831, 9641, 50018]

private theorem fiveCounts_agree : ∀ k : Fin 5,
    fiveCounts k = finiteCounts ⟨k.val, k.isLt.trans (by decide)⟩ := by
  decide +kernel

/-- Counts up through four variables and the three high support coefficients
determine the exact registered polynomial. -/
theorem exact_from_five_and_high
    (small : ∀ j : Fin 5, Nat.card (AllUnsat j.val) = fiveCounts j)
    (top5 : Nat.card (FullUnsat 5) = 22000)
    (top6 : Nat.card (FullUnsat 6) = 15360)
    (top7 : Nat.card (FullUnsat 7) = 4480) :
    type_of% @OMA.S_oeis_a396493.main := by
  have lowCoefficients : ∀ n < 5, Nat.card (FullUnsat n) = supportCount n := by
    apply coefficients_unique (by decide : 5 ≤ 8)
    intro n hn
    calc
      (∑ k ∈ Finset.range 8, n.choose k * Nat.card (FullUnsat k)) = Nat.card (AllUnsat n) :=
        (unsat_card_expansion n).symm
      _ = fiveCounts ⟨n, hn⟩ := small ⟨n, hn⟩
      _ = finiteCounts ⟨n, hn.trans (by decide)⟩ := fiveCounts_agree ⟨n, hn⟩
      _ = ∑ k ∈ Finset.range 8, n.choose k * supportCount k :=
        (finiteCounts_expansion ⟨n, hn.trans (by decide)⟩).symm
  have allCoefficients (n : ℕ) (hn : n < 8) : Nat.card (FullUnsat n) = supportCount n := by
    by_cases hsmall : n < 5
    · exact lowCoefficients n hsmall
    have hlarge : 5 ≤ n := by omega
    interval_cases n
    · exact top5
    · exact top6
    · exact top7
  apply exact_from_finite_counts
  intro n
  rw [unsat_card_expansion]
  calc
    (∑ k ∈ Finset.range 8, n.val.choose k * Nat.card (FullUnsat k)) =
        ∑ k ∈ Finset.range 8, n.val.choose k * supportCount k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [allCoefficients k (Finset.mem_range.mp hk)]
    _ = finiteCounts n := finiteCounts_expansion n

end OMA.A396493

namespace OMA.A396493

def clauseFamilySat {n : ℕ} (cs : Finset (Clause n)) : Prop :=
  ∃ σ : Fin n → Bool, ∀ c ∈ cs, ∃ l ∈ (c : Multiset (Fin n × Bool)), σ l.1 = l.2

private theorem hall_extension {n : ℕ} (cs : Finset (Clause n)) (blocked : Finset (Fin n))
    (prior : Fin n → Bool)
    (h : ∀ s ⊆ cs, s.card ≤ (s.biUnion clauseSupport \ blocked).card) :
    ∃ σ : Fin n → Bool, (∀ v ∈ blocked, σ v = prior v) ∧
      ∀ c ∈ cs, ∃ l ∈ (c : Multiset (Fin n × Bool)), σ l.1 = l.2 := by
  classical
  let targets (c : cs) := clauseSupport c.val \ blocked
  have hHall (s : Finset cs) : s.card ≤ (s.biUnion targets).card := by
    let emb : cs ↪ Clause n := Function.Embedding.subtype _
    have hs : s.map emb ⊆ cs := by
      intro c hc
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hc
      exact i.property
    have heq : s.biUnion targets = (s.map emb).biUnion clauseSupport \ blocked := by
      ext v
      constructor
      · intro hv
        obtain ⟨c, hc, hv⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨hmem, hbad⟩ := Finset.mem_sdiff.mp hv
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
          ⟨c.val, Finset.mem_map.mpr ⟨c, hc, rfl⟩, hmem⟩, hbad⟩
      · intro hv
        obtain ⟨hmem, hbad⟩ := Finset.mem_sdiff.mp hv
        obtain ⟨c, hc, hvc⟩ := Finset.mem_biUnion.mp hmem
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hc
        exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_sdiff.mpr ⟨hvc, hbad⟩⟩
    rw [heq, ← Finset.card_map (f := emb) (s := s)]
    exact h _ hs
  obtain ⟨rep, hinj, hrep⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' targets).mp hHall
  have hn (c : cs) : rep c ∈ clauseSupport c.val := (Finset.mem_sdiff.mp (hrep c)).1
  choose lit hlit hvar using fun c => mem_clauseSupport.mp (hn c)
  let σ (v : Fin n) := if hv : ∃ c : cs, rep c = v then (lit (Classical.choose hv)).2 else prior v
  refine ⟨σ, ?_, ?_⟩
  · intro v hv
    have hnone : ¬ ∃ c : cs, rep c = v := by
      rintro ⟨c, hc⟩
      exact (Finset.mem_sdiff.mp (hrep c)).2 (by rwa [hc])
    change (if hv : ∃ c : cs, rep c = v then (lit (Classical.choose hv)).2 else prior v) = prior v
    exact dif_neg hnone
  · intro c hc
    let i : cs := ⟨c, hc⟩
    refine ⟨lit i, hlit i, ?_⟩
    rw [hvar i]
    have hex : ∃ j : cs, rep j = rep i := ⟨i, rfl⟩
    change (if h : ∃ j : cs, rep j = rep i then (lit (Classical.choose h)).2 else prior (rep i)) =
      (lit i).2
    rw [dif_pos hex, hinj (Classical.choose_spec hex)]

private def deficiency {n : ℕ} (s : Finset (Clause n)) : ℤ :=
  (s.card : ℤ) - ((s.biUnion clauseSupport).card : ℤ)

/-- Tarsi's support bound for the exact clause model, without any assumption
on the number of clauses. -/
theorem minimal_core_support_lt {n : ℕ} (cs : Finset (Clause n))
    (hbad : ¬ clauseFamilySat cs)
    (hmin : ∀ s ⊆ cs, s ≠ cs → clauseFamilySat s) :
    (cs.biUnion clauseSupport).card < cs.card := by
  classical
  obtain ⟨s, hsmem, hmax⟩ := Finset.exists_max_image cs.powerset deficiency cs.powerset_nonempty
  have hs : s ⊆ cs := Finset.mem_powerset.mp hsmem
  have hpos : 0 < deficiency s := by
    by_contra! hle
    have hHall (u : Finset (Clause n)) (hu : u ⊆ cs) :
        u.card ≤ (u.biUnion clauseSupport \ (∅ : Finset (Fin n))).card := by
      have hm := hmax u (Finset.mem_powerset.mpr hu)
      unfold deficiency at hm hle
      simp only [Finset.sdiff_empty]
      omega
    obtain ⟨σ, _, hσ⟩ := hall_extension cs ∅ (fun _ => false) hHall
    exact hbad ⟨σ, hσ⟩
  have heq : s = cs := by
    by_contra hne
    obtain ⟨τ, hτ⟩ := hmin s hs hne
    have hHall (u : Finset (Clause n)) (hu : u ⊆ cs \ s) :
        u.card ≤ (u.biUnion clauseSupport \ s.biUnion clauseSupport).card := by
      have hd : Disjoint s u := Finset.disjoint_of_subset_right hu Finset.disjoint_sdiff
      have hm := hmax (s ∪ u) (Finset.mem_powerset.mpr
        (Finset.union_subset hs (hu.trans Finset.sdiff_subset)))
      unfold deficiency at hm
      rw [Finset.card_union_of_disjoint hd, Finset.union_biUnion] at hm
      have hc : (s.biUnion clauseSupport ∪ u.biUnion clauseSupport).card =
          (s.biUnion clauseSupport).card + (u.biUnion clauseSupport \ s.biUnion clauseSupport).card := by
        rw [Finset.union_comm, ← Finset.sdiff_union_self_eq_union,
          Finset.card_union_of_disjoint Finset.sdiff_disjoint, Nat.add_comm]
      rw [hc] at hm
      omega
    obtain ⟨σ, hσ, hext⟩ := hall_extension (cs \ s) (s.biUnion clauseSupport) τ hHall
    apply hbad
    refine ⟨σ, ?_⟩
    intro c hc
    by_cases hcs : c ∈ s
    · obtain ⟨l, hl, ht⟩ := hτ c hcs
      have hv : l.1 ∈ s.biUnion clauseSupport :=
        Finset.mem_biUnion.mpr ⟨c, hcs, mem_clauseSupport.mpr ⟨l, hl, rfl⟩⟩
      exact ⟨l, hl, (hσ l.1 hv).trans ht⟩
    · exact hext c (Finset.mem_sdiff.mpr ⟨hc, hcs⟩)
  rw [heq] at hpos
  unfold deficiency at hpos
  omega

end OMA.A396493

namespace OMA.A396493

open OMA.S_oeis_a396493

def unitClause {n : ℕ} (x : Fin n) (b : Bool) : Clause n := Sym.replicate 3 (x, b)

@[simp] theorem unit_support {n : ℕ} (x : Fin n) (b : Bool) :
    clauseSupport (unitClause x b) = {x} := by
  ext y
  rw [mem_clauseSupport, Finset.mem_singleton]
  constructor
  · rintro ⟨l, hl, hy⟩
    change l ∈ Sym.replicate 3 (x, b) at hl
    have hel : l = (x, b) := Sym.mem_replicate.mp hl |>.2
    simpa [hel] using hy.symm
  · intro hxy
    subst y
    refine ⟨(x, b), ?_, rfl⟩
    change (x, b) ∈ Sym.replicate 3 (x, b)
    simp

theorem opposite_units_ne {n : ℕ} (x : Fin n) : unitClause x false ≠ unitClause x true := by
  intro h
  have hm : (x, false) ∈ unitClause x false := by simp [unitClause]
  rw [h] at hm
  simp [unitClause] at hm

theorem min_core_exists {n : ℕ} (f : Formula n) (h : ¬ Satisfiable f) :
    ∃ s ⊆ (f : Multiset (Clause n)).toFinset, ¬ clauseFamilySat s ∧
      ∀ t ⊆ s, t ≠ s → clauseFamilySat t := by
  classical
  let C := (f : Multiset (Clause n)).toFinset
  let candidates := C.powerset.filter (fun s => ¬ clauseFamilySat s)
  have hC : ¬ clauseFamilySat C := by
    intro hs
    obtain ⟨σ, hσ⟩ := hs
    exact h ⟨σ, fun c hc => hσ c (Multiset.mem_toFinset.mpr hc)⟩
  have hc : C ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl), hC⟩
  obtain ⟨s, hs, hleast⟩ := Finset.exists_min_image candidates Finset.card ⟨C, hc⟩
  have hsC : s ⊆ C := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
  refine ⟨s, hsC, (Finset.mem_filter.mp hs).2, ?_⟩
  intro t hts hne
  by_contra hbad
  have ht : t ∈ candidates := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hts.trans hsC), hbad⟩
  exact (Nat.not_le_of_lt (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hts, hne⟩)))
    (hleast t ht)

theorem unit_mem_of_singleton_support {n : ℕ} {s : Finset (Clause n)} {x : Fin n}
    (hbad : ¬ clauseFamilySat s) (hv : s.biUnion clauseSupport = {x}) (b : Bool) :
    unitClause x b ∈ s := by
  classical
  have hfail : ¬ (∀ c ∈ s, ∃ l ∈ (c : Multiset (Fin n × Bool)), (!b) = l.2) :=
    fun h => hbad ⟨fun _ => !b, h⟩
  push Not at hfail
  obtain ⟨c, hc, hfalse⟩ := hfail
  have hcEq : c = unitClause x b := by
    apply Sym.eq_replicate.mpr
    intro l hl
    have hlx : l.1 ∈ s.biUnion clauseSupport :=
      Finset.mem_biUnion.mpr ⟨c, hc, mem_clauseSupport.mpr ⟨l, hl, rfl⟩⟩
    rw [hv, Finset.mem_singleton] at hlx
    apply Prod.ext hlx
    have hsign := hfalse l hl
    cases b <;> cases h : l.2 <;> simp_all
  exact hcEq ▸ hc

end OMA.A396493

namespace OMA.A396493

private theorem core_budget {n : ℕ} (f : FullUnsat n) (s : Finset (Clause n))
    (hs : s ⊆ (f.val : Multiset (Clause n)).toFinset) (hbad : ¬ clauseFamilySat s)
    (hmin : ∀ t ⊆ s, t ≠ s → clauseFamilySat t) :
    let C := (f.val : Multiset (Clause n)).toFinset
    let V := s.biUnion clauseSupport
    let W := (C \ s).biUnion clauseSupport
    0 < V.card ∧ V.card < s.card ∧ s.card ≤ C.card ∧ C.card ≤ 4 ∧
      (V ∪ W).card = n ∧ W.card ≤ (C.card - s.card) * 3 := by
  let C := (f.val : Multiset (Clause n)).toFinset
  let V := s.biUnion clauseSupport
  let W := (C \ s).biUnion clauseSupport
  change 0 < V.card ∧ V.card < s.card ∧ s.card ≤ C.card ∧ C.card ≤ 4 ∧
    (V ∪ W).card = n ∧ W.card ≤ (C.card - s.card) * 3
  have hminvar := minimal_core_support_lt s hbad hmin
  have hpos : 0 < V.card := by
    have hSne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c, hc⟩ := hSne
    have hcard : 0 < (c : Multiset (Fin n × Bool)).card := by rw [Sym.card_coe]; decide
    obtain ⟨l, hl⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
    exact Finset.card_pos.mpr ⟨l.1, Finset.mem_biUnion.mpr
      ⟨c, hc, mem_clauseSupport.mpr ⟨l, hl, rfl⟩⟩⟩
  have hccard : C.card ≤ 4 := (Multiset.toFinset_card_le _).trans_eq (by rw [Sym.card_coe])
  have hvw : V ∪ W = formulaSupport f.val := by
    change s.biUnion clauseSupport ∪ (C \ s).biUnion clauseSupport = C.biUnion clauseSupport
    rw [← Finset.union_biUnion, Finset.union_sdiff_of_subset hs]
  have htotal : (V ∪ W).card = n := by rw [hvw, f.property.2]; simp
  have hW : W.card ≤ (C.card - s.card) * 3 := by
    have hbound : W.card ≤ (C \ s).card * 3 := by
      apply Finset.card_biUnion_le_card_mul
      intro c _
      exact (Finset.card_image_le.trans (Multiset.toFinset_card_le _)).trans_eq (by rw [Sym.card_coe])
    have hcEq : (C \ s).card = C.card - s.card := Finset.card_sdiff_of_subset hs
    rw [hcEq] at hbound
    exact hbound
  exact ⟨hpos, hminvar, Finset.card_le_card hs, hccard, htotal, hW⟩

private theorem core_pair {n : ℕ} (f : Formula n) (s : Finset (Clause n))
    (hs : s ⊆ (f : Multiset (Clause n)).toFinset) (hbad : ¬ clauseFamilySat s)
    (hv : (s.biUnion clauseSupport).card = 1) :
    ∃ x, unitClause x false ∈ f ∧ unitClause x true ∈ f := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hv
  exact ⟨x, Multiset.mem_toFinset.mp (hs (unit_mem_of_singleton_support hbad hx false)),
    Multiset.mem_toFinset.mp (hs (unit_mem_of_singleton_support hbad hx true))⟩

theorem full_unsat_has_pair_of_six_le {n : ℕ} (hn : 6 ≤ n) (f : FullUnsat n) :
    ∃ x, unitClause x false ∈ f.val ∧ unitClause x true ∈ f.val := by
  obtain ⟨s, hs, hbad, hmin⟩ := min_core_exists f.val f.property.1
  obtain ⟨hpos, hdef, hsub, hfour, htotal, hW⟩ := core_budget f s hs hbad hmin
  have hu := Finset.card_union_le (s.biUnion clauseSupport)
    (((f.val : Multiset (Clause n)).toFinset \ s).biUnion clauseSupport)
  exact core_pair f.val s hs hbad (by omega)

def appendCore {n : ℕ} (s : Finset (Clause n)) (hs : s.card = 3) (a : Clause n) : Formula n :=
  ⟨a ::ₘ s.val, by simpa using hs⟩

theorem mem_appendCore {n : ℕ} (s : Finset (Clause n)) (hs : s.card = 3) (a c : Clause n) :
    c ∈ appendCore s hs a ↔ c = a ∨ c ∈ s := by
  change c ∈ a ::ₘ s.val ↔ _
  simp

theorem appendCore_support {n : ℕ} (s : Finset (Clause n)) (hs : s.card = 3) (a : Clause n) :
    formulaSupport (appendCore s hs a) = clauseSupport a ∪ s.biUnion clauseSupport := by
  ext x
  simp only [formulaSupport, Finset.mem_biUnion, Multiset.mem_toFinset, Finset.mem_union]
  change (∃ c ∈ appendCore s hs a, x ∈ clauseSupport c) ↔ _
  simp_rw [mem_appendCore]
  simp [or_and_right, exists_or]

/-- An unsatisfiable formula of full support on five variables without an opposite
unit pair has a three-clause core on two variables and a separate three-variable clause. -/
theorem full_five_without_pair_shape (f : FullUnsat 5)
    (hpair : ¬ ∃ x, unitClause x false ∈ f.val ∧ unitClause x true ∈ f.val) :
    ∃ (s : Finset (Clause 5)) (hs : s.card = 3) (a : Clause 5),
      f.val = appendCore s hs a ∧ ¬ clauseFamilySat s ∧
        (s.biUnion clauseSupport).card = 2 ∧
        clauseSupport a = Finset.univ \ s.biUnion clauseSupport := by
  let C := (f.val : Multiset (Clause 5)).toFinset
  obtain ⟨s, hs, hbad, hmin⟩ := min_core_exists f.val f.property.1
  change s ⊆ C at hs
  let V := s.biUnion clauseSupport
  let remain := C \ s
  let W := remain.biUnion clauseSupport
  obtain ⟨hpos, hdef, hsub, hfour, htotal, hW⟩ := core_budget f s hs hbad hmin
  change 0 < V.card at hpos
  change V.card < s.card at hdef
  change s.card ≤ C.card at hsub
  change C.card ≤ 4 at hfour
  change (V ∪ W).card = 5 at htotal
  change W.card ≤ (C.card - s.card) * 3 at hW
  have hlow : 3 ≤ s.card := by
    by_contra! h
    exact hpair (core_pair f.val s hs hbad (by change V.card = 1; omega))
  have hu := Finset.card_union_le V W
  have hs3 : s.card = 3 := by omega
  have hv2 : V.card = 2 := by omega
  have hW3 : W.card = 3 := by omega
  have hC4 : C.card = 4 := by omega
  have hRem : remain.card = 1 := by
    change (C \ s).card = 1
    rw [Finset.card_sdiff_of_subset hs, hC4, hs3]
  have hD : Disjoint V W := Finset.card_union_eq_card_add_card.mp (by omega)
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hRem
  have hAW : clauseSupport a = W := by simp [W, ha]
  have haC : a ∈ C \ s := by change a ∈ remain; simp [ha]
  have hnot : a ∉ s := (Finset.mem_sdiff.mp haC).2
  have hcomp : clauseSupport a = Finset.univ \ V := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hv =>
        Finset.disjoint_left.mp hD hv (hAW ▸ hx)⟩
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hv2, hAW, hW3]
  refine ⟨s, hs3, a, ?_, hbad, hv2, hcomp⟩
  symm
  apply Subtype.ext
  have hn : ((appendCore s hs3 a : Formula 5) : Multiset (Clause 5)).Nodup :=
    Multiset.nodup_cons.mpr ⟨by simpa using hnot, s.nodup⟩
  have hsubset : (appendCore s hs3 a : Multiset (Clause 5)) ⊆ (f.val : Multiset (Clause 5)) := by
    intro c hc
    change c ∈ appendCore s hs3 a at hc
    rcases (mem_appendCore s hs3 a c).mp hc with rfl | hm
    · exact Multiset.mem_toFinset.mp (Finset.sdiff_subset haC)
    · exact Multiset.mem_toFinset.mp (hs hm)
  exact Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hn).mpr hsubset) (by simp)

end OMA.A396493

namespace OMA.A396493

abbrev SignedClause {n : ℕ} (s : Finset (Fin n)) := {c : Clause n // clauseSupport c = s}

private def attachSigns {n : ℕ} (s : Finset (Fin n)) (σ : s → Bool) : s ↪ (Fin n × Bool) :=
  ⟨fun x => (x.val, σ x), fun _ _ h => Subtype.ext (congrArg Prod.fst h)⟩

private def fromSigns {n : ℕ} (s : Finset (Fin n)) (hs : s.card = 3) (σ : s → Bool) : Clause n :=
  ⟨(s.attach.map (attachSigns s σ)).val, by
    change (s.attach.map (attachSigns s σ)).card = 3
    rw [Finset.card_map, Finset.card_attach, hs]⟩

private theorem mem_fromSigns {n : ℕ} (s : Finset (Fin n)) (hs : s.card = 3)
    (σ : s → Bool) (y : Fin n × Bool) : y ∈ fromSigns s hs σ ↔ ∃ x : s, y = (x.val, σ x) := by
  change y ∈ s.attach.map (attachSigns s σ) ↔ _
  constructor
  · intro hy
    obtain ⟨x, _, h⟩ := Finset.mem_map.mp hy
    exact ⟨x, h.symm⟩
  · rintro ⟨x, rfl⟩
    exact Finset.mem_map.mpr ⟨x, by simp, rfl⟩

private theorem fromSigns_support {n : ℕ} (s : Finset (Fin n)) (hs : s.card = 3) (σ : s → Bool) :
    clauseSupport (fromSigns s hs σ) = s := by
  ext y
  rw [mem_clauseSupport]
  constructor
  · rintro ⟨l, hl, he⟩
    obtain ⟨x, rfl⟩ := (mem_fromSigns s hs σ l).mp hl
    exact he ▸ x.property
  · intro hy
    exact ⟨(y, σ ⟨y, hy⟩), (mem_fromSigns s hs σ _).mpr ⟨⟨y, hy⟩, rfl⟩, rfl⟩

noncomputable def signsEquiv {n : ℕ} (s : Finset (Fin n)) (hs : s.card = 3) :
    (s → Bool) ≃ SignedClause s := by
  classical
  let e (σ : s → Bool) : SignedClause s := ⟨fromSigns s hs σ, fromSigns_support s hs σ⟩
  apply Equiv.ofBijective e
  constructor
  · intro σ τ h
    funext x
    have he : fromSigns s hs σ = fromSigns s hs τ := congrArg Subtype.val h
    have hx : (x.val, σ x) ∈ fromSigns s hs σ := (mem_fromSigns s hs σ _).mpr ⟨x, rfl⟩
    rw [he] at hx
    obtain ⟨y, hy⟩ := (mem_fromSigns s hs τ _).mp hx
    have hxy : x = y := Subtype.ext (congrArg Prod.fst hy)
    subst y
    exact congrArg Prod.snd hy
  · intro c
    have hex (x : s) : ∃ b : Bool, (x.val, b) ∈ (c.val : Multiset (Fin n × Bool)) := by
      have hx : x.val ∈ clauseSupport c.val := c.property.symm ▸ x.property
      obtain ⟨l, hl, he⟩ := mem_clauseSupport.mp hx
      exact ⟨l.2, (show l = (x.val, l.2) from Prod.ext he rfl) ▸ hl⟩
    choose σ hσ using hex
    refine ⟨σ, Subtype.ext ?_⟩
    change fromSigns s hs σ = c.val
    apply Subtype.ext
    have hsub : (fromSigns s hs σ : Multiset (Fin n × Bool)) ⊆ (c.val : Multiset (Fin n × Bool)) := by
      intro y hy
      obtain ⟨x, rfl⟩ := (mem_fromSigns s hs σ y).mp hy
      exact hσ x
    have hn : (fromSigns s hs σ : Multiset (Fin n × Bool)).Nodup :=
      (s.attach.map (attachSigns s σ)).nodup
    exact Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hn).mpr hsub) (by simp)

theorem signedClause_card {n : ℕ} (s : Finset (Fin n)) (hs : s.card = 3) :
    Nat.card (SignedClause s) = 8 := by
  rw [← Nat.card_congr (signsEquiv s hs), Nat.card_eq_fintype_card, Fintype.card_fun]
  simp [hs]

end OMA.A396493

namespace OMA.A396493

def familySat {V : Type*} (s : Finset (ClauseOn V)) : Prop :=
  ∃ σ : V → Bool, ∀ c ∈ s, ∃ l ∈ (c : Multiset (V × Bool)), σ l.1 = l.2

def familyPair {V : Type*} (s : Finset (ClauseOn V)) : Prop :=
  ∃ x : V, Sym.replicate 3 (x, false) ∈ s ∧ Sym.replicate 3 (x, true) ∈ s

abbrev TripleFiber {V : Type*} [DecidableEq V] (v : Finset V) :=
  {s : Finset (ClauseOn V) // s.card = 3 ∧ ¬ familySat s ∧ ¬ familyPair s ∧
    s.biUnion clauseSupport = v}

abbrev FullTriple (n : ℕ) := TripleFiber (Finset.univ : Finset (Fin n))

private instance {V : Type*} [Fintype V] [DecidableEq V] (s : Finset (ClauseOn V)) :
    Decidable (familySat s) := by unfold familySat; infer_instance

private instance {V : Type*} [Fintype V] [DecidableEq V] (s : Finset (ClauseOn V)) :
    Decidable (familyPair s) := by unfold familyPair; infer_instance

private def triplesToCheck : Finset (Finset (Clause 2)) :=
  ((Finset.univ : Finset (Clause 2)).powersetCard 3).filter fun s =>
    ¬ familySat s ∧ ¬ familyPair s ∧ s.biUnion clauseSupport = Finset.univ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem triplesToCheck_card : triplesToCheck.card = 24 := by decide +kernel

theorem full_two_triple_card : Nat.card (FullTriple 2) = 24 := by
  let : Fintype (FullTriple 2) := Fintype.ofFinite _
  rw [← triplesToCheck_card, Nat.card_eq_fintype_card]
  apply Fintype.card_of_subtype
  intro s
  simp only [triplesToCheck, Finset.mem_filter, Finset.mem_powersetCard_univ]

end OMA.A396493

namespace OMA.A396493

private def imageClause {V W : Type*} (g : V → W) (c : ClauseOn V) : ClauseOn W :=
  c.map fun l => (g l.1, l.2)

private def embeddingClause {V W : Type*} (g : V ↪ W) : ClauseOn V ↪ ClauseOn W :=
  ⟨imageClause g, Sym.map_injective (fun _ _ h =>
    Prod.ext (g.injective (congrArg Prod.fst h)) (congrArg (fun l : W × Bool => l.2) h)) 3⟩

private def imageCore {V W : Type*} (g : V ↪ W) (s : Finset (ClauseOn V)) : Finset (ClauseOn W) :=
  s.map (embeddingClause g)

private theorem mem_imageCore {V W : Type*} (g : V ↪ W) (s : Finset (ClauseOn V)) (c : ClauseOn W) :
    c ∈ imageCore g s ↔ ∃ b ∈ s, imageClause g b = c := Finset.mem_map

private theorem imageCore_vars {V W : Type*} [DecidableEq V] [DecidableEq W]
    (g : V ↪ W) (s : Finset (ClauseOn V)) :
    (imageCore g s).biUnion clauseSupport = (s.biUnion clauseSupport).image g := by
  ext w
  simp only [Finset.mem_biUnion, Finset.mem_image, mem_clauseSupport, mem_imageCore]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, l, hl, he⟩
    change l ∈ c.map (fun l => (g l.1, l.2)) at hl
    obtain ⟨l', hl', rfl⟩ := Sym.mem_map.mp hl
    exact ⟨l'.1, ⟨c, hc, l', hl', rfl⟩, he⟩
  · rintro ⟨_, ⟨c, hc, l, hl, rfl⟩, rfl⟩
    exact ⟨imageClause g c, ⟨c, hc, rfl⟩, (g l.1, l.2), Sym.mem_map.mpr ⟨l, hl, rfl⟩, rfl⟩

private theorem imageCore_sat_iff {V W : Type*} (g : V ↪ W) (s : Finset (ClauseOn V)) :
    familySat (imageCore g s) ↔ familySat s := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ ∘ g, ?_⟩
    intro c hc
    obtain ⟨l, hl, hs⟩ := hσ _ ((mem_imageCore g s _).mpr ⟨c, hc, rfl⟩)
    change l ∈ c.map (fun l => (g l.1, l.2)) at hl
    obtain ⟨l', hl', rfl⟩ := Sym.mem_map.mp hl
    exact ⟨l', hl', hs⟩
  · classical
    rintro ⟨σ, hσ⟩
    let τ (x : W) := if hx : ∃ y : V, g y = x then σ (Classical.choose hx) else false
    have hτ (y : V) : τ (g y) = σ y := by
      have he : ∃ x, g x = g y := ⟨y, rfl⟩
      change (if h : ∃ x, g x = g y then σ (Classical.choose h) else false) = σ y
      rw [dif_pos he, g.injective (Classical.choose_spec he)]
    refine ⟨τ, ?_⟩
    intro c hc
    obtain ⟨c', hc', rfl⟩ := (mem_imageCore g s c).mp hc
    obtain ⟨l, hl, hs⟩ := hσ c' hc'
    exact ⟨(g l.1, l.2), Sym.mem_map.mpr ⟨l, hl, rfl⟩, (hτ _).trans hs⟩

private theorem imageClause_unit {V W : Type*} (g : V ↪ W) (x : V) (b : Bool) :
    imageClause g (Sym.replicate 3 (x, b)) = Sym.replicate 3 (g x, b) := by
  apply Sym.eq_replicate.mpr
  intro l hl
  change l ∈ (Sym.replicate 3 (x, b)).map (fun l => (g l.1, l.2)) at hl
  obtain ⟨l', hl', rfl⟩ := Sym.mem_map.mp hl
  rw [(Sym.mem_replicate.mp hl').2]

private theorem imageCore_pair_iff {V W : Type*} (g : V ↪ W) (s : Finset (ClauseOn V)) :
    familyPair (imageCore g s) ↔ familyPair s := by
  constructor
  · rintro ⟨x, hfalse, htrue⟩
    obtain ⟨c, hc, hmap⟩ := (mem_imageCore g s _).mp hfalse
    have hl : (x, false) ∈ imageClause g c := by rw [hmap]; simp
    change (x, false) ∈ c.map (fun l => (g l.1, l.2)) at hl
    obtain ⟨l, _, hxl⟩ := Sym.mem_map.mp hl
    have hx : g l.1 = x := congrArg Prod.fst hxl
    subst x
    refine ⟨l.1, ?_, ?_⟩
    · exact (embeddingClause g).injective (hmap.trans (imageClause_unit g _ false).symm) ▸ hc
    · obtain ⟨d, hd, hdmap⟩ := (mem_imageCore g s _).mp htrue
      exact (embeddingClause g).injective (hdmap.trans (imageClause_unit g _ true).symm) ▸ hd
  · rintro ⟨x, hfalse, htrue⟩
    exact ⟨g x, (mem_imageCore g s _).mpr ⟨_, hfalse, imageClause_unit _ _ _⟩,
      (mem_imageCore g s _).mpr ⟨_, htrue, imageClause_unit _ _ _⟩⟩

noncomputable def tripleFiberEquiv {n : ℕ} (U : Finset (Fin n)) (hU : U.card = 2) :
    FullTriple 2 ≃ TripleFiber U := by
  classical
  let e := (U.orderIsoOfFin hU).toEquiv
  let g : Fin 2 ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hval (x : Fin 2) : g x = (e x).val := rfl
  have himage : (Finset.univ : Finset (Fin 2)).image g = U := by
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, _, rfl⟩
      exact (e j).property
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, by rw [hval, e.apply_symm_apply]⟩
  let forward (p : FullTriple 2) : TripleFiber U := ⟨imageCore g p.val,
    (Finset.card_map _).trans p.property.1,
    fun h => p.property.2.1 ((imageCore_sat_iff g p.val).mp h),
    fun h => p.property.2.2.1 ((imageCore_pair_iff g p.val).mp h),
    by rw [imageCore_vars, p.property.2.2.2, himage]⟩
  apply Equiv.ofBijective forward
  constructor
  · intro p q hpq
    apply Subtype.ext
    exact Finset.map_injective _ (congrArg Subtype.val hpq)
  · intro q
    let inv (x : Fin n) : Fin 2 := if h : x ∈ U then e.symm ⟨x, h⟩ else 0
    have hinv (x : Fin n) (hx : x ∈ U) : g (inv x) = x := by
      rw [hval]
      change (e (if h : x ∈ U then e.symm ⟨x, h⟩ else 0)).val = x
      rw [dif_pos hx, e.apply_symm_apply]
    have hfix (c) (hc : c ∈ q.val) : imageClause g (imageClause inv c) = c := by
      unfold imageClause
      rw [Sym.map_map]
      calc
        _ = Sym.map id c := by
          apply Sym.map_congr
          intro l hl
          have hx : l.1 ∈ U := q.property.2.2.2 ▸ Finset.mem_biUnion.mpr
            ⟨c, hc, mem_clauseSupport.mpr ⟨l, hl, rfl⟩⟩
          exact Prod.ext (hinv l.1 hx) rfl
        _ = c := Sym.map_id c
    let small := q.val.image (imageClause inv)
    have hsmall : imageCore g small = q.val := by
      ext c
      rw [mem_imageCore]
      constructor
      · rintro ⟨d, hd, rfl⟩
        obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
        rw [hfix _ hd']
        exact hd'
      · intro hc
        exact ⟨imageClause inv c, Finset.mem_image.mpr ⟨c, hc, rfl⟩, hfix c hc⟩
    have hcard : small.card = 3 := by
      calc
        small.card = (imageCore g small).card := (Finset.card_map _).symm
        _ = 3 := by rw [hsmall]; exact q.property.1
    have hsat : ¬ familySat small := by
      intro h
      exact q.property.2.1 (hsmall ▸ (imageCore_sat_iff g small).mpr h)
    have hpair : ¬ familyPair small := by
      intro h
      exact q.property.2.2.1 (hsmall ▸ (imageCore_pair_iff g small).mpr h)
    have hfull : small.biUnion clauseSupport = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro j
      have hg : g j ∈ (small.biUnion clauseSupport).image g := by
        rw [← imageCore_vars, hsmall, q.property.2.2.2]
        exact (e j).property
      obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp hg
      exact g.injective hij ▸ hi
    exact ⟨⟨small, hcard, hsat, hpair, hfull⟩, Subtype.ext hsmall⟩

theorem tripleFiber_card {n : ℕ} (U : Finset (Fin n)) (hU : U.card = 2) :
    Nat.card (TripleFiber U) = 24 :=
  (Nat.card_congr (tripleFiberEquiv U hU).symm).trans full_two_triple_card

end OMA.A396493

namespace OMA.A396493

def HasOppositeUnits {n : ℕ} (f : Formula n) : Prop :=
  ∃ x, unitClause x false ∈ f ∧ unitClause x true ∈ f

abbrev FullUnitPair (n : ℕ) :=
  {f : Formula n // formulaSupport f = Finset.univ ∧ HasOppositeUnits f}

theorem hasOppositeUnits_unsat {n : ℕ} {f : Formula n} (h : HasOppositeUnits f) :
    ¬ OMA.S_oeis_a396493.Satisfiable f := by
  obtain ⟨x, h0, h1⟩ := h
  rintro ⟨σ, hσ⟩
  have hv (b : Bool) (hb : unitClause x b ∈ f) : σ x = b := by
    obtain ⟨a, ha, hval⟩ := hσ _ hb
    change a ∈ Sym.replicate 3 (x, b) at ha
    obtain ⟨_, rfl⟩ := Sym.mem_replicate.mp ha
    exact hval
  exact Bool.false_ne_true ((hv false h0).symm.trans (hv true h1))

end OMA.A396493

namespace OMA.A396493

open Finset

abbrev PairRest (n : ℕ) := Sym (Clause n) 2

def restSupport {n : ℕ} (r : PairRest n) : Finset (Fin n) :=
  (r : Multiset (Clause n)).toFinset.biUnion clauseSupport

theorem mem_restSupport {n : ℕ} {r : PairRest n} {v : Fin n} :
    v ∈ restSupport r ↔ ∃ c ∈ r, v ∈ clauseSupport c := by
  simp [restSupport, mem_biUnion]

abbrev CoveredRest {n : ℕ} (x : Fin n) :=
  {r : PairRest n // univ.erase x ⊆ restSupport r}

def addPair {n : ℕ} (x : Fin n) (r : PairRest n) : Formula n :=
  unitClause x false ::ₛ unitClause x true ::ₛ r

private lemma addPair_support {n : ℕ} (x : Fin n) (r : PairRest n) :
    formulaSupport (addPair x r) = insert x (restSupport r) := by
  classical
  simp [formulaSupport, addPair, restSupport, Sym.coe_cons, Multiset.toFinset_cons, biUnion_insert]

private lemma addPair_full_iff {n : ℕ} {x : Fin n} {r : PairRest n} :
    formulaSupport (addPair x r) = univ ↔ univ.erase x ⊆ restSupport r := by
  rw [addPair_support]
  constructor
  · intro h y hy
    have hm : y ∈ insert x (restSupport r) := by rw [h]; exact mem_univ _
    exact (mem_insert.mp hm).resolve_left (ne_of_mem_erase hy)
  · intro h
    apply eq_univ_of_forall
    intro y
    by_cases hxy : y = x
    · simp [hxy]
    · exact mem_insert_of_mem (h (mem_erase.mpr ⟨hxy, mem_univ y⟩))

private def buildPair {n : ℕ} : (Σ x : Fin n, CoveredRest x) → FullUnitPair n
  | ⟨x, r⟩ =>
      ⟨addPair x r.val, addPair_full_iff.mpr r.property,
        x, by simp [addPair], by simp [addPair]⟩

private theorem buildPair_surjective (n : ℕ) :
    Function.Surjective (buildPair : (Σ x : Fin n, CoveredRest x) → FullUnitPair n) := by
  intro f
  obtain ⟨x, hf, ht⟩ := f.property.2
  obtain ⟨d, hd⟩ := Sym.exists_cons_of_mem hf
  have ht' : unitClause x true ∈ d := by
    rw [hd, Sym.mem_cons] at ht
    exact ht.resolve_left (opposite_units_ne x).symm
  obtain ⟨r, hr⟩ := Sym.exists_cons_of_mem ht'
  have he : f.val = addPair x r := by rw [hd, hr]; rfl
  have hfull : formulaSupport (addPair x r) = univ := he ▸ f.property.1
  exact ⟨⟨x, r, addPair_full_iff.mp hfull⟩, Subtype.ext he.symm⟩

private lemma unitClause_ne_of_var_ne {n : ℕ} {x y : Fin n} (h : x ≠ y) (b c : Bool) :
    unitClause x b ≠ unitClause y c := by
  intro he
  have hv := congrArg clauseSupport he
  simp at hv
  exact h hv

private lemma unit_mem_rest_of_ne {n : ℕ} {x y : Fin n} (h : x ≠ y)
    {r : PairRest n} (b : Bool) (hm : unitClause x b ∈ addPair y r) :
    unitClause x b ∈ r := by
  simpa only [addPair, Sym.mem_cons, unitClause_ne_of_var_ne h, false_or] using hm

private lemma restSupport_of_units {n : ℕ} {x : Fin n} {r : PairRest n}
    (h0 : unitClause x false ∈ r) (h1 : unitClause x true ∈ r) :
    restSupport r = {x} := by
  classical
  obtain ⟨r', hr⟩ := Sym.exists_cons_of_mem h0
  have hm : unitClause x true ∈ r' := by
    rw [hr, Sym.mem_cons] at h1
    exact h1.resolve_left (opposite_units_ne x).symm
  obtain ⟨r'', he⟩ := Sym.exists_cons_of_mem hm
  rw [show r'' = 0 from Subsingleton.elim _ _] at he
  rw [hr, he]
  simp [restSupport, Sym.coe_cons, Multiset.toFinset_cons, biUnion_insert]

private theorem buildPair_injective {n : ℕ} (hn : 2 < n) :
    Function.Injective (buildPair : (Σ x : Fin n, CoveredRest x) → FullUnitPair n) := by
  rintro ⟨x, r⟩ ⟨y, s⟩ h
  have he : addPair x r.val = addPair y s.val := congrArg Subtype.val h
  have hxy : x = y := by
    by_contra hnxy
    have hv (b : Bool) : unitClause x b ∈ s.val := by
      apply unit_mem_rest_of_ne hnxy b
      rw [← he]
      cases b <;> simp [addPair]
    have hs := restSupport_of_units (hv false) (hv true)
    have hc : formulaSupport (addPair y s.val) = univ := addPair_full_iff.mpr s.property
    rw [addPair_support, hs] at hc
    have hsupp := congrArg Finset.card hc
    have hyx : y ≠ x := fun h => hnxy h.symm
    simp [hyx] at hsupp
    omega
  subst y
  have hrs : r.val = s.val := by
    simpa only [addPair, Sym.cons_inj_right] using he
  obtain rfl := Subtype.ext hrs
  rfl

noncomputable def fullUnitPairEquiv {n : ℕ} (hn : 2 < n) :
    (Σ x : Fin n, CoveredRest x) ≃ FullUnitPair n :=
  Equiv.ofBijective buildPair ⟨buildPair_injective hn, buildPair_surjective n⟩

end OMA.A396493

namespace OMA.A396493

open Finset

private noncomputable def restrictedSymEquiv {α : Type*} (P : α → Prop) (k : ℕ) :
    Sym {a : α // P a} k ≃ {r : Sym α k // ∀ a ∈ r, P a} := by
  let f (r : Sym {a : α // P a} k) : {r : Sym α k // ∀ a ∈ r, P a} :=
    ⟨r.map Subtype.val, fun _ h => by obtain ⟨a, _, rfl⟩ := Sym.mem_map.mp h; exact a.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro r s h
    apply Sym.map_injective Subtype.val_injective k
    exact congrArg Subtype.val h
  · intro r
    let emb (a : {a // a ∈ r.val}) : {a : α // P a} := ⟨a.val, r.property _ a.property⟩
    refine ⟨r.val.attach.map emb, Subtype.ext ?_⟩
    change (r.val.attach.map emb).map Subtype.val = r.val
    rw [Sym.map_map]
    exact Sym.attach_map_coe r.val

private def literalEquiv {n : ℕ} (t : Finset (Fin n)) :
    {a : Fin n × Bool // a.1 ∉ t} ≃ (↥(tᶜ) × Bool) where
  toFun a := (⟨a.val.1, mem_compl.mpr a.property⟩, a.val.2)
  invFun a := ⟨(a.1.val, a.2), mem_compl.mp a.1.property⟩
  left_inv a := by cases a; rfl
  right_inv a := by cases a; rfl

private theorem literalAllowed_card {n : ℕ} (t : Finset (Fin n)) :
    Nat.card {a : Fin n × Bool // a.1 ∉ t} = 2 * (n - t.card) := by
  rw [Nat.card_congr (literalEquiv t), Nat.card_prod]
  simp [Nat.card_eq_fintype_card, Nat.mul_comm]

private def ClauseAllowed {n : ℕ} (t : Finset (Fin n)) (c : Clause n) : Prop :=
  ∀ l ∈ c, l.1 ∉ t

private theorem clauseAllowed_card {n : ℕ} (t : Finset (Fin n)) :
    Nat.card {c : Clause n // ClauseAllowed t c} = (2*(n-t.card)+2).choose 3 := by
  change Nat.card {c : Sym (Fin n × Bool) 3 // ∀ l ∈ c, l.1 ∉ t} = _
  rw [← Nat.card_congr (restrictedSymEquiv (fun l : Fin n × Bool => l.1 ∉ t) 3),
    Sym.natCard_sym_eq_choose, literalAllowed_card]
  rfl

private def missing {n : ℕ} (i : Fin n) : Finset (PairRest n) :=
  univ.filter (fun r => i ∉ restSupport r)

private theorem mem_inter_missing {n : ℕ} {t : Finset (Fin n)} {r : PairRest n} :
    r ∈ t.inf missing ↔ ∀ c ∈ r, ClauseAllowed t c := by
  simp only [Finset.mem_inf, missing, mem_filter, mem_univ, true_and, ClauseAllowed]
  constructor
  · intro h c hc l hl ht
    exact h l.1 ht (mem_restSupport.mpr ⟨c, hc, mem_clauseSupport.mpr ⟨l, hl, rfl⟩⟩)
  · intro h i hi hr
    obtain ⟨c, hc, hc'⟩ := mem_restSupport.mp hr
    obtain ⟨l, hl, rfl⟩ := mem_clauseSupport.mp hc'
    exact h c hc l hl hi

private def avoidingCount (n j : ℕ) : ℕ := ((2*(n-j)+2).choose 3+1).choose 2

private theorem inter_missing_card {n : ℕ} (t : Finset (Fin n)) :
    (t.inf missing).card = avoidingCount n t.card := by
  calc
    (t.inf missing).card = Nat.card ↥(t.inf missing) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = Nat.card {r : PairRest n // ∀ c ∈ r, ClauseAllowed t c} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ => mem_inter_missing)
    _ = Nat.card (Sym {c : Clause n // ClauseAllowed t c} 2) :=
      Nat.card_congr (restrictedSymEquiv (ClauseAllowed t) 2).symm
    _ = avoidingCount n t.card := by
      rw [Sym.natCard_sym_eq_choose, clauseAllowed_card]
      rfl

/-- Number of pairs of clauses containing all variables except the fixed unit-pair variable. -/
private def coveredCount (n : ℕ) : ℤ :=
    ∑ j ∈ range n, ((n-1).choose j : ℤ) * ((-1 : ℤ)^j * (avoidingCount n j : ℤ))

private theorem coveredRest_card {n : ℕ} (x : Fin n) :
    (Nat.card (CoveredRest x) : ℤ) = coveredCount n := by
  classical
  let s := (univ : Finset (Fin n)).erase x
  have hsc : s.card = n-1 := by simp [s]
  have hsn : s.card + 1 = n := by have := x.isLt; omega
  let good := s.inf (fun i => (missing i)ᶜ)
  have hc : Nat.card (CoveredRest x) = good.card := by
    rw [← Fintype.card_coe good, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro r
    change (∀ i ∈ s, i ∈ restSupport r) ↔ r ∈ good
    simp [good, Finset.mem_inf, missing]
  calc
    (Nat.card (CoveredRest x) : ℤ) = (good.card : ℤ) := by rw [hc]
    _ = ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card * ((t.inf missing).card : ℤ) :=
      Finset.inclusion_exclusion_card_inf_compl s missing
    _ = coveredCount n := by
      simp_rw [inter_missing_card]
      unfold coveredCount
      rw [Finset.sum_powerset, hsn]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_powersetCard j s
        (fun k : ℕ => (-1 : ℤ)^k * (avoidingCount n k : ℤ)), hsc, nsmul_eq_mul]

private theorem fullUnitPair_card_of_covered {n m : ℕ} (hn : 2 < n)
    (hm : coveredCount n = (m : ℤ)) : Nat.card (FullUnitPair n) = n*m := by
  classical
  rw [← Nat.card_congr (fullUnitPairEquiv hn), Nat.card_sigma]
  have hx (x : Fin n) : Nat.card (CoveredRest x) = m := by
    have h := (coveredRest_card x).trans hm
    exact_mod_cast h
  simp_rw [hx]
  simp

theorem fullUnitPair_card_five : Nat.card (FullUnitPair 5) = 20080 :=
  fullUnitPair_card_of_covered (n := 5) (m := 4016) (by decide) (by decide +kernel)

theorem fullUnitPair_card_six : Nat.card (FullUnitPair 6) = 15360 :=
  fullUnitPair_card_of_covered (n := 6) (m := 2560) (by decide) (by decide +kernel)

theorem fullUnitPair_card_seven : Nat.card (FullUnitPair 7) = 4480 :=
  fullUnitPair_card_of_covered (n := 7) (m := 640) (by decide) (by decide +kernel)

end OMA.A396493

namespace OMA.A396493

open OMA.S_oeis_a396493

abbrev FullNoPair (n : ℕ) :=
  {f : Formula n // ¬ Satisfiable f ∧ formulaSupport f = Finset.univ ∧ ¬ HasOppositeUnits f}

private noncomputable def splitPairs (n : ℕ) : FullUnsat n ≃ FullUnitPair n ⊕ FullNoPair n where
  toFun f := by
    classical
    exact if h : HasOppositeUnits f.val then .inl ⟨f.val, f.property.2, h⟩
      else .inr ⟨f.val, f.property.1, f.property.2, h⟩
  invFun := fun p => match p with
    | .inl f => ⟨f.val, hasOppositeUnits_unsat f.property.2, f.property.1⟩
    | .inr f => ⟨f.val, f.property.1, f.property.2.1⟩
  left_inv f := by
    classical
    by_cases h : HasOppositeUnits f.val <;> simp [h]
  right_inv p := by
    classical
    cases p with
    | inl f => simp [f.property.2]
    | inr f => simp [f.property.2.2]

theorem full_unsat_card_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    Nat.card (FullUnsat n) = Nat.card (FullUnitPair n) := by
  let : IsEmpty (FullNoPair n) := ⟨fun f =>
    f.property.2.2 (full_unsat_has_pair_of_six_le hn ⟨f.val, f.property.1, f.property.2.1⟩)⟩
  rw [Nat.card_congr (splitPairs n), Nat.card_sum]
  simp

private abbrev TwoSupports := {U : Finset (Fin 5) // U.card = 2}

private def complement (u : TwoSupports) : Finset (Fin 5) := Finset.univ \ u.val

private theorem complement_card (u : TwoSupports) : (complement u).card = 3 := by
  rw [complement, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, u.property]

private abbrev ExceptionalCode :=
  Σ u : TwoSupports, TripleFiber u.val × SignedClause (complement u)

private theorem outer_ne_unit {u : TwoSupports} (a : SignedClause (complement u))
    (x : Fin 5) (b : Bool) : unitClause x b ≠ a.val := by
  intro h
  have hc := congrArg (fun c : Clause 5 => (clauseSupport c).card) h
  rw [unit_support, a.property, complement_card] at hc
  simp at hc

private def buildExceptional : ExceptionalCode → FullNoPair 5
  | ⟨u, s, a⟩ => ⟨appendCore s.val s.property.1 a.val, by
      rintro ⟨σ, hσ⟩
      apply s.property.2.1
      exact ⟨σ, fun c hc => hσ c ((mem_appendCore _ _ _ _).mpr (Or.inr hc))⟩,
    by
      rw [appendCore_support, a.property, s.property.2.2.2, complement,
        Finset.sdiff_union_of_subset (Finset.subset_univ _)], by
      rintro ⟨x, h0, h1⟩
      apply s.property.2.2.1
      exact ⟨x, ((mem_appendCore _ _ _ _).mp h0).resolve_left (outer_ne_unit a x false),
        ((mem_appendCore _ _ _ _).mp h1).resolve_left (outer_ne_unit a x true)⟩⟩

private theorem buildExceptional_injective : Function.Injective buildExceptional := by
  rintro ⟨u, s, a⟩ ⟨v, t, b⟩ h
  have hf : appendCore s.val s.property.1 a.val = appendCore t.val t.property.1 b.val :=
    congrArg Subtype.val h
  have hamem : a.val ∈ appendCore t.val t.property.1 b.val := by
    rw [← hf]
    exact (mem_appendCore _ _ _ _).mpr (Or.inl rfl)
  have ha : a.val = b.val := by
    apply ((mem_appendCore _ _ _ _).mp hamem).resolve_right
    intro ht
    have hsub : clauseSupport a.val ⊆ v.val := by
      rw [← t.property.2.2.2]
      exact Finset.subset_biUnion_of_mem clauseSupport ht
    have hc := Finset.card_le_card hsub
    rw [a.property, complement_card, v.property] at hc
    omega
  have hs : s.val = t.val := by
    apply Finset.val_injective
    have he := congrArg (fun f : Formula 5 => (f : Multiset (Clause 5))) hf
    change a.val ::ₘ s.val.val = b.val ::ₘ t.val.val at he
    rw [ha] at he
    exact (Multiset.cons_inj_right b.val).mp he
  have hUV : u = v := Subtype.ext (s.property.2.2.2.symm.trans
    ((congrArg (fun c => c.biUnion clauseSupport) hs).trans t.property.2.2.2))
  subst v
  have hS : s = t := Subtype.ext hs
  subst t
  have hA : a = b := Subtype.ext ha
  subst b
  rfl

private theorem buildExceptional_surjective : Function.Surjective buildExceptional := by
  intro f
  obtain ⟨s, hs, a, hf, hbad, hvars, hac⟩ :=
    full_five_without_pair_shape ⟨f.val, f.property.1, f.property.2.1⟩ f.property.2.2
  have hn : ¬ familyPair s := by
    rintro ⟨x, h0, h1⟩
    apply f.property.2.2
    rw [hf]
    exact ⟨x, (mem_appendCore _ _ _ _).mpr (Or.inr h0),
      (mem_appendCore _ _ _ _).mpr (Or.inr h1)⟩
  exact ⟨⟨⟨s.biUnion clauseSupport, hvars⟩, ⟨s, hs, hbad, hn, rfl⟩, ⟨a, hac⟩⟩,
    Subtype.ext hf.symm⟩

private theorem twoSupports_card : Nat.card TwoSupports = 10 := by
  have e : TwoSupports ≃ ↥((Finset.univ : Finset (Fin 5)).powersetCard 2) :=
    Equiv.subtypeEquivRight (fun _ => Finset.mem_powersetCard_univ.symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard]
  simp
  decide

theorem full_no_pair_five_card : Nat.card (FullNoPair 5) = 1920 := by
  classical
  let : Fintype TwoSupports := Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.ofBijective buildExceptional
    ⟨buildExceptional_injective, buildExceptional_surjective⟩), Nat.card_sigma]
  have hpiece (u : TwoSupports) : Nat.card (TripleFiber u.val × SignedClause (complement u)) = 192 := by
    rw [Nat.card_prod, tripleFiber_card _ u.property, signedClause_card _ (complement_card u)]
  simp_rw [hpiece]
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card, twoSupports_card]
  decide

theorem full_unsat_five_card_split : Nat.card (FullUnsat 5) = Nat.card (FullUnitPair 5) + 1920 := by
  rw [Nat.card_congr (splitPairs 5), Nat.card_sum, full_no_pair_five_card]

end OMA.A396493

theorem OMA.solution : type_of% @OMA.S_oeis_a396493.main := by
  apply OMA.A396493.exact_from_five_and_high
  · exact OMA.A396493.finite_unsat_card_le_four
  · rw [OMA.A396493.full_unsat_five_card_split, OMA.A396493.fullUnitPair_card_five]
  · rw [OMA.A396493.full_unsat_card_of_six_le (by decide : 6 ≤ 6), OMA.A396493.fullUnitPair_card_six]
  · rw [OMA.A396493.full_unsat_card_of_six_le (by decide : 6 ≤ 7), OMA.A396493.fullUnitPair_card_seven]
