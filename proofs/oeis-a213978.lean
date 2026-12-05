import OMAStatements.S_oeis_a213978
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Exponential growth of solid tableaux of shape [[n,n,n],[n]]

Reading labels in increasing order identifies the original tableaux with
balanced four-letter words satisfying the shape-specific prefix inequalities.
The upper bound is 4^(4n). For the lower bound, prepend a buffer with letter
counts (3b,2b,b,0), append arbitrary balanced blocks with b of each letter,
and complete the counts to n in row order. Every prefix remains ordered.
This injects t-tuples of balanced blocks whenever (t+3)b is at most n.

Choosing 2b positions and then b positions in each half supplies at least
choose(4b,2b)*choose(2b,b)^2 balanced blocks. Central-binomial maximality
therefore gives at least 256^b/(4b+1)^4 such blocks. First take n to infinity
for a fixed b, then let b increase. The nth-root limit is 256.
-/

section

open Finset

namespace OEISA213978Proof

abbrev Word (n : ℕ) := Fin (4 * n) → Fin 4

def prefixCount {n : ℕ} (w : Word n) (r : Fin 4) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun j => j.val < t ∧ w j = r).card

def Balanced {n : ℕ} (w : Word n) : Prop :=
  ∀ r, prefixCount w r (4 * n) = n

def ShapeBallot {n : ℕ} (w : Word n) : Prop :=
  ∀ t, prefixCount w 1 t ≤ prefixCount w 0 t ∧
    prefixCount w 2 t ≤ prefixCount w 1 t ∧
    prefixCount w 3 t ≤ prefixCount w 0 t

def Good {n : ℕ} (w : Word n) : Prop := Balanced w ∧ ShapeBallot w

noncomputable def balancedWords (n : ℕ) : Finset (Word n) := by
  classical
  exact Finset.univ.filter Balanced

noncomputable def goodWords (n : ℕ) : Finset (Word n) := by
  classical
  exact Finset.univ.filter Good

lemma mem_balancedWords {n : ℕ} {w : Word n} : w ∈ balancedWords n ↔ Balanced w := by
  classical
  simp [balancedWords]

lemma mem_goodWords {n : ℕ} {w : Word n} : w ∈ goodWords n ↔ Good w := by
  classical
  simp [goodWords]

lemma prefixCount_zero {n : ℕ} (w : Word n) (r : Fin 4) : prefixCount w r 0 = 0 := by
  simp [prefixCount]

lemma prefixCount_mono {n : ℕ} (w : Word n) (r : Fin 4) {s t : ℕ} (h : s ≤ t) :
    prefixCount w r s ≤ prefixCount w r t := by
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨lt_of_lt_of_le hj.1 h, hj.2⟩

lemma prefixCount_total {n : ℕ} (w : Word n) (r : Fin 4) :
    prefixCount w r (4 * n) = (Finset.univ.filter fun j => w j = r).card := by
  simp [prefixCount]

lemma prefixCount_le_total {n : ℕ} (w : Word n) (r : Fin 4) (t : ℕ) :
    prefixCount w r t ≤ prefixCount w r (4 * n) := by
  rw [prefixCount_total]
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.2

lemma shapeBallot_of_ordered {n : ℕ} {w : Word n}
    (h : ∀ t (r s : Fin 4), r ≤ s → prefixCount w s t ≤ prefixCount w r t) :
    ShapeBallot w := by
  intro t
  exact ⟨h t 0 1 (by decide), h t 1 2 (by decide), h t 0 3 (by decide)⟩

end OEISA213978Proof

end

section

namespace OEISA213978Proof

abbrev Cell (n : ℕ) := {x : ℕ × ℕ × ℕ // x ∈ OMA.S_oeis_a213978.cells n}

lemma mem_cells_iff {n x y z : ℕ} :
    (x, y, z) ∈ OMA.S_oeis_a213978.cells n ↔
      (x < 3 ∧ y < n ∧ z = 0) ∨ (x = 0 ∧ y < n ∧ z = 1) := by
  simp [OMA.S_oeis_a213978.cells, and_assoc, and_left_comm, and_comm, eq_comm]

def cellMap (n : ℕ) (r : Fin 4) (c : Fin n) : Cell n :=
  ⟨(if r.val < 3 then r.val else 0, c.val, if r.val < 3 then 0 else 1), by
    rw [mem_cells_iff]
    split_ifs with h
    · exact Or.inl ⟨h, c.isLt, rfl⟩
    · exact Or.inr ⟨rfl, c.isLt, rfl⟩⟩

def cellInverse (n : ℕ) (x : Cell n) : Fin 4 × Fin n :=
  (⟨if x.val.2.2 = 0 then x.val.1 else 3, by
      rcases x with ⟨⟨r, c, z⟩, hx⟩
      have h := mem_cells_iff.mp hx
      dsimp
      split_ifs with hz <;> rcases h with h | h <;> omega⟩,
   ⟨x.val.2.1, by
      have h := mem_cells_iff.mp x.property
      rcases h with h | h <;> exact h.2.1⟩)

def cellEquiv (n : ℕ) : (Fin 4 × Fin n) ≃ Cell n where
  toFun rc := cellMap n rc.1 rc.2
  invFun := cellInverse n
  left_inv := by
    rintro ⟨r, c⟩
    fin_cases r <;> ext <;> simp [cellInverse, cellMap]
  right_inv := by
    intro x
    apply Subtype.ext
    rcases x with ⟨⟨r, c, z⟩, hx⟩
    rcases mem_cells_iff.mp hx with h | h
    · rcases h with ⟨hr, hc, rfl⟩
      simp [cellMap, cellInverse, hr]
    · rcases h with ⟨rfl, hc, rfl⟩
      simp [cellMap, cellInverse]

def RowLe (r s : Fin 4) : Prop :=
  r = s ∨ (r.val ≤ s.val ∧ s.val < 3) ∨ (r = 0 ∧ s = 3)

lemma cellEquiv_lt_iff (n : ℕ) (r s : Fin 4) (c d : Fin n) :
    (cellEquiv n (r,c)).val < (cellEquiv n (s,d)).val ↔
      RowLe r s ∧ c ≤ d ∧ (r ≠ s ∨ c < d) := by
  fin_cases r <;> fin_cases s <;>
    simp [cellEquiv, cellMap, RowLe, Prod.lt_iff, Prod.le_def] <;> omega

lemma card_cells (n : ℕ) : Nat.card (Cell n) = 4 * n := by
  rw [← Nat.card_congr (cellEquiv n)]
  simp

end OEISA213978Proof

end

section

open Finset

namespace OEISA213978Proof

lemma prefixCount_strict {n : ℕ} (w : Word n) (r : Fin 4) {i j : ℕ}
    (hi : i < 4 * n) (hij : i < j) (hw : w ⟨i, hi⟩ = r) :
    prefixCount w r i < prefixCount w r j := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset ?_).mpr
  · refine ⟨⟨i, hi⟩, ?_, ?_⟩ <;> simp [hw, hij]
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨lt_trans hk.1 hij, hk.2⟩

lemma prefixCount_self_lt {n : ℕ} (w : Word n) (hw : Balanced w) (i : Fin (4 * n)) :
    prefixCount w (w i) i.val < n := by
  have h := prefixCount_strict w (w i) i.isLt i.isLt rfl
  simpa only [hw (w i)] using h

def rankMap {n : ℕ} (w : Word n) (hw : Balanced w) (i : Fin (4 * n)) :
    Fin 4 × Fin n := (w i, ⟨prefixCount w (w i) i.val, prefixCount_self_lt w hw i⟩)

lemma rankMap_injective {n : ℕ} (w : Word n) (hw : Balanced w) :
    Function.Injective (rankMap w hw) := by
  intro i j hij
  have hr : w i = w j := congrArg Prod.fst hij
  have hc : prefixCount w (w i) i.val = prefixCount w (w j) j.val :=
    congrArg (fun p : Fin 4 × Fin n => p.2.val) hij
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h | h | h
  · have hs := prefixCount_strict w (w i) i.isLt h rfl
    rw [hr] at hs hc
    omega
  · exact h
  · have hs := prefixCount_strict w (w j) j.isLt h rfl
    rw [hr] at hc
    omega

noncomputable def rankEquiv {n : ℕ} (w : Word n) (hw : Balanced w) :
    Fin (4 * n) ≃ Fin 4 × Fin n :=
  Equiv.ofBijective (rankMap w hw)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨rankMap_injective w hw, by simp⟩)

noncomputable def position {n : ℕ} (w : Word n) (hw : Balanced w)
    (r : Fin 4) (c : Fin n) : Fin (4 * n) := (rankEquiv w hw).symm (r, c)

lemma letter_position {n : ℕ} (w : Word n) (hw : Balanced w) (r : Fin 4) (c : Fin n) :
    w (position w hw r c) = r := by
  exact congrArg Prod.fst ((rankEquiv w hw).apply_symm_apply (r, c))

lemma prefixCount_position {n : ℕ} (w : Word n) (hw : Balanced w) (r : Fin 4) (c : Fin n) :
    prefixCount w r (position w hw r c).val = c.val := by
  have h := congrArg (fun p : Fin 4 × Fin n => p.2.val)
    ((rankEquiv w hw).apply_symm_apply (r, c))
  change prefixCount w (w (position w hw r c)) (position w hw r c).val = c.val at h
  simpa only [letter_position] using h

lemma position_lt_iff {n : ℕ} (w : Word n) (hw : Balanced w) (r : Fin 4) (c : Fin n)
    (t : ℕ) : (position w hw r c).val < t ↔ c.val < prefixCount w r t := by
  constructor
  · intro h
    have hs := prefixCount_strict w r (position w hw r c).isLt h (letter_position w hw r c)
    simpa only [prefixCount_position] using hs
  · intro h
    by_contra hn
    have hm := prefixCount_mono w r (Nat.le_of_not_gt hn)
    rw [prefixCount_position] at hm
    omega

lemma position_strictMono {n : ℕ} (w : Word n) (hw : Balanced w) (r : Fin 4) :
    StrictMono (position w hw r) := by
  intro c d hcd
  apply (position_lt_iff w hw r c _).mpr
  simpa only [prefixCount_position] using (show c.val < d.val from hcd)

lemma position_ne_of_row_ne {n : ℕ} (w : Word n) (hw : Balanced w)
    {r s : Fin 4} (hrs : r ≠ s) (c d : Fin n) : position w hw r c ≠ position w hw s d := by
  intro h
  have := congrArg w h
  simp only [letter_position] at this
  exact hrs this

lemma position_lt_of_prefix_le {n : ℕ} (w : Word n) (hw : Balanced w)
    {r s : Fin 4} (hrs : r ≠ s)
    (h : ∀ t, prefixCount w s t ≤ prefixCount w r t) (c : Fin n) :
    position w hw r c < position w hw s c := by
  by_contra hn
  have hle : position w hw s c ≤ position w hw r c := le_of_not_gt hn
  have hlt : position w hw s c < position w hw r c :=
    lt_of_le_of_ne hle (Ne.symm (position_ne_of_row_ne w hw hrs c c))
  have hc := (position_lt_iff w hw s c _).mp hlt
  have hh := h (position w hw r c).val
  rw [prefixCount_position] at hh
  omega

end OEISA213978Proof

end

section

open Finset

namespace OEISA213978Proof

noncomputable def equivWord {n : ℕ} (e : (Fin 4 × Fin n) ≃ Fin (4 * n)) : Word n :=
  fun i => (e.symm i).1

lemma mem_range_row_iff {n : ℕ} (e : (Fin 4 × Fin n) ≃ Fin (4 * n))
    (r : Fin 4) (i : Fin (4 * n)) :
    i ∈ Set.range (fun c => e (r, c)) ↔ equivWord e i = r := by
  constructor
  · rintro ⟨c, rfl⟩
    simp [equivWord]
  · intro h
    refine ⟨(e.symm i).2, ?_⟩
    have hp : (r, (e.symm i).2) = e.symm i := Prod.ext h.symm rfl
    change e (r, (e.symm i).2) = i
    rw [hp, e.apply_symm_apply]

lemma equivWord_balanced {n : ℕ} (e : (Fin 4 × Fin n) ≃ Fin (4 * n)) :
    Balanced (equivWord e) := by
  intro r
  rw [prefixCount_total]
  have he : (Finset.univ.filter fun i => equivWord e i = r) =
      Finset.univ.image (fun c : Fin n => e (r, c)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    simpa only [Set.mem_range, true_and] using (mem_range_row_iff e r i).symm
  rw [he, Finset.card_image_of_injective]
  · simp
  · intro c d h
    exact congrArg Prod.snd (e.injective h)

lemma equivWord_prefix_le {n : ℕ} (e : (Fin 4 × Fin n) ≃ Fin (4 * n))
    (r s : Fin 4) (h : ∀ c, e (r, c) ≤ e (s, c)) (t : ℕ) :
    prefixCount (equivWord e) s t ≤ prefixCount (equivWord e) r t := by
  classical
  apply Finset.card_le_card_of_injOn
    (s := Finset.univ.filter fun i : Fin (4*n) => i.val < t ∧ equivWord e i = s)
    (t := Finset.univ.filter fun i : Fin (4*n) => i.val < t ∧ equivWord e i = r)
    (fun i => e (r, (e.symm i).2))
  · intro i hi
    have hi : i.val < t ∧ equivWord e i = s := (Finset.mem_filter.mp hi).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hs : (s, (e.symm i).2) = e.symm i := Prod.ext hi.2.symm rfl
    have he : e (s, (e.symm i).2) = i := by rw [hs, e.apply_symm_apply]
    refine ⟨lt_of_le_of_lt ?_ hi.1, ?_⟩
    · simpa only [he] using (show (e (r, (e.symm i).2)).val ≤ (e (s, (e.symm i).2)).val from h _)
    · simp [equivWord]
  · intro i hi j hj he
    have hi : i.val < t ∧ equivWord e i = s := (Finset.mem_filter.mp hi).2
    have hj : j.val < t ∧ equivWord e j = s := (Finset.mem_filter.mp hj).2
    have hc := congrArg Prod.snd (e.injective he)
    apply e.symm.injective
    exact Prod.ext (hi.2.trans hj.2.symm) hc

lemma equivWord_good {n : ℕ} (e : (Fin 4 × Fin n) ≃ Fin (4 * n))
    (h01 : ∀ c, e (0, c) < e (1, c))
    (h12 : ∀ c, e (1, c) < e (2, c))
    (h03 : ∀ c, e (0, c) < e (3, c)) : Good (equivWord e) := by
  refine ⟨equivWord_balanced e, ?_⟩
  intro t
  exact ⟨equivWord_prefix_le e 0 1 (fun c => (h01 c).le) t,
    equivWord_prefix_le e 1 2 (fun c => (h12 c).le) t,
    equivWord_prefix_le e 0 3 (fun c => (h03 c).le) t⟩

lemma equivWord_injective_on_rows {n : ℕ}
    {e f : (Fin 4 × Fin n) ≃ Fin (4 * n)}
    (he : ∀ r, StrictMono (fun c => e (r, c)))
    (hf : ∀ r, StrictMono (fun c => f (r, c)))
    (h : equivWord e = equivWord f) : e = f := by
  apply Equiv.ext
  rintro ⟨r, c⟩
  have hr : Set.range (fun d => e (r, d)) = Set.range (fun d => f (r, d)) := by
    ext i
    rw [mem_range_row_iff, mem_range_row_iff, h]
  exact congrFun (((he r).range_inj (hf r)).mp hr) c

lemma equivWord_rank_symm {n : ℕ} (w : Word n) (hw : Balanced w) :
    equivWord (rankEquiv w hw).symm = w := by
  rfl

end OEISA213978Proof

end

section

open Finset

namespace OEISA213978Proof

abbrev Tableau (n : ℕ) :=
  {f : Cell n → Fin (4 * n) // Function.Bijective f ∧
    ∀ p q : Cell n, p.val < q.val → f p < f q}

abbrev GoodWord (n : ℕ) := {w : Word n // Good w}

noncomputable def tableauRows {n : ℕ} (T : Tableau n) :
    (Fin 4 × Fin n) ≃ Fin (4 * n) :=
  (cellEquiv n).trans (Equiv.ofBijective T.val T.property.1)

lemma tableauRows_apply {n : ℕ} (T : Tableau n) (r : Fin 4) (c : Fin n) :
    tableauRows T (r,c) = T.val (cellEquiv n (r,c)) := rfl

lemma tableauRows_strictMono {n : ℕ} (T : Tableau n) (r : Fin 4) :
    StrictMono (fun c => tableauRows T (r,c)) := by
  intro c d hcd
  apply T.property.2
  exact (cellEquiv_lt_iff n r r c d).mpr ⟨Or.inl rfl, hcd.le, Or.inr hcd⟩

lemma tableauRows_cross {n : ℕ} (T : Tableau n) {r s : Fin 4}
    (hrow : RowLe r s) (hrs : r ≠ s) (c : Fin n) :
    tableauRows T (r,c) < tableauRows T (s,c) := by
  apply T.property.2
  exact (cellEquiv_lt_iff n r s c c).mpr ⟨hrow, le_rfl, Or.inl hrs⟩

noncomputable def tableauWord {n : ℕ} (T : Tableau n) : Word n := equivWord (tableauRows T)

lemma tableauWord_good {n : ℕ} (T : Tableau n) : Good (tableauWord T) := by
  apply equivWord_good
  · exact tableauRows_cross T (by simp [RowLe]) (by decide)
  · exact tableauRows_cross T (by simp [RowLe]) (by decide)
  · exact tableauRows_cross T (by simp [RowLe]) (by decide)

lemma tableauWord_injective (n : ℕ) : Function.Injective (@tableauWord n) := by
  intro T U h
  have he : tableauRows T = tableauRows U :=
    equivWord_injective_on_rows (tableauRows_strictMono T) (tableauRows_strictMono U) h
  apply Subtype.ext
  funext p
  obtain ⟨⟨r,c⟩, rfl⟩ := (cellEquiv n).surjective p
  exact congrArg (fun e : (Fin 4 × Fin n) ≃ Fin (4*n) => e (r,c)) he

lemma prefixCount_le_of_RowLe {n : ℕ} {w : Word n} (hw : Good w)
    {r s : Fin 4} (hrs : RowLe r s) (t : ℕ) :
    prefixCount w s t ≤ prefixCount w r t := by
  have ht := hw.2 t
  fin_cases r <;> fin_cases s <;> simp_all [RowLe]
  omega

lemma position_lt_of_cell_lt {n : ℕ} {w : Word n} (hw : Good w)
    (r s : Fin 4) (c d : Fin n)
    (h : (cellEquiv n (r,c)).val < (cellEquiv n (s,d)).val) :
    position w hw.1 r c < position w hw.1 s d := by
  rcases (cellEquiv_lt_iff n r s c d).mp h with ⟨hrs, hcd, hne⟩
  by_cases he : r = s
  · subst s
    have hc : c < d := hne.resolve_left (by simp)
    exact position_strictMono w hw.1 r hc
  · exact lt_of_lt_of_le
      (position_lt_of_prefix_le w hw.1 he (prefixCount_le_of_RowLe hw hrs) c)
      ((position_strictMono w hw.1 s).monotone hcd)

noncomputable def wordTableau {n : ℕ} (w : GoodWord n) : Tableau n := by
  let e := (cellEquiv n).symm.trans (rankEquiv w.val w.property.1).symm
  refine ⟨e, e.bijective, ?_⟩
  intro p q hpq
  obtain ⟨⟨r,c⟩, rfl⟩ := (cellEquiv n).surjective p
  obtain ⟨⟨s,d⟩, rfl⟩ := (cellEquiv n).surjective q
  simpa [e, position] using position_lt_of_cell_lt w.property r s c d hpq

lemma tableauRows_wordTableau {n : ℕ} (w : GoodWord n) :
    tableauRows (wordTableau w) = (rankEquiv w.val w.property.1).symm := by
  apply Equiv.ext
  intro p
  simp [tableauRows, wordTableau]

lemma tableauWord_wordTableau {n : ℕ} (w : GoodWord n) :
    tableauWord (wordTableau w) = w.val := by
  unfold tableauWord
  rw [tableauRows_wordTableau]
  exact equivWord_rank_symm _ _

lemma wordTableau_injective (n : ℕ) : Function.Injective (@wordTableau n) := by
  intro w v h
  apply Subtype.ext
  have hword := congrArg tableauWord h
  simpa only [tableauWord_wordTableau] using hword

lemma goodWords_card_eq_natCard (n : ℕ) :
    (goodWords n).card = Nat.card (GoodWord n) := by
  classical
  rw [Nat.card_eq_fintype_card]
  simp [GoodWord, goodWords, Fintype.card_subtype]

lemma goodWords_card_eq_a (n : ℕ) :
    (goodWords n).card = OMA.S_oeis_a213978.a n := by
  rw [goodWords_card_eq_natCard]
  change Nat.card (GoodWord n) = Nat.card (Tableau n)
  apply Nat.le_antisymm
  · exact Nat.card_le_card_of_injective wordTableau (wordTableau_injective n)
  · exact Nat.card_le_card_of_injective
      (fun T : Tableau n => (⟨tableauWord T, tableauWord_good T⟩ : GoodWord n))
      (fun T U h => tableauWord_injective n (congrArg Subtype.val h))

lemma a_le_pow (n : ℕ) : OMA.S_oeis_a213978.a n ≤ 4 ^ (4 * n) := by
  have h := Nat.card_le_card_of_injective (@tableauWord n) (tableauWord_injective n)
  simpa [OMA.S_oeis_a213978.a, Tableau, Word, Nat.card_fun] using h

end OEISA213978Proof

end

section

namespace OEISA213978Proof

def ListOrdered (l : List (Fin 4)) : Prop :=
  ∀ q (r s : Fin 4), r ≤ s → (l.take q).count s ≤ (l.take q).count r

lemma count_take_le (l : List (Fin 4)) (r : Fin 4) (q : ℕ) :
    (l.take q).count r ≤ l.count r := by
  have h := congrArg (List.count r) (List.take_append_drop q l)
  simp only [List.count_append] at h
  omega

lemma listOrdered_append_bounded {l v : List (Fin 4)} {b : ℕ}
    (hl : ListOrdered l)
    (hgap : ∀ r s : Fin 4, r < s → l.count s + b ≤ l.count r)
    (hv : ∀ r : Fin 4, v.count r ≤ b) : ListOrdered (l ++ v) := by
  intro q r s hrs
  by_cases hq : q ≤ l.length
  · rw [List.take_append_of_le_length hq]
    exact hl q r s hrs
  · have hq' : l.length ≤ q := by omega
    rw [List.take_append, List.take_of_length_le hq']
    simp only [List.count_append]
    by_cases hrs' : r = s
    · subst s
      exact le_rfl
    · have hg := hgap r s (lt_of_le_of_ne hrs hrs')
      have hb := le_trans (count_take_le v s (q - l.length)) (hv s)
      omega

lemma listOrdered_append_replicate {l : List (Fin 4)}
    (hl : ListOrdered l) (r : Fin 4) (m : ℕ)
    (hbefore : ∀ s : Fin 4, s < r → l.count r + m ≤ l.count s) :
    ListOrdered (l ++ List.replicate m r) := by
  intro q i j hij
  by_cases hq : q ≤ l.length
  · rw [List.take_append_of_le_length hq]
    exact hl q i j hij
  · have hq' : l.length ≤ q := by omega
    have hj := hl l.length i j hij
    simp only [List.take_length] at hj
    rw [List.take_append, List.take_of_length_le hq', List.take_replicate]
    simp only [List.count_append, List.count_replicate, beq_iff_eq]
    by_cases hjr : r = j
    · subst j
      by_cases hir : r = i
      · subst i
        simp
      · have hi := hbefore i (lt_of_le_of_ne hij (Ne.symm hir))
        simp only [ite_true, hir, ite_false]
        omega
    · by_cases hir : r = i
      · subst i
        simp only [hjr, ite_false, ite_true]
        omega
      · simp only [hjr, hir, ite_false]
        exact hj

def buffer (b : ℕ) : List (Fin 4) :=
  List.replicate (3 * b) 0 ++ List.replicate (2 * b) 1 ++ List.replicate b 2

lemma buffer_count (b : ℕ) (r : Fin 4) :
    (buffer b).count r = (3 - r.val) * b := by
  fin_cases r <;> simp [buffer, List.count_replicate]

lemma buffer_ordered (b : ℕ) : ListOrdered (buffer b) := by
  intro q r s hrs
  fin_cases r <;> fin_cases s <;>
    simp [buffer, List.take_append, List.take_replicate,
      List.count_replicate] at * <;> omega

lemma buffer_gap (b : ℕ) :
    ∀ r s : Fin 4, r < s → (buffer b).count s + b ≤ (buffer b).count r := by
  intro r s hrs
  rw [buffer_count, buffer_count]
  fin_cases r <;> fin_cases s <;> simp_all <;> omega

lemma append_blocks_properties (b : ℕ) (l : List (Fin 4))
    (hl : ListOrdered l)
    (hg : ∀ r s : Fin 4, r < s → l.count s + b ≤ l.count r)
    (blocks : List (List (Fin 4)))
    (hb : ∀ v ∈ blocks, ∀ r : Fin 4, v.count r = b) :
    ListOrdered (l ++ blocks.flatten) ∧
    (∀ r s : Fin 4, r < s →
      (l ++ blocks.flatten).count s + b ≤ (l ++ blocks.flatten).count r) ∧
    ∀ r : Fin 4, (l ++ blocks.flatten).count r = l.count r + blocks.length * b := by
  induction blocks generalizing l with
  | nil =>
    simp only [List.flatten_nil, List.append_nil, List.length_nil, zero_mul, add_zero]
    exact ⟨hl, hg, fun _ => True.intro⟩
  | cons v vs ih =>
    have hv : ∀ r : Fin 4, v.count r = b := hb v (by simp)
    have ho := listOrdered_append_bounded hl hg (fun r => le_of_eq (hv r))
    have hg' : ∀ r s : Fin 4, r < s → (l ++ v).count s + b ≤ (l ++ v).count r := by
      intro r s hrs
      simp only [List.count_append, hv]
      have := hg r s hrs
      omega
    obtain ⟨h1,h2,h3⟩ := ih (l ++ v) ho hg' (by
      intro w hw r
      exact hb w (by simp [hw]) r)
    refine ⟨?_, ?_, ?_⟩
    · simpa [List.flatten_cons, List.append_assoc] using h1
    · simpa [List.flatten_cons, List.append_assoc] using h2
    · intro r
      simpa [List.flatten_cons, List.append_assoc, List.count_append, hv,
        Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h3 r

def complete (n : ℕ) (l : List (Fin 4)) : List (Fin 4) :=
  l ++ List.replicate (n - l.count 0) 0 ++ List.replicate (n - l.count 1) 1 ++
    List.replicate (n - l.count 2) 2 ++ List.replicate (n - l.count 3) 3

lemma complete_count (n : ℕ) (l : List (Fin 4))
    (h : ∀ r : Fin 4, l.count r ≤ n) (r : Fin 4) : (complete n l).count r = n := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  fin_cases r <;> simp [complete, List.count_replicate] <;> omega

lemma complete_ordered (n : ℕ) (l : List (Fin 4))
    (hl : ListOrdered l) (h : ∀ r : Fin 4, l.count r ≤ n) :
    ListOrdered (complete n l) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have hA := listOrdered_append_replicate hl 0 (n - l.count 0) (by
    intro s hs
    simp at hs)
  have hB := listOrdered_append_replicate hA 1 (n - l.count 1) (by
    intro s hs
    fin_cases s <;> simp_all [List.count_replicate])
  have hC := listOrdered_append_replicate hB 2 (n - l.count 2) (by
    intro s hs
    fin_cases s <;> simp_all [List.count_replicate])
  have hD := listOrdered_append_replicate hC 3 (n - l.count 3) (by
    intro s hs
    fin_cases s <;> simp_all [List.count_replicate])
  exact hD

lemma list_length_eq_counts (l : List (Fin 4)) :
    l.length = l.count 0 + l.count 1 + l.count 2 + l.count 3 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    fin_cases a <;> simp_all <;> omega

lemma complete_length (n : ℕ) (l : List (Fin 4))
    (h : ∀ r : Fin 4, l.count r ≤ n) : (complete n l).length = 4 * n := by
  rw [list_length_eq_counts]
  simp only [complete_count n l h]
  omega

end OEISA213978Proof

end

section

open Finset
namespace OEISA213978Proof

lemma count_take_ofFn {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Fin m → α) (r : α) (t : ℕ) :
    List.count r ((List.ofFn f).take t) =
      ∑ i : Fin m, if i.val < t ∧ f i = r then 1 else 0 := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    cases t with
    | zero => simp
    | succ t =>
      simp only [List.ofFn_succ, List.take_succ_cons, List.count_cons, Fin.sum_univ_succ,
        ih, Fin.val_zero, Fin.val_succ, Nat.succ_lt_succ_iff, Nat.zero_lt_succ, true_and]
      simp only [beq_iff_eq]
      omega

lemma prefixCount_eq_count_take {n : ℕ} (w : Word n) (r : Fin 4) (t : ℕ) :
    prefixCount w r t = List.count r ((List.ofFn w).take t) := by
  rw [count_take_ofFn]
  unfold prefixCount
  rw [Finset.card_filter]

def listToWord (n : ℕ) (l : List (Fin 4)) (hl : l.length = 4 * n) : Word n :=
  fun i => l.get (Fin.cast hl.symm i)

lemma ofFn_listToWord (n : ℕ) (l : List (Fin 4)) (hl : l.length = 4 * n) :
    List.ofFn (listToWord n l hl) = l := by
  exact (List.ofFn_congr hl l.get).symm.trans (List.ofFn_get l)

lemma listToWord_prefixCount (n : ℕ) (l : List (Fin 4)) (hl : l.length = 4 * n)
    (r : Fin 4) (t : ℕ) :
    prefixCount (listToWord n l hl) r t = List.count r (l.take t) := by
  rw [prefixCount_eq_count_take, ofFn_listToWord]

lemma flatten_injective_of_lengths {α : Type*} (b : ℕ) {as bs : List (List α)}
    (hlen : as.length = bs.length)
    (ha : ∀ l ∈ as, l.length = b) (hb : ∀ l ∈ bs, l.length = b)
    (heq : as.flatten = bs.flatten) : as = bs := by
  induction as generalizing bs with
  | nil => simpa using hlen.symm
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b' bs =>
      have hla : a.length = b := ha a (by simp)
      have hlb : b'.length = b := hb b' (by simp)
      have hfirst : a = b' := by
        have ht := congrArg (List.take b) heq
        simpa [List.flatten_cons, List.take_append, hla, hlb] using ht
      subst b'
      simp only [List.flatten_cons] at heq
      have hrest : as = bs := ih (by simpa using hlen)
        (fun l hl => ha l (by simp [hl])) (fun l hl => hb l (by simp [hl]))
        (List.append_cancel_left heq)
      simp [hrest]

lemma flatten_ofFn_injective {α : Type*} {m b : ℕ} (f g : Fin m → List α)
    (hf : ∀ i, (f i).length = b) (hg : ∀ i, (g i).length = b)
    (h : (List.ofFn f).flatten = (List.ofFn g).flatten) : f = g := by
  apply List.ofFn_injective
  apply flatten_injective_of_lengths b (by simp)
  · simpa using hf
  · simpa using hg
  · exact h

end OEISA213978Proof

end

section

namespace OEISA213978Proof

abbrev BalancedBlock (b : ℕ) := {w // w ∈ balancedWords b}

def blockBody (b t : ℕ) (f : Fin t → BalancedBlock b) : List (Fin 4) :=
  buffer b ++ (List.ofFn fun i => List.ofFn (f i).val).flatten

lemma balancedBlock_count {b : ℕ} (w : BalancedBlock b) (r : Fin 4) :
    (List.ofFn w.val).count r = b := by
  have h := mem_balancedWords.mp w.property r
  rw [prefixCount_eq_count_take] at h
  rw [List.take_of_length_le (by simp)] at h
  exact h

lemma blockBody_properties (b t : ℕ) (f : Fin t → BalancedBlock b) :
    ListOrdered (blockBody b t f) ∧
    ∀ r : Fin 4, (blockBody b t f).count r = (3 - r.val) * b + t * b := by
  obtain ⟨ho, _, hc⟩ := append_blocks_properties b (buffer b) (buffer_ordered b)
    (buffer_gap b) (List.ofFn fun i => List.ofFn (f i).val) (by
      intro v hv r
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      exact balancedBlock_count (f i) r)
  refine ⟨ho, ?_⟩
  intro r
  simpa [blockBody, buffer_count] using hc r

lemma blockBody_count_le (n b t : ℕ) (hfit : (t + 3) * b ≤ n)
    (f : Fin t → BalancedBlock b) (r : Fin 4) : (blockBody b t f).count r ≤ n := by
  rw [(blockBody_properties b t f).2]
  have hmul : (3 - r.val) * b ≤ 3 * b := Nat.mul_le_mul_right b (Nat.sub_le _ _)
  rw [Nat.add_mul] at hfit
  omega

def packedWord (n b t : ℕ) (hfit : (t + 3) * b ≤ n)
    (f : Fin t → BalancedBlock b) : Word n :=
  listToWord n (complete n (blockBody b t f))
    (complete_length n _ (blockBody_count_le n b t hfit f))

lemma packedWord_good (n b t : ℕ) (hfit : (t + 3) * b ≤ n)
    (f : Fin t → BalancedBlock b) : Good (packedWord n b t hfit f) := by
  have hc := blockBody_count_le n b t hfit f
  have ho := complete_ordered n _ (blockBody_properties b t f).1 hc
  constructor
  · intro r
    rw [packedWord, listToWord_prefixCount]
    rw [List.take_of_length_le (by rw [complete_length n _ hc])]
    exact complete_count n _ hc r
  · apply shapeBallot_of_ordered
    intro q r s hrs
    simp only [packedWord, listToWord_prefixCount]
    exact ho q r s hrs

lemma complete_injective_counts (n : ℕ) {l k : List (Fin 4)}
    (hc : ∀ r : Fin 4, l.count r = k.count r)
    (he : complete n l = complete n k) : l = k := by
  simp only [complete, hc] at he
  exact List.append_cancel_right (List.append_cancel_right
    (List.append_cancel_right (List.append_cancel_right he)))

lemma packedWord_injective (n b t : ℕ) (hfit : (t + 3) * b ≤ n) :
    Function.Injective (packedWord n b t hfit) := by
  intro f g hfg
  have hlist := congrArg List.ofFn hfg
  simp only [packedWord, ofFn_listToWord] at hlist
  have hbody := complete_injective_counts n (fun r => by
    rw [(blockBody_properties b t f).2, (blockBody_properties b t g).2]) hlist
  have hflat := List.append_cancel_left hbody
  have heq := flatten_ofFn_injective (fun i : Fin t => List.ofFn (f i).val)
    (fun i : Fin t => List.ofFn (g i).val)
    (b := 4 * b) (by intro i; simp) (by intro i; simp) hflat
  funext i
  apply Subtype.ext
  exact List.ofFn_injective (congrFun heq i)

lemma balancedWords_pow_le_goodWords (n b t : ℕ) (hfit : (t + 3) * b ≤ n) :
    (balancedWords b).card ^ t ≤ (goodWords n).card := by
  classical
  let f : (Fin t → BalancedBlock b) → {w // w ∈ goodWords n} := fun blocks =>
    ⟨packedWord n b t hfit blocks, mem_goodWords.mpr (packedWord_good n b t hfit blocks)⟩
  have hf : Function.Injective f := by
    intro u v huv
    apply packedWord_injective n b t hfit
    exact congrArg Subtype.val huv
  have h := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_fun, BalancedBlock, Fintype.card_coe] using h

lemma balancedWords_floor_le_goodWords (n b : ℕ) (hb : 0 < b) (hn : 3 * b ≤ n) :
    (balancedWords b).card ^ (n / b - 3) ≤ (goodWords n).card := by
  apply balancedWords_pow_le_goodWords
  have hdiv : 3 ≤ n / b := (Nat.le_div_iff_mul_le hb).mpr hn
  rw [Nat.sub_add_cancel hdiv]
  exact Nat.div_mul_le_self n b

end OEISA213978Proof

end

section

namespace OEISA213978Proof

lemma entropy_bound_of_choose (b m : ℕ)
    (h : (4 * b).choose (2 * b) * ((2 * b).choose b) ^ 2 ≤ m) :
    256 ^ b ≤ (4 * b + 1) ^ 4 * m := by
  have hA : 4 ^ (2 * b) ≤ (4 * b + 1) * (4 * b).choose (2 * b) := by
    simpa only [show 2 * (2 * b) = 4 * b by omega] using
      Nat.four_pow_le_two_mul_add_one_mul_central_binom (2 * b)
  have hB := Nat.four_pow_le_two_mul_add_one_mul_central_binom b
  have hprod := Nat.mul_le_mul hA (Nat.pow_le_pow_left hB 2)
  have he : 4 ^ (2 * b) * (4 ^ b) ^ 2 = 256 ^ b := by
    rw [show 256 = 4 ^ 4 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    omega
  rw [he] at hprod
  have hpoly : (4 * b + 1) * (2 * b + 1) ^ 2 ≤ (4 * b + 1) ^ 4 := by
    calc
      (4 * b + 1) * (2 * b + 1) ^ 2 ≤ (4 * b + 1) * (4 * b + 1) ^ 2 := by gcongr; omega
      _ = (4 * b + 1) ^ 3 := by ring
      _ ≤ (4 * b + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc
    256 ^ b ≤ ((4 * b + 1) * (2 * b + 1) ^ 2) *
        ((4 * b).choose (2 * b) * ((2 * b).choose b) ^ 2) := by
      convert hprod using 1; ring
    _ ≤ (4 * b + 1) ^ 4 * m := Nat.mul_le_mul hpoly h

end OEISA213978Proof

end

section

open Finset
namespace OEISA213978Proof

abbrev SplitData (b : ℕ) :=
  Σ s : {s : Finset (Fin (4 * b)) // s.card = 2 * b},
    {a // a ∈ s.val.powersetCard b} × {a // a ∈ s.valᶜ.powersetCard b}

def splitWord {b : ℕ} (d : SplitData b) : Word b := fun i =>
  if i ∈ d.2.1.val then 0 else if i ∈ d.1.val then 1 else if i ∈ d.2.2.val then 2 else 3

lemma splitData_subsets {b : ℕ} (d : SplitData b) :
    d.2.1.val ⊆ d.1.val ∧ d.2.2.val ⊆ d.1.valᶜ :=
  ⟨(Finset.mem_powersetCard.mp d.2.1.property).1,
    (Finset.mem_powersetCard.mp d.2.2.property).1⟩

lemma splitWord_zero {b : ℕ} (d : SplitData b) (i : Fin (4 * b)) :
    splitWord d i = 0 ↔ i ∈ d.2.1.val := by
  simp only [splitWord]
  split_ifs <;> simp_all

lemma splitWord_small {b : ℕ} (d : SplitData b) (i : Fin (4 * b)) :
    splitWord d i < 2 ↔ i ∈ d.1.val := by
  have hs := (splitData_subsets d).1
  have hA : i ∈ d.2.1.val → i ∈ d.1.val := fun h => hs h
  simp only [splitWord]
  split_ifs <;> simp_all

lemma splitWord_two {b : ℕ} (d : SplitData b) (i : Fin (4 * b)) :
    splitWord d i = 2 ↔ i ∈ d.2.2.val := by
  have hs := splitData_subsets d
  have hA : i ∈ d.2.1.val → i ∈ d.1.val := fun h => hs.1 h
  have hB : i ∈ d.2.2.val → i ∉ d.1.val := fun h => Finset.mem_compl.mp (hs.2 h)
  simp only [splitWord]
  split_ifs <;> simp_all

lemma splitWord_one {b : ℕ} (d : SplitData b) (i : Fin (4 * b)) :
    splitWord d i = 1 ↔ i ∈ d.1.val ∧ i ∉ d.2.1.val := by
  have hA : i ∈ d.2.1.val → i ∈ d.1.val := fun h => (splitData_subsets d).1 h
  simp only [splitWord]
  split_ifs <;> simp_all

lemma splitWord_three {b : ℕ} (d : SplitData b) (i : Fin (4 * b)) :
    splitWord d i = 3 ↔ i ∉ d.1.val ∧ i ∉ d.2.2.val := by
  have hA : i ∈ d.2.1.val → i ∈ d.1.val := fun h => (splitData_subsets d).1 h
  simp only [splitWord]
  split_ifs <;> simp_all

lemma splitWord_fibers {b : ℕ} (d : SplitData b) :
    (Finset.univ.filter fun i => splitWord d i = 0) = d.2.1.val ∧
    (Finset.univ.filter fun i => splitWord d i = 1) = d.1.val \ d.2.1.val ∧
    (Finset.univ.filter fun i => splitWord d i = 2) = d.2.2.val ∧
    (Finset.univ.filter fun i => splitWord d i = 3) = d.1.valᶜ \ d.2.2.val := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    simp [splitWord_zero]
  · ext i
    simp [splitWord_one]
  · ext i
    simp [splitWord_two]
  · ext i
    simp [splitWord_three]

lemma splitWord_balanced {b : ℕ} (d : SplitData b) : Balanced (splitWord d) := by
  have ha := (Finset.mem_powersetCard.mp d.2.1.property).2
  have hb := (Finset.mem_powersetCard.mp d.2.2.property).2
  have hs := splitData_subsets d
  have hf := splitWord_fibers d
  intro r
  rw [prefixCount_total]
  fin_cases r
  · change (Finset.univ.filter fun i => splitWord d i = 0).card = b
    rw [hf.1]
    exact ha
  · change (Finset.univ.filter fun i => splitWord d i = 1).card = b
    rw [hf.2.1, Finset.card_sdiff_of_subset hs.1, d.1.property, ha]
    omega
  · change (Finset.univ.filter fun i => splitWord d i = 2).card = b
    rw [hf.2.2.1]
    exact hb
  · change (Finset.univ.filter fun i => splitWord d i = 3).card = b
    rw [hf.2.2.2, Finset.card_sdiff_of_subset hs.2, Finset.card_compl, Fintype.card_fin,
      d.1.property, hb]
    omega

lemma splitWord_injective (b : ℕ) : Function.Injective (splitWord (b := b)) := by
  intro d e he
  have hs : d.1 = e.1 := by
    apply Subtype.ext
    ext i
    rw [← splitWord_small d, ← splitWord_small e, he]
  cases d with
  | mk s d =>
    cases e with
    | mk s' e =>
      dsimp only at hs
      subst s'
      congr 1
      apply Prod.ext
      · apply Subtype.ext
        ext i
        exact (splitWord_zero ⟨s,d⟩ i).symm.trans
          ((congrArg (fun f => f i = 0) he).to_iff.trans (splitWord_zero ⟨s,e⟩ i))
      · apply Subtype.ext
        ext i
        exact (splitWord_two ⟨s,d⟩ i).symm.trans
          ((congrArg (fun f => f i = 2) he).to_iff.trans (splitWord_two ⟨s,e⟩ i))

lemma card_splitData (b : ℕ) :
    Fintype.card (SplitData b) = (4 * b).choose (2 * b) * ((2 * b).choose b) ^ 2 := by
  classical
  rw [Fintype.card_sigma]
  have hcard : ∀ s : {s : Finset (Fin (4 * b)) // s.card = 2 * b},
      Fintype.card ({a // a ∈ s.val.powersetCard b} × {a // a ∈ s.valᶜ.powersetCard b}) =
        ((2 * b).choose b) ^ 2 := by
    intro s
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_compl,
      Fintype.card_fin, s.property, show 4 * b - 2 * b = 2 * b by omega, pow_two]
  simp only [hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_finset_len, Fintype.card_fin]
  norm_cast

lemma central_binomial_product_le_balancedWords (b : ℕ) :
    (4 * b).choose (2 * b) * ((2 * b).choose b) ^ 2 ≤ (balancedWords b).card := by
  classical
  let f : SplitData b → {w // w ∈ balancedWords b} := fun d =>
    ⟨splitWord d, mem_balancedWords.mpr (splitWord_balanced d)⟩
  have hf : Function.Injective f := by
    intro d e he
    apply splitWord_injective b
    exact congrArg Subtype.val he
  have h := Fintype.card_le_of_injective f hf
  simpa only [card_splitData, Fintype.card_coe] using h

lemma balancedWords_entropy_bound (b : ℕ) :
    256 ^ b ≤ (4 * b + 1) ^ 4 * (balancedWords b).card :=
  entropy_bound_of_choose b _ (central_binomial_product_le_balancedWords b)

lemma card_word (n : ℕ) : Fintype.card (Word n) = 256 ^ n := by
  simp only [Word, Fintype.card_fun, Fintype.card_fin]
  rw [pow_mul]
  norm_num

lemma balancedWords_card_le (n : ℕ) : (balancedWords n).card ≤ 256 ^ n := by
  rw [← card_word]
  exact Finset.card_le_univ _

lemma goodWords_card_le (n : ℕ) : (goodWords n).card ≤ 256 ^ n := by
  rw [← card_word]
  exact Finset.card_le_univ _

end OEISA213978Proof

end

section

open Filter
open scoped Topology

namespace OEISA213978Proof

lemma block_ratio_limit (b : ℕ) (hb : 0 < b) :
    Tendsto (fun n : ℕ => ((n / b - 3 : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 (1 / (b : ℝ))) := by
  have hbR : (b : ℝ) ≠ 0 := by positivity
  have hq : Tendsto (fun n : ℕ => ((n / b : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 (1 / (b : ℝ))) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_mod_div_atTop_nhds_zero_nat hb)).div_const (b : ℝ)
    simp only [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : (n : ℝ) ≠ 0 := by positivity
    have hdivision : ((n % b : ℕ) : ℝ) + (b : ℝ) * ((n / b : ℕ) : ℝ) = n := by
      exact_mod_cast Nat.mod_add_div n b
    field_simp
    nlinarith
  have hsmall : Tendsto (fun n : ℕ => (3 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := (3 : ℝ))).mul tendsto_inv_atTop_nhds_zero_nat
  have h := hq.sub hsmall
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (3 * b)] with n hn
  have hthree : 3 ≤ n / b := (Nat.le_div_iff_mul_le hb).2 hn
  simp only [Nat.cast_sub hthree, Nat.cast_ofNat, sub_div]

lemma block_root_limit (m b : ℕ) (hb : 0 < b) :
    Tendsto (fun n : ℕ => ((m ^ (n / b - 3) : ℕ) : ℝ) ^ (1 / (n : ℝ)))
      atTop (𝓝 ((m : ℝ) ^ (1 / (b : ℝ)))) := by
  have h := (tendsto_const_nhds (x := (m : ℝ))).rpow (block_ratio_limit b hb)
    (Or.inr (by positivity : 0 < 1 / (b : ℝ)))
  convert h using 1
  funext n
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity)]
  congr 1
  ring

lemma root_le_256 (a n : ℕ) (hn : 0 < n) (ha : a ≤ 256 ^ n) :
    (a : ℝ) ^ (1 / (n : ℝ)) ≤ 256 := by
  have hcast : (a : ℝ) ≤ (256 : ℝ) ^ n := by exact_mod_cast ha
  have h := Real.rpow_le_rpow (Nat.cast_nonneg a) hcast
    (by positivity : 0 ≤ 1 / (n : ℝ))
  have hnR : (n : ℝ) ≠ 0 := by positivity
  simpa only [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 256),
    mul_one_div_cancel hnR, Real.rpow_one] using h

theorem root_growth_of_block_bound (a M : ℕ → ℕ)
    (hM : Tendsto (fun b : ℕ => (M b : ℝ) ^ (1 / (b : ℝ))) atTop (𝓝 256))
    (hupper : ∀ n, a n ≤ 256 ^ n)
    (hlower : ∀ b, 0 < b → ∀ n, 3 * b ≤ n → M b ^ (n / b - 3) ≤ a n) :
    Tendsto (fun n : ℕ => (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 256) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro c hc
    obtain ⟨b, hb, hbc⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      ((tendsto_order.1 hM).1 c hc)).exists
    have hblock := (tendsto_order.1 (block_root_limit (M b) b hb)).1 c hbc
    filter_upwards [hblock, eventually_ge_atTop (3 * b)] with n hn hnb
    exact lt_of_lt_of_le hn (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hlower b hb n hnb) (by positivity))
  · intro c hc
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact lt_of_le_of_lt (root_le_256 (a n) n hn (hupper n)) hc

lemma polynomial_root_limit :
    Tendsto (fun n : ℕ => ((4 * n + 1 : ℕ) : ℝ) ^ (4 / (n : ℝ)))
      atTop (𝓝 1) := by
  have hlinear : Tendsto (fun n : ℕ => (4 : ℝ) * (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  have h := (tendsto_rpow_div_mul_add (16 : ℝ) 1 (-1) (by norm_num)).comp hlinear
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : (n : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, one_mul]
  congr 1
  field_simp
  ring

lemma root_growth_of_polynomial_bound (M : ℕ → ℕ)
    (hupper : ∀ n, M n ≤ 256 ^ n)
    (hlower : ∀ n, 256 ^ n ≤ (4 * n + 1) ^ 4 * M n) :
    Tendsto (fun n : ℕ => (M n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 256) := by
  have hlo : Tendsto (fun n : ℕ => (256 : ℝ) /
      ((4 * n + 1 : ℕ) : ℝ) ^ (4 / (n : ℝ))) atTop (𝓝 256) := by
    convert (tendsto_const_nhds (x := (256 : ℝ))).div
      polynomial_root_limit (by norm_num : (1 : ℝ) ≠ 0)
      using 1 <;> simp
    rfl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : (n : ℝ) ≠ 0 := by positivity
    have hd : (0 : ℝ) < ((4 * n + 1 : ℕ) : ℝ) := by positivity
    have hcast : (256 : ℝ) ^ n ≤ (((4 * n + 1 : ℕ) : ℝ) ^ 4) * (M n : ℝ) := by
      exact_mod_cast hlower n
    have hr := Real.rpow_le_rpow (by positivity) hcast
      (by positivity : 0 ≤ 1 / (n : ℝ))
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 256),
      mul_one_div_cancel hnR, Real.rpow_one,
      ← Real.rpow_natCast_mul hd.le] at hr
    norm_num only [Nat.cast_ofNat] at hr
    rw [show (4 : ℝ) * (1 / (n : ℝ)) = 4 / (n : ℝ) by ring] at hr
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hd _)]
    simpa only [mul_comm] using hr
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact root_le_256 (M n) n hn (hupper n)

end OEISA213978Proof

end

section

namespace OEISA213978Proof

theorem solved : Filter.Tendsto
    (fun n : ℕ => (OMA.S_oeis_a213978.a n : ℝ) ^ (1 / (n : ℝ)))
    Filter.atTop (nhds 256) := by
  apply root_growth_of_block_bound OMA.S_oeis_a213978.a
    (fun b => (balancedWords b).card)
  · exact root_growth_of_polynomial_bound _ balancedWords_card_le balancedWords_entropy_bound
  · intro n
    rw [← goodWords_card_eq_a]
    exact goodWords_card_le n
  · intro b hb n hn
    rw [← goodWords_card_eq_a]
    exact balancedWords_floor_le_goodWords n b hb hn

end OEISA213978Proof

end

theorem OMA.solution : type_of% @OMA.S_oeis_a213978.main := by
  exact OEISA213978Proof.solved
