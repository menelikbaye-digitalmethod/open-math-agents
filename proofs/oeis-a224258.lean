import OMAStatements.S_oeis_a224258
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Vector.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
A224258: exact enumeration of n-by-four ternary arrays with unimodal rows,
diagonals and antidiagonals and nondecreasing columns.

Three rows of history suffice for the two diagonal orientations. An exact
matrix/list equivalence, including global column monotonicity, identifies
canonical finite-set cardinalities with paths in a closed 3691-state table.
Kernel checks certify every transition and thirteen count vectors, stored
using 23 distinct state profiles. A ninth finite difference vanishes from
suffix length three; linear induction and the initial values prove every
part of the polynomial, generating-function and recurrence conjunction.

Source: https://oeis.org/A224258
Array definition: R. H. Hardin (2013).
Generating-function and recurrence conjectures: Colin Barker (2018).
Canonical matrix statement: PR36247.
Infrastructure is adapted from our independent A224041, A224042 and
A224160 proofs; all predicates, finite data and formulas are checked anew.
-/

namespace A224258Proof
open OMA.S_oeis_a224258
abbrev Col := Fin 4 → Fin 3

def adjacent (u v : Col) : Prop := ∀ i : Fin 4, u i ≤ v i
instance (u v : Col) : Decidable (adjacent u v) :=
  inferInstanceAs (Decidable (∀ i : Fin 4, u i ≤ v i))

structure State where
  history : List Col

def columnValues (c : Col) : List ℕ := List.ofFn fun i => (c i).val

theorem columnValues_injective : Function.Injective columnValues := by
  intro c d h
  have hf := List.ofFn_injective h
  funext i
  exact Fin.ext (congrFun hf i)

theorem state_eq_iff (s t : State) : s = t ↔
    s.history.map columnValues = t.history.map columnValues := by
  constructor
  · rintro rfl; rfl
  · intro hh
    have hh' : s.history = t.history :=
      (List.map_injective_iff.mpr columnValues_injective) hh
    cases s
    cases t
    cases hh'
    rfl

instance instDecidableEqState : DecidableEq State := fun s t =>
  decidable_of_iff _ (state_eq_iff s t).symm

def start : State := ⟨[]⟩

def headOK (s : State) (c : Col) : Prop :=
  match s.history with
  | [] => True
  | d :: _ => adjacent c d
instance instDecidableHeadOK : (s : State) → (c : Col) → Decidable (headOK s c)
  | ⟨[]⟩, _ => inferInstanceAs (Decidable True)
  | ⟨d :: _⟩, c => inferInstanceAs (Decidable (adjacent c d))

def zeroCol : Col := fun _ => 0

def valleyOK (l : List Col) : Prop :=
  ∀ i1 i2 i3 : Fin 4, i1 < i2 → i2 < i3 → i3.val - i1.val < l.length →
    ¬ ((l.getD (i3.val - i2.val) zeroCol) i2 <
          (l.getD (i3.val - i1.val) zeroCol) i1 ∧
       (l.getD (i3.val - i2.val) zeroCol) i2 < (l.getD 0 zeroCol) i3)

def triples : List (Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]

theorem mem_triples (i1 i2 i3 : Fin 4) :
    (i1,i2,i3) ∈ triples ↔ i1 < i2 ∧ i2 < i3 := by
  have h : ∀ i1 i2 i3 : Fin 4, (i1,i2,i3) ∈ triples ↔ i1 < i2 ∧ i2 < i3 := by
    decide +kernel
  exact h i1 i2 i3

def tripleOK (l : List Col) (t : Fin 4 × Fin 4 × Fin 4) : Prop :=
  t.2.2.val - t.1.val < l.length →
    ¬ ((l.getD (t.2.2.val - t.2.1.val) zeroCol) t.2.1 <
          (l.getD (t.2.2.val - t.1.val) zeroCol) t.1 ∧
       (l.getD (t.2.2.val - t.2.1.val) zeroCol) t.2.1 <
          (l.getD 0 zeroCol) t.2.2)
instance (l : List Col) (t : Fin 4 × Fin 4 × Fin 4) : Decidable (tripleOK l t) := by
  unfold tripleOK; infer_instance

def valleyCheck (l : List Col) : Bool := triples.all fun t => decide (tripleOK l t)

theorem valleyCheck_iff (l : List Col) : valleyCheck l = true ↔ valleyOK l := by
  simp only [valleyCheck, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h i1 i2 i3 h12 h23 hlen
    exact h (i1,i2,i3) ((mem_triples i1 i2 i3).mpr ⟨h12,h23⟩) hlen
  · intro h t ht
    rcases t with ⟨i1,i2,i3⟩
    have hh := (mem_triples i1 i2 i3).mp ht
    exact h i1 i2 i3 hh.1 hh.2

def rowOK (c : Col) : Prop :=
  ∀ i1 i2 i3 : Fin 4, i1 < i2 → i2 < i3 →
    ¬ (c i2 < c i1 ∧ c i2 < c i3)
def rowCheck (c : Col) : Bool := triples.all fun t =>
  decide (¬ (c t.2.1 < c t.1 ∧ c t.2.1 < c t.2.2))
theorem rowCheck_iff (c : Col) : rowCheck c = true ↔ rowOK c := by
  simp only [rowCheck, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h i1 i2 i3 h12 h23
    exact h (i1,i2,i3) ((mem_triples i1 i2 i3).mpr ⟨h12,h23⟩)
  · intro h t ht
    rcases t with ⟨i1,i2,i3⟩
    have hh := (mem_triples i1 i2 i3).mp ht
    exact h i1 i2 i3 hh.1 hh.2

def diagOK (l : List Col) : Prop :=
  ∀ i1 i2 i3 : Fin 4, i1 < i2 → i2 < i3 → i3.val - i1.val < l.length →
    ¬ ((l.getD (i2.val - i1.val) zeroCol) i2 < (l.getD 0 zeroCol) i1 ∧
       (l.getD (i2.val - i1.val) zeroCol) i2 < (l.getD (i3.val - i1.val) zeroCol) i3)
def diagTripleOK (l : List Col) (t : Fin 4 × Fin 4 × Fin 4) : Prop :=
  t.2.2.val - t.1.val < l.length →
    ¬ ((l.getD (t.2.1.val - t.1.val) zeroCol) t.2.1 < (l.getD 0 zeroCol) t.1 ∧
       (l.getD (t.2.1.val - t.1.val) zeroCol) t.2.1 <
         (l.getD (t.2.2.val - t.1.val) zeroCol) t.2.2)
instance (l : List Col) (t : Fin 4 × Fin 4 × Fin 4) : Decidable (diagTripleOK l t) := by
  unfold diagTripleOK; infer_instance
def diagCheck (l : List Col) : Bool := triples.all fun t => decide (diagTripleOK l t)
theorem diagCheck_iff (l : List Col) : diagCheck l = true ↔ diagOK l := by
  simp only [diagCheck, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h i1 i2 i3 h12 h23 hlen
    exact h (i1,i2,i3) ((mem_triples i1 i2 i3).mpr ⟨h12,h23⟩) hlen
  · intro h t ht
    rcases t with ⟨i1,i2,i3⟩
    have hh := (mem_triples i1 i2 i3).mp ht
    exact h i1 i2 i3 hh.1 hh.2

def localOK (s : State) (c : Col) : Prop :=
  rowCheck c = true ∧ headOK s c ∧ diagCheck (c :: s.history) = true ∧
    valleyCheck (c :: s.history) = true
instance (s : State) (c : Col) : Decidable (localOK s c) := inferInstanceAs
  (Decidable (rowCheck c = true ∧ headOK s c ∧ diagCheck (c :: s.history) = true ∧
    valleyCheck (c :: s.history) = true))

def nextState (s : State) (c : Col) : State := ⟨(c :: s.history).take 3⟩
def step (s : State) (c : Col) : Option State :=
  if localOK s c then some (nextState s c) else none

def decode (c : Fin 81) (i : Fin 4) : Fin 3 :=
  ⟨c.val / 3 ^ (3 - i.val) % 3, Nat.mod_lt _ (by decide)⟩
def allCols : List Col := List.ofFn decode
theorem decode_injective : Function.Injective decode := by decide +kernel
noncomputable def colEquiv : Fin 81 ≃ Col :=
  Equiv.ofBijective decode
    ((Fintype.bijective_iff_injective_and_card decode).mpr
      ⟨decode_injective, by simp⟩)
theorem sum_allCols (f : Col → ℕ) :
    (allCols.map f).sum = ∑ c : Col, f c := by
  rw [allCols, List.map_ofFn, List.sum_ofFn]
  exact colEquiv.sum_comp f

def successors (s : State) : List State := allCols.filterMap (step s)
end A224258Proof

namespace A224258Proof
open OMA.S_oeis_a224258

def arrayOf (l : List Col) : Fin l.length → Fin 4 → Fin 3 := fun j i => l.get j i

def GoodList (l : List Col) : Prop := RowsUnimodal (arrayOf l) ∧
  ColumnsNondecreasing (arrayOf l) ∧ DiagonalsUnimodal (arrayOf l) ∧
  AntidiagonalsUnimodal (arrayOf l)

def DiagAll (l : List Col) : Prop :=
  ∀ i₁ i₂ i₃ : Fin 4, ∀ j₁ j₂ j₃ : ℕ,
    j₁ < l.length → j₂ < l.length → j₃ < l.length → i₁ < i₂ → i₂ < i₃ →
    i₁.val + j₂ = i₂.val + j₁ → i₂.val + j₃ = i₃.val + j₂ →
    ¬ ((l.getD j₂ zeroCol) i₂ < (l.getD j₁ zeroCol) i₁ ∧
      (l.getD j₂ zeroCol) i₂ < (l.getD j₃ zeroCol) i₃)

def AntiAll (l : List Col) : Prop :=
  ∀ i₁ i₂ i₃ : Fin 4, ∀ j₁ j₂ j₃ : ℕ,
    j₁ < l.length → j₂ < l.length → j₃ < l.length → i₁ < i₂ → i₂ < i₃ →
    i₁.val + j₁ = i₂.val + j₂ → i₂.val + j₂ = i₃.val + j₃ →
    ¬ ((l.getD j₂ zeroCol) i₂ < (l.getD j₁ zeroCol) i₁ ∧
      (l.getD j₂ zeroCol) i₂ < (l.getD j₃ zeroCol) i₃)

def Spec (l : List Col) : Prop :=
  (∀ c ∈ l, rowOK c) ∧ l.IsChain adjacent ∧ DiagAll l ∧ AntiAll l

end A224258Proof

namespace A224258Proof
open OMA.S_oeis_a224258

theorem goodList_iff_spec (l : List Col) : GoodList l ↔ Spec l := by
  let : Trans adjacent adjacent adjacent := ⟨by
    intro a b c hab hbc i
    exact le_trans (hab i) (hbc i)⟩
  constructor
  · rintro ⟨hr, hc, hd, ha⟩
    refine ⟨?_, List.isChain_iff_getElem.mpr ?_, ?_, ?_⟩
    · intro c hm
      rcases List.mem_iff_get.mp hm with ⟨j, rfl⟩
      exact hr j
    · intro j hj i
      exact hc ⟨j, by omega⟩ ⟨j + 1, hj⟩ i (by simp)
    · intro i₁ i₂ i₃ j₁ j₂ j₃ hj₁ hj₂ hj₃ hi₁ hi₂ he₁ he₂
      rw [List.getD_eq_getElem l zeroCol hj₁,
        List.getD_eq_getElem l zeroCol hj₂, List.getD_eq_getElem l zeroCol hj₃]
      exact hd ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ ⟨j₃, hj₃⟩ i₁ i₂ i₃
        (by simp only [Fin.mk_lt_mk]; omega) (by simp only [Fin.mk_lt_mk]; omega) he₁ he₂
    · intro i₁ i₂ i₃ j₁ j₂ j₃ hj₁ hj₂ hj₃ hi₁ hi₂ he₁ he₂
      rw [List.getD_eq_getElem l zeroCol hj₁,
        List.getD_eq_getElem l zeroCol hj₂, List.getD_eq_getElem l zeroCol hj₃]
      have hh := ha ⟨j₃, hj₃⟩ ⟨j₂, hj₂⟩ ⟨j₁, hj₁⟩ i₃ i₂ i₁
        (by simp only [Fin.mk_lt_mk]; omega) (by simp only [Fin.mk_lt_mk]; omega)
        (by simp only; omega) (by simp only; omega)
      exact fun h => hh ⟨h.2, h.1⟩
  · rintro ⟨hr, hc, hd, ha⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      exact hr (l.get j) (List.get_mem l j)
    · intro j₁ j₂ i hle
      obtain rfl | hlt := Fin.eq_or_lt_of_le hle
      · exact le_rfl
      · exact ((List.isChain_iff_pairwise.mp hc).rel_get_of_lt hlt) i
    · intro j₁ j₂ j₃ i₁ i₂ i₃ hj₁ hj₂ he₁ he₂
      have hh := hd i₁ i₂ i₃ j₁.val j₂.val j₃.val j₁.isLt j₂.isLt j₃.isLt
        (by omega) (by omega) he₁ he₂
      rw [List.getD_eq_getElem l zeroCol j₁.isLt,
        List.getD_eq_getElem l zeroCol j₂.isLt, List.getD_eq_getElem l zeroCol j₃.isLt] at hh
      exact hh
    · intro j₁ j₂ j₃ i₁ i₂ i₃ hj₁ hj₂ he₁ he₂
      have hh := ha i₃ i₂ i₁ j₃.val j₂.val j₁.val j₃.isLt j₂.isLt j₁.isLt
        (by omega) (by omega) (by omega) (by omega)
      rw [List.getD_eq_getElem l zeroCol j₁.isLt,
        List.getD_eq_getElem l zeroCol j₂.isLt, List.getD_eq_getElem l zeroCol j₃.isLt] at hh
      exact fun h => hh ⟨h.2, h.1⟩

theorem goodList_ofFn {n : ℕ} (w : Fin n → Col) : GoodList (List.ofFn w) ↔
    RowsUnimodal w ∧ ColumnsNondecreasing w ∧ DiagonalsUnimodal w ∧ AntidiagonalsUnimodal w := by
  constructor
  · rintro ⟨hr, hc, hd, ha⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j₁ j₂ j₃ h₁ h₂
      simpa [arrayOf, List.get_eq_getElem] using
        hr ⟨i.val, by rw [List.length_ofFn]; exact i.isLt⟩ j₁ j₂ j₃ h₁ h₂
    · intro i₁ i₂ j h
      simpa [arrayOf, List.get_eq_getElem] using
        hc ⟨i₁.val, by rw [List.length_ofFn]; exact i₁.isLt⟩
          ⟨i₂.val, by rw [List.length_ofFn]; exact i₂.isLt⟩ j h
    · intro i₁ i₂ i₃ j₁ j₂ j₃ h₁ h₂ he₁ he₂
      simpa [arrayOf, List.get_eq_getElem] using
        hd ⟨i₁.val, by rw [List.length_ofFn]; exact i₁.isLt⟩
          ⟨i₂.val, by rw [List.length_ofFn]; exact i₂.isLt⟩
          ⟨i₃.val, by rw [List.length_ofFn]; exact i₃.isLt⟩ j₁ j₂ j₃ h₁ h₂ he₁ he₂
    · intro i₁ i₂ i₃ j₁ j₂ j₃ h₁ h₂ he₁ he₂
      simpa [arrayOf, List.get_eq_getElem] using
        ha ⟨i₁.val, by rw [List.length_ofFn]; exact i₁.isLt⟩
          ⟨i₂.val, by rw [List.length_ofFn]; exact i₂.isLt⟩
          ⟨i₃.val, by rw [List.length_ofFn]; exact i₃.isLt⟩ j₁ j₂ j₃ h₁ h₂ he₁ he₂
  · rintro ⟨hr, hc, hd, ha⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j₁ j₂ j₃ h₁ h₂
      simpa [arrayOf, List.get_eq_getElem] using
        hr ⟨i.val, by simpa using i.isLt⟩ j₁ j₂ j₃ h₁ h₂
    · intro i₁ i₂ j h
      simpa [arrayOf, List.get_eq_getElem] using
        hc ⟨i₁.val, by simpa using i₁.isLt⟩ ⟨i₂.val, by simpa using i₂.isLt⟩ j h
    · intro i₁ i₂ i₃ j₁ j₂ j₃ h₁ h₂ he₁ he₂
      simpa [arrayOf, List.get_eq_getElem] using
        hd ⟨i₁.val, by simpa using i₁.isLt⟩ ⟨i₂.val, by simpa using i₂.isLt⟩
          ⟨i₃.val, by simpa using i₃.isLt⟩ j₁ j₂ j₃ h₁ h₂ he₁ he₂
    · intro i₁ i₂ i₃ j₁ j₂ j₃ h₁ h₂ he₁ he₂
      simpa [arrayOf, List.get_eq_getElem] using
        ha ⟨i₁.val, by simpa using i₁.isLt⟩ ⟨i₂.val, by simpa using i₂.isLt⟩
          ⟨i₃.val, by simpa using i₃.isLt⟩ j₁ j₂ j₃ h₁ h₂ he₁ he₂

theorem a_eq_card_words (n : ℕ) :
    a n = Nat.card {w : Fin n → Col // GoodList (List.ofFn w)} := by
  classical
  calc
    a n = Nat.card {w : Fin n → Col // RowsUnimodal w ∧ ColumnsNondecreasing w ∧
        DiagonalsUnimodal w ∧ AntidiagonalsUnimodal w} := by
      simp [a, Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ = _ := Nat.card_congr ((Equiv.refl (Fin n → Col)).subtypeEquiv (by
      intro w
      exact (goodList_ofFn w).symm))

end A224258Proof

namespace A224258Proof

theorem diag_tail {c : Col} {l : List Col} (h : DiagAll (c :: l)) : DiagAll l := by
  intro i₁ i₂ i₃ j₁ j₂ j₃ h₁ h₂ h₃ hi₁ hi₂ he₁ he₂
  have hh := h i₁ i₂ i₃ (j₁ + 1) (j₂ + 1) (j₃ + 1)
    (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)
    hi₁ hi₂ (by omega) (by omega)
  simpa only [List.getD_cons_succ] using hh

theorem anti_tail {c : Col} {l : List Col} (h : AntiAll (c :: l)) : AntiAll l := by
  intro i₁ i₂ i₃ j₁ j₂ j₃ h₁ h₂ h₃ hi₁ hi₂ he₁ he₂
  have hh := h i₁ i₂ i₃ (j₁ + 1) (j₂ + 1) (j₃ + 1)
    (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)
    hi₁ hi₂ (by omega) (by omega)
  simpa only [List.getD_cons_succ] using hh

theorem diag_cons_iff (c : Col) (l : List Col) :
    DiagAll (c :: l) ↔ diagOK (c :: l) ∧ DiagAll l := by
  constructor
  · intro h
    refine ⟨?_, diag_tail h⟩
    intro i₁ i₂ i₃ hi₁ hi₂ hj
    exact h i₁ i₂ i₃ 0 (i₂.val - i₁.val) (i₃.val - i₁.val)
      (by simp) (by omega) hj hi₁ hi₂ (by omega) (by omega)
  · rintro ⟨hv, hl⟩
    intro i₁ i₂ i₃ j₁ j₂ j₃ h₁ h₂ h₃ hi₁ hi₂ he₁ he₂
    cases j₁ with
    | zero =>
        have hj₂ : j₂ = i₂.val - i₁.val := by omega
        have hj₃ : j₃ = i₃.val - i₁.val := by omega
        subst j₂
        subst j₃
        exact hv i₁ i₂ i₃ hi₁ hi₂ h₃
    | succ j₁ =>
        cases j₂ with
        | zero => omega
        | succ j₂ =>
            cases j₃ with
            | zero => omega
            | succ j₃ =>
                have hh := hl i₁ i₂ i₃ j₁ j₂ j₃
                  (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)
                  hi₁ hi₂ (by omega) (by omega)
                simpa only [List.getD_cons_succ] using hh

theorem anti_cons_iff (c : Col) (l : List Col) :
    AntiAll (c :: l) ↔ valleyOK (c :: l) ∧ AntiAll l := by
  constructor
  · intro h
    refine ⟨?_, anti_tail h⟩
    intro i₁ i₂ i₃ hi₁ hi₂ hj
    exact h i₁ i₂ i₃ (i₃.val - i₁.val) (i₃.val - i₂.val) 0
      hj (by omega) (by simp) hi₁ hi₂ (by omega) (by omega)
  · rintro ⟨hv, hl⟩
    intro i₁ i₂ i₃ j₁ j₂ j₃ h₁ h₂ h₃ hi₁ hi₂ he₁ he₂
    cases j₃ with
    | zero =>
        have hj₁ : j₁ = i₃.val - i₁.val := by omega
        have hj₂ : j₂ = i₃.val - i₂.val := by omega
        subst j₁
        subst j₂
        exact hv i₁ i₂ i₃ hi₁ hi₂ h₁
    | succ j₃ =>
        cases j₂ with
        | zero => omega
        | succ j₂ =>
            cases j₁ with
            | zero => omega
            | succ j₁ =>
                have hh := hl i₁ i₂ i₃ j₁ j₂ j₃
                  (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)
                  hi₁ hi₂ (by omega) (by omega)
                simpa only [List.getD_cons_succ] using hh

theorem spec_nil : Spec [] := by simp [Spec, DiagAll, AntiAll]

theorem spec_cons_iff (c : Col) (l : List Col) :
    Spec (c :: l) ↔ rowOK c ∧ (∀ d ∈ l.head?, adjacent c d) ∧
      diagOK (c :: l) ∧ valleyOK (c :: l) ∧ Spec l := by
  constructor
  · intro h
    have hc := List.isChain_cons.mp h.2.1
    have hd := (diag_cons_iff c l).mp h.2.2.1
    have ha := (anti_cons_iff c l).mp h.2.2.2
    exact ⟨h.1 c (by simp), hc.1, hd.1, ha.1,
      ⟨fun d hd => h.1 d (List.mem_cons_of_mem c hd), hc.2, hd.2, ha.2⟩⟩
  · rintro ⟨hr, hc, hd, ha, hl⟩
    refine ⟨?_, List.isChain_cons.mpr ⟨hc, hl.2.1⟩,
      (diag_cons_iff c l).mpr ⟨hd, hl.2.2.1⟩,
      (anti_cons_iff c l).mpr ⟨ha, hl.2.2.2⟩⟩
    intro d hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hr
    · exact hl.1 d hm

theorem spec_tail {c : Col} {l : List Col} (h : Spec (c :: l)) : Spec l :=
  ((spec_cons_iff c l).mp h).2.2.2.2

theorem getD_take_of_lt {A : Type*} (l : List A) (k j : ℕ) (a : A)
    (hj : j < k) : (l.take k).getD j a = l.getD j a := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]

theorem valleyOK_take (l : List Col) : valleyOK (l.take 4) ↔ valleyOK l := by
  constructor
  · intro h i₁ i₂ i₃ hi₁ hi₂ hj
    have hb : i₃.val - i₁.val < 4 := by omega
    have hm : i₃.val - i₂.val < 4 := by omega
    have hh := h i₁ i₂ i₃ hi₁ hi₂ (by simpa only [List.length_take, Nat.lt_min] using And.intro hb hj)
    simpa only [getD_take_of_lt l 4 _ zeroCol hb,
      getD_take_of_lt l 4 _ zeroCol hm, getD_take_of_lt l 4 0 zeroCol (by decide)] using hh
  · intro h i₁ i₂ i₃ hi₁ hi₂ hj
    have hb : i₃.val - i₁.val < 4 := by omega
    have hm : i₃.val - i₂.val < 4 := by omega
    have hj' : i₃.val - i₁.val < l.length := by
      simp only [List.length_take, Nat.lt_min] at hj
      exact hj.2
    have hh := h i₁ i₂ i₃ hi₁ hi₂ hj'
    simpa only [getD_take_of_lt l 4 _ zeroCol hb,
      getD_take_of_lt l 4 _ zeroCol hm, getD_take_of_lt l 4 0 zeroCol (by decide)] using hh

theorem valleyOK_cons_take (c : Col) (l : List Col) :
    valleyOK (c :: l.take 3) ↔ valleyOK (c :: l) := by
  simpa only [List.take_succ_cons] using valleyOK_take (c :: l)

theorem diagOK_take (l : List Col) : diagOK (l.take 4) ↔ diagOK l := by
  constructor
  · intro h i₁ i₂ i₃ hi₁ hi₂ hj
    have hb : i₃.val - i₁.val < 4 := by omega
    have hm : i₂.val - i₁.val < 4 := by omega
    have hh := h i₁ i₂ i₃ hi₁ hi₂ (by simpa only [List.length_take, Nat.lt_min] using And.intro hb hj)
    simpa only [getD_take_of_lt l 4 _ zeroCol hb,
      getD_take_of_lt l 4 _ zeroCol hm, getD_take_of_lt l 4 0 zeroCol (by decide)] using hh
  · intro h i₁ i₂ i₃ hi₁ hi₂ hj
    have hb : i₃.val - i₁.val < 4 := by omega
    have hm : i₂.val - i₁.val < 4 := by omega
    have hj' : i₃.val - i₁.val < l.length := by
      simp only [List.length_take, Nat.lt_min] at hj
      exact hj.2
    have hh := h i₁ i₂ i₃ hi₁ hi₂ hj'
    simpa only [getD_take_of_lt l 4 _ zeroCol hb,
      getD_take_of_lt l 4 _ zeroCol hm, getD_take_of_lt l 4 0 zeroCol (by decide)] using hh

theorem diagOK_cons_take (c : Col) (l : List Col) :
    diagOK (c :: l.take 3) ↔ diagOK (c :: l) := by
  simpa only [List.take_succ_cons] using diagOK_take (c :: l)

end A224258Proof

namespace A224258Proof

def runFrom (s : State) : List Col → Option State
  | [] => some s
  | c :: l => (step s c).bind (fun t => runFrom t l)

def run : List Col → Option State
  | [] => some start
  | c :: l => (run l).bind (fun s => step s c)

theorem runFrom_append (s : State) (l r : List Col) :
    runFrom s (l ++ r) = (runFrom s l).bind (fun t => runFrom t r) := by
  induction l generalizing s with
  | nil => rfl
  | cons c l ih =>
      cases he : step s c <;> simp [runFrom, he, ih]

theorem run_eq_reverse (l : List Col) : run l = runFrom start l.reverse := by
  induction l with
  | nil => rfl
  | cons c l ih =>
      rw [run, List.reverse_cons, runFrom_append, ih]
      congr 1
      funext s
      simp [runFrom]

end A224258Proof

namespace A224258Proof

theorem run_tracks {l : List Col} {s : State} (h : run l = some s) :
    s.history = l.take 3 := by
  induction l generalizing s with
  | nil =>
      have hs : start = s := by simpa [run] using h
      subst s
      rfl
  | cons c l ih =>
      cases ht : run l with
      | none => simp [run, ht] at h
      | some t =>
          have hs : step t c = some s := by simpa [run, ht] using h
          have htrack := ih ht
          by_cases hok : localOK t c
          · have he : nextState t c = s := by simpa [step, hok] using hs
            subst s
            simp [nextState, htrack, List.take_take]
          · simp [step, hok] at hs

theorem localOK_iff_tracks {l : List Col} {s : State}
    (ht : s.history = l.take 3) (c : Col) :
    localOK s c ↔ rowOK c ∧ (∀ d ∈ l.head?, adjacent c d) ∧
      diagOK (c :: l) ∧ valleyOK (c :: l) := by
  simp only [localOK, ht, rowCheck_iff, diagCheck_iff, valleyCheck_iff,
    diagOK_cons_take, valleyOK_cons_take]
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  cases l <;> simp [headOK, ht]

theorem run_correct_spec (l : List Col) : (run l).isSome = true ↔ Spec l := by
  induction l with
  | nil => simp [run, spec_nil]
  | cons c l ih =>
      cases ht : run l with
      | none =>
          constructor
          · simp [run, ht]
          · intro h
            have := ih.mpr (spec_tail h)
            simp [ht] at this
      | some s =>
          have hl : Spec l := ih.mp (by simp [ht])
          calc
            (run (c :: l)).isSome = true ↔ localOK s c := by
              simp only [run, ht, Option.bind_some]
              by_cases hok : localOK s c <;> simp [step, hok]
            _ ↔ _ := localOK_iff_tracks (run_tracks ht) c
            _ ↔ Spec (c :: l) := by
              rw [spec_cons_iff]
              simp [hl]

end A224258Proof

namespace A224258Count
variable {S : Type*}
def paths (succ : S → List S) (accepted : S → ℕ) : ℕ → S → ℕ
  | 0, s => accepted s
  | n + 1, s => ((succ s).map (paths succ accepted n)).sum

lemma sum_balance (L : List S) (f : Fin 13 → S → ℕ)
    (h : ∀ s, f 12 s + 36 * f 10 s + 126 * f 8 s + 84 * f 6 s + 9 * f 4 s =
      9 * f 11 s + 84 * f 9 s + 126 * f 7 s + 36 * f 5 s + f 3 s) :
    (L.map (f 12)).sum + 36 * (L.map (f 10)).sum + 126 * (L.map (f 8)).sum + 84 * (L.map (f 6)).sum + 9 * (L.map (f 4)).sum =
      9 * (L.map (f 11)).sum + 84 * (L.map (f 9)).sum + 126 * (L.map (f 7)).sum + 36 * (L.map (f 5)).sum + (L.map (f 3)).sum := by
  induction L with
  | nil => simp
  | cons s L ih =>
    simp only [List.map_cons, List.sum_cons]
    have hs := h s
    omega

theorem paths_recurrence (succ : S → List S) (accepted : S → ℕ)
    (hbase : ∀ s, paths succ accepted 12 s + 36 * paths succ accepted 10 s + 126 * paths succ accepted 8 s + 84 * paths succ accepted 6 s + 9 * paths succ accepted 4 s =
      9 * paths succ accepted 11 s + 84 * paths succ accepted 9 s + 126 * paths succ accepted 7 s + 36 * paths succ accepted 5 s + paths succ accepted 3 s) :
    ∀ n s, paths succ accepted (n + 12) s + 36 * paths succ accepted (n + 10) s + 126 * paths succ accepted (n + 8) s + 84 * paths succ accepted (n + 6) s + 9 * paths succ accepted (n + 4) s =
      9 * paths succ accepted (n + 11) s + 84 * paths succ accepted (n + 9) s + 126 * paths succ accepted (n + 7) s + 36 * paths succ accepted (n + 5) s + paths succ accepted (n + 3) s := by
  intro n
  induction n with
  | zero => simpa using hbase
  | succ n ih =>
    intro s
    change ((succ s).map (paths succ accepted (n + 12))).sum + 36 * ((succ s).map (paths succ accepted (n + 10))).sum + 126 * ((succ s).map (paths succ accepted (n + 8))).sum + 84 * ((succ s).map (paths succ accepted (n + 6))).sum + 9 * ((succ s).map (paths succ accepted (n + 4))).sum =
      9 * ((succ s).map (paths succ accepted (n + 11))).sum + 84 * ((succ s).map (paths succ accepted (n + 9))).sum + 126 * ((succ s).map (paths succ accepted (n + 7))).sum + 36 * ((succ s).map (paths succ accepted (n + 5))).sum + ((succ s).map (paths succ accepted (n + 3))).sum
    exact sum_balance (succ s) (fun k => paths succ accepted (n + k.val)) ih

theorem paths_eq_vectors (succ : S → List S) (accepted : S → ℕ)
    (v : Fin 13 → S → ℕ) (hzero : ∀ s, v 0 s = accepted s)
    (hnext : ∀ k : Fin 12, ∀ s,
      ((succ s).map (v k.castSucc)).sum = v k.succ s) :
    ∀ k : Fin 13, ∀ s, paths succ accepted k.val s = v k s := by
  intro k
  induction k using Fin.induction with
  | zero => intro s; exact (hzero s).symm
  | succ k ih =>
    intro s
    change ((succ s).map (paths succ accepted k.val)).sum = v k.succ s
    rw [show paths succ accepted k.val = v k.castSucc from funext ih]
    exact hnext k s
end A224258Count

namespace A224258Proof
open OMA.S_oeis_a224258

open scoped BigOperators

theorem card_lists {A : Type*} (n : ℕ) (P : List A → Prop) :
    Nat.card {w : List A // w.length = n ∧ P w} =
      Nat.card {w : Fin n → A // P (List.ofFn w)} := by
  let e : {w : List A // w.length = n ∧ P w} ≃
      {v : List.Vector A n // P v.val} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun w : List A => w.length = n) P).symm
  apply Nat.card_congr
  refine e.trans ((Equiv.vectorEquivFin A n).subtypeEquiv ?_)
  intro v
  change P v.val ↔ P (List.ofFn v.get)
  have hv : List.ofFn v.get = v.val := by
    calc
      List.ofFn v.get = v.toList := by
        simpa only [List.Vector.toList_ofFn] using
          congrArg List.Vector.toList (List.Vector.ofFn_get v)
      _ = v.val := by cases v; rfl
  rw [hv]

theorem card_words_succ {A : Type*} [Fintype A] (n : ℕ)
    (P : (Fin (n + 1) → A) → Prop) :
    Nat.card {w : Fin (n + 1) → A // P w} =
      ∑ a : A, Nat.card {v : Fin n → A // P (Fin.cons a v)} := by
  classical
  calc
    _ = Nat.card {p : A × (Fin n → A) // P (Fin.cons p.1 p.2)} :=
      Nat.card_congr ((Fin.consEquiv (fun _ : Fin (n + 1) => A)).symm.subtypeEquiv
        (by intro w; simp [Fin.consEquiv]))
    _ = Nat.card (Σ a : A, {v : Fin n → A // P (Fin.cons a v)}) :=
      Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun a v => P (Fin.cons a v)))
    _ = _ := Nat.card_sigma

noncomputable def suffixCount (s : State) (n : ℕ) : ℕ :=
  Nat.card {w : Fin n → Col // (runFrom s (List.ofFn w)).isSome = true}

lemma suffixCount_zero (s : State) : suffixCount s 0 = 1 := by
  simp [suffixCount, runFrom, Nat.card_eq_fintype_card]

lemma suffixCount_succ (s : State) (n : ℕ) :
    suffixCount s (n + 1) =
      ∑ c : Col, (step s c).elim 0 (fun t => suffixCount t n) := by
  classical
  unfold suffixCount
  rw [card_words_succ]
  apply Finset.sum_congr rfl
  intro c _
  cases h : step s c with
  | none => simp [runFrom, h, Nat.card_eq_fintype_card]
  | some t => simp [runFrom, h]

lemma sum_filterMap {A B : Type*} (L : List A) (f : A → Option B) (g : B → ℕ) :
    ((L.filterMap f).map g).sum = (L.map (fun a => (f a).elim 0 g)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => cases h : f a <;> simp [h, ih]

variable {I : Type*}

theorem suffixCount_eq_paths
    (state : I → State) (succ : I → List I) (accepted : I → ℕ)
    (hstep : ∀ i, allCols.filterMap (step (state i)) = (succ i).map state)
    (haccept : ∀ i, 1 = accepted i) :
    ∀ n i, suffixCount (state i) n = A224258Count.paths succ accepted n i := by
  intro n
  induction n with
  | zero => intro i; exact (suffixCount_zero _).trans (haccept i)
  | succ n ih =>
    intro i
    rw [suffixCount_succ, ← sum_allCols, ← sum_filterMap, hstep, List.map_map]
    change ((succ i).map (fun j => suffixCount (state j) n)).sum = _
    rw [show (fun j => suffixCount (state j) n) =
      A224258Count.paths succ accepted n from funext ih]
    rfl

theorem run_correct (l : List Col) : (run l).isSome = true ↔ GoodList l :=
  (run_correct_spec l).trans (goodList_iff_spec l).symm

theorem a_eq_suffix
    (hcorrect : ∀ l, (run l).isSome = true ↔ GoodList l) (n : ℕ) :
    a n = suffixCount start n := by
  let e : {l : List Col // l.length = n ∧ GoodList l} ≃
      {l : List Col // l.length = n ∧ (runFrom start l).isSome = true} := {
    toFun := fun l => ⟨l.val.reverse, by
      refine ⟨by simpa using l.property.1, ?_⟩
      rw [← run_eq_reverse]
      exact (hcorrect l.val).mpr l.property.2⟩
    invFun := fun l => ⟨l.val.reverse, by
      refine ⟨by simpa using l.property.1, ?_⟩
      apply (hcorrect l.val.reverse).mp
      rw [run_eq_reverse, List.reverse_reverse]
      exact l.property.2⟩
    left_inv := by intro l; apply Subtype.ext; simp
    right_inv := by intro l; apply Subtype.ext; simp }
  calc
    a n = Nat.card {l : List Col // l.length = n ∧ GoodList l} := by
      rw [card_lists]
      exact a_eq_card_words n
    _ = Nat.card {l : List Col // l.length = n ∧
        (runFrom start l).isSome = true} := Nat.card_congr e
    _ = suffixCount start n := by rw [card_lists]; rfl

theorem a_eq_paths
    (hcorrect : ∀ l, (run l).isSome = true ↔ GoodList l)
    (state : I → State) (succ : I → List I) (accepted : I → ℕ) (initial : I)
    (hstep : ∀ i, allCols.filterMap (step (state i)) = (succ i).map state)
    (haccept : ∀ i, 1 = accepted i) (hstart : state initial = start) (n : ℕ) :
    a n = A224258Count.paths succ accepted n initial := by
  rw [a_eq_suffix hcorrect, ← hstart]
  exact suffixCount_eq_paths state succ accepted hstep haccept n initial

end A224258Proof

namespace A224258Table
open A224258Proof
set_option maxHeartbeats 0 in
def codes (i : Fin 3691) : List ℕ :=
  let j := i.val
  (if j<1845 then (if j<922 then (if j<461 then (if j<230 then (if j<115 then (if j<57 then (if j<28 then (if j<14 then (if j<7 then (if j<3 then (if j<1 then [] else (if j<2 then [0] else [1])) else (if j<5 then (if j<4 then [2] else [3]) else (if j<6 then [4] else [5]))) else (if j<10 then (if j<8 then [6] else (if j<9 then [7] else [8])) else (if j<12 then (if j<11 then [9] else [12]) else (if j<13 then [13] else [14])))) else (if j<21 then (if j<17 then (if j<15 then [15] else (if j<16 then [16] else [17])) else (if j<19 then (if j<18 then [18] else [21]) else (if j<20 then [22] else [24]))) else (if j<24 then (if j<22 then [25] else (if j<23 then [26] else [27])) else (if j<26 then (if j<25 then [36] else [39]) else (if j<27 then [40] else [41]))))) else (if j<42 then (if j<35 then (if j<31 then (if j<29 then [42] else (if j<30 then [43] else [44])) else (if j<33 then (if j<32 then [45] else [48]) else (if j<34 then [49] else [51]))) else (if j<38 then (if j<36 then [52] else (if j<37 then [53] else [54])) else (if j<40 then (if j<39 then [63] else [66]) else (if j<41 then [67] else [72])))) else (if j<49 then (if j<45 then (if j<43 then [75] else (if j<44 then [76] else [78])) else (if j<47 then (if j<46 then [79] else [80]) else (if j<48 then [0, 0] else [0, 1]))) else (if j<53 then (if j<51 then (if j<50 then [1, 1] else [0, 2]) else (if j<52 then [1, 2] else [2, 2])) else (if j<55 then (if j<54 then [0, 3] else [3, 3]) else (if j<56 then [0, 4] else [1, 4])))))) else (if j<86 then (if j<71 then (if j<64 then (if j<60 then (if j<58 then [3, 4] else (if j<59 then [4, 4] else [0, 5])) else (if j<62 then (if j<61 then [1, 5] else [2, 5]) else (if j<63 then [3, 5] else [4, 5]))) else (if j<67 then (if j<65 then [5, 5] else (if j<66 then [0, 6] else [3, 6])) else (if j<69 then (if j<68 then [6, 6] else [0, 7]) else (if j<70 then [1, 7] else [3, 7])))) else (if j<78 then (if j<74 then (if j<72 then [4, 7] else (if j<73 then [6, 7] else [7, 7])) else (if j<76 then (if j<75 then [0, 8] else [1, 8]) else (if j<77 then [2, 8] else [3, 8]))) else (if j<82 then (if j<80 then (if j<79 then [4, 8] else [5, 8]) else (if j<81 then [6, 8] else [7, 8])) else (if j<84 then (if j<83 then [8, 8] else [0, 9]) else (if j<85 then [9, 9] else [0, 12]))))) else (if j<100 then (if j<93 then (if j<89 then (if j<87 then [3, 12] else (if j<88 then [9, 12] else [12, 12])) else (if j<91 then (if j<90 then [0, 13] else [1, 13]) else (if j<92 then [3, 13] else [4, 13]))) else (if j<96 then (if j<94 then [9, 13] else (if j<95 then [12, 13] else [13, 13])) else (if j<98 then (if j<97 then [0, 14] else [1, 14]) else (if j<99 then [2, 14] else [3, 14])))) else (if j<107 then (if j<103 then (if j<101 then [4, 14] else (if j<102 then [5, 14] else [9, 14])) else (if j<105 then (if j<104 then [12, 14] else [13, 14]) else (if j<106 then [14, 14] else [0, 15]))) else (if j<111 then (if j<109 then (if j<108 then [3, 15] else [6, 15]) else (if j<110 then [9, 15] else [12, 15])) else (if j<113 then (if j<112 then [15, 15] else [0, 16]) else (if j<114 then [1, 16] else [3, 16]))))))) else (if j<172 then (if j<143 then (if j<129 then (if j<122 then (if j<118 then (if j<116 then [4, 16] else (if j<117 then [6, 16] else [7, 16])) else (if j<120 then (if j<119 then [9, 16] else [12, 16]) else (if j<121 then [13, 16] else [15, 16]))) else (if j<125 then (if j<123 then [16, 16] else (if j<124 then [0, 17] else [1, 17])) else (if j<127 then (if j<126 then [2, 17] else [3, 17]) else (if j<128 then [4, 17] else [5, 17])))) else (if j<136 then (if j<132 then (if j<130 then [6, 17] else (if j<131 then [7, 17] else [8, 17])) else (if j<134 then (if j<133 then [9, 17] else [12, 17]) else (if j<135 then [13, 17] else [14, 17]))) else (if j<139 then (if j<137 then [15, 17] else (if j<138 then [16, 17] else [17, 17])) else (if j<141 then (if j<140 then [0, 18] else [9, 18]) else (if j<142 then [18, 18] else [0, 21]))))) else (if j<157 then (if j<150 then (if j<146 then (if j<144 then [3, 21] else (if j<145 then [9, 21] else [12, 21])) else (if j<148 then (if j<147 then [18, 21] else [21, 21]) else (if j<149 then [0, 22] else [1, 22]))) else (if j<153 then (if j<151 then [3, 22] else (if j<152 then [4, 22] else [9, 22])) else (if j<155 then (if j<154 then [12, 22] else [13, 22]) else (if j<156 then [18, 22] else [21, 22])))) else (if j<164 then (if j<160 then (if j<158 then [22, 22] else (if j<159 then [0, 24] else [3, 24])) else (if j<162 then (if j<161 then [6, 24] else [9, 24]) else (if j<163 then [12, 24] else [15, 24]))) else (if j<168 then (if j<166 then (if j<165 then [18, 24] else [21, 24]) else (if j<167 then [24, 24] else [0, 25])) else (if j<170 then (if j<169 then [1, 25] else [3, 25]) else (if j<171 then [4, 25] else [6, 25])))))) else (if j<201 then (if j<186 then (if j<179 then (if j<175 then (if j<173 then [7, 25] else (if j<174 then [9, 25] else [12, 25])) else (if j<177 then (if j<176 then [13, 25] else [15, 25]) else (if j<178 then [16, 25] else [18, 25]))) else (if j<182 then (if j<180 then [21, 25] else (if j<181 then [22, 25] else [24, 25])) else (if j<184 then (if j<183 then [25, 25] else [0, 26]) else (if j<185 then [1, 26] else [2, 26])))) else (if j<193 then (if j<189 then (if j<187 then [3, 26] else (if j<188 then [4, 26] else [5, 26])) else (if j<191 then (if j<190 then [6, 26] else [7, 26]) else (if j<192 then [8, 26] else [9, 26]))) else (if j<197 then (if j<195 then (if j<194 then [12, 26] else [13, 26]) else (if j<196 then [14, 26] else [15, 26])) else (if j<199 then (if j<198 then [16, 26] else [17, 26]) else (if j<200 then [18, 26] else [21, 26]))))) else (if j<215 then (if j<208 then (if j<204 then (if j<202 then [22, 26] else (if j<203 then [24, 26] else [25, 26])) else (if j<206 then (if j<205 then [26, 26] else [0, 27]) else (if j<207 then [27, 27] else [0, 36]))) else (if j<211 then (if j<209 then [9, 36] else (if j<210 then [27, 36] else [36, 36])) else (if j<213 then (if j<212 then [0, 39] else [3, 39]) else (if j<214 then [9, 39] else [12, 39])))) else (if j<222 then (if j<218 then (if j<216 then [27, 39] else (if j<217 then [36, 39] else [39, 39])) else (if j<220 then (if j<219 then [0, 40] else [1, 40]) else (if j<221 then [3, 40] else [4, 40]))) else (if j<226 then (if j<224 then (if j<223 then [9, 40] else [12, 40]) else (if j<225 then [13, 40] else [27, 40])) else (if j<228 then (if j<227 then [36, 40] else [39, 40]) else (if j<229 then [40, 40] else [0, 41])))))))) else (if j<345 then (if j<287 then (if j<258 then (if j<244 then (if j<237 then (if j<233 then (if j<231 then [1, 41] else (if j<232 then [2, 41] else [3, 41])) else (if j<235 then (if j<234 then [4, 41] else [5, 41]) else (if j<236 then [9, 41] else [12, 41]))) else (if j<240 then (if j<238 then [13, 41] else (if j<239 then [14, 41] else [27, 41])) else (if j<242 then (if j<241 then [36, 41] else [39, 41]) else (if j<243 then [40, 41] else [41, 41])))) else (if j<251 then (if j<247 then (if j<245 then [0, 42] else (if j<246 then [3, 42] else [6, 42])) else (if j<249 then (if j<248 then [9, 42] else [12, 42]) else (if j<250 then [15, 42] else [27, 42]))) else (if j<254 then (if j<252 then [36, 42] else (if j<253 then [39, 42] else [42, 42])) else (if j<256 then (if j<255 then [0, 43] else [1, 43]) else (if j<257 then [3, 43] else [4, 43]))))) else (if j<272 then (if j<265 then (if j<261 then (if j<259 then [6, 43] else (if j<260 then [7, 43] else [9, 43])) else (if j<263 then (if j<262 then [12, 43] else [13, 43]) else (if j<264 then [15, 43] else [16, 43]))) else (if j<268 then (if j<266 then [27, 43] else (if j<267 then [36, 43] else [39, 43])) else (if j<270 then (if j<269 then [40, 43] else [42, 43]) else (if j<271 then [43, 43] else [0, 44])))) else (if j<279 then (if j<275 then (if j<273 then [1, 44] else (if j<274 then [2, 44] else [3, 44])) else (if j<277 then (if j<276 then [4, 44] else [5, 44]) else (if j<278 then [6, 44] else [7, 44]))) else (if j<283 then (if j<281 then (if j<280 then [8, 44] else [9, 44]) else (if j<282 then [12, 44] else [13, 44])) else (if j<285 then (if j<284 then [14, 44] else [15, 44]) else (if j<286 then [16, 44] else [17, 44])))))) else (if j<316 then (if j<301 then (if j<294 then (if j<290 then (if j<288 then [27, 44] else (if j<289 then [36, 44] else [39, 44])) else (if j<292 then (if j<291 then [40, 44] else [41, 44]) else (if j<293 then [42, 44] else [43, 44]))) else (if j<297 then (if j<295 then [44, 44] else (if j<296 then [0, 45] else [9, 45])) else (if j<299 then (if j<298 then [18, 45] else [27, 45]) else (if j<300 then [36, 45] else [45, 45])))) else (if j<308 then (if j<304 then (if j<302 then [0, 48] else (if j<303 then [3, 48] else [9, 48])) else (if j<306 then (if j<305 then [12, 48] else [18, 48]) else (if j<307 then [21, 48] else [27, 48]))) else (if j<312 then (if j<310 then (if j<309 then [36, 48] else [39, 48]) else (if j<311 then [45, 48] else [48, 48])) else (if j<314 then (if j<313 then [0, 49] else [1, 49]) else (if j<315 then [3, 49] else [4, 49]))))) else (if j<330 then (if j<323 then (if j<319 then (if j<317 then [9, 49] else (if j<318 then [12, 49] else [13, 49])) else (if j<321 then (if j<320 then [18, 49] else [21, 49]) else (if j<322 then [22, 49] else [27, 49]))) else (if j<326 then (if j<324 then [36, 49] else (if j<325 then [39, 49] else [40, 49])) else (if j<328 then (if j<327 then [45, 49] else [48, 49]) else (if j<329 then [49, 49] else [0, 51])))) else (if j<337 then (if j<333 then (if j<331 then [3, 51] else (if j<332 then [6, 51] else [9, 51])) else (if j<335 then (if j<334 then [12, 51] else [15, 51]) else (if j<336 then [18, 51] else [21, 51]))) else (if j<341 then (if j<339 then (if j<338 then [24, 51] else [27, 51]) else (if j<340 then [36, 51] else [39, 51])) else (if j<343 then (if j<342 then [42, 51] else [45, 51]) else (if j<344 then [48, 51] else [51, 51]))))))) else (if j<403 then (if j<374 then (if j<359 then (if j<352 then (if j<348 then (if j<346 then [0, 52] else (if j<347 then [1, 52] else [3, 52])) else (if j<350 then (if j<349 then [4, 52] else [6, 52]) else (if j<351 then [7, 52] else [9, 52]))) else (if j<355 then (if j<353 then [12, 52] else (if j<354 then [13, 52] else [15, 52])) else (if j<357 then (if j<356 then [16, 52] else [18, 52]) else (if j<358 then [21, 52] else [22, 52])))) else (if j<366 then (if j<362 then (if j<360 then [24, 52] else (if j<361 then [25, 52] else [27, 52])) else (if j<364 then (if j<363 then [36, 52] else [39, 52]) else (if j<365 then [40, 52] else [42, 52]))) else (if j<370 then (if j<368 then (if j<367 then [43, 52] else [45, 52]) else (if j<369 then [48, 52] else [49, 52])) else (if j<372 then (if j<371 then [51, 52] else [52, 52]) else (if j<373 then [0, 53] else [1, 53]))))) else (if j<388 then (if j<381 then (if j<377 then (if j<375 then [2, 53] else (if j<376 then [3, 53] else [4, 53])) else (if j<379 then (if j<378 then [5, 53] else [6, 53]) else (if j<380 then [7, 53] else [8, 53]))) else (if j<384 then (if j<382 then [9, 53] else (if j<383 then [12, 53] else [13, 53])) else (if j<386 then (if j<385 then [14, 53] else [15, 53]) else (if j<387 then [16, 53] else [17, 53])))) else (if j<395 then (if j<391 then (if j<389 then [18, 53] else (if j<390 then [21, 53] else [22, 53])) else (if j<393 then (if j<392 then [24, 53] else [25, 53]) else (if j<394 then [26, 53] else [27, 53]))) else (if j<399 then (if j<397 then (if j<396 then [36, 53] else [39, 53]) else (if j<398 then [40, 53] else [41, 53])) else (if j<401 then (if j<400 then [42, 53] else [43, 53]) else (if j<402 then [44, 53] else [45, 53])))))) else (if j<432 then (if j<417 then (if j<410 then (if j<406 then (if j<404 then [48, 53] else (if j<405 then [49, 53] else [51, 53])) else (if j<408 then (if j<407 then [52, 53] else [53, 53]) else (if j<409 then [0, 54] else [27, 54]))) else (if j<413 then (if j<411 then [54, 54] else (if j<412 then [0, 63] else [9, 63])) else (if j<415 then (if j<414 then [27, 63] else [36, 63]) else (if j<416 then [54, 63] else [63, 63])))) else (if j<424 then (if j<420 then (if j<418 then [0, 66] else (if j<419 then [3, 66] else [9, 66])) else (if j<422 then (if j<421 then [12, 66] else [27, 66]) else (if j<423 then [36, 66] else [39, 66]))) else (if j<428 then (if j<426 then (if j<425 then [54, 66] else [63, 66]) else (if j<427 then [66, 66] else [0, 67])) else (if j<430 then (if j<429 then [1, 67] else [3, 67]) else (if j<431 then [4, 67] else [9, 67]))))) else (if j<446 then (if j<439 then (if j<435 then (if j<433 then [12, 67] else (if j<434 then [13, 67] else [27, 67])) else (if j<437 then (if j<436 then [36, 67] else [39, 67]) else (if j<438 then [40, 67] else [54, 67]))) else (if j<442 then (if j<440 then [63, 67] else (if j<441 then [66, 67] else [67, 67])) else (if j<444 then (if j<443 then [0, 72] else [9, 72]) else (if j<445 then [18, 72] else [27, 72])))) else (if j<453 then (if j<449 then (if j<447 then [36, 72] else (if j<448 then [45, 72] else [54, 72])) else (if j<451 then (if j<450 then [63, 72] else [72, 72]) else (if j<452 then [0, 75] else [3, 75]))) else (if j<457 then (if j<455 then (if j<454 then [9, 75] else [12, 75]) else (if j<456 then [18, 75] else [21, 75])) else (if j<459 then (if j<458 then [27, 75] else [36, 75]) else (if j<460 then [39, 75] else [45, 75]))))))))) else (if j<691 then (if j<576 then (if j<518 then (if j<489 then (if j<475 then (if j<468 then (if j<464 then (if j<462 then [48, 75] else (if j<463 then [54, 75] else [63, 75])) else (if j<466 then (if j<465 then [66, 75] else [72, 75]) else (if j<467 then [75, 75] else [0, 76]))) else (if j<471 then (if j<469 then [1, 76] else (if j<470 then [3, 76] else [4, 76])) else (if j<473 then (if j<472 then [9, 76] else [12, 76]) else (if j<474 then [13, 76] else [18, 76])))) else (if j<482 then (if j<478 then (if j<476 then [21, 76] else (if j<477 then [22, 76] else [27, 76])) else (if j<480 then (if j<479 then [36, 76] else [39, 76]) else (if j<481 then [40, 76] else [45, 76]))) else (if j<485 then (if j<483 then [48, 76] else (if j<484 then [49, 76] else [54, 76])) else (if j<487 then (if j<486 then [63, 76] else [66, 76]) else (if j<488 then [67, 76] else [72, 76]))))) else (if j<503 then (if j<496 then (if j<492 then (if j<490 then [75, 76] else (if j<491 then [76, 76] else [0, 78])) else (if j<494 then (if j<493 then [3, 78] else [6, 78]) else (if j<495 then [9, 78] else [12, 78]))) else (if j<499 then (if j<497 then [15, 78] else (if j<498 then [18, 78] else [21, 78])) else (if j<501 then (if j<500 then [24, 78] else [27, 78]) else (if j<502 then [36, 78] else [39, 78])))) else (if j<510 then (if j<506 then (if j<504 then [42, 78] else (if j<505 then [45, 78] else [48, 78])) else (if j<508 then (if j<507 then [51, 78] else [54, 78]) else (if j<509 then [63, 78] else [66, 78]))) else (if j<514 then (if j<512 then (if j<511 then [72, 78] else [75, 78]) else (if j<513 then [78, 78] else [0, 79])) else (if j<516 then (if j<515 then [1, 79] else [3, 79]) else (if j<517 then [4, 79] else [6, 79])))))) else (if j<547 then (if j<532 then (if j<525 then (if j<521 then (if j<519 then [7, 79] else (if j<520 then [9, 79] else [12, 79])) else (if j<523 then (if j<522 then [13, 79] else [15, 79]) else (if j<524 then [16, 79] else [18, 79]))) else (if j<528 then (if j<526 then [21, 79] else (if j<527 then [22, 79] else [24, 79])) else (if j<530 then (if j<529 then [25, 79] else [27, 79]) else (if j<531 then [36, 79] else [39, 79])))) else (if j<539 then (if j<535 then (if j<533 then [40, 79] else (if j<534 then [42, 79] else [43, 79])) else (if j<537 then (if j<536 then [45, 79] else [48, 79]) else (if j<538 then [49, 79] else [51, 79]))) else (if j<543 then (if j<541 then (if j<540 then [52, 79] else [54, 79]) else (if j<542 then [63, 79] else [66, 79])) else (if j<545 then (if j<544 then [67, 79] else [72, 79]) else (if j<546 then [75, 79] else [76, 79]))))) else (if j<561 then (if j<554 then (if j<550 then (if j<548 then [78, 79] else (if j<549 then [79, 79] else [0, 80])) else (if j<552 then (if j<551 then [1, 80] else [2, 80]) else (if j<553 then [3, 80] else [4, 80]))) else (if j<557 then (if j<555 then [5, 80] else (if j<556 then [6, 80] else [7, 80])) else (if j<559 then (if j<558 then [8, 80] else [9, 80]) else (if j<560 then [12, 80] else [13, 80])))) else (if j<568 then (if j<564 then (if j<562 then [14, 80] else (if j<563 then [15, 80] else [16, 80])) else (if j<566 then (if j<565 then [17, 80] else [18, 80]) else (if j<567 then [21, 80] else [22, 80]))) else (if j<572 then (if j<570 then (if j<569 then [24, 80] else [25, 80]) else (if j<571 then [26, 80] else [27, 80])) else (if j<574 then (if j<573 then [36, 80] else [39, 80]) else (if j<575 then [40, 80] else [41, 80]))))))) else (if j<633 then (if j<604 then (if j<590 then (if j<583 then (if j<579 then (if j<577 then [42, 80] else (if j<578 then [43, 80] else [44, 80])) else (if j<581 then (if j<580 then [45, 80] else [48, 80]) else (if j<582 then [49, 80] else [51, 80]))) else (if j<586 then (if j<584 then [52, 80] else (if j<585 then [53, 80] else [54, 80])) else (if j<588 then (if j<587 then [63, 80] else [66, 80]) else (if j<589 then [67, 80] else [72, 80])))) else (if j<597 then (if j<593 then (if j<591 then [75, 80] else (if j<592 then [76, 80] else [78, 80])) else (if j<595 then (if j<594 then [79, 80] else [80, 80]) else (if j<596 then [0, 0, 0] else [0, 0, 1]))) else (if j<600 then (if j<598 then [0, 1, 1] else (if j<599 then [1, 1, 1] else [0, 0, 2])) else (if j<602 then (if j<601 then [0, 1, 2] else [1, 1, 2]) else (if j<603 then [0, 2, 2] else [1, 2, 2]))))) else (if j<618 then (if j<611 then (if j<607 then (if j<605 then [2, 2, 2] else (if j<606 then [0, 0, 3] else [0, 3, 3])) else (if j<609 then (if j<608 then [3, 3, 3] else [0, 0, 4]) else (if j<610 then [0, 1, 4] else [1, 1, 4]))) else (if j<614 then (if j<612 then [0, 3, 4] else (if j<613 then [3, 3, 4] else [0, 4, 4])) else (if j<616 then (if j<615 then [1, 4, 4] else [3, 4, 4]) else (if j<617 then [4, 4, 4] else [0, 0, 5])))) else (if j<625 then (if j<621 then (if j<619 then [0, 1, 5] else (if j<620 then [1, 1, 5] else [0, 2, 5])) else (if j<623 then (if j<622 then [1, 2, 5] else [2, 2, 5]) else (if j<624 then [0, 3, 5] else [3, 3, 5]))) else (if j<629 then (if j<627 then (if j<626 then [0, 4, 5] else [1, 4, 5]) else (if j<628 then [3, 4, 5] else [4, 4, 5])) else (if j<631 then (if j<630 then [0, 5, 5] else [1, 5, 5]) else (if j<632 then [2, 5, 5] else [3, 5, 5])))))) else (if j<662 then (if j<647 then (if j<640 then (if j<636 then (if j<634 then [4, 5, 5] else (if j<635 then [5, 5, 5] else [0, 0, 6])) else (if j<638 then (if j<637 then [0, 3, 6] else [3, 3, 6]) else (if j<639 then [0, 6, 6] else [3, 6, 6]))) else (if j<643 then (if j<641 then [6, 6, 6] else (if j<642 then [0, 0, 7] else [0, 1, 7])) else (if j<645 then (if j<644 then [1, 1, 7] else [0, 3, 7]) else (if j<646 then [3, 3, 7] else [0, 4, 7])))) else (if j<654 then (if j<650 then (if j<648 then [1, 4, 7] else (if j<649 then [3, 4, 7] else [4, 4, 7])) else (if j<652 then (if j<651 then [0, 6, 7] else [3, 6, 7]) else (if j<653 then [6, 6, 7] else [0, 7, 7]))) else (if j<658 then (if j<656 then (if j<655 then [1, 7, 7] else [3, 7, 7]) else (if j<657 then [4, 7, 7] else [6, 7, 7])) else (if j<660 then (if j<659 then [7, 7, 7] else [0, 0, 8]) else (if j<661 then [0, 1, 8] else [1, 1, 8]))))) else (if j<676 then (if j<669 then (if j<665 then (if j<663 then [0, 2, 8] else (if j<664 then [1, 2, 8] else [2, 2, 8])) else (if j<667 then (if j<666 then [0, 3, 8] else [3, 3, 8]) else (if j<668 then [0, 4, 8] else [1, 4, 8]))) else (if j<672 then (if j<670 then [3, 4, 8] else (if j<671 then [4, 4, 8] else [0, 5, 8])) else (if j<674 then (if j<673 then [1, 5, 8] else [2, 5, 8]) else (if j<675 then [3, 5, 8] else [4, 5, 8])))) else (if j<683 then (if j<679 then (if j<677 then [5, 5, 8] else (if j<678 then [0, 6, 8] else [3, 6, 8])) else (if j<681 then (if j<680 then [6, 6, 8] else [0, 7, 8]) else (if j<682 then [1, 7, 8] else [3, 7, 8]))) else (if j<687 then (if j<685 then (if j<684 then [4, 7, 8] else [6, 7, 8]) else (if j<686 then [7, 7, 8] else [0, 8, 8])) else (if j<689 then (if j<688 then [1, 8, 8] else [2, 8, 8]) else (if j<690 then [3, 8, 8] else [4, 8, 8])))))))) else (if j<806 then (if j<748 then (if j<719 then (if j<705 then (if j<698 then (if j<694 then (if j<692 then [5, 8, 8] else (if j<693 then [6, 8, 8] else [7, 8, 8])) else (if j<696 then (if j<695 then [8, 8, 8] else [0, 0, 9]) else (if j<697 then [0, 9, 9] else [9, 9, 9]))) else (if j<701 then (if j<699 then [0, 0, 12] else (if j<700 then [0, 3, 12] else [3, 3, 12])) else (if j<703 then (if j<702 then [0, 9, 12] else [9, 9, 12]) else (if j<704 then [0, 12, 12] else [3, 12, 12])))) else (if j<712 then (if j<708 then (if j<706 then [9, 12, 12] else (if j<707 then [12, 12, 12] else [0, 0, 13])) else (if j<710 then (if j<709 then [0, 1, 13] else [0, 3, 13]) else (if j<711 then [3, 3, 13] else [0, 4, 13]))) else (if j<715 then (if j<713 then [1, 4, 13] else (if j<714 then [3, 4, 13] else [4, 4, 13])) else (if j<717 then (if j<716 then [0, 9, 13] else [0, 12, 13]) else (if j<718 then [3, 12, 13] else [9, 12, 13]))))) else (if j<733 then (if j<726 then (if j<722 then (if j<720 then [12, 12, 13] else (if j<721 then [0, 13, 13] else [1, 13, 13])) else (if j<724 then (if j<723 then [3, 13, 13] else [4, 13, 13]) else (if j<725 then [9, 13, 13] else [12, 13, 13]))) else (if j<729 then (if j<727 then [13, 13, 13] else (if j<728 then [0, 0, 14] else [0, 1, 14])) else (if j<731 then (if j<730 then [0, 2, 14] else [0, 3, 14]) else (if j<732 then [3, 3, 14] else [0, 4, 14])))) else (if j<740 then (if j<736 then (if j<734 then [1, 4, 14] else (if j<735 then [3, 4, 14] else [4, 4, 14])) else (if j<738 then (if j<737 then [0, 5, 14] else [1, 5, 14]) else (if j<739 then [2, 5, 14] else [3, 5, 14]))) else (if j<744 then (if j<742 then (if j<741 then [4, 5, 14] else [5, 5, 14]) else (if j<743 then [0, 9, 14] else [0, 12, 14])) else (if j<746 then (if j<745 then [3, 12, 14] else [9, 12, 14]) else (if j<747 then [12, 12, 14] else [0, 13, 14])))))) else (if j<777 then (if j<762 then (if j<755 then (if j<751 then (if j<749 then [1, 13, 14] else (if j<750 then [3, 13, 14] else [4, 13, 14])) else (if j<753 then (if j<752 then [9, 13, 14] else [12, 13, 14]) else (if j<754 then [13, 13, 14] else [0, 14, 14]))) else (if j<758 then (if j<756 then [1, 14, 14] else (if j<757 then [2, 14, 14] else [3, 14, 14])) else (if j<760 then (if j<759 then [4, 14, 14] else [5, 14, 14]) else (if j<761 then [9, 14, 14] else [12, 14, 14])))) else (if j<769 then (if j<765 then (if j<763 then [13, 14, 14] else (if j<764 then [14, 14, 14] else [0, 0, 15])) else (if j<767 then (if j<766 then [0, 3, 15] else [3, 3, 15]) else (if j<768 then [0, 6, 15] else [3, 6, 15]))) else (if j<773 then (if j<771 then (if j<770 then [6, 6, 15] else [0, 9, 15]) else (if j<772 then [9, 9, 15] else [0, 12, 15])) else (if j<775 then (if j<774 then [3, 12, 15] else [9, 12, 15]) else (if j<776 then [12, 12, 15] else [0, 15, 15]))))) else (if j<791 then (if j<784 then (if j<780 then (if j<778 then [3, 15, 15] else (if j<779 then [6, 15, 15] else [9, 15, 15])) else (if j<782 then (if j<781 then [12, 15, 15] else [15, 15, 15]) else (if j<783 then [0, 0, 16] else [0, 1, 16]))) else (if j<787 then (if j<785 then [0, 3, 16] else (if j<786 then [3, 3, 16] else [0, 4, 16])) else (if j<789 then (if j<788 then [1, 4, 16] else [3, 4, 16]) else (if j<790 then [4, 4, 16] else [0, 6, 16])))) else (if j<798 then (if j<794 then (if j<792 then [3, 6, 16] else (if j<793 then [6, 6, 16] else [0, 7, 16])) else (if j<796 then (if j<795 then [1, 7, 16] else [3, 7, 16]) else (if j<797 then [4, 7, 16] else [6, 7, 16]))) else (if j<802 then (if j<800 then (if j<799 then [7, 7, 16] else [0, 9, 16]) else (if j<801 then [0, 12, 16] else [3, 12, 16])) else (if j<804 then (if j<803 then [9, 12, 16] else [12, 12, 16]) else (if j<805 then [0, 13, 16] else [1, 13, 16]))))))) else (if j<864 then (if j<835 then (if j<820 then (if j<813 then (if j<809 then (if j<807 then [3, 13, 16] else (if j<808 then [4, 13, 16] else [9, 13, 16])) else (if j<811 then (if j<810 then [12, 13, 16] else [13, 13, 16]) else (if j<812 then [0, 15, 16] else [3, 15, 16]))) else (if j<816 then (if j<814 then [6, 15, 16] else (if j<815 then [9, 15, 16] else [12, 15, 16])) else (if j<818 then (if j<817 then [15, 15, 16] else [0, 16, 16]) else (if j<819 then [1, 16, 16] else [3, 16, 16])))) else (if j<827 then (if j<823 then (if j<821 then [4, 16, 16] else (if j<822 then [6, 16, 16] else [7, 16, 16])) else (if j<825 then (if j<824 then [9, 16, 16] else [12, 16, 16]) else (if j<826 then [13, 16, 16] else [15, 16, 16]))) else (if j<831 then (if j<829 then (if j<828 then [16, 16, 16] else [0, 0, 17]) else (if j<830 then [0, 1, 17] else [0, 2, 17])) else (if j<833 then (if j<832 then [0, 3, 17] else [3, 3, 17]) else (if j<834 then [0, 4, 17] else [1, 4, 17]))))) else (if j<849 then (if j<842 then (if j<838 then (if j<836 then [3, 4, 17] else (if j<837 then [4, 4, 17] else [0, 5, 17])) else (if j<840 then (if j<839 then [1, 5, 17] else [2, 5, 17]) else (if j<841 then [3, 5, 17] else [4, 5, 17]))) else (if j<845 then (if j<843 then [5, 5, 17] else (if j<844 then [0, 6, 17] else [3, 6, 17])) else (if j<847 then (if j<846 then [6, 6, 17] else [0, 7, 17]) else (if j<848 then [1, 7, 17] else [3, 7, 17])))) else (if j<856 then (if j<852 then (if j<850 then [4, 7, 17] else (if j<851 then [6, 7, 17] else [7, 7, 17])) else (if j<854 then (if j<853 then [0, 8, 17] else [1, 8, 17]) else (if j<855 then [2, 8, 17] else [3, 8, 17]))) else (if j<860 then (if j<858 then (if j<857 then [4, 8, 17] else [5, 8, 17]) else (if j<859 then [6, 8, 17] else [7, 8, 17])) else (if j<862 then (if j<861 then [8, 8, 17] else [0, 9, 17]) else (if j<863 then [0, 12, 17] else [3, 12, 17])))))) else (if j<893 then (if j<878 then (if j<871 then (if j<867 then (if j<865 then [9, 12, 17] else (if j<866 then [12, 12, 17] else [0, 13, 17])) else (if j<869 then (if j<868 then [1, 13, 17] else [3, 13, 17]) else (if j<870 then [4, 13, 17] else [9, 13, 17]))) else (if j<874 then (if j<872 then [12, 13, 17] else (if j<873 then [13, 13, 17] else [0, 14, 17])) else (if j<876 then (if j<875 then [1, 14, 17] else [2, 14, 17]) else (if j<877 then [3, 14, 17] else [4, 14, 17])))) else (if j<885 then (if j<881 then (if j<879 then [5, 14, 17] else (if j<880 then [9, 14, 17] else [12, 14, 17])) else (if j<883 then (if j<882 then [13, 14, 17] else [14, 14, 17]) else (if j<884 then [0, 15, 17] else [3, 15, 17]))) else (if j<889 then (if j<887 then (if j<886 then [6, 15, 17] else [9, 15, 17]) else (if j<888 then [12, 15, 17] else [15, 15, 17])) else (if j<891 then (if j<890 then [0, 16, 17] else [1, 16, 17]) else (if j<892 then [3, 16, 17] else [4, 16, 17]))))) else (if j<907 then (if j<900 then (if j<896 then (if j<894 then [6, 16, 17] else (if j<895 then [7, 16, 17] else [9, 16, 17])) else (if j<898 then (if j<897 then [12, 16, 17] else [13, 16, 17]) else (if j<899 then [15, 16, 17] else [16, 16, 17]))) else (if j<903 then (if j<901 then [0, 17, 17] else (if j<902 then [1, 17, 17] else [2, 17, 17])) else (if j<905 then (if j<904 then [3, 17, 17] else [4, 17, 17]) else (if j<906 then [5, 17, 17] else [6, 17, 17])))) else (if j<914 then (if j<910 then (if j<908 then [7, 17, 17] else (if j<909 then [8, 17, 17] else [9, 17, 17])) else (if j<912 then (if j<911 then [12, 17, 17] else [13, 17, 17]) else (if j<913 then [14, 17, 17] else [15, 17, 17]))) else (if j<918 then (if j<916 then (if j<915 then [16, 17, 17] else [17, 17, 17]) else (if j<917 then [0, 0, 18] else [0, 9, 18])) else (if j<920 then (if j<919 then [9, 9, 18] else [0, 18, 18]) else (if j<921 then [9, 18, 18] else [18, 18, 18])))))))))) else (if j<1383 then (if j<1152 then (if j<1037 then (if j<979 then (if j<950 then (if j<936 then (if j<929 then (if j<925 then (if j<923 then [0, 0, 21] else (if j<924 then [0, 3, 21] else [3, 3, 21])) else (if j<927 then (if j<926 then [0, 9, 21] else [9, 9, 21]) else (if j<928 then [0, 12, 21] else [3, 12, 21]))) else (if j<932 then (if j<930 then [9, 12, 21] else (if j<931 then [12, 12, 21] else [0, 18, 21])) else (if j<934 then (if j<933 then [9, 18, 21] else [18, 18, 21]) else (if j<935 then [0, 21, 21] else [3, 21, 21])))) else (if j<943 then (if j<939 then (if j<937 then [9, 21, 21] else (if j<938 then [12, 21, 21] else [18, 21, 21])) else (if j<941 then (if j<940 then [21, 21, 21] else [0, 0, 22]) else (if j<942 then [0, 1, 22] else [0, 3, 22]))) else (if j<946 then (if j<944 then [3, 3, 22] else (if j<945 then [0, 4, 22] else [1, 4, 22])) else (if j<948 then (if j<947 then [3, 4, 22] else [4, 4, 22]) else (if j<949 then [0, 9, 22] else [0, 12, 22]))))) else (if j<964 then (if j<957 then (if j<953 then (if j<951 then [3, 12, 22] else (if j<952 then [9, 12, 22] else [12, 12, 22])) else (if j<955 then (if j<954 then [0, 13, 22] else [1, 13, 22]) else (if j<956 then [3, 13, 22] else [4, 13, 22]))) else (if j<960 then (if j<958 then [9, 13, 22] else (if j<959 then [12, 13, 22] else [13, 13, 22])) else (if j<962 then (if j<961 then [0, 18, 22] else [0, 21, 22]) else (if j<963 then [3, 21, 22] else [9, 21, 22])))) else (if j<971 then (if j<967 then (if j<965 then [12, 21, 22] else (if j<966 then [18, 21, 22] else [21, 21, 22])) else (if j<969 then (if j<968 then [0, 22, 22] else [1, 22, 22]) else (if j<970 then [3, 22, 22] else [4, 22, 22]))) else (if j<975 then (if j<973 then (if j<972 then [9, 22, 22] else [12, 22, 22]) else (if j<974 then [13, 22, 22] else [18, 22, 22])) else (if j<977 then (if j<976 then [21, 22, 22] else [22, 22, 22]) else (if j<978 then [0, 0, 24] else [0, 3, 24])))))) else (if j<1008 then (if j<993 then (if j<986 then (if j<982 then (if j<980 then [3, 3, 24] else (if j<981 then [0, 6, 24] else [3, 6, 24])) else (if j<984 then (if j<983 then [6, 6, 24] else [0, 9, 24]) else (if j<985 then [9, 9, 24] else [0, 12, 24]))) else (if j<989 then (if j<987 then [3, 12, 24] else (if j<988 then [9, 12, 24] else [12, 12, 24])) else (if j<991 then (if j<990 then [0, 15, 24] else [3, 15, 24]) else (if j<992 then [6, 15, 24] else [9, 15, 24])))) else (if j<1000 then (if j<996 then (if j<994 then [12, 15, 24] else (if j<995 then [15, 15, 24] else [0, 18, 24])) else (if j<998 then (if j<997 then [9, 18, 24] else [18, 18, 24]) else (if j<999 then [0, 21, 24] else [3, 21, 24]))) else (if j<1004 then (if j<1002 then (if j<1001 then [9, 21, 24] else [12, 21, 24]) else (if j<1003 then [18, 21, 24] else [21, 21, 24])) else (if j<1006 then (if j<1005 then [0, 24, 24] else [3, 24, 24]) else (if j<1007 then [6, 24, 24] else [9, 24, 24]))))) else (if j<1022 then (if j<1015 then (if j<1011 then (if j<1009 then [12, 24, 24] else (if j<1010 then [15, 24, 24] else [18, 24, 24])) else (if j<1013 then (if j<1012 then [21, 24, 24] else [24, 24, 24]) else (if j<1014 then [0, 0, 25] else [0, 1, 25]))) else (if j<1018 then (if j<1016 then [0, 3, 25] else (if j<1017 then [3, 3, 25] else [0, 4, 25])) else (if j<1020 then (if j<1019 then [1, 4, 25] else [3, 4, 25]) else (if j<1021 then [4, 4, 25] else [0, 6, 25])))) else (if j<1029 then (if j<1025 then (if j<1023 then [3, 6, 25] else (if j<1024 then [6, 6, 25] else [0, 7, 25])) else (if j<1027 then (if j<1026 then [1, 7, 25] else [3, 7, 25]) else (if j<1028 then [4, 7, 25] else [6, 7, 25]))) else (if j<1033 then (if j<1031 then (if j<1030 then [7, 7, 25] else [0, 9, 25]) else (if j<1032 then [0, 12, 25] else [3, 12, 25])) else (if j<1035 then (if j<1034 then [9, 12, 25] else [12, 12, 25]) else (if j<1036 then [0, 13, 25] else [1, 13, 25]))))))) else (if j<1094 then (if j<1065 then (if j<1051 then (if j<1044 then (if j<1040 then (if j<1038 then [3, 13, 25] else (if j<1039 then [4, 13, 25] else [9, 13, 25])) else (if j<1042 then (if j<1041 then [12, 13, 25] else [13, 13, 25]) else (if j<1043 then [0, 15, 25] else [3, 15, 25]))) else (if j<1047 then (if j<1045 then [6, 15, 25] else (if j<1046 then [9, 15, 25] else [12, 15, 25])) else (if j<1049 then (if j<1048 then [15, 15, 25] else [0, 16, 25]) else (if j<1050 then [1, 16, 25] else [3, 16, 25])))) else (if j<1058 then (if j<1054 then (if j<1052 then [4, 16, 25] else (if j<1053 then [6, 16, 25] else [7, 16, 25])) else (if j<1056 then (if j<1055 then [9, 16, 25] else [12, 16, 25]) else (if j<1057 then [13, 16, 25] else [15, 16, 25]))) else (if j<1061 then (if j<1059 then [16, 16, 25] else (if j<1060 then [0, 18, 25] else [0, 21, 25])) else (if j<1063 then (if j<1062 then [3, 21, 25] else [9, 21, 25]) else (if j<1064 then [12, 21, 25] else [18, 21, 25]))))) else (if j<1079 then (if j<1072 then (if j<1068 then (if j<1066 then [21, 21, 25] else (if j<1067 then [0, 22, 25] else [1, 22, 25])) else (if j<1070 then (if j<1069 then [3, 22, 25] else [4, 22, 25]) else (if j<1071 then [9, 22, 25] else [12, 22, 25]))) else (if j<1075 then (if j<1073 then [13, 22, 25] else (if j<1074 then [18, 22, 25] else [21, 22, 25])) else (if j<1077 then (if j<1076 then [22, 22, 25] else [0, 24, 25]) else (if j<1078 then [3, 24, 25] else [6, 24, 25])))) else (if j<1086 then (if j<1082 then (if j<1080 then [9, 24, 25] else (if j<1081 then [12, 24, 25] else [15, 24, 25])) else (if j<1084 then (if j<1083 then [18, 24, 25] else [21, 24, 25]) else (if j<1085 then [24, 24, 25] else [0, 25, 25]))) else (if j<1090 then (if j<1088 then (if j<1087 then [1, 25, 25] else [3, 25, 25]) else (if j<1089 then [4, 25, 25] else [6, 25, 25])) else (if j<1092 then (if j<1091 then [7, 25, 25] else [9, 25, 25]) else (if j<1093 then [12, 25, 25] else [13, 25, 25])))))) else (if j<1123 then (if j<1108 then (if j<1101 then (if j<1097 then (if j<1095 then [15, 25, 25] else (if j<1096 then [16, 25, 25] else [18, 25, 25])) else (if j<1099 then (if j<1098 then [21, 25, 25] else [22, 25, 25]) else (if j<1100 then [24, 25, 25] else [25, 25, 25]))) else (if j<1104 then (if j<1102 then [0, 0, 26] else (if j<1103 then [0, 1, 26] else [0, 2, 26])) else (if j<1106 then (if j<1105 then [0, 3, 26] else [3, 3, 26]) else (if j<1107 then [0, 4, 26] else [1, 4, 26])))) else (if j<1115 then (if j<1111 then (if j<1109 then [3, 4, 26] else (if j<1110 then [4, 4, 26] else [0, 5, 26])) else (if j<1113 then (if j<1112 then [1, 5, 26] else [3, 5, 26]) else (if j<1114 then [4, 5, 26] else [0, 6, 26]))) else (if j<1119 then (if j<1117 then (if j<1116 then [3, 6, 26] else [6, 6, 26]) else (if j<1118 then [0, 7, 26] else [1, 7, 26])) else (if j<1121 then (if j<1120 then [3, 7, 26] else [4, 7, 26]) else (if j<1122 then [6, 7, 26] else [7, 7, 26]))))) else (if j<1137 then (if j<1130 then (if j<1126 then (if j<1124 then [0, 8, 26] else (if j<1125 then [1, 8, 26] else [2, 8, 26])) else (if j<1128 then (if j<1127 then [3, 8, 26] else [4, 8, 26]) else (if j<1129 then [5, 8, 26] else [6, 8, 26]))) else (if j<1133 then (if j<1131 then [7, 8, 26] else (if j<1132 then [8, 8, 26] else [0, 9, 26])) else (if j<1135 then (if j<1134 then [0, 12, 26] else [3, 12, 26]) else (if j<1136 then [9, 12, 26] else [12, 12, 26])))) else (if j<1144 then (if j<1140 then (if j<1138 then [0, 13, 26] else (if j<1139 then [1, 13, 26] else [3, 13, 26])) else (if j<1142 then (if j<1141 then [4, 13, 26] else [9, 13, 26]) else (if j<1143 then [12, 13, 26] else [13, 13, 26]))) else (if j<1148 then (if j<1146 then (if j<1145 then [0, 14, 26] else [1, 14, 26]) else (if j<1147 then [3, 14, 26] else [4, 14, 26])) else (if j<1150 then (if j<1149 then [9, 14, 26] else [12, 14, 26]) else (if j<1151 then [13, 14, 26] else [0, 15, 26])))))))) else (if j<1267 then (if j<1209 then (if j<1180 then (if j<1166 then (if j<1159 then (if j<1155 then (if j<1153 then [3, 15, 26] else (if j<1154 then [6, 15, 26] else [9, 15, 26])) else (if j<1157 then (if j<1156 then [12, 15, 26] else [15, 15, 26]) else (if j<1158 then [0, 16, 26] else [1, 16, 26]))) else (if j<1162 then (if j<1160 then [3, 16, 26] else (if j<1161 then [4, 16, 26] else [6, 16, 26])) else (if j<1164 then (if j<1163 then [7, 16, 26] else [9, 16, 26]) else (if j<1165 then [12, 16, 26] else [13, 16, 26])))) else (if j<1173 then (if j<1169 then (if j<1167 then [15, 16, 26] else (if j<1168 then [16, 16, 26] else [0, 17, 26])) else (if j<1171 then (if j<1170 then [1, 17, 26] else [2, 17, 26]) else (if j<1172 then [3, 17, 26] else [4, 17, 26]))) else (if j<1176 then (if j<1174 then [5, 17, 26] else (if j<1175 then [6, 17, 26] else [7, 17, 26])) else (if j<1178 then (if j<1177 then [8, 17, 26] else [9, 17, 26]) else (if j<1179 then [12, 17, 26] else [13, 17, 26]))))) else (if j<1194 then (if j<1187 then (if j<1183 then (if j<1181 then [14, 17, 26] else (if j<1182 then [15, 17, 26] else [16, 17, 26])) else (if j<1185 then (if j<1184 then [17, 17, 26] else [0, 18, 26]) else (if j<1186 then [0, 21, 26] else [3, 21, 26]))) else (if j<1190 then (if j<1188 then [9, 21, 26] else (if j<1189 then [12, 21, 26] else [0, 22, 26])) else (if j<1192 then (if j<1191 then [1, 22, 26] else [3, 22, 26]) else (if j<1193 then [4, 22, 26] else [9, 22, 26])))) else (if j<1201 then (if j<1197 then (if j<1195 then [12, 22, 26] else (if j<1196 then [13, 22, 26] else [0, 24, 26])) else (if j<1199 then (if j<1198 then [3, 24, 26] else [6, 24, 26]) else (if j<1200 then [9, 24, 26] else [12, 24, 26]))) else (if j<1205 then (if j<1203 then (if j<1202 then [15, 24, 26] else [18, 24, 26]) else (if j<1204 then [21, 24, 26] else [24, 24, 26])) else (if j<1207 then (if j<1206 then [0, 25, 26] else [1, 25, 26]) else (if j<1208 then [3, 25, 26] else [4, 25, 26])))))) else (if j<1238 then (if j<1223 then (if j<1216 then (if j<1212 then (if j<1210 then [6, 25, 26] else (if j<1211 then [7, 25, 26] else [9, 25, 26])) else (if j<1214 then (if j<1213 then [12, 25, 26] else [13, 25, 26]) else (if j<1215 then [15, 25, 26] else [16, 25, 26]))) else (if j<1219 then (if j<1217 then [18, 25, 26] else (if j<1218 then [21, 25, 26] else [22, 25, 26])) else (if j<1221 then (if j<1220 then [24, 25, 26] else [25, 25, 26]) else (if j<1222 then [0, 26, 26] else [1, 26, 26])))) else (if j<1230 then (if j<1226 then (if j<1224 then [2, 26, 26] else (if j<1225 then [3, 26, 26] else [4, 26, 26])) else (if j<1228 then (if j<1227 then [5, 26, 26] else [6, 26, 26]) else (if j<1229 then [7, 26, 26] else [8, 26, 26]))) else (if j<1234 then (if j<1232 then (if j<1231 then [9, 26, 26] else [12, 26, 26]) else (if j<1233 then [13, 26, 26] else [14, 26, 26])) else (if j<1236 then (if j<1235 then [15, 26, 26] else [16, 26, 26]) else (if j<1237 then [17, 26, 26] else [18, 26, 26]))))) else (if j<1252 then (if j<1245 then (if j<1241 then (if j<1239 then [21, 26, 26] else (if j<1240 then [22, 26, 26] else [24, 26, 26])) else (if j<1243 then (if j<1242 then [25, 26, 26] else [26, 26, 26]) else (if j<1244 then [0, 0, 27] else [0, 27, 27]))) else (if j<1248 then (if j<1246 then [27, 27, 27] else (if j<1247 then [0, 0, 36] else [0, 9, 36])) else (if j<1250 then (if j<1249 then [9, 9, 36] else [0, 27, 36]) else (if j<1251 then [27, 27, 36] else [0, 36, 36])))) else (if j<1259 then (if j<1255 then (if j<1253 then [9, 36, 36] else (if j<1254 then [27, 36, 36] else [36, 36, 36])) else (if j<1257 then (if j<1256 then [0, 0, 39] else [0, 3, 39]) else (if j<1258 then [0, 9, 39] else [9, 9, 39]))) else (if j<1263 then (if j<1261 then (if j<1260 then [0, 12, 39] else [3, 12, 39]) else (if j<1262 then [9, 12, 39] else [12, 12, 39])) else (if j<1265 then (if j<1264 then [0, 27, 39] else [0, 36, 39]) else (if j<1266 then [9, 36, 39] else [27, 36, 39]))))))) else (if j<1325 then (if j<1296 then (if j<1281 then (if j<1274 then (if j<1270 then (if j<1268 then [36, 36, 39] else (if j<1269 then [0, 39, 39] else [3, 39, 39])) else (if j<1272 then (if j<1271 then [9, 39, 39] else [12, 39, 39]) else (if j<1273 then [27, 39, 39] else [36, 39, 39]))) else (if j<1277 then (if j<1275 then [39, 39, 39] else (if j<1276 then [0, 0, 40] else [0, 1, 40])) else (if j<1279 then (if j<1278 then [0, 3, 40] else [0, 4, 40]) else (if j<1280 then [1, 4, 40] else [0, 9, 40])))) else (if j<1288 then (if j<1284 then (if j<1282 then [0, 12, 40] else (if j<1283 then [3, 12, 40] else [9, 12, 40])) else (if j<1286 then (if j<1285 then [12, 12, 40] else [0, 13, 40]) else (if j<1287 then [1, 13, 40] else [3, 13, 40]))) else (if j<1292 then (if j<1290 then (if j<1289 then [4, 13, 40] else [9, 13, 40]) else (if j<1291 then [12, 13, 40] else [13, 13, 40])) else (if j<1294 then (if j<1293 then [0, 27, 40] else [0, 36, 40]) else (if j<1295 then [27, 36, 40] else [0, 39, 40]))))) else (if j<1310 then (if j<1303 then (if j<1299 then (if j<1297 then [3, 39, 40] else (if j<1298 then [9, 39, 40] else [12, 39, 40])) else (if j<1301 then (if j<1300 then [27, 39, 40] else [36, 39, 40]) else (if j<1302 then [39, 39, 40] else [0, 40, 40]))) else (if j<1306 then (if j<1304 then [1, 40, 40] else (if j<1305 then [3, 40, 40] else [4, 40, 40])) else (if j<1308 then (if j<1307 then [9, 40, 40] else [12, 40, 40]) else (if j<1309 then [13, 40, 40] else [27, 40, 40])))) else (if j<1317 then (if j<1313 then (if j<1311 then [36, 40, 40] else (if j<1312 then [39, 40, 40] else [40, 40, 40])) else (if j<1315 then (if j<1314 then [0, 0, 41] else [0, 1, 41]) else (if j<1316 then [0, 2, 41] else [0, 3, 41]))) else (if j<1321 then (if j<1319 then (if j<1318 then [0, 4, 41] else [1, 4, 41]) else (if j<1320 then [0, 5, 41] else [1, 5, 41])) else (if j<1323 then (if j<1322 then [2, 5, 41] else [0, 9, 41]) else (if j<1324 then [0, 12, 41] else [3, 12, 41])))))) else (if j<1354 then (if j<1339 then (if j<1332 then (if j<1328 then (if j<1326 then [9, 12, 41] else (if j<1327 then [12, 12, 41] else [0, 13, 41])) else (if j<1330 then (if j<1329 then [1, 13, 41] else [3, 13, 41]) else (if j<1331 then [4, 13, 41] else [9, 13, 41]))) else (if j<1335 then (if j<1333 then [12, 13, 41] else (if j<1334 then [13, 13, 41] else [0, 14, 41])) else (if j<1337 then (if j<1336 then [1, 14, 41] else [2, 14, 41]) else (if j<1338 then [3, 14, 41] else [4, 14, 41])))) else (if j<1346 then (if j<1342 then (if j<1340 then [5, 14, 41] else (if j<1341 then [9, 14, 41] else [12, 14, 41])) else (if j<1344 then (if j<1343 then [13, 14, 41] else [14, 14, 41]) else (if j<1345 then [0, 27, 41] else [0, 36, 41]))) else (if j<1350 then (if j<1348 then (if j<1347 then [27, 36, 41] else [0, 39, 41]) else (if j<1349 then [3, 39, 41] else [9, 39, 41])) else (if j<1352 then (if j<1351 then [12, 39, 41] else [27, 39, 41]) else (if j<1353 then [36, 39, 41] else [39, 39, 41]))))) else (if j<1368 then (if j<1361 then (if j<1357 then (if j<1355 then [0, 40, 41] else (if j<1356 then [1, 40, 41] else [3, 40, 41])) else (if j<1359 then (if j<1358 then [4, 40, 41] else [9, 40, 41]) else (if j<1360 then [12, 40, 41] else [13, 40, 41]))) else (if j<1364 then (if j<1362 then [27, 40, 41] else (if j<1363 then [36, 40, 41] else [39, 40, 41])) else (if j<1366 then (if j<1365 then [40, 40, 41] else [0, 41, 41]) else (if j<1367 then [1, 41, 41] else [2, 41, 41])))) else (if j<1375 then (if j<1371 then (if j<1369 then [3, 41, 41] else (if j<1370 then [4, 41, 41] else [5, 41, 41])) else (if j<1373 then (if j<1372 then [9, 41, 41] else [12, 41, 41]) else (if j<1374 then [13, 41, 41] else [14, 41, 41]))) else (if j<1379 then (if j<1377 then (if j<1376 then [27, 41, 41] else [36, 41, 41]) else (if j<1378 then [39, 41, 41] else [40, 41, 41])) else (if j<1381 then (if j<1380 then [41, 41, 41] else [0, 0, 42]) else (if j<1382 then [0, 3, 42] else [0, 6, 42]))))))))) else (if j<1614 then (if j<1498 then (if j<1440 then (if j<1411 then (if j<1397 then (if j<1390 then (if j<1386 then (if j<1384 then [0, 9, 42] else (if j<1385 then [9, 9, 42] else [0, 12, 42])) else (if j<1388 then (if j<1387 then [3, 12, 42] else [9, 12, 42]) else (if j<1389 then [12, 12, 42] else [0, 15, 42]))) else (if j<1393 then (if j<1391 then [3, 15, 42] else (if j<1392 then [6, 15, 42] else [9, 15, 42])) else (if j<1395 then (if j<1394 then [12, 15, 42] else [15, 15, 42]) else (if j<1396 then [0, 27, 42] else [0, 36, 42])))) else (if j<1404 then (if j<1400 then (if j<1398 then [9, 36, 42] else (if j<1399 then [27, 36, 42] else [36, 36, 42])) else (if j<1402 then (if j<1401 then [0, 39, 42] else [3, 39, 42]) else (if j<1403 then [9, 39, 42] else [12, 39, 42]))) else (if j<1407 then (if j<1405 then [27, 39, 42] else (if j<1406 then [36, 39, 42] else [39, 39, 42])) else (if j<1409 then (if j<1408 then [0, 42, 42] else [3, 42, 42]) else (if j<1410 then [6, 42, 42] else [9, 42, 42]))))) else (if j<1425 then (if j<1418 then (if j<1414 then (if j<1412 then [12, 42, 42] else (if j<1413 then [15, 42, 42] else [27, 42, 42])) else (if j<1416 then (if j<1415 then [36, 42, 42] else [39, 42, 42]) else (if j<1417 then [42, 42, 42] else [0, 0, 43]))) else (if j<1421 then (if j<1419 then [0, 1, 43] else (if j<1420 then [0, 3, 43] else [0, 4, 43])) else (if j<1423 then (if j<1422 then [1, 4, 43] else [0, 6, 43]) else (if j<1424 then [0, 7, 43] else [1, 7, 43])))) else (if j<1432 then (if j<1428 then (if j<1426 then [0, 9, 43] else (if j<1427 then [0, 12, 43] else [3, 12, 43])) else (if j<1430 then (if j<1429 then [9, 12, 43] else [12, 12, 43]) else (if j<1431 then [0, 13, 43] else [1, 13, 43]))) else (if j<1436 then (if j<1434 then (if j<1433 then [3, 13, 43] else [4, 13, 43]) else (if j<1435 then [9, 13, 43] else [12, 13, 43])) else (if j<1438 then (if j<1437 then [13, 13, 43] else [0, 15, 43]) else (if j<1439 then [3, 15, 43] else [6, 15, 43])))))) else (if j<1469 then (if j<1454 then (if j<1447 then (if j<1443 then (if j<1441 then [9, 15, 43] else (if j<1442 then [12, 15, 43] else [15, 15, 43])) else (if j<1445 then (if j<1444 then [0, 16, 43] else [1, 16, 43]) else (if j<1446 then [3, 16, 43] else [4, 16, 43]))) else (if j<1450 then (if j<1448 then [6, 16, 43] else (if j<1449 then [7, 16, 43] else [9, 16, 43])) else (if j<1452 then (if j<1451 then [12, 16, 43] else [13, 16, 43]) else (if j<1453 then [15, 16, 43] else [16, 16, 43])))) else (if j<1461 then (if j<1457 then (if j<1455 then [0, 27, 43] else (if j<1456 then [0, 36, 43] else [27, 36, 43])) else (if j<1459 then (if j<1458 then [0, 39, 43] else [3, 39, 43]) else (if j<1460 then [9, 39, 43] else [12, 39, 43]))) else (if j<1465 then (if j<1463 then (if j<1462 then [27, 39, 43] else [36, 39, 43]) else (if j<1464 then [39, 39, 43] else [0, 40, 43])) else (if j<1467 then (if j<1466 then [1, 40, 43] else [3, 40, 43]) else (if j<1468 then [4, 40, 43] else [9, 40, 43]))))) else (if j<1483 then (if j<1476 then (if j<1472 then (if j<1470 then [12, 40, 43] else (if j<1471 then [13, 40, 43] else [27, 40, 43])) else (if j<1474 then (if j<1473 then [36, 40, 43] else [39, 40, 43]) else (if j<1475 then [40, 40, 43] else [0, 42, 43]))) else (if j<1479 then (if j<1477 then [3, 42, 43] else (if j<1478 then [6, 42, 43] else [9, 42, 43])) else (if j<1481 then (if j<1480 then [12, 42, 43] else [15, 42, 43]) else (if j<1482 then [27, 42, 43] else [36, 42, 43])))) else (if j<1490 then (if j<1486 then (if j<1484 then [39, 42, 43] else (if j<1485 then [42, 42, 43] else [0, 43, 43])) else (if j<1488 then (if j<1487 then [1, 43, 43] else [3, 43, 43]) else (if j<1489 then [4, 43, 43] else [6, 43, 43]))) else (if j<1494 then (if j<1492 then (if j<1491 then [7, 43, 43] else [9, 43, 43]) else (if j<1493 then [12, 43, 43] else [13, 43, 43])) else (if j<1496 then (if j<1495 then [15, 43, 43] else [16, 43, 43]) else (if j<1497 then [27, 43, 43] else [36, 43, 43]))))))) else (if j<1556 then (if j<1527 then (if j<1512 then (if j<1505 then (if j<1501 then (if j<1499 then [39, 43, 43] else (if j<1500 then [40, 43, 43] else [42, 43, 43])) else (if j<1503 then (if j<1502 then [43, 43, 43] else [0, 0, 44]) else (if j<1504 then [0, 1, 44] else [0, 2, 44]))) else (if j<1508 then (if j<1506 then [0, 3, 44] else (if j<1507 then [0, 4, 44] else [1, 4, 44])) else (if j<1510 then (if j<1509 then [0, 5, 44] else [1, 5, 44]) else (if j<1511 then [2, 5, 44] else [0, 6, 44])))) else (if j<1519 then (if j<1515 then (if j<1513 then [0, 7, 44] else (if j<1514 then [1, 7, 44] else [0, 8, 44])) else (if j<1517 then (if j<1516 then [1, 8, 44] else [2, 8, 44]) else (if j<1518 then [0, 9, 44] else [0, 12, 44]))) else (if j<1523 then (if j<1521 then (if j<1520 then [3, 12, 44] else [9, 12, 44]) else (if j<1522 then [12, 12, 44] else [0, 13, 44])) else (if j<1525 then (if j<1524 then [1, 13, 44] else [3, 13, 44]) else (if j<1526 then [4, 13, 44] else [9, 13, 44]))))) else (if j<1541 then (if j<1534 then (if j<1530 then (if j<1528 then [12, 13, 44] else (if j<1529 then [13, 13, 44] else [0, 14, 44])) else (if j<1532 then (if j<1531 then [1, 14, 44] else [2, 14, 44]) else (if j<1533 then [3, 14, 44] else [4, 14, 44]))) else (if j<1537 then (if j<1535 then [5, 14, 44] else (if j<1536 then [9, 14, 44] else [12, 14, 44])) else (if j<1539 then (if j<1538 then [13, 14, 44] else [14, 14, 44]) else (if j<1540 then [0, 15, 44] else [3, 15, 44])))) else (if j<1548 then (if j<1544 then (if j<1542 then [6, 15, 44] else (if j<1543 then [9, 15, 44] else [12, 15, 44])) else (if j<1546 then (if j<1545 then [15, 15, 44] else [0, 16, 44]) else (if j<1547 then [1, 16, 44] else [3, 16, 44]))) else (if j<1552 then (if j<1550 then (if j<1549 then [4, 16, 44] else [6, 16, 44]) else (if j<1551 then [7, 16, 44] else [9, 16, 44])) else (if j<1554 then (if j<1553 then [12, 16, 44] else [13, 16, 44]) else (if j<1555 then [15, 16, 44] else [16, 16, 44])))))) else (if j<1585 then (if j<1570 then (if j<1563 then (if j<1559 then (if j<1557 then [0, 17, 44] else (if j<1558 then [1, 17, 44] else [2, 17, 44])) else (if j<1561 then (if j<1560 then [3, 17, 44] else [4, 17, 44]) else (if j<1562 then [5, 17, 44] else [6, 17, 44]))) else (if j<1566 then (if j<1564 then [7, 17, 44] else (if j<1565 then [8, 17, 44] else [9, 17, 44])) else (if j<1568 then (if j<1567 then [12, 17, 44] else [13, 17, 44]) else (if j<1569 then [14, 17, 44] else [15, 17, 44])))) else (if j<1577 then (if j<1573 then (if j<1571 then [16, 17, 44] else (if j<1572 then [17, 17, 44] else [0, 27, 44])) else (if j<1575 then (if j<1574 then [0, 36, 44] else [27, 36, 44]) else (if j<1576 then [0, 39, 44] else [3, 39, 44]))) else (if j<1581 then (if j<1579 then (if j<1578 then [9, 39, 44] else [12, 39, 44]) else (if j<1580 then [27, 39, 44] else [36, 39, 44])) else (if j<1583 then (if j<1582 then [39, 39, 44] else [0, 40, 44]) else (if j<1584 then [1, 40, 44] else [3, 40, 44]))))) else (if j<1599 then (if j<1592 then (if j<1588 then (if j<1586 then [4, 40, 44] else (if j<1587 then [9, 40, 44] else [12, 40, 44])) else (if j<1590 then (if j<1589 then [13, 40, 44] else [27, 40, 44]) else (if j<1591 then [36, 40, 44] else [39, 40, 44]))) else (if j<1595 then (if j<1593 then [40, 40, 44] else (if j<1594 then [0, 41, 44] else [1, 41, 44])) else (if j<1597 then (if j<1596 then [2, 41, 44] else [3, 41, 44]) else (if j<1598 then [4, 41, 44] else [5, 41, 44])))) else (if j<1606 then (if j<1602 then (if j<1600 then [9, 41, 44] else (if j<1601 then [12, 41, 44] else [13, 41, 44])) else (if j<1604 then (if j<1603 then [14, 41, 44] else [27, 41, 44]) else (if j<1605 then [36, 41, 44] else [39, 41, 44]))) else (if j<1610 then (if j<1608 then (if j<1607 then [40, 41, 44] else [41, 41, 44]) else (if j<1609 then [0, 42, 44] else [3, 42, 44])) else (if j<1612 then (if j<1611 then [6, 42, 44] else [9, 42, 44]) else (if j<1613 then [12, 42, 44] else [15, 42, 44])))))))) else (if j<1729 then (if j<1671 then (if j<1642 then (if j<1628 then (if j<1621 then (if j<1617 then (if j<1615 then [27, 42, 44] else (if j<1616 then [36, 42, 44] else [39, 42, 44])) else (if j<1619 then (if j<1618 then [42, 42, 44] else [0, 43, 44]) else (if j<1620 then [1, 43, 44] else [3, 43, 44]))) else (if j<1624 then (if j<1622 then [4, 43, 44] else (if j<1623 then [6, 43, 44] else [7, 43, 44])) else (if j<1626 then (if j<1625 then [9, 43, 44] else [12, 43, 44]) else (if j<1627 then [13, 43, 44] else [15, 43, 44])))) else (if j<1635 then (if j<1631 then (if j<1629 then [16, 43, 44] else (if j<1630 then [27, 43, 44] else [36, 43, 44])) else (if j<1633 then (if j<1632 then [39, 43, 44] else [40, 43, 44]) else (if j<1634 then [42, 43, 44] else [43, 43, 44]))) else (if j<1638 then (if j<1636 then [0, 44, 44] else (if j<1637 then [1, 44, 44] else [2, 44, 44])) else (if j<1640 then (if j<1639 then [3, 44, 44] else [4, 44, 44]) else (if j<1641 then [5, 44, 44] else [6, 44, 44]))))) else (if j<1656 then (if j<1649 then (if j<1645 then (if j<1643 then [7, 44, 44] else (if j<1644 then [8, 44, 44] else [9, 44, 44])) else (if j<1647 then (if j<1646 then [12, 44, 44] else [13, 44, 44]) else (if j<1648 then [14, 44, 44] else [15, 44, 44]))) else (if j<1652 then (if j<1650 then [16, 44, 44] else (if j<1651 then [17, 44, 44] else [27, 44, 44])) else (if j<1654 then (if j<1653 then [36, 44, 44] else [39, 44, 44]) else (if j<1655 then [40, 44, 44] else [41, 44, 44])))) else (if j<1663 then (if j<1659 then (if j<1657 then [42, 44, 44] else (if j<1658 then [43, 44, 44] else [44, 44, 44])) else (if j<1661 then (if j<1660 then [0, 0, 45] else [0, 9, 45]) else (if j<1662 then [9, 9, 45] else [0, 18, 45]))) else (if j<1667 then (if j<1665 then (if j<1664 then [9, 18, 45] else [18, 18, 45]) else (if j<1666 then [0, 27, 45] else [27, 27, 45])) else (if j<1669 then (if j<1668 then [0, 36, 45] else [9, 36, 45]) else (if j<1670 then [27, 36, 45] else [36, 36, 45])))))) else (if j<1700 then (if j<1685 then (if j<1678 then (if j<1674 then (if j<1672 then [0, 45, 45] else (if j<1673 then [9, 45, 45] else [18, 45, 45])) else (if j<1676 then (if j<1675 then [27, 45, 45] else [36, 45, 45]) else (if j<1677 then [45, 45, 45] else [0, 0, 48]))) else (if j<1681 then (if j<1679 then [0, 3, 48] else (if j<1680 then [0, 9, 48] else [9, 9, 48])) else (if j<1683 then (if j<1682 then [0, 12, 48] else [3, 12, 48]) else (if j<1684 then [9, 12, 48] else [12, 12, 48])))) else (if j<1692 then (if j<1688 then (if j<1686 then [0, 18, 48] else (if j<1687 then [9, 18, 48] else [18, 18, 48])) else (if j<1690 then (if j<1689 then [0, 21, 48] else [3, 21, 48]) else (if j<1691 then [9, 21, 48] else [12, 21, 48]))) else (if j<1696 then (if j<1694 then (if j<1693 then [18, 21, 48] else [21, 21, 48]) else (if j<1695 then [0, 27, 48] else [0, 36, 48])) else (if j<1698 then (if j<1697 then [9, 36, 48] else [27, 36, 48]) else (if j<1699 then [36, 36, 48] else [0, 39, 48]))))) else (if j<1714 then (if j<1707 then (if j<1703 then (if j<1701 then [3, 39, 48] else (if j<1702 then [9, 39, 48] else [12, 39, 48])) else (if j<1705 then (if j<1704 then [27, 39, 48] else [36, 39, 48]) else (if j<1706 then [39, 39, 48] else [0, 45, 48]))) else (if j<1710 then (if j<1708 then [9, 45, 48] else (if j<1709 then [18, 45, 48] else [27, 45, 48])) else (if j<1712 then (if j<1711 then [36, 45, 48] else [45, 45, 48]) else (if j<1713 then [0, 48, 48] else [3, 48, 48])))) else (if j<1721 then (if j<1717 then (if j<1715 then [9, 48, 48] else (if j<1716 then [12, 48, 48] else [18, 48, 48])) else (if j<1719 then (if j<1718 then [21, 48, 48] else [27, 48, 48]) else (if j<1720 then [36, 48, 48] else [39, 48, 48]))) else (if j<1725 then (if j<1723 then (if j<1722 then [45, 48, 48] else [48, 48, 48]) else (if j<1724 then [0, 0, 49] else [0, 1, 49])) else (if j<1727 then (if j<1726 then [0, 3, 49] else [0, 4, 49]) else (if j<1728 then [1, 4, 49] else [0, 9, 49]))))))) else (if j<1787 then (if j<1758 then (if j<1743 then (if j<1736 then (if j<1732 then (if j<1730 then [0, 12, 49] else (if j<1731 then [3, 12, 49] else [9, 12, 49])) else (if j<1734 then (if j<1733 then [12, 12, 49] else [0, 13, 49]) else (if j<1735 then [1, 13, 49] else [3, 13, 49]))) else (if j<1739 then (if j<1737 then [4, 13, 49] else (if j<1738 then [9, 13, 49] else [12, 13, 49])) else (if j<1741 then (if j<1740 then [13, 13, 49] else [0, 18, 49]) else (if j<1742 then [0, 21, 49] else [3, 21, 49])))) else (if j<1750 then (if j<1746 then (if j<1744 then [9, 21, 49] else (if j<1745 then [12, 21, 49] else [18, 21, 49])) else (if j<1748 then (if j<1747 then [21, 21, 49] else [0, 22, 49]) else (if j<1749 then [1, 22, 49] else [3, 22, 49]))) else (if j<1754 then (if j<1752 then (if j<1751 then [4, 22, 49] else [9, 22, 49]) else (if j<1753 then [12, 22, 49] else [13, 22, 49])) else (if j<1756 then (if j<1755 then [18, 22, 49] else [21, 22, 49]) else (if j<1757 then [22, 22, 49] else [0, 27, 49]))))) else (if j<1772 then (if j<1765 then (if j<1761 then (if j<1759 then [0, 36, 49] else (if j<1760 then [27, 36, 49] else [0, 39, 49])) else (if j<1763 then (if j<1762 then [3, 39, 49] else [9, 39, 49]) else (if j<1764 then [12, 39, 49] else [27, 39, 49]))) else (if j<1768 then (if j<1766 then [36, 39, 49] else (if j<1767 then [39, 39, 49] else [0, 40, 49])) else (if j<1770 then (if j<1769 then [1, 40, 49] else [3, 40, 49]) else (if j<1771 then [4, 40, 49] else [9, 40, 49])))) else (if j<1779 then (if j<1775 then (if j<1773 then [12, 40, 49] else (if j<1774 then [13, 40, 49] else [27, 40, 49])) else (if j<1777 then (if j<1776 then [36, 40, 49] else [39, 40, 49]) else (if j<1778 then [40, 40, 49] else [0, 45, 49]))) else (if j<1783 then (if j<1781 then (if j<1780 then [27, 45, 49] else [0, 48, 49]) else (if j<1782 then [3, 48, 49] else [9, 48, 49])) else (if j<1785 then (if j<1784 then [12, 48, 49] else [18, 48, 49]) else (if j<1786 then [21, 48, 49] else [27, 48, 49])))))) else (if j<1816 then (if j<1801 then (if j<1794 then (if j<1790 then (if j<1788 then [36, 48, 49] else (if j<1789 then [39, 48, 49] else [45, 48, 49])) else (if j<1792 then (if j<1791 then [48, 48, 49] else [0, 49, 49]) else (if j<1793 then [1, 49, 49] else [3, 49, 49]))) else (if j<1797 then (if j<1795 then [4, 49, 49] else (if j<1796 then [9, 49, 49] else [12, 49, 49])) else (if j<1799 then (if j<1798 then [13, 49, 49] else [18, 49, 49]) else (if j<1800 then [21, 49, 49] else [22, 49, 49])))) else (if j<1808 then (if j<1804 then (if j<1802 then [27, 49, 49] else (if j<1803 then [36, 49, 49] else [39, 49, 49])) else (if j<1806 then (if j<1805 then [40, 49, 49] else [45, 49, 49]) else (if j<1807 then [48, 49, 49] else [49, 49, 49]))) else (if j<1812 then (if j<1810 then (if j<1809 then [0, 0, 51] else [0, 3, 51]) else (if j<1811 then [0, 6, 51] else [0, 9, 51])) else (if j<1814 then (if j<1813 then [9, 9, 51] else [0, 12, 51]) else (if j<1815 then [3, 12, 51] else [9, 12, 51]))))) else (if j<1830 then (if j<1823 then (if j<1819 then (if j<1817 then [12, 12, 51] else (if j<1818 then [0, 15, 51] else [3, 15, 51])) else (if j<1821 then (if j<1820 then [6, 15, 51] else [9, 15, 51]) else (if j<1822 then [12, 15, 51] else [15, 15, 51]))) else (if j<1826 then (if j<1824 then [0, 18, 51] else (if j<1825 then [9, 18, 51] else [18, 18, 51])) else (if j<1828 then (if j<1827 then [0, 21, 51] else [3, 21, 51]) else (if j<1829 then [9, 21, 51] else [12, 21, 51])))) else (if j<1837 then (if j<1833 then (if j<1831 then [18, 21, 51] else (if j<1832 then [21, 21, 51] else [0, 24, 51])) else (if j<1835 then (if j<1834 then [3, 24, 51] else [6, 24, 51]) else (if j<1836 then [9, 24, 51] else [12, 24, 51]))) else (if j<1841 then (if j<1839 then (if j<1838 then [15, 24, 51] else [18, 24, 51]) else (if j<1840 then [21, 24, 51] else [24, 24, 51])) else (if j<1843 then (if j<1842 then [0, 27, 51] else [0, 36, 51]) else (if j<1844 then [9, 36, 51] else [27, 36, 51]))))))))))) else (if j<2768 then (if j<2306 then (if j<2075 then (if j<1960 then (if j<1902 then (if j<1873 then (if j<1859 then (if j<1852 then (if j<1848 then (if j<1846 then [36, 36, 51] else (if j<1847 then [0, 39, 51] else [3, 39, 51])) else (if j<1850 then (if j<1849 then [9, 39, 51] else [12, 39, 51]) else (if j<1851 then [27, 39, 51] else [36, 39, 51]))) else (if j<1855 then (if j<1853 then [39, 39, 51] else (if j<1854 then [0, 42, 51] else [3, 42, 51])) else (if j<1857 then (if j<1856 then [6, 42, 51] else [9, 42, 51]) else (if j<1858 then [12, 42, 51] else [15, 42, 51])))) else (if j<1866 then (if j<1862 then (if j<1860 then [27, 42, 51] else (if j<1861 then [36, 42, 51] else [39, 42, 51])) else (if j<1864 then (if j<1863 then [42, 42, 51] else [0, 45, 51]) else (if j<1865 then [9, 45, 51] else [18, 45, 51]))) else (if j<1869 then (if j<1867 then [27, 45, 51] else (if j<1868 then [36, 45, 51] else [45, 45, 51])) else (if j<1871 then (if j<1870 then [0, 48, 51] else [3, 48, 51]) else (if j<1872 then [9, 48, 51] else [12, 48, 51]))))) else (if j<1887 then (if j<1880 then (if j<1876 then (if j<1874 then [18, 48, 51] else (if j<1875 then [21, 48, 51] else [27, 48, 51])) else (if j<1878 then (if j<1877 then [36, 48, 51] else [39, 48, 51]) else (if j<1879 then [45, 48, 51] else [48, 48, 51]))) else (if j<1883 then (if j<1881 then [0, 51, 51] else (if j<1882 then [3, 51, 51] else [6, 51, 51])) else (if j<1885 then (if j<1884 then [9, 51, 51] else [12, 51, 51]) else (if j<1886 then [15, 51, 51] else [18, 51, 51])))) else (if j<1894 then (if j<1890 then (if j<1888 then [21, 51, 51] else (if j<1889 then [24, 51, 51] else [27, 51, 51])) else (if j<1892 then (if j<1891 then [36, 51, 51] else [39, 51, 51]) else (if j<1893 then [42, 51, 51] else [45, 51, 51]))) else (if j<1898 then (if j<1896 then (if j<1895 then [48, 51, 51] else [51, 51, 51]) else (if j<1897 then [0, 0, 52] else [0, 1, 52])) else (if j<1900 then (if j<1899 then [0, 3, 52] else [0, 4, 52]) else (if j<1901 then [1, 4, 52] else [0, 6, 52])))))) else (if j<1931 then (if j<1916 then (if j<1909 then (if j<1905 then (if j<1903 then [0, 7, 52] else (if j<1904 then [1, 7, 52] else [0, 9, 52])) else (if j<1907 then (if j<1906 then [0, 12, 52] else [3, 12, 52]) else (if j<1908 then [9, 12, 52] else [12, 12, 52]))) else (if j<1912 then (if j<1910 then [0, 13, 52] else (if j<1911 then [1, 13, 52] else [3, 13, 52])) else (if j<1914 then (if j<1913 then [4, 13, 52] else [9, 13, 52]) else (if j<1915 then [12, 13, 52] else [13, 13, 52])))) else (if j<1923 then (if j<1919 then (if j<1917 then [0, 15, 52] else (if j<1918 then [3, 15, 52] else [6, 15, 52])) else (if j<1921 then (if j<1920 then [9, 15, 52] else [12, 15, 52]) else (if j<1922 then [15, 15, 52] else [0, 16, 52]))) else (if j<1927 then (if j<1925 then (if j<1924 then [1, 16, 52] else [3, 16, 52]) else (if j<1926 then [4, 16, 52] else [6, 16, 52])) else (if j<1929 then (if j<1928 then [7, 16, 52] else [9, 16, 52]) else (if j<1930 then [12, 16, 52] else [13, 16, 52]))))) else (if j<1945 then (if j<1938 then (if j<1934 then (if j<1932 then [15, 16, 52] else (if j<1933 then [16, 16, 52] else [0, 18, 52])) else (if j<1936 then (if j<1935 then [0, 21, 52] else [3, 21, 52]) else (if j<1937 then [9, 21, 52] else [12, 21, 52]))) else (if j<1941 then (if j<1939 then [18, 21, 52] else (if j<1940 then [21, 21, 52] else [0, 22, 52])) else (if j<1943 then (if j<1942 then [1, 22, 52] else [3, 22, 52]) else (if j<1944 then [4, 22, 52] else [9, 22, 52])))) else (if j<1952 then (if j<1948 then (if j<1946 then [12, 22, 52] else (if j<1947 then [13, 22, 52] else [18, 22, 52])) else (if j<1950 then (if j<1949 then [21, 22, 52] else [22, 22, 52]) else (if j<1951 then [0, 24, 52] else [3, 24, 52]))) else (if j<1956 then (if j<1954 then (if j<1953 then [6, 24, 52] else [9, 24, 52]) else (if j<1955 then [12, 24, 52] else [15, 24, 52])) else (if j<1958 then (if j<1957 then [18, 24, 52] else [21, 24, 52]) else (if j<1959 then [24, 24, 52] else [0, 25, 52]))))))) else (if j<2017 then (if j<1988 then (if j<1974 then (if j<1967 then (if j<1963 then (if j<1961 then [1, 25, 52] else (if j<1962 then [3, 25, 52] else [4, 25, 52])) else (if j<1965 then (if j<1964 then [6, 25, 52] else [7, 25, 52]) else (if j<1966 then [9, 25, 52] else [12, 25, 52]))) else (if j<1970 then (if j<1968 then [13, 25, 52] else (if j<1969 then [15, 25, 52] else [16, 25, 52])) else (if j<1972 then (if j<1971 then [18, 25, 52] else [21, 25, 52]) else (if j<1973 then [22, 25, 52] else [24, 25, 52])))) else (if j<1981 then (if j<1977 then (if j<1975 then [25, 25, 52] else (if j<1976 then [0, 27, 52] else [0, 36, 52])) else (if j<1979 then (if j<1978 then [27, 36, 52] else [0, 39, 52]) else (if j<1980 then [3, 39, 52] else [9, 39, 52]))) else (if j<1984 then (if j<1982 then [12, 39, 52] else (if j<1983 then [27, 39, 52] else [36, 39, 52])) else (if j<1986 then (if j<1985 then [39, 39, 52] else [0, 40, 52]) else (if j<1987 then [1, 40, 52] else [3, 40, 52]))))) else (if j<2002 then (if j<1995 then (if j<1991 then (if j<1989 then [4, 40, 52] else (if j<1990 then [9, 40, 52] else [12, 40, 52])) else (if j<1993 then (if j<1992 then [13, 40, 52] else [27, 40, 52]) else (if j<1994 then [36, 40, 52] else [39, 40, 52]))) else (if j<1998 then (if j<1996 then [40, 40, 52] else (if j<1997 then [0, 42, 52] else [3, 42, 52])) else (if j<2000 then (if j<1999 then [6, 42, 52] else [9, 42, 52]) else (if j<2001 then [12, 42, 52] else [15, 42, 52])))) else (if j<2009 then (if j<2005 then (if j<2003 then [27, 42, 52] else (if j<2004 then [36, 42, 52] else [39, 42, 52])) else (if j<2007 then (if j<2006 then [42, 42, 52] else [0, 43, 52]) else (if j<2008 then [1, 43, 52] else [3, 43, 52]))) else (if j<2013 then (if j<2011 then (if j<2010 then [4, 43, 52] else [6, 43, 52]) else (if j<2012 then [7, 43, 52] else [9, 43, 52])) else (if j<2015 then (if j<2014 then [12, 43, 52] else [13, 43, 52]) else (if j<2016 then [15, 43, 52] else [16, 43, 52])))))) else (if j<2046 then (if j<2031 then (if j<2024 then (if j<2020 then (if j<2018 then [27, 43, 52] else (if j<2019 then [36, 43, 52] else [39, 43, 52])) else (if j<2022 then (if j<2021 then [40, 43, 52] else [42, 43, 52]) else (if j<2023 then [43, 43, 52] else [0, 45, 52]))) else (if j<2027 then (if j<2025 then [27, 45, 52] else (if j<2026 then [0, 48, 52] else [3, 48, 52])) else (if j<2029 then (if j<2028 then [9, 48, 52] else [12, 48, 52]) else (if j<2030 then [18, 48, 52] else [21, 48, 52])))) else (if j<2038 then (if j<2034 then (if j<2032 then [27, 48, 52] else (if j<2033 then [36, 48, 52] else [39, 48, 52])) else (if j<2036 then (if j<2035 then [45, 48, 52] else [48, 48, 52]) else (if j<2037 then [0, 49, 52] else [1, 49, 52]))) else (if j<2042 then (if j<2040 then (if j<2039 then [3, 49, 52] else [4, 49, 52]) else (if j<2041 then [9, 49, 52] else [12, 49, 52])) else (if j<2044 then (if j<2043 then [13, 49, 52] else [18, 49, 52]) else (if j<2045 then [21, 49, 52] else [22, 49, 52]))))) else (if j<2060 then (if j<2053 then (if j<2049 then (if j<2047 then [27, 49, 52] else (if j<2048 then [36, 49, 52] else [39, 49, 52])) else (if j<2051 then (if j<2050 then [40, 49, 52] else [45, 49, 52]) else (if j<2052 then [48, 49, 52] else [49, 49, 52]))) else (if j<2056 then (if j<2054 then [0, 51, 52] else (if j<2055 then [3, 51, 52] else [6, 51, 52])) else (if j<2058 then (if j<2057 then [9, 51, 52] else [12, 51, 52]) else (if j<2059 then [15, 51, 52] else [18, 51, 52])))) else (if j<2067 then (if j<2063 then (if j<2061 then [21, 51, 52] else (if j<2062 then [24, 51, 52] else [27, 51, 52])) else (if j<2065 then (if j<2064 then [36, 51, 52] else [39, 51, 52]) else (if j<2066 then [42, 51, 52] else [45, 51, 52]))) else (if j<2071 then (if j<2069 then (if j<2068 then [48, 51, 52] else [51, 51, 52]) else (if j<2070 then [0, 52, 52] else [1, 52, 52])) else (if j<2073 then (if j<2072 then [3, 52, 52] else [4, 52, 52]) else (if j<2074 then [6, 52, 52] else [7, 52, 52])))))))) else (if j<2190 then (if j<2132 then (if j<2103 then (if j<2089 then (if j<2082 then (if j<2078 then (if j<2076 then [9, 52, 52] else (if j<2077 then [12, 52, 52] else [13, 52, 52])) else (if j<2080 then (if j<2079 then [15, 52, 52] else [16, 52, 52]) else (if j<2081 then [18, 52, 52] else [21, 52, 52]))) else (if j<2085 then (if j<2083 then [22, 52, 52] else (if j<2084 then [24, 52, 52] else [25, 52, 52])) else (if j<2087 then (if j<2086 then [27, 52, 52] else [36, 52, 52]) else (if j<2088 then [39, 52, 52] else [40, 52, 52])))) else (if j<2096 then (if j<2092 then (if j<2090 then [42, 52, 52] else (if j<2091 then [43, 52, 52] else [45, 52, 52])) else (if j<2094 then (if j<2093 then [48, 52, 52] else [49, 52, 52]) else (if j<2095 then [51, 52, 52] else [52, 52, 52]))) else (if j<2099 then (if j<2097 then [0, 0, 53] else (if j<2098 then [0, 1, 53] else [0, 2, 53])) else (if j<2101 then (if j<2100 then [0, 3, 53] else [0, 4, 53]) else (if j<2102 then [1, 4, 53] else [0, 5, 53]))))) else (if j<2117 then (if j<2110 then (if j<2106 then (if j<2104 then [1, 5, 53] else (if j<2105 then [0, 6, 53] else [0, 7, 53])) else (if j<2108 then (if j<2107 then [1, 7, 53] else [0, 8, 53]) else (if j<2109 then [1, 8, 53] else [2, 8, 53]))) else (if j<2113 then (if j<2111 then [0, 9, 53] else (if j<2112 then [0, 12, 53] else [3, 12, 53])) else (if j<2115 then (if j<2114 then [9, 12, 53] else [12, 12, 53]) else (if j<2116 then [0, 13, 53] else [1, 13, 53])))) else (if j<2124 then (if j<2120 then (if j<2118 then [3, 13, 53] else (if j<2119 then [4, 13, 53] else [9, 13, 53])) else (if j<2122 then (if j<2121 then [12, 13, 53] else [13, 13, 53]) else (if j<2123 then [0, 14, 53] else [1, 14, 53]))) else (if j<2128 then (if j<2126 then (if j<2125 then [3, 14, 53] else [4, 14, 53]) else (if j<2127 then [9, 14, 53] else [12, 14, 53])) else (if j<2130 then (if j<2129 then [13, 14, 53] else [0, 15, 53]) else (if j<2131 then [3, 15, 53] else [6, 15, 53])))))) else (if j<2161 then (if j<2146 then (if j<2139 then (if j<2135 then (if j<2133 then [9, 15, 53] else (if j<2134 then [12, 15, 53] else [15, 15, 53])) else (if j<2137 then (if j<2136 then [0, 16, 53] else [1, 16, 53]) else (if j<2138 then [3, 16, 53] else [4, 16, 53]))) else (if j<2142 then (if j<2140 then [6, 16, 53] else (if j<2141 then [7, 16, 53] else [9, 16, 53])) else (if j<2144 then (if j<2143 then [12, 16, 53] else [13, 16, 53]) else (if j<2145 then [15, 16, 53] else [16, 16, 53])))) else (if j<2153 then (if j<2149 then (if j<2147 then [0, 17, 53] else (if j<2148 then [1, 17, 53] else [2, 17, 53])) else (if j<2151 then (if j<2150 then [3, 17, 53] else [4, 17, 53]) else (if j<2152 then [5, 17, 53] else [6, 17, 53]))) else (if j<2157 then (if j<2155 then (if j<2154 then [7, 17, 53] else [8, 17, 53]) else (if j<2156 then [9, 17, 53] else [12, 17, 53])) else (if j<2159 then (if j<2158 then [13, 17, 53] else [14, 17, 53]) else (if j<2160 then [15, 17, 53] else [16, 17, 53]))))) else (if j<2175 then (if j<2168 then (if j<2164 then (if j<2162 then [17, 17, 53] else (if j<2163 then [0, 18, 53] else [0, 21, 53])) else (if j<2166 then (if j<2165 then [3, 21, 53] else [9, 21, 53]) else (if j<2167 then [12, 21, 53] else [0, 22, 53]))) else (if j<2171 then (if j<2169 then [1, 22, 53] else (if j<2170 then [3, 22, 53] else [4, 22, 53])) else (if j<2173 then (if j<2172 then [9, 22, 53] else [12, 22, 53]) else (if j<2174 then [13, 22, 53] else [0, 24, 53])))) else (if j<2182 then (if j<2178 then (if j<2176 then [3, 24, 53] else (if j<2177 then [6, 24, 53] else [9, 24, 53])) else (if j<2180 then (if j<2179 then [12, 24, 53] else [15, 24, 53]) else (if j<2181 then [18, 24, 53] else [21, 24, 53]))) else (if j<2186 then (if j<2184 then (if j<2183 then [24, 24, 53] else [0, 25, 53]) else (if j<2185 then [1, 25, 53] else [3, 25, 53])) else (if j<2188 then (if j<2187 then [4, 25, 53] else [6, 25, 53]) else (if j<2189 then [7, 25, 53] else [9, 25, 53]))))))) else (if j<2248 then (if j<2219 then (if j<2204 then (if j<2197 then (if j<2193 then (if j<2191 then [12, 25, 53] else (if j<2192 then [13, 25, 53] else [15, 25, 53])) else (if j<2195 then (if j<2194 then [16, 25, 53] else [18, 25, 53]) else (if j<2196 then [21, 25, 53] else [22, 25, 53]))) else (if j<2200 then (if j<2198 then [24, 25, 53] else (if j<2199 then [25, 25, 53] else [0, 26, 53])) else (if j<2202 then (if j<2201 then [1, 26, 53] else [2, 26, 53]) else (if j<2203 then [3, 26, 53] else [4, 26, 53])))) else (if j<2211 then (if j<2207 then (if j<2205 then [5, 26, 53] else (if j<2206 then [6, 26, 53] else [7, 26, 53])) else (if j<2209 then (if j<2208 then [8, 26, 53] else [9, 26, 53]) else (if j<2210 then [12, 26, 53] else [13, 26, 53]))) else (if j<2215 then (if j<2213 then (if j<2212 then [14, 26, 53] else [15, 26, 53]) else (if j<2214 then [16, 26, 53] else [17, 26, 53])) else (if j<2217 then (if j<2216 then [18, 26, 53] else [21, 26, 53]) else (if j<2218 then [22, 26, 53] else [24, 26, 53]))))) else (if j<2233 then (if j<2226 then (if j<2222 then (if j<2220 then [25, 26, 53] else (if j<2221 then [26, 26, 53] else [0, 27, 53])) else (if j<2224 then (if j<2223 then [0, 36, 53] else [27, 36, 53]) else (if j<2225 then [0, 39, 53] else [3, 39, 53]))) else (if j<2229 then (if j<2227 then [9, 39, 53] else (if j<2228 then [12, 39, 53] else [27, 39, 53])) else (if j<2231 then (if j<2230 then [36, 39, 53] else [39, 39, 53]) else (if j<2232 then [0, 40, 53] else [1, 40, 53])))) else (if j<2240 then (if j<2236 then (if j<2234 then [3, 40, 53] else (if j<2235 then [4, 40, 53] else [9, 40, 53])) else (if j<2238 then (if j<2237 then [12, 40, 53] else [13, 40, 53]) else (if j<2239 then [27, 40, 53] else [36, 40, 53]))) else (if j<2244 then (if j<2242 then (if j<2241 then [39, 40, 53] else [40, 40, 53]) else (if j<2243 then [0, 41, 53] else [1, 41, 53])) else (if j<2246 then (if j<2245 then [3, 41, 53] else [4, 41, 53]) else (if j<2247 then [9, 41, 53] else [12, 41, 53])))))) else (if j<2277 then (if j<2262 then (if j<2255 then (if j<2251 then (if j<2249 then [13, 41, 53] else (if j<2250 then [27, 41, 53] else [36, 41, 53])) else (if j<2253 then (if j<2252 then [39, 41, 53] else [40, 41, 53]) else (if j<2254 then [0, 42, 53] else [3, 42, 53]))) else (if j<2258 then (if j<2256 then [6, 42, 53] else (if j<2257 then [9, 42, 53] else [12, 42, 53])) else (if j<2260 then (if j<2259 then [15, 42, 53] else [27, 42, 53]) else (if j<2261 then [36, 42, 53] else [39, 42, 53])))) else (if j<2269 then (if j<2265 then (if j<2263 then [42, 42, 53] else (if j<2264 then [0, 43, 53] else [1, 43, 53])) else (if j<2267 then (if j<2266 then [3, 43, 53] else [4, 43, 53]) else (if j<2268 then [6, 43, 53] else [7, 43, 53]))) else (if j<2273 then (if j<2271 then (if j<2270 then [9, 43, 53] else [12, 43, 53]) else (if j<2272 then [13, 43, 53] else [15, 43, 53])) else (if j<2275 then (if j<2274 then [16, 43, 53] else [27, 43, 53]) else (if j<2276 then [36, 43, 53] else [39, 43, 53]))))) else (if j<2291 then (if j<2284 then (if j<2280 then (if j<2278 then [40, 43, 53] else (if j<2279 then [42, 43, 53] else [43, 43, 53])) else (if j<2282 then (if j<2281 then [0, 44, 53] else [1, 44, 53]) else (if j<2283 then [2, 44, 53] else [3, 44, 53]))) else (if j<2287 then (if j<2285 then [4, 44, 53] else (if j<2286 then [5, 44, 53] else [6, 44, 53])) else (if j<2289 then (if j<2288 then [7, 44, 53] else [8, 44, 53]) else (if j<2290 then [9, 44, 53] else [12, 44, 53])))) else (if j<2298 then (if j<2294 then (if j<2292 then [13, 44, 53] else (if j<2293 then [14, 44, 53] else [15, 44, 53])) else (if j<2296 then (if j<2295 then [16, 44, 53] else [17, 44, 53]) else (if j<2297 then [27, 44, 53] else [36, 44, 53]))) else (if j<2302 then (if j<2300 then (if j<2299 then [39, 44, 53] else [40, 44, 53]) else (if j<2301 then [41, 44, 53] else [42, 44, 53])) else (if j<2304 then (if j<2303 then [43, 44, 53] else [44, 44, 53]) else (if j<2305 then [0, 45, 53] else [27, 45, 53]))))))))) else (if j<2537 then (if j<2421 then (if j<2363 then (if j<2334 then (if j<2320 then (if j<2313 then (if j<2309 then (if j<2307 then [0, 48, 53] else (if j<2308 then [3, 48, 53] else [9, 48, 53])) else (if j<2311 then (if j<2310 then [12, 48, 53] else [27, 48, 53]) else (if j<2312 then [36, 48, 53] else [39, 48, 53]))) else (if j<2316 then (if j<2314 then [0, 49, 53] else (if j<2315 then [1, 49, 53] else [3, 49, 53])) else (if j<2318 then (if j<2317 then [4, 49, 53] else [9, 49, 53]) else (if j<2319 then [12, 49, 53] else [13, 49, 53])))) else (if j<2327 then (if j<2323 then (if j<2321 then [27, 49, 53] else (if j<2322 then [36, 49, 53] else [39, 49, 53])) else (if j<2325 then (if j<2324 then [40, 49, 53] else [0, 51, 53]) else (if j<2326 then [3, 51, 53] else [6, 51, 53]))) else (if j<2330 then (if j<2328 then [9, 51, 53] else (if j<2329 then [12, 51, 53] else [15, 51, 53])) else (if j<2332 then (if j<2331 then [18, 51, 53] else [21, 51, 53]) else (if j<2333 then [24, 51, 53] else [27, 51, 53]))))) else (if j<2348 then (if j<2341 then (if j<2337 then (if j<2335 then [36, 51, 53] else (if j<2336 then [39, 51, 53] else [42, 51, 53])) else (if j<2339 then (if j<2338 then [45, 51, 53] else [48, 51, 53]) else (if j<2340 then [51, 51, 53] else [0, 52, 53]))) else (if j<2344 then (if j<2342 then [1, 52, 53] else (if j<2343 then [3, 52, 53] else [4, 52, 53])) else (if j<2346 then (if j<2345 then [6, 52, 53] else [7, 52, 53]) else (if j<2347 then [9, 52, 53] else [12, 52, 53])))) else (if j<2355 then (if j<2351 then (if j<2349 then [13, 52, 53] else (if j<2350 then [15, 52, 53] else [16, 52, 53])) else (if j<2353 then (if j<2352 then [18, 52, 53] else [21, 52, 53]) else (if j<2354 then [22, 52, 53] else [24, 52, 53]))) else (if j<2359 then (if j<2357 then (if j<2356 then [25, 52, 53] else [27, 52, 53]) else (if j<2358 then [36, 52, 53] else [39, 52, 53])) else (if j<2361 then (if j<2360 then [40, 52, 53] else [42, 52, 53]) else (if j<2362 then [43, 52, 53] else [45, 52, 53])))))) else (if j<2392 then (if j<2377 then (if j<2370 then (if j<2366 then (if j<2364 then [48, 52, 53] else (if j<2365 then [49, 52, 53] else [51, 52, 53])) else (if j<2368 then (if j<2367 then [52, 52, 53] else [0, 53, 53]) else (if j<2369 then [1, 53, 53] else [2, 53, 53]))) else (if j<2373 then (if j<2371 then [3, 53, 53] else (if j<2372 then [4, 53, 53] else [5, 53, 53])) else (if j<2375 then (if j<2374 then [6, 53, 53] else [7, 53, 53]) else (if j<2376 then [8, 53, 53] else [9, 53, 53])))) else (if j<2384 then (if j<2380 then (if j<2378 then [12, 53, 53] else (if j<2379 then [13, 53, 53] else [14, 53, 53])) else (if j<2382 then (if j<2381 then [15, 53, 53] else [16, 53, 53]) else (if j<2383 then [17, 53, 53] else [18, 53, 53]))) else (if j<2388 then (if j<2386 then (if j<2385 then [21, 53, 53] else [22, 53, 53]) else (if j<2387 then [24, 53, 53] else [25, 53, 53])) else (if j<2390 then (if j<2389 then [26, 53, 53] else [27, 53, 53]) else (if j<2391 then [36, 53, 53] else [39, 53, 53]))))) else (if j<2406 then (if j<2399 then (if j<2395 then (if j<2393 then [40, 53, 53] else (if j<2394 then [41, 53, 53] else [42, 53, 53])) else (if j<2397 then (if j<2396 then [43, 53, 53] else [44, 53, 53]) else (if j<2398 then [45, 53, 53] else [48, 53, 53]))) else (if j<2402 then (if j<2400 then [49, 53, 53] else (if j<2401 then [51, 53, 53] else [52, 53, 53])) else (if j<2404 then (if j<2403 then [53, 53, 53] else [0, 0, 54]) else (if j<2405 then [0, 27, 54] else [27, 27, 54])))) else (if j<2413 then (if j<2409 then (if j<2407 then [0, 54, 54] else (if j<2408 then [27, 54, 54] else [54, 54, 54])) else (if j<2411 then (if j<2410 then [0, 0, 63] else [0, 9, 63]) else (if j<2412 then [9, 9, 63] else [0, 27, 63]))) else (if j<2417 then (if j<2415 then (if j<2414 then [27, 27, 63] else [0, 36, 63]) else (if j<2416 then [9, 36, 63] else [27, 36, 63])) else (if j<2419 then (if j<2418 then [36, 36, 63] else [0, 54, 63]) else (if j<2420 then [27, 54, 63] else [54, 54, 63]))))))) else (if j<2479 then (if j<2450 then (if j<2435 then (if j<2428 then (if j<2424 then (if j<2422 then [0, 63, 63] else (if j<2423 then [9, 63, 63] else [27, 63, 63])) else (if j<2426 then (if j<2425 then [36, 63, 63] else [54, 63, 63]) else (if j<2427 then [63, 63, 63] else [0, 0, 66]))) else (if j<2431 then (if j<2429 then [0, 3, 66] else (if j<2430 then [0, 9, 66] else [9, 9, 66])) else (if j<2433 then (if j<2432 then [0, 12, 66] else [3, 12, 66]) else (if j<2434 then [9, 12, 66] else [12, 12, 66])))) else (if j<2442 then (if j<2438 then (if j<2436 then [0, 27, 66] else (if j<2437 then [0, 36, 66] else [9, 36, 66])) else (if j<2440 then (if j<2439 then [27, 36, 66] else [36, 36, 66]) else (if j<2441 then [0, 39, 66] else [3, 39, 66]))) else (if j<2446 then (if j<2444 then (if j<2443 then [9, 39, 66] else [12, 39, 66]) else (if j<2445 then [27, 39, 66] else [36, 39, 66])) else (if j<2448 then (if j<2447 then [39, 39, 66] else [0, 54, 66]) else (if j<2449 then [0, 63, 66] else [9, 63, 66]))))) else (if j<2464 then (if j<2457 then (if j<2453 then (if j<2451 then [27, 63, 66] else (if j<2452 then [36, 63, 66] else [54, 63, 66])) else (if j<2455 then (if j<2454 then [63, 63, 66] else [0, 66, 66]) else (if j<2456 then [3, 66, 66] else [9, 66, 66]))) else (if j<2460 then (if j<2458 then [12, 66, 66] else (if j<2459 then [27, 66, 66] else [36, 66, 66])) else (if j<2462 then (if j<2461 then [39, 66, 66] else [54, 66, 66]) else (if j<2463 then [63, 66, 66] else [66, 66, 66])))) else (if j<2471 then (if j<2467 then (if j<2465 then [0, 0, 67] else (if j<2466 then [0, 1, 67] else [0, 3, 67])) else (if j<2469 then (if j<2468 then [0, 4, 67] else [1, 4, 67]) else (if j<2470 then [0, 9, 67] else [0, 12, 67]))) else (if j<2475 then (if j<2473 then (if j<2472 then [3, 12, 67] else [9, 12, 67]) else (if j<2474 then [12, 12, 67] else [0, 13, 67])) else (if j<2477 then (if j<2476 then [1, 13, 67] else [3, 13, 67]) else (if j<2478 then [4, 13, 67] else [9, 13, 67])))))) else (if j<2508 then (if j<2493 then (if j<2486 then (if j<2482 then (if j<2480 then [12, 13, 67] else (if j<2481 then [13, 13, 67] else [0, 27, 67])) else (if j<2484 then (if j<2483 then [0, 36, 67] else [27, 36, 67]) else (if j<2485 then [0, 39, 67] else [3, 39, 67]))) else (if j<2489 then (if j<2487 then [9, 39, 67] else (if j<2488 then [12, 39, 67] else [27, 39, 67])) else (if j<2491 then (if j<2490 then [36, 39, 67] else [39, 39, 67]) else (if j<2492 then [0, 40, 67] else [1, 40, 67])))) else (if j<2500 then (if j<2496 then (if j<2494 then [3, 40, 67] else (if j<2495 then [4, 40, 67] else [9, 40, 67])) else (if j<2498 then (if j<2497 then [12, 40, 67] else [13, 40, 67]) else (if j<2499 then [27, 40, 67] else [36, 40, 67]))) else (if j<2504 then (if j<2502 then (if j<2501 then [39, 40, 67] else [40, 40, 67]) else (if j<2503 then [0, 54, 67] else [0, 63, 67])) else (if j<2506 then (if j<2505 then [27, 63, 67] else [54, 63, 67]) else (if j<2507 then [0, 66, 67] else [3, 66, 67]))))) else (if j<2522 then (if j<2515 then (if j<2511 then (if j<2509 then [9, 66, 67] else (if j<2510 then [12, 66, 67] else [27, 66, 67])) else (if j<2513 then (if j<2512 then [36, 66, 67] else [39, 66, 67]) else (if j<2514 then [54, 66, 67] else [63, 66, 67]))) else (if j<2518 then (if j<2516 then [66, 66, 67] else (if j<2517 then [0, 67, 67] else [1, 67, 67])) else (if j<2520 then (if j<2519 then [3, 67, 67] else [4, 67, 67]) else (if j<2521 then [9, 67, 67] else [12, 67, 67])))) else (if j<2529 then (if j<2525 then (if j<2523 then [13, 67, 67] else (if j<2524 then [27, 67, 67] else [36, 67, 67])) else (if j<2527 then (if j<2526 then [39, 67, 67] else [40, 67, 67]) else (if j<2528 then [54, 67, 67] else [63, 67, 67]))) else (if j<2533 then (if j<2531 then (if j<2530 then [66, 67, 67] else [67, 67, 67]) else (if j<2532 then [0, 0, 72] else [0, 9, 72])) else (if j<2535 then (if j<2534 then [9, 9, 72] else [0, 18, 72]) else (if j<2536 then [9, 18, 72] else [18, 18, 72])))))))) else (if j<2652 then (if j<2594 then (if j<2565 then (if j<2551 then (if j<2544 then (if j<2540 then (if j<2538 then [0, 27, 72] else (if j<2539 then [27, 27, 72] else [0, 36, 72])) else (if j<2542 then (if j<2541 then [9, 36, 72] else [27, 36, 72]) else (if j<2543 then [36, 36, 72] else [0, 45, 72]))) else (if j<2547 then (if j<2545 then [9, 45, 72] else (if j<2546 then [18, 45, 72] else [27, 45, 72])) else (if j<2549 then (if j<2548 then [36, 45, 72] else [45, 45, 72]) else (if j<2550 then [0, 54, 72] else [27, 54, 72])))) else (if j<2558 then (if j<2554 then (if j<2552 then [54, 54, 72] else (if j<2553 then [0, 63, 72] else [9, 63, 72])) else (if j<2556 then (if j<2555 then [27, 63, 72] else [36, 63, 72]) else (if j<2557 then [54, 63, 72] else [63, 63, 72]))) else (if j<2561 then (if j<2559 then [0, 72, 72] else (if j<2560 then [9, 72, 72] else [18, 72, 72])) else (if j<2563 then (if j<2562 then [27, 72, 72] else [36, 72, 72]) else (if j<2564 then [45, 72, 72] else [54, 72, 72]))))) else (if j<2579 then (if j<2572 then (if j<2568 then (if j<2566 then [63, 72, 72] else (if j<2567 then [72, 72, 72] else [0, 0, 75])) else (if j<2570 then (if j<2569 then [0, 3, 75] else [0, 9, 75]) else (if j<2571 then [9, 9, 75] else [0, 12, 75]))) else (if j<2575 then (if j<2573 then [3, 12, 75] else (if j<2574 then [9, 12, 75] else [12, 12, 75])) else (if j<2577 then (if j<2576 then [0, 18, 75] else [9, 18, 75]) else (if j<2578 then [18, 18, 75] else [0, 21, 75])))) else (if j<2586 then (if j<2582 then (if j<2580 then [3, 21, 75] else (if j<2581 then [9, 21, 75] else [12, 21, 75])) else (if j<2584 then (if j<2583 then [18, 21, 75] else [21, 21, 75]) else (if j<2585 then [0, 27, 75] else [0, 36, 75]))) else (if j<2590 then (if j<2588 then (if j<2587 then [9, 36, 75] else [27, 36, 75]) else (if j<2589 then [36, 36, 75] else [0, 39, 75])) else (if j<2592 then (if j<2591 then [3, 39, 75] else [9, 39, 75]) else (if j<2593 then [12, 39, 75] else [27, 39, 75])))))) else (if j<2623 then (if j<2608 then (if j<2601 then (if j<2597 then (if j<2595 then [36, 39, 75] else (if j<2596 then [39, 39, 75] else [0, 45, 75])) else (if j<2599 then (if j<2598 then [9, 45, 75] else [18, 45, 75]) else (if j<2600 then [27, 45, 75] else [36, 45, 75]))) else (if j<2604 then (if j<2602 then [45, 45, 75] else (if j<2603 then [0, 48, 75] else [3, 48, 75])) else (if j<2606 then (if j<2605 then [9, 48, 75] else [12, 48, 75]) else (if j<2607 then [18, 48, 75] else [21, 48, 75])))) else (if j<2615 then (if j<2611 then (if j<2609 then [27, 48, 75] else (if j<2610 then [36, 48, 75] else [39, 48, 75])) else (if j<2613 then (if j<2612 then [45, 48, 75] else [48, 48, 75]) else (if j<2614 then [0, 54, 75] else [0, 63, 75]))) else (if j<2619 then (if j<2617 then (if j<2616 then [9, 63, 75] else [27, 63, 75]) else (if j<2618 then [36, 63, 75] else [54, 63, 75])) else (if j<2621 then (if j<2620 then [63, 63, 75] else [0, 66, 75]) else (if j<2622 then [3, 66, 75] else [9, 66, 75]))))) else (if j<2637 then (if j<2630 then (if j<2626 then (if j<2624 then [12, 66, 75] else (if j<2625 then [27, 66, 75] else [36, 66, 75])) else (if j<2628 then (if j<2627 then [39, 66, 75] else [54, 66, 75]) else (if j<2629 then [63, 66, 75] else [66, 66, 75]))) else (if j<2633 then (if j<2631 then [0, 72, 75] else (if j<2632 then [9, 72, 75] else [18, 72, 75])) else (if j<2635 then (if j<2634 then [27, 72, 75] else [36, 72, 75]) else (if j<2636 then [45, 72, 75] else [54, 72, 75])))) else (if j<2644 then (if j<2640 then (if j<2638 then [63, 72, 75] else (if j<2639 then [72, 72, 75] else [0, 75, 75])) else (if j<2642 then (if j<2641 then [3, 75, 75] else [9, 75, 75]) else (if j<2643 then [12, 75, 75] else [18, 75, 75]))) else (if j<2648 then (if j<2646 then (if j<2645 then [21, 75, 75] else [27, 75, 75]) else (if j<2647 then [36, 75, 75] else [39, 75, 75])) else (if j<2650 then (if j<2649 then [45, 75, 75] else [48, 75, 75]) else (if j<2651 then [54, 75, 75] else [63, 75, 75]))))))) else (if j<2710 then (if j<2681 then (if j<2666 then (if j<2659 then (if j<2655 then (if j<2653 then [66, 75, 75] else (if j<2654 then [72, 75, 75] else [75, 75, 75])) else (if j<2657 then (if j<2656 then [0, 0, 76] else [0, 1, 76]) else (if j<2658 then [0, 3, 76] else [0, 4, 76]))) else (if j<2662 then (if j<2660 then [1, 4, 76] else (if j<2661 then [0, 9, 76] else [0, 12, 76])) else (if j<2664 then (if j<2663 then [3, 12, 76] else [9, 12, 76]) else (if j<2665 then [12, 12, 76] else [0, 13, 76])))) else (if j<2673 then (if j<2669 then (if j<2667 then [1, 13, 76] else (if j<2668 then [3, 13, 76] else [4, 13, 76])) else (if j<2671 then (if j<2670 then [9, 13, 76] else [12, 13, 76]) else (if j<2672 then [13, 13, 76] else [0, 18, 76]))) else (if j<2677 then (if j<2675 then (if j<2674 then [0, 21, 76] else [3, 21, 76]) else (if j<2676 then [9, 21, 76] else [12, 21, 76])) else (if j<2679 then (if j<2678 then [18, 21, 76] else [21, 21, 76]) else (if j<2680 then [0, 22, 76] else [1, 22, 76]))))) else (if j<2695 then (if j<2688 then (if j<2684 then (if j<2682 then [3, 22, 76] else (if j<2683 then [4, 22, 76] else [9, 22, 76])) else (if j<2686 then (if j<2685 then [12, 22, 76] else [13, 22, 76]) else (if j<2687 then [18, 22, 76] else [21, 22, 76]))) else (if j<2691 then (if j<2689 then [22, 22, 76] else (if j<2690 then [0, 27, 76] else [0, 36, 76])) else (if j<2693 then (if j<2692 then [27, 36, 76] else [0, 39, 76]) else (if j<2694 then [3, 39, 76] else [9, 39, 76])))) else (if j<2702 then (if j<2698 then (if j<2696 then [12, 39, 76] else (if j<2697 then [27, 39, 76] else [36, 39, 76])) else (if j<2700 then (if j<2699 then [39, 39, 76] else [0, 40, 76]) else (if j<2701 then [1, 40, 76] else [3, 40, 76]))) else (if j<2706 then (if j<2704 then (if j<2703 then [4, 40, 76] else [9, 40, 76]) else (if j<2705 then [12, 40, 76] else [13, 40, 76])) else (if j<2708 then (if j<2707 then [27, 40, 76] else [36, 40, 76]) else (if j<2709 then [39, 40, 76] else [40, 40, 76])))))) else (if j<2739 then (if j<2724 then (if j<2717 then (if j<2713 then (if j<2711 then [0, 45, 76] else (if j<2712 then [27, 45, 76] else [0, 48, 76])) else (if j<2715 then (if j<2714 then [3, 48, 76] else [9, 48, 76]) else (if j<2716 then [12, 48, 76] else [18, 48, 76]))) else (if j<2720 then (if j<2718 then [21, 48, 76] else (if j<2719 then [27, 48, 76] else [36, 48, 76])) else (if j<2722 then (if j<2721 then [39, 48, 76] else [45, 48, 76]) else (if j<2723 then [48, 48, 76] else [0, 49, 76])))) else (if j<2731 then (if j<2727 then (if j<2725 then [1, 49, 76] else (if j<2726 then [3, 49, 76] else [4, 49, 76])) else (if j<2729 then (if j<2728 then [9, 49, 76] else [12, 49, 76]) else (if j<2730 then [13, 49, 76] else [18, 49, 76]))) else (if j<2735 then (if j<2733 then (if j<2732 then [21, 49, 76] else [22, 49, 76]) else (if j<2734 then [27, 49, 76] else [36, 49, 76])) else (if j<2737 then (if j<2736 then [39, 49, 76] else [40, 49, 76]) else (if j<2738 then [45, 49, 76] else [48, 49, 76]))))) else (if j<2753 then (if j<2746 then (if j<2742 then (if j<2740 then [49, 49, 76] else (if j<2741 then [0, 54, 76] else [0, 63, 76])) else (if j<2744 then (if j<2743 then [27, 63, 76] else [54, 63, 76]) else (if j<2745 then [0, 66, 76] else [3, 66, 76]))) else (if j<2749 then (if j<2747 then [9, 66, 76] else (if j<2748 then [12, 66, 76] else [27, 66, 76])) else (if j<2751 then (if j<2750 then [36, 66, 76] else [39, 66, 76]) else (if j<2752 then [54, 66, 76] else [63, 66, 76])))) else (if j<2760 then (if j<2756 then (if j<2754 then [66, 66, 76] else (if j<2755 then [0, 67, 76] else [1, 67, 76])) else (if j<2758 then (if j<2757 then [3, 67, 76] else [4, 67, 76]) else (if j<2759 then [9, 67, 76] else [12, 67, 76]))) else (if j<2764 then (if j<2762 then (if j<2761 then [13, 67, 76] else [27, 67, 76]) else (if j<2763 then [36, 67, 76] else [39, 67, 76])) else (if j<2766 then (if j<2765 then [40, 67, 76] else [54, 67, 76]) else (if j<2767 then [63, 67, 76] else [66, 67, 76])))))))))) else (if j<3229 then (if j<2998 then (if j<2883 then (if j<2825 then (if j<2796 then (if j<2782 then (if j<2775 then (if j<2771 then (if j<2769 then [67, 67, 76] else (if j<2770 then [0, 72, 76] else [27, 72, 76])) else (if j<2773 then (if j<2772 then [54, 72, 76] else [0, 75, 76]) else (if j<2774 then [3, 75, 76] else [9, 75, 76]))) else (if j<2778 then (if j<2776 then [12, 75, 76] else (if j<2777 then [18, 75, 76] else [21, 75, 76])) else (if j<2780 then (if j<2779 then [27, 75, 76] else [36, 75, 76]) else (if j<2781 then [39, 75, 76] else [45, 75, 76])))) else (if j<2789 then (if j<2785 then (if j<2783 then [48, 75, 76] else (if j<2784 then [54, 75, 76] else [63, 75, 76])) else (if j<2787 then (if j<2786 then [66, 75, 76] else [72, 75, 76]) else (if j<2788 then [75, 75, 76] else [0, 76, 76]))) else (if j<2792 then (if j<2790 then [1, 76, 76] else (if j<2791 then [3, 76, 76] else [4, 76, 76])) else (if j<2794 then (if j<2793 then [9, 76, 76] else [12, 76, 76]) else (if j<2795 then [13, 76, 76] else [18, 76, 76]))))) else (if j<2810 then (if j<2803 then (if j<2799 then (if j<2797 then [21, 76, 76] else (if j<2798 then [22, 76, 76] else [27, 76, 76])) else (if j<2801 then (if j<2800 then [36, 76, 76] else [39, 76, 76]) else (if j<2802 then [40, 76, 76] else [45, 76, 76]))) else (if j<2806 then (if j<2804 then [48, 76, 76] else (if j<2805 then [49, 76, 76] else [54, 76, 76])) else (if j<2808 then (if j<2807 then [63, 76, 76] else [66, 76, 76]) else (if j<2809 then [67, 76, 76] else [72, 76, 76])))) else (if j<2817 then (if j<2813 then (if j<2811 then [75, 76, 76] else (if j<2812 then [76, 76, 76] else [0, 0, 78])) else (if j<2815 then (if j<2814 then [0, 3, 78] else [0, 6, 78]) else (if j<2816 then [0, 9, 78] else [9, 9, 78]))) else (if j<2821 then (if j<2819 then (if j<2818 then [0, 12, 78] else [3, 12, 78]) else (if j<2820 then [9, 12, 78] else [12, 12, 78])) else (if j<2823 then (if j<2822 then [0, 15, 78] else [3, 15, 78]) else (if j<2824 then [9, 15, 78] else [12, 15, 78])))))) else (if j<2854 then (if j<2839 then (if j<2832 then (if j<2828 then (if j<2826 then [0, 18, 78] else (if j<2827 then [9, 18, 78] else [18, 18, 78])) else (if j<2830 then (if j<2829 then [0, 21, 78] else [3, 21, 78]) else (if j<2831 then [9, 21, 78] else [12, 21, 78]))) else (if j<2835 then (if j<2833 then [18, 21, 78] else (if j<2834 then [21, 21, 78] else [0, 24, 78])) else (if j<2837 then (if j<2836 then [3, 24, 78] else [6, 24, 78]) else (if j<2838 then [9, 24, 78] else [12, 24, 78])))) else (if j<2846 then (if j<2842 then (if j<2840 then [15, 24, 78] else (if j<2841 then [18, 24, 78] else [21, 24, 78])) else (if j<2844 then (if j<2843 then [24, 24, 78] else [0, 27, 78]) else (if j<2845 then [0, 36, 78] else [9, 36, 78]))) else (if j<2850 then (if j<2848 then (if j<2847 then [27, 36, 78] else [36, 36, 78]) else (if j<2849 then [0, 39, 78] else [3, 39, 78])) else (if j<2852 then (if j<2851 then [9, 39, 78] else [12, 39, 78]) else (if j<2853 then [27, 39, 78] else [36, 39, 78]))))) else (if j<2868 then (if j<2861 then (if j<2857 then (if j<2855 then [39, 39, 78] else (if j<2856 then [0, 42, 78] else [3, 42, 78])) else (if j<2859 then (if j<2858 then [9, 42, 78] else [12, 42, 78]) else (if j<2860 then [27, 42, 78] else [36, 42, 78]))) else (if j<2864 then (if j<2862 then [39, 42, 78] else (if j<2863 then [0, 45, 78] else [9, 45, 78])) else (if j<2866 then (if j<2865 then [18, 45, 78] else [27, 45, 78]) else (if j<2867 then [36, 45, 78] else [45, 45, 78])))) else (if j<2875 then (if j<2871 then (if j<2869 then [0, 48, 78] else (if j<2870 then [3, 48, 78] else [9, 48, 78])) else (if j<2873 then (if j<2872 then [12, 48, 78] else [18, 48, 78]) else (if j<2874 then [21, 48, 78] else [27, 48, 78]))) else (if j<2879 then (if j<2877 then (if j<2876 then [36, 48, 78] else [39, 48, 78]) else (if j<2878 then [45, 48, 78] else [48, 48, 78])) else (if j<2881 then (if j<2880 then [0, 51, 78] else [3, 51, 78]) else (if j<2882 then [6, 51, 78] else [9, 51, 78]))))))) else (if j<2940 then (if j<2911 then (if j<2897 then (if j<2890 then (if j<2886 then (if j<2884 then [12, 51, 78] else (if j<2885 then [15, 51, 78] else [18, 51, 78])) else (if j<2888 then (if j<2887 then [21, 51, 78] else [24, 51, 78]) else (if j<2889 then [27, 51, 78] else [36, 51, 78]))) else (if j<2893 then (if j<2891 then [39, 51, 78] else (if j<2892 then [42, 51, 78] else [45, 51, 78])) else (if j<2895 then (if j<2894 then [48, 51, 78] else [51, 51, 78]) else (if j<2896 then [0, 54, 78] else [0, 63, 78])))) else (if j<2904 then (if j<2900 then (if j<2898 then [9, 63, 78] else (if j<2899 then [27, 63, 78] else [36, 63, 78])) else (if j<2902 then (if j<2901 then [0, 66, 78] else [3, 66, 78]) else (if j<2903 then [9, 66, 78] else [12, 66, 78]))) else (if j<2907 then (if j<2905 then [27, 66, 78] else (if j<2906 then [36, 66, 78] else [39, 66, 78])) else (if j<2909 then (if j<2908 then [0, 72, 78] else [9, 72, 78]) else (if j<2910 then [18, 72, 78] else [27, 72, 78]))))) else (if j<2925 then (if j<2918 then (if j<2914 then (if j<2912 then [36, 72, 78] else (if j<2913 then [45, 72, 78] else [54, 72, 78])) else (if j<2916 then (if j<2915 then [63, 72, 78] else [72, 72, 78]) else (if j<2917 then [0, 75, 78] else [3, 75, 78]))) else (if j<2921 then (if j<2919 then [9, 75, 78] else (if j<2920 then [12, 75, 78] else [18, 75, 78])) else (if j<2923 then (if j<2922 then [21, 75, 78] else [27, 75, 78]) else (if j<2924 then [36, 75, 78] else [39, 75, 78])))) else (if j<2932 then (if j<2928 then (if j<2926 then [45, 75, 78] else (if j<2927 then [48, 75, 78] else [54, 75, 78])) else (if j<2930 then (if j<2929 then [63, 75, 78] else [66, 75, 78]) else (if j<2931 then [72, 75, 78] else [75, 75, 78]))) else (if j<2936 then (if j<2934 then (if j<2933 then [0, 78, 78] else [3, 78, 78]) else (if j<2935 then [6, 78, 78] else [9, 78, 78])) else (if j<2938 then (if j<2937 then [12, 78, 78] else [15, 78, 78]) else (if j<2939 then [18, 78, 78] else [21, 78, 78])))))) else (if j<2969 then (if j<2954 then (if j<2947 then (if j<2943 then (if j<2941 then [24, 78, 78] else (if j<2942 then [27, 78, 78] else [36, 78, 78])) else (if j<2945 then (if j<2944 then [39, 78, 78] else [42, 78, 78]) else (if j<2946 then [45, 78, 78] else [48, 78, 78]))) else (if j<2950 then (if j<2948 then [51, 78, 78] else (if j<2949 then [54, 78, 78] else [63, 78, 78])) else (if j<2952 then (if j<2951 then [66, 78, 78] else [72, 78, 78]) else (if j<2953 then [75, 78, 78] else [78, 78, 78])))) else (if j<2961 then (if j<2957 then (if j<2955 then [0, 0, 79] else (if j<2956 then [0, 1, 79] else [0, 3, 79])) else (if j<2959 then (if j<2958 then [0, 4, 79] else [1, 4, 79]) else (if j<2960 then [0, 6, 79] else [0, 7, 79]))) else (if j<2965 then (if j<2963 then (if j<2962 then [1, 7, 79] else [0, 9, 79]) else (if j<2964 then [0, 12, 79] else [3, 12, 79])) else (if j<2967 then (if j<2966 then [9, 12, 79] else [12, 12, 79]) else (if j<2968 then [0, 13, 79] else [1, 13, 79]))))) else (if j<2983 then (if j<2976 then (if j<2972 then (if j<2970 then [3, 13, 79] else (if j<2971 then [4, 13, 79] else [9, 13, 79])) else (if j<2974 then (if j<2973 then [12, 13, 79] else [13, 13, 79]) else (if j<2975 then [0, 15, 79] else [3, 15, 79]))) else (if j<2979 then (if j<2977 then [9, 15, 79] else (if j<2978 then [12, 15, 79] else [0, 16, 79])) else (if j<2981 then (if j<2980 then [1, 16, 79] else [3, 16, 79]) else (if j<2982 then [4, 16, 79] else [9, 16, 79])))) else (if j<2990 then (if j<2986 then (if j<2984 then [12, 16, 79] else (if j<2985 then [13, 16, 79] else [0, 18, 79])) else (if j<2988 then (if j<2987 then [0, 21, 79] else [3, 21, 79]) else (if j<2989 then [9, 21, 79] else [12, 21, 79]))) else (if j<2994 then (if j<2992 then (if j<2991 then [18, 21, 79] else [21, 21, 79]) else (if j<2993 then [0, 22, 79] else [1, 22, 79])) else (if j<2996 then (if j<2995 then [3, 22, 79] else [4, 22, 79]) else (if j<2997 then [9, 22, 79] else [12, 22, 79])))))))) else (if j<3113 then (if j<3055 then (if j<3026 then (if j<3012 then (if j<3005 then (if j<3001 then (if j<2999 then [13, 22, 79] else (if j<3000 then [18, 22, 79] else [21, 22, 79])) else (if j<3003 then (if j<3002 then [22, 22, 79] else [0, 24, 79]) else (if j<3004 then [3, 24, 79] else [6, 24, 79]))) else (if j<3008 then (if j<3006 then [9, 24, 79] else (if j<3007 then [12, 24, 79] else [15, 24, 79])) else (if j<3010 then (if j<3009 then [18, 24, 79] else [21, 24, 79]) else (if j<3011 then [24, 24, 79] else [0, 25, 79])))) else (if j<3019 then (if j<3015 then (if j<3013 then [1, 25, 79] else (if j<3014 then [3, 25, 79] else [4, 25, 79])) else (if j<3017 then (if j<3016 then [6, 25, 79] else [7, 25, 79]) else (if j<3018 then [9, 25, 79] else [12, 25, 79]))) else (if j<3022 then (if j<3020 then [13, 25, 79] else (if j<3021 then [15, 25, 79] else [16, 25, 79])) else (if j<3024 then (if j<3023 then [18, 25, 79] else [21, 25, 79]) else (if j<3025 then [22, 25, 79] else [24, 25, 79]))))) else (if j<3040 then (if j<3033 then (if j<3029 then (if j<3027 then [25, 25, 79] else (if j<3028 then [0, 27, 79] else [0, 36, 79])) else (if j<3031 then (if j<3030 then [27, 36, 79] else [0, 39, 79]) else (if j<3032 then [3, 39, 79] else [9, 39, 79]))) else (if j<3036 then (if j<3034 then [12, 39, 79] else (if j<3035 then [27, 39, 79] else [36, 39, 79])) else (if j<3038 then (if j<3037 then [39, 39, 79] else [0, 40, 79]) else (if j<3039 then [1, 40, 79] else [3, 40, 79])))) else (if j<3047 then (if j<3043 then (if j<3041 then [4, 40, 79] else (if j<3042 then [9, 40, 79] else [12, 40, 79])) else (if j<3045 then (if j<3044 then [13, 40, 79] else [27, 40, 79]) else (if j<3046 then [36, 40, 79] else [39, 40, 79]))) else (if j<3051 then (if j<3049 then (if j<3048 then [40, 40, 79] else [0, 42, 79]) else (if j<3050 then [3, 42, 79] else [9, 42, 79])) else (if j<3053 then (if j<3052 then [12, 42, 79] else [27, 42, 79]) else (if j<3054 then [36, 42, 79] else [39, 42, 79])))))) else (if j<3084 then (if j<3069 then (if j<3062 then (if j<3058 then (if j<3056 then [0, 43, 79] else (if j<3057 then [1, 43, 79] else [3, 43, 79])) else (if j<3060 then (if j<3059 then [4, 43, 79] else [9, 43, 79]) else (if j<3061 then [12, 43, 79] else [13, 43, 79]))) else (if j<3065 then (if j<3063 then [27, 43, 79] else (if j<3064 then [36, 43, 79] else [39, 43, 79])) else (if j<3067 then (if j<3066 then [40, 43, 79] else [0, 45, 79]) else (if j<3068 then [27, 45, 79] else [0, 48, 79])))) else (if j<3076 then (if j<3072 then (if j<3070 then [3, 48, 79] else (if j<3071 then [9, 48, 79] else [12, 48, 79])) else (if j<3074 then (if j<3073 then [18, 48, 79] else [21, 48, 79]) else (if j<3075 then [27, 48, 79] else [36, 48, 79]))) else (if j<3080 then (if j<3078 then (if j<3077 then [39, 48, 79] else [45, 48, 79]) else (if j<3079 then [48, 48, 79] else [0, 49, 79])) else (if j<3082 then (if j<3081 then [1, 49, 79] else [3, 49, 79]) else (if j<3083 then [4, 49, 79] else [9, 49, 79]))))) else (if j<3098 then (if j<3091 then (if j<3087 then (if j<3085 then [12, 49, 79] else (if j<3086 then [13, 49, 79] else [18, 49, 79])) else (if j<3089 then (if j<3088 then [21, 49, 79] else [22, 49, 79]) else (if j<3090 then [27, 49, 79] else [36, 49, 79]))) else (if j<3094 then (if j<3092 then [39, 49, 79] else (if j<3093 then [40, 49, 79] else [45, 49, 79])) else (if j<3096 then (if j<3095 then [48, 49, 79] else [49, 49, 79]) else (if j<3097 then [0, 51, 79] else [3, 51, 79])))) else (if j<3105 then (if j<3101 then (if j<3099 then [6, 51, 79] else (if j<3100 then [9, 51, 79] else [12, 51, 79])) else (if j<3103 then (if j<3102 then [15, 51, 79] else [18, 51, 79]) else (if j<3104 then [21, 51, 79] else [24, 51, 79]))) else (if j<3109 then (if j<3107 then (if j<3106 then [27, 51, 79] else [36, 51, 79]) else (if j<3108 then [39, 51, 79] else [42, 51, 79])) else (if j<3111 then (if j<3110 then [45, 51, 79] else [48, 51, 79]) else (if j<3112 then [51, 51, 79] else [0, 52, 79]))))))) else (if j<3171 then (if j<3142 then (if j<3127 then (if j<3120 then (if j<3116 then (if j<3114 then [1, 52, 79] else (if j<3115 then [3, 52, 79] else [4, 52, 79])) else (if j<3118 then (if j<3117 then [6, 52, 79] else [7, 52, 79]) else (if j<3119 then [9, 52, 79] else [12, 52, 79]))) else (if j<3123 then (if j<3121 then [13, 52, 79] else (if j<3122 then [15, 52, 79] else [16, 52, 79])) else (if j<3125 then (if j<3124 then [18, 52, 79] else [21, 52, 79]) else (if j<3126 then [22, 52, 79] else [24, 52, 79])))) else (if j<3134 then (if j<3130 then (if j<3128 then [25, 52, 79] else (if j<3129 then [27, 52, 79] else [36, 52, 79])) else (if j<3132 then (if j<3131 then [39, 52, 79] else [40, 52, 79]) else (if j<3133 then [42, 52, 79] else [43, 52, 79]))) else (if j<3138 then (if j<3136 then (if j<3135 then [45, 52, 79] else [48, 52, 79]) else (if j<3137 then [49, 52, 79] else [51, 52, 79])) else (if j<3140 then (if j<3139 then [52, 52, 79] else [0, 54, 79]) else (if j<3141 then [0, 63, 79] else [27, 63, 79]))))) else (if j<3156 then (if j<3149 then (if j<3145 then (if j<3143 then [0, 66, 79] else (if j<3144 then [3, 66, 79] else [9, 66, 79])) else (if j<3147 then (if j<3146 then [12, 66, 79] else [27, 66, 79]) else (if j<3148 then [36, 66, 79] else [39, 66, 79]))) else (if j<3152 then (if j<3150 then [0, 67, 79] else (if j<3151 then [1, 67, 79] else [3, 67, 79])) else (if j<3154 then (if j<3153 then [4, 67, 79] else [9, 67, 79]) else (if j<3155 then [12, 67, 79] else [13, 67, 79])))) else (if j<3163 then (if j<3159 then (if j<3157 then [27, 67, 79] else (if j<3158 then [36, 67, 79] else [39, 67, 79])) else (if j<3161 then (if j<3160 then [40, 67, 79] else [0, 72, 79]) else (if j<3162 then [27, 72, 79] else [54, 72, 79]))) else (if j<3167 then (if j<3165 then (if j<3164 then [0, 75, 79] else [3, 75, 79]) else (if j<3166 then [9, 75, 79] else [12, 75, 79])) else (if j<3169 then (if j<3168 then [18, 75, 79] else [21, 75, 79]) else (if j<3170 then [27, 75, 79] else [36, 75, 79])))))) else (if j<3200 then (if j<3185 then (if j<3178 then (if j<3174 then (if j<3172 then [39, 75, 79] else (if j<3173 then [45, 75, 79] else [48, 75, 79])) else (if j<3176 then (if j<3175 then [54, 75, 79] else [63, 75, 79]) else (if j<3177 then [66, 75, 79] else [72, 75, 79]))) else (if j<3181 then (if j<3179 then [75, 75, 79] else (if j<3180 then [0, 76, 79] else [1, 76, 79])) else (if j<3183 then (if j<3182 then [3, 76, 79] else [4, 76, 79]) else (if j<3184 then [9, 76, 79] else [12, 76, 79])))) else (if j<3192 then (if j<3188 then (if j<3186 then [13, 76, 79] else (if j<3187 then [18, 76, 79] else [21, 76, 79])) else (if j<3190 then (if j<3189 then [22, 76, 79] else [27, 76, 79]) else (if j<3191 then [36, 76, 79] else [39, 76, 79]))) else (if j<3196 then (if j<3194 then (if j<3193 then [40, 76, 79] else [45, 76, 79]) else (if j<3195 then [48, 76, 79] else [49, 76, 79])) else (if j<3198 then (if j<3197 then [54, 76, 79] else [63, 76, 79]) else (if j<3199 then [66, 76, 79] else [67, 76, 79]))))) else (if j<3214 then (if j<3207 then (if j<3203 then (if j<3201 then [72, 76, 79] else (if j<3202 then [75, 76, 79] else [76, 76, 79])) else (if j<3205 then (if j<3204 then [0, 78, 79] else [3, 78, 79]) else (if j<3206 then [6, 78, 79] else [9, 78, 79]))) else (if j<3210 then (if j<3208 then [12, 78, 79] else (if j<3209 then [15, 78, 79] else [18, 78, 79])) else (if j<3212 then (if j<3211 then [21, 78, 79] else [24, 78, 79]) else (if j<3213 then [27, 78, 79] else [36, 78, 79])))) else (if j<3221 then (if j<3217 then (if j<3215 then [39, 78, 79] else (if j<3216 then [42, 78, 79] else [45, 78, 79])) else (if j<3219 then (if j<3218 then [48, 78, 79] else [51, 78, 79]) else (if j<3220 then [54, 78, 79] else [63, 78, 79]))) else (if j<3225 then (if j<3223 then (if j<3222 then [66, 78, 79] else [72, 78, 79]) else (if j<3224 then [75, 78, 79] else [78, 78, 79])) else (if j<3227 then (if j<3226 then [0, 79, 79] else [1, 79, 79]) else (if j<3228 then [3, 79, 79] else [4, 79, 79]))))))))) else (if j<3460 then (if j<3344 then (if j<3286 then (if j<3257 then (if j<3243 then (if j<3236 then (if j<3232 then (if j<3230 then [6, 79, 79] else (if j<3231 then [7, 79, 79] else [9, 79, 79])) else (if j<3234 then (if j<3233 then [12, 79, 79] else [13, 79, 79]) else (if j<3235 then [15, 79, 79] else [16, 79, 79]))) else (if j<3239 then (if j<3237 then [18, 79, 79] else (if j<3238 then [21, 79, 79] else [22, 79, 79])) else (if j<3241 then (if j<3240 then [24, 79, 79] else [25, 79, 79]) else (if j<3242 then [27, 79, 79] else [36, 79, 79])))) else (if j<3250 then (if j<3246 then (if j<3244 then [39, 79, 79] else (if j<3245 then [40, 79, 79] else [42, 79, 79])) else (if j<3248 then (if j<3247 then [43, 79, 79] else [45, 79, 79]) else (if j<3249 then [48, 79, 79] else [49, 79, 79]))) else (if j<3253 then (if j<3251 then [51, 79, 79] else (if j<3252 then [52, 79, 79] else [54, 79, 79])) else (if j<3255 then (if j<3254 then [63, 79, 79] else [66, 79, 79]) else (if j<3256 then [67, 79, 79] else [72, 79, 79]))))) else (if j<3271 then (if j<3264 then (if j<3260 then (if j<3258 then [75, 79, 79] else (if j<3259 then [76, 79, 79] else [78, 79, 79])) else (if j<3262 then (if j<3261 then [79, 79, 79] else [0, 0, 80]) else (if j<3263 then [0, 1, 80] else [0, 2, 80]))) else (if j<3267 then (if j<3265 then [0, 3, 80] else (if j<3266 then [0, 4, 80] else [1, 4, 80])) else (if j<3269 then (if j<3268 then [0, 5, 80] else [1, 5, 80]) else (if j<3270 then [0, 6, 80] else [0, 7, 80])))) else (if j<3278 then (if j<3274 then (if j<3272 then [1, 7, 80] else (if j<3273 then [0, 8, 80] else [1, 8, 80])) else (if j<3276 then (if j<3275 then [2, 8, 80] else [0, 9, 80]) else (if j<3277 then [0, 12, 80] else [3, 12, 80]))) else (if j<3282 then (if j<3280 then (if j<3279 then [9, 12, 80] else [12, 12, 80]) else (if j<3281 then [0, 13, 80] else [1, 13, 80])) else (if j<3284 then (if j<3283 then [3, 13, 80] else [4, 13, 80]) else (if j<3285 then [9, 13, 80] else [12, 13, 80])))))) else (if j<3315 then (if j<3300 then (if j<3293 then (if j<3289 then (if j<3287 then [13, 13, 80] else (if j<3288 then [0, 14, 80] else [1, 14, 80])) else (if j<3291 then (if j<3290 then [3, 14, 80] else [4, 14, 80]) else (if j<3292 then [9, 14, 80] else [12, 14, 80]))) else (if j<3296 then (if j<3294 then [13, 14, 80] else (if j<3295 then [0, 15, 80] else [3, 15, 80])) else (if j<3298 then (if j<3297 then [9, 15, 80] else [12, 15, 80]) else (if j<3299 then [0, 16, 80] else [1, 16, 80])))) else (if j<3307 then (if j<3303 then (if j<3301 then [3, 16, 80] else (if j<3302 then [4, 16, 80] else [9, 16, 80])) else (if j<3305 then (if j<3304 then [12, 16, 80] else [13, 16, 80]) else (if j<3306 then [0, 17, 80] else [1, 17, 80]))) else (if j<3311 then (if j<3309 then (if j<3308 then [2, 17, 80] else [3, 17, 80]) else (if j<3310 then [4, 17, 80] else [5, 17, 80])) else (if j<3313 then (if j<3312 then [9, 17, 80] else [12, 17, 80]) else (if j<3314 then [13, 17, 80] else [14, 17, 80]))))) else (if j<3329 then (if j<3322 then (if j<3318 then (if j<3316 then [0, 18, 80] else (if j<3317 then [0, 21, 80] else [3, 21, 80])) else (if j<3320 then (if j<3319 then [9, 21, 80] else [12, 21, 80]) else (if j<3321 then [0, 22, 80] else [1, 22, 80]))) else (if j<3325 then (if j<3323 then [3, 22, 80] else (if j<3324 then [4, 22, 80] else [9, 22, 80])) else (if j<3327 then (if j<3326 then [12, 22, 80] else [13, 22, 80]) else (if j<3328 then [0, 24, 80] else [3, 24, 80])))) else (if j<3336 then (if j<3332 then (if j<3330 then [6, 24, 80] else (if j<3331 then [9, 24, 80] else [12, 24, 80])) else (if j<3334 then (if j<3333 then [15, 24, 80] else [18, 24, 80]) else (if j<3335 then [21, 24, 80] else [24, 24, 80]))) else (if j<3340 then (if j<3338 then (if j<3337 then [0, 25, 80] else [1, 25, 80]) else (if j<3339 then [3, 25, 80] else [4, 25, 80])) else (if j<3342 then (if j<3341 then [6, 25, 80] else [7, 25, 80]) else (if j<3343 then [9, 25, 80] else [12, 25, 80]))))))) else (if j<3402 then (if j<3373 then (if j<3358 then (if j<3351 then (if j<3347 then (if j<3345 then [13, 25, 80] else (if j<3346 then [15, 25, 80] else [16, 25, 80])) else (if j<3349 then (if j<3348 then [18, 25, 80] else [21, 25, 80]) else (if j<3350 then [22, 25, 80] else [24, 25, 80]))) else (if j<3354 then (if j<3352 then [25, 25, 80] else (if j<3353 then [0, 26, 80] else [1, 26, 80])) else (if j<3356 then (if j<3355 then [2, 26, 80] else [3, 26, 80]) else (if j<3357 then [4, 26, 80] else [5, 26, 80])))) else (if j<3365 then (if j<3361 then (if j<3359 then [6, 26, 80] else (if j<3360 then [7, 26, 80] else [8, 26, 80])) else (if j<3363 then (if j<3362 then [9, 26, 80] else [12, 26, 80]) else (if j<3364 then [13, 26, 80] else [14, 26, 80]))) else (if j<3369 then (if j<3367 then (if j<3366 then [15, 26, 80] else [16, 26, 80]) else (if j<3368 then [17, 26, 80] else [18, 26, 80])) else (if j<3371 then (if j<3370 then [21, 26, 80] else [22, 26, 80]) else (if j<3372 then [24, 26, 80] else [25, 26, 80]))))) else (if j<3387 then (if j<3380 then (if j<3376 then (if j<3374 then [26, 26, 80] else (if j<3375 then [0, 27, 80] else [0, 36, 80])) else (if j<3378 then (if j<3377 then [27, 36, 80] else [0, 39, 80]) else (if j<3379 then [3, 39, 80] else [9, 39, 80]))) else (if j<3383 then (if j<3381 then [12, 39, 80] else (if j<3382 then [27, 39, 80] else [36, 39, 80])) else (if j<3385 then (if j<3384 then [39, 39, 80] else [0, 40, 80]) else (if j<3386 then [1, 40, 80] else [3, 40, 80])))) else (if j<3394 then (if j<3390 then (if j<3388 then [4, 40, 80] else (if j<3389 then [9, 40, 80] else [12, 40, 80])) else (if j<3392 then (if j<3391 then [13, 40, 80] else [27, 40, 80]) else (if j<3393 then [36, 40, 80] else [39, 40, 80]))) else (if j<3398 then (if j<3396 then (if j<3395 then [40, 40, 80] else [0, 41, 80]) else (if j<3397 then [1, 41, 80] else [3, 41, 80])) else (if j<3400 then (if j<3399 then [4, 41, 80] else [9, 41, 80]) else (if j<3401 then [12, 41, 80] else [13, 41, 80])))))) else (if j<3431 then (if j<3416 then (if j<3409 then (if j<3405 then (if j<3403 then [27, 41, 80] else (if j<3404 then [36, 41, 80] else [39, 41, 80])) else (if j<3407 then (if j<3406 then [40, 41, 80] else [0, 42, 80]) else (if j<3408 then [3, 42, 80] else [9, 42, 80]))) else (if j<3412 then (if j<3410 then [12, 42, 80] else (if j<3411 then [27, 42, 80] else [36, 42, 80])) else (if j<3414 then (if j<3413 then [39, 42, 80] else [0, 43, 80]) else (if j<3415 then [1, 43, 80] else [3, 43, 80])))) else (if j<3423 then (if j<3419 then (if j<3417 then [4, 43, 80] else (if j<3418 then [9, 43, 80] else [12, 43, 80])) else (if j<3421 then (if j<3420 then [13, 43, 80] else [27, 43, 80]) else (if j<3422 then [36, 43, 80] else [39, 43, 80]))) else (if j<3427 then (if j<3425 then (if j<3424 then [40, 43, 80] else [0, 44, 80]) else (if j<3426 then [1, 44, 80] else [2, 44, 80])) else (if j<3429 then (if j<3428 then [3, 44, 80] else [4, 44, 80]) else (if j<3430 then [5, 44, 80] else [9, 44, 80]))))) else (if j<3445 then (if j<3438 then (if j<3434 then (if j<3432 then [12, 44, 80] else (if j<3433 then [13, 44, 80] else [14, 44, 80])) else (if j<3436 then (if j<3435 then [27, 44, 80] else [36, 44, 80]) else (if j<3437 then [39, 44, 80] else [40, 44, 80]))) else (if j<3441 then (if j<3439 then [41, 44, 80] else (if j<3440 then [0, 45, 80] else [27, 45, 80])) else (if j<3443 then (if j<3442 then [0, 48, 80] else [3, 48, 80]) else (if j<3444 then [9, 48, 80] else [12, 48, 80])))) else (if j<3452 then (if j<3448 then (if j<3446 then [27, 48, 80] else (if j<3447 then [36, 48, 80] else [39, 48, 80])) else (if j<3450 then (if j<3449 then [0, 49, 80] else [1, 49, 80]) else (if j<3451 then [3, 49, 80] else [4, 49, 80]))) else (if j<3456 then (if j<3454 then (if j<3453 then [9, 49, 80] else [12, 49, 80]) else (if j<3455 then [13, 49, 80] else [27, 49, 80])) else (if j<3458 then (if j<3457 then [36, 49, 80] else [39, 49, 80]) else (if j<3459 then [40, 49, 80] else [0, 51, 80])))))))) else (if j<3575 then (if j<3517 then (if j<3488 then (if j<3474 then (if j<3467 then (if j<3463 then (if j<3461 then [3, 51, 80] else (if j<3462 then [6, 51, 80] else [9, 51, 80])) else (if j<3465 then (if j<3464 then [12, 51, 80] else [15, 51, 80]) else (if j<3466 then [18, 51, 80] else [21, 51, 80]))) else (if j<3470 then (if j<3468 then [24, 51, 80] else (if j<3469 then [27, 51, 80] else [36, 51, 80])) else (if j<3472 then (if j<3471 then [39, 51, 80] else [42, 51, 80]) else (if j<3473 then [45, 51, 80] else [48, 51, 80])))) else (if j<3481 then (if j<3477 then (if j<3475 then [51, 51, 80] else (if j<3476 then [0, 52, 80] else [1, 52, 80])) else (if j<3479 then (if j<3478 then [3, 52, 80] else [4, 52, 80]) else (if j<3480 then [6, 52, 80] else [7, 52, 80]))) else (if j<3484 then (if j<3482 then [9, 52, 80] else (if j<3483 then [12, 52, 80] else [13, 52, 80])) else (if j<3486 then (if j<3485 then [15, 52, 80] else [16, 52, 80]) else (if j<3487 then [18, 52, 80] else [21, 52, 80]))))) else (if j<3502 then (if j<3495 then (if j<3491 then (if j<3489 then [22, 52, 80] else (if j<3490 then [24, 52, 80] else [25, 52, 80])) else (if j<3493 then (if j<3492 then [27, 52, 80] else [36, 52, 80]) else (if j<3494 then [39, 52, 80] else [40, 52, 80]))) else (if j<3498 then (if j<3496 then [42, 52, 80] else (if j<3497 then [43, 52, 80] else [45, 52, 80])) else (if j<3500 then (if j<3499 then [48, 52, 80] else [49, 52, 80]) else (if j<3501 then [51, 52, 80] else [52, 52, 80])))) else (if j<3509 then (if j<3505 then (if j<3503 then [0, 53, 80] else (if j<3504 then [1, 53, 80] else [2, 53, 80])) else (if j<3507 then (if j<3506 then [3, 53, 80] else [4, 53, 80]) else (if j<3508 then [5, 53, 80] else [6, 53, 80]))) else (if j<3513 then (if j<3511 then (if j<3510 then [7, 53, 80] else [8, 53, 80]) else (if j<3512 then [9, 53, 80] else [12, 53, 80])) else (if j<3515 then (if j<3514 then [13, 53, 80] else [14, 53, 80]) else (if j<3516 then [15, 53, 80] else [16, 53, 80])))))) else (if j<3546 then (if j<3531 then (if j<3524 then (if j<3520 then (if j<3518 then [17, 53, 80] else (if j<3519 then [18, 53, 80] else [21, 53, 80])) else (if j<3522 then (if j<3521 then [22, 53, 80] else [24, 53, 80]) else (if j<3523 then [25, 53, 80] else [26, 53, 80]))) else (if j<3527 then (if j<3525 then [27, 53, 80] else (if j<3526 then [36, 53, 80] else [39, 53, 80])) else (if j<3529 then (if j<3528 then [40, 53, 80] else [41, 53, 80]) else (if j<3530 then [42, 53, 80] else [43, 53, 80])))) else (if j<3538 then (if j<3534 then (if j<3532 then [44, 53, 80] else (if j<3533 then [45, 53, 80] else [48, 53, 80])) else (if j<3536 then (if j<3535 then [49, 53, 80] else [51, 53, 80]) else (if j<3537 then [52, 53, 80] else [53, 53, 80]))) else (if j<3542 then (if j<3540 then (if j<3539 then [0, 54, 80] else [0, 63, 80]) else (if j<3541 then [27, 63, 80] else [0, 66, 80])) else (if j<3544 then (if j<3543 then [3, 66, 80] else [9, 66, 80]) else (if j<3545 then [12, 66, 80] else [27, 66, 80]))))) else (if j<3560 then (if j<3553 then (if j<3549 then (if j<3547 then [36, 66, 80] else (if j<3548 then [39, 66, 80] else [0, 67, 80])) else (if j<3551 then (if j<3550 then [1, 67, 80] else [3, 67, 80]) else (if j<3552 then [4, 67, 80] else [9, 67, 80]))) else (if j<3556 then (if j<3554 then [12, 67, 80] else (if j<3555 then [13, 67, 80] else [27, 67, 80])) else (if j<3558 then (if j<3557 then [36, 67, 80] else [39, 67, 80]) else (if j<3559 then [40, 67, 80] else [0, 72, 80])))) else (if j<3567 then (if j<3563 then (if j<3561 then [27, 72, 80] else (if j<3562 then [54, 72, 80] else [0, 75, 80])) else (if j<3565 then (if j<3564 then [3, 75, 80] else [9, 75, 80]) else (if j<3566 then [12, 75, 80] else [27, 75, 80]))) else (if j<3571 then (if j<3569 then (if j<3568 then [36, 75, 80] else [39, 75, 80]) else (if j<3570 then [54, 75, 80] else [63, 75, 80])) else (if j<3573 then (if j<3572 then [66, 75, 80] else [0, 76, 80]) else (if j<3574 then [1, 76, 80] else [3, 76, 80]))))))) else (if j<3633 then (if j<3604 then (if j<3589 then (if j<3582 then (if j<3578 then (if j<3576 then [4, 76, 80] else (if j<3577 then [9, 76, 80] else [12, 76, 80])) else (if j<3580 then (if j<3579 then [13, 76, 80] else [27, 76, 80]) else (if j<3581 then [36, 76, 80] else [39, 76, 80]))) else (if j<3585 then (if j<3583 then [40, 76, 80] else (if j<3584 then [54, 76, 80] else [63, 76, 80])) else (if j<3587 then (if j<3586 then [66, 76, 80] else [67, 76, 80]) else (if j<3588 then [0, 78, 80] else [3, 78, 80])))) else (if j<3596 then (if j<3592 then (if j<3590 then [6, 78, 80] else (if j<3591 then [9, 78, 80] else [12, 78, 80])) else (if j<3594 then (if j<3593 then [15, 78, 80] else [18, 78, 80]) else (if j<3595 then [21, 78, 80] else [24, 78, 80]))) else (if j<3600 then (if j<3598 then (if j<3597 then [27, 78, 80] else [36, 78, 80]) else (if j<3599 then [39, 78, 80] else [42, 78, 80])) else (if j<3602 then (if j<3601 then [45, 78, 80] else [48, 78, 80]) else (if j<3603 then [51, 78, 80] else [54, 78, 80]))))) else (if j<3618 then (if j<3611 then (if j<3607 then (if j<3605 then [63, 78, 80] else (if j<3606 then [66, 78, 80] else [72, 78, 80])) else (if j<3609 then (if j<3608 then [75, 78, 80] else [78, 78, 80]) else (if j<3610 then [0, 79, 80] else [1, 79, 80]))) else (if j<3614 then (if j<3612 then [3, 79, 80] else (if j<3613 then [4, 79, 80] else [6, 79, 80])) else (if j<3616 then (if j<3615 then [7, 79, 80] else [9, 79, 80]) else (if j<3617 then [12, 79, 80] else [13, 79, 80])))) else (if j<3625 then (if j<3621 then (if j<3619 then [15, 79, 80] else (if j<3620 then [16, 79, 80] else [18, 79, 80])) else (if j<3623 then (if j<3622 then [21, 79, 80] else [22, 79, 80]) else (if j<3624 then [24, 79, 80] else [25, 79, 80]))) else (if j<3629 then (if j<3627 then (if j<3626 then [27, 79, 80] else [36, 79, 80]) else (if j<3628 then [39, 79, 80] else [40, 79, 80])) else (if j<3631 then (if j<3630 then [42, 79, 80] else [43, 79, 80]) else (if j<3632 then [45, 79, 80] else [48, 79, 80])))))) else (if j<3662 then (if j<3647 then (if j<3640 then (if j<3636 then (if j<3634 then [49, 79, 80] else (if j<3635 then [51, 79, 80] else [52, 79, 80])) else (if j<3638 then (if j<3637 then [54, 79, 80] else [63, 79, 80]) else (if j<3639 then [66, 79, 80] else [67, 79, 80]))) else (if j<3643 then (if j<3641 then [72, 79, 80] else (if j<3642 then [75, 79, 80] else [76, 79, 80])) else (if j<3645 then (if j<3644 then [78, 79, 80] else [79, 79, 80]) else (if j<3646 then [0, 80, 80] else [1, 80, 80])))) else (if j<3654 then (if j<3650 then (if j<3648 then [2, 80, 80] else (if j<3649 then [3, 80, 80] else [4, 80, 80])) else (if j<3652 then (if j<3651 then [5, 80, 80] else [6, 80, 80]) else (if j<3653 then [7, 80, 80] else [8, 80, 80]))) else (if j<3658 then (if j<3656 then (if j<3655 then [9, 80, 80] else [12, 80, 80]) else (if j<3657 then [13, 80, 80] else [14, 80, 80])) else (if j<3660 then (if j<3659 then [15, 80, 80] else [16, 80, 80]) else (if j<3661 then [17, 80, 80] else [18, 80, 80]))))) else (if j<3676 then (if j<3669 then (if j<3665 then (if j<3663 then [21, 80, 80] else (if j<3664 then [22, 80, 80] else [24, 80, 80])) else (if j<3667 then (if j<3666 then [25, 80, 80] else [26, 80, 80]) else (if j<3668 then [27, 80, 80] else [36, 80, 80]))) else (if j<3672 then (if j<3670 then [39, 80, 80] else (if j<3671 then [40, 80, 80] else [41, 80, 80])) else (if j<3674 then (if j<3673 then [42, 80, 80] else [43, 80, 80]) else (if j<3675 then [44, 80, 80] else [45, 80, 80])))) else (if j<3683 then (if j<3679 then (if j<3677 then [48, 80, 80] else (if j<3678 then [49, 80, 80] else [51, 80, 80])) else (if j<3681 then (if j<3680 then [52, 80, 80] else [53, 80, 80]) else (if j<3682 then [54, 80, 80] else [63, 80, 80]))) else (if j<3687 then (if j<3685 then (if j<3684 then [66, 80, 80] else [67, 80, 80]) else (if j<3686 then [72, 80, 80] else [75, 80, 80])) else (if j<3689 then (if j<3688 then [76, 80, 80] else [78, 80, 80]) else (if j<3690 then [79, 80, 80] else [80, 80, 80]))))))))))))
def state (i : Fin 3691) : State :=
  ⟨(codes i).map (fun c => decode ⟨c % 81, Nat.mod_lt _ (by decide)⟩)⟩
set_option maxHeartbeats 0 in
def succ (i : Fin 3691) : List (Fin 3691) :=
  let j := i.val
  (if j<1845 then (if j<922 then (if j<461 then (if j<230 then (if j<115 then (if j<57 then (if j<28 then (if j<14 then (if j<7 then (if j<3 then (if j<1 then [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] else (if j<2 then [47] else [48, 49])) else (if j<5 then (if j<4 then [50, 51, 52] else [53, 54]) else (if j<6 then [55, 56, 57, 58] else [59, 60, 61, 62, 63, 64]))) else (if j<10 then (if j<8 then [65, 66, 67] else (if j<9 then [68, 69, 70, 71, 72, 73] else [74, 75, 76, 77, 78, 79, 80, 81, 82])) else (if j<12 then (if j<11 then [83, 84] else [85, 86, 87, 88]) else (if j<13 then [89, 90, 91, 92, 93, 94, 95] else [96, 97, 98, 99, 100, 101, 102, 103, 104, 105])))) else (if j<21 then (if j<17 then (if j<15 then [106, 107, 108, 109, 110, 111] else (if j<16 then [112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] else [123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138])) else (if j<19 then (if j<18 then [139, 140, 141] else [142, 143, 144, 145, 146, 147]) else (if j<20 then [148, 149, 150, 151, 152, 153, 154, 155, 156, 157] else [158, 159, 160, 161, 162, 163, 164, 165, 166]))) else (if j<24 then (if j<22 then [167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182] else (if j<23 then [183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204] else [205, 206])) else (if j<26 then (if j<25 then [207, 208, 209, 210] else [211, 212, 213, 214, 215, 216, 217]) else (if j<27 then [218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228] else [229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243]))))) else (if j<42 then (if j<35 then (if j<31 then (if j<29 then [244, 245, 246, 247, 248, 249, 250, 251, 252, 253] else (if j<30 then [254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270] else [271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294])) else (if j<33 then (if j<32 then [295, 296, 297, 298, 299, 300] else [301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311]) else (if j<34 then [312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328] else [329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344]))) else (if j<38 then (if j<36 then [345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371] else (if j<37 then [372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407] else [408, 409, 410])) else (if j<40 then (if j<39 then [411, 412, 413, 414, 415, 416] else [417, 418, 419, 420, 421, 422, 423, 424, 425, 426]) else (if j<41 then [427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441] else [442, 443, 444, 445, 446, 447, 448, 449, 450])))) else (if j<49 then (if j<45 then (if j<43 then [451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466] else (if j<44 then [467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490] else [491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512])) else (if j<47 then (if j<46 then [513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548] else [549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594]) else (if j<48 then [595] else [596]))) else (if j<53 then (if j<51 then (if j<50 then [597, 598] else [599]) else (if j<52 then [600, 601] else [602, 603, 604])) else (if j<55 then (if j<54 then [605] else [606, 607]) else (if j<56 then [608] else [609, 610])))))) else (if j<86 then (if j<71 then (if j<64 then (if j<60 then (if j<58 then [611, 612] else (if j<59 then [613, 614, 615, 616] else [617])) else (if j<62 then (if j<61 then [618, 619] else [620, 621, 622]) else (if j<63 then [623, 624] else [625, 626, 627, 628]))) else (if j<67 then (if j<65 then [629, 630, 631, 632, 633, 634] else (if j<66 then [635] else [636, 637])) else (if j<69 then (if j<68 then [638, 639, 640] else [641]) else (if j<70 then [642, 643] else [644, 645])))) else (if j<78 then (if j<74 then (if j<72 then [646, 647, 648, 649] else (if j<73 then [650, 651, 652] else [653, 654, 655, 656, 657, 658])) else (if j<76 then (if j<75 then [659] else [660, 661]) else (if j<77 then [662, 663, 664] else [665, 666]))) else (if j<82 then (if j<80 then (if j<79 then [667, 668, 669, 670] else [671, 672, 673, 674, 675, 676]) else (if j<81 then [677, 678, 679] else [680, 681, 682, 683, 684, 685])) else (if j<84 then (if j<83 then [686, 687, 688, 689, 690, 691, 692, 693, 694] else [695]) else (if j<85 then [696, 697] else [698]))))) else (if j<100 then (if j<93 then (if j<89 then (if j<87 then [699, 700] else (if j<88 then [701, 702] else [703, 704, 705, 706])) else (if j<91 then (if j<90 then [707] else [708]) else (if j<92 then [709, 710] else [711, 712, 713, 714]))) else (if j<96 then (if j<94 then [715] else (if j<95 then [716, 717, 718, 719] else [720, 721, 722, 723, 724, 725, 726])) else (if j<98 then (if j<97 then [727] else [728]) else (if j<99 then [729] else [730, 731])))) else (if j<107 then (if j<103 then (if j<101 then [732, 733, 734, 735] else (if j<102 then [736, 737, 738, 739, 740, 741] else [742])) else (if j<105 then (if j<104 then [743, 744, 745, 746] else [747, 748, 749, 750, 751, 752, 753]) else (if j<106 then [754, 755, 756, 757, 758, 759, 760, 761, 762, 763] else [764]))) else (if j<111 then (if j<109 then (if j<108 then [765, 766] else [767, 768, 769]) else (if j<110 then [770, 771] else [772, 773, 774, 775])) else (if j<113 then (if j<112 then [776, 777, 778, 779, 780, 781] else [782]) else (if j<114 then [783] else [784, 785]))))))) else (if j<172 then (if j<143 then (if j<129 then (if j<122 then (if j<118 then (if j<116 then [786, 787, 788, 789] else (if j<117 then [790, 791, 792] else [793, 794, 795, 796, 797, 798])) else (if j<120 then (if j<119 then [799] else [800, 801, 802, 803]) else (if j<121 then [804, 805, 806, 807, 808, 809, 810] else [811, 812, 813, 814, 815, 816]))) else (if j<125 then (if j<123 then [817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827] else (if j<124 then [828] else [829])) else (if j<127 then (if j<126 then [830] else [831, 832]) else (if j<128 then [833, 834, 835, 836] else [837, 838, 839, 840, 841, 842])))) else (if j<136 then (if j<132 then (if j<130 then [843, 844, 845] else (if j<131 then [846, 847, 848, 849, 850, 851] else [852, 853, 854, 855, 856, 857, 858, 859, 860])) else (if j<134 then (if j<133 then [861] else [862, 863, 864, 865]) else (if j<135 then [866, 867, 868, 869, 870, 871, 872] else [873, 874, 875, 876, 877, 878, 879, 880, 881, 882]))) else (if j<139 then (if j<137 then [883, 884, 885, 886, 887, 888] else (if j<138 then [889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899] else [900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 915])) else (if j<141 then (if j<140 then [916] else [917, 918]) else (if j<142 then [919, 920, 921] else [922]))))) else (if j<157 then (if j<150 then (if j<146 then (if j<144 then [923, 924] else (if j<145 then [925, 926] else [927, 928, 929, 930])) else (if j<148 then (if j<147 then [931, 932, 933] else [934, 935, 936, 937, 938, 939]) else (if j<149 then [940] else [941]))) else (if j<153 then (if j<151 then [942, 943] else (if j<152 then [944, 945, 946, 947] else [948])) else (if j<155 then (if j<154 then [949, 950, 951, 952] else [953, 954, 955, 956, 957, 958, 959]) else (if j<156 then [960] else [961, 962, 963, 964, 965, 966])))) else (if j<164 then (if j<160 then (if j<158 then [967, 968, 969, 970, 971, 972, 973, 974, 975, 976] else (if j<159 then [977] else [978, 979])) else (if j<162 then (if j<161 then [980, 981, 982] else [983, 984]) else (if j<163 then [985, 986, 987, 988] else [989, 990, 991, 992, 993, 994]))) else (if j<168 then (if j<166 then (if j<165 then [995, 996, 997] else [998, 999, 1000, 1001, 1002, 1003]) else (if j<167 then [1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012] else [1013])) else (if j<170 then (if j<169 then [1014] else [1015, 1016]) else (if j<171 then [1017, 1018, 1019, 1020] else [1021, 1022, 1023])))))) else (if j<201 then (if j<186 then (if j<179 then (if j<175 then (if j<173 then [1024, 1025, 1026, 1027, 1028, 1029] else (if j<174 then [1030] else [1031, 1032, 1033, 1034])) else (if j<177 then (if j<176 then [1035, 1036, 1037, 1038, 1039, 1040, 1041] else [1042, 1043, 1044, 1045, 1046, 1047]) else (if j<178 then [1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058] else [1059]))) else (if j<182 then (if j<180 then [1060, 1061, 1062, 1063, 1064, 1065] else (if j<181 then [1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075] else [1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084])) else (if j<184 then (if j<183 then [1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100] else [1101]) else (if j<185 then [1102] else [1103])))) else (if j<193 then (if j<189 then (if j<187 then [1104, 1105] else (if j<188 then [1106, 1107, 1108, 1109] else [1110, 1111, 1112, 1113])) else (if j<191 then (if j<190 then [1114, 1115, 1116] else [1117, 1118, 1119, 1120, 1121, 1122]) else (if j<192 then [1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131] else [1132]))) else (if j<197 then (if j<195 then (if j<194 then [1133, 1134, 1135, 1136] else [1137, 1138, 1139, 1140, 1141, 1142, 1143]) else (if j<196 then [1144, 1145, 1146, 1147, 1148, 1149, 1150] else [1151, 1152, 1153, 1154, 1155, 1156])) else (if j<199 then (if j<198 then [1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167] else [1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183]) else (if j<200 then [1184] else [1185, 1186, 1187, 1188]))))) else (if j<215 then (if j<208 then (if j<204 then (if j<202 then [1189, 1190, 1191, 1192, 1193, 1194, 1195] else (if j<203 then [1196, 1197, 1198, 1199, 1200, 1201, 1202, 1203, 1204] else [1205, 1206, 1207, 1208, 1209, 1210, 1211, 1212, 1213, 1214, 1215, 1216, 1217, 1218, 1219, 1220])) else (if j<206 then (if j<205 then [1221, 1222, 1223, 1224, 1225, 1226, 1227, 1228, 1229, 1230, 1231, 1232, 1233, 1234, 1235, 1236, 1237, 1238, 1239, 1240, 1241, 1242] else [1243]) else (if j<207 then [1244, 1245] else [1246]))) else (if j<211 then (if j<209 then [1247, 1248] else (if j<210 then [1249, 1250] else [1251, 1252, 1253, 1254])) else (if j<213 then (if j<212 then [1255] else [1256]) else (if j<214 then [1257, 1258] else [1259, 1260, 1261, 1262])))) else (if j<222 then (if j<218 then (if j<216 then [1263] else (if j<217 then [1264, 1265, 1266, 1267] else [1268, 1269, 1270, 1271, 1272, 1273, 1274])) else (if j<220 then (if j<219 then [1275] else [1276]) else (if j<221 then [1277] else [1278, 1279]))) else (if j<226 then (if j<224 then (if j<223 then [1280] else [1281, 1282, 1283, 1284]) else (if j<225 then [1285, 1286, 1287, 1288, 1289, 1290, 1291] else [1292])) else (if j<228 then (if j<227 then [1293, 1294] else [1295, 1296, 1297, 1298, 1299, 1300, 1301]) else (if j<229 then [1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 1312] else [1313])))))))) else (if j<345 then (if j<287 then (if j<258 then (if j<244 then (if j<237 then (if j<233 then (if j<231 then [1314] else (if j<232 then [1315] else [1316])) else (if j<235 then (if j<234 then [1317, 1318] else [1319, 1320, 1321]) else (if j<236 then [1322] else [1323, 1324, 1325, 1326]))) else (if j<240 then (if j<238 then [1327, 1328, 1329, 1330, 1331, 1332, 1333] else (if j<239 then [1334, 1335, 1336, 1337, 1338, 1339, 1340, 1341, 1342, 1343] else [1344])) else (if j<242 then (if j<241 then [1345, 1346] else [1347, 1348, 1349, 1350, 1351, 1352, 1353]) else (if j<243 then [1354, 1355, 1356, 1357, 1358, 1359, 1360, 1361, 1362, 1363, 1364] else [1365, 1366, 1367, 1368, 1369, 1370, 1371, 1372, 1373, 1374, 1375, 1376, 1377, 1378, 1379])))) else (if j<251 then (if j<247 then (if j<245 then [1380] else (if j<246 then [1381] else [1382])) else (if j<249 then (if j<248 then [1383, 1384] else [1385, 1386, 1387, 1388]) else (if j<250 then [1389, 1390, 1391, 1392, 1393, 1394] else [1395]))) else (if j<254 then (if j<252 then [1396, 1397, 1398, 1399] else (if j<253 then [1400, 1401, 1402, 1403, 1404, 1405, 1406] else [1407, 1408, 1409, 1410, 1411, 1412, 1413, 1414, 1415, 1416])) else (if j<256 then (if j<255 then [1417] else [1418]) else (if j<257 then [1419] else [1420, 1421]))))) else (if j<272 then (if j<265 then (if j<261 then (if j<259 then [1422] else (if j<260 then [1423, 1424] else [1425])) else (if j<263 then (if j<262 then [1426, 1427, 1428, 1429] else [1430, 1431, 1432, 1433, 1434, 1435, 1436]) else (if j<264 then [1437, 1438, 1439, 1440, 1441, 1442] else [1443, 1444, 1445, 1446, 1447, 1448, 1449, 1450, 1451, 1452, 1453]))) else (if j<268 then (if j<266 then [1454] else (if j<267 then [1455, 1456] else [1457, 1458, 1459, 1460, 1461, 1462, 1463])) else (if j<270 then (if j<269 then [1464, 1465, 1466, 1467, 1468, 1469, 1470, 1471, 1472, 1473, 1474] else [1475, 1476, 1477, 1478, 1479, 1480, 1481, 1482, 1483, 1484]) else (if j<271 then [1485, 1486, 1487, 1488, 1489, 1490, 1491, 1492, 1493, 1494, 1495, 1496, 1497, 1498, 1499, 1500, 1501] else [1502])))) else (if j<279 then (if j<275 then (if j<273 then [1503] else (if j<274 then [1504] else [1505])) else (if j<277 then (if j<276 then [1506, 1507] else [1508, 1509, 1510]) else (if j<278 then [1511] else [1512, 1513]))) else (if j<283 then (if j<281 then (if j<280 then [1514, 1515, 1516] else [1517]) else (if j<282 then [1518, 1519, 1520, 1521] else [1522, 1523, 1524, 1525, 1526, 1527, 1528])) else (if j<285 then (if j<284 then [1529, 1530, 1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538] else [1539, 1540, 1541, 1542, 1543, 1544]) else (if j<286 then [1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555] else [1556, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571])))))) else (if j<316 then (if j<301 then (if j<294 then (if j<290 then (if j<288 then [1572] else (if j<289 then [1573, 1574] else [1575, 1576, 1577, 1578, 1579, 1580, 1581])) else (if j<292 then (if j<291 then [1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592] else [1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607]) else (if j<293 then [1608, 1609, 1610, 1611, 1612, 1613, 1614, 1615, 1616, 1617] else [1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1632, 1633, 1634]))) else (if j<297 then (if j<295 then [1635, 1636, 1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645, 1646, 1647, 1648, 1649, 1650, 1651, 1652, 1653, 1654, 1655, 1656, 1657, 1658] else (if j<296 then [1659] else [1660, 1661])) else (if j<299 then (if j<298 then [1662, 1663, 1664] else [1665, 1666]) else (if j<300 then [1667, 1668, 1669, 1670] else [1671, 1672, 1673, 1674, 1675, 1676])))) else (if j<308 then (if j<304 then (if j<302 then [1677] else (if j<303 then [1678] else [1679, 1680])) else (if j<306 then (if j<305 then [1681, 1682, 1683, 1684] else [1685, 1686, 1687]) else (if j<307 then [1688, 1689, 1690, 1691, 1692, 1693] else [1694]))) else (if j<312 then (if j<310 then (if j<309 then [1695, 1696, 1697, 1698] else [1699, 1700, 1701, 1702, 1703, 1704, 1705]) else (if j<311 then [1706, 1707, 1708, 1709, 1710, 1711] else [1712, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722])) else (if j<314 then (if j<313 then [1723] else [1724]) else (if j<315 then [1725] else [1726, 1727]))))) else (if j<330 then (if j<323 then (if j<319 then (if j<317 then [1728] else (if j<318 then [1729, 1730, 1731, 1732] else [1733, 1734, 1735, 1736, 1737, 1738, 1739])) else (if j<321 then (if j<320 then [1740] else [1741, 1742, 1743, 1744, 1745, 1746]) else (if j<322 then [1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756] else [1757]))) else (if j<326 then (if j<324 then [1758, 1759] else (if j<325 then [1760, 1761, 1762, 1763, 1764, 1765, 1766] else [1767, 1768, 1769, 1770, 1771, 1772, 1773, 1774, 1775, 1776, 1777])) else (if j<328 then (if j<327 then [1778, 1779] else [1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790]) else (if j<329 then [1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1806, 1807] else [1808])))) else (if j<337 then (if j<333 then (if j<331 then [1809] else (if j<332 then [1810] else [1811, 1812])) else (if j<335 then (if j<334 then [1813, 1814, 1815, 1816] else [1817, 1818, 1819, 1820, 1821, 1822]) else (if j<336 then [1823, 1824, 1825] else [1826, 1827, 1828, 1829, 1830, 1831]))) else (if j<341 then (if j<339 then (if j<338 then [1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840] else [1841]) else (if j<340 then [1842, 1843, 1844, 1845] else [1846, 1847, 1848, 1849, 1850, 1851, 1852])) else (if j<343 then (if j<342 then [1853, 1854, 1855, 1856, 1857, 1858, 1859, 1860, 1861, 1862] else [1863, 1864, 1865, 1866, 1867, 1868]) else (if j<344 then [1869, 1870, 1871, 1872, 1873, 1874, 1875, 1876, 1877, 1878, 1879] else [1880, 1881, 1882, 1883, 1884, 1885, 1886, 1887, 1888, 1889, 1890, 1891, 1892, 1893, 1894, 1895]))))))) else (if j<403 then (if j<374 then (if j<359 then (if j<352 then (if j<348 then (if j<346 then [1896] else (if j<347 then [1897] else [1898])) else (if j<350 then (if j<349 then [1899, 1900] else [1901]) else (if j<351 then [1902, 1903] else [1904]))) else (if j<355 then (if j<353 then [1905, 1906, 1907, 1908] else (if j<354 then [1909, 1910, 1911, 1912, 1913, 1914, 1915] else [1916, 1917, 1918, 1919, 1920, 1921])) else (if j<357 then (if j<356 then [1922, 1923, 1924, 1925, 1926, 1927, 1928, 1929, 1930, 1931, 1932] else [1933]) else (if j<358 then [1934, 1935, 1936, 1937, 1938, 1939] else [1940, 1941, 1942, 1943, 1944, 1945, 1946, 1947, 1948, 1949])))) else (if j<366 then (if j<362 then (if j<360 then [1950, 1951, 1952, 1953, 1954, 1955, 1956, 1957, 1958] else (if j<361 then [1959, 1960, 1961, 1962, 1963, 1964, 1965, 1966, 1967, 1968, 1969, 1970, 1971, 1972, 1973, 1974] else [1975])) else (if j<364 then (if j<363 then [1976, 1977] else [1978, 1979, 1980, 1981, 1982, 1983, 1984]) else (if j<365 then [1985, 1986, 1987, 1988, 1989, 1990, 1991, 1992, 1993, 1994, 1995] else [1996, 1997, 1998, 1999, 2000, 2001, 2002, 2003, 2004, 2005]))) else (if j<370 then (if j<368 then (if j<367 then [2006, 2007, 2008, 2009, 2010, 2011, 2012, 2013, 2014, 2015, 2016, 2017, 2018, 2019, 2020, 2021, 2022] else [2023, 2024]) else (if j<369 then [2025, 2026, 2027, 2028, 2029, 2030, 2031, 2032, 2033, 2034, 2035] else [2036, 2037, 2038, 2039, 2040, 2041, 2042, 2043, 2044, 2045, 2046, 2047, 2048, 2049, 2050, 2051, 2052])) else (if j<372 then (if j<371 then [2053, 2054, 2055, 2056, 2057, 2058, 2059, 2060, 2061, 2062, 2063, 2064, 2065, 2066, 2067, 2068] else [2069, 2070, 2071, 2072, 2073, 2074, 2075, 2076, 2077, 2078, 2079, 2080, 2081, 2082, 2083, 2084, 2085, 2086, 2087, 2088, 2089, 2090, 2091, 2092, 2093, 2094, 2095]) else (if j<373 then [2096] else [2097]))))) else (if j<388 then (if j<381 then (if j<377 then (if j<375 then [2098] else (if j<376 then [2099] else [2100, 2101])) else (if j<379 then (if j<378 then [2102, 2103] else [2104]) else (if j<380 then [2105, 2106] else [2107, 2108, 2109]))) else (if j<384 then (if j<382 then [2110] else (if j<383 then [2111, 2112, 2113, 2114] else [2115, 2116, 2117, 2118, 2119, 2120, 2121])) else (if j<386 then (if j<385 then [2122, 2123, 2124, 2125, 2126, 2127, 2128] else [2129, 2130, 2131, 2132, 2133, 2134]) else (if j<387 then [2135, 2136, 2137, 2138, 2139, 2140, 2141, 2142, 2143, 2144, 2145] else [2146, 2147, 2148, 2149, 2150, 2151, 2152, 2153, 2154, 2155, 2156, 2157, 2158, 2159, 2160, 2161])))) else (if j<395 then (if j<391 then (if j<389 then [2162] else (if j<390 then [2163, 2164, 2165, 2166] else [2167, 2168, 2169, 2170, 2171, 2172, 2173])) else (if j<393 then (if j<392 then [2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182] else [2183, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198]) else (if j<394 then [2199, 2200, 2201, 2202, 2203, 2204, 2205, 2206, 2207, 2208, 2209, 2210, 2211, 2212, 2213, 2214, 2215, 2216, 2217, 2218, 2219, 2220] else [2221]))) else (if j<399 then (if j<397 then (if j<396 then [2222, 2223] else [2224, 2225, 2226, 2227, 2228, 2229, 2230]) else (if j<398 then [2231, 2232, 2233, 2234, 2235, 2236, 2237, 2238, 2239, 2240, 2241] else [2242, 2243, 2244, 2245, 2246, 2247, 2248, 2249, 2250, 2251, 2252])) else (if j<401 then (if j<400 then [2253, 2254, 2255, 2256, 2257, 2258, 2259, 2260, 2261, 2262] else [2263, 2264, 2265, 2266, 2267, 2268, 2269, 2270, 2271, 2272, 2273, 2274, 2275, 2276, 2277, 2278, 2279]) else (if j<402 then [2280, 2281, 2282, 2283, 2284, 2285, 2286, 2287, 2288, 2289, 2290, 2291, 2292, 2293, 2294, 2295, 2296, 2297, 2298, 2299, 2300, 2301, 2302, 2303] else [2304, 2305])))))) else (if j<432 then (if j<417 then (if j<410 then (if j<406 then (if j<404 then [2306, 2307, 2308, 2309, 2310, 2311, 2312] else (if j<405 then [2313, 2314, 2315, 2316, 2317, 2318, 2319, 2320, 2321, 2322, 2323] else [2324, 2325, 2326, 2327, 2328, 2329, 2330, 2331, 2332, 2333, 2334, 2335, 2336, 2337, 2338, 2339])) else (if j<408 then (if j<407 then [2340, 2341, 2342, 2343, 2344, 2345, 2346, 2347, 2348, 2349, 2350, 2351, 2352, 2353, 2354, 2355, 2356, 2357, 2358, 2359, 2360, 2361, 2362, 2363, 2364, 2365, 2366] else [2367, 2368, 2369, 2370, 2371, 2372, 2373, 2374, 2375, 2376, 2377, 2378, 2379, 2380, 2381, 2382, 2383, 2384, 2385, 2386, 2387, 2388, 2389, 2390, 2391, 2392, 2393, 2394, 2395, 2396, 2397, 2398, 2399, 2400, 2401, 2402]) else (if j<409 then [2403] else [2404, 2405]))) else (if j<413 then (if j<411 then [2406, 2407, 2408] else (if j<412 then [2409] else [2410, 2411])) else (if j<415 then (if j<414 then [2412, 2413] else [2414, 2415, 2416, 2417]) else (if j<416 then [2418, 2419, 2420] else [2421, 2422, 2423, 2424, 2425, 2426])))) else (if j<424 then (if j<420 then (if j<418 then [2427] else (if j<419 then [2428] else [2429, 2430])) else (if j<422 then (if j<421 then [2431, 2432, 2433, 2434] else [2435]) else (if j<423 then [2436, 2437, 2438, 2439] else [2440, 2441, 2442, 2443, 2444, 2445, 2446]))) else (if j<428 then (if j<426 then (if j<425 then [2447] else [2448, 2449, 2450, 2451, 2452, 2453]) else (if j<427 then [2454, 2455, 2456, 2457, 2458, 2459, 2460, 2461, 2462, 2463] else [2464])) else (if j<430 then (if j<429 then [2465] else [2466]) else (if j<431 then [2467, 2468] else [2469]))))) else (if j<446 then (if j<439 then (if j<435 then (if j<433 then [2470, 2471, 2472, 2473] else (if j<434 then [2474, 2475, 2476, 2477, 2478, 2479, 2480] else [2481])) else (if j<437 then (if j<436 then [2482, 2483] else [2484, 2485, 2486, 2487, 2488, 2489, 2490]) else (if j<438 then [2491, 2492, 2493, 2494, 2495, 2496, 2497, 2498, 2499, 2500, 2501] else [2502]))) else (if j<442 then (if j<440 then [2503, 2504, 2505] else (if j<441 then [2506, 2507, 2508, 2509, 2510, 2511, 2512, 2513, 2514, 2515] else [2516, 2517, 2518, 2519, 2520, 2521, 2522, 2523, 2524, 2525, 2526, 2527, 2528, 2529, 2530])) else (if j<444 then (if j<443 then [2531] else [2532, 2533]) else (if j<445 then [2534, 2535, 2536] else [2537, 2538])))) else (if j<453 then (if j<449 then (if j<447 then [2539, 2540, 2541, 2542] else (if j<448 then [2543, 2544, 2545, 2546, 2547, 2548] else [2549, 2550, 2551])) else (if j<451 then (if j<450 then [2552, 2553, 2554, 2555, 2556, 2557] else [2558, 2559, 2560, 2561, 2562, 2563, 2564, 2565, 2566]) else (if j<452 then [2567] else [2568]))) else (if j<457 then (if j<455 then (if j<454 then [2569, 2570] else [2571, 2572, 2573, 2574]) else (if j<456 then [2575, 2576, 2577] else [2578, 2579, 2580, 2581, 2582, 2583])) else (if j<459 then (if j<458 then [2584] else [2585, 2586, 2587, 2588]) else (if j<460 then [2589, 2590, 2591, 2592, 2593, 2594, 2595] else [2596, 2597, 2598, 2599, 2600, 2601]))))))))) else (if j<691 then (if j<576 then (if j<518 then (if j<489 then (if j<475 then (if j<468 then (if j<464 then (if j<462 then [2602, 2603, 2604, 2605, 2606, 2607, 2608, 2609, 2610, 2611, 2612] else (if j<463 then [2613] else [2614, 2615, 2616, 2617, 2618, 2619])) else (if j<466 then (if j<465 then [2620, 2621, 2622, 2623, 2624, 2625, 2626, 2627, 2628, 2629] else [2630, 2631, 2632, 2633, 2634, 2635, 2636, 2637, 2638]) else (if j<467 then [2639, 2640, 2641, 2642, 2643, 2644, 2645, 2646, 2647, 2648, 2649, 2650, 2651, 2652, 2653, 2654] else [2655]))) else (if j<471 then (if j<469 then [2656] else (if j<470 then [2657] else [2658, 2659])) else (if j<473 then (if j<472 then [2660] else [2661, 2662, 2663, 2664]) else (if j<474 then [2665, 2666, 2667, 2668, 2669, 2670, 2671] else [2672])))) else (if j<482 then (if j<478 then (if j<476 then [2673, 2674, 2675, 2676, 2677, 2678] else (if j<477 then [2679, 2680, 2681, 2682, 2683, 2684, 2685, 2686, 2687, 2688] else [2689])) else (if j<480 then (if j<479 then [2690, 2691] else [2692, 2693, 2694, 2695, 2696, 2697, 2698]) else (if j<481 then [2699, 2700, 2701, 2702, 2703, 2704, 2705, 2706, 2707, 2708, 2709] else [2710, 2711]))) else (if j<485 then (if j<483 then [2712, 2713, 2714, 2715, 2716, 2717, 2718, 2719, 2720, 2721, 2722] else (if j<484 then [2723, 2724, 2725, 2726, 2727, 2728, 2729, 2730, 2731, 2732, 2733, 2734, 2735, 2736, 2737, 2738, 2739] else [2740])) else (if j<487 then (if j<486 then [2741, 2742, 2743] else [2744, 2745, 2746, 2747, 2748, 2749, 2750, 2751, 2752, 2753]) else (if j<488 then [2754, 2755, 2756, 2757, 2758, 2759, 2760, 2761, 2762, 2763, 2764, 2765, 2766, 2767, 2768] else [2769, 2770, 2771]))))) else (if j<503 then (if j<496 then (if j<492 then (if j<490 then [2772, 2773, 2774, 2775, 2776, 2777, 2778, 2779, 2780, 2781, 2782, 2783, 2784, 2785, 2786, 2787] else (if j<491 then [2788, 2789, 2790, 2791, 2792, 2793, 2794, 2795, 2796, 2797, 2798, 2799, 2800, 2801, 2802, 2803, 2804, 2805, 2806, 2807, 2808, 2809, 2810, 2811] else [2812])) else (if j<494 then (if j<493 then [2813] else [2814]) else (if j<495 then [2815, 2816] else [2817, 2818, 2819, 2820]))) else (if j<499 then (if j<497 then [2821, 2822, 2823, 2824] else (if j<498 then [2825, 2826, 2827] else [2828, 2829, 2830, 2831, 2832, 2833])) else (if j<501 then (if j<500 then [2834, 2835, 2836, 2837, 2838, 2839, 2840, 2841, 2842] else [2843]) else (if j<502 then [2844, 2845, 2846, 2847] else [2848, 2849, 2850, 2851, 2852, 2853, 2854])))) else (if j<510 then (if j<506 then (if j<504 then [2855, 2856, 2857, 2858, 2859, 2860, 2861] else (if j<505 then [2862, 2863, 2864, 2865, 2866, 2867] else [2868, 2869, 2870, 2871, 2872, 2873, 2874, 2875, 2876, 2877, 2878])) else (if j<508 then (if j<507 then [2879, 2880, 2881, 2882, 2883, 2884, 2885, 2886, 2887, 2888, 2889, 2890, 2891, 2892, 2893, 2894] else [2895]) else (if j<509 then [2896, 2897, 2898, 2899] else [2900, 2901, 2902, 2903, 2904, 2905, 2906]))) else (if j<514 then (if j<512 then (if j<511 then [2907, 2908, 2909, 2910, 2911, 2912, 2913, 2914, 2915] else [2916, 2917, 2918, 2919, 2920, 2921, 2922, 2923, 2924, 2925, 2926, 2927, 2928, 2929, 2930, 2931]) else (if j<513 then [2932, 2933, 2934, 2935, 2936, 2937, 2938, 2939, 2940, 2941, 2942, 2943, 2944, 2945, 2946, 2947, 2948, 2949, 2950, 2951, 2952, 2953] else [2954])) else (if j<516 then (if j<515 then [2955] else [2956]) else (if j<517 then [2957, 2958] else [2959])))))) else (if j<547 then (if j<532 then (if j<525 then (if j<521 then (if j<519 then [2960, 2961] else (if j<520 then [2962] else [2963, 2964, 2965, 2966])) else (if j<523 then (if j<522 then [2967, 2968, 2969, 2970, 2971, 2972, 2973] else [2974, 2975, 2976, 2977]) else (if j<524 then [2978, 2979, 2980, 2981, 2982, 2983, 2984] else [2985]))) else (if j<528 then (if j<526 then [2986, 2987, 2988, 2989, 2990, 2991] else (if j<527 then [2992, 2993, 2994, 2995, 2996, 2997, 2998, 2999, 3000, 3001] else [3002, 3003, 3004, 3005, 3006, 3007, 3008, 3009, 3010])) else (if j<530 then (if j<529 then [3011, 3012, 3013, 3014, 3015, 3016, 3017, 3018, 3019, 3020, 3021, 3022, 3023, 3024, 3025, 3026] else [3027]) else (if j<531 then [3028, 3029] else [3030, 3031, 3032, 3033, 3034, 3035, 3036])))) else (if j<539 then (if j<535 then (if j<533 then [3037, 3038, 3039, 3040, 3041, 3042, 3043, 3044, 3045, 3046, 3047] else (if j<534 then [3048, 3049, 3050, 3051, 3052, 3053, 3054] else [3055, 3056, 3057, 3058, 3059, 3060, 3061, 3062, 3063, 3064, 3065])) else (if j<537 then (if j<536 then [3066, 3067] else [3068, 3069, 3070, 3071, 3072, 3073, 3074, 3075, 3076, 3077, 3078]) else (if j<538 then [3079, 3080, 3081, 3082, 3083, 3084, 3085, 3086, 3087, 3088, 3089, 3090, 3091, 3092, 3093, 3094, 3095] else [3096, 3097, 3098, 3099, 3100, 3101, 3102, 3103, 3104, 3105, 3106, 3107, 3108, 3109, 3110, 3111]))) else (if j<543 then (if j<541 then (if j<540 then [3112, 3113, 3114, 3115, 3116, 3117, 3118, 3119, 3120, 3121, 3122, 3123, 3124, 3125, 3126, 3127, 3128, 3129, 3130, 3131, 3132, 3133, 3134, 3135, 3136, 3137, 3138] else [3139]) else (if j<542 then [3140, 3141] else [3142, 3143, 3144, 3145, 3146, 3147, 3148])) else (if j<545 then (if j<544 then [3149, 3150, 3151, 3152, 3153, 3154, 3155, 3156, 3157, 3158, 3159] else [3160, 3161, 3162]) else (if j<546 then [3163, 3164, 3165, 3166, 3167, 3168, 3169, 3170, 3171, 3172, 3173, 3174, 3175, 3176, 3177, 3178] else [3179, 3180, 3181, 3182, 3183, 3184, 3185, 3186, 3187, 3188, 3189, 3190, 3191, 3192, 3193, 3194, 3195, 3196, 3197, 3198, 3199, 3200, 3201, 3202]))))) else (if j<561 then (if j<554 then (if j<550 then (if j<548 then [3203, 3204, 3205, 3206, 3207, 3208, 3209, 3210, 3211, 3212, 3213, 3214, 3215, 3216, 3217, 3218, 3219, 3220, 3221, 3222, 3223, 3224] else (if j<549 then [3225, 3226, 3227, 3228, 3229, 3230, 3231, 3232, 3233, 3234, 3235, 3236, 3237, 3238, 3239, 3240, 3241, 3242, 3243, 3244, 3245, 3246, 3247, 3248, 3249, 3250, 3251, 3252, 3253, 3254, 3255, 3256, 3257, 3258, 3259, 3260] else [3261])) else (if j<552 then (if j<551 then [3262] else [3263]) else (if j<553 then [3264] else [3265, 3266]))) else (if j<557 then (if j<555 then [3267, 3268] else (if j<556 then [3269] else [3270, 3271])) else (if j<559 then (if j<558 then [3272, 3273, 3274] else [3275]) else (if j<560 then [3276, 3277, 3278, 3279] else [3280, 3281, 3282, 3283, 3284, 3285, 3286])))) else (if j<568 then (if j<564 then (if j<562 then [3287, 3288, 3289, 3290, 3291, 3292, 3293] else (if j<563 then [3294, 3295, 3296, 3297] else [3298, 3299, 3300, 3301, 3302, 3303, 3304])) else (if j<566 then (if j<565 then [3305, 3306, 3307, 3308, 3309, 3310, 3311, 3312, 3313, 3314] else [3315]) else (if j<567 then [3316, 3317, 3318, 3319] else [3320, 3321, 3322, 3323, 3324, 3325, 3326]))) else (if j<572 then (if j<570 then (if j<569 then [3327, 3328, 3329, 3330, 3331, 3332, 3333, 3334, 3335] else [3336, 3337, 3338, 3339, 3340, 3341, 3342, 3343, 3344, 3345, 3346, 3347, 3348, 3349, 3350, 3351]) else (if j<571 then [3352, 3353, 3354, 3355, 3356, 3357, 3358, 3359, 3360, 3361, 3362, 3363, 3364, 3365, 3366, 3367, 3368, 3369, 3370, 3371, 3372, 3373] else [3374])) else (if j<574 then (if j<573 then [3375, 3376] else [3377, 3378, 3379, 3380, 3381, 3382, 3383]) else (if j<575 then [3384, 3385, 3386, 3387, 3388, 3389, 3390, 3391, 3392, 3393, 3394] else [3395, 3396, 3397, 3398, 3399, 3400, 3401, 3402, 3403, 3404, 3405]))))))) else (if j<633 then (if j<604 then (if j<590 then (if j<583 then (if j<579 then (if j<577 then [3406, 3407, 3408, 3409, 3410, 3411, 3412] else (if j<578 then [3413, 3414, 3415, 3416, 3417, 3418, 3419, 3420, 3421, 3422, 3423] else [3424, 3425, 3426, 3427, 3428, 3429, 3430, 3431, 3432, 3433, 3434, 3435, 3436, 3437, 3438])) else (if j<581 then (if j<580 then [3439, 3440] else [3441, 3442, 3443, 3444, 3445, 3446, 3447]) else (if j<582 then [3448, 3449, 3450, 3451, 3452, 3453, 3454, 3455, 3456, 3457, 3458] else [3459, 3460, 3461, 3462, 3463, 3464, 3465, 3466, 3467, 3468, 3469, 3470, 3471, 3472, 3473, 3474]))) else (if j<586 then (if j<584 then [3475, 3476, 3477, 3478, 3479, 3480, 3481, 3482, 3483, 3484, 3485, 3486, 3487, 3488, 3489, 3490, 3491, 3492, 3493, 3494, 3495, 3496, 3497, 3498, 3499, 3500, 3501] else (if j<585 then [3502, 3503, 3504, 3505, 3506, 3507, 3508, 3509, 3510, 3511, 3512, 3513, 3514, 3515, 3516, 3517, 3518, 3519, 3520, 3521, 3522, 3523, 3524, 3525, 3526, 3527, 3528, 3529, 3530, 3531, 3532, 3533, 3534, 3535, 3536, 3537] else [3538])) else (if j<588 then (if j<587 then [3539, 3540] else [3541, 3542, 3543, 3544, 3545, 3546, 3547]) else (if j<589 then [3548, 3549, 3550, 3551, 3552, 3553, 3554, 3555, 3556, 3557, 3558] else [3559, 3560, 3561])))) else (if j<597 then (if j<593 then (if j<591 then [3562, 3563, 3564, 3565, 3566, 3567, 3568, 3569, 3570, 3571] else (if j<592 then [3572, 3573, 3574, 3575, 3576, 3577, 3578, 3579, 3580, 3581, 3582, 3583, 3584, 3585, 3586] else [3587, 3588, 3589, 3590, 3591, 3592, 3593, 3594, 3595, 3596, 3597, 3598, 3599, 3600, 3601, 3602, 3603, 3604, 3605, 3606, 3607, 3608])) else (if j<595 then (if j<594 then [3609, 3610, 3611, 3612, 3613, 3614, 3615, 3616, 3617, 3618, 3619, 3620, 3621, 3622, 3623, 3624, 3625, 3626, 3627, 3628, 3629, 3630, 3631, 3632, 3633, 3634, 3635, 3636, 3637, 3638, 3639, 3640, 3641, 3642, 3643, 3644] else [3645, 3646, 3647, 3648, 3649, 3650, 3651, 3652, 3653, 3654, 3655, 3656, 3657, 3658, 3659, 3660, 3661, 3662, 3663, 3664, 3665, 3666, 3667, 3668, 3669, 3670, 3671, 3672, 3673, 3674, 3675, 3676, 3677, 3678, 3679, 3680, 3681, 3682, 3683, 3684, 3685, 3686, 3687, 3688, 3689, 3690]) else [595])) else (if j<600 then (if j<598 then [596] else (if j<599 then [597, 598] else [595])) else (if j<602 then (if j<601 then [596] else [597, 598]) else (if j<603 then [599] else [600, 601]))))) else (if j<618 then (if j<611 then (if j<607 then (if j<605 then [602, 603, 604] else (if j<606 then [595] else [605])) else (if j<609 then (if j<608 then [606, 607] else [595]) else (if j<610 then [596] else [597, 598]))) else (if j<614 then (if j<612 then [605] else (if j<613 then [606, 607] else [608])) else (if j<616 then (if j<615 then [609, 610] else [611, 612]) else (if j<617 then [613, 614, 615, 616] else [595])))) else (if j<625 then (if j<621 then (if j<619 then [596] else (if j<620 then [597, 598] else [599])) else (if j<623 then (if j<622 then [600, 601] else [602, 603, 604]) else (if j<624 then [605] else [606, 607]))) else (if j<629 then (if j<627 then (if j<626 then [608] else [609, 610]) else (if j<628 then [611, 612] else [613, 614, 615, 616])) else (if j<631 then (if j<630 then [617] else [618, 619]) else (if j<632 then [620, 621, 622] else [623, 624])))))) else (if j<662 then (if j<647 then (if j<640 then (if j<636 then (if j<634 then [625, 626, 627, 628] else (if j<635 then [629, 630, 631, 632, 633, 634] else [595])) else (if j<638 then (if j<637 then [605] else [606, 607]) else (if j<639 then [635] else [636, 637]))) else (if j<643 then (if j<641 then [638, 639, 640] else (if j<642 then [595] else [596])) else (if j<645 then (if j<644 then [597, 598] else [605]) else (if j<646 then [606, 607] else [608])))) else (if j<654 then (if j<650 then (if j<648 then [609, 610] else (if j<649 then [611, 612] else [613, 614, 615, 616])) else (if j<652 then (if j<651 then [635] else [636, 637]) else (if j<653 then [638, 639, 640] else [641]))) else (if j<658 then (if j<656 then (if j<655 then [642, 643] else [644, 645]) else (if j<657 then [646, 647, 648, 649] else [650, 651, 652])) else (if j<660 then (if j<659 then [653, 654, 655, 656, 657, 658] else [595]) else (if j<661 then [596] else [597, 598]))))) else (if j<676 then (if j<669 then (if j<665 then (if j<663 then [599] else (if j<664 then [600, 601] else [602, 603, 604])) else (if j<667 then (if j<666 then [605] else [606, 607]) else (if j<668 then [608] else [609, 610]))) else (if j<672 then (if j<670 then [611, 612] else (if j<671 then [613, 614, 615, 616] else [617])) else (if j<674 then (if j<673 then [618, 619] else [620, 621, 622]) else (if j<675 then [623, 624] else [625, 626, 627, 628])))) else (if j<683 then (if j<679 then (if j<677 then [629, 630, 631, 632, 633, 634] else (if j<678 then [635] else [636, 637])) else (if j<681 then (if j<680 then [638, 639, 640] else [641]) else (if j<682 then [642, 643] else [644, 645]))) else (if j<687 then (if j<685 then (if j<684 then [646, 647, 648, 649] else [650, 651, 652]) else (if j<686 then [653, 654, 655, 656, 657, 658] else [659])) else (if j<689 then (if j<688 then [660, 661] else [662, 663, 664]) else (if j<690 then [665, 666] else [667, 668, 669, 670])))))))) else (if j<806 then (if j<748 then (if j<719 then (if j<705 then (if j<698 then (if j<694 then (if j<692 then [671, 672, 673, 674, 675, 676] else (if j<693 then [677, 678, 679] else [680, 681, 682, 683, 684, 685])) else (if j<696 then (if j<695 then [686, 687, 688, 689, 690, 691, 692, 693, 694] else [595]) else (if j<697 then [695] else [696, 697]))) else (if j<701 then (if j<699 then [595] else (if j<700 then [605] else [606, 607])) else (if j<703 then (if j<702 then [695] else [696, 697]) else (if j<704 then [698] else [699, 700])))) else (if j<712 then (if j<708 then (if j<706 then [701, 702] else (if j<707 then [703, 704, 705, 706] else [595])) else (if j<710 then (if j<709 then [596] else [605]) else (if j<711 then [606, 607] else [608]))) else (if j<715 then (if j<713 then [609, 610] else (if j<714 then [611, 612] else [613, 614, 615, 616])) else (if j<717 then (if j<716 then [695] else [698]) else (if j<718 then [699, 700] else [701, 702]))))) else (if j<733 then (if j<726 then (if j<722 then (if j<720 then [703, 704, 705, 706] else (if j<721 then [707] else [708])) else (if j<724 then (if j<723 then [709, 710] else [711, 712, 713, 714]) else (if j<725 then [715] else [716, 717, 718, 719]))) else (if j<729 then (if j<727 then [720, 721, 722, 723, 724, 725, 726] else (if j<728 then [595] else [596])) else (if j<731 then (if j<730 then [599] else [605]) else (if j<732 then [606, 607] else [608])))) else (if j<740 then (if j<736 then (if j<734 then [609, 610] else (if j<735 then [611, 612] else [613, 614, 615, 616])) else (if j<738 then (if j<737 then [617] else [618, 619]) else (if j<739 then [620, 621, 622] else [623, 624]))) else (if j<744 then (if j<742 then (if j<741 then [625, 626, 627, 628] else [629, 630, 631, 632, 633, 634]) else (if j<743 then [695] else [698])) else (if j<746 then (if j<745 then [699, 700] else [701, 702]) else (if j<747 then [703, 704, 705, 706] else [707])))))) else (if j<777 then (if j<762 then (if j<755 then (if j<751 then (if j<749 then [708] else (if j<750 then [709, 710] else [711, 712, 713, 714])) else (if j<753 then (if j<752 then [715] else [716, 717, 718, 719]) else (if j<754 then [720, 721, 722, 723, 724, 725, 726] else [727]))) else (if j<758 then (if j<756 then [728] else (if j<757 then [729] else [730, 731])) else (if j<760 then (if j<759 then [732, 733, 734, 735] else [736, 737, 738, 739, 740, 741]) else (if j<761 then [742] else [743, 744, 745, 746])))) else (if j<769 then (if j<765 then (if j<763 then [747, 748, 749, 750, 751, 752, 753] else (if j<764 then [754, 755, 756, 757, 758, 759, 760, 761, 762, 763] else [595])) else (if j<767 then (if j<766 then [605] else [606, 607]) else (if j<768 then [635] else [636, 637]))) else (if j<773 then (if j<771 then (if j<770 then [638, 639, 640] else [695]) else (if j<772 then [696, 697] else [698])) else (if j<775 then (if j<774 then [699, 700] else [701, 702]) else (if j<776 then [703, 704, 705, 706] else [764]))))) else (if j<791 then (if j<784 then (if j<780 then (if j<778 then [765, 766] else (if j<779 then [767, 768, 769] else [770, 771])) else (if j<782 then (if j<781 then [772, 773, 774, 775] else [776, 777, 778, 779, 780, 781]) else (if j<783 then [595] else [596]))) else (if j<787 then (if j<785 then [605] else (if j<786 then [606, 607] else [608])) else (if j<789 then (if j<788 then [609, 610] else [611, 612]) else (if j<790 then [613, 614, 615, 616] else [635])))) else (if j<798 then (if j<794 then (if j<792 then [636, 637] else (if j<793 then [638, 639, 640] else [641])) else (if j<796 then (if j<795 then [642, 643] else [644, 645]) else (if j<797 then [646, 647, 648, 649] else [650, 651, 652]))) else (if j<802 then (if j<800 then (if j<799 then [653, 654, 655, 656, 657, 658] else [695]) else (if j<801 then [698] else [699, 700])) else (if j<804 then (if j<803 then [701, 702] else [703, 704, 705, 706]) else (if j<805 then [707] else [708]))))))) else (if j<864 then (if j<835 then (if j<820 then (if j<813 then (if j<809 then (if j<807 then [709, 710] else (if j<808 then [711, 712, 713, 714] else [715])) else (if j<811 then (if j<810 then [716, 717, 718, 719] else [720, 721, 722, 723, 724, 725, 726]) else (if j<812 then [764] else [765, 766]))) else (if j<816 then (if j<814 then [767, 768, 769] else (if j<815 then [770, 771] else [772, 773, 774, 775])) else (if j<818 then (if j<817 then [776, 777, 778, 779, 780, 781] else [782]) else (if j<819 then [783] else [784, 785])))) else (if j<827 then (if j<823 then (if j<821 then [786, 787, 788, 789] else (if j<822 then [790, 791, 792] else [793, 794, 795, 796, 797, 798])) else (if j<825 then (if j<824 then [799] else [800, 801, 802, 803]) else (if j<826 then [804, 805, 806, 807, 808, 809, 810] else [811, 812, 813, 814, 815, 816]))) else (if j<831 then (if j<829 then (if j<828 then [817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827] else [595]) else (if j<830 then [596] else [599])) else (if j<833 then (if j<832 then [605] else [606, 607]) else (if j<834 then [608] else [609, 610]))))) else (if j<849 then (if j<842 then (if j<838 then (if j<836 then [611, 612] else (if j<837 then [613, 614, 615, 616] else [617])) else (if j<840 then (if j<839 then [618, 619] else [620, 621, 622]) else (if j<841 then [623, 624] else [625, 626, 627, 628]))) else (if j<845 then (if j<843 then [629, 630, 631, 632, 633, 634] else (if j<844 then [635] else [636, 637])) else (if j<847 then (if j<846 then [638, 639, 640] else [641]) else (if j<848 then [642, 643] else [644, 645])))) else (if j<856 then (if j<852 then (if j<850 then [646, 647, 648, 649] else (if j<851 then [650, 651, 652] else [653, 654, 655, 656, 657, 658])) else (if j<854 then (if j<853 then [659] else [660, 661]) else (if j<855 then [662, 663, 664] else [665, 666]))) else (if j<860 then (if j<858 then (if j<857 then [667, 668, 669, 670] else [671, 672, 673, 674, 675, 676]) else (if j<859 then [677, 678, 679] else [680, 681, 682, 683, 684, 685])) else (if j<862 then (if j<861 then [686, 687, 688, 689, 690, 691, 692, 693, 694] else [695]) else (if j<863 then [698] else [699, 700])))))) else (if j<893 then (if j<878 then (if j<871 then (if j<867 then (if j<865 then [701, 702] else (if j<866 then [703, 704, 705, 706] else [707])) else (if j<869 then (if j<868 then [708] else [709, 710]) else (if j<870 then [711, 712, 713, 714] else [715]))) else (if j<874 then (if j<872 then [716, 717, 718, 719] else (if j<873 then [720, 721, 722, 723, 724, 725, 726] else [727])) else (if j<876 then (if j<875 then [728] else [729]) else (if j<877 then [730, 731] else [732, 733, 734, 735])))) else (if j<885 then (if j<881 then (if j<879 then [736, 737, 738, 739, 740, 741] else (if j<880 then [742] else [743, 744, 745, 746])) else (if j<883 then (if j<882 then [747, 748, 749, 750, 751, 752, 753] else [754, 755, 756, 757, 758, 759, 760, 761, 762, 763]) else (if j<884 then [764] else [765, 766]))) else (if j<889 then (if j<887 then (if j<886 then [767, 768, 769] else [770, 771]) else (if j<888 then [772, 773, 774, 775] else [776, 777, 778, 779, 780, 781])) else (if j<891 then (if j<890 then [782] else [783]) else (if j<892 then [784, 785] else [786, 787, 788, 789]))))) else (if j<907 then (if j<900 then (if j<896 then (if j<894 then [790, 791, 792] else (if j<895 then [793, 794, 795, 796, 797, 798] else [799])) else (if j<898 then (if j<897 then [800, 801, 802, 803] else [804, 805, 806, 807, 808, 809, 810]) else (if j<899 then [811, 812, 813, 814, 815, 816] else [817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827]))) else (if j<903 then (if j<901 then [828] else (if j<902 then [829] else [830])) else (if j<905 then (if j<904 then [831, 832] else [833, 834, 835, 836]) else (if j<906 then [837, 838, 839, 840, 841, 842] else [843, 844, 845])))) else (if j<914 then (if j<910 then (if j<908 then [846, 847, 848, 849, 850, 851] else (if j<909 then [852, 853, 854, 855, 856, 857, 858, 859, 860] else [861])) else (if j<912 then (if j<911 then [862, 863, 864, 865] else [866, 867, 868, 869, 870, 871, 872]) else (if j<913 then [873, 874, 875, 876, 877, 878, 879, 880, 881, 882] else [883, 884, 885, 886, 887, 888]))) else (if j<918 then (if j<916 then (if j<915 then [889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899] else [900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 915]) else (if j<917 then [595] else [695])) else (if j<920 then (if j<919 then [696, 697] else [916]) else (if j<921 then [917, 918] else [919, 920, 921])))))))))) else (if j<1383 then (if j<1152 then (if j<1037 then (if j<979 then (if j<950 then (if j<936 then (if j<929 then (if j<925 then (if j<923 then [595] else (if j<924 then [605] else [606, 607])) else (if j<927 then (if j<926 then [695] else [696, 697]) else (if j<928 then [698] else [699, 700]))) else (if j<932 then (if j<930 then [701, 702] else (if j<931 then [703, 704, 705, 706] else [916])) else (if j<934 then (if j<933 then [917, 918] else [919, 920, 921]) else (if j<935 then [922] else [923, 924])))) else (if j<943 then (if j<939 then (if j<937 then [925, 926] else (if j<938 then [927, 928, 929, 930] else [931, 932, 933])) else (if j<941 then (if j<940 then [934, 935, 936, 937, 938, 939] else [595]) else (if j<942 then [596] else [605]))) else (if j<946 then (if j<944 then [606, 607] else (if j<945 then [608] else [609, 610])) else (if j<948 then (if j<947 then [611, 612] else [613, 614, 615, 616]) else (if j<949 then [695] else [698]))))) else (if j<964 then (if j<957 then (if j<953 then (if j<951 then [699, 700] else (if j<952 then [701, 702] else [703, 704, 705, 706])) else (if j<955 then (if j<954 then [707] else [708]) else (if j<956 then [709, 710] else [711, 712, 713, 714]))) else (if j<960 then (if j<958 then [715] else (if j<959 then [716, 717, 718, 719] else [720, 721, 722, 723, 724, 725, 726])) else (if j<962 then (if j<961 then [916] else [922]) else (if j<963 then [923, 924] else [925, 926])))) else (if j<971 then (if j<967 then (if j<965 then [927, 928, 929, 930] else (if j<966 then [931, 932, 933] else [934, 935, 936, 937, 938, 939])) else (if j<969 then (if j<968 then [940] else [941]) else (if j<970 then [942, 943] else [944, 945, 946, 947]))) else (if j<975 then (if j<973 then (if j<972 then [948] else [949, 950, 951, 952]) else (if j<974 then [953, 954, 955, 956, 957, 958, 959] else [960])) else (if j<977 then (if j<976 then [961, 962, 963, 964, 965, 966] else [967, 968, 969, 970, 971, 972, 973, 974, 975, 976]) else (if j<978 then [595] else [605])))))) else (if j<1008 then (if j<993 then (if j<986 then (if j<982 then (if j<980 then [606, 607] else (if j<981 then [635] else [636, 637])) else (if j<984 then (if j<983 then [638, 639, 640] else [695]) else (if j<985 then [696, 697] else [698]))) else (if j<989 then (if j<987 then [699, 700] else (if j<988 then [701, 702] else [703, 704, 705, 706])) else (if j<991 then (if j<990 then [764] else [765, 766]) else (if j<992 then [767, 768, 769] else [770, 771])))) else (if j<1000 then (if j<996 then (if j<994 then [772, 773, 774, 775] else (if j<995 then [776, 777, 778, 779, 780, 781] else [916])) else (if j<998 then (if j<997 then [917, 918] else [919, 920, 921]) else (if j<999 then [922] else [923, 924]))) else (if j<1004 then (if j<1002 then (if j<1001 then [925, 926] else [927, 928, 929, 930]) else (if j<1003 then [931, 932, 933] else [934, 935, 936, 937, 938, 939])) else (if j<1006 then (if j<1005 then [977] else [978, 979]) else (if j<1007 then [980, 981, 982] else [983, 984]))))) else (if j<1022 then (if j<1015 then (if j<1011 then (if j<1009 then [985, 986, 987, 988] else (if j<1010 then [989, 990, 991, 992, 993, 994] else [995, 996, 997])) else (if j<1013 then (if j<1012 then [998, 999, 1000, 1001, 1002, 1003] else [1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012]) else (if j<1014 then [595] else [596]))) else (if j<1018 then (if j<1016 then [605] else (if j<1017 then [606, 607] else [608])) else (if j<1020 then (if j<1019 then [609, 610] else [611, 612]) else (if j<1021 then [613, 614, 615, 616] else [635])))) else (if j<1029 then (if j<1025 then (if j<1023 then [636, 637] else (if j<1024 then [638, 639, 640] else [641])) else (if j<1027 then (if j<1026 then [642, 643] else [644, 645]) else (if j<1028 then [646, 647, 648, 649] else [650, 651, 652]))) else (if j<1033 then (if j<1031 then (if j<1030 then [653, 654, 655, 656, 657, 658] else [695]) else (if j<1032 then [698] else [699, 700])) else (if j<1035 then (if j<1034 then [701, 702] else [703, 704, 705, 706]) else (if j<1036 then [707] else [708]))))))) else (if j<1094 then (if j<1065 then (if j<1051 then (if j<1044 then (if j<1040 then (if j<1038 then [709, 710] else (if j<1039 then [711, 712, 713, 714] else [715])) else (if j<1042 then (if j<1041 then [716, 717, 718, 719] else [720, 721, 722, 723, 724, 725, 726]) else (if j<1043 then [764] else [765, 766]))) else (if j<1047 then (if j<1045 then [767, 768, 769] else (if j<1046 then [770, 771] else [772, 773, 774, 775])) else (if j<1049 then (if j<1048 then [776, 777, 778, 779, 780, 781] else [782]) else (if j<1050 then [783] else [784, 785])))) else (if j<1058 then (if j<1054 then (if j<1052 then [786, 787, 788, 789] else (if j<1053 then [790, 791, 792] else [793, 794, 795, 796, 797, 798])) else (if j<1056 then (if j<1055 then [799] else [800, 801, 802, 803]) else (if j<1057 then [804, 805, 806, 807, 808, 809, 810] else [811, 812, 813, 814, 815, 816]))) else (if j<1061 then (if j<1059 then [817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827] else (if j<1060 then [916] else [922])) else (if j<1063 then (if j<1062 then [923, 924] else [925, 926]) else (if j<1064 then [927, 928, 929, 930] else [931, 932, 933]))))) else (if j<1079 then (if j<1072 then (if j<1068 then (if j<1066 then [934, 935, 936, 937, 938, 939] else (if j<1067 then [940] else [941])) else (if j<1070 then (if j<1069 then [942, 943] else [944, 945, 946, 947]) else (if j<1071 then [948] else [949, 950, 951, 952]))) else (if j<1075 then (if j<1073 then [953, 954, 955, 956, 957, 958, 959] else (if j<1074 then [960] else [961, 962, 963, 964, 965, 966])) else (if j<1077 then (if j<1076 then [967, 968, 969, 970, 971, 972, 973, 974, 975, 976] else [977]) else (if j<1078 then [978, 979] else [980, 981, 982])))) else (if j<1086 then (if j<1082 then (if j<1080 then [983, 984] else (if j<1081 then [985, 986, 987, 988] else [989, 990, 991, 992, 993, 994])) else (if j<1084 then (if j<1083 then [995, 996, 997] else [998, 999, 1000, 1001, 1002, 1003]) else (if j<1085 then [1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012] else [1013]))) else (if j<1090 then (if j<1088 then (if j<1087 then [1014] else [1015, 1016]) else (if j<1089 then [1017, 1018, 1019, 1020] else [1021, 1022, 1023])) else (if j<1092 then (if j<1091 then [1024, 1025, 1026, 1027, 1028, 1029] else [1030]) else (if j<1093 then [1031, 1032, 1033, 1034] else [1035, 1036, 1037, 1038, 1039, 1040, 1041])))))) else (if j<1123 then (if j<1108 then (if j<1101 then (if j<1097 then (if j<1095 then [1042, 1043, 1044, 1045, 1046, 1047] else (if j<1096 then [1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058] else [1059])) else (if j<1099 then (if j<1098 then [1060, 1061, 1062, 1063, 1064, 1065] else [1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075]) else (if j<1100 then [1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084] else [1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100]))) else (if j<1104 then (if j<1102 then [595] else (if j<1103 then [596] else [599])) else (if j<1106 then (if j<1105 then [605] else [606, 607]) else (if j<1107 then [608] else [609, 610])))) else (if j<1115 then (if j<1111 then (if j<1109 then [611, 612] else (if j<1110 then [613, 614, 615, 616] else [617])) else (if j<1113 then (if j<1112 then [618, 619] else [623, 624]) else (if j<1114 then [625, 626, 627, 628] else [635]))) else (if j<1119 then (if j<1117 then (if j<1116 then [636, 637] else [638, 639, 640]) else (if j<1118 then [641] else [642, 643])) else (if j<1121 then (if j<1120 then [644, 645] else [646, 647, 648, 649]) else (if j<1122 then [650, 651, 652] else [653, 654, 655, 656, 657, 658]))))) else (if j<1137 then (if j<1130 then (if j<1126 then (if j<1124 then [659] else (if j<1125 then [660, 661] else [662, 663, 664])) else (if j<1128 then (if j<1127 then [665, 666] else [667, 668, 669, 670]) else (if j<1129 then [671, 672, 673, 674, 675, 676] else [677, 678, 679]))) else (if j<1133 then (if j<1131 then [680, 681, 682, 683, 684, 685] else (if j<1132 then [686, 687, 688, 689, 690, 691, 692, 693, 694] else [695])) else (if j<1135 then (if j<1134 then [698] else [699, 700]) else (if j<1136 then [701, 702] else [703, 704, 705, 706])))) else (if j<1144 then (if j<1140 then (if j<1138 then [707] else (if j<1139 then [708] else [709, 710])) else (if j<1142 then (if j<1141 then [711, 712, 713, 714] else [715]) else (if j<1143 then [716, 717, 718, 719] else [720, 721, 722, 723, 724, 725, 726]))) else (if j<1148 then (if j<1146 then (if j<1145 then [727] else [728]) else (if j<1147 then [730, 731] else [732, 733, 734, 735])) else (if j<1150 then (if j<1149 then [742] else [743, 744, 745, 746]) else (if j<1151 then [747, 748, 749, 750, 751, 752, 753] else [764])))))))) else (if j<1267 then (if j<1209 then (if j<1180 then (if j<1166 then (if j<1159 then (if j<1155 then (if j<1153 then [765, 766] else (if j<1154 then [767, 768, 769] else [770, 771])) else (if j<1157 then (if j<1156 then [772, 773, 774, 775] else [776, 777, 778, 779, 780, 781]) else (if j<1158 then [782] else [783]))) else (if j<1162 then (if j<1160 then [784, 785] else (if j<1161 then [786, 787, 788, 789] else [790, 791, 792])) else (if j<1164 then (if j<1163 then [793, 794, 795, 796, 797, 798] else [799]) else (if j<1165 then [800, 801, 802, 803] else [804, 805, 806, 807, 808, 809, 810])))) else (if j<1173 then (if j<1169 then (if j<1167 then [811, 812, 813, 814, 815, 816] else (if j<1168 then [817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827] else [828])) else (if j<1171 then (if j<1170 then [829] else [830]) else (if j<1172 then [831, 832] else [833, 834, 835, 836]))) else (if j<1176 then (if j<1174 then [837, 838, 839, 840, 841, 842] else (if j<1175 then [843, 844, 845] else [846, 847, 848, 849, 850, 851])) else (if j<1178 then (if j<1177 then [852, 853, 854, 855, 856, 857, 858, 859, 860] else [861]) else (if j<1179 then [862, 863, 864, 865] else [866, 867, 868, 869, 870, 871, 872]))))) else (if j<1194 then (if j<1187 then (if j<1183 then (if j<1181 then [873, 874, 875, 876, 877, 878, 879, 880, 881, 882] else (if j<1182 then [883, 884, 885, 886, 887, 888] else [889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899])) else (if j<1185 then (if j<1184 then [900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 915] else [916]) else (if j<1186 then [922] else [923, 924]))) else (if j<1190 then (if j<1188 then [925, 926] else (if j<1189 then [927, 928, 929, 930] else [940])) else (if j<1192 then (if j<1191 then [941] else [942, 943]) else (if j<1193 then [944, 945, 946, 947] else [948])))) else (if j<1201 then (if j<1197 then (if j<1195 then [949, 950, 951, 952] else (if j<1196 then [953, 954, 955, 956, 957, 958, 959] else [977])) else (if j<1199 then (if j<1198 then [978, 979] else [980, 981, 982]) else (if j<1200 then [983, 984] else [985, 986, 987, 988]))) else (if j<1205 then (if j<1203 then (if j<1202 then [989, 990, 991, 992, 993, 994] else [995, 996, 997]) else (if j<1204 then [998, 999, 1000, 1001, 1002, 1003] else [1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012])) else (if j<1207 then (if j<1206 then [1013] else [1014]) else (if j<1208 then [1015, 1016] else [1017, 1018, 1019, 1020])))))) else (if j<1238 then (if j<1223 then (if j<1216 then (if j<1212 then (if j<1210 then [1021, 1022, 1023] else (if j<1211 then [1024, 1025, 1026, 1027, 1028, 1029] else [1030])) else (if j<1214 then (if j<1213 then [1031, 1032, 1033, 1034] else [1035, 1036, 1037, 1038, 1039, 1040, 1041]) else (if j<1215 then [1042, 1043, 1044, 1045, 1046, 1047] else [1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058]))) else (if j<1219 then (if j<1217 then [1059] else (if j<1218 then [1060, 1061, 1062, 1063, 1064, 1065] else [1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075])) else (if j<1221 then (if j<1220 then [1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084] else [1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100]) else (if j<1222 then [1101] else [1102])))) else (if j<1230 then (if j<1226 then (if j<1224 then [1103] else (if j<1225 then [1104, 1105] else [1106, 1107, 1108, 1109])) else (if j<1228 then (if j<1227 then [1110, 1111, 1112, 1113] else [1114, 1115, 1116]) else (if j<1229 then [1117, 1118, 1119, 1120, 1121, 1122] else [1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131]))) else (if j<1234 then (if j<1232 then (if j<1231 then [1132] else [1133, 1134, 1135, 1136]) else (if j<1233 then [1137, 1138, 1139, 1140, 1141, 1142, 1143] else [1144, 1145, 1146, 1147, 1148, 1149, 1150])) else (if j<1236 then (if j<1235 then [1151, 1152, 1153, 1154, 1155, 1156] else [1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167]) else (if j<1237 then [1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183] else [1184]))))) else (if j<1252 then (if j<1245 then (if j<1241 then (if j<1239 then [1185, 1186, 1187, 1188] else (if j<1240 then [1189, 1190, 1191, 1192, 1193, 1194, 1195] else [1196, 1197, 1198, 1199, 1200, 1201, 1202, 1203, 1204])) else (if j<1243 then (if j<1242 then [1205, 1206, 1207, 1208, 1209, 1210, 1211, 1212, 1213, 1214, 1215, 1216, 1217, 1218, 1219, 1220] else [1221, 1222, 1223, 1224, 1225, 1226, 1227, 1228, 1229, 1230, 1231, 1232, 1233, 1234, 1235, 1236, 1237, 1238, 1239, 1240, 1241, 1242]) else (if j<1244 then [595] else [1243]))) else (if j<1248 then (if j<1246 then [1244, 1245] else (if j<1247 then [595] else [695])) else (if j<1250 then (if j<1249 then [696, 697] else [1243]) else (if j<1251 then [1244, 1245] else [1246])))) else (if j<1259 then (if j<1255 then (if j<1253 then [1247, 1248] else (if j<1254 then [1249, 1250] else [1251, 1252, 1253, 1254])) else (if j<1257 then (if j<1256 then [595] else [605]) else (if j<1258 then [695] else [696, 697]))) else (if j<1263 then (if j<1261 then (if j<1260 then [698] else [699, 700]) else (if j<1262 then [701, 702] else [703, 704, 705, 706])) else (if j<1265 then (if j<1264 then [1243] else [1246]) else (if j<1266 then [1247, 1248] else [1249, 1250]))))))) else (if j<1325 then (if j<1296 then (if j<1281 then (if j<1274 then (if j<1270 then (if j<1268 then [1251, 1252, 1253, 1254] else (if j<1269 then [1255] else [1256])) else (if j<1272 then (if j<1271 then [1257, 1258] else [1259, 1260, 1261, 1262]) else (if j<1273 then [1263] else [1264, 1265, 1266, 1267]))) else (if j<1277 then (if j<1275 then [1268, 1269, 1270, 1271, 1272, 1273, 1274] else (if j<1276 then [595] else [596])) else (if j<1279 then (if j<1278 then [605] else [608]) else (if j<1280 then [609] else [695])))) else (if j<1288 then (if j<1284 then (if j<1282 then [698] else (if j<1283 then [699, 700] else [701, 702])) else (if j<1286 then (if j<1285 then [703, 704, 705, 706] else [707]) else (if j<1287 then [708] else [709, 710]))) else (if j<1292 then (if j<1290 then (if j<1289 then [711, 712, 713, 714] else [715]) else (if j<1291 then [716, 717, 718, 719] else [720, 721, 722, 723, 724, 725, 726])) else (if j<1294 then (if j<1293 then [1243] else [1246]) else (if j<1295 then [1249] else [1255]))))) else (if j<1310 then (if j<1303 then (if j<1299 then (if j<1297 then [1256] else (if j<1298 then [1257, 1258] else [1259, 1260, 1261, 1262])) else (if j<1301 then (if j<1300 then [1263] else [1264, 1265, 1266, 1267]) else (if j<1302 then [1268, 1269, 1270, 1271, 1272, 1273, 1274] else [1275]))) else (if j<1306 then (if j<1304 then [1276] else (if j<1305 then [1277] else [1278, 1279])) else (if j<1308 then (if j<1307 then [1280] else [1281, 1282, 1283, 1284]) else (if j<1309 then [1285, 1286, 1287, 1288, 1289, 1290, 1291] else [1292])))) else (if j<1317 then (if j<1313 then (if j<1311 then [1293, 1294] else (if j<1312 then [1295, 1296, 1297, 1298, 1299, 1300, 1301] else [1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 1312])) else (if j<1315 then (if j<1314 then [595] else [596]) else (if j<1316 then [599] else [605]))) else (if j<1321 then (if j<1319 then (if j<1318 then [608] else [609]) else (if j<1320 then [617] else [618])) else (if j<1323 then (if j<1322 then [620] else [695]) else (if j<1324 then [698] else [699, 700])))))) else (if j<1354 then (if j<1339 then (if j<1332 then (if j<1328 then (if j<1326 then [701, 702] else (if j<1327 then [703, 704, 705, 706] else [707])) else (if j<1330 then (if j<1329 then [708] else [709, 710]) else (if j<1331 then [711, 712, 713, 714] else [715]))) else (if j<1335 then (if j<1333 then [716, 717, 718, 719] else (if j<1334 then [720, 721, 722, 723, 724, 725, 726] else [727])) else (if j<1337 then (if j<1336 then [728] else [729]) else (if j<1338 then [730, 731] else [732, 733, 734, 735])))) else (if j<1346 then (if j<1342 then (if j<1340 then [736, 737, 738, 739, 740, 741] else (if j<1341 then [742] else [743, 744, 745, 746])) else (if j<1344 then (if j<1343 then [747, 748, 749, 750, 751, 752, 753] else [754, 755, 756, 757, 758, 759, 760, 761, 762, 763]) else (if j<1345 then [1243] else [1246]))) else (if j<1350 then (if j<1348 then (if j<1347 then [1249] else [1255]) else (if j<1349 then [1256] else [1257, 1258])) else (if j<1352 then (if j<1351 then [1259, 1260, 1261, 1262] else [1263]) else (if j<1353 then [1264, 1265, 1266, 1267] else [1268, 1269, 1270, 1271, 1272, 1273, 1274]))))) else (if j<1368 then (if j<1361 then (if j<1357 then (if j<1355 then [1275] else (if j<1356 then [1276] else [1277])) else (if j<1359 then (if j<1358 then [1278, 1279] else [1280]) else (if j<1360 then [1281, 1282, 1283, 1284] else [1285, 1286, 1287, 1288, 1289, 1290, 1291]))) else (if j<1364 then (if j<1362 then [1292] else (if j<1363 then [1293, 1294] else [1295, 1296, 1297, 1298, 1299, 1300, 1301])) else (if j<1366 then (if j<1365 then [1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 1312] else [1313]) else (if j<1367 then [1314] else [1315])))) else (if j<1375 then (if j<1371 then (if j<1369 then [1316] else (if j<1370 then [1317, 1318] else [1319, 1320, 1321])) else (if j<1373 then (if j<1372 then [1322] else [1323, 1324, 1325, 1326]) else (if j<1374 then [1327, 1328, 1329, 1330, 1331, 1332, 1333] else [1334, 1335, 1336, 1337, 1338, 1339, 1340, 1341, 1342, 1343]))) else (if j<1379 then (if j<1377 then (if j<1376 then [1344] else [1345, 1346]) else (if j<1378 then [1347, 1348, 1349, 1350, 1351, 1352, 1353] else [1354, 1355, 1356, 1357, 1358, 1359, 1360, 1361, 1362, 1363, 1364])) else (if j<1381 then (if j<1380 then [1365, 1366, 1367, 1368, 1369, 1370, 1371, 1372, 1373, 1374, 1375, 1376, 1377, 1378, 1379] else [595]) else (if j<1382 then [605] else [635]))))))))) else (if j<1614 then (if j<1498 then (if j<1440 then (if j<1411 then (if j<1397 then (if j<1390 then (if j<1386 then (if j<1384 then [695] else (if j<1385 then [696, 697] else [698])) else (if j<1388 then (if j<1387 then [699, 700] else [701, 702]) else (if j<1389 then [703, 704, 705, 706] else [764]))) else (if j<1393 then (if j<1391 then [765, 766] else (if j<1392 then [767, 768, 769] else [770, 771])) else (if j<1395 then (if j<1394 then [772, 773, 774, 775] else [776, 777, 778, 779, 780, 781]) else (if j<1396 then [1243] else [1246])))) else (if j<1404 then (if j<1400 then (if j<1398 then [1247, 1248] else (if j<1399 then [1249, 1250] else [1251, 1252, 1253, 1254])) else (if j<1402 then (if j<1401 then [1255] else [1256]) else (if j<1403 then [1257, 1258] else [1259, 1260, 1261, 1262]))) else (if j<1407 then (if j<1405 then [1263] else (if j<1406 then [1264, 1265, 1266, 1267] else [1268, 1269, 1270, 1271, 1272, 1273, 1274])) else (if j<1409 then (if j<1408 then [1380] else [1381]) else (if j<1410 then [1382] else [1383, 1384]))))) else (if j<1425 then (if j<1418 then (if j<1414 then (if j<1412 then [1385, 1386, 1387, 1388] else (if j<1413 then [1389, 1390, 1391, 1392, 1393, 1394] else [1395])) else (if j<1416 then (if j<1415 then [1396, 1397, 1398, 1399] else [1400, 1401, 1402, 1403, 1404, 1405, 1406]) else (if j<1417 then [1407, 1408, 1409, 1410, 1411, 1412, 1413, 1414, 1415, 1416] else [595]))) else (if j<1421 then (if j<1419 then [596] else (if j<1420 then [605] else [608])) else (if j<1423 then (if j<1422 then [609] else [635]) else (if j<1424 then [641] else [642])))) else (if j<1432 then (if j<1428 then (if j<1426 then [695] else (if j<1427 then [698] else [699, 700])) else (if j<1430 then (if j<1429 then [701, 702] else [703, 704, 705, 706]) else (if j<1431 then [707] else [708]))) else (if j<1436 then (if j<1434 then (if j<1433 then [709, 710] else [711, 712, 713, 714]) else (if j<1435 then [715] else [716, 717, 718, 719])) else (if j<1438 then (if j<1437 then [720, 721, 722, 723, 724, 725, 726] else [764]) else (if j<1439 then [765, 766] else [767, 768, 769])))))) else (if j<1469 then (if j<1454 then (if j<1447 then (if j<1443 then (if j<1441 then [770, 771] else (if j<1442 then [772, 773, 774, 775] else [776, 777, 778, 779, 780, 781])) else (if j<1445 then (if j<1444 then [782] else [783]) else (if j<1446 then [784, 785] else [786, 787, 788, 789]))) else (if j<1450 then (if j<1448 then [790, 791, 792] else (if j<1449 then [793, 794, 795, 796, 797, 798] else [799])) else (if j<1452 then (if j<1451 then [800, 801, 802, 803] else [804, 805, 806, 807, 808, 809, 810]) else (if j<1453 then [811, 812, 813, 814, 815, 816] else [817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827])))) else (if j<1461 then (if j<1457 then (if j<1455 then [1243] else (if j<1456 then [1246] else [1249])) else (if j<1459 then (if j<1458 then [1255] else [1256]) else (if j<1460 then [1257, 1258] else [1259, 1260, 1261, 1262]))) else (if j<1465 then (if j<1463 then (if j<1462 then [1263] else [1264, 1265, 1266, 1267]) else (if j<1464 then [1268, 1269, 1270, 1271, 1272, 1273, 1274] else [1275])) else (if j<1467 then (if j<1466 then [1276] else [1277]) else (if j<1468 then [1278, 1279] else [1280]))))) else (if j<1483 then (if j<1476 then (if j<1472 then (if j<1470 then [1281, 1282, 1283, 1284] else (if j<1471 then [1285, 1286, 1287, 1288, 1289, 1290, 1291] else [1292])) else (if j<1474 then (if j<1473 then [1293, 1294] else [1295, 1296, 1297, 1298, 1299, 1300, 1301]) else (if j<1475 then [1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 1312] else [1380]))) else (if j<1479 then (if j<1477 then [1381] else (if j<1478 then [1382] else [1383, 1384])) else (if j<1481 then (if j<1480 then [1385, 1386, 1387, 1388] else [1389, 1390, 1391, 1392, 1393, 1394]) else (if j<1482 then [1395] else [1396, 1397, 1398, 1399])))) else (if j<1490 then (if j<1486 then (if j<1484 then [1400, 1401, 1402, 1403, 1404, 1405, 1406] else (if j<1485 then [1407, 1408, 1409, 1410, 1411, 1412, 1413, 1414, 1415, 1416] else [1417])) else (if j<1488 then (if j<1487 then [1418] else [1419]) else (if j<1489 then [1420, 1421] else [1422]))) else (if j<1494 then (if j<1492 then (if j<1491 then [1423, 1424] else [1425]) else (if j<1493 then [1426, 1427, 1428, 1429] else [1430, 1431, 1432, 1433, 1434, 1435, 1436])) else (if j<1496 then (if j<1495 then [1437, 1438, 1439, 1440, 1441, 1442] else [1443, 1444, 1445, 1446, 1447, 1448, 1449, 1450, 1451, 1452, 1453]) else (if j<1497 then [1454] else [1455, 1456]))))))) else (if j<1556 then (if j<1527 then (if j<1512 then (if j<1505 then (if j<1501 then (if j<1499 then [1457, 1458, 1459, 1460, 1461, 1462, 1463] else (if j<1500 then [1464, 1465, 1466, 1467, 1468, 1469, 1470, 1471, 1472, 1473, 1474] else [1475, 1476, 1477, 1478, 1479, 1480, 1481, 1482, 1483, 1484])) else (if j<1503 then (if j<1502 then [1485, 1486, 1487, 1488, 1489, 1490, 1491, 1492, 1493, 1494, 1495, 1496, 1497, 1498, 1499, 1500, 1501] else [595]) else (if j<1504 then [596] else [599]))) else (if j<1508 then (if j<1506 then [605] else (if j<1507 then [608] else [609])) else (if j<1510 then (if j<1509 then [617] else [618]) else (if j<1511 then [620] else [635])))) else (if j<1519 then (if j<1515 then (if j<1513 then [641] else (if j<1514 then [642] else [659])) else (if j<1517 then (if j<1516 then [660] else [662]) else (if j<1518 then [695] else [698]))) else (if j<1523 then (if j<1521 then (if j<1520 then [699, 700] else [701, 702]) else (if j<1522 then [703, 704, 705, 706] else [707])) else (if j<1525 then (if j<1524 then [708] else [709, 710]) else (if j<1526 then [711, 712, 713, 714] else [715]))))) else (if j<1541 then (if j<1534 then (if j<1530 then (if j<1528 then [716, 717, 718, 719] else (if j<1529 then [720, 721, 722, 723, 724, 725, 726] else [727])) else (if j<1532 then (if j<1531 then [728] else [729]) else (if j<1533 then [730, 731] else [732, 733, 734, 735]))) else (if j<1537 then (if j<1535 then [736, 737, 738, 739, 740, 741] else (if j<1536 then [742] else [743, 744, 745, 746])) else (if j<1539 then (if j<1538 then [747, 748, 749, 750, 751, 752, 753] else [754, 755, 756, 757, 758, 759, 760, 761, 762, 763]) else (if j<1540 then [764] else [765, 766])))) else (if j<1548 then (if j<1544 then (if j<1542 then [767, 768, 769] else (if j<1543 then [770, 771] else [772, 773, 774, 775])) else (if j<1546 then (if j<1545 then [776, 777, 778, 779, 780, 781] else [782]) else (if j<1547 then [783] else [784, 785]))) else (if j<1552 then (if j<1550 then (if j<1549 then [786, 787, 788, 789] else [790, 791, 792]) else (if j<1551 then [793, 794, 795, 796, 797, 798] else [799])) else (if j<1554 then (if j<1553 then [800, 801, 802, 803] else [804, 805, 806, 807, 808, 809, 810]) else (if j<1555 then [811, 812, 813, 814, 815, 816] else [817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827])))))) else (if j<1585 then (if j<1570 then (if j<1563 then (if j<1559 then (if j<1557 then [828] else (if j<1558 then [829] else [830])) else (if j<1561 then (if j<1560 then [831, 832] else [833, 834, 835, 836]) else (if j<1562 then [837, 838, 839, 840, 841, 842] else [843, 844, 845]))) else (if j<1566 then (if j<1564 then [846, 847, 848, 849, 850, 851] else (if j<1565 then [852, 853, 854, 855, 856, 857, 858, 859, 860] else [861])) else (if j<1568 then (if j<1567 then [862, 863, 864, 865] else [866, 867, 868, 869, 870, 871, 872]) else (if j<1569 then [873, 874, 875, 876, 877, 878, 879, 880, 881, 882] else [883, 884, 885, 886, 887, 888])))) else (if j<1577 then (if j<1573 then (if j<1571 then [889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899] else (if j<1572 then [900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 915] else [1243])) else (if j<1575 then (if j<1574 then [1246] else [1249]) else (if j<1576 then [1255] else [1256]))) else (if j<1581 then (if j<1579 then (if j<1578 then [1257, 1258] else [1259, 1260, 1261, 1262]) else (if j<1580 then [1263] else [1264, 1265, 1266, 1267])) else (if j<1583 then (if j<1582 then [1268, 1269, 1270, 1271, 1272, 1273, 1274] else [1275]) else (if j<1584 then [1276] else [1277]))))) else (if j<1599 then (if j<1592 then (if j<1588 then (if j<1586 then [1278, 1279] else (if j<1587 then [1280] else [1281, 1282, 1283, 1284])) else (if j<1590 then (if j<1589 then [1285, 1286, 1287, 1288, 1289, 1290, 1291] else [1292]) else (if j<1591 then [1293, 1294] else [1295, 1296, 1297, 1298, 1299, 1300, 1301]))) else (if j<1595 then (if j<1593 then [1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 1312] else (if j<1594 then [1313] else [1314])) else (if j<1597 then (if j<1596 then [1315] else [1316]) else (if j<1598 then [1317, 1318] else [1319, 1320, 1321])))) else (if j<1606 then (if j<1602 then (if j<1600 then [1322] else (if j<1601 then [1323, 1324, 1325, 1326] else [1327, 1328, 1329, 1330, 1331, 1332, 1333])) else (if j<1604 then (if j<1603 then [1334, 1335, 1336, 1337, 1338, 1339, 1340, 1341, 1342, 1343] else [1344]) else (if j<1605 then [1345, 1346] else [1347, 1348, 1349, 1350, 1351, 1352, 1353]))) else (if j<1610 then (if j<1608 then (if j<1607 then [1354, 1355, 1356, 1357, 1358, 1359, 1360, 1361, 1362, 1363, 1364] else [1365, 1366, 1367, 1368, 1369, 1370, 1371, 1372, 1373, 1374, 1375, 1376, 1377, 1378, 1379]) else (if j<1609 then [1380] else [1381])) else (if j<1612 then (if j<1611 then [1382] else [1383, 1384]) else (if j<1613 then [1385, 1386, 1387, 1388] else [1389, 1390, 1391, 1392, 1393, 1394])))))))) else (if j<1729 then (if j<1671 then (if j<1642 then (if j<1628 then (if j<1621 then (if j<1617 then (if j<1615 then [1395] else (if j<1616 then [1396, 1397, 1398, 1399] else [1400, 1401, 1402, 1403, 1404, 1405, 1406])) else (if j<1619 then (if j<1618 then [1407, 1408, 1409, 1410, 1411, 1412, 1413, 1414, 1415, 1416] else [1417]) else (if j<1620 then [1418] else [1419]))) else (if j<1624 then (if j<1622 then [1420, 1421] else (if j<1623 then [1422] else [1423, 1424])) else (if j<1626 then (if j<1625 then [1425] else [1426, 1427, 1428, 1429]) else (if j<1627 then [1430, 1431, 1432, 1433, 1434, 1435, 1436] else [1437, 1438, 1439, 1440, 1441, 1442])))) else (if j<1635 then (if j<1631 then (if j<1629 then [1443, 1444, 1445, 1446, 1447, 1448, 1449, 1450, 1451, 1452, 1453] else (if j<1630 then [1454] else [1455, 1456])) else (if j<1633 then (if j<1632 then [1457, 1458, 1459, 1460, 1461, 1462, 1463] else [1464, 1465, 1466, 1467, 1468, 1469, 1470, 1471, 1472, 1473, 1474]) else (if j<1634 then [1475, 1476, 1477, 1478, 1479, 1480, 1481, 1482, 1483, 1484] else [1485, 1486, 1487, 1488, 1489, 1490, 1491, 1492, 1493, 1494, 1495, 1496, 1497, 1498, 1499, 1500, 1501]))) else (if j<1638 then (if j<1636 then [1502] else (if j<1637 then [1503] else [1504])) else (if j<1640 then (if j<1639 then [1505] else [1506, 1507]) else (if j<1641 then [1508, 1509, 1510] else [1511]))))) else (if j<1656 then (if j<1649 then (if j<1645 then (if j<1643 then [1512, 1513] else (if j<1644 then [1514, 1515, 1516] else [1517])) else (if j<1647 then (if j<1646 then [1518, 1519, 1520, 1521] else [1522, 1523, 1524, 1525, 1526, 1527, 1528]) else (if j<1648 then [1529, 1530, 1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538] else [1539, 1540, 1541, 1542, 1543, 1544]))) else (if j<1652 then (if j<1650 then [1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555] else (if j<1651 then [1556, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571] else [1572])) else (if j<1654 then (if j<1653 then [1573, 1574] else [1575, 1576, 1577, 1578, 1579, 1580, 1581]) else (if j<1655 then [1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592] else [1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607])))) else (if j<1663 then (if j<1659 then (if j<1657 then [1608, 1609, 1610, 1611, 1612, 1613, 1614, 1615, 1616, 1617] else (if j<1658 then [1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1632, 1633, 1634] else [1635, 1636, 1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645, 1646, 1647, 1648, 1649, 1650, 1651, 1652, 1653, 1654, 1655, 1656, 1657, 1658])) else (if j<1661 then (if j<1660 then [595] else [695]) else (if j<1662 then [696, 697] else [916]))) else (if j<1667 then (if j<1665 then (if j<1664 then [917, 918] else [919, 920, 921]) else (if j<1666 then [1243] else [1244, 1245])) else (if j<1669 then (if j<1668 then [1246] else [1247, 1248]) else (if j<1670 then [1249, 1250] else [1251, 1252, 1253, 1254])))))) else (if j<1700 then (if j<1685 then (if j<1678 then (if j<1674 then (if j<1672 then [1659] else (if j<1673 then [1660, 1661] else [1662, 1663, 1664])) else (if j<1676 then (if j<1675 then [1665, 1666] else [1667, 1668, 1669, 1670]) else (if j<1677 then [1671, 1672, 1673, 1674, 1675, 1676] else [595]))) else (if j<1681 then (if j<1679 then [605] else (if j<1680 then [695] else [696, 697])) else (if j<1683 then (if j<1682 then [698] else [699, 700]) else (if j<1684 then [701, 702] else [703, 704, 705, 706])))) else (if j<1692 then (if j<1688 then (if j<1686 then [916] else (if j<1687 then [917, 918] else [919, 920, 921])) else (if j<1690 then (if j<1689 then [922] else [923, 924]) else (if j<1691 then [925, 926] else [927, 928, 929, 930]))) else (if j<1696 then (if j<1694 then (if j<1693 then [931, 932, 933] else [934, 935, 936, 937, 938, 939]) else (if j<1695 then [1243] else [1246])) else (if j<1698 then (if j<1697 then [1247, 1248] else [1249, 1250]) else (if j<1699 then [1251, 1252, 1253, 1254] else [1255]))))) else (if j<1714 then (if j<1707 then (if j<1703 then (if j<1701 then [1256] else (if j<1702 then [1257, 1258] else [1259, 1260, 1261, 1262])) else (if j<1705 then (if j<1704 then [1263] else [1264, 1265, 1266, 1267]) else (if j<1706 then [1268, 1269, 1270, 1271, 1272, 1273, 1274] else [1659]))) else (if j<1710 then (if j<1708 then [1660, 1661] else (if j<1709 then [1662, 1663, 1664] else [1665, 1666])) else (if j<1712 then (if j<1711 then [1667, 1668, 1669, 1670] else [1671, 1672, 1673, 1674, 1675, 1676]) else (if j<1713 then [1677] else [1678])))) else (if j<1721 then (if j<1717 then (if j<1715 then [1679, 1680] else (if j<1716 then [1681, 1682, 1683, 1684] else [1685, 1686, 1687])) else (if j<1719 then (if j<1718 then [1688, 1689, 1690, 1691, 1692, 1693] else [1694]) else (if j<1720 then [1695, 1696, 1697, 1698] else [1699, 1700, 1701, 1702, 1703, 1704, 1705]))) else (if j<1725 then (if j<1723 then (if j<1722 then [1706, 1707, 1708, 1709, 1710, 1711] else [1712, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722]) else (if j<1724 then [595] else [596])) else (if j<1727 then (if j<1726 then [605] else [608]) else (if j<1728 then [609] else [695]))))))) else (if j<1787 then (if j<1758 then (if j<1743 then (if j<1736 then (if j<1732 then (if j<1730 then [698] else (if j<1731 then [699, 700] else [701, 702])) else (if j<1734 then (if j<1733 then [703, 704, 705, 706] else [707]) else (if j<1735 then [708] else [709, 710]))) else (if j<1739 then (if j<1737 then [711, 712, 713, 714] else (if j<1738 then [715] else [716, 717, 718, 719])) else (if j<1741 then (if j<1740 then [720, 721, 722, 723, 724, 725, 726] else [916]) else (if j<1742 then [922] else [923, 924])))) else (if j<1750 then (if j<1746 then (if j<1744 then [925, 926] else (if j<1745 then [927, 928, 929, 930] else [931, 932, 933])) else (if j<1748 then (if j<1747 then [934, 935, 936, 937, 938, 939] else [940]) else (if j<1749 then [941] else [942, 943]))) else (if j<1754 then (if j<1752 then (if j<1751 then [944, 945, 946, 947] else [948]) else (if j<1753 then [949, 950, 951, 952] else [953, 954, 955, 956, 957, 958, 959])) else (if j<1756 then (if j<1755 then [960] else [961, 962, 963, 964, 965, 966]) else (if j<1757 then [967, 968, 969, 970, 971, 972, 973, 974, 975, 976] else [1243]))))) else (if j<1772 then (if j<1765 then (if j<1761 then (if j<1759 then [1246] else (if j<1760 then [1249] else [1255])) else (if j<1763 then (if j<1762 then [1256] else [1257, 1258]) else (if j<1764 then [1259, 1260, 1261, 1262] else [1263]))) else (if j<1768 then (if j<1766 then [1264, 1265, 1266, 1267] else (if j<1767 then [1268, 1269, 1270, 1271, 1272, 1273, 1274] else [1275])) else (if j<1770 then (if j<1769 then [1276] else [1277]) else (if j<1771 then [1278, 1279] else [1280])))) else (if j<1779 then (if j<1775 then (if j<1773 then [1281, 1282, 1283, 1284] else (if j<1774 then [1285, 1286, 1287, 1288, 1289, 1290, 1291] else [1292])) else (if j<1777 then (if j<1776 then [1293, 1294] else [1295, 1296, 1297, 1298, 1299, 1300, 1301]) else (if j<1778 then [1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 1312] else [1659]))) else (if j<1783 then (if j<1781 then (if j<1780 then [1665] else [1677]) else (if j<1782 then [1678] else [1679, 1680])) else (if j<1785 then (if j<1784 then [1681, 1682, 1683, 1684] else [1685, 1686, 1687]) else (if j<1786 then [1688, 1689, 1690, 1691, 1692, 1693] else [1694])))))) else (if j<1816 then (if j<1801 then (if j<1794 then (if j<1790 then (if j<1788 then [1695, 1696, 1697, 1698] else (if j<1789 then [1699, 1700, 1701, 1702, 1703, 1704, 1705] else [1706, 1707, 1708, 1709, 1710, 1711])) else (if j<1792 then (if j<1791 then [1712, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722] else [1723]) else (if j<1793 then [1724] else [1725]))) else (if j<1797 then (if j<1795 then [1726, 1727] else (if j<1796 then [1728] else [1729, 1730, 1731, 1732])) else (if j<1799 then (if j<1798 then [1733, 1734, 1735, 1736, 1737, 1738, 1739] else [1740]) else (if j<1800 then [1741, 1742, 1743, 1744, 1745, 1746] else [1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756])))) else (if j<1808 then (if j<1804 then (if j<1802 then [1757] else (if j<1803 then [1758, 1759] else [1760, 1761, 1762, 1763, 1764, 1765, 1766])) else (if j<1806 then (if j<1805 then [1767, 1768, 1769, 1770, 1771, 1772, 1773, 1774, 1775, 1776, 1777] else [1778, 1779]) else (if j<1807 then [1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790] else [1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1806, 1807]))) else (if j<1812 then (if j<1810 then (if j<1809 then [595] else [605]) else (if j<1811 then [635] else [695])) else (if j<1814 then (if j<1813 then [696, 697] else [698]) else (if j<1815 then [699, 700] else [701, 702]))))) else (if j<1830 then (if j<1823 then (if j<1819 then (if j<1817 then [703, 704, 705, 706] else (if j<1818 then [764] else [765, 766])) else (if j<1821 then (if j<1820 then [767, 768, 769] else [770, 771]) else (if j<1822 then [772, 773, 774, 775] else [776, 777, 778, 779, 780, 781]))) else (if j<1826 then (if j<1824 then [916] else (if j<1825 then [917, 918] else [919, 920, 921])) else (if j<1828 then (if j<1827 then [922] else [923, 924]) else (if j<1829 then [925, 926] else [927, 928, 929, 930])))) else (if j<1837 then (if j<1833 then (if j<1831 then [931, 932, 933] else (if j<1832 then [934, 935, 936, 937, 938, 939] else [977])) else (if j<1835 then (if j<1834 then [978, 979] else [980, 981, 982]) else (if j<1836 then [983, 984] else [985, 986, 987, 988]))) else (if j<1841 then (if j<1839 then (if j<1838 then [989, 990, 991, 992, 993, 994] else [995, 996, 997]) else (if j<1840 then [998, 999, 1000, 1001, 1002, 1003] else [1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012])) else (if j<1843 then (if j<1842 then [1243] else [1246]) else (if j<1844 then [1247, 1248] else [1249, 1250]))))))))))) else (if j<2768 then (if j<2306 then (if j<2075 then (if j<1960 then (if j<1902 then (if j<1873 then (if j<1859 then (if j<1852 then (if j<1848 then (if j<1846 then [1251, 1252, 1253, 1254] else (if j<1847 then [1255] else [1256])) else (if j<1850 then (if j<1849 then [1257, 1258] else [1259, 1260, 1261, 1262]) else (if j<1851 then [1263] else [1264, 1265, 1266, 1267]))) else (if j<1855 then (if j<1853 then [1268, 1269, 1270, 1271, 1272, 1273, 1274] else (if j<1854 then [1380] else [1381])) else (if j<1857 then (if j<1856 then [1382] else [1383, 1384]) else (if j<1858 then [1385, 1386, 1387, 1388] else [1389, 1390, 1391, 1392, 1393, 1394])))) else (if j<1866 then (if j<1862 then (if j<1860 then [1395] else (if j<1861 then [1396, 1397, 1398, 1399] else [1400, 1401, 1402, 1403, 1404, 1405, 1406])) else (if j<1864 then (if j<1863 then [1407, 1408, 1409, 1410, 1411, 1412, 1413, 1414, 1415, 1416] else [1659]) else (if j<1865 then [1660, 1661] else [1662, 1663, 1664]))) else (if j<1869 then (if j<1867 then [1665, 1666] else (if j<1868 then [1667, 1668, 1669, 1670] else [1671, 1672, 1673, 1674, 1675, 1676])) else (if j<1871 then (if j<1870 then [1677] else [1678]) else (if j<1872 then [1679, 1680] else [1681, 1682, 1683, 1684]))))) else (if j<1887 then (if j<1880 then (if j<1876 then (if j<1874 then [1685, 1686, 1687] else (if j<1875 then [1688, 1689, 1690, 1691, 1692, 1693] else [1694])) else (if j<1878 then (if j<1877 then [1695, 1696, 1697, 1698] else [1699, 1700, 1701, 1702, 1703, 1704, 1705]) else (if j<1879 then [1706, 1707, 1708, 1709, 1710, 1711] else [1712, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722]))) else (if j<1883 then (if j<1881 then [1808] else (if j<1882 then [1809] else [1810])) else (if j<1885 then (if j<1884 then [1811, 1812] else [1813, 1814, 1815, 1816]) else (if j<1886 then [1817, 1818, 1819, 1820, 1821, 1822] else [1823, 1824, 1825])))) else (if j<1894 then (if j<1890 then (if j<1888 then [1826, 1827, 1828, 1829, 1830, 1831] else (if j<1889 then [1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840] else [1841])) else (if j<1892 then (if j<1891 then [1842, 1843, 1844, 1845] else [1846, 1847, 1848, 1849, 1850, 1851, 1852]) else (if j<1893 then [1853, 1854, 1855, 1856, 1857, 1858, 1859, 1860, 1861, 1862] else [1863, 1864, 1865, 1866, 1867, 1868]))) else (if j<1898 then (if j<1896 then (if j<1895 then [1869, 1870, 1871, 1872, 1873, 1874, 1875, 1876, 1877, 1878, 1879] else [1880, 1881, 1882, 1883, 1884, 1885, 1886, 1887, 1888, 1889, 1890, 1891, 1892, 1893, 1894, 1895]) else (if j<1897 then [595] else [596])) else (if j<1900 then (if j<1899 then [605] else [608]) else (if j<1901 then [609] else [635])))))) else (if j<1931 then (if j<1916 then (if j<1909 then (if j<1905 then (if j<1903 then [641] else (if j<1904 then [642] else [695])) else (if j<1907 then (if j<1906 then [698] else [699, 700]) else (if j<1908 then [701, 702] else [703, 704, 705, 706]))) else (if j<1912 then (if j<1910 then [707] else (if j<1911 then [708] else [709, 710])) else (if j<1914 then (if j<1913 then [711, 712, 713, 714] else [715]) else (if j<1915 then [716, 717, 718, 719] else [720, 721, 722, 723, 724, 725, 726])))) else (if j<1923 then (if j<1919 then (if j<1917 then [764] else (if j<1918 then [765, 766] else [767, 768, 769])) else (if j<1921 then (if j<1920 then [770, 771] else [772, 773, 774, 775]) else (if j<1922 then [776, 777, 778, 779, 780, 781] else [782]))) else (if j<1927 then (if j<1925 then (if j<1924 then [783] else [784, 785]) else (if j<1926 then [786, 787, 788, 789] else [790, 791, 792])) else (if j<1929 then (if j<1928 then [793, 794, 795, 796, 797, 798] else [799]) else (if j<1930 then [800, 801, 802, 803] else [804, 805, 806, 807, 808, 809, 810]))))) else (if j<1945 then (if j<1938 then (if j<1934 then (if j<1932 then [811, 812, 813, 814, 815, 816] else (if j<1933 then [817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827] else [916])) else (if j<1936 then (if j<1935 then [922] else [923, 924]) else (if j<1937 then [925, 926] else [927, 928, 929, 930]))) else (if j<1941 then (if j<1939 then [931, 932, 933] else (if j<1940 then [934, 935, 936, 937, 938, 939] else [940])) else (if j<1943 then (if j<1942 then [941] else [942, 943]) else (if j<1944 then [944, 945, 946, 947] else [948])))) else (if j<1952 then (if j<1948 then (if j<1946 then [949, 950, 951, 952] else (if j<1947 then [953, 954, 955, 956, 957, 958, 959] else [960])) else (if j<1950 then (if j<1949 then [961, 962, 963, 964, 965, 966] else [967, 968, 969, 970, 971, 972, 973, 974, 975, 976]) else (if j<1951 then [977] else [978, 979]))) else (if j<1956 then (if j<1954 then (if j<1953 then [980, 981, 982] else [983, 984]) else (if j<1955 then [985, 986, 987, 988] else [989, 990, 991, 992, 993, 994])) else (if j<1958 then (if j<1957 then [995, 996, 997] else [998, 999, 1000, 1001, 1002, 1003]) else (if j<1959 then [1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012] else [1013]))))))) else (if j<2017 then (if j<1988 then (if j<1974 then (if j<1967 then (if j<1963 then (if j<1961 then [1014] else (if j<1962 then [1015, 1016] else [1017, 1018, 1019, 1020])) else (if j<1965 then (if j<1964 then [1021, 1022, 1023] else [1024, 1025, 1026, 1027, 1028, 1029]) else (if j<1966 then [1030] else [1031, 1032, 1033, 1034]))) else (if j<1970 then (if j<1968 then [1035, 1036, 1037, 1038, 1039, 1040, 1041] else (if j<1969 then [1042, 1043, 1044, 1045, 1046, 1047] else [1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058])) else (if j<1972 then (if j<1971 then [1059] else [1060, 1061, 1062, 1063, 1064, 1065]) else (if j<1973 then [1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075] else [1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084])))) else (if j<1981 then (if j<1977 then (if j<1975 then [1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100] else (if j<1976 then [1243] else [1246])) else (if j<1979 then (if j<1978 then [1249] else [1255]) else (if j<1980 then [1256] else [1257, 1258]))) else (if j<1984 then (if j<1982 then [1259, 1260, 1261, 1262] else (if j<1983 then [1263] else [1264, 1265, 1266, 1267])) else (if j<1986 then (if j<1985 then [1268, 1269, 1270, 1271, 1272, 1273, 1274] else [1275]) else (if j<1987 then [1276] else [1277]))))) else (if j<2002 then (if j<1995 then (if j<1991 then (if j<1989 then [1278, 1279] else (if j<1990 then [1280] else [1281, 1282, 1283, 1284])) else (if j<1993 then (if j<1992 then [1285, 1286, 1287, 1288, 1289, 1290, 1291] else [1292]) else (if j<1994 then [1293, 1294] else [1295, 1296, 1297, 1298, 1299, 1300, 1301]))) else (if j<1998 then (if j<1996 then [1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 1312] else (if j<1997 then [1380] else [1381])) else (if j<2000 then (if j<1999 then [1382] else [1383, 1384]) else (if j<2001 then [1385, 1386, 1387, 1388] else [1389, 1390, 1391, 1392, 1393, 1394])))) else (if j<2009 then (if j<2005 then (if j<2003 then [1395] else (if j<2004 then [1396, 1397, 1398, 1399] else [1400, 1401, 1402, 1403, 1404, 1405, 1406])) else (if j<2007 then (if j<2006 then [1407, 1408, 1409, 1410, 1411, 1412, 1413, 1414, 1415, 1416] else [1417]) else (if j<2008 then [1418] else [1419]))) else (if j<2013 then (if j<2011 then (if j<2010 then [1420, 1421] else [1422]) else (if j<2012 then [1423, 1424] else [1425])) else (if j<2015 then (if j<2014 then [1426, 1427, 1428, 1429] else [1430, 1431, 1432, 1433, 1434, 1435, 1436]) else (if j<2016 then [1437, 1438, 1439, 1440, 1441, 1442] else [1443, 1444, 1445, 1446, 1447, 1448, 1449, 1450, 1451, 1452, 1453])))))) else (if j<2046 then (if j<2031 then (if j<2024 then (if j<2020 then (if j<2018 then [1454] else (if j<2019 then [1455, 1456] else [1457, 1458, 1459, 1460, 1461, 1462, 1463])) else (if j<2022 then (if j<2021 then [1464, 1465, 1466, 1467, 1468, 1469, 1470, 1471, 1472, 1473, 1474] else [1475, 1476, 1477, 1478, 1479, 1480, 1481, 1482, 1483, 1484]) else (if j<2023 then [1485, 1486, 1487, 1488, 1489, 1490, 1491, 1492, 1493, 1494, 1495, 1496, 1497, 1498, 1499, 1500, 1501] else [1659]))) else (if j<2027 then (if j<2025 then [1665] else (if j<2026 then [1677] else [1678])) else (if j<2029 then (if j<2028 then [1679, 1680] else [1681, 1682, 1683, 1684]) else (if j<2030 then [1685, 1686, 1687] else [1688, 1689, 1690, 1691, 1692, 1693])))) else (if j<2038 then (if j<2034 then (if j<2032 then [1694] else (if j<2033 then [1695, 1696, 1697, 1698] else [1699, 1700, 1701, 1702, 1703, 1704, 1705])) else (if j<2036 then (if j<2035 then [1706, 1707, 1708, 1709, 1710, 1711] else [1712, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722]) else (if j<2037 then [1723] else [1724]))) else (if j<2042 then (if j<2040 then (if j<2039 then [1725] else [1726, 1727]) else (if j<2041 then [1728] else [1729, 1730, 1731, 1732])) else (if j<2044 then (if j<2043 then [1733, 1734, 1735, 1736, 1737, 1738, 1739] else [1740]) else (if j<2045 then [1741, 1742, 1743, 1744, 1745, 1746] else [1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756]))))) else (if j<2060 then (if j<2053 then (if j<2049 then (if j<2047 then [1757] else (if j<2048 then [1758, 1759] else [1760, 1761, 1762, 1763, 1764, 1765, 1766])) else (if j<2051 then (if j<2050 then [1767, 1768, 1769, 1770, 1771, 1772, 1773, 1774, 1775, 1776, 1777] else [1778, 1779]) else (if j<2052 then [1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790] else [1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1806, 1807]))) else (if j<2056 then (if j<2054 then [1808] else (if j<2055 then [1809] else [1810])) else (if j<2058 then (if j<2057 then [1811, 1812] else [1813, 1814, 1815, 1816]) else (if j<2059 then [1817, 1818, 1819, 1820, 1821, 1822] else [1823, 1824, 1825])))) else (if j<2067 then (if j<2063 then (if j<2061 then [1826, 1827, 1828, 1829, 1830, 1831] else (if j<2062 then [1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840] else [1841])) else (if j<2065 then (if j<2064 then [1842, 1843, 1844, 1845] else [1846, 1847, 1848, 1849, 1850, 1851, 1852]) else (if j<2066 then [1853, 1854, 1855, 1856, 1857, 1858, 1859, 1860, 1861, 1862] else [1863, 1864, 1865, 1866, 1867, 1868]))) else (if j<2071 then (if j<2069 then (if j<2068 then [1869, 1870, 1871, 1872, 1873, 1874, 1875, 1876, 1877, 1878, 1879] else [1880, 1881, 1882, 1883, 1884, 1885, 1886, 1887, 1888, 1889, 1890, 1891, 1892, 1893, 1894, 1895]) else (if j<2070 then [1896] else [1897])) else (if j<2073 then (if j<2072 then [1898] else [1899, 1900]) else (if j<2074 then [1901] else [1902, 1903])))))))) else (if j<2190 then (if j<2132 then (if j<2103 then (if j<2089 then (if j<2082 then (if j<2078 then (if j<2076 then [1904] else (if j<2077 then [1905, 1906, 1907, 1908] else [1909, 1910, 1911, 1912, 1913, 1914, 1915])) else (if j<2080 then (if j<2079 then [1916, 1917, 1918, 1919, 1920, 1921] else [1922, 1923, 1924, 1925, 1926, 1927, 1928, 1929, 1930, 1931, 1932]) else (if j<2081 then [1933] else [1934, 1935, 1936, 1937, 1938, 1939]))) else (if j<2085 then (if j<2083 then [1940, 1941, 1942, 1943, 1944, 1945, 1946, 1947, 1948, 1949] else (if j<2084 then [1950, 1951, 1952, 1953, 1954, 1955, 1956, 1957, 1958] else [1959, 1960, 1961, 1962, 1963, 1964, 1965, 1966, 1967, 1968, 1969, 1970, 1971, 1972, 1973, 1974])) else (if j<2087 then (if j<2086 then [1975] else [1976, 1977]) else (if j<2088 then [1978, 1979, 1980, 1981, 1982, 1983, 1984] else [1985, 1986, 1987, 1988, 1989, 1990, 1991, 1992, 1993, 1994, 1995])))) else (if j<2096 then (if j<2092 then (if j<2090 then [1996, 1997, 1998, 1999, 2000, 2001, 2002, 2003, 2004, 2005] else (if j<2091 then [2006, 2007, 2008, 2009, 2010, 2011, 2012, 2013, 2014, 2015, 2016, 2017, 2018, 2019, 2020, 2021, 2022] else [2023, 2024])) else (if j<2094 then (if j<2093 then [2025, 2026, 2027, 2028, 2029, 2030, 2031, 2032, 2033, 2034, 2035] else [2036, 2037, 2038, 2039, 2040, 2041, 2042, 2043, 2044, 2045, 2046, 2047, 2048, 2049, 2050, 2051, 2052]) else (if j<2095 then [2053, 2054, 2055, 2056, 2057, 2058, 2059, 2060, 2061, 2062, 2063, 2064, 2065, 2066, 2067, 2068] else [2069, 2070, 2071, 2072, 2073, 2074, 2075, 2076, 2077, 2078, 2079, 2080, 2081, 2082, 2083, 2084, 2085, 2086, 2087, 2088, 2089, 2090, 2091, 2092, 2093, 2094, 2095]))) else (if j<2099 then (if j<2097 then [595] else (if j<2098 then [596] else [599])) else (if j<2101 then (if j<2100 then [605] else [608]) else (if j<2102 then [609] else [617]))))) else (if j<2117 then (if j<2110 then (if j<2106 then (if j<2104 then [618] else (if j<2105 then [635] else [641])) else (if j<2108 then (if j<2107 then [642] else [659]) else (if j<2109 then [660] else [662]))) else (if j<2113 then (if j<2111 then [695] else (if j<2112 then [698] else [699, 700])) else (if j<2115 then (if j<2114 then [701, 702] else [703, 704, 705, 706]) else (if j<2116 then [707] else [708])))) else (if j<2124 then (if j<2120 then (if j<2118 then [709, 710] else (if j<2119 then [711, 712, 713, 714] else [715])) else (if j<2122 then (if j<2121 then [716, 717, 718, 719] else [720, 721, 722, 723, 724, 725, 726]) else (if j<2123 then [727] else [728]))) else (if j<2128 then (if j<2126 then (if j<2125 then [730, 731] else [732, 733, 734, 735]) else (if j<2127 then [742] else [743, 744, 745, 746])) else (if j<2130 then (if j<2129 then [747, 748, 749, 750, 751, 752, 753] else [764]) else (if j<2131 then [765, 766] else [767, 768, 769])))))) else (if j<2161 then (if j<2146 then (if j<2139 then (if j<2135 then (if j<2133 then [770, 771] else (if j<2134 then [772, 773, 774, 775] else [776, 777, 778, 779, 780, 781])) else (if j<2137 then (if j<2136 then [782] else [783]) else (if j<2138 then [784, 785] else [786, 787, 788, 789]))) else (if j<2142 then (if j<2140 then [790, 791, 792] else (if j<2141 then [793, 794, 795, 796, 797, 798] else [799])) else (if j<2144 then (if j<2143 then [800, 801, 802, 803] else [804, 805, 806, 807, 808, 809, 810]) else (if j<2145 then [811, 812, 813, 814, 815, 816] else [817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827])))) else (if j<2153 then (if j<2149 then (if j<2147 then [828] else (if j<2148 then [829] else [830])) else (if j<2151 then (if j<2150 then [831, 832] else [833, 834, 835, 836]) else (if j<2152 then [837, 838, 839, 840, 841, 842] else [843, 844, 845]))) else (if j<2157 then (if j<2155 then (if j<2154 then [846, 847, 848, 849, 850, 851] else [852, 853, 854, 855, 856, 857, 858, 859, 860]) else (if j<2156 then [861] else [862, 863, 864, 865])) else (if j<2159 then (if j<2158 then [866, 867, 868, 869, 870, 871, 872] else [873, 874, 875, 876, 877, 878, 879, 880, 881, 882]) else (if j<2160 then [883, 884, 885, 886, 887, 888] else [889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899]))))) else (if j<2175 then (if j<2168 then (if j<2164 then (if j<2162 then [900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 915] else (if j<2163 then [916] else [922])) else (if j<2166 then (if j<2165 then [923, 924] else [925, 926]) else (if j<2167 then [927, 928, 929, 930] else [940]))) else (if j<2171 then (if j<2169 then [941] else (if j<2170 then [942, 943] else [944, 945, 946, 947])) else (if j<2173 then (if j<2172 then [948] else [949, 950, 951, 952]) else (if j<2174 then [953, 954, 955, 956, 957, 958, 959] else [977])))) else (if j<2182 then (if j<2178 then (if j<2176 then [978, 979] else (if j<2177 then [980, 981, 982] else [983, 984])) else (if j<2180 then (if j<2179 then [985, 986, 987, 988] else [989, 990, 991, 992, 993, 994]) else (if j<2181 then [995, 996, 997] else [998, 999, 1000, 1001, 1002, 1003]))) else (if j<2186 then (if j<2184 then (if j<2183 then [1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012] else [1013]) else (if j<2185 then [1014] else [1015, 1016])) else (if j<2188 then (if j<2187 then [1017, 1018, 1019, 1020] else [1021, 1022, 1023]) else (if j<2189 then [1024, 1025, 1026, 1027, 1028, 1029] else [1030]))))))) else (if j<2248 then (if j<2219 then (if j<2204 then (if j<2197 then (if j<2193 then (if j<2191 then [1031, 1032, 1033, 1034] else (if j<2192 then [1035, 1036, 1037, 1038, 1039, 1040, 1041] else [1042, 1043, 1044, 1045, 1046, 1047])) else (if j<2195 then (if j<2194 then [1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058] else [1059]) else (if j<2196 then [1060, 1061, 1062, 1063, 1064, 1065] else [1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075]))) else (if j<2200 then (if j<2198 then [1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084] else (if j<2199 then [1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100] else [1101])) else (if j<2202 then (if j<2201 then [1102] else [1103]) else (if j<2203 then [1104, 1105] else [1106, 1107, 1108, 1109])))) else (if j<2211 then (if j<2207 then (if j<2205 then [1110, 1111, 1112, 1113] else (if j<2206 then [1114, 1115, 1116] else [1117, 1118, 1119, 1120, 1121, 1122])) else (if j<2209 then (if j<2208 then [1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131] else [1132]) else (if j<2210 then [1133, 1134, 1135, 1136] else [1137, 1138, 1139, 1140, 1141, 1142, 1143]))) else (if j<2215 then (if j<2213 then (if j<2212 then [1144, 1145, 1146, 1147, 1148, 1149, 1150] else [1151, 1152, 1153, 1154, 1155, 1156]) else (if j<2214 then [1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167] else [1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183])) else (if j<2217 then (if j<2216 then [1184] else [1185, 1186, 1187, 1188]) else (if j<2218 then [1189, 1190, 1191, 1192, 1193, 1194, 1195] else [1196, 1197, 1198, 1199, 1200, 1201, 1202, 1203, 1204]))))) else (if j<2233 then (if j<2226 then (if j<2222 then (if j<2220 then [1205, 1206, 1207, 1208, 1209, 1210, 1211, 1212, 1213, 1214, 1215, 1216, 1217, 1218, 1219, 1220] else (if j<2221 then [1221, 1222, 1223, 1224, 1225, 1226, 1227, 1228, 1229, 1230, 1231, 1232, 1233, 1234, 1235, 1236, 1237, 1238, 1239, 1240, 1241, 1242] else [1243])) else (if j<2224 then (if j<2223 then [1246] else [1249]) else (if j<2225 then [1255] else [1256]))) else (if j<2229 then (if j<2227 then [1257, 1258] else (if j<2228 then [1259, 1260, 1261, 1262] else [1263])) else (if j<2231 then (if j<2230 then [1264, 1265, 1266, 1267] else [1268, 1269, 1270, 1271, 1272, 1273, 1274]) else (if j<2232 then [1275] else [1276])))) else (if j<2240 then (if j<2236 then (if j<2234 then [1277] else (if j<2235 then [1278, 1279] else [1280])) else (if j<2238 then (if j<2237 then [1281, 1282, 1283, 1284] else [1285, 1286, 1287, 1288, 1289, 1290, 1291]) else (if j<2239 then [1292] else [1293, 1294]))) else (if j<2244 then (if j<2242 then (if j<2241 then [1295, 1296, 1297, 1298, 1299, 1300, 1301] else [1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 1312]) else (if j<2243 then [1313] else [1314])) else (if j<2246 then (if j<2245 then [1316] else [1317, 1318]) else (if j<2247 then [1322] else [1323, 1324, 1325, 1326])))))) else (if j<2277 then (if j<2262 then (if j<2255 then (if j<2251 then (if j<2249 then [1327, 1328, 1329, 1330, 1331, 1332, 1333] else (if j<2250 then [1344] else [1345, 1346])) else (if j<2253 then (if j<2252 then [1347, 1348, 1349, 1350, 1351, 1352, 1353] else [1354, 1355, 1356, 1357, 1358, 1359, 1360, 1361, 1362, 1363, 1364]) else (if j<2254 then [1380] else [1381]))) else (if j<2258 then (if j<2256 then [1382] else (if j<2257 then [1383, 1384] else [1385, 1386, 1387, 1388])) else (if j<2260 then (if j<2259 then [1389, 1390, 1391, 1392, 1393, 1394] else [1395]) else (if j<2261 then [1396, 1397, 1398, 1399] else [1400, 1401, 1402, 1403, 1404, 1405, 1406])))) else (if j<2269 then (if j<2265 then (if j<2263 then [1407, 1408, 1409, 1410, 1411, 1412, 1413, 1414, 1415, 1416] else (if j<2264 then [1417] else [1418])) else (if j<2267 then (if j<2266 then [1419] else [1420, 1421]) else (if j<2268 then [1422] else [1423, 1424]))) else (if j<2273 then (if j<2271 then (if j<2270 then [1425] else [1426, 1427, 1428, 1429]) else (if j<2272 then [1430, 1431, 1432, 1433, 1434, 1435, 1436] else [1437, 1438, 1439, 1440, 1441, 1442])) else (if j<2275 then (if j<2274 then [1443, 1444, 1445, 1446, 1447, 1448, 1449, 1450, 1451, 1452, 1453] else [1454]) else (if j<2276 then [1455, 1456] else [1457, 1458, 1459, 1460, 1461, 1462, 1463]))))) else (if j<2291 then (if j<2284 then (if j<2280 then (if j<2278 then [1464, 1465, 1466, 1467, 1468, 1469, 1470, 1471, 1472, 1473, 1474] else (if j<2279 then [1475, 1476, 1477, 1478, 1479, 1480, 1481, 1482, 1483, 1484] else [1485, 1486, 1487, 1488, 1489, 1490, 1491, 1492, 1493, 1494, 1495, 1496, 1497, 1498, 1499, 1500, 1501])) else (if j<2282 then (if j<2281 then [1502] else [1503]) else (if j<2283 then [1504] else [1505]))) else (if j<2287 then (if j<2285 then [1506, 1507] else (if j<2286 then [1508, 1509, 1510] else [1511])) else (if j<2289 then (if j<2288 then [1512, 1513] else [1514, 1515, 1516]) else (if j<2290 then [1517] else [1518, 1519, 1520, 1521])))) else (if j<2298 then (if j<2294 then (if j<2292 then [1522, 1523, 1524, 1525, 1526, 1527, 1528] else (if j<2293 then [1529, 1530, 1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538] else [1539, 1540, 1541, 1542, 1543, 1544])) else (if j<2296 then (if j<2295 then [1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555] else [1556, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571]) else (if j<2297 then [1572] else [1573, 1574]))) else (if j<2302 then (if j<2300 then (if j<2299 then [1575, 1576, 1577, 1578, 1579, 1580, 1581] else [1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592]) else (if j<2301 then [1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607] else [1608, 1609, 1610, 1611, 1612, 1613, 1614, 1615, 1616, 1617])) else (if j<2304 then (if j<2303 then [1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1632, 1633, 1634] else [1635, 1636, 1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645, 1646, 1647, 1648, 1649, 1650, 1651, 1652, 1653, 1654, 1655, 1656, 1657, 1658]) else (if j<2305 then [1659] else [1665]))))))))) else (if j<2537 then (if j<2421 then (if j<2363 then (if j<2334 then (if j<2320 then (if j<2313 then (if j<2309 then (if j<2307 then [1677] else (if j<2308 then [1678] else [1679, 1680])) else (if j<2311 then (if j<2310 then [1681, 1682, 1683, 1684] else [1694]) else (if j<2312 then [1695, 1696, 1697, 1698] else [1699, 1700, 1701, 1702, 1703, 1704, 1705]))) else (if j<2316 then (if j<2314 then [1723] else (if j<2315 then [1724] else [1725])) else (if j<2318 then (if j<2317 then [1726, 1727] else [1728]) else (if j<2319 then [1729, 1730, 1731, 1732] else [1733, 1734, 1735, 1736, 1737, 1738, 1739])))) else (if j<2327 then (if j<2323 then (if j<2321 then [1757] else (if j<2322 then [1758, 1759] else [1760, 1761, 1762, 1763, 1764, 1765, 1766])) else (if j<2325 then (if j<2324 then [1767, 1768, 1769, 1770, 1771, 1772, 1773, 1774, 1775, 1776, 1777] else [1808]) else (if j<2326 then [1809] else [1810]))) else (if j<2330 then (if j<2328 then [1811, 1812] else (if j<2329 then [1813, 1814, 1815, 1816] else [1817, 1818, 1819, 1820, 1821, 1822])) else (if j<2332 then (if j<2331 then [1823, 1824, 1825] else [1826, 1827, 1828, 1829, 1830, 1831]) else (if j<2333 then [1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840] else [1841]))))) else (if j<2348 then (if j<2341 then (if j<2337 then (if j<2335 then [1842, 1843, 1844, 1845] else (if j<2336 then [1846, 1847, 1848, 1849, 1850, 1851, 1852] else [1853, 1854, 1855, 1856, 1857, 1858, 1859, 1860, 1861, 1862])) else (if j<2339 then (if j<2338 then [1863, 1864, 1865, 1866, 1867, 1868] else [1869, 1870, 1871, 1872, 1873, 1874, 1875, 1876, 1877, 1878, 1879]) else (if j<2340 then [1880, 1881, 1882, 1883, 1884, 1885, 1886, 1887, 1888, 1889, 1890, 1891, 1892, 1893, 1894, 1895] else [1896]))) else (if j<2344 then (if j<2342 then [1897] else (if j<2343 then [1898] else [1899, 1900])) else (if j<2346 then (if j<2345 then [1901] else [1902, 1903]) else (if j<2347 then [1904] else [1905, 1906, 1907, 1908])))) else (if j<2355 then (if j<2351 then (if j<2349 then [1909, 1910, 1911, 1912, 1913, 1914, 1915] else (if j<2350 then [1916, 1917, 1918, 1919, 1920, 1921] else [1922, 1923, 1924, 1925, 1926, 1927, 1928, 1929, 1930, 1931, 1932])) else (if j<2353 then (if j<2352 then [1933] else [1934, 1935, 1936, 1937, 1938, 1939]) else (if j<2354 then [1940, 1941, 1942, 1943, 1944, 1945, 1946, 1947, 1948, 1949] else [1950, 1951, 1952, 1953, 1954, 1955, 1956, 1957, 1958]))) else (if j<2359 then (if j<2357 then (if j<2356 then [1959, 1960, 1961, 1962, 1963, 1964, 1965, 1966, 1967, 1968, 1969, 1970, 1971, 1972, 1973, 1974] else [1975]) else (if j<2358 then [1976, 1977] else [1978, 1979, 1980, 1981, 1982, 1983, 1984])) else (if j<2361 then (if j<2360 then [1985, 1986, 1987, 1988, 1989, 1990, 1991, 1992, 1993, 1994, 1995] else [1996, 1997, 1998, 1999, 2000, 2001, 2002, 2003, 2004, 2005]) else (if j<2362 then [2006, 2007, 2008, 2009, 2010, 2011, 2012, 2013, 2014, 2015, 2016, 2017, 2018, 2019, 2020, 2021, 2022] else [2023, 2024])))))) else (if j<2392 then (if j<2377 then (if j<2370 then (if j<2366 then (if j<2364 then [2025, 2026, 2027, 2028, 2029, 2030, 2031, 2032, 2033, 2034, 2035] else (if j<2365 then [2036, 2037, 2038, 2039, 2040, 2041, 2042, 2043, 2044, 2045, 2046, 2047, 2048, 2049, 2050, 2051, 2052] else [2053, 2054, 2055, 2056, 2057, 2058, 2059, 2060, 2061, 2062, 2063, 2064, 2065, 2066, 2067, 2068])) else (if j<2368 then (if j<2367 then [2069, 2070, 2071, 2072, 2073, 2074, 2075, 2076, 2077, 2078, 2079, 2080, 2081, 2082, 2083, 2084, 2085, 2086, 2087, 2088, 2089, 2090, 2091, 2092, 2093, 2094, 2095] else [2096]) else (if j<2369 then [2097] else [2098]))) else (if j<2373 then (if j<2371 then [2099] else (if j<2372 then [2100, 2101] else [2102, 2103])) else (if j<2375 then (if j<2374 then [2104] else [2105, 2106]) else (if j<2376 then [2107, 2108, 2109] else [2110])))) else (if j<2384 then (if j<2380 then (if j<2378 then [2111, 2112, 2113, 2114] else (if j<2379 then [2115, 2116, 2117, 2118, 2119, 2120, 2121] else [2122, 2123, 2124, 2125, 2126, 2127, 2128])) else (if j<2382 then (if j<2381 then [2129, 2130, 2131, 2132, 2133, 2134] else [2135, 2136, 2137, 2138, 2139, 2140, 2141, 2142, 2143, 2144, 2145]) else (if j<2383 then [2146, 2147, 2148, 2149, 2150, 2151, 2152, 2153, 2154, 2155, 2156, 2157, 2158, 2159, 2160, 2161] else [2162]))) else (if j<2388 then (if j<2386 then (if j<2385 then [2163, 2164, 2165, 2166] else [2167, 2168, 2169, 2170, 2171, 2172, 2173]) else (if j<2387 then [2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182] else [2183, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198])) else (if j<2390 then (if j<2389 then [2199, 2200, 2201, 2202, 2203, 2204, 2205, 2206, 2207, 2208, 2209, 2210, 2211, 2212, 2213, 2214, 2215, 2216, 2217, 2218, 2219, 2220] else [2221]) else (if j<2391 then [2222, 2223] else [2224, 2225, 2226, 2227, 2228, 2229, 2230]))))) else (if j<2406 then (if j<2399 then (if j<2395 then (if j<2393 then [2231, 2232, 2233, 2234, 2235, 2236, 2237, 2238, 2239, 2240, 2241] else (if j<2394 then [2242, 2243, 2244, 2245, 2246, 2247, 2248, 2249, 2250, 2251, 2252] else [2253, 2254, 2255, 2256, 2257, 2258, 2259, 2260, 2261, 2262])) else (if j<2397 then (if j<2396 then [2263, 2264, 2265, 2266, 2267, 2268, 2269, 2270, 2271, 2272, 2273, 2274, 2275, 2276, 2277, 2278, 2279] else [2280, 2281, 2282, 2283, 2284, 2285, 2286, 2287, 2288, 2289, 2290, 2291, 2292, 2293, 2294, 2295, 2296, 2297, 2298, 2299, 2300, 2301, 2302, 2303]) else (if j<2398 then [2304, 2305] else [2306, 2307, 2308, 2309, 2310, 2311, 2312]))) else (if j<2402 then (if j<2400 then [2313, 2314, 2315, 2316, 2317, 2318, 2319, 2320, 2321, 2322, 2323] else (if j<2401 then [2324, 2325, 2326, 2327, 2328, 2329, 2330, 2331, 2332, 2333, 2334, 2335, 2336, 2337, 2338, 2339] else [2340, 2341, 2342, 2343, 2344, 2345, 2346, 2347, 2348, 2349, 2350, 2351, 2352, 2353, 2354, 2355, 2356, 2357, 2358, 2359, 2360, 2361, 2362, 2363, 2364, 2365, 2366])) else (if j<2404 then (if j<2403 then [2367, 2368, 2369, 2370, 2371, 2372, 2373, 2374, 2375, 2376, 2377, 2378, 2379, 2380, 2381, 2382, 2383, 2384, 2385, 2386, 2387, 2388, 2389, 2390, 2391, 2392, 2393, 2394, 2395, 2396, 2397, 2398, 2399, 2400, 2401, 2402] else [595]) else (if j<2405 then [1243] else [1244, 1245])))) else (if j<2413 then (if j<2409 then (if j<2407 then [2403] else (if j<2408 then [2404, 2405] else [2406, 2407, 2408])) else (if j<2411 then (if j<2410 then [595] else [695]) else (if j<2412 then [696, 697] else [1243]))) else (if j<2417 then (if j<2415 then (if j<2414 then [1244, 1245] else [1246]) else (if j<2416 then [1247, 1248] else [1249, 1250])) else (if j<2419 then (if j<2418 then [1251, 1252, 1253, 1254] else [2403]) else (if j<2420 then [2404, 2405] else [2406, 2407, 2408]))))))) else (if j<2479 then (if j<2450 then (if j<2435 then (if j<2428 then (if j<2424 then (if j<2422 then [2409] else (if j<2423 then [2410, 2411] else [2412, 2413])) else (if j<2426 then (if j<2425 then [2414, 2415, 2416, 2417] else [2418, 2419, 2420]) else (if j<2427 then [2421, 2422, 2423, 2424, 2425, 2426] else [595]))) else (if j<2431 then (if j<2429 then [605] else (if j<2430 then [695] else [696, 697])) else (if j<2433 then (if j<2432 then [698] else [699, 700]) else (if j<2434 then [701, 702] else [703, 704, 705, 706])))) else (if j<2442 then (if j<2438 then (if j<2436 then [1243] else (if j<2437 then [1246] else [1247, 1248])) else (if j<2440 then (if j<2439 then [1249, 1250] else [1251, 1252, 1253, 1254]) else (if j<2441 then [1255] else [1256]))) else (if j<2446 then (if j<2444 then (if j<2443 then [1257, 1258] else [1259, 1260, 1261, 1262]) else (if j<2445 then [1263] else [1264, 1265, 1266, 1267])) else (if j<2448 then (if j<2447 then [1268, 1269, 1270, 1271, 1272, 1273, 1274] else [2403]) else (if j<2449 then [2409] else [2410, 2411]))))) else (if j<2464 then (if j<2457 then (if j<2453 then (if j<2451 then [2412, 2413] else (if j<2452 then [2414, 2415, 2416, 2417] else [2418, 2419, 2420])) else (if j<2455 then (if j<2454 then [2421, 2422, 2423, 2424, 2425, 2426] else [2427]) else (if j<2456 then [2428] else [2429, 2430]))) else (if j<2460 then (if j<2458 then [2431, 2432, 2433, 2434] else (if j<2459 then [2435] else [2436, 2437, 2438, 2439])) else (if j<2462 then (if j<2461 then [2440, 2441, 2442, 2443, 2444, 2445, 2446] else [2447]) else (if j<2463 then [2448, 2449, 2450, 2451, 2452, 2453] else [2454, 2455, 2456, 2457, 2458, 2459, 2460, 2461, 2462, 2463])))) else (if j<2471 then (if j<2467 then (if j<2465 then [595] else (if j<2466 then [596] else [605])) else (if j<2469 then (if j<2468 then [608] else [609]) else (if j<2470 then [695] else [698]))) else (if j<2475 then (if j<2473 then (if j<2472 then [699, 700] else [701, 702]) else (if j<2474 then [703, 704, 705, 706] else [707])) else (if j<2477 then (if j<2476 then [708] else [709, 710]) else (if j<2478 then [711, 712, 713, 714] else [715])))))) else (if j<2508 then (if j<2493 then (if j<2486 then (if j<2482 then (if j<2480 then [716, 717, 718, 719] else (if j<2481 then [720, 721, 722, 723, 724, 725, 726] else [1243])) else (if j<2484 then (if j<2483 then [1246] else [1249]) else (if j<2485 then [1255] else [1256]))) else (if j<2489 then (if j<2487 then [1257, 1258] else (if j<2488 then [1259, 1260, 1261, 1262] else [1263])) else (if j<2491 then (if j<2490 then [1264, 1265, 1266, 1267] else [1268, 1269, 1270, 1271, 1272, 1273, 1274]) else (if j<2492 then [1275] else [1276])))) else (if j<2500 then (if j<2496 then (if j<2494 then [1277] else (if j<2495 then [1278, 1279] else [1280])) else (if j<2498 then (if j<2497 then [1281, 1282, 1283, 1284] else [1285, 1286, 1287, 1288, 1289, 1290, 1291]) else (if j<2499 then [1292] else [1293, 1294]))) else (if j<2504 then (if j<2502 then (if j<2501 then [1295, 1296, 1297, 1298, 1299, 1300, 1301] else [1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 1312]) else (if j<2503 then [2403] else [2409])) else (if j<2506 then (if j<2505 then [2412] else [2418]) else (if j<2507 then [2427] else [2428]))))) else (if j<2522 then (if j<2515 then (if j<2511 then (if j<2509 then [2429, 2430] else (if j<2510 then [2431, 2432, 2433, 2434] else [2435])) else (if j<2513 then (if j<2512 then [2436, 2437, 2438, 2439] else [2440, 2441, 2442, 2443, 2444, 2445, 2446]) else (if j<2514 then [2447] else [2448, 2449, 2450, 2451, 2452, 2453]))) else (if j<2518 then (if j<2516 then [2454, 2455, 2456, 2457, 2458, 2459, 2460, 2461, 2462, 2463] else (if j<2517 then [2464] else [2465])) else (if j<2520 then (if j<2519 then [2466] else [2467, 2468]) else (if j<2521 then [2469] else [2470, 2471, 2472, 2473])))) else (if j<2529 then (if j<2525 then (if j<2523 then [2474, 2475, 2476, 2477, 2478, 2479, 2480] else (if j<2524 then [2481] else [2482, 2483])) else (if j<2527 then (if j<2526 then [2484, 2485, 2486, 2487, 2488, 2489, 2490] else [2491, 2492, 2493, 2494, 2495, 2496, 2497, 2498, 2499, 2500, 2501]) else (if j<2528 then [2502] else [2503, 2504, 2505]))) else (if j<2533 then (if j<2531 then (if j<2530 then [2506, 2507, 2508, 2509, 2510, 2511, 2512, 2513, 2514, 2515] else [2516, 2517, 2518, 2519, 2520, 2521, 2522, 2523, 2524, 2525, 2526, 2527, 2528, 2529, 2530]) else (if j<2532 then [595] else [695])) else (if j<2535 then (if j<2534 then [696, 697] else [916]) else (if j<2536 then [917, 918] else [919, 920, 921])))))))) else (if j<2652 then (if j<2594 then (if j<2565 then (if j<2551 then (if j<2544 then (if j<2540 then (if j<2538 then [1243] else (if j<2539 then [1244, 1245] else [1246])) else (if j<2542 then (if j<2541 then [1247, 1248] else [1249, 1250]) else (if j<2543 then [1251, 1252, 1253, 1254] else [1659]))) else (if j<2547 then (if j<2545 then [1660, 1661] else (if j<2546 then [1662, 1663, 1664] else [1665, 1666])) else (if j<2549 then (if j<2548 then [1667, 1668, 1669, 1670] else [1671, 1672, 1673, 1674, 1675, 1676]) else (if j<2550 then [2403] else [2404, 2405])))) else (if j<2558 then (if j<2554 then (if j<2552 then [2406, 2407, 2408] else (if j<2553 then [2409] else [2410, 2411])) else (if j<2556 then (if j<2555 then [2412, 2413] else [2414, 2415, 2416, 2417]) else (if j<2557 then [2418, 2419, 2420] else [2421, 2422, 2423, 2424, 2425, 2426]))) else (if j<2561 then (if j<2559 then [2531] else (if j<2560 then [2532, 2533] else [2534, 2535, 2536])) else (if j<2563 then (if j<2562 then [2537, 2538] else [2539, 2540, 2541, 2542]) else (if j<2564 then [2543, 2544, 2545, 2546, 2547, 2548] else [2549, 2550, 2551]))))) else (if j<2579 then (if j<2572 then (if j<2568 then (if j<2566 then [2552, 2553, 2554, 2555, 2556, 2557] else (if j<2567 then [2558, 2559, 2560, 2561, 2562, 2563, 2564, 2565, 2566] else [595])) else (if j<2570 then (if j<2569 then [605] else [695]) else (if j<2571 then [696, 697] else [698]))) else (if j<2575 then (if j<2573 then [699, 700] else (if j<2574 then [701, 702] else [703, 704, 705, 706])) else (if j<2577 then (if j<2576 then [916] else [917, 918]) else (if j<2578 then [919, 920, 921] else [922])))) else (if j<2586 then (if j<2582 then (if j<2580 then [923, 924] else (if j<2581 then [925, 926] else [927, 928, 929, 930])) else (if j<2584 then (if j<2583 then [931, 932, 933] else [934, 935, 936, 937, 938, 939]) else (if j<2585 then [1243] else [1246]))) else (if j<2590 then (if j<2588 then (if j<2587 then [1247, 1248] else [1249, 1250]) else (if j<2589 then [1251, 1252, 1253, 1254] else [1255])) else (if j<2592 then (if j<2591 then [1256] else [1257, 1258]) else (if j<2593 then [1259, 1260, 1261, 1262] else [1263])))))) else (if j<2623 then (if j<2608 then (if j<2601 then (if j<2597 then (if j<2595 then [1264, 1265, 1266, 1267] else (if j<2596 then [1268, 1269, 1270, 1271, 1272, 1273, 1274] else [1659])) else (if j<2599 then (if j<2598 then [1660, 1661] else [1662, 1663, 1664]) else (if j<2600 then [1665, 1666] else [1667, 1668, 1669, 1670]))) else (if j<2604 then (if j<2602 then [1671, 1672, 1673, 1674, 1675, 1676] else (if j<2603 then [1677] else [1678])) else (if j<2606 then (if j<2605 then [1679, 1680] else [1681, 1682, 1683, 1684]) else (if j<2607 then [1685, 1686, 1687] else [1688, 1689, 1690, 1691, 1692, 1693])))) else (if j<2615 then (if j<2611 then (if j<2609 then [1694] else (if j<2610 then [1695, 1696, 1697, 1698] else [1699, 1700, 1701, 1702, 1703, 1704, 1705])) else (if j<2613 then (if j<2612 then [1706, 1707, 1708, 1709, 1710, 1711] else [1712, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722]) else (if j<2614 then [2403] else [2409]))) else (if j<2619 then (if j<2617 then (if j<2616 then [2410, 2411] else [2412, 2413]) else (if j<2618 then [2414, 2415, 2416, 2417] else [2418, 2419, 2420])) else (if j<2621 then (if j<2620 then [2421, 2422, 2423, 2424, 2425, 2426] else [2427]) else (if j<2622 then [2428] else [2429, 2430]))))) else (if j<2637 then (if j<2630 then (if j<2626 then (if j<2624 then [2431, 2432, 2433, 2434] else (if j<2625 then [2435] else [2436, 2437, 2438, 2439])) else (if j<2628 then (if j<2627 then [2440, 2441, 2442, 2443, 2444, 2445, 2446] else [2447]) else (if j<2629 then [2448, 2449, 2450, 2451, 2452, 2453] else [2454, 2455, 2456, 2457, 2458, 2459, 2460, 2461, 2462, 2463]))) else (if j<2633 then (if j<2631 then [2531] else (if j<2632 then [2532, 2533] else [2534, 2535, 2536])) else (if j<2635 then (if j<2634 then [2537, 2538] else [2539, 2540, 2541, 2542]) else (if j<2636 then [2543, 2544, 2545, 2546, 2547, 2548] else [2549, 2550, 2551])))) else (if j<2644 then (if j<2640 then (if j<2638 then [2552, 2553, 2554, 2555, 2556, 2557] else (if j<2639 then [2558, 2559, 2560, 2561, 2562, 2563, 2564, 2565, 2566] else [2567])) else (if j<2642 then (if j<2641 then [2568] else [2569, 2570]) else (if j<2643 then [2571, 2572, 2573, 2574] else [2575, 2576, 2577]))) else (if j<2648 then (if j<2646 then (if j<2645 then [2578, 2579, 2580, 2581, 2582, 2583] else [2584]) else (if j<2647 then [2585, 2586, 2587, 2588] else [2589, 2590, 2591, 2592, 2593, 2594, 2595])) else (if j<2650 then (if j<2649 then [2596, 2597, 2598, 2599, 2600, 2601] else [2602, 2603, 2604, 2605, 2606, 2607, 2608, 2609, 2610, 2611, 2612]) else (if j<2651 then [2613] else [2614, 2615, 2616, 2617, 2618, 2619]))))))) else (if j<2710 then (if j<2681 then (if j<2666 then (if j<2659 then (if j<2655 then (if j<2653 then [2620, 2621, 2622, 2623, 2624, 2625, 2626, 2627, 2628, 2629] else (if j<2654 then [2630, 2631, 2632, 2633, 2634, 2635, 2636, 2637, 2638] else [2639, 2640, 2641, 2642, 2643, 2644, 2645, 2646, 2647, 2648, 2649, 2650, 2651, 2652, 2653, 2654])) else (if j<2657 then (if j<2656 then [595] else [596]) else (if j<2658 then [605] else [608]))) else (if j<2662 then (if j<2660 then [609] else (if j<2661 then [695] else [698])) else (if j<2664 then (if j<2663 then [699, 700] else [701, 702]) else (if j<2665 then [703, 704, 705, 706] else [707])))) else (if j<2673 then (if j<2669 then (if j<2667 then [708] else (if j<2668 then [709, 710] else [711, 712, 713, 714])) else (if j<2671 then (if j<2670 then [715] else [716, 717, 718, 719]) else (if j<2672 then [720, 721, 722, 723, 724, 725, 726] else [916]))) else (if j<2677 then (if j<2675 then (if j<2674 then [922] else [923, 924]) else (if j<2676 then [925, 926] else [927, 928, 929, 930])) else (if j<2679 then (if j<2678 then [931, 932, 933] else [934, 935, 936, 937, 938, 939]) else (if j<2680 then [940] else [941]))))) else (if j<2695 then (if j<2688 then (if j<2684 then (if j<2682 then [942, 943] else (if j<2683 then [944, 945, 946, 947] else [948])) else (if j<2686 then (if j<2685 then [949, 950, 951, 952] else [953, 954, 955, 956, 957, 958, 959]) else (if j<2687 then [960] else [961, 962, 963, 964, 965, 966]))) else (if j<2691 then (if j<2689 then [967, 968, 969, 970, 971, 972, 973, 974, 975, 976] else (if j<2690 then [1243] else [1246])) else (if j<2693 then (if j<2692 then [1249] else [1255]) else (if j<2694 then [1256] else [1257, 1258])))) else (if j<2702 then (if j<2698 then (if j<2696 then [1259, 1260, 1261, 1262] else (if j<2697 then [1263] else [1264, 1265, 1266, 1267])) else (if j<2700 then (if j<2699 then [1268, 1269, 1270, 1271, 1272, 1273, 1274] else [1275]) else (if j<2701 then [1276] else [1277]))) else (if j<2706 then (if j<2704 then (if j<2703 then [1278, 1279] else [1280]) else (if j<2705 then [1281, 1282, 1283, 1284] else [1285, 1286, 1287, 1288, 1289, 1290, 1291])) else (if j<2708 then (if j<2707 then [1292] else [1293, 1294]) else (if j<2709 then [1295, 1296, 1297, 1298, 1299, 1300, 1301] else [1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 1312])))))) else (if j<2739 then (if j<2724 then (if j<2717 then (if j<2713 then (if j<2711 then [1659] else (if j<2712 then [1665] else [1677])) else (if j<2715 then (if j<2714 then [1678] else [1679, 1680]) else (if j<2716 then [1681, 1682, 1683, 1684] else [1685, 1686, 1687]))) else (if j<2720 then (if j<2718 then [1688, 1689, 1690, 1691, 1692, 1693] else (if j<2719 then [1694] else [1695, 1696, 1697, 1698])) else (if j<2722 then (if j<2721 then [1699, 1700, 1701, 1702, 1703, 1704, 1705] else [1706, 1707, 1708, 1709, 1710, 1711]) else (if j<2723 then [1712, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722] else [1723])))) else (if j<2731 then (if j<2727 then (if j<2725 then [1724] else (if j<2726 then [1725] else [1726, 1727])) else (if j<2729 then (if j<2728 then [1728] else [1729, 1730, 1731, 1732]) else (if j<2730 then [1733, 1734, 1735, 1736, 1737, 1738, 1739] else [1740]))) else (if j<2735 then (if j<2733 then (if j<2732 then [1741, 1742, 1743, 1744, 1745, 1746] else [1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756]) else (if j<2734 then [1757] else [1758, 1759])) else (if j<2737 then (if j<2736 then [1760, 1761, 1762, 1763, 1764, 1765, 1766] else [1767, 1768, 1769, 1770, 1771, 1772, 1773, 1774, 1775, 1776, 1777]) else (if j<2738 then [1778, 1779] else [1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790]))))) else (if j<2753 then (if j<2746 then (if j<2742 then (if j<2740 then [1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1806, 1807] else (if j<2741 then [2403] else [2409])) else (if j<2744 then (if j<2743 then [2412] else [2418]) else (if j<2745 then [2427] else [2428]))) else (if j<2749 then (if j<2747 then [2429, 2430] else (if j<2748 then [2431, 2432, 2433, 2434] else [2435])) else (if j<2751 then (if j<2750 then [2436, 2437, 2438, 2439] else [2440, 2441, 2442, 2443, 2444, 2445, 2446]) else (if j<2752 then [2447] else [2448, 2449, 2450, 2451, 2452, 2453])))) else (if j<2760 then (if j<2756 then (if j<2754 then [2454, 2455, 2456, 2457, 2458, 2459, 2460, 2461, 2462, 2463] else (if j<2755 then [2464] else [2465])) else (if j<2758 then (if j<2757 then [2466] else [2467, 2468]) else (if j<2759 then [2469] else [2470, 2471, 2472, 2473]))) else (if j<2764 then (if j<2762 then (if j<2761 then [2474, 2475, 2476, 2477, 2478, 2479, 2480] else [2481]) else (if j<2763 then [2482, 2483] else [2484, 2485, 2486, 2487, 2488, 2489, 2490])) else (if j<2766 then (if j<2765 then [2491, 2492, 2493, 2494, 2495, 2496, 2497, 2498, 2499, 2500, 2501] else [2502]) else (if j<2767 then [2503, 2504, 2505] else [2506, 2507, 2508, 2509, 2510, 2511, 2512, 2513, 2514, 2515])))))))))) else (if j<3229 then (if j<2998 then (if j<2883 then (if j<2825 then (if j<2796 then (if j<2782 then (if j<2775 then (if j<2771 then (if j<2769 then [2516, 2517, 2518, 2519, 2520, 2521, 2522, 2523, 2524, 2525, 2526, 2527, 2528, 2529, 2530] else (if j<2770 then [2531] else [2537])) else (if j<2773 then (if j<2772 then [2549] else [2567]) else (if j<2774 then [2568] else [2569, 2570]))) else (if j<2778 then (if j<2776 then [2571, 2572, 2573, 2574] else (if j<2777 then [2575, 2576, 2577] else [2578, 2579, 2580, 2581, 2582, 2583])) else (if j<2780 then (if j<2779 then [2584] else [2585, 2586, 2587, 2588]) else (if j<2781 then [2589, 2590, 2591, 2592, 2593, 2594, 2595] else [2596, 2597, 2598, 2599, 2600, 2601])))) else (if j<2789 then (if j<2785 then (if j<2783 then [2602, 2603, 2604, 2605, 2606, 2607, 2608, 2609, 2610, 2611, 2612] else (if j<2784 then [2613] else [2614, 2615, 2616, 2617, 2618, 2619])) else (if j<2787 then (if j<2786 then [2620, 2621, 2622, 2623, 2624, 2625, 2626, 2627, 2628, 2629] else [2630, 2631, 2632, 2633, 2634, 2635, 2636, 2637, 2638]) else (if j<2788 then [2639, 2640, 2641, 2642, 2643, 2644, 2645, 2646, 2647, 2648, 2649, 2650, 2651, 2652, 2653, 2654] else [2655]))) else (if j<2792 then (if j<2790 then [2656] else (if j<2791 then [2657] else [2658, 2659])) else (if j<2794 then (if j<2793 then [2660] else [2661, 2662, 2663, 2664]) else (if j<2795 then [2665, 2666, 2667, 2668, 2669, 2670, 2671] else [2672]))))) else (if j<2810 then (if j<2803 then (if j<2799 then (if j<2797 then [2673, 2674, 2675, 2676, 2677, 2678] else (if j<2798 then [2679, 2680, 2681, 2682, 2683, 2684, 2685, 2686, 2687, 2688] else [2689])) else (if j<2801 then (if j<2800 then [2690, 2691] else [2692, 2693, 2694, 2695, 2696, 2697, 2698]) else (if j<2802 then [2699, 2700, 2701, 2702, 2703, 2704, 2705, 2706, 2707, 2708, 2709] else [2710, 2711]))) else (if j<2806 then (if j<2804 then [2712, 2713, 2714, 2715, 2716, 2717, 2718, 2719, 2720, 2721, 2722] else (if j<2805 then [2723, 2724, 2725, 2726, 2727, 2728, 2729, 2730, 2731, 2732, 2733, 2734, 2735, 2736, 2737, 2738, 2739] else [2740])) else (if j<2808 then (if j<2807 then [2741, 2742, 2743] else [2744, 2745, 2746, 2747, 2748, 2749, 2750, 2751, 2752, 2753]) else (if j<2809 then [2754, 2755, 2756, 2757, 2758, 2759, 2760, 2761, 2762, 2763, 2764, 2765, 2766, 2767, 2768] else [2769, 2770, 2771])))) else (if j<2817 then (if j<2813 then (if j<2811 then [2772, 2773, 2774, 2775, 2776, 2777, 2778, 2779, 2780, 2781, 2782, 2783, 2784, 2785, 2786, 2787] else (if j<2812 then [2788, 2789, 2790, 2791, 2792, 2793, 2794, 2795, 2796, 2797, 2798, 2799, 2800, 2801, 2802, 2803, 2804, 2805, 2806, 2807, 2808, 2809, 2810, 2811] else [595])) else (if j<2815 then (if j<2814 then [605] else [635]) else (if j<2816 then [695] else [696, 697]))) else (if j<2821 then (if j<2819 then (if j<2818 then [698] else [699, 700]) else (if j<2820 then [701, 702] else [703, 704, 705, 706])) else (if j<2823 then (if j<2822 then [764] else [765, 766]) else (if j<2824 then [770, 771] else [772, 773, 774, 775])))))) else (if j<2854 then (if j<2839 then (if j<2832 then (if j<2828 then (if j<2826 then [916] else (if j<2827 then [917, 918] else [919, 920, 921])) else (if j<2830 then (if j<2829 then [922] else [923, 924]) else (if j<2831 then [925, 926] else [927, 928, 929, 930]))) else (if j<2835 then (if j<2833 then [931, 932, 933] else (if j<2834 then [934, 935, 936, 937, 938, 939] else [977])) else (if j<2837 then (if j<2836 then [978, 979] else [980, 981, 982]) else (if j<2838 then [983, 984] else [985, 986, 987, 988])))) else (if j<2846 then (if j<2842 then (if j<2840 then [989, 990, 991, 992, 993, 994] else (if j<2841 then [995, 996, 997] else [998, 999, 1000, 1001, 1002, 1003])) else (if j<2844 then (if j<2843 then [1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012] else [1243]) else (if j<2845 then [1246] else [1247, 1248]))) else (if j<2850 then (if j<2848 then (if j<2847 then [1249, 1250] else [1251, 1252, 1253, 1254]) else (if j<2849 then [1255] else [1256])) else (if j<2852 then (if j<2851 then [1257, 1258] else [1259, 1260, 1261, 1262]) else (if j<2853 then [1263] else [1264, 1265, 1266, 1267]))))) else (if j<2868 then (if j<2861 then (if j<2857 then (if j<2855 then [1268, 1269, 1270, 1271, 1272, 1273, 1274] else (if j<2856 then [1380] else [1381])) else (if j<2859 then (if j<2858 then [1383, 1384] else [1385, 1386, 1387, 1388]) else (if j<2860 then [1395] else [1396, 1397, 1398, 1399]))) else (if j<2864 then (if j<2862 then [1400, 1401, 1402, 1403, 1404, 1405, 1406] else (if j<2863 then [1659] else [1660, 1661])) else (if j<2866 then (if j<2865 then [1662, 1663, 1664] else [1665, 1666]) else (if j<2867 then [1667, 1668, 1669, 1670] else [1671, 1672, 1673, 1674, 1675, 1676])))) else (if j<2875 then (if j<2871 then (if j<2869 then [1677] else (if j<2870 then [1678] else [1679, 1680])) else (if j<2873 then (if j<2872 then [1681, 1682, 1683, 1684] else [1685, 1686, 1687]) else (if j<2874 then [1688, 1689, 1690, 1691, 1692, 1693] else [1694]))) else (if j<2879 then (if j<2877 then (if j<2876 then [1695, 1696, 1697, 1698] else [1699, 1700, 1701, 1702, 1703, 1704, 1705]) else (if j<2878 then [1706, 1707, 1708, 1709, 1710, 1711] else [1712, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722])) else (if j<2881 then (if j<2880 then [1808] else [1809]) else (if j<2882 then [1810] else [1811, 1812]))))))) else (if j<2940 then (if j<2911 then (if j<2897 then (if j<2890 then (if j<2886 then (if j<2884 then [1813, 1814, 1815, 1816] else (if j<2885 then [1817, 1818, 1819, 1820, 1821, 1822] else [1823, 1824, 1825])) else (if j<2888 then (if j<2887 then [1826, 1827, 1828, 1829, 1830, 1831] else [1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840]) else (if j<2889 then [1841] else [1842, 1843, 1844, 1845]))) else (if j<2893 then (if j<2891 then [1846, 1847, 1848, 1849, 1850, 1851, 1852] else (if j<2892 then [1853, 1854, 1855, 1856, 1857, 1858, 1859, 1860, 1861, 1862] else [1863, 1864, 1865, 1866, 1867, 1868])) else (if j<2895 then (if j<2894 then [1869, 1870, 1871, 1872, 1873, 1874, 1875, 1876, 1877, 1878, 1879] else [1880, 1881, 1882, 1883, 1884, 1885, 1886, 1887, 1888, 1889, 1890, 1891, 1892, 1893, 1894, 1895]) else (if j<2896 then [2403] else [2409])))) else (if j<2904 then (if j<2900 then (if j<2898 then [2410, 2411] else (if j<2899 then [2412, 2413] else [2414, 2415, 2416, 2417])) else (if j<2902 then (if j<2901 then [2427] else [2428]) else (if j<2903 then [2429, 2430] else [2431, 2432, 2433, 2434]))) else (if j<2907 then (if j<2905 then [2435] else (if j<2906 then [2436, 2437, 2438, 2439] else [2440, 2441, 2442, 2443, 2444, 2445, 2446])) else (if j<2909 then (if j<2908 then [2531] else [2532, 2533]) else (if j<2910 then [2534, 2535, 2536] else [2537, 2538]))))) else (if j<2925 then (if j<2918 then (if j<2914 then (if j<2912 then [2539, 2540, 2541, 2542] else (if j<2913 then [2543, 2544, 2545, 2546, 2547, 2548] else [2549, 2550, 2551])) else (if j<2916 then (if j<2915 then [2552, 2553, 2554, 2555, 2556, 2557] else [2558, 2559, 2560, 2561, 2562, 2563, 2564, 2565, 2566]) else (if j<2917 then [2567] else [2568]))) else (if j<2921 then (if j<2919 then [2569, 2570] else (if j<2920 then [2571, 2572, 2573, 2574] else [2575, 2576, 2577])) else (if j<2923 then (if j<2922 then [2578, 2579, 2580, 2581, 2582, 2583] else [2584]) else (if j<2924 then [2585, 2586, 2587, 2588] else [2589, 2590, 2591, 2592, 2593, 2594, 2595])))) else (if j<2932 then (if j<2928 then (if j<2926 then [2596, 2597, 2598, 2599, 2600, 2601] else (if j<2927 then [2602, 2603, 2604, 2605, 2606, 2607, 2608, 2609, 2610, 2611, 2612] else [2613])) else (if j<2930 then (if j<2929 then [2614, 2615, 2616, 2617, 2618, 2619] else [2620, 2621, 2622, 2623, 2624, 2625, 2626, 2627, 2628, 2629]) else (if j<2931 then [2630, 2631, 2632, 2633, 2634, 2635, 2636, 2637, 2638] else [2639, 2640, 2641, 2642, 2643, 2644, 2645, 2646, 2647, 2648, 2649, 2650, 2651, 2652, 2653, 2654]))) else (if j<2936 then (if j<2934 then (if j<2933 then [2812] else [2813]) else (if j<2935 then [2814] else [2815, 2816])) else (if j<2938 then (if j<2937 then [2817, 2818, 2819, 2820] else [2821, 2822, 2823, 2824]) else (if j<2939 then [2825, 2826, 2827] else [2828, 2829, 2830, 2831, 2832, 2833])))))) else (if j<2969 then (if j<2954 then (if j<2947 then (if j<2943 then (if j<2941 then [2834, 2835, 2836, 2837, 2838, 2839, 2840, 2841, 2842] else (if j<2942 then [2843] else [2844, 2845, 2846, 2847])) else (if j<2945 then (if j<2944 then [2848, 2849, 2850, 2851, 2852, 2853, 2854] else [2855, 2856, 2857, 2858, 2859, 2860, 2861]) else (if j<2946 then [2862, 2863, 2864, 2865, 2866, 2867] else [2868, 2869, 2870, 2871, 2872, 2873, 2874, 2875, 2876, 2877, 2878]))) else (if j<2950 then (if j<2948 then [2879, 2880, 2881, 2882, 2883, 2884, 2885, 2886, 2887, 2888, 2889, 2890, 2891, 2892, 2893, 2894] else (if j<2949 then [2895] else [2896, 2897, 2898, 2899])) else (if j<2952 then (if j<2951 then [2900, 2901, 2902, 2903, 2904, 2905, 2906] else [2907, 2908, 2909, 2910, 2911, 2912, 2913, 2914, 2915]) else (if j<2953 then [2916, 2917, 2918, 2919, 2920, 2921, 2922, 2923, 2924, 2925, 2926, 2927, 2928, 2929, 2930, 2931] else [2932, 2933, 2934, 2935, 2936, 2937, 2938, 2939, 2940, 2941, 2942, 2943, 2944, 2945, 2946, 2947, 2948, 2949, 2950, 2951, 2952, 2953])))) else (if j<2961 then (if j<2957 then (if j<2955 then [595] else (if j<2956 then [596] else [605])) else (if j<2959 then (if j<2958 then [608] else [609]) else (if j<2960 then [635] else [641]))) else (if j<2965 then (if j<2963 then (if j<2962 then [642] else [695]) else (if j<2964 then [698] else [699, 700])) else (if j<2967 then (if j<2966 then [701, 702] else [703, 704, 705, 706]) else (if j<2968 then [707] else [708]))))) else (if j<2983 then (if j<2976 then (if j<2972 then (if j<2970 then [709, 710] else (if j<2971 then [711, 712, 713, 714] else [715])) else (if j<2974 then (if j<2973 then [716, 717, 718, 719] else [720, 721, 722, 723, 724, 725, 726]) else (if j<2975 then [764] else [765, 766]))) else (if j<2979 then (if j<2977 then [770, 771] else (if j<2978 then [772, 773, 774, 775] else [782])) else (if j<2981 then (if j<2980 then [783] else [784, 785]) else (if j<2982 then [786, 787, 788, 789] else [799])))) else (if j<2990 then (if j<2986 then (if j<2984 then [800, 801, 802, 803] else (if j<2985 then [804, 805, 806, 807, 808, 809, 810] else [916])) else (if j<2988 then (if j<2987 then [922] else [923, 924]) else (if j<2989 then [925, 926] else [927, 928, 929, 930]))) else (if j<2994 then (if j<2992 then (if j<2991 then [931, 932, 933] else [934, 935, 936, 937, 938, 939]) else (if j<2993 then [940] else [941])) else (if j<2996 then (if j<2995 then [942, 943] else [944, 945, 946, 947]) else (if j<2997 then [948] else [949, 950, 951, 952])))))))) else (if j<3113 then (if j<3055 then (if j<3026 then (if j<3012 then (if j<3005 then (if j<3001 then (if j<2999 then [953, 954, 955, 956, 957, 958, 959] else (if j<3000 then [960] else [961, 962, 963, 964, 965, 966])) else (if j<3003 then (if j<3002 then [967, 968, 969, 970, 971, 972, 973, 974, 975, 976] else [977]) else (if j<3004 then [978, 979] else [980, 981, 982]))) else (if j<3008 then (if j<3006 then [983, 984] else (if j<3007 then [985, 986, 987, 988] else [989, 990, 991, 992, 993, 994])) else (if j<3010 then (if j<3009 then [995, 996, 997] else [998, 999, 1000, 1001, 1002, 1003]) else (if j<3011 then [1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012] else [1013])))) else (if j<3019 then (if j<3015 then (if j<3013 then [1014] else (if j<3014 then [1015, 1016] else [1017, 1018, 1019, 1020])) else (if j<3017 then (if j<3016 then [1021, 1022, 1023] else [1024, 1025, 1026, 1027, 1028, 1029]) else (if j<3018 then [1030] else [1031, 1032, 1033, 1034]))) else (if j<3022 then (if j<3020 then [1035, 1036, 1037, 1038, 1039, 1040, 1041] else (if j<3021 then [1042, 1043, 1044, 1045, 1046, 1047] else [1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058])) else (if j<3024 then (if j<3023 then [1059] else [1060, 1061, 1062, 1063, 1064, 1065]) else (if j<3025 then [1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075] else [1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084]))))) else (if j<3040 then (if j<3033 then (if j<3029 then (if j<3027 then [1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100] else (if j<3028 then [1243] else [1246])) else (if j<3031 then (if j<3030 then [1249] else [1255]) else (if j<3032 then [1256] else [1257, 1258]))) else (if j<3036 then (if j<3034 then [1259, 1260, 1261, 1262] else (if j<3035 then [1263] else [1264, 1265, 1266, 1267])) else (if j<3038 then (if j<3037 then [1268, 1269, 1270, 1271, 1272, 1273, 1274] else [1275]) else (if j<3039 then [1276] else [1277])))) else (if j<3047 then (if j<3043 then (if j<3041 then [1278, 1279] else (if j<3042 then [1280] else [1281, 1282, 1283, 1284])) else (if j<3045 then (if j<3044 then [1285, 1286, 1287, 1288, 1289, 1290, 1291] else [1292]) else (if j<3046 then [1293, 1294] else [1295, 1296, 1297, 1298, 1299, 1300, 1301]))) else (if j<3051 then (if j<3049 then (if j<3048 then [1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 1312] else [1380]) else (if j<3050 then [1381] else [1383, 1384])) else (if j<3053 then (if j<3052 then [1385, 1386, 1387, 1388] else [1395]) else (if j<3054 then [1396, 1397, 1398, 1399] else [1400, 1401, 1402, 1403, 1404, 1405, 1406])))))) else (if j<3084 then (if j<3069 then (if j<3062 then (if j<3058 then (if j<3056 then [1417] else (if j<3057 then [1418] else [1419])) else (if j<3060 then (if j<3059 then [1420, 1421] else [1425]) else (if j<3061 then [1426, 1427, 1428, 1429] else [1430, 1431, 1432, 1433, 1434, 1435, 1436]))) else (if j<3065 then (if j<3063 then [1454] else (if j<3064 then [1455, 1456] else [1457, 1458, 1459, 1460, 1461, 1462, 1463])) else (if j<3067 then (if j<3066 then [1464, 1465, 1466, 1467, 1468, 1469, 1470, 1471, 1472, 1473, 1474] else [1659]) else (if j<3068 then [1665] else [1677])))) else (if j<3076 then (if j<3072 then (if j<3070 then [1678] else (if j<3071 then [1679, 1680] else [1681, 1682, 1683, 1684])) else (if j<3074 then (if j<3073 then [1685, 1686, 1687] else [1688, 1689, 1690, 1691, 1692, 1693]) else (if j<3075 then [1694] else [1695, 1696, 1697, 1698]))) else (if j<3080 then (if j<3078 then (if j<3077 then [1699, 1700, 1701, 1702, 1703, 1704, 1705] else [1706, 1707, 1708, 1709, 1710, 1711]) else (if j<3079 then [1712, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722] else [1723])) else (if j<3082 then (if j<3081 then [1724] else [1725]) else (if j<3083 then [1726, 1727] else [1728]))))) else (if j<3098 then (if j<3091 then (if j<3087 then (if j<3085 then [1729, 1730, 1731, 1732] else (if j<3086 then [1733, 1734, 1735, 1736, 1737, 1738, 1739] else [1740])) else (if j<3089 then (if j<3088 then [1741, 1742, 1743, 1744, 1745, 1746] else [1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756]) else (if j<3090 then [1757] else [1758, 1759]))) else (if j<3094 then (if j<3092 then [1760, 1761, 1762, 1763, 1764, 1765, 1766] else (if j<3093 then [1767, 1768, 1769, 1770, 1771, 1772, 1773, 1774, 1775, 1776, 1777] else [1778, 1779])) else (if j<3096 then (if j<3095 then [1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790] else [1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1806, 1807]) else (if j<3097 then [1808] else [1809])))) else (if j<3105 then (if j<3101 then (if j<3099 then [1810] else (if j<3100 then [1811, 1812] else [1813, 1814, 1815, 1816])) else (if j<3103 then (if j<3102 then [1817, 1818, 1819, 1820, 1821, 1822] else [1823, 1824, 1825]) else (if j<3104 then [1826, 1827, 1828, 1829, 1830, 1831] else [1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840]))) else (if j<3109 then (if j<3107 then (if j<3106 then [1841] else [1842, 1843, 1844, 1845]) else (if j<3108 then [1846, 1847, 1848, 1849, 1850, 1851, 1852] else [1853, 1854, 1855, 1856, 1857, 1858, 1859, 1860, 1861, 1862])) else (if j<3111 then (if j<3110 then [1863, 1864, 1865, 1866, 1867, 1868] else [1869, 1870, 1871, 1872, 1873, 1874, 1875, 1876, 1877, 1878, 1879]) else (if j<3112 then [1880, 1881, 1882, 1883, 1884, 1885, 1886, 1887, 1888, 1889, 1890, 1891, 1892, 1893, 1894, 1895] else [1896]))))))) else (if j<3171 then (if j<3142 then (if j<3127 then (if j<3120 then (if j<3116 then (if j<3114 then [1897] else (if j<3115 then [1898] else [1899, 1900])) else (if j<3118 then (if j<3117 then [1901] else [1902, 1903]) else (if j<3119 then [1904] else [1905, 1906, 1907, 1908]))) else (if j<3123 then (if j<3121 then [1909, 1910, 1911, 1912, 1913, 1914, 1915] else (if j<3122 then [1916, 1917, 1918, 1919, 1920, 1921] else [1922, 1923, 1924, 1925, 1926, 1927, 1928, 1929, 1930, 1931, 1932])) else (if j<3125 then (if j<3124 then [1933] else [1934, 1935, 1936, 1937, 1938, 1939]) else (if j<3126 then [1940, 1941, 1942, 1943, 1944, 1945, 1946, 1947, 1948, 1949] else [1950, 1951, 1952, 1953, 1954, 1955, 1956, 1957, 1958])))) else (if j<3134 then (if j<3130 then (if j<3128 then [1959, 1960, 1961, 1962, 1963, 1964, 1965, 1966, 1967, 1968, 1969, 1970, 1971, 1972, 1973, 1974] else (if j<3129 then [1975] else [1976, 1977])) else (if j<3132 then (if j<3131 then [1978, 1979, 1980, 1981, 1982, 1983, 1984] else [1985, 1986, 1987, 1988, 1989, 1990, 1991, 1992, 1993, 1994, 1995]) else (if j<3133 then [1996, 1997, 1998, 1999, 2000, 2001, 2002, 2003, 2004, 2005] else [2006, 2007, 2008, 2009, 2010, 2011, 2012, 2013, 2014, 2015, 2016, 2017, 2018, 2019, 2020, 2021, 2022]))) else (if j<3138 then (if j<3136 then (if j<3135 then [2023, 2024] else [2025, 2026, 2027, 2028, 2029, 2030, 2031, 2032, 2033, 2034, 2035]) else (if j<3137 then [2036, 2037, 2038, 2039, 2040, 2041, 2042, 2043, 2044, 2045, 2046, 2047, 2048, 2049, 2050, 2051, 2052] else [2053, 2054, 2055, 2056, 2057, 2058, 2059, 2060, 2061, 2062, 2063, 2064, 2065, 2066, 2067, 2068])) else (if j<3140 then (if j<3139 then [2069, 2070, 2071, 2072, 2073, 2074, 2075, 2076, 2077, 2078, 2079, 2080, 2081, 2082, 2083, 2084, 2085, 2086, 2087, 2088, 2089, 2090, 2091, 2092, 2093, 2094, 2095] else [2403]) else (if j<3141 then [2409] else [2412]))))) else (if j<3156 then (if j<3149 then (if j<3145 then (if j<3143 then [2427] else (if j<3144 then [2428] else [2429, 2430])) else (if j<3147 then (if j<3146 then [2431, 2432, 2433, 2434] else [2435]) else (if j<3148 then [2436, 2437, 2438, 2439] else [2440, 2441, 2442, 2443, 2444, 2445, 2446]))) else (if j<3152 then (if j<3150 then [2464] else (if j<3151 then [2465] else [2466])) else (if j<3154 then (if j<3153 then [2467, 2468] else [2469]) else (if j<3155 then [2470, 2471, 2472, 2473] else [2474, 2475, 2476, 2477, 2478, 2479, 2480])))) else (if j<3163 then (if j<3159 then (if j<3157 then [2481] else (if j<3158 then [2482, 2483] else [2484, 2485, 2486, 2487, 2488, 2489, 2490])) else (if j<3161 then (if j<3160 then [2491, 2492, 2493, 2494, 2495, 2496, 2497, 2498, 2499, 2500, 2501] else [2531]) else (if j<3162 then [2537] else [2549]))) else (if j<3167 then (if j<3165 then (if j<3164 then [2567] else [2568]) else (if j<3166 then [2569, 2570] else [2571, 2572, 2573, 2574])) else (if j<3169 then (if j<3168 then [2575, 2576, 2577] else [2578, 2579, 2580, 2581, 2582, 2583]) else (if j<3170 then [2584] else [2585, 2586, 2587, 2588])))))) else (if j<3200 then (if j<3185 then (if j<3178 then (if j<3174 then (if j<3172 then [2589, 2590, 2591, 2592, 2593, 2594, 2595] else (if j<3173 then [2596, 2597, 2598, 2599, 2600, 2601] else [2602, 2603, 2604, 2605, 2606, 2607, 2608, 2609, 2610, 2611, 2612])) else (if j<3176 then (if j<3175 then [2613] else [2614, 2615, 2616, 2617, 2618, 2619]) else (if j<3177 then [2620, 2621, 2622, 2623, 2624, 2625, 2626, 2627, 2628, 2629] else [2630, 2631, 2632, 2633, 2634, 2635, 2636, 2637, 2638]))) else (if j<3181 then (if j<3179 then [2639, 2640, 2641, 2642, 2643, 2644, 2645, 2646, 2647, 2648, 2649, 2650, 2651, 2652, 2653, 2654] else (if j<3180 then [2655] else [2656])) else (if j<3183 then (if j<3182 then [2657] else [2658, 2659]) else (if j<3184 then [2660] else [2661, 2662, 2663, 2664])))) else (if j<3192 then (if j<3188 then (if j<3186 then [2665, 2666, 2667, 2668, 2669, 2670, 2671] else (if j<3187 then [2672] else [2673, 2674, 2675, 2676, 2677, 2678])) else (if j<3190 then (if j<3189 then [2679, 2680, 2681, 2682, 2683, 2684, 2685, 2686, 2687, 2688] else [2689]) else (if j<3191 then [2690, 2691] else [2692, 2693, 2694, 2695, 2696, 2697, 2698]))) else (if j<3196 then (if j<3194 then (if j<3193 then [2699, 2700, 2701, 2702, 2703, 2704, 2705, 2706, 2707, 2708, 2709] else [2710, 2711]) else (if j<3195 then [2712, 2713, 2714, 2715, 2716, 2717, 2718, 2719, 2720, 2721, 2722] else [2723, 2724, 2725, 2726, 2727, 2728, 2729, 2730, 2731, 2732, 2733, 2734, 2735, 2736, 2737, 2738, 2739])) else (if j<3198 then (if j<3197 then [2740] else [2741, 2742, 2743]) else (if j<3199 then [2744, 2745, 2746, 2747, 2748, 2749, 2750, 2751, 2752, 2753] else [2754, 2755, 2756, 2757, 2758, 2759, 2760, 2761, 2762, 2763, 2764, 2765, 2766, 2767, 2768]))))) else (if j<3214 then (if j<3207 then (if j<3203 then (if j<3201 then [2769, 2770, 2771] else (if j<3202 then [2772, 2773, 2774, 2775, 2776, 2777, 2778, 2779, 2780, 2781, 2782, 2783, 2784, 2785, 2786, 2787] else [2788, 2789, 2790, 2791, 2792, 2793, 2794, 2795, 2796, 2797, 2798, 2799, 2800, 2801, 2802, 2803, 2804, 2805, 2806, 2807, 2808, 2809, 2810, 2811])) else (if j<3205 then (if j<3204 then [2812] else [2813]) else (if j<3206 then [2814] else [2815, 2816]))) else (if j<3210 then (if j<3208 then [2817, 2818, 2819, 2820] else (if j<3209 then [2821, 2822, 2823, 2824] else [2825, 2826, 2827])) else (if j<3212 then (if j<3211 then [2828, 2829, 2830, 2831, 2832, 2833] else [2834, 2835, 2836, 2837, 2838, 2839, 2840, 2841, 2842]) else (if j<3213 then [2843] else [2844, 2845, 2846, 2847])))) else (if j<3221 then (if j<3217 then (if j<3215 then [2848, 2849, 2850, 2851, 2852, 2853, 2854] else (if j<3216 then [2855, 2856, 2857, 2858, 2859, 2860, 2861] else [2862, 2863, 2864, 2865, 2866, 2867])) else (if j<3219 then (if j<3218 then [2868, 2869, 2870, 2871, 2872, 2873, 2874, 2875, 2876, 2877, 2878] else [2879, 2880, 2881, 2882, 2883, 2884, 2885, 2886, 2887, 2888, 2889, 2890, 2891, 2892, 2893, 2894]) else (if j<3220 then [2895] else [2896, 2897, 2898, 2899]))) else (if j<3225 then (if j<3223 then (if j<3222 then [2900, 2901, 2902, 2903, 2904, 2905, 2906] else [2907, 2908, 2909, 2910, 2911, 2912, 2913, 2914, 2915]) else (if j<3224 then [2916, 2917, 2918, 2919, 2920, 2921, 2922, 2923, 2924, 2925, 2926, 2927, 2928, 2929, 2930, 2931] else [2932, 2933, 2934, 2935, 2936, 2937, 2938, 2939, 2940, 2941, 2942, 2943, 2944, 2945, 2946, 2947, 2948, 2949, 2950, 2951, 2952, 2953])) else (if j<3227 then (if j<3226 then [2954] else [2955]) else (if j<3228 then [2956] else [2957, 2958]))))))))) else (if j<3460 then (if j<3344 then (if j<3286 then (if j<3257 then (if j<3243 then (if j<3236 then (if j<3232 then (if j<3230 then [2959] else (if j<3231 then [2960, 2961] else [2962])) else (if j<3234 then (if j<3233 then [2963, 2964, 2965, 2966] else [2967, 2968, 2969, 2970, 2971, 2972, 2973]) else (if j<3235 then [2974, 2975, 2976, 2977] else [2978, 2979, 2980, 2981, 2982, 2983, 2984]))) else (if j<3239 then (if j<3237 then [2985] else (if j<3238 then [2986, 2987, 2988, 2989, 2990, 2991] else [2992, 2993, 2994, 2995, 2996, 2997, 2998, 2999, 3000, 3001])) else (if j<3241 then (if j<3240 then [3002, 3003, 3004, 3005, 3006, 3007, 3008, 3009, 3010] else [3011, 3012, 3013, 3014, 3015, 3016, 3017, 3018, 3019, 3020, 3021, 3022, 3023, 3024, 3025, 3026]) else (if j<3242 then [3027] else [3028, 3029])))) else (if j<3250 then (if j<3246 then (if j<3244 then [3030, 3031, 3032, 3033, 3034, 3035, 3036] else (if j<3245 then [3037, 3038, 3039, 3040, 3041, 3042, 3043, 3044, 3045, 3046, 3047] else [3048, 3049, 3050, 3051, 3052, 3053, 3054])) else (if j<3248 then (if j<3247 then [3055, 3056, 3057, 3058, 3059, 3060, 3061, 3062, 3063, 3064, 3065] else [3066, 3067]) else (if j<3249 then [3068, 3069, 3070, 3071, 3072, 3073, 3074, 3075, 3076, 3077, 3078] else [3079, 3080, 3081, 3082, 3083, 3084, 3085, 3086, 3087, 3088, 3089, 3090, 3091, 3092, 3093, 3094, 3095]))) else (if j<3253 then (if j<3251 then [3096, 3097, 3098, 3099, 3100, 3101, 3102, 3103, 3104, 3105, 3106, 3107, 3108, 3109, 3110, 3111] else (if j<3252 then [3112, 3113, 3114, 3115, 3116, 3117, 3118, 3119, 3120, 3121, 3122, 3123, 3124, 3125, 3126, 3127, 3128, 3129, 3130, 3131, 3132, 3133, 3134, 3135, 3136, 3137, 3138] else [3139])) else (if j<3255 then (if j<3254 then [3140, 3141] else [3142, 3143, 3144, 3145, 3146, 3147, 3148]) else (if j<3256 then [3149, 3150, 3151, 3152, 3153, 3154, 3155, 3156, 3157, 3158, 3159] else [3160, 3161, 3162]))))) else (if j<3271 then (if j<3264 then (if j<3260 then (if j<3258 then [3163, 3164, 3165, 3166, 3167, 3168, 3169, 3170, 3171, 3172, 3173, 3174, 3175, 3176, 3177, 3178] else (if j<3259 then [3179, 3180, 3181, 3182, 3183, 3184, 3185, 3186, 3187, 3188, 3189, 3190, 3191, 3192, 3193, 3194, 3195, 3196, 3197, 3198, 3199, 3200, 3201, 3202] else [3203, 3204, 3205, 3206, 3207, 3208, 3209, 3210, 3211, 3212, 3213, 3214, 3215, 3216, 3217, 3218, 3219, 3220, 3221, 3222, 3223, 3224])) else (if j<3262 then (if j<3261 then [3225, 3226, 3227, 3228, 3229, 3230, 3231, 3232, 3233, 3234, 3235, 3236, 3237, 3238, 3239, 3240, 3241, 3242, 3243, 3244, 3245, 3246, 3247, 3248, 3249, 3250, 3251, 3252, 3253, 3254, 3255, 3256, 3257, 3258, 3259, 3260] else [595]) else (if j<3263 then [596] else [599]))) else (if j<3267 then (if j<3265 then [605] else (if j<3266 then [608] else [609])) else (if j<3269 then (if j<3268 then [617] else [618]) else (if j<3270 then [635] else [641])))) else (if j<3278 then (if j<3274 then (if j<3272 then [642] else (if j<3273 then [659] else [660])) else (if j<3276 then (if j<3275 then [662] else [695]) else (if j<3277 then [698] else [699, 700]))) else (if j<3282 then (if j<3280 then (if j<3279 then [701, 702] else [703, 704, 705, 706]) else (if j<3281 then [707] else [708])) else (if j<3284 then (if j<3283 then [709, 710] else [711, 712, 713, 714]) else (if j<3285 then [715] else [716, 717, 718, 719])))))) else (if j<3315 then (if j<3300 then (if j<3293 then (if j<3289 then (if j<3287 then [720, 721, 722, 723, 724, 725, 726] else (if j<3288 then [727] else [728])) else (if j<3291 then (if j<3290 then [730, 731] else [732, 733, 734, 735]) else (if j<3292 then [742] else [743, 744, 745, 746]))) else (if j<3296 then (if j<3294 then [747, 748, 749, 750, 751, 752, 753] else (if j<3295 then [764] else [765, 766])) else (if j<3298 then (if j<3297 then [770, 771] else [772, 773, 774, 775]) else (if j<3299 then [782] else [783])))) else (if j<3307 then (if j<3303 then (if j<3301 then [784, 785] else (if j<3302 then [786, 787, 788, 789] else [799])) else (if j<3305 then (if j<3304 then [800, 801, 802, 803] else [804, 805, 806, 807, 808, 809, 810]) else (if j<3306 then [828] else [829]))) else (if j<3311 then (if j<3309 then (if j<3308 then [830] else [831, 832]) else (if j<3310 then [833, 834, 835, 836] else [837, 838, 840, 841])) else (if j<3313 then (if j<3312 then [861] else [862, 863, 864, 865]) else (if j<3314 then [866, 867, 868, 869, 870, 871, 872] else [873, 874, 876, 877, 879, 880, 881]))))) else (if j<3329 then (if j<3322 then (if j<3318 then (if j<3316 then [916] else (if j<3317 then [922] else [923, 924])) else (if j<3320 then (if j<3319 then [925, 926] else [927, 928, 929, 930]) else (if j<3321 then [940] else [941]))) else (if j<3325 then (if j<3323 then [942, 943] else (if j<3324 then [944, 945, 946, 947] else [948])) else (if j<3327 then (if j<3326 then [949, 950, 951, 952] else [953, 954, 955, 956, 957, 958, 959]) else (if j<3328 then [977] else [978, 979])))) else (if j<3336 then (if j<3332 then (if j<3330 then [980, 981, 982] else (if j<3331 then [983, 984] else [985, 986, 987, 988])) else (if j<3334 then (if j<3333 then [989, 990, 991, 992, 993, 994] else [995, 996, 997]) else (if j<3335 then [998, 999, 1000, 1001, 1002, 1003] else [1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012]))) else (if j<3340 then (if j<3338 then (if j<3337 then [1013] else [1014]) else (if j<3339 then [1015, 1016] else [1017, 1018, 1019, 1020])) else (if j<3342 then (if j<3341 then [1021, 1022, 1023] else [1024, 1025, 1026, 1027, 1028, 1029]) else (if j<3343 then [1030] else [1031, 1032, 1033, 1034]))))))) else (if j<3402 then (if j<3373 then (if j<3358 then (if j<3351 then (if j<3347 then (if j<3345 then [1035, 1036, 1037, 1038, 1039, 1040, 1041] else (if j<3346 then [1042, 1043, 1044, 1045, 1046, 1047] else [1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058])) else (if j<3349 then (if j<3348 then [1059] else [1060, 1061, 1062, 1063, 1064, 1065]) else (if j<3350 then [1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075] else [1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084]))) else (if j<3354 then (if j<3352 then [1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100] else (if j<3353 then [1101] else [1102])) else (if j<3356 then (if j<3355 then [1103] else [1104, 1105]) else (if j<3357 then [1106, 1107, 1108, 1109] else [1110, 1111, 1112, 1113])))) else (if j<3365 then (if j<3361 then (if j<3359 then [1114, 1115, 1116] else (if j<3360 then [1117, 1118, 1119, 1120, 1121, 1122] else [1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131])) else (if j<3363 then (if j<3362 then [1132] else [1133, 1134, 1135, 1136]) else (if j<3364 then [1137, 1138, 1139, 1140, 1141, 1142, 1143] else [1144, 1145, 1146, 1147, 1148, 1149, 1150]))) else (if j<3369 then (if j<3367 then (if j<3366 then [1151, 1152, 1153, 1154, 1155, 1156] else [1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167]) else (if j<3368 then [1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183] else [1184])) else (if j<3371 then (if j<3370 then [1185, 1186, 1187, 1188] else [1189, 1190, 1191, 1192, 1193, 1194, 1195]) else (if j<3372 then [1196, 1197, 1198, 1199, 1200, 1201, 1202, 1203, 1204] else [1205, 1206, 1207, 1208, 1209, 1210, 1211, 1212, 1213, 1214, 1215, 1216, 1217, 1218, 1219, 1220]))))) else (if j<3387 then (if j<3380 then (if j<3376 then (if j<3374 then [1221, 1222, 1223, 1224, 1225, 1226, 1227, 1228, 1229, 1230, 1231, 1232, 1233, 1234, 1235, 1236, 1237, 1238, 1239, 1240, 1241, 1242] else (if j<3375 then [1243] else [1246])) else (if j<3378 then (if j<3377 then [1249] else [1255]) else (if j<3379 then [1256] else [1257, 1258]))) else (if j<3383 then (if j<3381 then [1259, 1260, 1261, 1262] else (if j<3382 then [1263] else [1264, 1265, 1266, 1267])) else (if j<3385 then (if j<3384 then [1268, 1269, 1270, 1271, 1272, 1273, 1274] else [1275]) else (if j<3386 then [1276] else [1277])))) else (if j<3394 then (if j<3390 then (if j<3388 then [1278, 1279] else (if j<3389 then [1280] else [1281, 1282, 1283, 1284])) else (if j<3392 then (if j<3391 then [1285, 1286, 1287, 1288, 1289, 1290, 1291] else [1292]) else (if j<3393 then [1293, 1294] else [1295, 1296, 1297, 1298, 1299, 1300, 1301]))) else (if j<3398 then (if j<3396 then (if j<3395 then [1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 1312] else [1313]) else (if j<3397 then [1314] else [1316])) else (if j<3400 then (if j<3399 then [1317, 1318] else [1322]) else (if j<3401 then [1323, 1324, 1325, 1326] else [1327, 1328, 1329, 1330, 1331, 1332, 1333])))))) else (if j<3431 then (if j<3416 then (if j<3409 then (if j<3405 then (if j<3403 then [1344] else (if j<3404 then [1345, 1346] else [1347, 1348, 1349, 1350, 1351, 1352, 1353])) else (if j<3407 then (if j<3406 then [1354, 1355, 1356, 1357, 1358, 1359, 1360, 1361, 1362, 1363, 1364] else [1380]) else (if j<3408 then [1381] else [1383, 1384]))) else (if j<3412 then (if j<3410 then [1385, 1386, 1387, 1388] else (if j<3411 then [1395] else [1396, 1397, 1398, 1399])) else (if j<3414 then (if j<3413 then [1400, 1401, 1402, 1403, 1404, 1405, 1406] else [1417]) else (if j<3415 then [1418] else [1419])))) else (if j<3423 then (if j<3419 then (if j<3417 then [1420, 1421] else (if j<3418 then [1425] else [1426, 1427, 1428, 1429])) else (if j<3421 then (if j<3420 then [1430, 1431, 1432, 1433, 1434, 1435, 1436] else [1454]) else (if j<3422 then [1455, 1456] else [1457, 1458, 1459, 1460, 1461, 1462, 1463]))) else (if j<3427 then (if j<3425 then (if j<3424 then [1464, 1465, 1466, 1467, 1468, 1469, 1470, 1471, 1472, 1473, 1474] else [1502]) else (if j<3426 then [1503] else [1504])) else (if j<3429 then (if j<3428 then [1505] else [1506, 1507]) else (if j<3430 then [1508, 1509] else [1517]))))) else (if j<3445 then (if j<3438 then (if j<3434 then (if j<3432 then [1518, 1519, 1520, 1521] else (if j<3433 then [1522, 1523, 1524, 1525, 1526, 1527, 1528] else [1529, 1530, 1532, 1533, 1535, 1536, 1537])) else (if j<3436 then (if j<3435 then [1572] else [1573, 1574]) else (if j<3437 then [1575, 1576, 1577, 1578, 1579, 1580, 1581] else [1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592]))) else (if j<3441 then (if j<3439 then [1593, 1594, 1596, 1597, 1599, 1600, 1601, 1603, 1604, 1605, 1606] else (if j<3440 then [1659] else [1665])) else (if j<3443 then (if j<3442 then [1677] else [1678]) else (if j<3444 then [1679, 1680] else [1681, 1682, 1683, 1684])))) else (if j<3452 then (if j<3448 then (if j<3446 then [1694] else (if j<3447 then [1695, 1696, 1697, 1698] else [1699, 1700, 1701, 1702, 1703, 1704, 1705])) else (if j<3450 then (if j<3449 then [1723] else [1724]) else (if j<3451 then [1725] else [1726, 1727]))) else (if j<3456 then (if j<3454 then (if j<3453 then [1728] else [1729, 1730, 1731, 1732]) else (if j<3455 then [1733, 1734, 1735, 1736, 1737, 1738, 1739] else [1757])) else (if j<3458 then (if j<3457 then [1758, 1759] else [1760, 1761, 1762, 1763, 1764, 1765, 1766]) else (if j<3459 then [1767, 1768, 1769, 1770, 1771, 1772, 1773, 1774, 1775, 1776, 1777] else [1808])))))))) else (if j<3575 then (if j<3517 then (if j<3488 then (if j<3474 then (if j<3467 then (if j<3463 then (if j<3461 then [1809] else (if j<3462 then [1810] else [1811, 1812])) else (if j<3465 then (if j<3464 then [1813, 1814, 1815, 1816] else [1817, 1818, 1819, 1820, 1821, 1822]) else (if j<3466 then [1823, 1824, 1825] else [1826, 1827, 1828, 1829, 1830, 1831]))) else (if j<3470 then (if j<3468 then [1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840] else (if j<3469 then [1841] else [1842, 1843, 1844, 1845])) else (if j<3472 then (if j<3471 then [1846, 1847, 1848, 1849, 1850, 1851, 1852] else [1853, 1854, 1855, 1856, 1857, 1858, 1859, 1860, 1861, 1862]) else (if j<3473 then [1863, 1864, 1865, 1866, 1867, 1868] else [1869, 1870, 1871, 1872, 1873, 1874, 1875, 1876, 1877, 1878, 1879])))) else (if j<3481 then (if j<3477 then (if j<3475 then [1880, 1881, 1882, 1883, 1884, 1885, 1886, 1887, 1888, 1889, 1890, 1891, 1892, 1893, 1894, 1895] else (if j<3476 then [1896] else [1897])) else (if j<3479 then (if j<3478 then [1898] else [1899, 1900]) else (if j<3480 then [1901] else [1902, 1903]))) else (if j<3484 then (if j<3482 then [1904] else (if j<3483 then [1905, 1906, 1907, 1908] else [1909, 1910, 1911, 1912, 1913, 1914, 1915])) else (if j<3486 then (if j<3485 then [1916, 1917, 1918, 1919, 1920, 1921] else [1922, 1923, 1924, 1925, 1926, 1927, 1928, 1929, 1930, 1931, 1932]) else (if j<3487 then [1933] else [1934, 1935, 1936, 1937, 1938, 1939]))))) else (if j<3502 then (if j<3495 then (if j<3491 then (if j<3489 then [1940, 1941, 1942, 1943, 1944, 1945, 1946, 1947, 1948, 1949] else (if j<3490 then [1950, 1951, 1952, 1953, 1954, 1955, 1956, 1957, 1958] else [1959, 1960, 1961, 1962, 1963, 1964, 1965, 1966, 1967, 1968, 1969, 1970, 1971, 1972, 1973, 1974])) else (if j<3493 then (if j<3492 then [1975] else [1976, 1977]) else (if j<3494 then [1978, 1979, 1980, 1981, 1982, 1983, 1984] else [1985, 1986, 1987, 1988, 1989, 1990, 1991, 1992, 1993, 1994, 1995]))) else (if j<3498 then (if j<3496 then [1996, 1997, 1998, 1999, 2000, 2001, 2002, 2003, 2004, 2005] else (if j<3497 then [2006, 2007, 2008, 2009, 2010, 2011, 2012, 2013, 2014, 2015, 2016, 2017, 2018, 2019, 2020, 2021, 2022] else [2023, 2024])) else (if j<3500 then (if j<3499 then [2025, 2026, 2027, 2028, 2029, 2030, 2031, 2032, 2033, 2034, 2035] else [2036, 2037, 2038, 2039, 2040, 2041, 2042, 2043, 2044, 2045, 2046, 2047, 2048, 2049, 2050, 2051, 2052]) else (if j<3501 then [2053, 2054, 2055, 2056, 2057, 2058, 2059, 2060, 2061, 2062, 2063, 2064, 2065, 2066, 2067, 2068] else [2069, 2070, 2071, 2072, 2073, 2074, 2075, 2076, 2077, 2078, 2079, 2080, 2081, 2082, 2083, 2084, 2085, 2086, 2087, 2088, 2089, 2090, 2091, 2092, 2093, 2094, 2095])))) else (if j<3509 then (if j<3505 then (if j<3503 then [2096] else (if j<3504 then [2097] else [2098])) else (if j<3507 then (if j<3506 then [2099] else [2100, 2101]) else (if j<3508 then [2102, 2103] else [2104]))) else (if j<3513 then (if j<3511 then (if j<3510 then [2105, 2106] else [2107, 2108, 2109]) else (if j<3512 then [2110] else [2111, 2112, 2113, 2114])) else (if j<3515 then (if j<3514 then [2115, 2116, 2117, 2118, 2119, 2120, 2121] else [2122, 2123, 2124, 2125, 2126, 2127, 2128]) else (if j<3516 then [2129, 2130, 2131, 2132, 2133, 2134] else [2135, 2136, 2137, 2138, 2139, 2140, 2141, 2142, 2143, 2144, 2145])))))) else (if j<3546 then (if j<3531 then (if j<3524 then (if j<3520 then (if j<3518 then [2146, 2147, 2148, 2149, 2150, 2151, 2152, 2153, 2154, 2155, 2156, 2157, 2158, 2159, 2160, 2161] else (if j<3519 then [2162] else [2163, 2164, 2165, 2166])) else (if j<3522 then (if j<3521 then [2167, 2168, 2169, 2170, 2171, 2172, 2173] else [2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182]) else (if j<3523 then [2183, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198] else [2199, 2200, 2201, 2202, 2203, 2204, 2205, 2206, 2207, 2208, 2209, 2210, 2211, 2212, 2213, 2214, 2215, 2216, 2217, 2218, 2219, 2220]))) else (if j<3527 then (if j<3525 then [2221] else (if j<3526 then [2222, 2223] else [2224, 2225, 2226, 2227, 2228, 2229, 2230])) else (if j<3529 then (if j<3528 then [2231, 2232, 2233, 2234, 2235, 2236, 2237, 2238, 2239, 2240, 2241] else [2242, 2243, 2244, 2245, 2246, 2247, 2248, 2249, 2250, 2251, 2252]) else (if j<3530 then [2253, 2254, 2255, 2256, 2257, 2258, 2259, 2260, 2261, 2262] else [2263, 2264, 2265, 2266, 2267, 2268, 2269, 2270, 2271, 2272, 2273, 2274, 2275, 2276, 2277, 2278, 2279])))) else (if j<3538 then (if j<3534 then (if j<3532 then [2280, 2281, 2282, 2283, 2284, 2285, 2286, 2287, 2288, 2289, 2290, 2291, 2292, 2293, 2294, 2295, 2296, 2297, 2298, 2299, 2300, 2301, 2302, 2303] else (if j<3533 then [2304, 2305] else [2306, 2307, 2308, 2309, 2310, 2311, 2312])) else (if j<3536 then (if j<3535 then [2313, 2314, 2315, 2316, 2317, 2318, 2319, 2320, 2321, 2322, 2323] else [2324, 2325, 2326, 2327, 2328, 2329, 2330, 2331, 2332, 2333, 2334, 2335, 2336, 2337, 2338, 2339]) else (if j<3537 then [2340, 2341, 2342, 2343, 2344, 2345, 2346, 2347, 2348, 2349, 2350, 2351, 2352, 2353, 2354, 2355, 2356, 2357, 2358, 2359, 2360, 2361, 2362, 2363, 2364, 2365, 2366] else [2367, 2368, 2369, 2370, 2371, 2372, 2373, 2374, 2375, 2376, 2377, 2378, 2379, 2380, 2381, 2382, 2383, 2384, 2385, 2386, 2387, 2388, 2389, 2390, 2391, 2392, 2393, 2394, 2395, 2396, 2397, 2398, 2399, 2400, 2401, 2402]))) else (if j<3542 then (if j<3540 then (if j<3539 then [2403] else [2409]) else (if j<3541 then [2412] else [2427])) else (if j<3544 then (if j<3543 then [2428] else [2429, 2430]) else (if j<3545 then [2431, 2432, 2433, 2434] else [2435]))))) else (if j<3560 then (if j<3553 then (if j<3549 then (if j<3547 then [2436, 2437, 2438, 2439] else (if j<3548 then [2440, 2441, 2442, 2443, 2444, 2445, 2446] else [2464])) else (if j<3551 then (if j<3550 then [2465] else [2466]) else (if j<3552 then [2467, 2468] else [2469]))) else (if j<3556 then (if j<3554 then [2470, 2471, 2472, 2473] else (if j<3555 then [2474, 2475, 2476, 2477, 2478, 2479, 2480] else [2481])) else (if j<3558 then (if j<3557 then [2482, 2483] else [2484, 2485, 2486, 2487, 2488, 2489, 2490]) else (if j<3559 then [2491, 2492, 2493, 2494, 2495, 2496, 2497, 2498, 2499, 2500, 2501] else [2531])))) else (if j<3567 then (if j<3563 then (if j<3561 then [2537] else (if j<3562 then [2549] else [2567])) else (if j<3565 then (if j<3564 then [2568] else [2569, 2570]) else (if j<3566 then [2571, 2572, 2573, 2574] else [2584]))) else (if j<3571 then (if j<3569 then (if j<3568 then [2585, 2586, 2587, 2588] else [2589, 2590, 2591, 2592, 2593, 2594, 2595]) else (if j<3570 then [2613] else [2614, 2615, 2616, 2617])) else (if j<3573 then (if j<3572 then [2620, 2621, 2622, 2623, 2624, 2625, 2626] else [2655]) else (if j<3574 then [2656] else [2657]))))))) else (if j<3633 then (if j<3604 then (if j<3589 then (if j<3582 then (if j<3578 then (if j<3576 then [2658, 2659] else (if j<3577 then [2660] else [2661, 2662, 2663, 2664])) else (if j<3580 then (if j<3579 then [2665, 2666, 2667, 2668, 2669, 2670, 2671] else [2689]) else (if j<3581 then [2690, 2691] else [2692, 2693, 2694, 2695, 2696, 2697, 2698]))) else (if j<3585 then (if j<3583 then [2699, 2700, 2701, 2702, 2703, 2704, 2705, 2706, 2707, 2708, 2709] else (if j<3584 then [2740] else [2741, 2742])) else (if j<3587 then (if j<3586 then [2744, 2745, 2746, 2747, 2748, 2749, 2750] else [2754, 2755, 2756, 2757, 2758, 2759, 2760, 2761, 2762, 2763, 2764]) else (if j<3588 then [2812] else [2813])))) else (if j<3596 then (if j<3592 then (if j<3590 then [2814] else (if j<3591 then [2815, 2816] else [2817, 2818, 2819, 2820])) else (if j<3594 then (if j<3593 then [2821, 2822, 2823, 2824] else [2825, 2826, 2827]) else (if j<3595 then [2828, 2829, 2830, 2831, 2832, 2833] else [2834, 2835, 2836, 2837, 2838, 2839, 2840, 2841, 2842]))) else (if j<3600 then (if j<3598 then (if j<3597 then [2843] else [2844, 2845, 2846, 2847]) else (if j<3599 then [2848, 2849, 2850, 2851, 2852, 2853, 2854] else [2855, 2856, 2857, 2858, 2859, 2860, 2861])) else (if j<3602 then (if j<3601 then [2862, 2863, 2864, 2865, 2866, 2867] else [2868, 2869, 2870, 2871, 2872, 2873, 2874, 2875, 2876, 2877, 2878]) else (if j<3603 then [2879, 2880, 2881, 2882, 2883, 2884, 2885, 2886, 2887, 2888, 2889, 2890, 2891, 2892, 2893, 2894] else [2895]))))) else (if j<3618 then (if j<3611 then (if j<3607 then (if j<3605 then [2896, 2897, 2898, 2899] else (if j<3606 then [2900, 2901, 2902, 2903, 2904, 2905, 2906] else [2907, 2908, 2909, 2910, 2911, 2912, 2913, 2914, 2915])) else (if j<3609 then (if j<3608 then [2916, 2917, 2918, 2919, 2920, 2921, 2922, 2923, 2924, 2925, 2926, 2927, 2928, 2929, 2930, 2931] else [2932, 2933, 2934, 2935, 2936, 2937, 2938, 2939, 2940, 2941, 2942, 2943, 2944, 2945, 2946, 2947, 2948, 2949, 2950, 2951, 2952, 2953]) else (if j<3610 then [2954] else [2955]))) else (if j<3614 then (if j<3612 then [2956] else (if j<3613 then [2957, 2958] else [2959])) else (if j<3616 then (if j<3615 then [2960, 2961] else [2962]) else (if j<3617 then [2963, 2964, 2965, 2966] else [2967, 2968, 2969, 2970, 2971, 2972, 2973])))) else (if j<3625 then (if j<3621 then (if j<3619 then [2974, 2975, 2976, 2977] else (if j<3620 then [2978, 2979, 2980, 2981, 2982, 2983, 2984] else [2985])) else (if j<3623 then (if j<3622 then [2986, 2987, 2988, 2989, 2990, 2991] else [2992, 2993, 2994, 2995, 2996, 2997, 2998, 2999, 3000, 3001]) else (if j<3624 then [3002, 3003, 3004, 3005, 3006, 3007, 3008, 3009, 3010] else [3011, 3012, 3013, 3014, 3015, 3016, 3017, 3018, 3019, 3020, 3021, 3022, 3023, 3024, 3025, 3026]))) else (if j<3629 then (if j<3627 then (if j<3626 then [3027] else [3028, 3029]) else (if j<3628 then [3030, 3031, 3032, 3033, 3034, 3035, 3036] else [3037, 3038, 3039, 3040, 3041, 3042, 3043, 3044, 3045, 3046, 3047])) else (if j<3631 then (if j<3630 then [3048, 3049, 3050, 3051, 3052, 3053, 3054] else [3055, 3056, 3057, 3058, 3059, 3060, 3061, 3062, 3063, 3064, 3065]) else (if j<3632 then [3066, 3067] else [3068, 3069, 3070, 3071, 3072, 3073, 3074, 3075, 3076, 3077, 3078])))))) else (if j<3662 then (if j<3647 then (if j<3640 then (if j<3636 then (if j<3634 then [3079, 3080, 3081, 3082, 3083, 3084, 3085, 3086, 3087, 3088, 3089, 3090, 3091, 3092, 3093, 3094, 3095] else (if j<3635 then [3096, 3097, 3098, 3099, 3100, 3101, 3102, 3103, 3104, 3105, 3106, 3107, 3108, 3109, 3110, 3111] else [3112, 3113, 3114, 3115, 3116, 3117, 3118, 3119, 3120, 3121, 3122, 3123, 3124, 3125, 3126, 3127, 3128, 3129, 3130, 3131, 3132, 3133, 3134, 3135, 3136, 3137, 3138])) else (if j<3638 then (if j<3637 then [3139] else [3140, 3141]) else (if j<3639 then [3142, 3143, 3144, 3145, 3146, 3147, 3148] else [3149, 3150, 3151, 3152, 3153, 3154, 3155, 3156, 3157, 3158, 3159]))) else (if j<3643 then (if j<3641 then [3160, 3161, 3162] else (if j<3642 then [3163, 3164, 3165, 3166, 3167, 3168, 3169, 3170, 3171, 3172, 3173, 3174, 3175, 3176, 3177, 3178] else [3179, 3180, 3181, 3182, 3183, 3184, 3185, 3186, 3187, 3188, 3189, 3190, 3191, 3192, 3193, 3194, 3195, 3196, 3197, 3198, 3199, 3200, 3201, 3202])) else (if j<3645 then (if j<3644 then [3203, 3204, 3205, 3206, 3207, 3208, 3209, 3210, 3211, 3212, 3213, 3214, 3215, 3216, 3217, 3218, 3219, 3220, 3221, 3222, 3223, 3224] else [3225, 3226, 3227, 3228, 3229, 3230, 3231, 3232, 3233, 3234, 3235, 3236, 3237, 3238, 3239, 3240, 3241, 3242, 3243, 3244, 3245, 3246, 3247, 3248, 3249, 3250, 3251, 3252, 3253, 3254, 3255, 3256, 3257, 3258, 3259, 3260]) else (if j<3646 then [3261] else [3262])))) else (if j<3654 then (if j<3650 then (if j<3648 then [3263] else (if j<3649 then [3264] else [3265, 3266])) else (if j<3652 then (if j<3651 then [3267, 3268] else [3269]) else (if j<3653 then [3270, 3271] else [3272, 3273, 3274]))) else (if j<3658 then (if j<3656 then (if j<3655 then [3275] else [3276, 3277, 3278, 3279]) else (if j<3657 then [3280, 3281, 3282, 3283, 3284, 3285, 3286] else [3287, 3288, 3289, 3290, 3291, 3292, 3293])) else (if j<3660 then (if j<3659 then [3294, 3295, 3296, 3297] else [3298, 3299, 3300, 3301, 3302, 3303, 3304]) else (if j<3661 then [3305, 3306, 3307, 3308, 3309, 3310, 3311, 3312, 3313, 3314] else [3315]))))) else (if j<3676 then (if j<3669 then (if j<3665 then (if j<3663 then [3316, 3317, 3318, 3319] else (if j<3664 then [3320, 3321, 3322, 3323, 3324, 3325, 3326] else [3327, 3328, 3329, 3330, 3331, 3332, 3333, 3334, 3335])) else (if j<3667 then (if j<3666 then [3336, 3337, 3338, 3339, 3340, 3341, 3342, 3343, 3344, 3345, 3346, 3347, 3348, 3349, 3350, 3351] else [3352, 3353, 3354, 3355, 3356, 3357, 3358, 3359, 3360, 3361, 3362, 3363, 3364, 3365, 3366, 3367, 3368, 3369, 3370, 3371, 3372, 3373]) else (if j<3668 then [3374] else [3375, 3376]))) else (if j<3672 then (if j<3670 then [3377, 3378, 3379, 3380, 3381, 3382, 3383] else (if j<3671 then [3384, 3385, 3386, 3387, 3388, 3389, 3390, 3391, 3392, 3393, 3394] else [3395, 3396, 3397, 3398, 3399, 3400, 3401, 3402, 3403, 3404, 3405])) else (if j<3674 then (if j<3673 then [3406, 3407, 3408, 3409, 3410, 3411, 3412] else [3413, 3414, 3415, 3416, 3417, 3418, 3419, 3420, 3421, 3422, 3423]) else (if j<3675 then [3424, 3425, 3426, 3427, 3428, 3429, 3430, 3431, 3432, 3433, 3434, 3435, 3436, 3437, 3438] else [3439, 3440])))) else (if j<3683 then (if j<3679 then (if j<3677 then [3441, 3442, 3443, 3444, 3445, 3446, 3447] else (if j<3678 then [3448, 3449, 3450, 3451, 3452, 3453, 3454, 3455, 3456, 3457, 3458] else [3459, 3460, 3461, 3462, 3463, 3464, 3465, 3466, 3467, 3468, 3469, 3470, 3471, 3472, 3473, 3474])) else (if j<3681 then (if j<3680 then [3475, 3476, 3477, 3478, 3479, 3480, 3481, 3482, 3483, 3484, 3485, 3486, 3487, 3488, 3489, 3490, 3491, 3492, 3493, 3494, 3495, 3496, 3497, 3498, 3499, 3500, 3501] else [3502, 3503, 3504, 3505, 3506, 3507, 3508, 3509, 3510, 3511, 3512, 3513, 3514, 3515, 3516, 3517, 3518, 3519, 3520, 3521, 3522, 3523, 3524, 3525, 3526, 3527, 3528, 3529, 3530, 3531, 3532, 3533, 3534, 3535, 3536, 3537]) else (if j<3682 then [3538] else [3539, 3540]))) else (if j<3687 then (if j<3685 then (if j<3684 then [3541, 3542, 3543, 3544, 3545, 3546, 3547] else [3548, 3549, 3550, 3551, 3552, 3553, 3554, 3555, 3556, 3557, 3558]) else (if j<3686 then [3559, 3560, 3561] else [3562, 3563, 3564, 3565, 3566, 3567, 3568, 3569, 3570, 3571])) else (if j<3689 then (if j<3688 then [3572, 3573, 3574, 3575, 3576, 3577, 3578, 3579, 3580, 3581, 3582, 3583, 3584, 3585, 3586] else [3587, 3588, 3589, 3590, 3591, 3592, 3593, 3594, 3595, 3596, 3597, 3598, 3599, 3600, 3601, 3602, 3603, 3604, 3605, 3606, 3607, 3608]) else (if j<3690 then [3609, 3610, 3611, 3612, 3613, 3614, 3615, 3616, 3617, 3618, 3619, 3620, 3621, 3622, 3623, 3624, 3625, 3626, 3627, 3628, 3629, 3630, 3631, 3632, 3633, 3634, 3635, 3636, 3637, 3638, 3639, 3640, 3641, 3642, 3643, 3644] else [3645, 3646, 3647, 3648, 3649, 3650, 3651, 3652, 3653, 3654, 3655, 3656, 3657, 3658, 3659, 3660, 3661, 3662, 3663, 3664, 3665, 3666, 3667, 3668, 3669, 3670, 3671, 3672, 3673, 3674, 3675, 3676, 3677, 3678, 3679, 3680, 3681, 3682, 3683, 3684, 3685, 3686, 3687, 3688, 3689, 3690]))))))))))))
def vectorClass (i : Fin 3691) : ℕ :=
  let j := i.val
  (if j<1845 then (if j<922 then (if j<461 then (if j<230 then (if j<115 then (if j<57 then (if j<28 then (if j<14 then (if j<7 then (if j<3 then (if j<1 then 0 else (if j<2 then 1 else 2)) else (if j<5 then (if j<4 then 3 else 2) else (if j<6 then 4 else 5))) else (if j<10 then (if j<8 then 3 else (if j<9 then 5 else 6)) else (if j<12 then (if j<11 then 2 else 4) else (if j<13 then 7 else 8)))) else (if j<21 then (if j<17 then (if j<15 then 5 else (if j<16 then 9 else 10)) else (if j<19 then (if j<18 then 3 else 5) else (if j<20 then 8 else 6))) else (if j<24 then (if j<22 then 10 else (if j<23 then 11 else 2)) else (if j<26 then (if j<25 then 4 else 7) else (if j<27 then 12 else 13))))) else (if j<42 then (if j<35 then (if j<31 then (if j<29 then 8 else (if j<30 then 14 else 15)) else (if j<33 then (if j<32 then 5 else 9) else (if j<34 then 14 else 10))) else (if j<38 then (if j<36 then 16 else (if j<37 then 17 else 3)) else (if j<40 then (if j<39 then 5 else 8) else (if j<41 then 13 else 6)))) else (if j<49 then (if j<45 then (if j<43 then 10 else (if j<44 then 15 else 11)) else (if j<47 then (if j<46 then 17 else 18) else 1)) else (if j<53 then (if j<51 then (if j<50 then 2 else 1) else (if j<52 then 2 else 3)) else (if j<55 then (if j<54 then 1 else 2) else (if j<56 then 1 else 2)))))) else (if j<86 then (if j<71 then (if j<64 then (if j<60 then (if j<58 then 2 else (if j<59 then 4 else 1)) else (if j<62 then (if j<61 then 2 else 3) else (if j<63 then 2 else 4))) else (if j<67 then (if j<65 then 5 else (if j<66 then 1 else 2)) else (if j<69 then (if j<68 then 3 else 1) else 2))) else (if j<78 then (if j<74 then (if j<72 then 4 else (if j<73 then 3 else 5)) else (if j<76 then (if j<75 then 1 else 2) else (if j<77 then 3 else 2))) else (if j<82 then (if j<80 then (if j<79 then 4 else 5) else (if j<81 then 3 else 5)) else (if j<84 then (if j<83 then 6 else 1) else (if j<85 then 2 else 1))))) else (if j<100 then (if j<93 then (if j<89 then (if j<87 then 2 else (if j<88 then 2 else 4)) else (if j<91 then 1 else (if j<92 then 2 else 4))) else (if j<96 then (if j<94 then 1 else (if j<95 then 4 else 7)) else (if j<98 then 1 else (if j<99 then 1 else 2)))) else (if j<107 then (if j<103 then (if j<101 then 4 else (if j<102 then 5 else 1)) else (if j<105 then (if j<104 then 4 else 7) else (if j<106 then 8 else 1))) else (if j<111 then (if j<109 then (if j<108 then 2 else 3) else (if j<110 then 2 else 4)) else (if j<113 then (if j<112 then 5 else 1) else (if j<114 then 1 else 2))))))) else (if j<172 then (if j<143 then (if j<129 then (if j<122 then (if j<118 then (if j<116 then 4 else (if j<117 then 3 else 5)) else (if j<120 then (if j<119 then 1 else 4) else (if j<121 then 7 else 5))) else (if j<125 then (if j<123 then 9 else 1) else (if j<127 then (if j<126 then 1 else 2) else (if j<128 then 4 else 5)))) else (if j<136 then (if j<132 then (if j<130 then 3 else (if j<131 then 5 else 6)) else (if j<134 then (if j<133 then 1 else 4) else (if j<135 then 7 else 8))) else (if j<139 then (if j<137 then 5 else (if j<138 then 9 else 10)) else (if j<141 then (if j<140 then 1 else 2) else (if j<142 then 3 else 1))))) else (if j<157 then (if j<150 then (if j<146 then (if j<144 then 2 else (if j<145 then 2 else 4)) else (if j<148 then (if j<147 then 3 else 5) else 1)) else (if j<153 then (if j<151 then 2 else (if j<152 then 4 else 1)) else (if j<155 then (if j<154 then 4 else 7) else (if j<156 then 1 else 5)))) else (if j<164 then (if j<160 then (if j<158 then 8 else (if j<159 then 1 else 2)) else (if j<162 then (if j<161 then 3 else 2) else (if j<163 then 4 else 5))) else (if j<168 then (if j<166 then (if j<165 then 3 else 5) else (if j<167 then 6 else 1)) else (if j<170 then (if j<169 then 1 else 2) else (if j<171 then 4 else 3)))))) else (if j<201 then (if j<186 then (if j<179 then (if j<175 then (if j<173 then 5 else (if j<174 then 1 else 4)) else (if j<177 then (if j<176 then 7 else 5) else (if j<178 then 9 else 1))) else (if j<182 then (if j<180 then 5 else (if j<181 then 8 else 6)) else (if j<184 then (if j<183 then 10 else 1) else 1))) else (if j<193 then (if j<189 then (if j<187 then 2 else 4) else (if j<191 then (if j<190 then 3 else 5) else (if j<192 then 6 else 1))) else (if j<197 then (if j<195 then (if j<194 then 4 else 7) else (if j<196 then 7 else 5)) else (if j<199 then (if j<198 then 9 else 10) else (if j<200 then 1 else 4))))) else (if j<215 then (if j<208 then (if j<204 then (if j<202 then 7 else (if j<203 then 6 else 10)) else (if j<206 then (if j<205 then 11 else 1) else (if j<207 then 2 else 1))) else (if j<211 then (if j<209 then 2 else (if j<210 then 2 else 4)) else (if j<213 then 1 else (if j<214 then 2 else 4)))) else (if j<222 then (if j<218 then (if j<216 then 1 else (if j<217 then 4 else 7)) else (if j<220 then 1 else (if j<221 then 1 else 19))) else (if j<226 then (if j<224 then (if j<223 then 1 else 4) else (if j<225 then 7 else 1)) else (if j<228 then (if j<227 then 19 else 7) else (if j<229 then 12 else 1)))))))) else (if j<345 then (if j<287 then (if j<258 then (if j<244 then (if j<237 then (if j<233 then 1 else (if j<235 then (if j<234 then 19 else 20) else (if j<236 then 1 else 4))) else (if j<240 then (if j<238 then 7 else (if j<239 then 8 else 1)) else (if j<242 then (if j<241 then 19 else 7) else (if j<243 then 12 else 13)))) else (if j<251 then (if j<247 then 1 else (if j<249 then (if j<248 then 2 else 4) else (if j<250 then 5 else 1))) else (if j<254 then (if j<252 then 4 else (if j<253 then 7 else 8)) else (if j<256 then 1 else (if j<257 then 1 else 19))))) else (if j<272 then (if j<265 then (if j<261 then (if j<259 then 1 else (if j<260 then 19 else 1)) else (if j<263 then (if j<262 then 4 else 7) else (if j<264 then 5 else 9))) else (if j<268 then (if j<266 then 1 else (if j<267 then 19 else 7)) else (if j<270 then (if j<269 then 12 else 8) else (if j<271 then 14 else 1)))) else (if j<279 then (if j<275 then 1 else (if j<277 then (if j<276 then 19 else 20) else (if j<278 then 1 else 19))) else (if j<283 then (if j<281 then (if j<280 then 20 else 1) else (if j<282 then 4 else 7)) else (if j<285 then (if j<284 then 8 else 5) else (if j<286 then 9 else 10)))))) else (if j<316 then (if j<301 then (if j<294 then (if j<290 then (if j<288 then 1 else (if j<289 then 19 else 7)) else (if j<292 then (if j<291 then 12 else 13) else (if j<293 then 8 else 14))) else (if j<297 then (if j<295 then 15 else (if j<296 then 1 else 2)) else (if j<299 then (if j<298 then 3 else 2) else (if j<300 then 4 else 5)))) else (if j<308 then (if j<304 then (if j<302 then 1 else (if j<303 then 1 else 2)) else (if j<306 then (if j<305 then 4 else 3) else (if j<307 then 5 else 1))) else (if j<312 then (if j<310 then (if j<309 then 4 else 7) else (if j<311 then 5 else 9)) else (if j<314 then 1 else (if j<315 then 1 else 19))))) else (if j<330 then (if j<323 then (if j<319 then (if j<317 then 1 else (if j<318 then 4 else 7)) else (if j<321 then (if j<320 then 1 else 5) else (if j<322 then 8 else 1))) else (if j<326 then (if j<324 then 19 else (if j<325 then 7 else 12)) else (if j<328 then (if j<327 then 19 else 9) else (if j<329 then 14 else 1)))) else (if j<337 then (if j<333 then (if j<331 then 1 else (if j<332 then 1 else 2)) else (if j<335 then (if j<334 then 4 else 5) else (if j<336 then 3 else 5))) else (if j<341 then (if j<339 then (if j<338 then 6 else 1) else (if j<340 then 4 else 7)) else (if j<343 then (if j<342 then 8 else 5) else (if j<344 then 9 else 10))))))) else (if j<403 then (if j<374 then (if j<359 then (if j<352 then (if j<348 then 1 else (if j<350 then (if j<349 then 19 else 1) else (if j<351 then 19 else 1))) else (if j<355 then (if j<353 then 4 else (if j<354 then 7 else 5)) else (if j<357 then (if j<356 then 9 else 1) else (if j<358 then 5 else 8)))) else (if j<366 then (if j<362 then (if j<360 then 6 else (if j<361 then 10 else 1)) else (if j<364 then (if j<363 then 19 else 7) else (if j<365 then 12 else 8))) else (if j<370 then (if j<368 then (if j<367 then 14 else 19) else (if j<369 then 9 else 14)) else (if j<372 then (if j<371 then 10 else 16) else 1)))) else (if j<388 then (if j<381 then (if j<377 then (if j<375 then 1 else (if j<376 then 1 else 19)) else (if j<379 then (if j<378 then 19 else 1) else (if j<380 then 19 else 20))) else (if j<384 then (if j<382 then 1 else (if j<383 then 4 else 7)) else (if j<386 then (if j<385 then 7 else 5) else (if j<387 then 9 else 10)))) else (if j<395 then (if j<391 then (if j<389 then 1 else (if j<390 then 4 else 7)) else (if j<393 then (if j<392 then 6 else 10) else (if j<394 then 11 else 1))) else (if j<399 then (if j<397 then (if j<396 then 19 else 7) else 12) else (if j<401 then (if j<400 then 8 else 14) else (if j<402 then 15 else 19)))))) else (if j<432 then (if j<417 then (if j<410 then (if j<406 then (if j<404 then 7 else (if j<405 then 12 else 10)) else (if j<408 then (if j<407 then 16 else 17) else (if j<409 then 1 else 2))) else (if j<413 then (if j<411 then 3 else (if j<412 then 1 else 2)) else (if j<415 then (if j<414 then 2 else 4) else (if j<416 then 3 else 5)))) else (if j<424 then (if j<420 then (if j<418 then 1 else (if j<419 then 1 else 2)) else (if j<422 then (if j<421 then 4 else 1) else (if j<423 then 4 else 7))) else (if j<428 then (if j<426 then (if j<425 then 1 else 5) else (if j<427 then 8 else 1)) else (if j<430 then 1 else (if j<431 then 19 else 1))))) else (if j<446 then (if j<439 then (if j<435 then (if j<433 then 4 else (if j<434 then 7 else 1)) else (if j<437 then (if j<436 then 19 else 7) else (if j<438 then 12 else 1))) else (if j<442 then (if j<440 then 20 else (if j<441 then 8 else 13)) else (if j<444 then (if j<443 then 1 else 2) else (if j<445 then 3 else 2)))) else (if j<453 then (if j<449 then (if j<447 then 4 else (if j<448 then 5 else 3)) else (if j<451 then (if j<450 then 5 else 6) else 1)) else (if j<457 then (if j<455 then (if j<454 then 2 else 4) else (if j<456 then 3 else 5)) else (if j<459 then (if j<458 then 1 else 4) else (if j<460 then 7 else 5))))))))) else (if j<691 then (if j<576 then (if j<518 then (if j<489 then (if j<475 then (if j<468 then (if j<464 then (if j<462 then 9 else (if j<463 then 1 else 5)) else (if j<466 then (if j<465 then 8 else 6) else (if j<467 then 10 else 1))) else (if j<471 then (if j<469 then 1 else (if j<470 then 1 else 19)) else (if j<473 then (if j<472 then 1 else 4) else (if j<474 then 7 else 1)))) else (if j<482 then (if j<478 then (if j<476 then 5 else (if j<477 then 8 else 1)) else (if j<480 then (if j<479 then 19 else 7) else (if j<481 then 12 else 19))) else (if j<485 then (if j<483 then 9 else (if j<484 then 14 else 1)) else (if j<487 then (if j<486 then 20 else 8) else (if j<488 then 13 else 20))))) else (if j<503 then (if j<496 then (if j<492 then (if j<490 then 10 else (if j<491 then 15 else 1)) else (if j<494 then 1 else (if j<495 then 2 else 4))) else (if j<499 then (if j<497 then 4 else (if j<498 then 3 else 5)) else (if j<501 then (if j<500 then 6 else 1) else (if j<502 then 4 else 7)))) else (if j<510 then (if j<506 then (if j<504 then 7 else (if j<505 then 5 else 9)) else (if j<508 then (if j<507 then 10 else 1) else (if j<509 then 4 else 7))) else (if j<514 then (if j<512 then (if j<511 then 6 else 10) else (if j<513 then 11 else 1)) else (if j<516 then 1 else (if j<517 then 19 else 1)))))) else (if j<547 then (if j<532 then (if j<525 then (if j<521 then (if j<519 then 19 else (if j<520 then 1 else 4)) else (if j<523 then (if j<522 then 7 else 4) else (if j<524 then 7 else 1))) else (if j<528 then (if j<526 then 5 else (if j<527 then 8 else 6)) else (if j<530 then (if j<529 then 10 else 1) else (if j<531 then 19 else 7)))) else (if j<539 then (if j<535 then (if j<533 then 12 else (if j<534 then 7 else 12)) else (if j<537 then (if j<536 then 19 else 9) else (if j<538 then 14 else 10))) else (if j<543 then (if j<541 then (if j<540 then 16 else 1) else (if j<542 then 19 else 7)) else (if j<545 then (if j<544 then 12 else 20) else (if j<546 then 10 else 15))))) else (if j<561 then (if j<554 then (if j<550 then (if j<548 then 11 else (if j<549 then 17 else 1)) else (if j<552 then 1 else (if j<553 then 1 else 19))) else (if j<557 then (if j<555 then 19 else (if j<556 then 1 else 19)) else (if j<559 then (if j<558 then 20 else 1) else (if j<560 then 4 else 7)))) else (if j<568 then (if j<564 then (if j<562 then 7 else (if j<563 then 4 else 7)) else (if j<566 then (if j<565 then 21 else 1) else (if j<567 then 4 else 7))) else (if j<572 then (if j<570 then (if j<569 then 6 else 10) else (if j<571 then 11 else 1)) else (if j<574 then (if j<573 then 19 else 7) else 12)))))) else (if j<633 then (if j<604 then (if j<590 then (if j<583 then (if j<579 then (if j<577 then 7 else (if j<578 then 12 else 22)) else (if j<581 then (if j<580 then 19 else 7) else (if j<582 then 12 else 10))) else (if j<586 then (if j<584 then 16 else (if j<585 then 17 else 1)) else (if j<588 then (if j<587 then 19 else 7) else (if j<589 then 12 else 20)))) else (if j<597 then (if j<593 then (if j<591 then 21 else (if j<592 then 22 else 11)) else (if j<595 then (if j<594 then 17 else 18) else 1)) else (if j<600 then (if j<598 then 1 else (if j<599 then 2 else 1)) else (if j<602 then (if j<601 then 1 else 2) else (if j<603 then 1 else 2))))) else (if j<618 then (if j<611 then (if j<607 then (if j<605 then 3 else 1) else (if j<609 then (if j<608 then 2 else 1) else (if j<610 then 1 else 2))) else (if j<614 then (if j<612 then 1 else (if j<613 then 2 else 1)) else (if j<616 then 2 else (if j<617 then 4 else 1)))) else (if j<625 then (if j<621 then (if j<619 then 1 else (if j<620 then 2 else 1)) else (if j<623 then (if j<622 then 2 else 3) else (if j<624 then 1 else 2))) else (if j<629 then (if j<627 then (if j<626 then 1 else 2) else (if j<628 then 2 else 4)) else (if j<631 then (if j<630 then 1 else 2) else (if j<632 then 3 else 2)))))) else (if j<662 then (if j<647 then (if j<640 then (if j<636 then (if j<634 then 4 else (if j<635 then 5 else 1)) else (if j<638 then (if j<637 then 1 else 2) else (if j<639 then 1 else 2))) else (if j<643 then (if j<641 then 3 else 1) else (if j<645 then (if j<644 then 2 else 1) else (if j<646 then 2 else 1)))) else (if j<654 then (if j<650 then (if j<648 then 2 else (if j<649 then 2 else 4)) else (if j<652 then (if j<651 then 1 else 2) else (if j<653 then 3 else 1))) else (if j<658 then (if j<656 then 2 else (if j<657 then 4 else 3)) else (if j<660 then (if j<659 then 5 else 1) else (if j<661 then 1 else 2))))) else (if j<676 then (if j<669 then (if j<665 then (if j<663 then 1 else (if j<664 then 2 else 3)) else (if j<667 then (if j<666 then 1 else 2) else (if j<668 then 1 else 2))) else (if j<672 then (if j<670 then 2 else (if j<671 then 4 else 1)) else (if j<674 then (if j<673 then 2 else 3) else (if j<675 then 2 else 4)))) else (if j<683 then (if j<679 then (if j<677 then 5 else (if j<678 then 1 else 2)) else (if j<681 then (if j<680 then 3 else 1) else 2)) else (if j<687 then (if j<685 then (if j<684 then 4 else 3) else (if j<686 then 5 else 1)) else (if j<689 then (if j<688 then 2 else 3) else (if j<690 then 2 else 4)))))))) else (if j<806 then (if j<748 then (if j<719 then (if j<705 then (if j<698 then (if j<694 then (if j<692 then 5 else (if j<693 then 3 else 5)) else (if j<696 then (if j<695 then 6 else 1) else (if j<697 then 1 else 2))) else (if j<701 then (if j<699 then 1 else (if j<700 then 1 else 2)) else (if j<703 then (if j<702 then 1 else 2) else (if j<704 then 1 else 2)))) else (if j<712 then (if j<708 then (if j<706 then 2 else (if j<707 then 4 else 1)) else (if j<710 then 1 else (if j<711 then 2 else 1))) else (if j<715 then (if j<713 then 2 else (if j<714 then 2 else 4)) else (if j<717 then 1 else 2)))) else (if j<733 then (if j<726 then (if j<722 then (if j<720 then 4 else 1) else (if j<724 then (if j<723 then 2 else 4) else (if j<725 then 1 else 4))) else (if j<729 then (if j<727 then 7 else 1) else (if j<731 then 1 else (if j<732 then 2 else 1)))) else (if j<740 then (if j<736 then (if j<734 then 2 else (if j<735 then 2 else 4)) else (if j<738 then (if j<737 then 1 else 2) else (if j<739 then 3 else 2))) else (if j<744 then (if j<742 then (if j<741 then 4 else 5) else 1) else (if j<746 then 2 else (if j<747 then 4 else 1)))))) else (if j<777 then (if j<762 then (if j<755 then (if j<751 then (if j<749 then 1 else (if j<750 then 2 else 4)) else (if j<753 then (if j<752 then 1 else 4) else (if j<754 then 7 else 1))) else (if j<758 then (if j<756 then 1 else (if j<757 then 1 else 2)) else (if j<760 then (if j<759 then 4 else 5) else (if j<761 then 1 else 4)))) else (if j<769 then (if j<765 then (if j<763 then 7 else (if j<764 then 8 else 1)) else (if j<767 then (if j<766 then 1 else 2) else (if j<768 then 1 else 2))) else (if j<773 then (if j<771 then (if j<770 then 3 else 1) else (if j<772 then 2 else 1)) else (if j<775 then 2 else (if j<776 then 4 else 1))))) else (if j<791 then (if j<784 then (if j<780 then (if j<778 then 2 else (if j<779 then 3 else 2)) else (if j<782 then (if j<781 then 4 else 5) else 1)) else (if j<787 then (if j<785 then 1 else (if j<786 then 2 else 1)) else (if j<789 then 2 else (if j<790 then 4 else 1)))) else (if j<798 then (if j<794 then (if j<792 then 2 else (if j<793 then 3 else 1)) else (if j<796 then 2 else (if j<797 then 4 else 3))) else (if j<802 then (if j<800 then (if j<799 then 5 else 1) else (if j<801 then 1 else 2)) else (if j<804 then (if j<803 then 2 else 4) else 1)))))) else (if j<864 then (if j<835 then (if j<820 then (if j<813 then (if j<809 then (if j<807 then 2 else (if j<808 then 4 else 1)) else (if j<811 then (if j<810 then 4 else 7) else (if j<812 then 1 else 2))) else (if j<816 then (if j<814 then 3 else (if j<815 then 2 else 4)) else (if j<818 then (if j<817 then 5 else 1) else (if j<819 then 1 else 2)))) else (if j<827 then (if j<823 then (if j<821 then 4 else (if j<822 then 3 else 5)) else (if j<825 then (if j<824 then 1 else 4) else (if j<826 then 7 else 5))) else (if j<831 then (if j<829 then (if j<828 then 9 else 1) else 1) else (if j<833 then (if j<832 then 1 else 2) else (if j<834 then 1 else 2))))) else (if j<849 then (if j<842 then (if j<838 then (if j<836 then 2 else (if j<837 then 4 else 1)) else (if j<840 then (if j<839 then 2 else 3) else (if j<841 then 2 else 4))) else (if j<845 then (if j<843 then 5 else (if j<844 then 1 else 2)) else (if j<847 then (if j<846 then 3 else 1) else 2))) else (if j<856 then (if j<852 then (if j<850 then 4 else (if j<851 then 3 else 5)) else (if j<854 then (if j<853 then 1 else 2) else (if j<855 then 3 else 2))) else (if j<860 then (if j<858 then (if j<857 then 4 else 5) else (if j<859 then 3 else 5)) else (if j<862 then (if j<861 then 6 else 1) else (if j<863 then 1 else 2)))))) else (if j<893 then (if j<878 then (if j<871 then (if j<867 then (if j<865 then 2 else (if j<866 then 4 else 1)) else (if j<869 then (if j<868 then 1 else 2) else (if j<870 then 4 else 1))) else (if j<874 then (if j<872 then 4 else (if j<873 then 7 else 1)) else (if j<876 then 1 else (if j<877 then 2 else 4)))) else (if j<885 then (if j<881 then (if j<879 then 5 else (if j<880 then 1 else 4)) else (if j<883 then (if j<882 then 7 else 8) else (if j<884 then 1 else 2))) else (if j<889 then (if j<887 then (if j<886 then 3 else 2) else (if j<888 then 4 else 5)) else (if j<891 then 1 else (if j<892 then 2 else 4))))) else (if j<907 then (if j<900 then (if j<896 then (if j<894 then 3 else (if j<895 then 5 else 1)) else (if j<898 then (if j<897 then 4 else 7) else (if j<899 then 5 else 9))) else (if j<903 then 1 else (if j<905 then (if j<904 then 2 else 4) else (if j<906 then 5 else 3)))) else (if j<914 then (if j<910 then (if j<908 then 5 else (if j<909 then 6 else 1)) else (if j<912 then (if j<911 then 4 else 7) else (if j<913 then 8 else 5))) else (if j<918 then (if j<916 then (if j<915 then 9 else 10) else 1) else (if j<920 then (if j<919 then 2 else 1) else (if j<921 then 2 else 3)))))))))) else (if j<1383 then (if j<1152 then (if j<1037 then (if j<979 then (if j<950 then (if j<936 then (if j<929 then (if j<925 then (if j<923 then 1 else (if j<924 then 1 else 2)) else (if j<927 then (if j<926 then 1 else 2) else (if j<928 then 1 else 2))) else (if j<932 then (if j<930 then 2 else (if j<931 then 4 else 1)) else (if j<934 then (if j<933 then 2 else 3) else (if j<935 then 1 else 2)))) else (if j<943 then (if j<939 then (if j<937 then 2 else (if j<938 then 4 else 3)) else (if j<941 then (if j<940 then 5 else 1) else 1)) else (if j<946 then (if j<944 then 2 else (if j<945 then 1 else 2)) else (if j<948 then (if j<947 then 2 else 4) else 1)))) else (if j<964 then (if j<957 then (if j<953 then (if j<951 then 2 else (if j<952 then 2 else 4)) else (if j<955 then 1 else (if j<956 then 2 else 4))) else (if j<960 then (if j<958 then 1 else (if j<959 then 4 else 7)) else (if j<962 then 1 else 2))) else (if j<971 then (if j<967 then (if j<965 then 4 else (if j<966 then 3 else 5)) else (if j<969 then 1 else (if j<970 then 2 else 4))) else (if j<975 then (if j<973 then (if j<972 then 1 else 4) else (if j<974 then 7 else 1)) else (if j<977 then (if j<976 then 5 else 8) else 1))))) else (if j<1008 then (if j<993 then (if j<986 then (if j<982 then (if j<980 then 2 else (if j<981 then 1 else 2)) else (if j<984 then (if j<983 then 3 else 1) else (if j<985 then 2 else 1))) else (if j<989 then (if j<987 then 2 else (if j<988 then 2 else 4)) else (if j<991 then (if j<990 then 1 else 2) else (if j<992 then 3 else 2)))) else (if j<1000 then (if j<996 then (if j<994 then 4 else (if j<995 then 5 else 1)) else (if j<998 then (if j<997 then 2 else 3) else (if j<999 then 1 else 2))) else (if j<1004 then (if j<1002 then (if j<1001 then 2 else 4) else (if j<1003 then 3 else 5)) else (if j<1006 then (if j<1005 then 1 else 2) else (if j<1007 then 3 else 2))))) else (if j<1022 then (if j<1015 then (if j<1011 then (if j<1009 then 4 else (if j<1010 then 5 else 3)) else (if j<1013 then (if j<1012 then 5 else 6) else 1)) else (if j<1018 then (if j<1016 then 1 else (if j<1017 then 2 else 1)) else (if j<1020 then 2 else (if j<1021 then 4 else 1)))) else (if j<1029 then (if j<1025 then (if j<1023 then 2 else (if j<1024 then 3 else 1)) else (if j<1027 then 2 else (if j<1028 then 4 else 3))) else (if j<1033 then (if j<1031 then (if j<1030 then 5 else 1) else (if j<1032 then 1 else 2)) else (if j<1035 then (if j<1034 then 2 else 4) else 1)))))) else (if j<1094 then (if j<1065 then (if j<1051 then (if j<1044 then (if j<1040 then (if j<1038 then 2 else (if j<1039 then 4 else 1)) else (if j<1042 then (if j<1041 then 4 else 7) else (if j<1043 then 1 else 2))) else (if j<1047 then (if j<1045 then 3 else (if j<1046 then 2 else 4)) else (if j<1049 then (if j<1048 then 5 else 1) else (if j<1050 then 1 else 2)))) else (if j<1058 then (if j<1054 then (if j<1052 then 4 else (if j<1053 then 3 else 5)) else (if j<1056 then (if j<1055 then 1 else 4) else (if j<1057 then 7 else 5))) else (if j<1061 then (if j<1059 then 9 else 1) else (if j<1063 then 2 else (if j<1064 then 4 else 3))))) else (if j<1079 then (if j<1072 then (if j<1068 then (if j<1066 then 5 else 1) else (if j<1070 then (if j<1069 then 2 else 4) else (if j<1071 then 1 else 4))) else (if j<1075 then (if j<1073 then 7 else (if j<1074 then 1 else 5)) else (if j<1077 then (if j<1076 then 8 else 1) else (if j<1078 then 2 else 3)))) else (if j<1086 then (if j<1082 then (if j<1080 then 2 else (if j<1081 then 4 else 5)) else (if j<1084 then (if j<1083 then 3 else 5) else (if j<1085 then 6 else 1))) else (if j<1090 then (if j<1088 then (if j<1087 then 1 else 2) else (if j<1089 then 4 else 3)) else (if j<1092 then (if j<1091 then 5 else 1) else (if j<1093 then 4 else 7)))))) else (if j<1123 then (if j<1108 then (if j<1101 then (if j<1097 then (if j<1095 then 5 else (if j<1096 then 9 else 1)) else (if j<1099 then (if j<1098 then 5 else 8) else (if j<1100 then 6 else 10))) else (if j<1104 then 1 else (if j<1106 then (if j<1105 then 1 else 2) else (if j<1107 then 1 else 2)))) else (if j<1115 then (if j<1111 then (if j<1109 then 2 else (if j<1110 then 4 else 1)) else (if j<1113 then 2 else (if j<1114 then 4 else 1))) else (if j<1119 then (if j<1117 then (if j<1116 then 2 else 3) else (if j<1118 then 1 else 2)) else (if j<1121 then (if j<1120 then 2 else 4) else (if j<1122 then 3 else 5))))) else (if j<1137 then (if j<1130 then (if j<1126 then (if j<1124 then 1 else (if j<1125 then 2 else 3)) else (if j<1128 then (if j<1127 then 2 else 4) else (if j<1129 then 5 else 3))) else (if j<1133 then (if j<1131 then 5 else (if j<1132 then 6 else 1)) else (if j<1135 then (if j<1134 then 1 else 2) else (if j<1136 then 2 else 4)))) else (if j<1144 then (if j<1140 then (if j<1138 then 1 else (if j<1139 then 1 else 2)) else (if j<1142 then (if j<1141 then 4 else 1) else (if j<1143 then 4 else 7))) else (if j<1148 then (if j<1146 then 1 else (if j<1147 then 2 else 4)) else (if j<1150 then (if j<1149 then 1 else 4) else (if j<1151 then 7 else 1)))))))) else (if j<1267 then (if j<1209 then (if j<1180 then (if j<1166 then (if j<1159 then (if j<1155 then (if j<1153 then 2 else (if j<1154 then 3 else 2)) else (if j<1157 then (if j<1156 then 4 else 5) else 1)) else (if j<1162 then (if j<1160 then 2 else (if j<1161 then 4 else 3)) else (if j<1164 then (if j<1163 then 5 else 1) else (if j<1165 then 4 else 7)))) else (if j<1173 then (if j<1169 then (if j<1167 then 5 else (if j<1168 then 9 else 1)) else (if j<1171 then 1 else (if j<1172 then 2 else 4))) else (if j<1176 then (if j<1174 then 5 else (if j<1175 then 3 else 5)) else (if j<1178 then (if j<1177 then 6 else 1) else (if j<1179 then 4 else 7))))) else (if j<1194 then (if j<1187 then (if j<1183 then (if j<1181 then 8 else (if j<1182 then 5 else 9)) else (if j<1185 then (if j<1184 then 10 else 1) else (if j<1186 then 1 else 2))) else (if j<1190 then (if j<1188 then 2 else (if j<1189 then 4 else 1)) else (if j<1192 then (if j<1191 then 1 else 2) else (if j<1193 then 4 else 1)))) else (if j<1201 then (if j<1197 then (if j<1195 then 4 else (if j<1196 then 7 else 1)) else (if j<1199 then (if j<1198 then 2 else 3) else (if j<1200 then 2 else 4))) else (if j<1205 then (if j<1203 then (if j<1202 then 5 else 3) else (if j<1204 then 5 else 6)) else (if j<1207 then 1 else (if j<1208 then 2 else 4)))))) else (if j<1238 then (if j<1223 then (if j<1216 then (if j<1212 then (if j<1210 then 3 else (if j<1211 then 5 else 1)) else (if j<1214 then (if j<1213 then 4 else 7) else (if j<1215 then 5 else 9))) else (if j<1219 then (if j<1217 then 1 else (if j<1218 then 5 else 8)) else (if j<1221 then (if j<1220 then 6 else 10) else 1))) else (if j<1230 then (if j<1226 then (if j<1224 then 1 else (if j<1225 then 2 else 4)) else (if j<1228 then (if j<1227 then 4 else 3) else (if j<1229 then 5 else 6))) else (if j<1234 then (if j<1232 then (if j<1231 then 1 else 4) else 7) else (if j<1236 then (if j<1235 then 5 else 9) else (if j<1237 then 10 else 1))))) else (if j<1252 then (if j<1245 then (if j<1241 then (if j<1239 then 4 else (if j<1240 then 7 else 6)) else (if j<1243 then (if j<1242 then 10 else 11) else 1)) else (if j<1248 then (if j<1246 then 2 else 1) else (if j<1250 then (if j<1249 then 2 else 1) else (if j<1251 then 2 else 1)))) else (if j<1259 then (if j<1255 then (if j<1253 then 2 else (if j<1254 then 2 else 4)) else (if j<1257 then 1 else (if j<1258 then 1 else 2))) else (if j<1263 then (if j<1261 then (if j<1260 then 1 else 2) else (if j<1262 then 2 else 4)) else (if j<1265 then 1 else 2)))))) else (if j<1325 then (if j<1296 then (if j<1281 then (if j<1274 then (if j<1270 then (if j<1268 then 4 else 1) else (if j<1272 then (if j<1271 then 2 else 4) else (if j<1273 then 1 else 4))) else (if j<1277 then (if j<1275 then 7 else 1) else 1)) else (if j<1288 then (if j<1284 then (if j<1282 then 1 else 2) else (if j<1286 then (if j<1285 then 4 else 1) else (if j<1287 then 1 else 2))) else (if j<1292 then (if j<1290 then (if j<1289 then 4 else 1) else (if j<1291 then 4 else 7)) else 1))) else (if j<1310 then (if j<1303 then (if j<1299 then (if j<1297 then 1 else (if j<1298 then 2 else 4)) else (if j<1301 then (if j<1300 then 1 else 4) else (if j<1302 then 7 else 1))) else (if j<1306 then (if j<1304 then 1 else (if j<1305 then 1 else 19)) else (if j<1308 then (if j<1307 then 1 else 4) else (if j<1309 then 7 else 1)))) else (if j<1317 then (if j<1313 then (if j<1311 then 19 else (if j<1312 then 7 else 12)) else 1) else (if j<1321 then 1 else (if j<1323 then 1 else (if j<1324 then 1 else 2)))))) else (if j<1354 then (if j<1339 then (if j<1332 then (if j<1328 then (if j<1326 then 2 else (if j<1327 then 4 else 1)) else (if j<1330 then (if j<1329 then 1 else 2) else (if j<1331 then 4 else 1))) else (if j<1335 then (if j<1333 then 4 else (if j<1334 then 7 else 1)) else (if j<1337 then 1 else (if j<1338 then 2 else 4)))) else (if j<1346 then (if j<1342 then (if j<1340 then 5 else (if j<1341 then 1 else 4)) else (if j<1344 then (if j<1343 then 7 else 8) else 1)) else (if j<1350 then (if j<1348 then 1 else (if j<1349 then 1 else 2)) else (if j<1352 then (if j<1351 then 4 else 1) else (if j<1353 then 4 else 7))))) else (if j<1368 then (if j<1361 then (if j<1357 then 1 else (if j<1359 then (if j<1358 then 19 else 1) else (if j<1360 then 4 else 7))) else (if j<1364 then (if j<1362 then 1 else (if j<1363 then 19 else 7)) else (if j<1366 then (if j<1365 then 12 else 1) else 1))) else (if j<1375 then (if j<1371 then (if j<1369 then 1 else (if j<1370 then 19 else 20)) else (if j<1373 then (if j<1372 then 1 else 4) else (if j<1374 then 7 else 8))) else (if j<1379 then (if j<1377 then (if j<1376 then 1 else 19) else (if j<1378 then 7 else 12)) else (if j<1381 then (if j<1380 then 13 else 1) else 1)))))))) else (if j<1614 then (if j<1498 then (if j<1440 then (if j<1411 then (if j<1397 then (if j<1390 then (if j<1386 then (if j<1384 then 1 else (if j<1385 then 2 else 1)) else (if j<1388 then 2 else (if j<1389 then 4 else 1))) else (if j<1393 then (if j<1391 then 2 else (if j<1392 then 3 else 2)) else (if j<1395 then (if j<1394 then 4 else 5) else 1))) else (if j<1404 then (if j<1400 then (if j<1398 then 2 else (if j<1399 then 2 else 4)) else (if j<1402 then 1 else (if j<1403 then 2 else 4))) else (if j<1407 then (if j<1405 then 1 else (if j<1406 then 4 else 7)) else (if j<1409 then 1 else (if j<1410 then 1 else 2))))) else (if j<1425 then (if j<1418 then (if j<1414 then (if j<1412 then 4 else (if j<1413 then 5 else 1)) else (if j<1416 then (if j<1415 then 4 else 7) else (if j<1417 then 8 else 1))) else 1) else (if j<1432 then (if j<1428 then (if j<1426 then 1 else (if j<1427 then 1 else 2)) else (if j<1430 then (if j<1429 then 2 else 4) else 1)) else (if j<1436 then (if j<1434 then (if j<1433 then 2 else 4) else (if j<1435 then 1 else 4)) else (if j<1438 then (if j<1437 then 7 else 1) else (if j<1439 then 2 else 3)))))) else (if j<1469 then (if j<1454 then (if j<1447 then (if j<1443 then (if j<1441 then 2 else (if j<1442 then 4 else 5)) else (if j<1445 then 1 else (if j<1446 then 2 else 4))) else (if j<1450 then (if j<1448 then 3 else (if j<1449 then 5 else 1)) else (if j<1452 then (if j<1451 then 4 else 7) else (if j<1453 then 5 else 9)))) else (if j<1461 then (if j<1457 then 1 else (if j<1459 then 1 else (if j<1460 then 2 else 4))) else (if j<1465 then (if j<1463 then (if j<1462 then 1 else 4) else (if j<1464 then 7 else 1)) else (if j<1467 then 1 else (if j<1468 then 19 else 1))))) else (if j<1483 then (if j<1476 then (if j<1472 then (if j<1470 then 4 else (if j<1471 then 7 else 1)) else (if j<1474 then (if j<1473 then 19 else 7) else (if j<1475 then 12 else 1))) else (if j<1479 then (if j<1477 then 1 else (if j<1478 then 1 else 2)) else (if j<1481 then (if j<1480 then 4 else 5) else (if j<1482 then 1 else 4)))) else (if j<1490 then (if j<1486 then (if j<1484 then 7 else (if j<1485 then 8 else 1)) else (if j<1488 then 1 else (if j<1489 then 19 else 1))) else (if j<1494 then (if j<1492 then (if j<1491 then 19 else 1) else (if j<1493 then 4 else 7)) else (if j<1496 then (if j<1495 then 5 else 9) else (if j<1497 then 1 else 19))))))) else (if j<1556 then (if j<1527 then (if j<1512 then (if j<1505 then (if j<1501 then (if j<1499 then 7 else (if j<1500 then 12 else 8)) else (if j<1503 then (if j<1502 then 14 else 1) else 1)) else 1) else (if j<1519 then 1 else (if j<1523 then (if j<1521 then 2 else (if j<1522 then 4 else 1)) else (if j<1525 then (if j<1524 then 1 else 2) else (if j<1526 then 4 else 1))))) else (if j<1541 then (if j<1534 then (if j<1530 then (if j<1528 then 4 else (if j<1529 then 7 else 1)) else (if j<1532 then 1 else (if j<1533 then 2 else 4))) else (if j<1537 then (if j<1535 then 5 else (if j<1536 then 1 else 4)) else (if j<1539 then (if j<1538 then 7 else 8) else (if j<1540 then 1 else 2)))) else (if j<1548 then (if j<1544 then (if j<1542 then 3 else (if j<1543 then 2 else 4)) else (if j<1546 then (if j<1545 then 5 else 1) else (if j<1547 then 1 else 2))) else (if j<1552 then (if j<1550 then (if j<1549 then 4 else 3) else (if j<1551 then 5 else 1)) else (if j<1554 then (if j<1553 then 4 else 7) else (if j<1555 then 5 else 9)))))) else (if j<1585 then (if j<1570 then (if j<1563 then (if j<1559 then 1 else (if j<1561 then (if j<1560 then 2 else 4) else (if j<1562 then 5 else 3))) else (if j<1566 then (if j<1564 then 5 else (if j<1565 then 6 else 1)) else (if j<1568 then (if j<1567 then 4 else 7) else (if j<1569 then 8 else 5)))) else (if j<1577 then (if j<1573 then (if j<1571 then 9 else (if j<1572 then 10 else 1)) else 1) else (if j<1581 then (if j<1579 then (if j<1578 then 2 else 4) else (if j<1580 then 1 else 4)) else (if j<1583 then (if j<1582 then 7 else 1) else 1)))) else (if j<1599 then (if j<1592 then (if j<1588 then (if j<1586 then 19 else (if j<1587 then 1 else 4)) else (if j<1590 then (if j<1589 then 7 else 1) else (if j<1591 then 19 else 7))) else (if j<1595 then (if j<1593 then 12 else 1) else (if j<1597 then 1 else (if j<1598 then 19 else 20)))) else (if j<1606 then (if j<1602 then (if j<1600 then 1 else (if j<1601 then 4 else 7)) else (if j<1604 then (if j<1603 then 8 else 1) else (if j<1605 then 19 else 7))) else (if j<1610 then (if j<1608 then (if j<1607 then 12 else 13) else 1) else (if j<1612 then (if j<1611 then 1 else 2) else (if j<1613 then 4 else 5)))))))) else (if j<1729 then (if j<1671 then (if j<1642 then (if j<1628 then (if j<1621 then (if j<1617 then (if j<1615 then 1 else (if j<1616 then 4 else 7)) else (if j<1619 then (if j<1618 then 8 else 1) else 1)) else (if j<1624 then (if j<1622 then 19 else (if j<1623 then 1 else 19)) else (if j<1626 then (if j<1625 then 1 else 4) else (if j<1627 then 7 else 5)))) else (if j<1635 then (if j<1631 then (if j<1629 then 9 else (if j<1630 then 1 else 19)) else (if j<1633 then (if j<1632 then 7 else 12) else (if j<1634 then 8 else 14))) else (if j<1638 then 1 else (if j<1640 then (if j<1639 then 1 else 19) else (if j<1641 then 20 else 1))))) else (if j<1656 then (if j<1649 then (if j<1645 then (if j<1643 then 19 else (if j<1644 then 20 else 1)) else (if j<1647 then (if j<1646 then 4 else 7) else (if j<1648 then 8 else 5))) else (if j<1652 then (if j<1650 then 9 else (if j<1651 then 10 else 1)) else (if j<1654 then (if j<1653 then 19 else 7) else (if j<1655 then 12 else 13)))) else (if j<1663 then (if j<1659 then (if j<1657 then 8 else (if j<1658 then 14 else 15)) else (if j<1661 then 1 else (if j<1662 then 2 else 1))) else (if j<1667 then (if j<1665 then (if j<1664 then 2 else 3) else (if j<1666 then 1 else 2)) else (if j<1669 then (if j<1668 then 1 else 2) else (if j<1670 then 2 else 4)))))) else (if j<1700 then (if j<1685 then (if j<1678 then (if j<1674 then (if j<1672 then 1 else (if j<1673 then 2 else 3)) else (if j<1676 then (if j<1675 then 2 else 4) else (if j<1677 then 5 else 1))) else (if j<1681 then (if j<1679 then 1 else (if j<1680 then 1 else 2)) else (if j<1683 then (if j<1682 then 1 else 2) else (if j<1684 then 2 else 4)))) else (if j<1692 then (if j<1688 then (if j<1686 then 1 else (if j<1687 then 2 else 3)) else (if j<1690 then (if j<1689 then 1 else 2) else (if j<1691 then 2 else 4))) else (if j<1696 then (if j<1694 then (if j<1693 then 3 else 5) else 1) else (if j<1698 then 2 else (if j<1699 then 4 else 1))))) else (if j<1714 then (if j<1707 then (if j<1703 then (if j<1701 then 1 else (if j<1702 then 2 else 4)) else (if j<1705 then (if j<1704 then 1 else 4) else (if j<1706 then 7 else 1))) else (if j<1710 then (if j<1708 then 2 else (if j<1709 then 3 else 2)) else (if j<1712 then (if j<1711 then 4 else 5) else 1))) else (if j<1721 then (if j<1717 then (if j<1715 then 2 else (if j<1716 then 4 else 3)) else (if j<1719 then (if j<1718 then 5 else 1) else (if j<1720 then 4 else 7))) else (if j<1725 then (if j<1723 then (if j<1722 then 5 else 9) else 1) else 1))))) else (if j<1787 then (if j<1758 then (if j<1743 then (if j<1736 then (if j<1732 then (if j<1730 then 1 else 2) else (if j<1734 then (if j<1733 then 4 else 1) else (if j<1735 then 1 else 2))) else (if j<1739 then (if j<1737 then 4 else (if j<1738 then 1 else 4)) else (if j<1741 then (if j<1740 then 7 else 1) else (if j<1742 then 1 else 2)))) else (if j<1750 then (if j<1746 then (if j<1744 then 2 else (if j<1745 then 4 else 3)) else (if j<1748 then (if j<1747 then 5 else 1) else (if j<1749 then 1 else 2))) else (if j<1754 then (if j<1752 then (if j<1751 then 4 else 1) else (if j<1753 then 4 else 7)) else (if j<1756 then (if j<1755 then 1 else 5) else (if j<1757 then 8 else 1))))) else (if j<1772 then (if j<1765 then (if j<1761 then 1 else (if j<1763 then (if j<1762 then 1 else 2) else (if j<1764 then 4 else 1))) else (if j<1768 then (if j<1766 then 4 else (if j<1767 then 7 else 1)) else (if j<1770 then 1 else (if j<1771 then 19 else 1)))) else (if j<1779 then (if j<1775 then (if j<1773 then 4 else (if j<1774 then 7 else 1)) else (if j<1777 then (if j<1776 then 19 else 7) else (if j<1778 then 12 else 1))) else (if j<1783 then (if j<1781 then 1 else (if j<1782 then 1 else 2)) else (if j<1785 then (if j<1784 then 4 else 3) else (if j<1786 then 5 else 1)))))) else (if j<1816 then (if j<1801 then (if j<1794 then (if j<1790 then (if j<1788 then 4 else (if j<1789 then 7 else 5)) else (if j<1792 then (if j<1791 then 9 else 1) else 1)) else (if j<1797 then (if j<1795 then 19 else (if j<1796 then 1 else 4)) else (if j<1799 then (if j<1798 then 7 else 1) else (if j<1800 then 5 else 8)))) else (if j<1808 then (if j<1804 then (if j<1802 then 1 else (if j<1803 then 19 else 7)) else (if j<1806 then (if j<1805 then 12 else 19) else (if j<1807 then 9 else 14))) else (if j<1812 then 1 else (if j<1814 then (if j<1813 then 2 else 1) else 2)))) else (if j<1830 then (if j<1823 then (if j<1819 then (if j<1817 then 4 else (if j<1818 then 1 else 2)) else (if j<1821 then (if j<1820 then 3 else 2) else (if j<1822 then 4 else 5))) else (if j<1826 then (if j<1824 then 1 else (if j<1825 then 2 else 3)) else (if j<1828 then (if j<1827 then 1 else 2) else (if j<1829 then 2 else 4)))) else (if j<1837 then (if j<1833 then (if j<1831 then 3 else (if j<1832 then 5 else 1)) else (if j<1835 then (if j<1834 then 2 else 3) else (if j<1836 then 2 else 4))) else (if j<1841 then (if j<1839 then (if j<1838 then 5 else 3) else (if j<1840 then 5 else 6)) else (if j<1843 then 1 else 2)))))))))) else (if j<2768 then (if j<2306 then (if j<2075 then (if j<1960 then (if j<1902 then (if j<1873 then (if j<1859 then (if j<1852 then (if j<1848 then (if j<1846 then 4 else 1) else (if j<1850 then (if j<1849 then 2 else 4) else (if j<1851 then 1 else 4))) else (if j<1855 then (if j<1853 then 7 else 1) else (if j<1857 then (if j<1856 then 1 else 2) else (if j<1858 then 4 else 5)))) else (if j<1866 then (if j<1862 then (if j<1860 then 1 else (if j<1861 then 4 else 7)) else (if j<1864 then (if j<1863 then 8 else 1) else (if j<1865 then 2 else 3))) else (if j<1869 then (if j<1867 then 2 else (if j<1868 then 4 else 5)) else (if j<1871 then 1 else (if j<1872 then 2 else 4))))) else (if j<1887 then (if j<1880 then (if j<1876 then (if j<1874 then 3 else (if j<1875 then 5 else 1)) else (if j<1878 then (if j<1877 then 4 else 7) else (if j<1879 then 5 else 9))) else (if j<1883 then 1 else (if j<1885 then (if j<1884 then 2 else 4) else (if j<1886 then 5 else 3)))) else (if j<1894 then (if j<1890 then (if j<1888 then 5 else (if j<1889 then 6 else 1)) else (if j<1892 then (if j<1891 then 4 else 7) else (if j<1893 then 8 else 5))) else (if j<1898 then (if j<1896 then (if j<1895 then 9 else 10) else 1) else 1)))) else (if j<1931 then (if j<1916 then (if j<1909 then (if j<1905 then 1 else (if j<1907 then (if j<1906 then 1 else 2) else (if j<1908 then 2 else 4))) else (if j<1912 then (if j<1910 then 1 else (if j<1911 then 1 else 2)) else (if j<1914 then (if j<1913 then 4 else 1) else (if j<1915 then 4 else 7)))) else (if j<1923 then (if j<1919 then (if j<1917 then 1 else (if j<1918 then 2 else 3)) else (if j<1921 then (if j<1920 then 2 else 4) else (if j<1922 then 5 else 1))) else (if j<1927 then (if j<1925 then (if j<1924 then 1 else 2) else (if j<1926 then 4 else 3)) else (if j<1929 then (if j<1928 then 5 else 1) else (if j<1930 then 4 else 7))))) else (if j<1945 then (if j<1938 then (if j<1934 then (if j<1932 then 5 else (if j<1933 then 9 else 1)) else (if j<1936 then (if j<1935 then 1 else 2) else (if j<1937 then 2 else 4))) else (if j<1941 then (if j<1939 then 3 else (if j<1940 then 5 else 1)) else (if j<1943 then (if j<1942 then 1 else 2) else (if j<1944 then 4 else 1)))) else (if j<1952 then (if j<1948 then (if j<1946 then 4 else (if j<1947 then 7 else 1)) else (if j<1950 then (if j<1949 then 5 else 8) else (if j<1951 then 1 else 2))) else (if j<1956 then (if j<1954 then (if j<1953 then 3 else 2) else (if j<1955 then 4 else 5)) else (if j<1958 then (if j<1957 then 3 else 5) else (if j<1959 then 6 else 1))))))) else (if j<2017 then (if j<1988 then (if j<1974 then (if j<1967 then (if j<1963 then (if j<1961 then 1 else (if j<1962 then 2 else 4)) else (if j<1965 then (if j<1964 then 3 else 5) else (if j<1966 then 1 else 4))) else (if j<1970 then (if j<1968 then 7 else (if j<1969 then 5 else 9)) else (if j<1972 then (if j<1971 then 1 else 5) else (if j<1973 then 8 else 6)))) else (if j<1981 then (if j<1977 then (if j<1975 then 10 else 1) else (if j<1979 then 1 else (if j<1980 then 1 else 2))) else (if j<1984 then (if j<1982 then 4 else (if j<1983 then 1 else 4)) else (if j<1986 then (if j<1985 then 7 else 1) else 1)))) else (if j<2002 then (if j<1995 then (if j<1991 then (if j<1989 then 19 else (if j<1990 then 1 else 4)) else (if j<1993 then (if j<1992 then 7 else 1) else (if j<1994 then 19 else 7))) else (if j<1998 then (if j<1996 then 12 else 1) else (if j<2000 then (if j<1999 then 1 else 2) else (if j<2001 then 4 else 5)))) else (if j<2009 then (if j<2005 then (if j<2003 then 1 else (if j<2004 then 4 else 7)) else (if j<2007 then (if j<2006 then 8 else 1) else 1)) else (if j<2013 then (if j<2011 then (if j<2010 then 19 else 1) else (if j<2012 then 19 else 1)) else (if j<2015 then (if j<2014 then 4 else 7) else (if j<2016 then 5 else 9)))))) else (if j<2046 then (if j<2031 then (if j<2024 then (if j<2020 then (if j<2018 then 1 else (if j<2019 then 19 else 7)) else (if j<2022 then (if j<2021 then 12 else 8) else (if j<2023 then 14 else 1))) else (if j<2027 then 1 else (if j<2029 then (if j<2028 then 2 else 4) else (if j<2030 then 3 else 5)))) else (if j<2038 then (if j<2034 then (if j<2032 then 1 else (if j<2033 then 4 else 7)) else (if j<2036 then (if j<2035 then 5 else 9) else 1)) else (if j<2042 then (if j<2040 then (if j<2039 then 1 else 19) else (if j<2041 then 1 else 4)) else (if j<2044 then (if j<2043 then 7 else 1) else (if j<2045 then 5 else 8))))) else (if j<2060 then (if j<2053 then (if j<2049 then (if j<2047 then 1 else (if j<2048 then 19 else 7)) else (if j<2051 then (if j<2050 then 12 else 19) else (if j<2052 then 9 else 14))) else (if j<2056 then 1 else (if j<2058 then (if j<2057 then 2 else 4) else (if j<2059 then 5 else 3)))) else (if j<2067 then (if j<2063 then (if j<2061 then 5 else (if j<2062 then 6 else 1)) else (if j<2065 then (if j<2064 then 4 else 7) else (if j<2066 then 8 else 5))) else (if j<2071 then (if j<2069 then (if j<2068 then 9 else 10) else 1) else (if j<2073 then (if j<2072 then 1 else 19) else (if j<2074 then 1 else 19)))))))) else (if j<2190 then (if j<2132 then (if j<2103 then (if j<2089 then (if j<2082 then (if j<2078 then (if j<2076 then 1 else (if j<2077 then 4 else 7)) else (if j<2080 then (if j<2079 then 5 else 9) else (if j<2081 then 1 else 5))) else (if j<2085 then (if j<2083 then 8 else (if j<2084 then 6 else 10)) else (if j<2087 then (if j<2086 then 1 else 19) else (if j<2088 then 7 else 12)))) else (if j<2096 then (if j<2092 then (if j<2090 then 8 else (if j<2091 then 14 else 19)) else (if j<2094 then (if j<2093 then 9 else 14) else (if j<2095 then 10 else 16))) else 1)) else (if j<2117 then (if j<2110 then 1 else (if j<2113 then (if j<2111 then 1 else (if j<2112 then 1 else 2)) else (if j<2115 then (if j<2114 then 2 else 4) else 1))) else (if j<2124 then (if j<2120 then (if j<2118 then 2 else (if j<2119 then 4 else 1)) else (if j<2122 then (if j<2121 then 4 else 7) else 1)) else (if j<2128 then (if j<2126 then (if j<2125 then 2 else 4) else (if j<2127 then 1 else 4)) else (if j<2130 then (if j<2129 then 7 else 1) else (if j<2131 then 2 else 3)))))) else (if j<2161 then (if j<2146 then (if j<2139 then (if j<2135 then (if j<2133 then 2 else (if j<2134 then 4 else 5)) else (if j<2137 then 1 else (if j<2138 then 2 else 4))) else (if j<2142 then (if j<2140 then 3 else (if j<2141 then 5 else 1)) else (if j<2144 then (if j<2143 then 4 else 7) else (if j<2145 then 5 else 9)))) else (if j<2153 then (if j<2149 then 1 else (if j<2151 then (if j<2150 then 2 else 4) else (if j<2152 then 5 else 3))) else (if j<2157 then (if j<2155 then (if j<2154 then 5 else 6) else (if j<2156 then 1 else 4)) else (if j<2159 then (if j<2158 then 7 else 8) else (if j<2160 then 5 else 9))))) else (if j<2175 then (if j<2168 then (if j<2164 then (if j<2162 then 10 else 1) else (if j<2166 then 2 else (if j<2167 then 4 else 1))) else (if j<2171 then (if j<2169 then 1 else (if j<2170 then 2 else 4)) else (if j<2173 then (if j<2172 then 1 else 4) else (if j<2174 then 7 else 1)))) else (if j<2182 then (if j<2178 then (if j<2176 then 2 else (if j<2177 then 3 else 2)) else (if j<2180 then (if j<2179 then 4 else 5) else (if j<2181 then 3 else 5))) else (if j<2186 then (if j<2184 then (if j<2183 then 6 else 1) else (if j<2185 then 1 else 2)) else (if j<2188 then (if j<2187 then 4 else 3) else (if j<2189 then 5 else 1))))))) else (if j<2248 then (if j<2219 then (if j<2204 then (if j<2197 then (if j<2193 then (if j<2191 then 4 else (if j<2192 then 7 else 5)) else (if j<2195 then (if j<2194 then 9 else 1) else (if j<2196 then 5 else 8))) else (if j<2200 then (if j<2198 then 6 else (if j<2199 then 10 else 1)) else (if j<2202 then 1 else (if j<2203 then 2 else 4)))) else (if j<2211 then (if j<2207 then (if j<2205 then 4 else (if j<2206 then 3 else 5)) else (if j<2209 then (if j<2208 then 6 else 1) else (if j<2210 then 4 else 7))) else (if j<2215 then (if j<2213 then (if j<2212 then 7 else 5) else (if j<2214 then 9 else 10)) else (if j<2217 then (if j<2216 then 1 else 4) else (if j<2218 then 7 else 6))))) else (if j<2233 then (if j<2226 then (if j<2222 then (if j<2220 then 10 else (if j<2221 then 11 else 1)) else 1) else (if j<2229 then (if j<2227 then 2 else (if j<2228 then 4 else 1)) else (if j<2231 then (if j<2230 then 4 else 7) else 1))) else (if j<2240 then (if j<2236 then (if j<2234 then 1 else (if j<2235 then 19 else 1)) else (if j<2238 then (if j<2237 then 4 else 7) else (if j<2239 then 1 else 19))) else (if j<2244 then (if j<2242 then (if j<2241 then 7 else 12) else 1) else (if j<2246 then (if j<2245 then 1 else 19) else (if j<2247 then 1 else 4)))))) else (if j<2277 then (if j<2262 then (if j<2255 then (if j<2251 then (if j<2249 then 7 else (if j<2250 then 1 else 19)) else (if j<2253 then (if j<2252 then 7 else 12) else 1)) else (if j<2258 then (if j<2256 then 1 else (if j<2257 then 2 else 4)) else (if j<2260 then (if j<2259 then 5 else 1) else (if j<2261 then 4 else 7)))) else (if j<2269 then (if j<2265 then (if j<2263 then 8 else 1) else (if j<2267 then (if j<2266 then 1 else 19) else (if j<2268 then 1 else 19))) else (if j<2273 then (if j<2271 then (if j<2270 then 1 else 4) else (if j<2272 then 7 else 5)) else (if j<2275 then (if j<2274 then 9 else 1) else (if j<2276 then 19 else 7))))) else (if j<2291 then (if j<2284 then (if j<2280 then (if j<2278 then 12 else (if j<2279 then 8 else 14)) else 1) else (if j<2287 then (if j<2285 then 19 else (if j<2286 then 20 else 1)) else (if j<2289 then (if j<2288 then 19 else 20) else (if j<2290 then 1 else 4)))) else (if j<2298 then (if j<2294 then (if j<2292 then 7 else (if j<2293 then 8 else 5)) else (if j<2296 then (if j<2295 then 9 else 10) else (if j<2297 then 1 else 19))) else (if j<2302 then (if j<2300 then (if j<2299 then 7 else 12) else (if j<2301 then 13 else 8)) else (if j<2304 then (if j<2303 then 14 else 15) else 1)))))))) else (if j<2537 then (if j<2421 then (if j<2363 then (if j<2334 then (if j<2320 then (if j<2313 then (if j<2309 then (if j<2307 then 1 else (if j<2308 then 1 else 2)) else (if j<2311 then (if j<2310 then 4 else 1) else (if j<2312 then 4 else 7))) else (if j<2316 then 1 else (if j<2318 then (if j<2317 then 19 else 1) else (if j<2319 then 4 else 7)))) else (if j<2327 then (if j<2323 then (if j<2321 then 1 else (if j<2322 then 19 else 7)) else (if j<2325 then (if j<2324 then 12 else 1) else 1)) else (if j<2330 then (if j<2328 then 2 else (if j<2329 then 4 else 5)) else (if j<2332 then (if j<2331 then 3 else 5) else (if j<2333 then 6 else 1))))) else (if j<2348 then (if j<2341 then (if j<2337 then (if j<2335 then 4 else (if j<2336 then 7 else 8)) else (if j<2339 then (if j<2338 then 5 else 9) else (if j<2340 then 10 else 1))) else (if j<2344 then (if j<2342 then 1 else (if j<2343 then 1 else 19)) else (if j<2346 then (if j<2345 then 1 else 19) else (if j<2347 then 1 else 4)))) else (if j<2355 then (if j<2351 then (if j<2349 then 7 else (if j<2350 then 5 else 9)) else (if j<2353 then (if j<2352 then 1 else 5) else (if j<2354 then 8 else 6))) else (if j<2359 then (if j<2357 then (if j<2356 then 10 else 1) else (if j<2358 then 19 else 7)) else (if j<2361 then (if j<2360 then 12 else 8) else (if j<2362 then 14 else 19)))))) else (if j<2392 then (if j<2377 then (if j<2370 then (if j<2366 then (if j<2364 then 9 else (if j<2365 then 14 else 10)) else (if j<2368 then (if j<2367 then 16 else 1) else 1)) else (if j<2373 then (if j<2371 then 1 else 19) else (if j<2375 then (if j<2374 then 1 else 19) else (if j<2376 then 20 else 1)))) else (if j<2384 then (if j<2380 then (if j<2378 then 4 else 7) else (if j<2382 then (if j<2381 then 5 else 9) else (if j<2383 then 10 else 1))) else (if j<2388 then (if j<2386 then (if j<2385 then 4 else 7) else (if j<2387 then 6 else 10)) else (if j<2390 then (if j<2389 then 11 else 1) else (if j<2391 then 19 else 7))))) else (if j<2406 then (if j<2399 then (if j<2395 then (if j<2393 then 12 else (if j<2394 then 12 else 8)) else (if j<2397 then (if j<2396 then 14 else 15) else (if j<2398 then 19 else 7))) else (if j<2402 then (if j<2400 then 12 else (if j<2401 then 10 else 16)) else (if j<2404 then (if j<2403 then 17 else 1) else (if j<2405 then 1 else 2)))) else (if j<2413 then (if j<2409 then (if j<2407 then 1 else (if j<2408 then 2 else 3)) else (if j<2411 then 1 else (if j<2412 then 2 else 1))) else (if j<2417 then (if j<2415 then (if j<2414 then 2 else 1) else 2) else (if j<2419 then (if j<2418 then 4 else 1) else (if j<2420 then 2 else 3))))))) else (if j<2479 then (if j<2450 then (if j<2435 then (if j<2428 then (if j<2424 then (if j<2422 then 1 else 2) else (if j<2426 then (if j<2425 then 4 else 3) else (if j<2427 then 5 else 1))) else (if j<2431 then (if j<2429 then 1 else (if j<2430 then 1 else 2)) else (if j<2433 then (if j<2432 then 1 else 2) else (if j<2434 then 2 else 4)))) else (if j<2442 then (if j<2438 then (if j<2436 then 1 else (if j<2437 then 1 else 2)) else (if j<2440 then (if j<2439 then 2 else 4) else 1)) else (if j<2446 then (if j<2444 then (if j<2443 then 2 else 4) else (if j<2445 then 1 else 4)) else (if j<2448 then (if j<2447 then 7 else 1) else (if j<2449 then 1 else 2))))) else (if j<2464 then (if j<2457 then (if j<2453 then (if j<2451 then 2 else (if j<2452 then 4 else 3)) else (if j<2455 then (if j<2454 then 5 else 1) else (if j<2456 then 1 else 2))) else (if j<2460 then (if j<2458 then 4 else (if j<2459 then 1 else 4)) else (if j<2462 then (if j<2461 then 7 else 1) else (if j<2463 then 5 else 8)))) else (if j<2471 then 1 else (if j<2475 then (if j<2473 then 2 else (if j<2474 then 4 else 1)) else (if j<2477 then (if j<2476 then 1 else 2) else (if j<2478 then 4 else 1)))))) else (if j<2508 then (if j<2493 then (if j<2486 then (if j<2482 then (if j<2480 then 4 else (if j<2481 then 7 else 1)) else 1) else (if j<2489 then (if j<2487 then 2 else (if j<2488 then 4 else 1)) else (if j<2491 then (if j<2490 then 4 else 7) else 1))) else (if j<2500 then (if j<2496 then (if j<2494 then 1 else (if j<2495 then 19 else 1)) else (if j<2498 then (if j<2497 then 4 else 7) else (if j<2499 then 1 else 19))) else (if j<2504 then (if j<2502 then (if j<2501 then 7 else 12) else 1) else 1))) else (if j<2522 then (if j<2515 then (if j<2511 then (if j<2509 then 2 else (if j<2510 then 4 else 1)) else (if j<2513 then (if j<2512 then 4 else 7) else (if j<2514 then 1 else 5))) else (if j<2518 then (if j<2516 then 8 else 1) else (if j<2520 then (if j<2519 then 1 else 19) else (if j<2521 then 1 else 4)))) else (if j<2529 then (if j<2525 then (if j<2523 then 7 else (if j<2524 then 1 else 19)) else (if j<2527 then (if j<2526 then 7 else 12) else (if j<2528 then 1 else 20))) else (if j<2533 then (if j<2531 then (if j<2530 then 8 else 13) else 1) else (if j<2535 then (if j<2534 then 2 else 1) else (if j<2536 then 2 else 3)))))))) else (if j<2652 then (if j<2594 then (if j<2565 then (if j<2551 then (if j<2544 then (if j<2540 then (if j<2538 then 1 else (if j<2539 then 2 else 1)) else (if j<2542 then 2 else (if j<2543 then 4 else 1))) else (if j<2547 then (if j<2545 then 2 else (if j<2546 then 3 else 2)) else (if j<2549 then (if j<2548 then 4 else 5) else (if j<2550 then 1 else 2)))) else (if j<2558 then (if j<2554 then (if j<2552 then 3 else (if j<2553 then 1 else 2)) else (if j<2556 then (if j<2555 then 2 else 4) else (if j<2557 then 3 else 5))) else (if j<2561 then (if j<2559 then 1 else (if j<2560 then 2 else 3)) else (if j<2563 then (if j<2562 then 2 else 4) else (if j<2564 then 5 else 3))))) else (if j<2579 then (if j<2572 then (if j<2568 then (if j<2566 then 5 else (if j<2567 then 6 else 1)) else (if j<2570 then 1 else (if j<2571 then 2 else 1))) else (if j<2575 then (if j<2573 then 2 else (if j<2574 then 2 else 4)) else (if j<2577 then (if j<2576 then 1 else 2) else (if j<2578 then 3 else 1)))) else (if j<2586 then (if j<2582 then (if j<2580 then 2 else (if j<2581 then 2 else 4)) else (if j<2584 then (if j<2583 then 3 else 5) else 1)) else (if j<2590 then (if j<2588 then 2 else (if j<2589 then 4 else 1)) else (if j<2592 then (if j<2591 then 1 else 2) else (if j<2593 then 4 else 1)))))) else (if j<2623 then (if j<2608 then (if j<2601 then (if j<2597 then (if j<2595 then 4 else (if j<2596 then 7 else 1)) else (if j<2599 then (if j<2598 then 2 else 3) else (if j<2600 then 2 else 4))) else (if j<2604 then (if j<2602 then 5 else 1) else (if j<2606 then (if j<2605 then 2 else 4) else (if j<2607 then 3 else 5)))) else (if j<2615 then (if j<2611 then (if j<2609 then 1 else (if j<2610 then 4 else 7)) else (if j<2613 then (if j<2612 then 5 else 9) else 1)) else (if j<2619 then (if j<2617 then 2 else (if j<2618 then 4 else 3)) else (if j<2621 then (if j<2620 then 5 else 1) else (if j<2622 then 1 else 2))))) else (if j<2637 then (if j<2630 then (if j<2626 then (if j<2624 then 4 else (if j<2625 then 1 else 4)) else (if j<2628 then (if j<2627 then 7 else 1) else (if j<2629 then 5 else 8))) else (if j<2633 then (if j<2631 then 1 else (if j<2632 then 2 else 3)) else (if j<2635 then (if j<2634 then 2 else 4) else (if j<2636 then 5 else 3)))) else (if j<2644 then (if j<2640 then (if j<2638 then 5 else (if j<2639 then 6 else 1)) else (if j<2642 then (if j<2641 then 1 else 2) else (if j<2643 then 4 else 3))) else (if j<2648 then (if j<2646 then (if j<2645 then 5 else 1) else (if j<2647 then 4 else 7)) else (if j<2650 then (if j<2649 then 5 else 9) else (if j<2651 then 1 else 5))))))) else (if j<2710 then (if j<2681 then (if j<2666 then (if j<2659 then (if j<2655 then (if j<2653 then 8 else (if j<2654 then 6 else 10)) else 1) else (if j<2662 then 1 else (if j<2664 then 2 else (if j<2665 then 4 else 1)))) else (if j<2673 then (if j<2669 then (if j<2667 then 1 else (if j<2668 then 2 else 4)) else (if j<2671 then (if j<2670 then 1 else 4) else (if j<2672 then 7 else 1))) else (if j<2677 then (if j<2675 then (if j<2674 then 1 else 2) else (if j<2676 then 2 else 4)) else (if j<2679 then (if j<2678 then 3 else 5) else 1)))) else (if j<2695 then (if j<2688 then (if j<2684 then (if j<2682 then 2 else (if j<2683 then 4 else 1)) else (if j<2686 then (if j<2685 then 4 else 7) else (if j<2687 then 1 else 5))) else (if j<2691 then (if j<2689 then 8 else 1) else (if j<2693 then 1 else (if j<2694 then 1 else 2)))) else (if j<2702 then (if j<2698 then (if j<2696 then 4 else (if j<2697 then 1 else 4)) else (if j<2700 then (if j<2699 then 7 else 1) else 1)) else (if j<2706 then (if j<2704 then (if j<2703 then 19 else 1) else (if j<2705 then 4 else 7)) else (if j<2708 then (if j<2707 then 1 else 19) else (if j<2709 then 7 else 12)))))) else (if j<2739 then (if j<2724 then (if j<2717 then (if j<2713 then 1 else (if j<2715 then (if j<2714 then 1 else 2) else (if j<2716 then 4 else 3))) else (if j<2720 then (if j<2718 then 5 else (if j<2719 then 1 else 4)) else (if j<2722 then (if j<2721 then 7 else 5) else (if j<2723 then 9 else 1)))) else (if j<2731 then (if j<2727 then (if j<2725 then 1 else (if j<2726 then 1 else 19)) else (if j<2729 then (if j<2728 then 1 else 4) else (if j<2730 then 7 else 1))) else (if j<2735 then (if j<2733 then (if j<2732 then 5 else 8) else (if j<2734 then 1 else 19)) else (if j<2737 then (if j<2736 then 7 else 12) else (if j<2738 then 19 else 9))))) else (if j<2753 then (if j<2746 then (if j<2742 then (if j<2740 then 14 else 1) else 1) else (if j<2749 then (if j<2747 then 2 else (if j<2748 then 4 else 1)) else (if j<2751 then (if j<2750 then 4 else 7) else (if j<2752 then 1 else 5)))) else (if j<2760 then (if j<2756 then (if j<2754 then 8 else 1) else (if j<2758 then (if j<2757 then 1 else 19) else (if j<2759 then 1 else 4))) else (if j<2764 then (if j<2762 then (if j<2761 then 7 else 1) else (if j<2763 then 19 else 7)) else (if j<2766 then (if j<2765 then 12 else 1) else (if j<2767 then 20 else 8)))))))))) else (if j<3229 then (if j<2998 then (if j<2883 then (if j<2825 then (if j<2796 then (if j<2782 then (if j<2775 then (if j<2771 then (if j<2769 then 13 else 1) else (if j<2773 then 1 else (if j<2774 then 1 else 2))) else (if j<2778 then (if j<2776 then 4 else (if j<2777 then 3 else 5)) else (if j<2780 then (if j<2779 then 1 else 4) else (if j<2781 then 7 else 5)))) else (if j<2789 then (if j<2785 then (if j<2783 then 9 else (if j<2784 then 1 else 5)) else (if j<2787 then (if j<2786 then 8 else 6) else (if j<2788 then 10 else 1))) else (if j<2792 then (if j<2790 then 1 else (if j<2791 then 1 else 19)) else (if j<2794 then (if j<2793 then 1 else 4) else (if j<2795 then 7 else 1))))) else (if j<2810 then (if j<2803 then (if j<2799 then (if j<2797 then 5 else (if j<2798 then 8 else 1)) else (if j<2801 then (if j<2800 then 19 else 7) else (if j<2802 then 12 else 19))) else (if j<2806 then (if j<2804 then 9 else (if j<2805 then 14 else 1)) else (if j<2808 then (if j<2807 then 20 else 8) else (if j<2809 then 13 else 20)))) else (if j<2817 then (if j<2813 then (if j<2811 then 10 else (if j<2812 then 15 else 1)) else (if j<2815 then 1 else (if j<2816 then 1 else 2))) else (if j<2821 then (if j<2819 then (if j<2818 then 1 else 2) else (if j<2820 then 2 else 4)) else (if j<2823 then (if j<2822 then 1 else 2) else (if j<2824 then 2 else 4)))))) else (if j<2854 then (if j<2839 then (if j<2832 then (if j<2828 then (if j<2826 then 1 else (if j<2827 then 2 else 3)) else (if j<2830 then (if j<2829 then 1 else 2) else (if j<2831 then 2 else 4))) else (if j<2835 then (if j<2833 then 3 else (if j<2834 then 5 else 1)) else (if j<2837 then (if j<2836 then 2 else 3) else (if j<2838 then 2 else 4)))) else (if j<2846 then (if j<2842 then (if j<2840 then 5 else (if j<2841 then 3 else 5)) else (if j<2844 then (if j<2843 then 6 else 1) else (if j<2845 then 1 else 2))) else (if j<2850 then (if j<2848 then (if j<2847 then 2 else 4) else 1) else (if j<2852 then (if j<2851 then 2 else 4) else (if j<2853 then 1 else 4))))) else (if j<2868 then (if j<2861 then (if j<2857 then (if j<2855 then 7 else 1) else (if j<2859 then (if j<2858 then 2 else 4) else (if j<2860 then 1 else 4))) else (if j<2864 then (if j<2862 then 7 else (if j<2863 then 1 else 2)) else (if j<2866 then (if j<2865 then 3 else 2) else (if j<2867 then 4 else 5)))) else (if j<2875 then (if j<2871 then (if j<2869 then 1 else (if j<2870 then 1 else 2)) else (if j<2873 then (if j<2872 then 4 else 3) else (if j<2874 then 5 else 1))) else (if j<2879 then (if j<2877 then (if j<2876 then 4 else 7) else (if j<2878 then 5 else 9)) else (if j<2881 then 1 else (if j<2882 then 1 else 2))))))) else (if j<2940 then (if j<2911 then (if j<2897 then (if j<2890 then (if j<2886 then (if j<2884 then 4 else (if j<2885 then 5 else 3)) else (if j<2888 then (if j<2887 then 5 else 6) else (if j<2889 then 1 else 4))) else (if j<2893 then (if j<2891 then 7 else (if j<2892 then 8 else 5)) else (if j<2895 then (if j<2894 then 9 else 10) else 1))) else (if j<2904 then (if j<2900 then (if j<2898 then 2 else (if j<2899 then 2 else 4)) else (if j<2902 then 1 else (if j<2903 then 2 else 4))) else (if j<2907 then (if j<2905 then 1 else (if j<2906 then 4 else 7)) else (if j<2909 then (if j<2908 then 1 else 2) else (if j<2910 then 3 else 2))))) else (if j<2925 then (if j<2918 then (if j<2914 then (if j<2912 then 4 else (if j<2913 then 5 else 3)) else (if j<2916 then (if j<2915 then 5 else 6) else 1)) else (if j<2921 then (if j<2919 then 2 else (if j<2920 then 4 else 3)) else (if j<2923 then (if j<2922 then 5 else 1) else (if j<2924 then 4 else 7)))) else (if j<2932 then (if j<2928 then (if j<2926 then 5 else (if j<2927 then 9 else 1)) else (if j<2930 then (if j<2929 then 5 else 8) else (if j<2931 then 6 else 10))) else (if j<2936 then (if j<2934 then 1 else (if j<2935 then 1 else 2)) else (if j<2938 then 4 else (if j<2939 then 3 else 5)))))) else (if j<2969 then (if j<2954 then (if j<2947 then (if j<2943 then (if j<2941 then 6 else (if j<2942 then 1 else 4)) else (if j<2945 then 7 else (if j<2946 then 5 else 9))) else (if j<2950 then (if j<2948 then 10 else (if j<2949 then 1 else 4)) else (if j<2952 then (if j<2951 then 7 else 6) else (if j<2953 then 10 else 11)))) else (if j<2961 then 1 else (if j<2965 then (if j<2963 then 1 else (if j<2964 then 1 else 2)) else (if j<2967 then (if j<2966 then 2 else 4) else 1)))) else (if j<2983 then (if j<2976 then (if j<2972 then (if j<2970 then 2 else (if j<2971 then 4 else 1)) else (if j<2974 then (if j<2973 then 4 else 7) else (if j<2975 then 1 else 2))) else (if j<2979 then (if j<2977 then 2 else (if j<2978 then 4 else 1)) else (if j<2981 then (if j<2980 then 1 else 2) else (if j<2982 then 4 else 1)))) else (if j<2990 then (if j<2986 then (if j<2984 then 4 else (if j<2985 then 7 else 1)) else (if j<2988 then (if j<2987 then 1 else 2) else (if j<2989 then 2 else 4))) else (if j<2994 then (if j<2992 then (if j<2991 then 3 else 5) else 1) else (if j<2996 then (if j<2995 then 2 else 4) else (if j<2997 then 1 else 4)))))))) else (if j<3113 then (if j<3055 then (if j<3026 then (if j<3012 then (if j<3005 then (if j<3001 then (if j<2999 then 7 else (if j<3000 then 1 else 5)) else (if j<3003 then (if j<3002 then 8 else 1) else (if j<3004 then 2 else 3))) else (if j<3008 then (if j<3006 then 2 else (if j<3007 then 4 else 5)) else (if j<3010 then (if j<3009 then 3 else 5) else (if j<3011 then 6 else 1)))) else (if j<3019 then (if j<3015 then (if j<3013 then 1 else (if j<3014 then 2 else 4)) else (if j<3017 then (if j<3016 then 3 else 5) else (if j<3018 then 1 else 4))) else (if j<3022 then (if j<3020 then 7 else (if j<3021 then 5 else 9)) else (if j<3024 then (if j<3023 then 1 else 5) else (if j<3025 then 8 else 6))))) else (if j<3040 then (if j<3033 then (if j<3029 then (if j<3027 then 10 else 1) else (if j<3031 then 1 else (if j<3032 then 1 else 2))) else (if j<3036 then (if j<3034 then 4 else (if j<3035 then 1 else 4)) else (if j<3038 then (if j<3037 then 7 else 1) else 1))) else (if j<3047 then (if j<3043 then (if j<3041 then 19 else (if j<3042 then 1 else 4)) else (if j<3045 then (if j<3044 then 7 else 1) else (if j<3046 then 19 else 7))) else (if j<3051 then (if j<3049 then (if j<3048 then 12 else 1) else (if j<3050 then 1 else 2)) else (if j<3053 then (if j<3052 then 4 else 1) else (if j<3054 then 4 else 7)))))) else (if j<3084 then (if j<3069 then (if j<3062 then (if j<3058 then 1 else (if j<3060 then (if j<3059 then 19 else 1) else (if j<3061 then 4 else 7))) else (if j<3065 then (if j<3063 then 1 else (if j<3064 then 19 else 7)) else (if j<3067 then (if j<3066 then 12 else 1) else 1))) else (if j<3076 then (if j<3072 then (if j<3070 then 1 else (if j<3071 then 2 else 4)) else (if j<3074 then (if j<3073 then 3 else 5) else (if j<3075 then 1 else 4))) else (if j<3080 then (if j<3078 then (if j<3077 then 7 else 5) else (if j<3079 then 9 else 1)) else (if j<3082 then 1 else (if j<3083 then 19 else 1))))) else (if j<3098 then (if j<3091 then (if j<3087 then (if j<3085 then 4 else (if j<3086 then 7 else 1)) else (if j<3089 then (if j<3088 then 5 else 8) else (if j<3090 then 1 else 19))) else (if j<3094 then (if j<3092 then 7 else (if j<3093 then 12 else 19)) else (if j<3096 then (if j<3095 then 9 else 14) else 1))) else (if j<3105 then (if j<3101 then (if j<3099 then 1 else (if j<3100 then 2 else 4)) else (if j<3103 then (if j<3102 then 5 else 3) else (if j<3104 then 5 else 6))) else (if j<3109 then (if j<3107 then (if j<3106 then 1 else 4) else (if j<3108 then 7 else 8)) else (if j<3111 then (if j<3110 then 5 else 9) else (if j<3112 then 10 else 1))))))) else (if j<3171 then (if j<3142 then (if j<3127 then (if j<3120 then (if j<3116 then (if j<3114 then 1 else (if j<3115 then 1 else 19)) else (if j<3118 then (if j<3117 then 1 else 19) else (if j<3119 then 1 else 4))) else (if j<3123 then (if j<3121 then 7 else (if j<3122 then 5 else 9)) else (if j<3125 then (if j<3124 then 1 else 5) else (if j<3126 then 8 else 6)))) else (if j<3134 then (if j<3130 then (if j<3128 then 10 else (if j<3129 then 1 else 19)) else (if j<3132 then (if j<3131 then 7 else 12) else (if j<3133 then 8 else 14))) else (if j<3138 then (if j<3136 then (if j<3135 then 19 else 9) else (if j<3137 then 14 else 10)) else (if j<3140 then (if j<3139 then 16 else 1) else 1)))) else (if j<3156 then (if j<3149 then (if j<3145 then (if j<3143 then 1 else (if j<3144 then 1 else 2)) else (if j<3147 then (if j<3146 then 4 else 1) else (if j<3148 then 4 else 7))) else (if j<3152 then 1 else (if j<3154 then (if j<3153 then 19 else 1) else (if j<3155 then 4 else 7)))) else (if j<3163 then (if j<3159 then (if j<3157 then 1 else (if j<3158 then 19 else 7)) else (if j<3161 then (if j<3160 then 12 else 1) else 1)) else (if j<3167 then (if j<3165 then 1 else (if j<3166 then 2 else 4)) else (if j<3169 then (if j<3168 then 3 else 5) else (if j<3170 then 1 else 4)))))) else (if j<3200 then (if j<3185 then (if j<3178 then (if j<3174 then (if j<3172 then 7 else (if j<3173 then 5 else 9)) else (if j<3176 then (if j<3175 then 1 else 5) else (if j<3177 then 8 else 6))) else (if j<3181 then (if j<3179 then 10 else 1) else (if j<3183 then (if j<3182 then 1 else 19) else (if j<3184 then 1 else 4)))) else (if j<3192 then (if j<3188 then (if j<3186 then 7 else (if j<3187 then 1 else 5)) else (if j<3190 then (if j<3189 then 8 else 1) else (if j<3191 then 19 else 7))) else (if j<3196 then (if j<3194 then (if j<3193 then 12 else 19) else (if j<3195 then 9 else 14)) else (if j<3198 then (if j<3197 then 1 else 20) else (if j<3199 then 8 else 13))))) else (if j<3214 then (if j<3207 then (if j<3203 then (if j<3201 then 20 else (if j<3202 then 10 else 15)) else (if j<3205 then 1 else (if j<3206 then 1 else 2))) else (if j<3210 then (if j<3208 then 4 else (if j<3209 then 4 else 3)) else (if j<3212 then (if j<3211 then 5 else 6) else (if j<3213 then 1 else 4)))) else (if j<3221 then (if j<3217 then (if j<3215 then 7 else (if j<3216 then 7 else 5)) else (if j<3219 then (if j<3218 then 9 else 10) else (if j<3220 then 1 else 4))) else (if j<3225 then (if j<3223 then (if j<3222 then 7 else 6) else (if j<3224 then 10 else 11)) else (if j<3227 then 1 else (if j<3228 then 1 else 19))))))))) else (if j<3460 then (if j<3344 then (if j<3286 then (if j<3257 then (if j<3243 then (if j<3236 then (if j<3232 then (if j<3230 then 1 else (if j<3231 then 19 else 1)) else (if j<3234 then (if j<3233 then 4 else 7) else (if j<3235 then 4 else 7))) else (if j<3239 then (if j<3237 then 1 else (if j<3238 then 5 else 8)) else (if j<3241 then (if j<3240 then 6 else 10) else (if j<3242 then 1 else 19)))) else (if j<3250 then (if j<3246 then (if j<3244 then 7 else (if j<3245 then 12 else 7)) else (if j<3248 then (if j<3247 then 12 else 19) else (if j<3249 then 9 else 14))) else (if j<3253 then (if j<3251 then 10 else (if j<3252 then 16 else 1)) else (if j<3255 then (if j<3254 then 19 else 7) else (if j<3256 then 12 else 20))))) else (if j<3271 then (if j<3264 then (if j<3260 then (if j<3258 then 10 else (if j<3259 then 15 else 11)) else (if j<3262 then (if j<3261 then 17 else 1) else 1)) else 1) else (if j<3278 then (if j<3274 then 1 else (if j<3276 then 1 else (if j<3277 then 1 else 2))) else (if j<3282 then (if j<3280 then (if j<3279 then 2 else 4) else 1) else (if j<3284 then (if j<3283 then 2 else 4) else (if j<3285 then 1 else 4)))))) else (if j<3315 then (if j<3300 then (if j<3293 then (if j<3289 then (if j<3287 then 7 else 1) else (if j<3291 then (if j<3290 then 2 else 4) else (if j<3292 then 1 else 4))) else (if j<3296 then (if j<3294 then 7 else (if j<3295 then 1 else 2)) else (if j<3298 then (if j<3297 then 2 else 4) else 1))) else (if j<3307 then (if j<3303 then (if j<3301 then 2 else (if j<3302 then 4 else 1)) else (if j<3305 then (if j<3304 then 4 else 7) else 1)) else (if j<3311 then (if j<3309 then (if j<3308 then 1 else 2) else 4) else (if j<3313 then (if j<3312 then 1 else 4) else 7)))) else (if j<3329 then (if j<3322 then (if j<3318 then (if j<3316 then 1 else (if j<3317 then 1 else 2)) else (if j<3320 then (if j<3319 then 2 else 4) else 1)) else (if j<3325 then (if j<3323 then 2 else (if j<3324 then 4 else 1)) else (if j<3327 then (if j<3326 then 4 else 7) else (if j<3328 then 1 else 2)))) else (if j<3336 then (if j<3332 then (if j<3330 then 3 else (if j<3331 then 2 else 4)) else (if j<3334 then (if j<3333 then 5 else 3) else (if j<3335 then 5 else 6))) else (if j<3340 then (if j<3338 then 1 else (if j<3339 then 2 else 4)) else (if j<3342 then (if j<3341 then 3 else 5) else (if j<3343 then 1 else 4))))))) else (if j<3402 then (if j<3373 then (if j<3358 then (if j<3351 then (if j<3347 then (if j<3345 then 7 else (if j<3346 then 5 else 9)) else (if j<3349 then (if j<3348 then 1 else 5) else (if j<3350 then 8 else 6))) else (if j<3354 then (if j<3352 then 10 else 1) else (if j<3356 then (if j<3355 then 1 else 2) else 4))) else (if j<3365 then (if j<3361 then (if j<3359 then 3 else (if j<3360 then 5 else 6)) else (if j<3363 then (if j<3362 then 1 else 4) else 7)) else (if j<3369 then (if j<3367 then (if j<3366 then 5 else 9) else (if j<3368 then 10 else 1)) else (if j<3371 then (if j<3370 then 4 else 7) else (if j<3372 then 6 else 10))))) else (if j<3387 then (if j<3380 then (if j<3376 then (if j<3374 then 11 else 1) else (if j<3378 then 1 else (if j<3379 then 1 else 2))) else (if j<3383 then (if j<3381 then 4 else (if j<3382 then 1 else 4)) else (if j<3385 then (if j<3384 then 7 else 1) else 1))) else (if j<3394 then (if j<3390 then (if j<3388 then 19 else (if j<3389 then 1 else 4)) else (if j<3392 then (if j<3391 then 7 else 1) else (if j<3393 then 19 else 7))) else (if j<3398 then (if j<3396 then (if j<3395 then 12 else 1) else 1) else (if j<3400 then (if j<3399 then 19 else 1) else (if j<3401 then 4 else 7)))))) else (if j<3431 then (if j<3416 then (if j<3409 then (if j<3405 then (if j<3403 then 1 else (if j<3404 then 19 else 7)) else (if j<3407 then (if j<3406 then 12 else 1) else (if j<3408 then 1 else 2))) else (if j<3412 then (if j<3410 then 4 else (if j<3411 then 1 else 4)) else (if j<3414 then (if j<3413 then 7 else 1) else 1))) else (if j<3423 then (if j<3419 then (if j<3417 then 19 else (if j<3418 then 1 else 4)) else (if j<3421 then (if j<3420 then 7 else 1) else (if j<3422 then 19 else 7))) else (if j<3427 then (if j<3425 then (if j<3424 then 12 else 1) else 1) else (if j<3429 then (if j<3428 then 1 else 19) else (if j<3430 then 19 else 1))))) else (if j<3445 then (if j<3438 then (if j<3434 then (if j<3432 then 4 else 7) else (if j<3436 then (if j<3435 then 1 else 19) else (if j<3437 then 7 else 12))) else (if j<3441 then (if j<3439 then 12 else 1) else (if j<3443 then 1 else (if j<3444 then 2 else 4)))) else (if j<3452 then (if j<3448 then (if j<3446 then 1 else (if j<3447 then 4 else 7)) else (if j<3450 then 1 else (if j<3451 then 1 else 19))) else (if j<3456 then (if j<3454 then (if j<3453 then 1 else 4) else (if j<3455 then 7 else 1)) else (if j<3458 then (if j<3457 then 19 else 7) else (if j<3459 then 12 else 1)))))))) else (if j<3575 then (if j<3517 then (if j<3488 then (if j<3474 then (if j<3467 then (if j<3463 then (if j<3461 then 1 else (if j<3462 then 1 else 2)) else (if j<3465 then (if j<3464 then 4 else 5) else (if j<3466 then 3 else 5))) else (if j<3470 then (if j<3468 then 6 else (if j<3469 then 1 else 4)) else (if j<3472 then (if j<3471 then 7 else 8) else (if j<3473 then 5 else 9)))) else (if j<3481 then (if j<3477 then (if j<3475 then 10 else 1) else (if j<3479 then (if j<3478 then 1 else 19) else (if j<3480 then 1 else 19))) else (if j<3484 then (if j<3482 then 1 else (if j<3483 then 4 else 7)) else (if j<3486 then (if j<3485 then 5 else 9) else (if j<3487 then 1 else 5))))) else (if j<3502 then (if j<3495 then (if j<3491 then (if j<3489 then 8 else (if j<3490 then 6 else 10)) else (if j<3493 then (if j<3492 then 1 else 19) else (if j<3494 then 7 else 12))) else (if j<3498 then (if j<3496 then 8 else (if j<3497 then 14 else 19)) else (if j<3500 then (if j<3499 then 9 else 14) else (if j<3501 then 10 else 16)))) else (if j<3509 then (if j<3505 then 1 else (if j<3507 then (if j<3506 then 1 else 19) else (if j<3508 then 19 else 1))) else (if j<3513 then (if j<3511 then (if j<3510 then 19 else 20) else (if j<3512 then 1 else 4)) else (if j<3515 then 7 else (if j<3516 then 5 else 9)))))) else (if j<3546 then (if j<3531 then (if j<3524 then (if j<3520 then (if j<3518 then 10 else (if j<3519 then 1 else 4)) else (if j<3522 then (if j<3521 then 7 else 6) else (if j<3523 then 10 else 11))) else (if j<3527 then (if j<3525 then 1 else (if j<3526 then 19 else 7)) else (if j<3529 then 12 else (if j<3530 then 8 else 14)))) else (if j<3538 then (if j<3534 then (if j<3532 then 15 else (if j<3533 then 19 else 7)) else (if j<3536 then (if j<3535 then 12 else 10) else (if j<3537 then 16 else 17))) else (if j<3542 then 1 else (if j<3544 then (if j<3543 then 1 else 2) else (if j<3545 then 4 else 1))))) else (if j<3560 then (if j<3553 then (if j<3549 then (if j<3547 then 4 else (if j<3548 then 7 else 1)) else (if j<3551 then 1 else (if j<3552 then 19 else 1))) else (if j<3556 then (if j<3554 then 4 else (if j<3555 then 7 else 1)) else (if j<3558 then (if j<3557 then 19 else 7) else (if j<3559 then 12 else 1)))) else (if j<3567 then (if j<3563 then 1 else (if j<3565 then (if j<3564 then 1 else 2) else (if j<3566 then 4 else 1))) else (if j<3571 then (if j<3569 then (if j<3568 then 4 else 7) else (if j<3570 then 1 else 4)) else (if j<3573 then (if j<3572 then 7 else 1) else 1)))))) else (if j<3633 then (if j<3604 then (if j<3589 then (if j<3582 then (if j<3578 then (if j<3576 then 19 else (if j<3577 then 1 else 4)) else (if j<3580 then (if j<3579 then 7 else 1) else (if j<3581 then 19 else 7))) else (if j<3585 then (if j<3583 then 12 else (if j<3584 then 1 else 19)) else (if j<3587 then (if j<3586 then 7 else 12) else 1))) else (if j<3596 then (if j<3592 then (if j<3590 then 1 else (if j<3591 then 2 else 4)) else (if j<3594 then (if j<3593 then 4 else 3) else (if j<3595 then 5 else 6))) else (if j<3600 then (if j<3598 then (if j<3597 then 1 else 4) else 7) else (if j<3602 then (if j<3601 then 5 else 9) else (if j<3603 then 10 else 1))))) else (if j<3618 then (if j<3611 then (if j<3607 then (if j<3605 then 4 else (if j<3606 then 7 else 6)) else (if j<3609 then (if j<3608 then 10 else 11) else 1)) else (if j<3614 then (if j<3612 then 1 else (if j<3613 then 19 else 1)) else (if j<3616 then (if j<3615 then 19 else 1) else (if j<3617 then 4 else 7)))) else (if j<3625 then (if j<3621 then (if j<3619 then 4 else (if j<3620 then 7 else 1)) else (if j<3623 then (if j<3622 then 5 else 8) else (if j<3624 then 6 else 10))) else (if j<3629 then (if j<3627 then (if j<3626 then 1 else 19) else (if j<3628 then 7 else 12)) else (if j<3631 then (if j<3630 then 7 else 12) else (if j<3632 then 19 else 9)))))) else (if j<3662 then (if j<3647 then (if j<3640 then (if j<3636 then (if j<3634 then 14 else (if j<3635 then 10 else 16)) else (if j<3638 then (if j<3637 then 1 else 19) else (if j<3639 then 7 else 12))) else (if j<3643 then (if j<3641 then 20 else (if j<3642 then 10 else 15)) else (if j<3645 then (if j<3644 then 11 else 17) else 1))) else (if j<3654 then (if j<3650 then (if j<3648 then 1 else (if j<3649 then 1 else 19)) else (if j<3652 then (if j<3651 then 19 else 1) else (if j<3653 then 19 else 20))) else (if j<3658 then (if j<3656 then (if j<3655 then 1 else 4) else 7) else (if j<3660 then (if j<3659 then 4 else 7) else (if j<3661 then 21 else 1))))) else (if j<3676 then (if j<3669 then (if j<3665 then (if j<3663 then 4 else (if j<3664 then 7 else 6)) else (if j<3667 then (if j<3666 then 10 else 11) else (if j<3668 then 1 else 19))) else (if j<3672 then (if j<3670 then 7 else 12) else (if j<3674 then (if j<3673 then 7 else 12) else (if j<3675 then 22 else 19)))) else (if j<3683 then (if j<3679 then (if j<3677 then 7 else (if j<3678 then 12 else 10)) else (if j<3681 then (if j<3680 then 16 else 17) else (if j<3682 then 1 else 19))) else (if j<3687 then (if j<3685 then (if j<3684 then 7 else 12) else (if j<3686 then 20 else 21)) else (if j<3689 then (if j<3688 then 22 else 11) else (if j<3690 then 17 else 18))))))))))))
def vectorValue (j : ℕ) : List ℕ :=
  (if j<11 then (if j<5 then (if j<2 then (if j<1 then [1, 46, 548, 3096, 12467, 41012, 116692, 296646, 688533, 1482310, 2995516, 5735542, 10482777] else [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) else (if j<3 then [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] else (if j<4 then [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91] else [1, 4, 9, 16, 25, 36, 49, 64, 81, 100, 121, 144, 169]))) else (if j<8 then (if j<6 then [1, 6, 18, 40, 75, 126, 196, 288, 405, 550, 726, 936, 1183] else (if j<7 then [1, 9, 36, 100, 225, 441, 784, 1296, 2025, 3025, 4356, 6084, 8281] else [1, 7, 20, 44, 83, 141, 222, 330, 469, 643, 856, 1112, 1415])) else (if j<9 then [1, 10, 37, 100, 224, 441, 790, 1317, 2075, 3124, 4531, 6370, 8722] else (if j<10 then [1, 11, 46, 132, 305, 611, 1106, 1856, 2937, 4435, 6446, 9076, 12441] else [1, 16, 88, 312, 858, 1994, 4109, 7736, 13575, 22516, 35662, 54352, 80184])))) else (if j<17 then (if j<14 then (if j<12 then [1, 22, 142, 582, 1833, 4828, 11160, 23346, 45137, 81874, 140890, 231958, 367785] else (if j<13 then [1, 11, 38, 96, 209, 409, 736, 1238, 1971, 2999, 4394, 6236, 8613] else [1, 15, 67, 204, 517, 1154, 2335, 4367, 7659, 12737, 20259, 31030, 46017])) else (if j<15 then [1, 17, 85, 285, 769, 1785, 3702, 7035, 12470, 20889, 33395, 51337, 76335] else (if j<16 then [1, 24, 157, 641, 2033, 5424, 12722, 26998, 52895, 97100, 168879, 280675, 448769] else [1, 27, 200, 886, 2939, 8041, 19138, 40972, 80709, 148663, 259116, 431234, 690079]))) else (if j<20 then (if j<18 then [1, 36, 307, 1545, 5808, 17898, 47602, 112964, 244793, 492612, 932253, 1675303, 2880606] else (if j<19 then [1, 46, 430, 2326, 9559, 32524, 95662, 250334, 595345, 1307778, 2687208, 5216776, 9645013] else [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2])) else (if j<21 then [1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] else (if j<22 then [1, 10, 32, 74, 144, 250, 400, 602, 864, 1194, 1600, 2090, 2672] else [1, 15, 59, 157, 352, 704, 1289, 2199, 3542, 5442, 8039, 11489, 15964])))))
def vectors (i : Fin 3691) : List ℕ := vectorValue (vectorClass i)
def v (k : Fin 13) (i : Fin 3691) : ℕ := (vectors i)[k.val]!
def accepted (_ : Fin 3691) : ℕ := 1
end A224258Table

namespace A224258Certificate
open A224258Proof A224258Table A224258Count

def tableIndex (n : ℕ) : Fin 3691 := ⟨n % 3691, Nat.mod_lt _ (by decide)⟩
def LocalCheck (i : Fin 3691) : Prop :=
  allCols.filterMap (step (state i)) = (succ i).map state
def NumericCheck (s : Fin 3691) : Prop :=
  v 0 s = 1 ∧ (∀ k : Fin 12, ((succ s).map (v k.castSucc)).sum = v k.succ s) ∧
  v 12 s + 36 * v 10 s + 126 * v 8 s + 84 * v 6 s + 9 * v 4 s =
      9 * v 11 s + 84 * v 9 s + 126 * v 7 s + 36 * v 5 s + v 3 s
instance (i : Fin 3691) : Decidable (LocalCheck i) := inferInstanceAs
  (Decidable (allCols.filterMap (step (state i)) = (succ i).map state))
instance (i : Fin 3691) : Decidable (NumericCheck i) := by unfold NumericCheck; infer_instance

def LocalBlock (b : ℕ) : Prop := ∀ j : Fin 32, LocalCheck (tableIndex (32 * b + j.val))
def NumericBlock (b : ℕ) : Prop := ∀ j : Fin 32, NumericCheck (tableIndex (32 * b + j.val))
instance (b : ℕ) : Decidable (LocalBlock b) := inferInstanceAs
  (Decidable (∀ j : Fin 32, LocalCheck (tableIndex (32 * b + j.val))))
instance (b : ℕ) : Decidable (NumericBlock b) := inferInstanceAs
  (Decidable (∀ j : Fin 32, NumericCheck (tableIndex (32 * b + j.val))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_0 : PLift (NumericBlock 0) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_1 : PLift (NumericBlock 1) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_2 : PLift (NumericBlock 2) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_3 : PLift (NumericBlock 3) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_4 : PLift (NumericBlock 4) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_5 : PLift (NumericBlock 5) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_6 : PLift (NumericBlock 6) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_7 : PLift (NumericBlock 7) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_8 : PLift (NumericBlock 8) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_9 : PLift (NumericBlock 9) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_10 : PLift (NumericBlock 10) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_11 : PLift (NumericBlock 11) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_12 : PLift (NumericBlock 12) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_13 : PLift (NumericBlock 13) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_14 : PLift (NumericBlock 14) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_15 : PLift (NumericBlock 15) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_16 : PLift (NumericBlock 16) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_17 : PLift (NumericBlock 17) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_18 : PLift (NumericBlock 18) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_19 : PLift (NumericBlock 19) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_20 : PLift (NumericBlock 20) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_21 : PLift (NumericBlock 21) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_22 : PLift (NumericBlock 22) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_23 : PLift (NumericBlock 23) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_24 : PLift (NumericBlock 24) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_25 : PLift (NumericBlock 25) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_26 : PLift (NumericBlock 26) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_27 : PLift (NumericBlock 27) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_28 : PLift (NumericBlock 28) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_29 : PLift (NumericBlock 29) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_30 : PLift (NumericBlock 30) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_31 : PLift (NumericBlock 31) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_32 : PLift (NumericBlock 32) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_33 : PLift (NumericBlock 33) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_34 : PLift (NumericBlock 34) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_35 : PLift (NumericBlock 35) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_36 : PLift (NumericBlock 36) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_37 : PLift (NumericBlock 37) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_38 : PLift (NumericBlock 38) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_39 : PLift (NumericBlock 39) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_40 : PLift (NumericBlock 40) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_41 : PLift (NumericBlock 41) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_42 : PLift (NumericBlock 42) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_43 : PLift (NumericBlock 43) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_44 : PLift (NumericBlock 44) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_45 : PLift (NumericBlock 45) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_46 : PLift (NumericBlock 46) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_47 : PLift (NumericBlock 47) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_48 : PLift (NumericBlock 48) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_49 : PLift (NumericBlock 49) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_50 : PLift (NumericBlock 50) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_51 : PLift (NumericBlock 51) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_52 : PLift (NumericBlock 52) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_53 : PLift (NumericBlock 53) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_54 : PLift (NumericBlock 54) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_55 : PLift (NumericBlock 55) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_56 : PLift (NumericBlock 56) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_57 : PLift (NumericBlock 57) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_58 : PLift (NumericBlock 58) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_59 : PLift (NumericBlock 59) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_60 : PLift (NumericBlock 60) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_61 : PLift (NumericBlock 61) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_62 : PLift (NumericBlock 62) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_63 : PLift (NumericBlock 63) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_64 : PLift (NumericBlock 64) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_65 : PLift (NumericBlock 65) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_66 : PLift (NumericBlock 66) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_67 : PLift (NumericBlock 67) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_68 : PLift (NumericBlock 68) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_69 : PLift (NumericBlock 69) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_70 : PLift (NumericBlock 70) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_71 : PLift (NumericBlock 71) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_72 : PLift (NumericBlock 72) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_73 : PLift (NumericBlock 73) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_74 : PLift (NumericBlock 74) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_75 : PLift (NumericBlock 75) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_76 : PLift (NumericBlock 76) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_77 : PLift (NumericBlock 77) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_78 : PLift (NumericBlock 78) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_79 : PLift (NumericBlock 79) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_80 : PLift (NumericBlock 80) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_81 : PLift (NumericBlock 81) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_82 : PLift (NumericBlock 82) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_83 : PLift (NumericBlock 83) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_84 : PLift (NumericBlock 84) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_85 : PLift (NumericBlock 85) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_86 : PLift (NumericBlock 86) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_87 : PLift (NumericBlock 87) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_88 : PLift (NumericBlock 88) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_89 : PLift (NumericBlock 89) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_90 : PLift (NumericBlock 90) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_91 : PLift (NumericBlock 91) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_92 : PLift (NumericBlock 92) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_93 : PLift (NumericBlock 93) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_94 : PLift (NumericBlock 94) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_95 : PLift (NumericBlock 95) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_96 : PLift (NumericBlock 96) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_97 : PLift (NumericBlock 97) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_98 : PLift (NumericBlock 98) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_99 : PLift (NumericBlock 99) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_100 : PLift (NumericBlock 100) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_101 : PLift (NumericBlock 101) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_102 : PLift (NumericBlock 102) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_103 : PLift (NumericBlock 103) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_104 : PLift (NumericBlock 104) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_105 : PLift (NumericBlock 105) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_106 : PLift (NumericBlock 106) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_107 : PLift (NumericBlock 107) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_108 : PLift (NumericBlock 108) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_109 : PLift (NumericBlock 109) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_110 : PLift (NumericBlock 110) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_111 : PLift (NumericBlock 111) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_112 : PLift (NumericBlock 112) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_113 : PLift (NumericBlock 113) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_114 : PLift (NumericBlock 114) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_115 : PLift (NumericBlock 115) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
theorem numeric_blocks : ∀ b : Fin 116, NumericBlock b.val := by
  intro b
  fin_cases b

  · exact numeric_blocks_0.down

  · exact numeric_blocks_1.down

  · exact numeric_blocks_2.down

  · exact numeric_blocks_3.down

  · exact numeric_blocks_4.down

  · exact numeric_blocks_5.down

  · exact numeric_blocks_6.down

  · exact numeric_blocks_7.down

  · exact numeric_blocks_8.down

  · exact numeric_blocks_9.down

  · exact numeric_blocks_10.down

  · exact numeric_blocks_11.down

  · exact numeric_blocks_12.down

  · exact numeric_blocks_13.down

  · exact numeric_blocks_14.down

  · exact numeric_blocks_15.down

  · exact numeric_blocks_16.down

  · exact numeric_blocks_17.down

  · exact numeric_blocks_18.down

  · exact numeric_blocks_19.down

  · exact numeric_blocks_20.down

  · exact numeric_blocks_21.down

  · exact numeric_blocks_22.down

  · exact numeric_blocks_23.down

  · exact numeric_blocks_24.down

  · exact numeric_blocks_25.down

  · exact numeric_blocks_26.down

  · exact numeric_blocks_27.down

  · exact numeric_blocks_28.down

  · exact numeric_blocks_29.down

  · exact numeric_blocks_30.down

  · exact numeric_blocks_31.down

  · exact numeric_blocks_32.down

  · exact numeric_blocks_33.down

  · exact numeric_blocks_34.down

  · exact numeric_blocks_35.down

  · exact numeric_blocks_36.down

  · exact numeric_blocks_37.down

  · exact numeric_blocks_38.down

  · exact numeric_blocks_39.down

  · exact numeric_blocks_40.down

  · exact numeric_blocks_41.down

  · exact numeric_blocks_42.down

  · exact numeric_blocks_43.down

  · exact numeric_blocks_44.down

  · exact numeric_blocks_45.down

  · exact numeric_blocks_46.down

  · exact numeric_blocks_47.down

  · exact numeric_blocks_48.down

  · exact numeric_blocks_49.down

  · exact numeric_blocks_50.down

  · exact numeric_blocks_51.down

  · exact numeric_blocks_52.down

  · exact numeric_blocks_53.down

  · exact numeric_blocks_54.down

  · exact numeric_blocks_55.down

  · exact numeric_blocks_56.down

  · exact numeric_blocks_57.down

  · exact numeric_blocks_58.down

  · exact numeric_blocks_59.down

  · exact numeric_blocks_60.down

  · exact numeric_blocks_61.down

  · exact numeric_blocks_62.down

  · exact numeric_blocks_63.down

  · exact numeric_blocks_64.down

  · exact numeric_blocks_65.down

  · exact numeric_blocks_66.down

  · exact numeric_blocks_67.down

  · exact numeric_blocks_68.down

  · exact numeric_blocks_69.down

  · exact numeric_blocks_70.down

  · exact numeric_blocks_71.down

  · exact numeric_blocks_72.down

  · exact numeric_blocks_73.down

  · exact numeric_blocks_74.down

  · exact numeric_blocks_75.down

  · exact numeric_blocks_76.down

  · exact numeric_blocks_77.down

  · exact numeric_blocks_78.down

  · exact numeric_blocks_79.down

  · exact numeric_blocks_80.down

  · exact numeric_blocks_81.down

  · exact numeric_blocks_82.down

  · exact numeric_blocks_83.down

  · exact numeric_blocks_84.down

  · exact numeric_blocks_85.down

  · exact numeric_blocks_86.down

  · exact numeric_blocks_87.down

  · exact numeric_blocks_88.down

  · exact numeric_blocks_89.down

  · exact numeric_blocks_90.down

  · exact numeric_blocks_91.down

  · exact numeric_blocks_92.down

  · exact numeric_blocks_93.down

  · exact numeric_blocks_94.down

  · exact numeric_blocks_95.down

  · exact numeric_blocks_96.down

  · exact numeric_blocks_97.down

  · exact numeric_blocks_98.down

  · exact numeric_blocks_99.down

  · exact numeric_blocks_100.down

  · exact numeric_blocks_101.down

  · exact numeric_blocks_102.down

  · exact numeric_blocks_103.down

  · exact numeric_blocks_104.down

  · exact numeric_blocks_105.down

  · exact numeric_blocks_106.down

  · exact numeric_blocks_107.down

  · exact numeric_blocks_108.down

  · exact numeric_blocks_109.down

  · exact numeric_blocks_110.down

  · exact numeric_blocks_111.down

  · exact numeric_blocks_112.down

  · exact numeric_blocks_113.down

  · exact numeric_blocks_114.down

  · exact numeric_blocks_115.down


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_0 : PLift (LocalBlock 0) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_1 : PLift (LocalBlock 1) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_2 : PLift (LocalBlock 2) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_3 : PLift (LocalBlock 3) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_4 : PLift (LocalBlock 4) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_5 : PLift (LocalBlock 5) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_6 : PLift (LocalBlock 6) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_7 : PLift (LocalBlock 7) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_8 : PLift (LocalBlock 8) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_9 : PLift (LocalBlock 9) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_10 : PLift (LocalBlock 10) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_11 : PLift (LocalBlock 11) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_12 : PLift (LocalBlock 12) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_13 : PLift (LocalBlock 13) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_14 : PLift (LocalBlock 14) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_15 : PLift (LocalBlock 15) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_16 : PLift (LocalBlock 16) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_17 : PLift (LocalBlock 17) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_18 : PLift (LocalBlock 18) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_19 : PLift (LocalBlock 19) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_20 : PLift (LocalBlock 20) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_21 : PLift (LocalBlock 21) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_22 : PLift (LocalBlock 22) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_23 : PLift (LocalBlock 23) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_24 : PLift (LocalBlock 24) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_25 : PLift (LocalBlock 25) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_26 : PLift (LocalBlock 26) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_27 : PLift (LocalBlock 27) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_28 : PLift (LocalBlock 28) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_29 : PLift (LocalBlock 29) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_30 : PLift (LocalBlock 30) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_31 : PLift (LocalBlock 31) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_32 : PLift (LocalBlock 32) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_33 : PLift (LocalBlock 33) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_34 : PLift (LocalBlock 34) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_35 : PLift (LocalBlock 35) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_36 : PLift (LocalBlock 36) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_37 : PLift (LocalBlock 37) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_38 : PLift (LocalBlock 38) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_39 : PLift (LocalBlock 39) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_40 : PLift (LocalBlock 40) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_41 : PLift (LocalBlock 41) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_42 : PLift (LocalBlock 42) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_43 : PLift (LocalBlock 43) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_44 : PLift (LocalBlock 44) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_45 : PLift (LocalBlock 45) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_46 : PLift (LocalBlock 46) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_47 : PLift (LocalBlock 47) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_48 : PLift (LocalBlock 48) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_49 : PLift (LocalBlock 49) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_50 : PLift (LocalBlock 50) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_51 : PLift (LocalBlock 51) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_52 : PLift (LocalBlock 52) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_53 : PLift (LocalBlock 53) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_54 : PLift (LocalBlock 54) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_55 : PLift (LocalBlock 55) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_56 : PLift (LocalBlock 56) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_57 : PLift (LocalBlock 57) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_58 : PLift (LocalBlock 58) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_59 : PLift (LocalBlock 59) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_60 : PLift (LocalBlock 60) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_61 : PLift (LocalBlock 61) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_62 : PLift (LocalBlock 62) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_63 : PLift (LocalBlock 63) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_64 : PLift (LocalBlock 64) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_65 : PLift (LocalBlock 65) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_66 : PLift (LocalBlock 66) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_67 : PLift (LocalBlock 67) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_68 : PLift (LocalBlock 68) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_69 : PLift (LocalBlock 69) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_70 : PLift (LocalBlock 70) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_71 : PLift (LocalBlock 71) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_72 : PLift (LocalBlock 72) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_73 : PLift (LocalBlock 73) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_74 : PLift (LocalBlock 74) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_75 : PLift (LocalBlock 75) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_76 : PLift (LocalBlock 76) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_77 : PLift (LocalBlock 77) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_78 : PLift (LocalBlock 78) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_79 : PLift (LocalBlock 79) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_80 : PLift (LocalBlock 80) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_81 : PLift (LocalBlock 81) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_82 : PLift (LocalBlock 82) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_83 : PLift (LocalBlock 83) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_84 : PLift (LocalBlock 84) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_85 : PLift (LocalBlock 85) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_86 : PLift (LocalBlock 86) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_87 : PLift (LocalBlock 87) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_88 : PLift (LocalBlock 88) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_89 : PLift (LocalBlock 89) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_90 : PLift (LocalBlock 90) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_91 : PLift (LocalBlock 91) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_92 : PLift (LocalBlock 92) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_93 : PLift (LocalBlock 93) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_94 : PLift (LocalBlock 94) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_95 : PLift (LocalBlock 95) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_96 : PLift (LocalBlock 96) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_97 : PLift (LocalBlock 97) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_98 : PLift (LocalBlock 98) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_99 : PLift (LocalBlock 99) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_100 : PLift (LocalBlock 100) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_101 : PLift (LocalBlock 101) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_102 : PLift (LocalBlock 102) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_103 : PLift (LocalBlock 103) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_104 : PLift (LocalBlock 104) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_105 : PLift (LocalBlock 105) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_106 : PLift (LocalBlock 106) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_107 : PLift (LocalBlock 107) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_108 : PLift (LocalBlock 108) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_109 : PLift (LocalBlock 109) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_110 : PLift (LocalBlock 110) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_111 : PLift (LocalBlock 111) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_112 : PLift (LocalBlock 112) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_113 : PLift (LocalBlock 113) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_114 : PLift (LocalBlock 114) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_115 : PLift (LocalBlock 115) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
theorem local_blocks : ∀ b : Fin 116, LocalBlock b.val := by
  intro b
  fin_cases b

  · exact local_blocks_0.down

  · exact local_blocks_1.down

  · exact local_blocks_2.down

  · exact local_blocks_3.down

  · exact local_blocks_4.down

  · exact local_blocks_5.down

  · exact local_blocks_6.down

  · exact local_blocks_7.down

  · exact local_blocks_8.down

  · exact local_blocks_9.down

  · exact local_blocks_10.down

  · exact local_blocks_11.down

  · exact local_blocks_12.down

  · exact local_blocks_13.down

  · exact local_blocks_14.down

  · exact local_blocks_15.down

  · exact local_blocks_16.down

  · exact local_blocks_17.down

  · exact local_blocks_18.down

  · exact local_blocks_19.down

  · exact local_blocks_20.down

  · exact local_blocks_21.down

  · exact local_blocks_22.down

  · exact local_blocks_23.down

  · exact local_blocks_24.down

  · exact local_blocks_25.down

  · exact local_blocks_26.down

  · exact local_blocks_27.down

  · exact local_blocks_28.down

  · exact local_blocks_29.down

  · exact local_blocks_30.down

  · exact local_blocks_31.down

  · exact local_blocks_32.down

  · exact local_blocks_33.down

  · exact local_blocks_34.down

  · exact local_blocks_35.down

  · exact local_blocks_36.down

  · exact local_blocks_37.down

  · exact local_blocks_38.down

  · exact local_blocks_39.down

  · exact local_blocks_40.down

  · exact local_blocks_41.down

  · exact local_blocks_42.down

  · exact local_blocks_43.down

  · exact local_blocks_44.down

  · exact local_blocks_45.down

  · exact local_blocks_46.down

  · exact local_blocks_47.down

  · exact local_blocks_48.down

  · exact local_blocks_49.down

  · exact local_blocks_50.down

  · exact local_blocks_51.down

  · exact local_blocks_52.down

  · exact local_blocks_53.down

  · exact local_blocks_54.down

  · exact local_blocks_55.down

  · exact local_blocks_56.down

  · exact local_blocks_57.down

  · exact local_blocks_58.down

  · exact local_blocks_59.down

  · exact local_blocks_60.down

  · exact local_blocks_61.down

  · exact local_blocks_62.down

  · exact local_blocks_63.down

  · exact local_blocks_64.down

  · exact local_blocks_65.down

  · exact local_blocks_66.down

  · exact local_blocks_67.down

  · exact local_blocks_68.down

  · exact local_blocks_69.down

  · exact local_blocks_70.down

  · exact local_blocks_71.down

  · exact local_blocks_72.down

  · exact local_blocks_73.down

  · exact local_blocks_74.down

  · exact local_blocks_75.down

  · exact local_blocks_76.down

  · exact local_blocks_77.down

  · exact local_blocks_78.down

  · exact local_blocks_79.down

  · exact local_blocks_80.down

  · exact local_blocks_81.down

  · exact local_blocks_82.down

  · exact local_blocks_83.down

  · exact local_blocks_84.down

  · exact local_blocks_85.down

  · exact local_blocks_86.down

  · exact local_blocks_87.down

  · exact local_blocks_88.down

  · exact local_blocks_89.down

  · exact local_blocks_90.down

  · exact local_blocks_91.down

  · exact local_blocks_92.down

  · exact local_blocks_93.down

  · exact local_blocks_94.down

  · exact local_blocks_95.down

  · exact local_blocks_96.down

  · exact local_blocks_97.down

  · exact local_blocks_98.down

  · exact local_blocks_99.down

  · exact local_blocks_100.down

  · exact local_blocks_101.down

  · exact local_blocks_102.down

  · exact local_blocks_103.down

  · exact local_blocks_104.down

  · exact local_blocks_105.down

  · exact local_blocks_106.down

  · exact local_blocks_107.down

  · exact local_blocks_108.down

  · exact local_blocks_109.down

  · exact local_blocks_110.down

  · exact local_blocks_111.down

  · exact local_blocks_112.down

  · exact local_blocks_113.down

  · exact local_blocks_114.down

  · exact local_blocks_115.down


theorem covered (P : Fin 3691 → Prop)
    (h : ∀ b : Fin 116, ∀ j : Fin 32, P (tableIndex (32 * b.val + j.val))) :
    ∀ i, P i := by
  intro i
  let b : Fin 116 := ⟨i.val / 32, by omega⟩
  let j : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have he : tableIndex (32 * b.val + j.val) = i := by
    apply Fin.ext
    simp only [tableIndex, b, j]
    omega
  simpa only [he] using h b j

theorem local_table (i : Fin 3691) :
    allCols.filterMap (step (state i)) = (succ i).map state :=
  covered LocalCheck local_blocks i

theorem numeric_table (i : Fin 3691) : NumericCheck i :=
  covered NumericCheck numeric_blocks i

theorem state_zero : state 0 = start := by decide +kernel

theorem paths_vectors (k : Fin 13) (i : Fin 3691) :
    paths succ accepted k.val i = v k i :=
  paths_eq_vectors succ accepted v (fun s => (numeric_table s).1)
    (fun k s => (numeric_table s).2.1 k) k i

theorem recurrence_base (s : Fin 3691) :
    paths succ accepted 12 s + 36 * paths succ accepted 10 s + 126 * paths succ accepted 8 s + 84 * paths succ accepted 6 s + 9 * paths succ accepted 4 s =
      9 * paths succ accepted 11 s + 84 * paths succ accepted 9 s + 126 * paths succ accepted 7 s + 36 * paths succ accepted 5 s + paths succ accepted 3 s := by
  have hv (n : Fin 13) := paths_vectors n s
  change paths succ accepted (12 : Fin 13).val s + 36 * paths succ accepted (10 : Fin 13).val s + 126 * paths succ accepted (8 : Fin 13).val s + 84 * paths succ accepted (6 : Fin 13).val s + 9 * paths succ accepted (4 : Fin 13).val s =
      9 * paths succ accepted (11 : Fin 13).val s + 84 * paths succ accepted (9 : Fin 13).val s + 126 * paths succ accepted (7 : Fin 13).val s + 36 * paths succ accepted (5 : Fin 13).val s + paths succ accepted (3 : Fin 13).val s
  simp only [hv]
  exact (numeric_table s).2.2
end A224258Certificate

namespace A224258Table
open A224258Count A224258Certificate

def indexedCount (n : ℕ) : ℕ := paths succ accepted n 0

theorem indexed_vector (k : Fin 13) : indexedCount k.val = v k 0 := paths_vectors k 0

theorem initial_1 : indexedCount 1 = 46 := by
  have h := indexed_vector (1 : Fin 13)
  have hv : v 1 0 = 46 := by decide +kernel
  exact h.trans hv

theorem initial_2 : indexedCount 2 = 548 := by
  have h := indexed_vector (2 : Fin 13)
  have hv : v 2 0 = 548 := by decide +kernel
  exact h.trans hv

theorem initial_3 : indexedCount 3 = 3096 := by
  have h := indexed_vector (3 : Fin 13)
  have hv : v 3 0 = 3096 := by decide +kernel
  exact h.trans hv

theorem initial_4 : indexedCount 4 = 12467 := by
  have h := indexed_vector (4 : Fin 13)
  have hv : v 4 0 = 12467 := by decide +kernel
  exact h.trans hv

theorem initial_5 : indexedCount 5 = 41012 := by
  have h := indexed_vector (5 : Fin 13)
  have hv : v 5 0 = 41012 := by decide +kernel
  exact h.trans hv

theorem initial_6 : indexedCount 6 = 116692 := by
  have h := indexed_vector (6 : Fin 13)
  have hv : v 6 0 = 116692 := by decide +kernel
  exact h.trans hv

theorem initial_7 : indexedCount 7 = 296646 := by
  have h := indexed_vector (7 : Fin 13)
  have hv : v 7 0 = 296646 := by decide +kernel
  exact h.trans hv

theorem initial_8 : indexedCount 8 = 688533 := by
  have h := indexed_vector (8 : Fin 13)
  have hv : v 8 0 = 688533 := by decide +kernel
  exact h.trans hv

theorem initial_9 : indexedCount 9 = 1482310 := by
  have h := indexed_vector (9 : Fin 13)
  have hv : v 9 0 = 1482310 := by decide +kernel
  exact h.trans hv

theorem initial_10 : indexedCount 10 = 2995516 := by
  have h := indexed_vector (10 : Fin 13)
  have hv : v 10 0 = 2995516 := by decide +kernel
  exact h.trans hv

theorem initial_11 : indexedCount 11 = 5735542 := by
  have h := indexed_vector (11 : Fin 13)
  have hv : v 11 0 = 5735542 := by decide +kernel
  exact h.trans hv

theorem initial_12 : indexedCount 12 = 10482777 := by
  have h := indexed_vector (12 : Fin 13)
  have hv : v 12 0 = 10482777 := by decide +kernel
  exact h.trans hv

theorem indexed_recurrence (n : ℕ) :
    indexedCount (n + 12) + 36 * indexedCount (n + 10) + 126 * indexedCount (n + 8) + 84 * indexedCount (n + 6) + 9 * indexedCount (n + 4) =
      9 * indexedCount (n + 11) + 84 * indexedCount (n + 9) + 126 * indexedCount (n + 7) + 36 * indexedCount (n + 5) + indexedCount (n + 3) :=
  paths_recurrence succ accepted recurrence_base n 0
end A224258Table

namespace A224258Formula
open PowerSeries

noncomputable def closed (n : ℕ) : ℚ :=
  41 / 4032 * n ^ 8 + 9 / 112 * n ^ 7 + 349 / 480 * n ^ 6 + 69 / 20 * n ^ 5 +
    1325 / 192 * n ^ 4 + 1571 / 48 * n ^ 3 + 87503 / 5040 * n ^ 2 - 21949 / 420 * n + 43

private theorem closed_recurrence (n : ℕ) :
    closed (n + 12) + 36 * closed (n + 10) + 126 * closed (n + 8) + 84 * closed (n + 6) + 9 * closed (n + 4) =
      9 * closed (n + 11) + 84 * closed (n + 9) + 126 * closed (n + 7) + 36 * closed (n + 5) + closed (n + 3) := by
  simp only [closed, Nat.cast_add, Nat.cast_ofNat]
  ring

theorem closed_formula (a : ℕ → ℕ)
    (h3 : a 3 = 3096) (h4 : a 4 = 12467) (h5 : a 5 = 41012)
    (h6 : a 6 = 116692) (h7 : a 7 = 296646) (h8 : a 8 = 688533)
    (h9 : a 9 = 1482310) (h10 : a 10 = 2995516) (h11 : a 11 = 5735542)
    (hs : ∀ n, a (n + 12) + 36 * a (n + 10) + 126 * a (n + 8) + 84 * a (n + 6) + 9 * a (n + 4) =
      9 * a (n + 11) + 84 * a (n + 9) + 126 * a (n + 7) + 36 * a (n + 5) + a (n + 3))
    (n : ℕ) (hn : 2 < n) : (a n : ℚ) = closed n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn11 : n ≤ 11
    · have hn3 : 3 ≤ n := by omega
      interval_cases n <;> norm_num [h3, h4, h5, h6, h7, h8, h9, h10, h11, closed]
    · let m := n - 12
      have heq : n = m + 12 := by dsimp [m]; omega
      have hi (k : ℕ) (hk3 : 3 ≤ k) (hk : k < 12) :
          (a (m + k) : ℚ) = closed (m + k) :=
        ih (m + k) (by dsimp [m]; omega) (by omega)
      have hq : (a (m + 12) : ℚ) + 36 * a (m + 10) + 126 * a (m + 8) + 84 * a (m + 6) + 9 * a (m + 4) =
          9 * a (m + 11) + 84 * a (m + 9) + 126 * a (m + 7) + 36 * a (m + 5) + a (m + 3) := by exact_mod_cast hs m
      rw [hi 10 (by decide) (by decide), hi 8 (by decide) (by decide), hi 6 (by decide) (by decide), hi 4 (by decide) (by decide), hi 11 (by decide) (by decide), hi 9 (by decide) (by decide), hi 7 (by decide) (by decide), hi 5 (by decide) (by decide), hi 3 (by decide) (by decide)] at hq
      rw [heq]
      linarith [closed_recurrence m]

theorem integer_recurrence (a : ℕ → ℕ)
    (hs : ∀ n, a (n + 12) + 36 * a (n + 10) + 126 * a (n + 8) + 84 * a (n + 6) + 9 * a (n + 4) =
      9 * a (n + 11) + 84 * a (n + 9) + 126 * a (n + 7) + 36 * a (n + 5) + a (n + 3))
    (n : ℕ) (hn : 11 < n) :
    (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) -
      126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) +
      36 * a (n - 7) - 9 * a (n - 8) + a (n - 9) := by
  have h := hs (n - 12)
  have heq (k : ℕ) (hk : k ≤ 12) : n - 12 + k = n - (12 - k) := by omega
  rw [heq 12 (by omega), heq 10 (by omega), heq 8 (by omega), heq 6 (by omega), heq 4 (by omega), heq 11 (by omega), heq 9 (by omega), heq 7 (by omega), heq 5 (by omega), heq 3 (by omega)] at h
  norm_num only [Nat.sub_self, Nat.sub_zero, Nat.reduceSub] at h
  have hz : (a n : ℤ) + 36 * a (n - 2) + 126 * a (n - 4) + 84 * a (n - 6) + 9 * a (n - 8) =
      9 * a (n - 1) + 84 * a (n - 3) + 126 * a (n - 5) + 36 * a (n - 7) + a (n - 9) := by exact_mod_cast h
  linarith

theorem generating_function (a : ℕ → ℕ)
    (h1 : a 1 = 46) (h2 : a 2 = 548) (h3 : a 3 = 3096)
    (h4 : a 4 = 12467) (h5 : a 5 = 41012) (h6 : a 6 = 116692)
    (h7 : a 7 = 296646) (h8 : a 8 = 688533) (h9 : a 9 = 1482310)
    (h10 : a 10 = 2995516) (h11 : a 11 = 5735542)
    (hs : ∀ n, a (n + 12) + 36 * a (n + 10) + 126 * a (n + 8) + 84 * a (n + 6) + 9 * a (n + 4) =
      9 * a (n + 11) + 84 * a (n + 9) + 126 * a (n + 7) + 36 * a (n + 5) + a (n + 3)) :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 9 =
      X * (46 + 134 * X - 180 * X ^ 2 + 467 * X ^ 3 + 29 * X ^ 4 - 416 * X ^ 5 +
        534 * X ^ 6 - 255 * X ^ 7 + 61 * X ^ 8 - 12 * X ^ 9 + 2 * X ^ 10) := by
  let g : PowerSeries ℚ := PowerSeries.mk fun n => if n = 0 then 0 else (a n : ℚ)
  change g * (1 - X) ^ 9 = _
  have hl : g * (1 - X) ^ 9 =
      g * X ^ 0 - 9 • (g * X ^ 1) + 36 • (g * X ^ 2) - 84 • (g * X ^ 3) +
      126 • (g * X ^ 4) - 126 • (g * X ^ 5) + 84 • (g * X ^ 6) -
      36 • (g * X ^ 7) + 9 • (g * X ^ 8) - g * X ^ 9 := by
    simp only [nsmul_eq_mul]
    ring
  have hr : ((X : PowerSeries ℚ) * (46 + 134 * X - 180 * X ^ 2 + 467 * X ^ 3 + 29 * X ^ 4 - 416 * X ^ 5 +
        534 * X ^ 6 - 255 * X ^ 7 + 61 * X ^ 8 - 12 * X ^ 9 + 2 * X ^ 10)) =
      46 • X ^ 1 + 134 • X ^ 2 - 180 • X ^ 3 + 467 • X ^ 4 + 29 • X ^ 5 -
        416 • X ^ 6 + 534 • X ^ 7 - 255 • X ^ 8 + 61 • X ^ 9 - 12 • X ^ 10 + 2 • X ^ 11 := by
    simp only [nsmul_eq_mul]
    ring
  rw [hl, hr]
  ext n
  simp only [map_sub, map_add, map_nsmul]
  by_cases hn : n ≤ 11
  · interval_cases n <;>
      norm_num [coeff_mul_X_pow', coeff_X_pow, coeff_X, g, coeff_mk,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  · have hc (k : ℕ) (hk : k < n) : coeff n (g * X ^ k) = (a (n - k) : ℚ) := by
      rw [coeff_mul_X_pow', if_pos (by omega)]
      simp only [g, coeff_mk, if_neg (by omega : n - k ≠ 0)]
    have hx (k : ℕ) (hk : k < n) : coeff n (X ^ k : PowerSeries ℚ) = 0 := by
      rw [coeff_X_pow, if_neg (by omega)]
    simp (disch := omega) only [hc, hx, nsmul_eq_mul, mul_zero, add_zero,
      sub_zero, Nat.sub_zero]
    norm_num only [Nat.cast_ofNat]
    have hrec := hs (n - 12)
    have heq (k : ℕ) (hk : k ≤ 12) : n - 12 + k = n - (12 - k) := by omega
    rw [heq 12 (by omega), heq 10 (by omega), heq 8 (by omega), heq 6 (by omega), heq 4 (by omega), heq 11 (by omega), heq 9 (by omega), heq 7 (by omega), heq 5 (by omega), heq 3 (by omega)] at hrec
    norm_num only [Nat.sub_self, Nat.sub_zero, Nat.reduceSub] at hrec
    have hq : (a n : ℚ) + 36 * a (n - 2) + 126 * a (n - 4) + 84 * a (n - 6) + 9 * a (n - 8) =
      9 * a (n - 1) + 84 * a (n - 3) + 126 * a (n - 5) + 36 * a (n - 7) + a (n - 9) := by exact_mod_cast hrec
    linarith

theorem of_recurrence (a : ℕ → ℕ)
    (h1 : a 1 = 46) (h2 : a 2 = 548) (h3 : a 3 = 3096)
    (h4 : a 4 = 12467) (h5 : a 5 = 41012) (h6 : a 6 = 116692)
    (h7 : a 7 = 296646) (h8 : a 8 = 688533) (h9 : a 9 = 1482310)
    (h10 : a 10 = 2995516) (h11 : a 11 = 5735542)
    (hs : ∀ n, a (n + 12) + 36 * a (n + 10) + 126 * a (n + 8) + 84 * a (n + 6) + 9 * a (n + 4) =
      9 * a (n + 11) + 84 * a (n + 9) + 126 * a (n + 7) + 36 * a (n + 5) + a (n + 3)) :
    (∀ n : ℕ, 2 < n → (a n : ℚ) = 41 / 4032 * n ^ 8 + 9 / 112 * n ^ 7 + 349 / 480 * n ^ 6 + 69 / 20 * n ^ 5 +
    1325 / 192 * n ^ 4 + 1571 / 48 * n ^ 3 + 87503 / 5040 * n ^ 2 - 21949 / 420 * n + 43) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 9 =
      X * (46 + 134 * X - 180 * X ^ 2 + 467 * X ^ 3 + 29 * X ^ 4 - 416 * X ^ 5 +
        534 * X ^ 6 - 255 * X ^ 7 + 61 * X ^ 8 - 12 * X ^ 9 + 2 * X ^ 10) ∧
    (∀ n : ℕ, 11 < n → (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) -
      126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) +
      36 * a (n - 7) - 9 * a (n - 8) + a (n - 9)) := by
  exact ⟨closed_formula a h3 h4 h5 h6 h7 h8 h9 h10 h11 hs,
    generating_function a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hs, integer_recurrence a hs⟩

end A224258Formula

namespace A224258Proof
open OMA.S_oeis_a224258 A224258Table A224258Certificate PowerSeries

theorem a_eq_indexed (n : ℕ) : a n = indexedCount n :=
  a_eq_paths run_correct state succ accepted 0 local_table (fun _ => rfl) state_zero n

theorem result :
    (∀ n : ℕ, 2 < n → (a n : ℚ) = 41 / 4032 * n ^ 8 + 9 / 112 * n ^ 7 + 349 / 480 * n ^ 6 + 69 / 20 * n ^ 5 +
    1325 / 192 * n ^ 4 + 1571 / 48 * n ^ 3 + 87503 / 5040 * n ^ 2 - 21949 / 420 * n + 43) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 9 =
      X * (46 + 134 * X - 180 * X ^ 2 + 467 * X ^ 3 + 29 * X ^ 4 - 416 * X ^ 5 +
        534 * X ^ 6 - 255 * X ^ 7 + 61 * X ^ 8 - 12 * X ^ 9 + 2 * X ^ 10) ∧
    (∀ n : ℕ, 11 < n → (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) -
      126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) +
      36 * a (n - 7) - 9 * a (n - 8) + a (n - 9)) := by
  have ha : a = indexedCount := funext a_eq_indexed
  rw [ha]
  exact A224258Formula.of_recurrence indexedCount initial_1 initial_2 initial_3
    initial_4 initial_5 initial_6 initial_7 initial_8 initial_9 initial_10 initial_11 indexed_recurrence

end A224258Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a224258.main := by
  exact A224258Proof.result
