import OMAStatements.S_mo_455643
import Mathlib

open OMA.S_mo_455643

theorem OMA.solution : type_of% @OMA.S_mo_455643.main := by
  intro B F _ _ _ _ r U hU X s
  have low (x : B) (w : Word B r) :
      (X.lift x (s.value x)).val ⟨w.val, w.property.trans (Nat.le_succ r)⟩ =
        (s.value x).val w :=
    congrFun (congrArg Subtype.val (X.section_law x (s.value x))) w
  have localDeriv {a b : B → F} (h : Set.EqOn a b U) {x : B} (hx : x ∈ U) :
      fderiv ℝ a x = fderiv ℝ b x := by
    exact Filter.EventuallyEq.fderiv_eq (Filter.mem_of_superset (hU.mem_nhds hx) h)
  constructor
  · intro hs
    let f : B → F := fun x => (s.value x).val ⟨[], Nat.zero_le r⟩
    have hwords (w : List B) (hw : w.length ≤ r) :
        Set.EqOn (fun x => (s.value x).val ⟨w, hw⟩) (derivativeWord f w) U := by
      induction w with
      | nil => intro x hx; rfl
      | cons v w ih =>
        have hw' : w.length ≤ r := by simpa using (Nat.le_of_succ_le hw)
        intro x hx
        calc
          _ = (X.lift x (s.value x)).val ⟨v :: w, Nat.succ_le_succ hw'⟩ := (low x ⟨v :: w, hw⟩).symm
          _ = fderiv ℝ (fun y => (s.value y).val ⟨w, hw'⟩) x v := (hs x hx ⟨w, hw'⟩ v).symm
          _ = derivativeWord f (v :: w) x := by rw [localDeriv (ih hw') hx]; rfl
    refine ⟨f, s.smooth _, ?_, ?_⟩
    · intro x hx
      constructor
      · funext w
        exact hwords w.val w.property hx
      · funext w
        obtain ⟨_ | ⟨v, w⟩, hw⟩ := w
        · exact (low x ⟨[], Nat.zero_le r⟩).trans rfl
        · have hw' : w.length ≤ r := Nat.le_of_succ_le_succ hw
          change (X.lift x (s.value x)).val ⟨v :: w, hw⟩ = fderiv ℝ (derivativeWord f w) x v
          rw [← hs x hx ⟨w, hw'⟩ v, localDeriv (hwords w hw') hx]
    · intro g hg x hx
      exact (congrFun (hg x hx) ⟨[], Nat.zero_le r⟩).symm
  · rintro ⟨f, hf, h, hu⟩ x hx w v
    have hw : Set.EqOn (fun y => (s.value y).val w) (derivativeWord f w.val) U :=
      fun y hy => congrFun (h y hy).1 w
    rw [localDeriv hw hx, (h x hx).2]
    rfl
