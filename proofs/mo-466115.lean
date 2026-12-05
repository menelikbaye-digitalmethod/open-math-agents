import OMAStatements.S_mo_466115
import Mathlib

namespace OMA.P_mo_466115

open OMA.S_mo_466115

/-- The face relabeling: poles fixed, rings exchanged, index times three. -/
def phiFun : Face → Face
  | (b, none) => (b, none)
  | (b, some i) => (!b, some (3 * i))

def phiInv : Face → Face
  | (b, none) => (b, none)
  | (b, some i) => (!b, some (2 * i))

def phi : Position where
  toFun := phiFun
  invFun := phiInv
  left_inv := by decide
  right_inv := by decide

/-- The corresponding center: the antipode of the relabeled center. -/
def sig : Face → Face
  | (b, none) => (!b, none)
  | (b, some i) => (b, some (3 * i))

def tau : Face → Face
  | (b, none) => (!b, none)
  | (b, some i) => (b, some (2 * i))

lemma sig_tau : ∀ c, sig (tau c) = c := by decide

lemma conj_move : ∀ (cw : Bool) (c : Face),
    phi * move 1 cw c * phi⁻¹ = move 2 cw (sig c) := by
  decide +kernel

/-- Conjugation by the relabeling. -/
def cj : Position ≃* Position := MulAut.conj phi

lemma cj_move (cw : Bool) (c : Face) : cj (move 1 cw c) = move 2 cw (sig c) := by
  simp only [cj, MulAut.conj_apply]
  exact conj_move cw c

lemma step (cw : Bool) (p q : Position) :
    (∃ c : Face, q = move 1 cw c * p) ↔ (∃ c : Face, cj q = move 2 cw c * cj p) := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨sig c, by rw [map_mul, cj_move]⟩
  · rintro ⟨c, hc⟩
    refine ⟨tau c, cj.injective ?_⟩
    rw [map_mul, cj_move, sig_tau]
    exact hc

lemma follows_iff (xs : List Position) : ∀ (p : Position) (cw : Bool),
    follows 1 p cw xs ↔ follows 2 (cj p) cw (xs.map cj) := by
  induction xs with
  | nil => intro p cw; simp [follows]
  | cons q qs ih =>
    intro p cw
    simp only [follows, List.map_cons]
    rw [step cw p q, ih q (Bool.not cw)]

lemma history_iff (xs : List Position) : history 1 xs ↔ history 2 (xs.map cj) := by
  unfold history
  constructor
  · rintro ⟨cw, h⟩
    refine ⟨cw, ?_⟩
    have := (follows_iff xs 1 cw).1 h
    rwa [map_one] at this
  · rintro ⟨cw, h⟩
    refine ⟨cw, (follows_iff xs 1 cw).2 ?_⟩
    rwa [map_one]

lemma reachable_iff (p : Position) : reachable 1 p ↔ reachable 2 (cj p) := by
  unfold reachable
  constructor
  · rintro (h | ⟨xs, h⟩)
    · left; rw [h, map_one]
    · right
      refine ⟨xs.map cj, ?_⟩
      have := (history_iff _).1 h
      simpa using this
  · rintro (h | ⟨ys, h⟩)
    · left
      exact cj.injective (by rw [h, map_one])
    · right
      refine ⟨ys.map cj.symm, (history_iff _).2 ?_⟩
      have e : (ys.map cj.symm ++ [p]).map cj = ys ++ [cj p] := by
        simp [List.map_map, Function.comp_def]
      rw [e]
      exact h

def eqv : States 1 ≃ States 2 :=
  Equiv.subtypeEquiv cj.toEquiv (fun p => reachable_iff p)

end OMA.P_mo_466115

open OMA.S_mo_466115 OMA.P_mo_466115 in
theorem OMA.solution : type_of% @OMA.S_mo_466115.main := by
  refine ⟨eqv, ?_, ?_⟩
  · apply Subtype.ext
    show cj 1 = 1
    exact map_one cj
  · intro xs
    have e : xs.map (fun p => (eqv p).val) = (xs.map (fun p => p.val)).map cj := by
      rw [List.map_map]
      rfl
    rw [e]
    exact history_iff _
