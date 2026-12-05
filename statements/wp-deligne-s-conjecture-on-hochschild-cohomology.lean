import Mathlib

namespace OMA.S_wp_deligne_s_conjecture_on_hochschild_cohomology

open scoped BigOperators

universe u

noncomputable section

abbrev Cell := List (List ℕ)

def cellDegree (w : Cell) : ℕ := w.length - 1

def orderAt (w : Cell) (j : ℕ) : List ℕ :=
  (w[j]?).getD []

def precedes (p : List ℕ) (i j : ℕ) : Bool :=
  decide (p.idxOf i < p.idxOf j)

/-- Nondegenerate Barratt–Eccles cells in filtration two. -/
def IsCell (r : ℕ) (w : Cell) : Prop :=
  w ≠ [] ∧ (∀ p ∈ w, p.Perm (List.range r)) ∧
  (∀ j < cellDegree w, orderAt w j ≠ orderAt w (j + 1)) ∧
  ∀ i j : Fin r, i < j →
    ((Finset.range (cellDegree w)).filter fun k =>
      precedes (orderAt w k) i.val j.val ≠
        precedes (orderAt w (k + 1)) i.val j.val).card ≤ 1

def relabelCell {r : ℕ} (ρ : Equiv.Perm (Fin r)) (w : Cell) : Cell :=
  let labels := List.ofFn (fun i : Fin r => (ρ.symm i).val)
  w.map (fun p => p.map (fun j => (labels[j]?).getD j))

def insertOrder (k s : ℕ) (outer inner : List ℕ) : List ℕ :=
  outer.flatMap fun j =>
    if j < k then [j]
    else if j = k then inner.map (fun i => k + i)
    else [j + s - 1]

def outerSteps {n : ℕ} (steps : Fin n → Bool) (m : ℕ) : ℕ :=
  ∑ i : Fin n, if i.val < m ∧ steps i = true then 1 else 0

def shuffleSign {n : ℕ} (steps : Fin n → Bool) : ℤ :=
  (-1) ^ (∑ i : Fin n, ∑ j : Fin n,
    if i < j ∧ steps i = false ∧ steps j = true then 1 else 0 : ℕ)

/-- The simplex in the Eilenberg–Zilber shuffle for a partial composition. -/
def shuffleInsert (outer inner : Cell) (k s : ℕ)
    (steps : Fin (cellDegree outer + cellDegree inner) → Bool) : Cell :=
  List.ofFn fun j : Fin (cellDegree outer + cellDegree inner + 1) =>
    let i := outerSteps steps j.val
    insertOrder k s (orderAt outer i) (orderAt inner (j.val - i))

abbrev Cochains (A : Type u) := ∀ n : ℕ, (Fin n → A) → A

def IsNormalized {A : Type u} [Ring A] (x : Cochains A) : Prop :=
  ∀ n : ℕ,
    (∃ f : MultilinearMap ℤ (fun _ : Fin n => A) A, x n = f) ∧
    ∀ (a : Fin n → A) (i : Fin n), a i = 1 → x n a = 0

def HasDegree {A : Type u} [Ring A] (x : Cochains A) (degree : ℤ) : Prop :=
  IsNormalized x ∧ ∀ n : ℕ, (n : ℤ) ≠ degree → x n = 0

def cochainValue {A : Type u} (x : Cochains A) (a : List A) : A :=
  x a.length (fun i => a.get i)

/-- The standard normalized Hochschild differential. -/
def differential {A : Type u} [Ring A] (x : Cochains A) : Cochains A
  | 0 => 0
  | n + 1 => fun a =>
    let v := List.ofFn a
    a 0 * cochainValue x v.tail +
      (∑ i ∈ Finset.range n, (-1 : ℤ) ^ (i + 1) •
        cochainValue x (v.take i ++
          [(v[i]?).getD 1 * (v[i + 1]?).getD 1] ++ v.drop (i + 2))) +
      (-1 : ℤ) ^ (n + 1) • (cochainValue x (v.take n) * a (Fin.last n))

def cup {A : Type u} [Ring A] (p q : ℕ) (x y : Cochains A) : Cochains A :=
  fun n a =>
    if n = p + q then
      cochainValue x ((List.ofFn a).take p) * cochainValue y ((List.ofFn a).drop p)
    else 0

def unitCochain {A : Type u} [Ring A] : Cochains A :=
  fun n _ => if n = 0 then 1 else 0

abbrev CellAction (A : Type u) [Ring A] :=
  ∀ r : ℕ, Cell → MultilinearMap ℤ (fun _ : Fin r => Cochains A) (Cochains A)

def koszulSign {r : ℕ} (ρ : Equiv.Perm (Fin r)) (d : Fin r → ℕ) : ℤ :=
  (-1) ^ (∑ i : Fin r, ∑ j : Fin r,
    if i < j ∧ ρ.symm j < ρ.symm i then d (ρ.symm i) * d (ρ.symm j) else 0 : ℕ)

def IsAction {A : Type u} [Ring A] (action : CellAction A) : Prop :=
  (∀ r w, ¬ IsCell r w → action r w = 0) ∧
  (∀ (x : Fin 1 → Cochains A), action 1 [[0]] x = x 0) ∧
  (∀ (x : Fin 0 → Cochains A), action 0 [[]] x = unitCochain) ∧
  (∀ (r : ℕ) (w : Cell), IsCell r w →
    ∀ (d : Fin r → ℕ) (x : Fin r → Cochains A),
      (∀ i, HasDegree (x i) (d i)) →
      HasDegree (action r w x) ((∑ i, (d i : ℤ)) - (cellDegree w : ℤ)) ∧
      (∀ ρ : Equiv.Perm (Fin r),
        action r (relabelCell ρ w) x = koszulSign ρ d • action r w (x ∘ ρ.symm)) ∧
      differential (action r w x) =
        (∑ j : Fin w.length, (-1 : ℤ) ^ j.val • action r (w.eraseIdx j.val) x) +
        (-1 : ℤ) ^ cellDegree w • (∑ i : Fin r,
          (-1 : ℤ) ^ (∑ j : Fin r, if j < i then d j else 0) •
            action r w (Function.update x i (differential (x i))))) ∧
  (∀ (r s : ℕ) (k : Fin r) (outer inner : Cell), IsCell r outer → IsCell s inner →
    ∀ (d : Fin (r - 1 + s) → ℕ) (x : Fin (r - 1 + s) → Cochains A),
      (∀ i, HasDegree (x i) (d i)) →
      let args := List.ofFn x
      let inside := action s inner (fun i => (args[k.val + i.val]?).getD 0)
      let outside := fun i : Fin r =>
        if i < k then (args[i.val]?).getD 0
        else if i = k then inside
        else (args[i.val + s - 1]?).getD 0
      (∑ steps : Fin (cellDegree outer + cellDegree inner) → Bool,
        if outerSteps steps (cellDegree outer + cellDegree inner) = cellDegree outer then
          shuffleSign steps • action (r - 1 + s) (shuffleInsert outer inner k.val s steps) x
        else 0) =
        (-1 : ℤ) ^ (cellDegree inner * ∑ j : Fin (r - 1 + s),
          if j.val < k.val then d j else 0) • action r outer outside) ∧
  ∀ (p q : ℕ) (x : Fin 2 → Cochains A), HasDegree (x 0) p → HasDegree (x 1) q →
    action 2 [[0, 1]] x = cup p q (x 0) (x 1)

def AreRelated {A B : Type u} [Ring A] [Ring B] (f : A →+* B)
    (x : Cochains A) (y : Cochains B) : Prop :=
  ∀ (n : ℕ) (a : Fin n → A), f (x n a) = y n (f ∘ a)

/-- The action of the filtered Barratt–Eccles chain model of the little two-cubes operad. -/
theorem main :
    ∃ action : ∀ (A : Type u) [Ring A], CellAction A,
      (∀ (A : Type u) [Ring A], IsAction (action A)) ∧
      ∀ (A B : Type u) [Ring A] [Ring B] (f : A →+* B)
        (r : ℕ) (w : Cell) (d : Fin r → ℕ)
        (x : Fin r → Cochains A) (y : Fin r → Cochains B),
        IsCell r w →
        (∀ i, HasDegree (x i) (d i) ∧ HasDegree (y i) (d i) ∧ AreRelated f (x i) (y i)) →
        AreRelated f (action A r w x) (action B r w y) := by
  sorry

end

end OMA.S_wp_deligne_s_conjecture_on_hochschild_cohomology
