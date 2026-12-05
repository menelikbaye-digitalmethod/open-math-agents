import Mathlib

/-!
# Floors, ceilings and collapses of positive monotone Boolean functions

Source: https://arxiv.org/abs/2012.01516, Lemma 4.10, Proposition 4.11, Proposition 4.12 and
Lemma 4.17 (Peter Crawford-Kahrl, Bree Cummins and Tomas Gedeon, "Joint Realizability of Monotone
Boolean functions")

Let MBF⁺(n) be the Boolean functions f : {0,1}ⁿ → {0,1} that are positive in every variable,
True(f) the set of points where f = 1, and write f ≺ g when True(f) ⊆ True(g). In direction i the
floor F_i is the set of points with y_i = 0, the ceiling C_i the set of points with y_i = 1, and
the collapse Col_i deletes the i-th coordinate. The paper proves:

* Lemma 4.10: for f in MBF⁺(n) and every i, Col_i(True(f) ∩ F_i) ⊆ Col_i(True(f) ∩ C_i);
* Proposition 4.11: for f ≺ g in MBF⁺(n) and every i, Col_i(True(f) ∩ F_i) ⊆ Col_i(True(g) ∩ F_i)
  and Col_i(True(f) ∩ C_i) ⊆ Col_i(True(g) ∩ C_i);
* Proposition 4.12: for f ≺ g in MBF⁺(n) and every i, Col_i(True(f) ∩ F_i) ⊆ Col_i(True(g) ∩ C_i);
* Lemma 4.17: the map η of Definition 4.16, sending a pair f ≺ g in MBF⁺(n) to the function h on
  {0,1}ⁿ⁺¹ equal to f on the floor and to g on the ceiling in the last direction, is a bijection
  onto MBF⁺(n+1).

Modelling notes. The cube {0,1}ⁿ is `Fin n → Bool` with the coordinatewise order (false < true).
A function is positive in every variable exactly when it is monotone for this order, so MBF⁺(n) is
modelled by `Monotone`. For the collapse results the cube has dimension n + 1, so that the
collapse `Fin.removeNth i` lands in the cube of dimension n. Lemma 4.17 is stated as: η(f, g) is
monotone whenever f ≺ g are monotone, and every monotone h on the (n+1)-cube is η(f, g) for exactly
one pair of monotone functions f ≺ g. The paper's questions about which families of monotone
Boolean functions are jointly realizable by classes of ODE models are not what is stated here;
these are the proved Boolean results of its Sections 4.2 and 4.3.
-/

namespace OMA.S_arxiv_2012_01516

/-- The truth set True(f) of a Boolean function. -/
def truthSet {n : ℕ} (f : (Fin n → Bool) → Bool) : Set (Fin n → Bool) :=
  {y | f y = true}

/-- The floor F_i of the cube in direction i: the points with y_i = 0. -/
def floor {n : ℕ} (i : Fin n) : Set (Fin n → Bool) :=
  {y | y i = false}

/-- The ceiling C_i of the cube in direction i: the points with y_i = 1. -/
def ceiling {n : ℕ} (i : Fin n) : Set (Fin n → Bool) :=
  {y | y i = true}

/-- The image Col_i(U) of a set U under the i-th collapse, which deletes the i-th coordinate. -/
def col {n : ℕ} (i : Fin (n + 1)) (U : Set (Fin (n + 1) → Bool)) : Set (Fin n → Bool) :=
  (fun y => Fin.removeNth i y) '' U

/-- The map η of Definition 4.16: η(f, g) is f on the floor and g on the ceiling in the last
direction. -/
def eta {n : ℕ} (f g : (Fin n → Bool) → Bool) : (Fin (n + 1) → Bool) → Bool :=
  fun y => if y (Fin.last n) = true then g (Fin.init y) else f (Fin.init y)

theorem main :
    (∀ (n : ℕ) (i : Fin (n + 1)) (f : (Fin (n + 1) → Bool) → Bool), Monotone f →
      col i (truthSet f ∩ floor i) ⊆ col i (truthSet f ∩ ceiling i)) ∧
    (∀ (n : ℕ) (i : Fin (n + 1)) (f g : (Fin (n + 1) → Bool) → Bool), Monotone f → Monotone g →
      truthSet f ⊆ truthSet g →
      col i (truthSet f ∩ floor i) ⊆ col i (truthSet g ∩ floor i) ∧
        col i (truthSet f ∩ ceiling i) ⊆ col i (truthSet g ∩ ceiling i)) ∧
    (∀ (n : ℕ) (i : Fin (n + 1)) (f g : (Fin (n + 1) → Bool) → Bool), Monotone f → Monotone g →
      truthSet f ⊆ truthSet g →
      col i (truthSet f ∩ floor i) ⊆ col i (truthSet g ∩ ceiling i)) ∧
    (∀ (n : ℕ) (f g : (Fin n → Bool) → Bool), Monotone f → Monotone g →
      truthSet f ⊆ truthSet g → Monotone (eta f g)) ∧
    (∀ (n : ℕ) (h : (Fin (n + 1) → Bool) → Bool), Monotone h →
      ∃! p : ((Fin n → Bool) → Bool) × ((Fin n → Bool) → Bool),
        Monotone p.1 ∧ Monotone p.2 ∧ truthSet p.1 ⊆ truthSet p.2 ∧ eta p.1 p.2 = h) := by
  sorry

end OMA.S_arxiv_2012_01516
