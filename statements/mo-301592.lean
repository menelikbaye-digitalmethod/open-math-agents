import Mathlib

/-! Sébastien Palcoux's universal question, with the line and slice hypotheses
and Eulerian order as in the original. Reverse lists place the earlier boxes
in the tail. A fixed grid axis denotes the coordinate constant on a slice.
Source: https://mathoverflow.net/questions/301592/
Formalized by FelixGraeber with OpenAI Codex.
-/
namespace OMA.S_mo_301592

abbrev Dir := Fin 3
abbrev Cell (n : ℕ) := Dir → Fin n

/-- The two fixed axes of a grid line appear explicitly. -/
def Collinear {n} (a b : Cell n) : Prop :=
  a ≠ b ∧ ∃ i j : Dir, i ≠ j ∧ a i = b i ∧ a j = b j

instance {n} (a b : Cell n) : Decidable (Collinear a b) := by unfold Collinear; infer_instance

/-- In reverse order, the tail is precisely the set of earlier boxes. -/
def Eulerian {n} : List (Cell n) → Prop
  | [] => True
  | a :: earlier => Eulerian earlier ∧ ∀ b ∈ earlier, ∃ c ∈ earlier,
      Collinear a c ∧ ∀ i : Dir, a i = b i → a i = c i

def CollinearFilling {n} : List (Cell n) → Bool
  | [] => true
  | a :: earlier => CollinearFilling earlier &&
      (earlier.isEmpty || earlier.any (fun b => decide (Collinear a b)))

def HasLines {n} (B : Cell n → Bool) (r : ℕ) : Prop :=
  ∀ (i : Dir) (a : Cell n), (Finset.univ.filter (fun t : Fin n =>
    B (Function.update a i t))).card = r

def HasSlices {n : ℕ} (B : Cell n → Bool) : Prop :=
  ∀ (i : Dir) (t : Fin n), ∃ l : List (Cell n), l.Nodup ∧
    (∀ a : Cell n, a ∈ l ↔ B a ∧ a i = t) ∧ CollinearFilling l = true

def HasEulerian {n} (B : Cell n → Bool) : Prop :=
  ∃ l : List (Cell n), l.Nodup ∧ (∀ a : Cell n, a ∈ l ↔ B a) ∧ Eulerian l

theorem main : ∀ (n r : ℕ) (B : Cell n → Bool), 3 ≤ r → r ≤ n →
    HasLines B r → HasSlices B → HasEulerian B := by
  sorry

end OMA.S_mo_301592
