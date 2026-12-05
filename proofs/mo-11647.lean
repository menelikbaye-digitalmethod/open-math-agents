import OMAStatements.S_mo_11647
import Mathlib

open OMA.S_mo_11647

private def eqNum {V : Type} (v : V) (n : ℕ) : Formula V :=
  .conj (.ltNum v (n + 1)) (.neg (.ltNum v n))

private lemma eqNum_holds {V : Type} (a : V → ℕ) (v : V) (n : ℕ) :
    (eqNum v n).Holds a ↔ a v = n := by
  simp only [eqNum, Formula.Holds]
  omega

private def disjList {V : Type} : List (Formula V) → Formula V
  | [] => .falsum
  | f :: fs => .disj f (disjList fs)

private lemma disjList_holds {V : Type} (a : V → ℕ) (L : List (Formula V)) :
    (disjList L).Holds a ↔ ∃ f ∈ L, f.Holds a := by
  induction L with
  | nil => simp [disjList, Formula.Holds]
  | cons f fs ih => simp [disjList, Formula.Holds, ih]

private lemma part1 (A : Finset ℕ) :
    ∃ p : Formula Unit, ∀ x, p.Holds (one x) ↔ x ∈ A := by
  refine ⟨disjList (A.toList.map fun n => eqNum () n), fun x => ?_⟩
  rw [disjList_holds]
  simp only [List.mem_map, Finset.mem_toList, exists_exists_and_eq_and, eqNum_holds, one]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact hn
  · intro hx
    exact ⟨x, hx, rfl⟩

private lemma part2 (E : Finset (ℕ × ℕ)) :
    ∃ q : Formula Bool, ∀ x y, q.Holds (two x y) ↔ (x, y) ∈ E := by
  refine ⟨disjList (E.toList.map fun ab => .conj (eqNum false ab.1) (eqNum true ab.2)),
    fun x y => ?_⟩
  rw [disjList_holds]
  simp only [List.mem_map, Finset.mem_toList, exists_exists_and_eq_and, Formula.Holds,
    eqNum_holds, two]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl, rfl⟩
    exact hab
  · intro hxy
    exact ⟨(x, y), hxy, rfl, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_11647.main := by
  refine ⟨part1, part2, fun n R => ?_⟩
  classical
  let E : Finset (ℕ × ℕ) :=
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun ij => R ij.1 ij.2).image
      fun ij => (ij.1.1, ij.2.1)
  obtain ⟨q, hq⟩ := part2 E
  refine ⟨.ltNum () n, q, fun x => ?_, fun i j => ?_⟩
  · simp [Formula.Holds, one]
  · rw [hq]
    simp only [E, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, hab, ha, hb⟩
      have h1 : a = i := Fin.ext ha
      have h2 : b = j := Fin.ext hb
      subst h1; subst h2
      exact hab
    · intro hij
      exact ⟨(i, j), hij, rfl, rfl⟩
