import OMAStatements.S_mo_385349
import Mathlib

namespace OMA.S_mo_385349
private theorem stepLegal {n k : ℕ} (s : Finset (Fin n)) (r b : ℤ) (a : Move n) (p : List (Move n)) : legal (k+1) s r b (a::p) ↔ a ∈ moves s ∧ legal k (rest s a) (r-red a) (b-blue a) p := by
  cases a with
  | none => simp [legal,moves,rest,red,blue]
  | some z =>
    rcases z with ⟨j,c⟩
    cases c <;> simp [legal,moves,rest,red,blue,Finset.mem_erase, add_comm, eq_sub_iff_add_eq] <;> aesop <;> grind

private theorem correct {n : ℕ} {W : Type} [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W] (ws : List (Row n W)) (s : Finset (Fin n)) (r b : ℤ) :
    (∀ p ∈ solve ws s r b, legal ws.length s r b p) ∧
    ∀ q, legal ws.length s r b q → ∃ p ∈ solve ws s r b, score ws q ≤ score ws p := by
  induction ws generalizing s r b with
  | nil =>
    simp only [solve,List.length_nil]
    constructor
    · intro p hp
      split at hp <;> simp_all [legal]
    · intro q hq
      obtain ⟨hq',_,_,hr,hb⟩ := hq
      simp only [List.length_eq_zero_iff] at hq'
      subst q
      simp_all
  | cons w ws ih =>
    let f := fun a : Move n => (solve ws (rest s a) (r-red a) (b-blue a)).map (a :: ·)
    let l := (moves s).filterMap f
    change (∀ p ∈ l.argmax _, _) ∧ _
    constructor
    · intro p hp
      have hm := List.argmax_mem hp
      change p ∈ (moves s).filterMap f at hm
      obtain ⟨a,ha,hf⟩ := List.mem_filterMap.mp hm
      cases e : solve ws (rest s a) (r-red a) (b-blue a) with
      | none => simp [f,e] at hf
      | some t =>
        simp [f,e] at hf
        subst p
        exact (stepLegal ..).2 ⟨ha,(ih _ _ _).1 t (by simp [e])⟩
    · intro q hq
      cases q with
      | nil => simp [legal] at hq
      | cons a t =>
        obtain ⟨ha,ht⟩ := (stepLegal ..).1 hq
        obtain ⟨u,hu,hub⟩ := (ih _ _ _).2 t ht
        have hm : a::u ∈ l := List.mem_filterMap.mpr ⟨a,ha, by simp [f,Option.mem_def.mp hu]⟩
        change ∃ p ∈ l.argmax _, _
        cases e : l.argmax (score (w::ws)) with
        | none => simp_all
        | some p =>
          have hp : p ∈ l.argmax (score (w::ws)) := by simp [e]
          exact ⟨p,rfl,le_trans (add_le_add_right hub (gain w a)) (List.le_of_mem_argmax hm hp)⟩
end OMA.S_mo_385349
open OMA.S_mo_385349 in
theorem OMA.solution : type_of% @OMA.S_mo_385349.main := by
  intro n hn W _ _ _ ws h r b
  have H := correct ws Finset.univ (r : ℤ) (b : ℤ)
  rw [h] at H
  cases e : solve ws Finset.univ (r : ℤ) (b : ℤ) <;> simp_all
