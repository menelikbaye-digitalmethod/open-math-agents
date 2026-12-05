import OMAStatements.S_mo_215731
import Mathlib
open OMA.S_mo_215731

theorem OMA.solution : type_of% @OMA.S_mo_215731.main := by
 classical
 intro n G P hP s
 let a := fun i : Fin n => if (i,i) ∈ P then s (i,i) else false
 let F := fun (t : Signings n) (e : Fin n × Fin n) => if e ∈ G then xor (a e.1) (t e) else t e
 have inv : Function.Involutive F := by
  intro t
  funext e
  by_cases he : e ∈ G <;> simp [F, he]
 let E : Signings n ≃ Signings n := inv.toPerm F
 let d : Fin n ⊕ Fin n → ℤ := Sum.elim (fun i => val (a i)) (fun _ => 1)
 let D := Matrix.diagonal d
 have DD : D * D = 1 := by
  rw [show D * D = Matrix.diagonal (fun i => d i * d i) by exact Matrix.diagonal_mul_diagonal _ _]
  have h : (fun i => d i * d i) = fun _ => 1 := by
   funext i; cases i with
   | inl i => cases ha : a i <;> simp [d, ha, val]
   | inr j => simp [d]
  rw [h]; rfl
 have cp (t : Signings n) : (adj G (F t)).charpoly = (adj G t).charpoly := by
  have h : adj G (F t) = D * adj G t * D := by
   ext x y
   rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
   cases x with
   | inl i => cases y with
     | inl j => simp [adj]
     | inr j => by_cases he : (i,j) ∈ G <;> cases ha : a i <;> cases ht : t (i,j) <;> simp [adj,F,d,he,ha,ht,val]
   | inr j => cases y with
     | inr i => simp [adj]
     | inl i => by_cases he : (i,j) ∈ G <;> cases ha : a i <;> cases ht : t (i,j) <;> simp [adj,F,d,he,ha,ht,val]
  rw [h, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, DD, Matrix.one_mul]
 unfold expectationPoly
 rw [← E.sum_comp (fun t => if (∀ e ∈ P, t e = xor (a e.1) (s e)) ∧ (∀ e ∉ G, t e = false) then (adj G t).charpoly else 0)]
 apply Finset.sum_congr rfl
 intro t _
 change (if _ then _ else _) = (if (∀ e ∈ P, F t e = xor (a e.1) (s e)) ∧ (∀ e ∉ G, F t e = false) then (adj G (F t)).charpoly else 0)
 rw [cp]
 have hh (e) (he : e ∈ P) : F t e = xor (a e.1) (s e) ↔ t e = s e := by simp [F,hP he]
 have hp : (∀ e ∈ P, F t e = xor (a e.1) (s e)) ↔ (∀ e ∈ P, t e = s e) := by
  constructor
  · intro h e he; exact (hh e he).mp (h e he)
  · intro h e he; exact (hh e he).mpr (h e he)
 have hz : (∀ e ∉ G, F t e = false) ↔ (∀ e ∉ G, t e = false) := by
  constructor <;> intro h e he <;> simpa [F,he] using h e he
 simp only [hp, hz]
