import OMAStatements.S_mo_439346
import Mathlib
namespace OMA.S_mo_439346
universe v
private theorem threadLift {A : ℕ → Type v} (f : ∀ n, A (n+1) → A n) (h : ∀ n, Function.Surjective (f n)) (k : ℕ) (a : A k) : ∃ x : (n : ℕ) → A n, (∀ n, f n (x (n+1)) = x n) ∧ x k = a := by
 induction k generalizing A with
 | zero =>
   let x : (n : ℕ) → A n := fun n => Nat.recOn (motive := A) n a (fun i b => (h i b).choose)
   exact ⟨x, fun n => (h n (x n)).choose_spec, rfl⟩
 | succ k ih =>
   obtain ⟨y, hy, ha⟩ := ih (A := fun n => A (n+1)) (fun n => f (n+1)) (fun n => h (n+1)) a
   let x : (n : ℕ) → A n := fun n => Nat.casesOn (motive := A) n (f 0 (y 0)) y
   exact ⟨x, fun n => by cases n with | zero => rfl | succ n => exact hy n, ha⟩
variable {R : Type*} [CommRing R] {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
private theorem onto (f : Bond (R := R) A) (h : ∀ n, Function.Surjective (f n)) (k : ℕ) : Function.Surjective (proj f k) := by
 intro a
 obtain ⟨x,hx,ha⟩ := threadLift (fun n => f n) h k a
 exact ⟨⟨x,hx⟩,ha⟩
private noncomputable def eqv (f : Bond (R := R) A) (h : ∀ n, Function.Surjective (f n)) (n : ℕ) := LinearEquiv.ofBijective (proj f n).range.subtype ⟨Subtype.val_injective, fun a => ⟨⟨a, onto f h n a⟩, rfl⟩⟩
end OMA.S_mo_439346
open OMA.S_mo_439346 in
theorem OMA.solution : type_of% @OMA.S_mo_439346.main := by
 intro R _ A B _ _ _ _ f g hf hg
 let E := fun n => TensorProduct.congr (eqv f hf n) (eqv g hg n)
 have comm : ∀ n x, E n (tens (imageBond f) (imageBond g) n x) = tens f g n (E (n+1) x) := by
  intro n x; induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add a b ha hb => simp [ha, hb]
 refine ⟨{ toFun := fun x => ⟨fun n => E n (x.val n), fun n => (comm n _).symm.trans (congrArg (E n) (x.property n))⟩
           invFun := fun x => ⟨fun n => (E n).symm (x.val n), fun n => (E n).injective (by rw [comm]; simp [x.property n])⟩
           left_inv := by intro x; ext n : 2; simp
           right_inv := by intro x; ext n : 2; simp
           map_add' := by intro x y; ext n : 2; apply map_add
           map_smul' := by intro c x; ext n : 2; exact (E n).map_smul c (x.val n) }, ?_⟩
 intro x n; rfl
