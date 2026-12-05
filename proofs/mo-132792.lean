import OMAStatements.S_mo_132792
import Mathlib
open OMA.S_mo_132792
namespace Encoding
variable {L : Sig} (M : Model L)
abbrev D := Option (Sigma M.D)
def inj (s : L.S) (x : M.D s) : D M := some ⟨s,x⟩
noncomputable abbrev flat : Flat L := by
 classical
 exact { D := D M
         fn := fun f a => if h : ∃ b : (i : Fin (L.nf f)) → M.D (L.inp f i), ∀ i, a i = inj M _ (b i) then inj M _ (M.fn f h.choose) else none
         rel := fun r a => ∃ b : (i : Fin (L.nr r)) → M.D (L.arg r i), (∀ i, a i = inj M _ (b i)) ∧ M.rel r b
         tag := fun s x => ∃ y, x = inj M s y }
theorem uniq {s} {x y : M.D s} (h : inj M s x = inj M s y) : x = y := by simpa [inj] using h
theorem tm {n c s} (t : @T L n c s) (e : (i : Fin n) → M.D (c i)) : eval (flat M) (fun i => inj M _ (e i)) (erase t) = inj M _ (val M e t) := by
 induction t with
 | var => rfl
 | app f a ih =>
   simp only [erase, eval, val]
   unfold flat
   split
   next h => apply congrArg; apply congrArg; funext i; exact (uniq M ((ih i).symm.trans (h.choose_spec i))).symm
   next h => exact (h ⟨_,fun i => ih i⟩).elim
end Encoding
open Encoding
theorem OMA.solution : type_of% @OMA.S_mo_132792.main := by
 intro L M
 refine ⟨flat M, inj M, ?_⟩
 intro n c p
 induction p with
 | eq a b => intro e; simp only [tr, holds, sat, tm]; exact ⟨uniq M, congrArg _⟩
 | rel r a =>
   intro e
   simp only [tr, holds, sat, tm]
   change (∃ b, (∀ i, inj M _ (val M e (a i)) = inj M _ (b i)) ∧ M.rel r b) ↔ _
   constructor
   · rintro ⟨b,h,hb⟩
     have he : (fun i => val M e (a i)) = b := funext (fun i => uniq M (h i))
     rwa [he]
   · intro h; exact ⟨_, fun _ => rfl,h⟩
 | neg p ih => intro e; exact not_congr (ih e)
 | conj p q hp hq => intro e; exact and_congr (hp e) (hq e)
 | @ex n c s p ih =>
   intro e
   simp only [tr, holds, eval, sat]
   have aux (x : M.D s) : Fin.cases (inj M s x) (fun i => inj M _ (e i)) = (fun i : Fin (n+1) => inj M (Fin.cases s c i) (@Fin.cases n (fun j => M.D (@Fin.cases n (fun _ => L.S) s c j)) x e i)) := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
   constructor
   · rintro ⟨z,⟨x,rfl⟩,hx⟩; rw [aux] at hx; exact ⟨x,(ih _).mp hx⟩
   · rintro ⟨x,h⟩; refine ⟨inj M s x,⟨x,rfl⟩,?_⟩; rw [aux]; exact (ih _).mpr h
