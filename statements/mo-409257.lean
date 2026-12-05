import Mathlib
/-! # Poset of automorphism groups of variants of a structure
https://mathoverflow.net/questions/409257 -/
namespace OMA.S_mo_409257
abbrev Rel (n : ℕ) := (Fin n → ℚ) → Prop
structure Sig where
  k : ℕ
  ar : Fin k → ℕ
  r : (i : Fin k) → Rel (ar i)
inductive Def (S : Sig) : {n : ℕ} → Rel n → Prop
| eqv {n} (i j : Fin n) : Def S (fun x => x i = x j)
| par {n} (i : Fin n) (a : ℚ) : Def S (fun x => x i = a)
| atom (i : Fin S.k) : Def S (S.r i)
| sub {n m} {R : Rel n} (h : Def S R) (f : Fin n → Fin m) : Def S (fun x => R (x ∘ f))
| conj {n} {P Q : Rel n} (h : Def S P) (k : Def S Q) : Def S (fun x => P x ∧ Q x)
| neg {n} {P : Rel n} (h : Def S P) : Def S (fun x => ¬ P x)
| ex {n} {P : Rel (n+1)} (h : Def S P) : Def S (fun x => ∃ a, P (Fin.cons a x))
def fieldSig : Sig := ⟨2, fun _ => 3, fun i x => if i = 0 then x 0 + x 1 = x 2 else x 0 * x 1 = x 2⟩
def Aut (S : Sig) : Set (Equiv.Perm ℚ) := {g | ∀ i x, S.r i x ↔ S.r i (g ∘ x)}
def AGS : Set (Set (Equiv.Perm ℚ)) := {G | ∃ S, G = Aut S ∧ ∀ n (R : Rel n), Def S R ↔ Def fieldSig R}
theorem main : ∀ G ∈ AGS, ∃ F : Finset ℚ, ∀ g ∈ G, (∀ a ∈ F, g a = a) → g = 1 := by sorry
end OMA.S_mo_409257
