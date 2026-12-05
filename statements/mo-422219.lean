import Mathlib
/-! # Almost acyclicity of the complex of configuration spaces of noncollinear points in projective plane over finite fields
https://mathoverflow.net/questions/422219 -/
namespace OMA.S_mo_422219
inductive Pt (F : Type) where | aff (x y : F) | inf (t : F) | vert deriving DecidableEq, Fintype
def vec {F} [Field F] : Pt F → Fin 3 → F | .aff x y => ![x,y,1] | .inf t => ![1,t,0] | .vert => ![0,1,0]
def good {F} [Field F] (a b c : Pt F) := let x:=vec a; let y:=vec b; let z:=vec c; x 0*(y 1*z 2-y 2*z 1)+x 1*(y 2*z 0-y 0*z 2)+x 2*(y 0*z 1-y 1*z 0) ≠ 0
abbrev Arc {F} [Field F] (s : List (Pt F)) := s.Nodup ∧ ∀ a∈s, ∀ b∈s, ∀ c∈s, a≠b → b≠c → a≠c → good a b c
abbrev Words (F : Type) := List (List (Pt F))
abbrev Deg {F} [Field F] (k : ℕ) (z : Words F) := ∀ s∈z, s.length=k ∧ Arc s
def faces {F} (p : ℕ) (z : Words F) : Words F := z.flatMap fun s => ((List.range s.length).filter (fun i => i%2==p)).map s.eraseIdx
theorem main : ∀ (F : Type) [Field F] [Fintype F], 7 < Fintype.card F → ∀ k : ℕ, 0 < k → (∃ s : List (Pt F), s.length > k ∧ Arc s) → ∀ a b : Words F, Deg k a → Deg k b → (faces 0 a ++ faces 1 b).Perm (faces 1 a ++ faces 0 b) → ∃ u v : Words F, Deg (k+1) u ∧ Deg (k+1) v ∧ (faces 0 u ++ faces 1 v ++ b).Perm (faces 1 u ++ faces 0 v ++ a) := by sorry
end OMA.S_mo_422219
