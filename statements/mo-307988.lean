import Mathlib
/-! # Valuations of root group elements appearing in the intersection of Iwasawa and Cartan double cosets
https://mathoverflow.net/questions/307988 -/
namespace OMA.S_mo_307988
abbrev F := ℚ_[2]
abbrev M := Matrix (Fin 4) (Fin 4) F
noncomputable def root (i j : Fin 4) (x : F) : M := 1 + Matrix.single i j x
noncomputable def tor (a : Fin 4 → ℤ) : M := Matrix.diagonal (fun i => (2 : F) ^ (-a i))
def K (A : M) : Prop := (∀ i j, ‖A i j‖ ≤ 1) ∧ ∃ B : M, A * B = 1 ∧ B * A = 1 ∧ ∀ i j, ‖B i j‖ ≤ 1
abbrev Factor := Fin 4 × Fin 4 × F
noncomputable def mat (f : Factor) := root f.1 f.2.1 f.2.2
theorem main : ∀ (a b : Fin 4 → ℤ) (l : List Factor), Antitone a → (∀ f ∈ l, f.1 < f.2.1 ∧ f.2.2 ≠ 0) → (l.map (fun f => (f.1,f.2.1))).Nodup → (∃ L R, K L ∧ K R ∧ (l.map mat).prod * tor b = L * tor a * R) → ∀ f ∈ l, ‖f.2.2‖ ≤ (2 : ℝ) ^ (a 0 - a 3) := by sorry
end OMA.S_mo_307988
