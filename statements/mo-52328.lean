import Mathlib
/-! # Consistent r.e. extensions of non r.e. theories
https://mathoverflow.net/questions/52328

A uniform description-length criterion using only finite coverage and finite consistency tests. The primitive coding of sentences is the fixed syntax presentation. `listed` uses the halting-domain convention for r.e. sets.
-/
namespace OMA.S_mo_52328
open FirstOrder FirstOrder.Language
variable {L : Language} [Primcodable L.Sentence]
def listed (e : Nat.Partrec.Code) : L.Theory := {p | (e.eval (Encodable.encode p)).Dom}
def RE (A : L.Theory) : Prop := ∃ e, A = listed e

theorem main : ∀ (T : L.Theory), T.IsSatisfiable → ¬ RE T →
  ((∃ A : L.Theory, T ⊆ A ∧ A.IsSatisfiable ∧ RE A) ↔
   ∃ C : Finset Nat.Partrec.Code, ∀ F W : Finset L.Sentence, (↑F : L.Theory) ⊆ T →
     ∃ e ∈ C, (↑F : L.Theory) ⊆ listed e ∧ ((listed e : L.Theory) ∩ ↑W).IsSatisfiable) := by sorry
end OMA.S_mo_52328
