import Mathlib

/-!
For the square of any abelian group with an element of nonzero double, the
shear (x,y)↦(2x−y,x) is an automorphism fixing the diagonal, but it is
neither a diagonal action nor a coordinate swap followed by one. In
particular this supplies the group-theoretic construction behind an elliptic
curve example for the question (r=2).

Source: https://mathoverflow.net/questions/232871
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_232871

def shear (G : Type) [AddCommGroup G] : G × G ≃ G × G where
  toFun p := (p.1+p.1-p.2, p.1)
  invFun p := (p.2, p.2+p.2-p.1)
  left_inv p := by ext <;> simp <;> abel
  right_inv p := by ext <;> simp <;> abel

theorem main : ∀ (G : Type) [AddCommGroup G] (u : G), u+u ≠ 0 →
    (∀ p q : G × G, shear G (p+q) = shear G p + shear G q) ∧
    (∀ x : G, shear G (x,x) = (x,x)) ∧
    (∀ f : G → G, (shear G : G × G → G × G) ≠ (fun p => (f p.1, f p.2))) ∧
    (∀ f : G → G, (shear G : G × G → G × G) ≠ (fun p => (f p.2, f p.1))) := by sorry

end OMA.S_mo_232871