import Mathlib
/-! # Which equation of a Butterfly?
Source: https://mathoverflow.net/questions/273664

An exact algebraic parametric equation. Nonunique and undefined intersections are excluded. Both orders of endpoints occur by allowing both signs of v.
-/
namespace OMA.S_mo_273664
abbrev Pt := ℝ × ℝ
def sub (p q : Pt) : Pt := (p.1-q.1,p.2-q.2)
def det (p q : Pt) : ℝ := p.1*q.2-p.2*q.1
def F (a h b e f c : ℝ) (p : Pt) : ℝ := a*p.1^2+2*h*p.1*p.2+b*p.2^2+e*p.1+f*p.2+c
noncomputable def meet (A B J G : Pt) : Pt :=
 let U := sub J A
 let V := sub G B
 let t := det (sub B A) V / det U V
 (A.1+t*U.1,A.2+t*U.2)
theorem main : ∀ (a h b e f c d : ℝ) (A B X : Pt), 0 < d →
 ( (∃ J G : Pt, F a h b e f c J = 0 ∧ F a h b e f c G = 0 ∧
 (J.1-G.1)^2+(J.2-G.2)^2=d^2 ∧ det (sub J A) (sub G B) ≠ 0 ∧
 det (sub X A) (sub J A) = 0 ∧ det (sub X B) (sub G B) = 0) ↔
 ∃ m v : Pt, v.1^2+v.2^2=d^2/4 ∧
 (2*a*m.1+2*h*m.2+e)*v.1+(2*h*m.1+2*b*m.2+f)*v.2=0 ∧
 F a h b e f c m+a*v.1^2+2*h*v.1*v.2+b*v.2^2=0 ∧
 det (sub (m.1+v.1,m.2+v.2) A) (sub (m.1-v.1,m.2-v.2) B) ≠ 0 ∧
 X = meet A B (m.1+v.1,m.2+v.2) (m.1-v.1,m.2-v.2)) := by sorry
end OMA.S_mo_273664
