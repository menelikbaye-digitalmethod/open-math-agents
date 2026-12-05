import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib

/-! The large-modulus degree step of the cyclic inverse theorem: additive quadruples. The scalar charts g h of the
derivatives of f, obtained on a dense set H of shifts, satisfy the fourfold relation of Gowers on many additive
quadruples: for at least exp (-y) n^3 triples (a, h, k) with h, h-a, k, k-a in H the average of
star (g h x) * g (h-a) (x+a) * g k x * star (g (k-a) (x+a)) is at least exp (-y) (H1; two applications of the
Cauchy-Schwarz inequality, valid for every bounded family). The step from such a family to a chart of degree d+3 is
H2; the Croot-Sisask antecedent of the parent, which is proved on main, is no longer carried.
In openai/math (Apache-2.0), revision 3344da59991e: exists_many_correlated_additive_quadruples
(lean/OAI/Combinatorics/Progressions/Estimates/NativeSelectedCorrelators.lean) and
derivative_correlations_force_additive_quadruples (Estimates/BooleanCubeProduct.lean). The scalar chart class is the
one of Thomas Fredrickson with Codex; the first two levels of this branch are by core-port (queue s21). -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

def H1 : Prop :=
 let A (n:ℕ+) (s:ℕ) (y:ℝ) (g:ZMod n→ℂ):=∃ (d:ℕ) (w:Fin d→ℕ) (P:(i:Fin d)→MvPolynomial (Unit⊕Fin i) ℝ)
 (b:(Fin d→ℝ)→ℝ) (L:ℝ≥0),Monotone w∧(∀ i,w i∈Icc 1 s)∧
 (∀ i,P i∈restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j=>w (j.castLE i.isLt.le))) m≤w i})∧
 (∀ z,b z∈Icc 0 1)∧(∀ z,b z ≠ 0→∀ i,|z i|≤1/4)∧LipschitzWith L b∧d+log (2+L)≤y∧
 ∀ u,g u=((∑' z:Fin d→ℤ,b (fun i=>(z i:ℝ)-aeval (Sum.elim (fun _=>(u.val:ℝ)) (fun j=>(z (j.castLE i.isLt.le):ℝ))) (P i))):ℝ)
 let M (n:ℕ+) (D:ℕ) (f:ZMod n→ℂ):=(𝔼 h:Fin D→ZMod n,𝔼 x,∏ v:Fin D→Bool,
  (let z:=f (x+∑ i,if v i then h i else 0)
  if (∑ i,if v i then 1 else 0:ℕ)%2=0 then z else star z)).re
 let U (R:(n:ℕ+)→ℝ→(ZMod n→ℂ)→ℝ→Prop):=∃ k:ℕ,2≤k∧∀ (n:ℕ+) (p:ℝ),2≤p→∀ f:ZMod n→ℂ,(∀ x,‖f x‖≤1)→R n p f ((p+k)^k)
 let Q (d:ℕ):=U fun n p f y=>exp (-p)^(2^(d+4):ℕ)≤M n (d+4) f→∃ H:Finset (ZMod n),exp (-y)*n≤#H∧
  ∀ h∈H,∃ g,A n (d+2) y g∧exp (-y)≤‖𝔼 x,f x*star (f (x+h))*star (g x)‖
 let Q' (d:ℕ):=U fun n p f y=>exp (-p)^(2^(d+4):ℕ)≤M n (d+4) f→∃ (H:Finset (ZMod n)) (g:ZMod n→ZMod n→ℂ) (T:Finset (ZMod n×ZMod n×ZMod n)),exp (-y)*n≤#H∧
  (∀ h∈H,A n (d+2) y (g h)∧exp (-y)≤‖𝔼 x,f x*star (f (x+h))*star (g h x)‖)∧exp (-y)*(n:ℝ)^3≤#T∧
  ∀ t∈T,t.2.1∈H∧t.2.1-t.1∈H∧t.2.2∈H∧t.2.2-t.1∈H∧
  exp (-y)≤‖𝔼 x,star (g t.2.1 x)*g (t.2.1-t.1) (x+t.1)*g t.2.2 x*star (g (t.2.2-t.1) (x+t.1))‖
 ∀ d:ℕ,Q d→Q' d

def H2 : Prop :=
 let A (n:ℕ+) (s:ℕ) (y:ℝ) (g:ZMod n→ℂ):=∃ (d:ℕ) (w:Fin d→ℕ) (P:(i:Fin d)→MvPolynomial (Unit⊕Fin i) ℝ)
 (b:(Fin d→ℝ)→ℝ) (L:ℝ≥0),Monotone w∧(∀ i,w i∈Icc 1 s)∧
 (∀ i,P i∈restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j=>w (j.castLE i.isLt.le))) m≤w i})∧
 (∀ z,b z∈Icc 0 1)∧(∀ z,b z ≠ 0→∀ i,|z i|≤1/4)∧LipschitzWith L b∧d+log (2+L)≤y∧
 ∀ u,g u=((∑' z:Fin d→ℤ,b (fun i=>(z i:ℝ)-aeval (Sum.elim (fun _=>(u.val:ℝ)) (fun j=>(z (j.castLE i.isLt.le):ℝ))) (P i))):ℝ)
 let M (n:ℕ+) (D:ℕ) (f:ZMod n→ℂ):=(𝔼 h:Fin D→ZMod n,𝔼 x,∏ v:Fin D→Bool,
  (let z:=f (x+∑ i,if v i then h i else 0)
  if (∑ i,if v i then 1 else 0:ℕ)%2=0 then z else star z)).re
 let U (R:(n:ℕ+)→ℝ→(ZMod n→ℂ)→ℝ→Prop):=∃ k:ℕ,2≤k∧∀ (n:ℕ+) (p:ℝ),2≤p→∀ f:ZMod n→ℂ,(∀ x,‖f x‖≤1)→R n p f ((p+k)^k)
 let V (s:ℕ) (c:Prop):=U fun n p f y=>(c→exp y≤(n:ℝ))→exp (-p)^(2^(s+1):ℕ)≤M n (s+1) f→∃ g,A n s y g∧exp (-y)≤‖𝔼 x,f x*star (g x)‖
 let Q' (d:ℕ):=U fun n p f y=>exp (-p)^(2^(d+4):ℕ)≤M n (d+4) f→∃ (H:Finset (ZMod n)) (g:ZMod n→ZMod n→ℂ) (T:Finset (ZMod n×ZMod n×ZMod n)),exp (-y)*n≤#H∧
  (∀ h∈H,A n (d+2) y (g h)∧exp (-y)≤‖𝔼 x,f x*star (f (x+h))*star (g h x)‖)∧exp (-y)*(n:ℝ)^3≤#T∧
  ∀ t∈T,t.2.1∈H∧t.2.1-t.1∈H∧t.2.2∈H∧t.2.2-t.1∈H∧
  exp (-y)≤‖𝔼 x,star (g t.2.1 x)*g (t.2.1-t.1) (x+t.1)*g t.2.2 x*star (g (t.2.2-t.1) (x+t.1))‖
 (∀ (n:ℕ+) (r:ℕ) (f:(Fin r→ℤ)→+ZMod n) (R:Fin r→ℕ),
 let w i:=(R i:ℤ)
 let D:=Finset.Icc (-w) w
 InjOn f D→∃ b:Basis (Fin r) ℤ f.toIntLinearMap.ker,∀ i j,
 |((b i).1 j:ℝ)|≤r*(2:ℝ)^(r*(r-1)/2+r)/(#D/(n:ℝ))*(R j+1))→(∀ (G:Type) [Fintype G] [AddCommGroup G] (A:Finset G),let a:=#A
 let E:=A.addEnergy A
 ∃ S⊆A,E≤16*#S*a^2∧#(S-S)*E^6≤16384*a^18*#S)→∀ d:ℕ,V (d+2) False→Q' d→V (d+3) True

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro quad core
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2
  intro A M U V Q almost kernel energy d hV hQ
  exact core kernel energy d hV (quad d hQ)

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
