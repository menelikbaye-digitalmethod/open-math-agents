import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib

/-! The large-modulus degree step of the cyclic inverse theorem: first difference. A function with a large Gowers
cube average of dimension d+4 has many multiplicative derivatives with a large cube average of dimension d+3, and the
inverse theorem of degree d+2 gives each of them a scalar chart (H1). The remaining step, from these derivative
charts to a chart of degree d+3, is H2. In openai/math (Apache-2.0), revision 3344da59991e, this is the entry of the
proof of exists_mixed_primitive_correlation_large_modulus
(lean/OAI/Combinatorics/Progressions/Estimates/AxisCompression.lean, MixedPrimitiveGowers.lean,
NativeIteratedDifferencing.lean). The scalar chart class is the one of Thomas Fredrickson with Codex (ancestor
reductions); here it is written without optional spaces, and M, U abbreviate the cube average and the common
quantifier prefix. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
 let V (s:ℕ) (c:Prop):=U fun n p f y=>(c→exp y≤(n:ℝ))→exp (-p)^(2^(s+1):ℕ)≤M n (s+1) f→∃ g,A n s y g∧exp (-y)≤‖𝔼 x,f x*star (g x)‖
 let Q (d:ℕ):=U fun n p f y=>exp (-p)^(2^(d+4):ℕ)≤M n (d+4) f→∃ H:Finset (ZMod n),exp (-y)*n≤#H∧
  ∀ h∈H,∃ g,A n (d+2) y g∧exp (-y)≤‖𝔼 x,f x*star (f (x+h))*star (g x)‖
 ∀ d:ℕ,V (d+2) False→Q d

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
 let Q (d:ℕ):=U fun n p f y=>exp (-p)^(2^(d+4):ℕ)≤M n (d+4) f→∃ H:Finset (ZMod n),exp (-y)*n≤#H∧
  ∀ h∈H,∃ g,A n (d+2) y g∧exp (-y)≤‖𝔼 x,f x*star (f (x+h))*star (g x)‖
 (∀ (n:ℕ+) (A S L M:Finset (ZMod n)),A.Nonempty→S.Nonempty→L.Nonempty→
 ∀ q>(0:ℕ),∀ e>(0:ℝ),let m:=⌈1+log (max 1 ((#M:ℝ)/#L))⌉₊
 let k:=⌈256*(m:ℝ)/((e/q)/exp 1)^2⌉₊
 let a:=fun (B:Finset (ZMod n)) (f:ZMod n→ℝ) x=>(∑ b∈B,f (x-b))/#B
 let u:=a L (a A (fun x=>if x∈M then 1 else 0))
 ∃ T⊆S,∃ z∈T,(#A:ℝ)^k/2*#S/#(A+S)^k≤#T∧
 ∀ x,|((a (T.map (Equiv.subRight z).toEmbedding))^[q] u) x-u x|≤e)→(∀ (n:ℕ+) (r:ℕ) (f:(Fin r→ℤ)→+ZMod n) (R:Fin r→ℕ),
 let w i:=(R i:ℤ)
 let D:=Finset.Icc (-w) w
 InjOn f D→∃ b:Basis (Fin r) ℤ f.toIntLinearMap.ker,∀ i j,
 |((b i).1 j:ℝ)|≤r*(2:ℝ)^(r*(r-1)/2+r)/(#D/(n:ℝ))*(R j+1))→(∀ (G:Type) [Fintype G] [AddCommGroup G] (A:Finset G),let a:=#A
 let E:=A.addEnergy A
 ∃ S⊆A,E≤16*#S*a^2∧#(S-S)*E^6≤16384*a^18*#S)→∀ d:ℕ,V (d+2) False→Q d→V (d+3) True

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro diff core
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2
  intro A V almost kernel energy d hV
  exact core almost kernel energy d hV (diff d hV)

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
