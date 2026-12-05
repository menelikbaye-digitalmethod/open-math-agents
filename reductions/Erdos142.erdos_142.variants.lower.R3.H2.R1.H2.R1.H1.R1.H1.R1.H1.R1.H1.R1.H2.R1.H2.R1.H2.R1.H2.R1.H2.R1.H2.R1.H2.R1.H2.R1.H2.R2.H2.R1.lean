import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2
import Mathlib

/-! Uniform finite localization of the positive cyclic tests in OpenAI’s density proof. Lean port and atlas reduction by Thomas Fredrickson with Codex. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1
open Real Set MvPolynomial
open scoped BigOperators Pointwise NNReal

def H1 : Prop :=
 ∀ (N : ℕ) [NeZero N] (s : ℕ) (y : ℝ) (n : ℕ), 0 < n → (n:ℝ) ≤ exp y →
 let A := fun (r : ℝ) (g : ZMod N → ℝ) => ∃ (d : ℕ) (w : Fin d → ℕ)
 (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ) (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
 Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
 (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1
 (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧ (∀ z, b z ∈ Icc 0 1) ∧
 (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 3/16) ∧ LipschitzOnWith L b (Metric.ball 0 (1/4)) ∧ d+log (2+L) ≤ r ∧
 ∀ u : ZMod N, g u = ∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval
 (Sum.elim (fun _ => (u.val:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
 ∀ (G : Fin n → ZMod N → ℝ), (∀ j, A y (G j)) → ∀ (F : ZMod N → ℝ) (p : ℝ),
 exp (-p) ≤ (𝔼 u, F u*∑ j, G j u) →
 let A := fun (r : ℝ) (g : ZMod N → ℝ) => ∃ (d : ℕ) (w : Fin d → ℕ)
 (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ) (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
 Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
 (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1
 (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧ (∀ z, b z ∈ Icc 0 1) ∧
 (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧ d+log (2+L) ≤ r ∧
 ∀ u : ZMod N, g u = ∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval
 (Sum.elim (fun _ => (u.val:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
 ∃ g, A (y+16) g ∧ exp (-(p+y)) ≤ 𝔼 u, F u*g u

def H2 : Prop :=
 ∃ T : (N : ℕ) → [NeZero N] → ℕ → ℝ → Set (ZMod N → ℝ),
 ((∀ (N : ℕ) [NeZero N] s r, 2 ≤ r → T N s r 1) ∧
 (∀ (N : ℕ) [NeZero N] s p q v, p ≤ q → T N s p v → T N s q v) ∧
 ((∀ (N : ℕ) [NeZero N] (A S L M : Finset (ZMod N)), A.Nonempty → S.Nonempty → L.Nonempty →
 ∀ q : ℕ, 0 < q → ∀ e > (0:ℝ),
 let m := ⌈1+log (max 1 ((M.card:ℝ)/L.card))⌉₊
 let k := ⌈256*(m:ℝ)/((e/q)/exp 1)^2⌉₊
 let a := fun (B : Finset (ZMod N)) (f : ZMod N → ℝ) x => (∑ b ∈ B, f (x-b))/B.card
 let u := a L (a A (fun x => if x ∈ M then 1 else 0))
 ∃ T ⊆ S, ∃ z ∈ T, (A.card:ℝ)^k/2*S.card/(A+S).card^k ≤ T.card ∧
 ∀ x, |((a (T.map (Equiv.subRight z).toEmbedding))^[q] u) x-u x| ≤ e) → ∀ s : ℕ, 1 ≤ s → ∀ ε ∈ Ioo (0:ℝ) 1, ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] p, 2 ≤ p → Odd N → exp ((p+2)^C) ≤ N →
 ∀ (f J : ZMod N → ℝ) (g : ℝ), f ∈ Icc 0 (fun _ => exp p) → J ∈ Icc 0 (fun _ => exp p) → g ∈ Icc 1 (exp p) →
 (∀ v, T N s ((p+2)^C) v → (𝔼 x, (f x-g)*v x) ≤ exp (-((p+2)^C))) → ∃ E : Finset (ZMod N), (E.card:ℝ) ≤ exp (-p)*N ∧ ∀ h ∉ E, ∀ v,
 T N (s-1) p v → (𝔼 x, (f x-(1+ε)*g)*J (x+h)*v (h+x)) ≤ exp (-p))) ∧ (∀ (N : ℕ) [NeZero N] s q v, T N s q v → 0 ≤ v) ∧
 ∀ s : ℕ, 1 ≤ s → ∃ K : ℕ, 2 ≤ K ∧ ∀ (N : ℕ) [NeZero N] q, 13 ≤ q →
 ∀ v, T N s q v →
 let A := fun (r : ℝ) (g : ZMod N → ℝ) => ∃ (d : ℕ) (w : Fin d → ℕ)
 (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ) (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
 Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
 (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1
 (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧ (∀ z, b z ∈ Icc 0 1) ∧
 (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 3/16) ∧ LipschitzOnWith L b (Metric.ball 0 (1/4)) ∧ d+log (2+L) ≤ r ∧
 ∀ u : ZMod N, g u = ∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval
 (Sum.elim (fun _ => (u.val:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
 let y := (q+2)^K
 ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ exp y ∧ ∃ G : Fin n → ZMod N → ℝ,
 (∀ j, A y (G j)) ∧ ∀ u, ∑ j, G j u = v u

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro select atlas
  obtain ⟨T,core,hpos,all⟩ := atlas
  refine ⟨T,core,hpos,?_⟩
  intro s hs
  obtain ⟨K,hK,loc⟩ := all s hs
  refine ⟨K+2,by omega,?_⟩
  intro N _ q hq v hv F A Y score
  let y := (q+2)^K
  obtain ⟨n,hn,hn',G,hG,hv'⟩ := loc N q hq v hv
  obtain ⟨g,hg,hscore⟩ := select N s y n hn hn' G hG F q (by simpa only [hv'] using score)
  have hy : 1 ≤ y := one_le_pow₀ (by linarith : 1 ≤ q+2)
  have hyq : q ≤ y := by
    apply (show q ≤ q+2 by linarith).trans
    simpa only [pow_one] using (pow_le_pow_right₀ (by linarith : 1 ≤ q+2) (by omega : 1 ≤ K))
  have growth : y*225 ≤ Y := by
    change y*225 ≤ (q+2)^(K+2)
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (show 0 ≤ q-13 by linarith) (show 0 ≤ q+17 by linarith)]) (by linarith)
  obtain ⟨d,w,P,b,L,hw,hi,degree,unit,supp,lip,cost,eval⟩ := hg
  refine ⟨g,⟨d,w,P,b,L,hw,hi,degree,unit,supp,lip,by linarith,eval⟩,?_⟩
  exact (exp_le_exp.mpr (by linarith : -Y ≤ -(q+y))).trans hscore

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1
