import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Four polynomial charts for a cyclic character mask in OpenAI’s density argument. Port, rank-one chart construction and registry bridge by Thomas Fredrickson with Codex. R3 by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2
open Real Set MvPolynomial
open scoped BigOperators Pointwise NNReal

def H1 : Prop :=
 ∀ (N : ℕ) [NeZero N] (s : ℕ), 1 ≤ s →
 let A := fun (r : ℝ) (g : ZMod N → ℝ) => ∃ (d : ℕ) (w : Fin d → ℕ)
 (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ) (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
 Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
 (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1
 (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧ (∀ z, b z ∈ Icc 0 1) ∧
 (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧ d+log (2+L) ≤ r ∧
 ∀ u : ZMod N, g u = ∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval
 (Sum.elim (fun _ => (u.val:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
 ∀ (q : ℝ) g, A q g → ∀ (c : AddChar (ZMod N) ℂ) (t : Bool × Bool),
 let φ := fun u => (1+(if t.2 then 1 else -1)*(if t.1 then (c u).re else (c u).im))/2
 ∃ G : Fin 4 → ZMod N → ℝ, (∀ j, A (q+8) (G j)) ∧ ∀ u, g u*φ u = ∑ j, G j u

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
 ∀ v, T N s q v → ∀ F : ZMod N → ℝ,
 let A := fun (r : ℝ) (g : ZMod N → ℝ) => ∃ (d : ℕ) (w : Fin d → ℕ)
 (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ) (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
 Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
 (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1
 (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧ (∀ z, b z ∈ Icc 0 1) ∧
 (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧ d+log (2+L) ≤ r ∧
 ∀ u : ZMod N, g u = ∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval
 (Sum.elim (fun _ => (u.val:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
 let y := (q+2)^K
 exp (-q) ≤ (𝔼 u, F u*v u) → ∃ g, A y g ∧ exp (-y) ≤ 𝔼 u, F u*g u

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro partition data
  obtain ⟨T,core,pos,unmasked⟩ := data
  refine ⟨T,core,pos,?_⟩
  intro s hs
  obtain ⟨K,hK,chart⟩ := unmasked s hs
  refine ⟨K+1,by omega,?_⟩
  intro N _ q hq v hv c t F φ Y score
  let y := (q+2)^K
  obtain ⟨g,hg,hgain⟩ := chart N q hq v hv (fun u => F u*φ u) score
  obtain ⟨G,hG,split⟩ := partition N s hs y g hg c t
  have digits : exp (-y) ≤ ∑ j : Fin 4, 𝔼 u, F u*G j u := by
    apply hgain.trans
    rw [← Finset.expect_sum_comm]
    apply Finset.expect_le_expect
    intro u _
    rw [← Finset.mul_sum, ← split]
    change F u*φ u*g u ≤ F u*(g u*φ u)
    rw [mul_right_comm, mul_assoc]
  obtain ⟨j,hj⟩ : ∃ j, exp (-y)/4 ≤ 𝔼 u, F u*G j u := by
    by_contra! bad
    have lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun (i : Fin 4) (_ : i ∈ Finset.univ) => bad i)
    simp at lt
    linarith
  obtain ⟨d,w,P,b,L,hw,hi,hp,hb,hsu,hl,hcost,eval⟩ := hG j
  have hy : 1 ≤ y := one_le_pow₀ (by linarith : 1 ≤ q+2)
  have bound : y+8 ≤ Y := by
    change y+8 ≤ (q+2)^(K+1)
    rw [pow_succ]
    change y+8 ≤ y*(q+2)
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ q-13 by linarith)]
  refine ⟨d,w,P,b,L,hw,hi,hp,hb,hsu,hl,hcost.trans bound,?_⟩
  have decay : exp (-(y+8)) ≤ exp (-y)/4 := by
    rw [neg_add,exp_add,exp_neg (8:ℝ), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (exp_nonneg _) (by norm_num) (by linarith [Real.add_one_le_exp (8:ℝ)])
  exact ((exp_le_exp.mpr (neg_le_neg bound)).trans (decay.trans hj)).trans
    (Finset.expect_le_expect (fun u _ => le_of_eq (congrArg (F u * ·) (eval u))))

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2
