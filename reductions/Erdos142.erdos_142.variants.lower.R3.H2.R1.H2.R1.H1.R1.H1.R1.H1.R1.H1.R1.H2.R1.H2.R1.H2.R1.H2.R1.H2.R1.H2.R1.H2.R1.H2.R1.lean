import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! OpenAI’s boosted Croot–Sisask estimate for three convolutions. Thomas Fredrickson with Codex extracted the sample-to-shift argument for the shared-axis certificate. R3 by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Real Set MvPolynomial
open scoped BigOperators NNReal Pointwise

def H1 : Prop :=
 (∀ (X : Type) (A : Finset X) (n m : ℕ), let S := Fintype.piFinset (fun _ : Fin n => A)
 ∀ f : X → ℝ, m ≠ 0 → (∀ i, ∑ a ∈ S, f (a i) = 0) →
 ∑ a ∈ S, |∑ i, f (a i)|^(2*m) ≤ (8*(m:ℝ))^m*n^(m-1)*∑ a ∈ S, ∑ i, |f (a i)|^(2*m)) →
 ∀ (N : ℕ) [NeZero N] (A S L M : Finset (ZMod N)), A.Nonempty → S.Nonempty → L.Nonempty →
 ∀ q : ℕ, 0 < q → ∀ e > (0:ℝ),
 let m := ⌈1+log (max 1 ((M.card:ℝ)/L.card))⌉₊
 let k := ⌈256*(m:ℝ)/((e/q)/exp 1)^2⌉₊
 let a := fun (B : Finset (ZMod N)) (f : ZMod N → ℝ) x => (∑ b ∈ B, f (x-b))/B.card
 let u := a L (a A (fun x => if x ∈ M then 1 else 0))
 ∃ T ⊆ S, ∃ z ∈ T, (A.card:ℝ)^k/2*S.card/(A+S).card^k ≤ T.card ∧
 ∀ x, |((a (T.map (Equiv.subRight z).toEmbedding))^[q] u) x-u x| ≤ e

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
 ∀ v, T N s q v → ∀ (c : AddChar (ZMod N) ℂ) (t : Bool × Bool) (F : ZMod N → ℝ),
 let φ := fun u => (1+(if t.2 then 1 else -1)*(if t.1 then (c u).re else (c u).im))/2
 let y := (q+2)^K
 exp (-q) ≤ (𝔼 u, F u*φ u*v u) → ∃ (d : ℕ) (w : Fin d → ℕ)
 (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ) (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
 Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
 (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1
 (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧ (∀ z, b z ∈ Icc 0 1) ∧
 (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧ d+log (2+L) ≤ y ∧
 exp (-y) ≤ 𝔼 u : ZMod N, F u*∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval
 (Sum.elim (fun _ => (u.val:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro periods cert
  obtain ⟨T,⟨one,mono,shift⟩,positive,chart⟩ := cert
  refine ⟨T,⟨one,mono,?_⟩,positive,?_⟩
  · intro sample s hs ε hε
    obtain ⟨C,hC,go⟩ := shift (periods sample) s hs ε hε
    refine ⟨C,hC,?_⟩
    intro N _ p hp ho hN f J g hf hJ hg tests
    exact go N p hp ho hN f J g ⟨fun x => (hf x).1,fun x => (hf x).2⟩
      ⟨fun x => (hJ x).1,fun x => (hJ x).2⟩ hg tests
  intro s hs A
  obtain ⟨K,hK,go⟩ := chart s hs
  refine ⟨K,hK,?_⟩
  intro N _ q hq v hv c t φ F hscore
  obtain ⟨d,w,P,b,L,hwgt,hlim,hdeg,hunit,hsupp,hlip,hcost,hdet⟩ := go N q hq v hv c t F hscore
  let g := fun u : Unit → ℕ => ∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval
    (Sum.elim (fun j => (u j:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  exact ⟨d,g,⟨w,P,b,L,hwgt,hlim,hdeg,hunit,hsupp,hlip,hcost,fun _ => rfl⟩,hdet⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
