import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! OpenAI’s finite sampling moment estimate in the cyclic shift proof. The same proof applies at the rectangular and manuscript-box parents. Registry integration by Thomas Fredrickson with Codex. R3 by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Real Set MvPolynomial
open scoped BigOperators NNReal

def H1 : Prop :=
 ∀ (X : Type) (A : Finset X) (n m : ℕ), let S := Fintype.piFinset (fun _ : Fin n => A)
 ∀ f : X → ℝ, m ≠ 0 → (∀ i, ∑ a ∈ S, f (a i) = 0) →
 ∑ a ∈ S, |∑ i, f (a i)|^(2*m) ≤ (8*(m:ℝ))^m*n^(m-1)*∑ a ∈ S, ∑ i, |f (a i)|^(2*m)

def H2 : Prop :=
 ∃ T : (N : ℕ) → [NeZero N] → ℕ → ℝ → (ZMod N → ℝ) → Prop, let cmp := fun (N : ℕ) [NeZero N] s r (f : ZMod N → ℝ) (g : ℝ) => ∀ v, T N s r v → (𝔼 x, (f x-g)*v x) ≤ exp (-r)
 ((∀ (N : ℕ) [NeZero N] s r, 2 ≤ r → T N s r (fun _ => 1)) ∧
 (∀ (N : ℕ) [NeZero N] s p q v, p ≤ q → T N s p v → T N s q v) ∧
 ((∀ (X : Type) (A : Finset X) (n m : ℕ), let S := Fintype.piFinset (fun _ : Fin n => A)
 ∀ f : X → ℝ, m ≠ 0 → (∀ i, ∑ a ∈ S, f (a i) = 0) →
 ∑ a ∈ S, |∑ i, f (a i)|^(2*m) ≤ (8*(m:ℝ))^m*n^(m-1)*∑ a ∈ S, ∑ i, |f (a i)|^(2*m)) → ∀ s : ℕ, 1 ≤ s → ∀ ε ∈ Ioo (0:ℝ) 1, ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] p, 2 ≤ p → Odd N → exp ((p+2)^C) ≤ N →
 ∀ (f J : ZMod N → ℝ) (g : ℝ), (∀ x, f x ∈ Icc 0 (exp p)) → (∀ x, J x ∈ Icc 0 (exp p)) → g ∈ Icc 1 (exp p) →
 cmp N s ((p+2)^C) f g → ∃ E : Finset (ZMod N), (E.card:ℝ) ≤ exp (-p)*N ∧ ∀ h ∉ E, ∀ v,
 T N (s-1) p v → (𝔼 x, (f x-(1+ε)*g)*J (x+h)*v (h+x)) ≤ exp (-p))) ∧ (∀ (N : ℕ) [NeZero N] s q v, T N s q v → ∀ u, 0 ≤ v u) ∧
 ∀ s : ℕ, 1 ≤ s →
  let A := fun (d : ℕ) (x : ℝ) (g : (Unit → ℕ) → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim (fun _ => 1)
        (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ z, φ z ∈ Icc 0 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧
      d+log (2+(L:ℝ)) ≤ x ∧ ∀ t, g t = ∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval
        (Sum.elim (fun j => (t j:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
 ∃ K : ℕ, 2 ≤ K ∧ ∀ (N : ℕ) [NeZero N] q, 13 ≤ q →
 ∀ (v : ZMod N → ℝ), T N s q v → ∀ (c : AddChar (ZMod N) ℂ) (t : Bool × Bool),
 let φ := (fun u : ZMod N => (1+(if t.2 then 1 else -1)*(if t.1 then (c u).re else (c u).im))/2)
 ∀ F : ZMod N → ℝ, exp (-q) ≤ (𝔼 u, F u*φ u*v u) →
 ∃ d g, A d ((q+2)^K) g ∧ exp (-((q+2)^K)) ≤ 𝔼 u : ZMod N, F u*g (fun _ => u.val)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro sample cert
  obtain ⟨T,⟨one,mono,shift⟩,positive,chart⟩ := cert
  exact ⟨T,⟨one,mono,shift sample⟩,positive,chart⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
