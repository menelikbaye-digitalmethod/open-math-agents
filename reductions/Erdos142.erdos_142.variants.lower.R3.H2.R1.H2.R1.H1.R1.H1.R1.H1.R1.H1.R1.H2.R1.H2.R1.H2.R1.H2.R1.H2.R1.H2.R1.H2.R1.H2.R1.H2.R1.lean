import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! The bounded-coordinate lattice basis in OpenAI’s higher-rank proof. Thomas Fredrickson with Codex tied the same testing family to the translated shifts and the scored polynomial charts. R3 by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise

def H1 : Prop :=
 ∀ (ι : Type) [Fintype ι] (Λ : Submodule ℤ (ι → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
 (n : ℕ), Nonempty (Basis (Fin n) ℤ Λ) → ∀ (v : Fin n → ι → ℝ) (R : ι → ℝ),
 (∀ i, v i ∈ Λ) → LinearIndependent ℝ v → (∀ i j, |v i j| ≤ R j) →
 ∃ b : Basis (Fin n) ℤ Λ, ∀ i j, |(b i : ι → ℝ) j| ≤ n*R j

def H2 : Prop :=
 ∃ (K : ℕ → ℕ) (C : ℕ → ℝ → ℕ), ∀ n : ℕ+, let G := ZMod n
 ∃ T : ℕ → ℝ → Set (G → ℝ), (∀ s p, 2 ≤ p → 1 ∈ T s p) ∧ (∀ s, Monotone (T s)) ∧
 (∀ s p v, v ∈ T s p → 0 ≤ v) ∧ ∀ s ≥ 1,
 ((∀ (n : ℕ+) (A S L M : Finset (ZMod n)), A.Nonempty → S.Nonempty → L.Nonempty →
 ∀ q > (0:ℕ), ∀ e > (0:ℝ), let m := ⌈1+log (max 1 ((M.card:ℝ)/L.card))⌉₊
 let k := ⌈256*(m:ℝ)/((e/q)/exp 1)^2⌉₊
 let a := fun (B : Finset (ZMod n)) (f : ZMod n → ℝ) x => (∑ b ∈ B, f (x-b))/B.card
 let u := a L (a A (fun x => if x ∈ M then 1 else 0))
 ∃ T ⊆ S, ∃ z ∈ T, (A.card:ℝ)^k/2*S.card/(A+S).card^k ≤ T.card ∧
 ∀ x, |((a (T.map (Equiv.subRight z).toEmbedding))^[q] u) x-u x| ≤ e) → (∀ (ι : Type) [Fintype ι] (Λ : Submodule ℤ (ι → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
 (n : ℕ), Nonempty (Basis (Fin n) ℤ Λ) → ∀ (v : Fin n → ι → ℝ) (R : ι → ℝ),
 (∀ i, v i ∈ Λ) → LinearIndependent ℝ v → (∀ i j, |v i j| ≤ R j) →
 ∃ b : Basis (Fin n) ℤ Λ, ∀ i j, |(b i : ι → ℝ) j| ≤ n*R j) → ∀ e ∈ Ioo (0:ℝ) 1, ∀ p ≥ (2:ℝ), let y := (p+2)^(C s e+2)
 Odd (n:ℕ) → exp y ≤ n → ∀ (f J : G → ℝ) (g : ℝ), let I := Icc (0:G → ℝ) (fun _ => exp p)
 f ∈ I → J ∈ I → g ∈ Icc 1 (exp p) → (∀ v ∈ T s y, (𝔼 x, (f x-g)*v x) ≤ exp (-y)) →
 ∃ E : Finset G, (E.card:ℝ) ≤ exp (-p)*n ∧ ∀ h ∉ E, ∀ v ∈ T (s-1) p,
 (𝔼 x, (f x-(1+e)*g)*J (x+h)*v (h+x)) ≤ exp (-p)) ∧
 ∀ q ≥ (13:ℝ), ∀ v ∈ T s q, ∀ (c : AddChar G ℂ) (t : Bool × Bool) (F : G → ℝ),
 let y := (q+2)^(K s+2)
 (exp (-q) ≤ 𝔼 u, F u*((1+(if t.2 then 1 else -1)*(if t.1 then (c u).re else (c u).im))/2)*v u) →
 ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
 (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
 (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
 (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧ d+log (2+L) ≤ y ∧
 exp (-y) ≤ 𝔼 u, F u*∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval (Sum.elim (fun _ => (u.val:ℝ)) (fun j => (z (j.castLE i.isLt.le):ℝ))) (P i))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro hb data
  obtain ⟨K,C,all⟩ := data
  let T := fun (N : ℕ) [NeZero N] => (all ⟨N,Nat.pos_of_ne_zero (NeZero.ne N)⟩).choose
  have prop (N : ℕ) [NeZero N] := (all ⟨N,Nat.pos_of_ne_zero (NeZero.ne N)⟩).choose_spec
  refine ⟨T,⟨fun N _ s p hp => (prop N).1 s p hp,?_,?_⟩,?_,?_⟩
  · intro N _ s p q v hp hv
    exact (prop N).2.1 s hp hv
  · intro periods s hs e he
    refine ⟨C s e+2,by omega,?_⟩
    intro N _ p hp ho hN f J g hf hJ hg tests
    have boost : (∀ (n : ℕ+) (A S L M : Finset (ZMod n)), A.Nonempty → S.Nonempty → L.Nonempty →
 ∀ q > (0:ℕ), ∀ e > (0:ℝ), let m := ⌈1+log (max 1 ((M.card:ℝ)/L.card))⌉₊
 let k := ⌈256*(m:ℝ)/((e/q)/exp 1)^2⌉₊
 let a := fun (B : Finset (ZMod n)) (f : ZMod n → ℝ) x => (∑ b ∈ B, f (x-b))/B.card
 let u := a L (a A (fun x => if x ∈ M then 1 else 0))
 ∃ T ⊆ S, ∃ z ∈ T, (A.card:ℝ)^k/2*S.card/(A+S).card^k ≤ T.card ∧
 ∀ x, |((a (T.map (Equiv.subRight z).toEmbedding))^[q] u) x-u x| ≤ e) := by
      intro n A S L M hA hS hL q hq ε hε
      exact periods n A S L M hA hS hL q hq ε hε
    exact ((prop N).2.2.2 s hs).1 boost hb e he p hp ho hN f J g hf hJ hg tests
  · intro N _ s p v hv
    exact (prop N).2.2.1 s p v hv
  intro s hs
  refine ⟨K s+2,by omega,?_⟩
  intro N _ q hq v hv c mask F φ y test
  exact ((prop N).2.2.2 s hs).2 q hq v hv c mask F test

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
