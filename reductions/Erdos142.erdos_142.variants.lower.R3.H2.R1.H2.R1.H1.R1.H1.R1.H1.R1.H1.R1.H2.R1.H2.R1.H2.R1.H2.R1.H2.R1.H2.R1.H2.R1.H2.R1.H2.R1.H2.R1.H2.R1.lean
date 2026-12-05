import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! The additive-energy estimate in OpenAI’s cyclic inverse argument. Thomas Fredrickson with Codex specialized the Balog–Szemerédi–Gowers estimate to the R1 shift and represented its nonnegative test functions by a monotone family. R3 by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

def H1 : Prop :=
 ∀ (G : Type) [Fintype G] [AddCommGroup G] (A : Finset G), let a := #A
 let E := A.addEnergy A
 ∃ S ⊆ A, E ≤ 16*#S*a^2 ∧ #(S-S)*E^6 ≤ 16384*a^18*#S

def H2 : Prop :=
 ∃ (K : ℕ → ℕ) (C : ℕ → ℝ → ℕ), ∀ n : ℕ+, let G := ZMod n
 ∃ T : ℕ → ℝ →o Set (G → ℝ≥0), (∀ s, 1 ∈ T s 2) ∧ ∀ s ≥ 1,
 ((∀ (n : ℕ+) (A S L M : Finset (ZMod n)), A.Nonempty → S.Nonempty → L.Nonempty →
 ∀ q > (0:ℕ), ∀ e > (0:ℝ), let m := ⌈1+log (max 1 ((#M:ℝ)/#L))⌉₊
 let k := ⌈256*(m:ℝ)/((e/q)/exp 1)^2⌉₊
 let a := fun (B : Finset (ZMod n)) (f : ZMod n → ℝ) x => (∑ b ∈ B, f (x-b))/#B
 let u := a L (a A (fun x => if x ∈ M then 1 else 0))
 ∃ T ⊆ S, ∃ z ∈ T, (#A:ℝ)^k/2*#S/#(A+S)^k ≤ #T ∧
 ∀ x, |((a (T.map (Equiv.subRight z).toEmbedding))^[q] u) x-u x| ≤ e) → (∀ (n : ℕ+) (r : ℕ) (f : (Fin r → ℤ) →+ ZMod n) (R : Fin r → ℕ),
 let w i := (R i:ℤ)
 let D := Finset.Icc (-w) w
 InjOn f D → ∃ b : Basis (Fin r) ℤ f.toIntLinearMap.ker, ∀ i j,
 |((b i).1 j:ℝ)| ≤ r*(2:ℝ)^(r*(r-1)/2+r)/(#D/(n:ℝ))*(R j+1)) → (∀ (G : Type) [Fintype G] [AddCommGroup G] (A : Finset G), let a := #A
 let E := A.addEnergy A
 ∃ S ⊆ A, E ≤ 16*#S*a^2 ∧ #(S-S)*E^6 ≤ 16384*a^18*#S) → ∀ e ∈ Ioo (0:ℝ) 1, ∀ p ≥ (2:ℝ), let y := (p+2)^(C s e+2)
 Odd (n:ℕ) → exp y ≤ n → ∀ (f J : G → ℝ) (g : ℝ), let I := Icc (0:G → ℝ) (fun _ => exp p)
 f ∈ I → J ∈ I → g ∈ Icc 1 (exp p) → (∀ v ∈ T s y, (𝔼 x, (f x-g)*v x) ≤ exp (-y)) →
 ∃ E : Finset G, (#E:ℝ) ≤ exp (-p)*n ∧ ∀ h ∉ E, ∀ v ∈ T (s-1) p,
 (𝔼 x, (f x-(1+e)*g)*J (x+h)*v (h+x)) ≤ exp (-p)) ∧
 ∀ q ≥ (13:ℝ), ∀ v ∈ T s q, ∀ (c : AddChar G ℂ) (t : Bool × Bool) (F : G → ℝ),
 let y := (q+2)^(K s+2)
 (exp (-q) ≤ 𝔼 u, F u*((1+(if t.2 then 1 else -1)*(if t.1 then (c u).re else (c u).im))/2)*v u) →
 ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
 (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
 (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
 (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧ d+log (2+L) ≤ y ∧
 exp (-y) ≤ 𝔼 u, F u*∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval (Sum.elim (fun _ => (u.val:ℝ)) (fun j => (z (j.castLE i.isLt.le):ℝ))) (P i))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro energy data
  obtain ⟨K,C,families⟩ := data
  refine ⟨K,C,?_⟩
  intro n G
  obtain ⟨T,one,part⟩ := families n
  let lift (v : G → ℝ≥0) : G → ℝ := fun x => v x
  refine ⟨fun s p => lift '' (T s p),?_,?_,?_,?_⟩
  · intro s p hp
    exact ⟨1,(T s).monotone hp (one s),rfl⟩
  · intro s p q hp v hv
    obtain ⟨u,hu,rfl⟩ := hv
    exact ⟨u,(T s).monotone hp hu,rfl⟩
  · intro s p v hv
    obtain ⟨u,hu,rfl⟩ := hv
    exact fun x => (u x).property
  intro s hs
  obtain ⟨shift,chart⟩ := part s hs
  refine ⟨?_,?_⟩
  · intro almost kernel e he p hp y odd size f J g I hf hJ hg tests
    obtain ⟨E,hE,all⟩ := shift almost kernel energy e he p hp odd size f J g hf hJ hg
      (fun u hu => tests _ ⟨u,hu,rfl⟩)
    refine ⟨E,hE,?_⟩
    intro h hh v hv
    obtain ⟨u,hu,rfl⟩ := hv
    exact all h hh u hu
  intro q hq v hv c mask F y score
  obtain ⟨u,hu,rfl⟩ := hv
  exact chart q hq u hu c mask F score

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
