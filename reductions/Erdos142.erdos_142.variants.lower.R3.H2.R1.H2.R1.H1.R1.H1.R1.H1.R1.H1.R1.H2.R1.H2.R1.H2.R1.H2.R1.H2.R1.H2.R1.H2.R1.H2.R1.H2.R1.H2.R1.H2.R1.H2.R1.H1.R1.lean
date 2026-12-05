import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! The degree-one Fourier bound, quadratic base and higher degree induction from OpenAI’s cyclic inverse proof. Scalar chart formulation and registry integration by Thomas Fredrickson with Codex. R3 by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

def H1 : Prop :=
 ∀ (n : ℕ+) (f : ZMod n → ℂ), (∀ x, ‖f x‖ ≤ 1) → ∃ c : AddChar (ZMod n) ℂ,
 (𝔼 h, ‖𝔼 x, f x*star (f (x+h))‖^2) ≤ ‖𝔼 x, f x*star (c x)‖^2

def H2 : Prop :=
 let A (n : ℕ+) (s : ℕ) (y : ℝ) (g : ZMod n → ℂ) := ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
 (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
 (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
 (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧ d+log (2+L) ≤ y ∧
 ∀ u, g u = ((∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval (Sum.elim (fun _ => (u.val:ℝ)) (fun j => (z (j.castLE i.isLt.le):ℝ))) (P i))):ℝ)
 let V (s : ℕ) := ∃ k : ℕ, 2 ≤ k ∧ ∀ (n : ℕ+) (p : ℝ), 2 ≤ p → ∀ f : ZMod n → ℂ, (∀ x, ‖f x‖ ≤ 1) →
 let d := s+1
 let m := 𝔼 h : Fin d → ZMod n, 𝔼 x, ∏ v : Fin d → Bool,
  let z := f (x+∑ i, if v i then h i else 0)
  if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z
 let y := (p+k)^k
 exp (-p)^(2^d:ℕ) ≤ m.re → ∃ g, A n s y g ∧ exp (-y) ≤ ‖𝔼 x, f x*star (g x)‖
 (∀ (n : ℕ+) (f : ZMod n → ℂ), (∀ x, ‖f x‖ ≤ 1) → ∃ c : AddChar (ZMod n) ℂ,
 (𝔼 h, ‖𝔼 x, f x*star (f (x+h))‖^2) ≤ ‖𝔼 x, f x*star (c x)‖^2) → V 1

def H3 : Prop :=
 let A (n : ℕ+) (s : ℕ) (y : ℝ) (g : ZMod n → ℂ) := ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
 (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
 (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
 (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧ d+log (2+L) ≤ y ∧
 ∀ u, g u = ((∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval (Sum.elim (fun _ => (u.val:ℝ)) (fun j => (z (j.castLE i.isLt.le):ℝ))) (P i))):ℝ)
 let V (s : ℕ) := ∃ k : ℕ, 2 ≤ k ∧ ∀ (n : ℕ+) (p : ℝ), 2 ≤ p → ∀ f : ZMod n → ℂ, (∀ x, ‖f x‖ ≤ 1) →
 let d := s+1
 let m := 𝔼 h : Fin d → ZMod n, 𝔼 x, ∏ v : Fin d → Bool,
  let z := f (x+∑ i, if v i then h i else 0)
  if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z
 let y := (p+k)^k
 exp (-p)^(2^d:ℕ) ≤ m.re → ∃ g, A n s y g ∧ exp (-y) ≤ ‖𝔼 x, f x*star (g x)‖
 (∀ (n : ℕ+) (A S L M : Finset (ZMod n)), A.Nonempty → S.Nonempty → L.Nonempty →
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
 ∃ S ⊆ A, E ≤ 16*#S*a^2 ∧ #(S-S)*E^6 ≤ 16384*a^18*#S) → V 2

def H4 : Prop :=
 let A (n : ℕ+) (s : ℕ) (y : ℝ) (g : ZMod n → ℂ) := ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
 (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
 (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
 (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧ d+log (2+L) ≤ y ∧
 ∀ u, g u = ((∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval (Sum.elim (fun _ => (u.val:ℝ)) (fun j => (z (j.castLE i.isLt.le):ℝ))) (P i))):ℝ)
 let V (s : ℕ) := ∃ k : ℕ, 2 ≤ k ∧ ∀ (n : ℕ+) (p : ℝ), 2 ≤ p → ∀ f : ZMod n → ℂ, (∀ x, ‖f x‖ ≤ 1) →
 let d := s+1
 let m := 𝔼 h : Fin d → ZMod n, 𝔼 x, ∏ v : Fin d → Bool,
  let z := f (x+∑ i, if v i then h i else 0)
  if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z
 let y := (p+k)^k
 exp (-p)^(2^d:ℕ) ≤ m.re → ∃ g, A n s y g ∧ exp (-y) ≤ ‖𝔼 x, f x*star (g x)‖
 (∀ (n : ℕ+) (A S L M : Finset (ZMod n)), A.Nonempty → S.Nonempty → L.Nonempty →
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
 ∃ S ⊆ A, E ≤ 16*#S*a^2 ∧ #(S-S)*E^6 ≤ 16384*a^18*#S) → ∀ d : ℕ, V (d+2) → V (d+3)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro four one two step
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
  intro A almost lattice energy s hs
  obtain rfl | hs := eq_or_lt_of_le hs
  · exact one four
  obtain ⟨d,hd⟩ : ∃ d : ℕ, s=d+2 := ⟨s-2,by omega⟩
  subst s
  rename_i hp
  clear hs hp
  induction d with
  | zero => exact two almost lattice energy
  | succ d ih => exact step almost lattice energy d ih

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
