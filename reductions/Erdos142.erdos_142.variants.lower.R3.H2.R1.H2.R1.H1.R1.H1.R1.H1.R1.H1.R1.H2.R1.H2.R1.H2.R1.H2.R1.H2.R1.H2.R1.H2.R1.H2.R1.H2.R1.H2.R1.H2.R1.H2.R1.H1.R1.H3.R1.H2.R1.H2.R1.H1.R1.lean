import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Proper integer progressions parametrize the large Fourier coefficients of the multiplicative derivatives. OpenAI’s quadratic local-frequency proof, integrated by Thomas Fredrickson with Codex. R3 by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
open Real Set MvPolynomial Module
open scoped BigOperators Pointwise NNReal Classical Finset

def H1 : Prop :=
 (∀ (r s : ℕ) (A : Finset (Fin r → ℤ)), A.Nonempty → 0<s →
 ∃ (n : ℕ+) (J : Finset _) (f : (Fin r → ℤ) → ZMod n), J ⊆ A ∧ #A ≤ 2*s*#J ∧
 IsAddFreimanIso s J (J.image f) f ∧ (n:ℝ) ≤ 2*(#(A-A)/(#A:ℝ))^(2*s)*#A) → (∀ (n : ℕ+) (A S L M : Finset (ZMod n)), A.Nonempty → S.Nonempty → L.Nonempty →
 ∀ q > (0:ℕ), ∀ e > (0:ℝ), let m := ⌈1+log (max 1 ((#M:ℝ)/#L))⌉₊
 let k := ⌈256*(m:ℝ)/((e/q)/exp 1)^2⌉₊
 let a := fun (B : Finset (ZMod n)) (f : ZMod n → ℝ) x => (∑ b ∈ B, f (x-b))/#B
 let u := a L (a A (fun x => if x ∈ M then 1 else 0))
 ∃ T ⊆ S, ∃ z ∈ T, (#A:ℝ)^k/2*#S/#(A+S)^k ≤ #T ∧
 ∀ x, |((a (T.map (Equiv.subRight z).toEmbedding))^[q] u) x-u x| ≤ e) → (∀ (G : Type) [Fintype G] [AddCommGroup G] (A : Finset G), let a := #A
 let E := A.addEnergy A
 ∃ S ⊆ A, E ≤ 16*#S*a^2 ∧ #(S-S)*E^6 ≤ 16384*a^18*#S) → ∃ k : ℕ, 2 ≤ k ∧ ∀ (n : ℕ+) (p : ℝ), 0 ≤ p → ∀ f : ZMod n → ℂ, (∀ x, ‖f x‖ ≤ 1) →
 let G := ZMod n
 let m := 𝔼 h : Fin 3 → G, 𝔼 x, ∏ v : Fin 3 → Bool,
  let z := f (x+∑ i, if v i then h i else 0)
  if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z
 let y := (p+k)^k
 exp (-p)^8 ≤ m.re → ∃ H : Finset G, exp (-y)*n ≤ #H ∧ ∃ (r : ℕ) (R : Fin r → ℕ) (e a : (Fin r → ℤ) →+ G) (u v : G),
 let D := {x | ∀ i, |x i| ≤ (R i:ℤ)}
 (r:ℝ) ≤ y ∧ InjOn e D ∧ ∀ h ∈ H, ∃ z ∈ D, h=u+e z ∧
 exp (-y) ≤ ‖𝔼 x, f x*star (f (x+h))*star (AddChar.zmodAddEquiv (v+a z) x)‖

def H2 : Prop :=
 (∀ (n : ℕ+) (r : ℕ) (f : (Fin r → ℤ) →+ ZMod n) (R : Fin r → ℕ),
 let w i := (R i:ℤ)
 let D := Finset.Icc (-w) w
 InjOn f D → ∃ b : Basis (Fin r) ℤ f.toIntLinearMap.ker, ∀ i j,
 |((b i).1 j:ℝ)| ≤ r*(2:ℝ)^(r*(r-1)/2+r)/(#D/(n:ℝ))*(R j+1)) → (∃ k : ℕ, 2 ≤ k ∧ ∀ (n : ℕ+) (p : ℝ), 0 ≤ p → ∀ f : ZMod n → ℂ, (∀ x, ‖f x‖ ≤ 1) →
 let G := ZMod n
 let m := 𝔼 h : Fin 3 → G, 𝔼 x, ∏ v : Fin 3 → Bool,
  let z := f (x+∑ i, if v i then h i else 0)
  if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z
 let y := (p+k)^k
 exp (-p)^8 ≤ m.re → ∃ H : Finset G, exp (-y)*n ≤ #H ∧ ∃ (r : ℕ) (R : Fin r → ℕ) (e a : (Fin r → ℤ) →+ G) (u v : G),
 let D := {x | ∀ i, |x i| ≤ (R i:ℤ)}
 (r:ℝ) ≤ y ∧ InjOn e D ∧ ∀ h ∈ H, ∃ z ∈ D, h=u+e z ∧
 exp (-y) ≤ ‖𝔼 x, f x*star (f (x+h))*star (AddChar.zmodAddEquiv (v+a z) x)‖) → ∃ k : ℕ, 2 ≤ k ∧ ∀ (n : ℕ+) (p : ℝ), 0 ≤ p → ∀ f : ZMod n → ℂ, (∀ x, ‖f x‖ ≤ 1) →
 let G := ZMod n
 let m := 𝔼 h : Fin 3 → G, 𝔼 x, ∏ v : Fin 3 → Bool,
  let z := f (x+∑ i, if v i then h i else 0)
  if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z
 let y := (p+k)^k
 exp (-p)^8 ≤ m.re → ∃ H : Finset G, exp (-y)*n ≤ #H ∧ ∃ (r : ℕ) (t c b : Fin r → ℝ) (a : ℝ) (u : G),
 (r:ℝ) ≤ y ∧ (∀ i, t i ∈ Ico 0 1 ∧ (∃ z : ℤ, (n:ℝ)*t i=z) ∧ |c i| ≤ exp y) ∧
 ∀ h ∈ H, let l i := (AddCircle.equivIco 1 (-(1/2)) ((((h.val:ℝ)-u.val)*t i-c i : ℝ) : UnitAddCircle)).val
 (∀ i, |l i| ≤ 1/16) ∧ exp (-y) ≤ ‖𝔼 x, f x*star (f (x+h))*star (AddCircle.toCircle
 ((x.val*(a+∑ i, l i*b i) : ℝ) : UnitAddCircle) : ℂ)‖

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro coords chart model almost kernel energy
  exact chart kernel (coords model almost energy)
end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
