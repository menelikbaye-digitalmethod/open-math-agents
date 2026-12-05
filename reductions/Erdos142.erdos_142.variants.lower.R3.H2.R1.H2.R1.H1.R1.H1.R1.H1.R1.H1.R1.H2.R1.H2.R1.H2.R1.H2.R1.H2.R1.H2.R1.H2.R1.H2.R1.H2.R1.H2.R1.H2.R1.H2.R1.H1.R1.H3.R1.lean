import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! The small-modulus Fourier estimate and the large-modulus quadratic inverse from OpenAI’s proof. Scalar chart extraction and R1 integration by Thomas Fredrickson with Codex. R3 by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

private theorem expEight (p : ℝ) : exp (-(8*p)) = exp (-p)^8 := by
  rw [← exp_nat_mul]
  congr 1
  ring

def H1 : Prop :=
 let A (n : ℕ+) (s : ℕ) (y : ℝ) (g : ZMod n → ℂ) := ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
 (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
 (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
 (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧ d+log (2+L) ≤ y ∧
 ∀ u, g u = ((∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval (Sum.elim (fun _ => (u.val:ℝ)) (fun j => (z (j.castLE i.isLt.le):ℝ))) (P i))):ℝ)
 ∀ (n : ℕ+) (p : ℝ), 2 ≤ p → ∀ f : ZMod n → ℂ, (∀ x, ‖f x‖ ≤ 1) →
 let d := 3
 let m := 𝔼 h : Fin d → ZMod n, 𝔼 x, ∏ v : Fin d → Bool,
  let z := f (x+∑ i, if v i then h i else 0)
  if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z
 exp (-p)^(2^d:ℕ) ≤ m.re → ∃ g, A n 2 150 g ∧ exp (-p)^8 ≤ 32*(n:ℝ)*‖𝔼 x, f x*star (g x)‖

def H2 : Prop :=
 let A (n : ℕ+) (s : ℕ) (y : ℝ) (g : ZMod n → ℂ) := ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
 (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
 (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
 (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧ d+log (2+L) ≤ y ∧
 ∀ u, g u = ((∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval (Sum.elim (fun _ => (u.val:ℝ)) (fun j => (z (j.castLE i.isLt.le):ℝ))) (P i))):ℝ)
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
 ∃ S ⊆ A, E ≤ 16*#S*a^2 ∧ #(S-S)*E^6 ≤ 16384*a^18*#S) → ∃ k : ℕ, 2 ≤ k ∧ ∀ (n : ℕ+) (p : ℝ), 2 ≤ p → ∀ f : ZMod n → ℂ, (∀ x, ‖f x‖ ≤ 1) →
 let d := 3
 let m := 𝔼 h : Fin d → ZMod n, 𝔼 x, ∏ v : Fin d → Bool,
  let z := f (x+∑ i, if v i then h i else 0)
  if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z
 let y := (p+k)^k
 exp y ≤ (n:ℝ) → exp (-p)^(2^d:ℕ) ≤ m.re → ∃ g, A n 2 y g ∧ exp (-y) ≤ ‖𝔼 x, f x*star (g x)‖

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro small large
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3
  intro A V almost kernel energy
  obtain ⟨k,hk,useLarge⟩ := large almost kernel energy
  refine ⟨k+4,by omega,?_⟩
  intro n p hp f hunit d m y mass
  let q := (p+k)^k
  let x := p+(k+4:ℕ)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : 8 ≤ x := by dsimp [x];push_cast;linarith only [hk2,hp]
  have hx1 : 1 ≤ x := by linarith
  have hpx : p+6 ≤ x := by dsimp [x];push_cast;linarith only [hk2]
  have hq0 : 0 ≤ q := pow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) _
  have hq : q ≤ x^k := pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by dsimp [x];push_cast;linarith) _
  have hsq : x^2 ≤ x^k := pow_le_pow_right₀ hx1 hk
  have hx8 : 8*p+150 ≤ 4*x^2 := by nlinarith only [hpx,hx,hp,sq_nonneg (x-8)]
  have hpwr : 5*x^k ≤ y := by
    calc
      _ ≤ x^k*x := by nlinarith only [mul_nonneg (pow_nonneg (by linarith : 0 ≤ x) k) (by linarith : 0 ≤ x-5)]
      _ = x^(k+1) := (pow_succ _ _).symm
      _ ≤ x^(k+4) := pow_le_pow_right₀ hx1 (by omega)
  have hb : q+8*p+150 ≤ y := by linarith only [hpwr,hq,hsq,hx8]
  by_cases hn : exp q ≤ (n:ℝ)
  · obtain ⟨g,⟨d,w,P,b,L,mono,weight,deg,unitv,sup,lip,cost,val⟩,score⟩ := useLarge n p hp f hunit hn mass
    exact ⟨g,⟨d,w,P,b,L,mono,weight,deg,unitv,sup,lip,cost.trans (by linarith only [hp,hb]),val⟩,
      (exp_le_exp.mpr (by change -y ≤ -q;linarith only [hb,hp])).trans score⟩
  obtain ⟨g,⟨D,w,P,b,L,mono,weight,deg,unitv,sup,lip,cost,val⟩,score⟩ := small n p hp f hunit mass
  refine ⟨g,⟨D,w,P,b,L,mono,weight,deg,unitv,sup,lip,cost.trans (by linarith only [hb,hq0,hp]),val⟩,?_⟩
  let v := ‖𝔼 x, f x*star (g x)‖
  have hv : 0 ≤ v := norm_nonneg _
  have coef : 32*(n:ℝ) ≤ exp (150+q) := by
    rw [exp_add]
    apply mul_le_mul (by linarith [add_one_le_exp (150:ℝ)]) (not_le.mp hn).le (by positivity) (exp_nonneg _)
  have hs : exp (-(8*p)) ≤ exp (150+q)*v := by
    calc
      _ = exp (-p)^8 := expEight p
      _ ≤ _ := score.trans (mul_le_mul_of_nonneg_right coef hv)
  calc
    exp (-y) ≤ exp (-(8*p)-(150+q)) := exp_le_exp.mpr (by linarith only [hb])
    _ = _ := exp_sub _ _
    _ ≤ v := (div_le_iff₀ (exp_pos _)).2 ((hs.trans_eq (mul_comm _ _)))

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
