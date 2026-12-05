import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @LordMike
-- Port of reductions/Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean by its author onto the identical hypothesis statement Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.

/-! OpenAI’s masked positive correlation and its polynomial chart. Registry extraction by Thomas Fredrickson with Codex. R3 by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Real Set MvPolynomial
open scoped BigOperators NNReal

def H1 : Prop :=
 ∀ (N : ℕ) [NeZero N] (p P ε a : ℝ) (f φ v : ZMod N → ℝ) (b : Bool),
 0 ≤ ε → exp (-p) ≤ a → (∀ z, φ z ∈ Icc 0 1) → (∀ z, 0 ≤ v z) →
 exp (-P) < (𝔼 z, ((if b then 1+φ z*(f z/a-1) else 1)-(1+ε))*v z) →
 exp (-(p+P)) ≤ 𝔼 z, (f z-(1+ε)*a)*(φ z*v z)

def H2 : Prop :=
 ∃ T : (N : ℕ) → [NeZero N] → ℕ → ℝ → (ZMod N → ℝ) → Prop, let cmp := fun (N : ℕ) [NeZero N] s r (f : ZMod N → ℝ) (g : ℝ) => ∀ v, T N s r v → (𝔼 x, (f x-g)*v x) ≤ exp (-r)
((∀ (N : ℕ) [NeZero N] s r, 2 ≤ r → T N s r (fun _ => 1)) ∧
(∀ (N : ℕ) [NeZero N] s p q v, p ≤ q → T N s p v → T N s q v) ∧
(∀ s : ℕ, 1 ≤ s → ∀ ε ∈ Ioo (0:ℝ) 1, ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] p, 2 ≤ p → Odd N → exp ((p+2)^C) ≤ N →
∀ (f J : ZMod N → ℝ) (g : ℝ), (∀ x, f x ∈ Icc 0 (exp p)) → (∀ x, J x ∈ Icc 0 (exp p)) → g ∈ Icc 1 (exp p) →
cmp N s ((p+2)^C) f g → ∃ E : Finset (ZMod N), (E.card:ℝ) ≤ exp (-p)*N ∧ ∀ h ∉ E, ∀ v,
T N (s-1) p v → (𝔼 x, (f x-(1+ε)*g)*J (x+h)*v (h+x)) ≤ exp (-p))) ∧
∀ k : ℕ, 4 ≤ k → let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
(φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
(∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
(Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
(∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
LipschitzWith L φ ∧ (L : ℝ)+2 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
φ (fun i => (z i : ℝ) - aeval
(Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
∃ A : ℕ, ∀ (N : ℕ) (hp : N.Prime), letI : NeZero N := ⟨hp.ne_zero⟩
∀ q ≥ (2:ℝ), ∀ (c : AddChar (ZMod N) ℂ) (t : Bool × Bool) v, T N (k-2) q v →
(∀ z, 0 ≤ v z) ∧ ∀ F : ZMod N → ℝ, let y := (q+2)^A
exp (-q) ≤ (𝔼 z, F z*((1+(if t.2 then 1 else -1)*(if t.1 then (c z).re else (c z).im))/2*v z)) →
∃ d g, d ≤ ⌊y⌋₊ ∧ patch d (y-d) g ∧ (∀ i < N, g i ∈ Icc 0 1) ∧ exp (-y) ≤ 𝔼 z : ZMod N, F z*g z.val

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro unmask cert
  obtain ⟨T,laws,charts⟩ := cert
  refine ⟨T,laws,?_⟩
  intro k hk patch ε he D
  obtain ⟨A,charts⟩ := charts k hk
  let S := D+1
  let C := max (64*k) ((S+1)*A+D+1)
  refine ⟨1+ε,C,by linarith [he.1],by dsimp [C]; omega,by dsimp [C]; omega,?_⟩
  intro p hp x N f hn a ha hsize hf gap
  letI : NeZero N := ⟨hn.ne_zero⟩
  let P := (2+p)^D
  let q := (2+p)^S
  have hb : 1 ≤ 2+p := by linarith
  have hP : 1 ≤ P := one_le_pow₀ hb
  have hq : q = P*(2+p) := pow_succ _ _
  have hsum : p+P ≤ q := by rw [hq]; nlinarith [mul_nonneg (sub_nonneg.mpr hP) (show 0 ≤ p+1 by linarith)]
  have hq2 : 2 ≤ q := by linarith
  have hN : 64*k ≤ N := by
    have hnat : 64*k ≤ C := le_max_left _ _
    have hexp : ((64*k:ℕ):ℝ) ≤ exp x := by
      apply (Nat.cast_le.mpr hnat).trans
      apply le_trans _ (Real.add_one_le_exp _)
      have h2 : (2:ℝ)^C ≤ x := pow_le_pow_left₀ (by norm_num) (by linarith) _
      have hp2 := Nat.lt_two_pow_self (n := C)
      have hp2' : (C:ℝ) < (2:ℝ)^C := by exact_mod_cast hp2
      linarith
    exact_mod_cast hexp.trans hsize
  have H := gap hN
  change ¬∀ (c : AddChar (ZMod N) ℂ) (t : Bool × Bool) (b : Bool) v,
    T N (k-2) P v → (𝔼 z, ((if b then 1+((1+(if t.2 then 1 else -1)*(if t.1 then (c z).re else (c z).im))/2)*(f z.val/a-1) else 1)-(1+ε))*v z) ≤ exp (-P) at H
  push Not at H
  obtain ⟨c,t,b,v,hv,hgap⟩ := H
  let φ := fun z : ZMod N => (1+(if t.2 then 1 else -1)*(if t.1 then (c z).re else (c z).im))/2
  have hu : ∀ z, φ z ∈ Icc 0 1 := by
    intro z
    have hnorm : ‖c z‖ = 1 := by simpa using AddChar.norm_apply c z
    have hr := Complex.abs_re_le_norm (c z)
    have hi := Complex.abs_im_le_norm (c z)
    rw [hnorm] at hr hi
    obtain ⟨hl,hr⟩ := abs_le.mp hr
    obtain ⟨hb,hi⟩ := abs_le.mp hi
    rcases t with ⟨_ | _, _ | _⟩ <;> constructor <;> dsimp [φ] <;> linarith
  obtain ⟨hv₀,convert⟩ := charts N hn q hq2 c t v (laws.2.1 N (k-2) P q v (by linarith) hv)
  let F := fun z : ZMod N => f z.val-(1+ε)*a
  have hscore := unmask N p P ε a (fun z => f z.val) φ v b he.1.le ha hu hv₀ hgap
  obtain ⟨d,g,hd,hg,hr,hs⟩ := convert F ((exp_le_exp.mpr (neg_le_neg hsum)).trans hscore)
  have hflo : (q+2)^A ≤ x := by
    have hstep : q+2 ≤ (2+p)^(S+1) := by
      rw [pow_succ]
      change q+2 ≤ q*(2+p)
      nlinarith
    apply (pow_le_pow_left₀ (by linarith) hstep A).trans
    rw [← pow_mul]
    exact pow_le_pow_right₀ hb (by dsimp [C]; omega)
  obtain ⟨w,P,φ,L,hm,hw,hP,hφ,hsup,hlip,hL,hval⟩ := hg
  refine ⟨d,g,hd.trans (Nat.floor_le_floor hflo),⟨w,P,φ,L,hm,hw,hP,hφ,hsup,hlip,hL.trans (exp_le_exp.mpr (sub_le_sub_right hflo _)),hval⟩,hr,?_⟩
  apply (exp_le_exp.mpr (neg_le_neg hflo)).trans
  have equiv (g : ZMod N → ℝ) : (𝔼 z, g z) = 𝔼 i : Fin N, g (i.val : ZMod N) := by
    cases N with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n =>
      change (𝔼 z : ZMod (n+1), g z) = 𝔼 z : ZMod (n+1), g (z.val : ZMod (n+1))
      simp only [ZMod.natCast_zmod_val]
  rw [equiv] at hs
  have hval (i : Fin N) : (i.val : ZMod N).val = i.val := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]
  simpa only [F,hval] using hs

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
