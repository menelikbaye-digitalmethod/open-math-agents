import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @LordMike
-- Port of reductions/Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean by its author onto the identical hypothesis statement Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.

/-! Single-coordinate scored patch and representative-window selection from OpenAI Progressions, revision 3344da59991e. Registry integration by Thomas Fredrickson with Codex. Original R3 by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open Real Set MvPolynomial
open scoped BigOperators NNReal

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
  let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+2 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
  ∃ (H : ℝ) (C : ℕ), 1 < H ∧ 1 ≤ C ∧ ∀ p ≥ (2:ℝ), ∀ a ≥ exp (-p),
    let x := (2+p)^C
    ∀ (N : ℕ) (f : ℕ → ℝ), N.Prime → exp x ≤ N →
      (∀ i < N, f i ∈ Icc 0 1) →
      (¬ ∃ u v : ℕ, 0 < v ∧ ∀ j < k, u+j*v < N ∧ f (u+j*v) ≠ 0) →
      a ≤ 𝔼 i : Fin N, f i.val →
      ∃ (d : ℕ) (g : ℕ → ℝ), d ≤ ⌊x⌋₊ ∧ patch d (x-d) g ∧
        (∀ i < N, g i ∈ Icc 0 1) ∧ exp (-x) ≤ 𝔼 i : Fin N, (f i.val-H*a)*g i.val

def H2 : Prop :=
  let window := fun (x : ℝ) (v : ℝ → ℝ) =>
    ∃ (c : ℝ) (L : ℝ≥0), (∀ t, 0 ≤ v t ∧ v t ≤ 1) ∧
      (∀ t, v t ≠ 0 → 0 < t ∧ t < 1 ∧ |t-c| < 1/4) ∧
      LipschitzWith L v ∧ (L:ℝ)+2 ≤ exp x
  ∃ D : ℕ, 2 ≤ D ∧ ∀ (N : ℕ) (z : Fin N → ℝ) (q M σ : ℝ),
    0 < N → 0 ≤ q → 0 < M → M ≤ exp q → exp (-q) ≤ σ →
    (∀ i, |z i| ≤ M) → σ ≤ 𝔼 i, z i → 1/(N:ℝ) ≤ σ/(100*M) →
    ∃ v : ℝ → ℝ, window ((q+2)^D) v ∧
      exp (-((q+2)^D)) ≤ 𝔼 i : Fin N, z i*v ((i.val:ℝ)/N)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro raw localize k hk patch window
  obtain ⟨H,C,hH,hC,seed⟩ := raw k hk
  obtain ⟨D,hD,select⟩ := localize
  obtain ⟨K,hK⟩ := exists_nat_ge (100*H)
  let m := max C K
  refine ⟨H,(m+1)*D,hH,by exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),?_⟩
  intro p hp a ha x N f hprime hsize hf hfree hmean
  letI : NeZero N := ⟨hprime.ne_zero⟩
  let b := (2+p)^C
  let q := (2+p)^m
  have hb0 : 1 ≤ b := one_le_pow₀ (by linarith)
  have hq1 : 1 ≤ q := one_le_pow₀ (by linarith)
  have hbq : b ≤ q := pow_le_pow_right₀ (by linarith) (le_max_left C K)
  have hqD : (q+2)^D ≤ x := by
    rw [show x = ((2+p)^(m+1))^D by simp only [x,pow_mul]]
    apply pow_le_pow_left₀ (by linarith)
    rw [pow_succ]
    change q+2 ≤ q*(2+p)
    nlinarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ q by linarith)]
  have hq2 : 2*q ≤ x := by
    have hpow := pow_le_pow_right₀ (show 1 ≤ q+2 by linarith) hD
    nlinarith [hpow,hqD,sq_nonneg q]
  have hkb : (K:ℝ) ≤ q := by
    have h : (K:ℝ) ≤ (2:ℝ)^K := by exact_mod_cast (Nat.lt_two_pow_self (n := K)).le
    exact h.trans ((pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ 2+p by linarith) K).trans
      (pow_le_pow_right₀ (by linarith) (le_max_right C K)))
  have hHexp : 100*H ≤ exp q := hK.trans (hkb.trans (by linarith [add_one_le_exp q]))
  have hx : b ≤ x := by linarith
  obtain ⟨d,g,hd,hg,hr,hs⟩ := seed p hp a ha N f hprime ((exp_le_exp.mpr hx).trans hsize) hf hfree hmean
  have ha1 : a ≤ 1 := hmean.trans ((Finset.expect_le_expect (fun i _ => (hf i.val i.isLt).2)).trans_eq (Fintype.expect_const 1))
  have ha0 : 0 ≤ a := (exp_pos (-p)).le.trans ha
  let z := fun i : Fin N => (f i.val-H*a)*g i.val
  have hz (i : Fin N) : |z i| ≤ H := by
    have hh := hf i.val i.isLt
    have hr' := hr i.val i.isLt
    have hHa : 0 ≤ H*a := mul_nonneg (by linarith) ha0
    have hHa' : H*a ≤ H := mul_le_of_le_one_right (by linarith) ha1
    dsimp only [z]
    rw [abs_mul,abs_of_nonneg hr'.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hr'.2).trans (abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩)
  have hinv : 1/(N:ℝ) ≤ exp (-b)/(100*H) := by
    have hn : 0 < (N:ℝ) := by exact_mod_cast hprime.pos
    apply (div_le_div_iff₀ hn (by linarith : 0 < 100*H)).mpr
    rw [one_mul,exp_neg]
    apply (le_inv_mul_iff₀ (exp_pos b)).mpr
    calc
      exp b * (100 * H) ≤ exp b * exp q := mul_le_mul_of_nonneg_left hHexp (exp_pos _).le
      _ = exp (b+q) := (exp_add ..).symm
      _ ≤ N := (exp_le_exp.mpr (by linarith)).trans hsize
  obtain ⟨v,hv,score⟩ := select N z q H (exp (-b)) hprime.pos (by linarith) (by linarith)
    (by linarith [hHexp]) (exp_le_exp.mpr (neg_le_neg hbq)) hz hs hinv
  obtain ⟨w,P,φ,L,hw,hw',hP,hφ,hsup,hlip,hL,hg'⟩ := hg
  obtain ⟨c,V,hvr,hvs,hvl,hvL⟩ := hv
  refine ⟨d,g,v,hd.trans (Nat.floor_le_floor hx),
    ⟨w,P,φ,L,hw,hw',hP,hφ,hsup,hlip,hL.trans (exp_le_exp.mpr (sub_le_sub_right hx _)),hg'⟩,
    ⟨c,V,hvr,hvs,hvl,hvL.trans (exp_le_exp.mpr hqD)⟩,?_⟩
  apply ((exp_le_exp.mpr (neg_le_neg hqD)).trans score).trans_eq
  apply Finset.expect_congr rfl
  intro i _
  dsimp only [z]
  ring

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
