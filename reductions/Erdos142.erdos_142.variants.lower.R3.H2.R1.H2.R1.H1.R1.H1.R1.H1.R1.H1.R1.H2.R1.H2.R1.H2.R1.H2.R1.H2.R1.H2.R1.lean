import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! OpenAI’s triangular chart bound and common manuscript-box certificate. Thomas Fredrickson with Codex integrated both registry specializations. R3 by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Real Set MvPolynomial
open scoped BigOperators NNReal

def H1 : Prop :=
 ∀ d : ℕ, ∀ (P : (i : Fin d) → (Fin i.val → ℤ) → ℝ) (φ : (Fin d → ℝ) → ℝ),
 (∀ x, φ x ∈ Icc 0 1) → (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) →
 (∑' z : Fin d → ℤ, φ (fun i => (z i : ℝ)-P i (fun j => z (j.castLE i.isLt.le)))) ∈ Icc 0 1

def H2 : Prop :=
 ∃ T : (N : ℕ) → [NeZero N] → ℕ → ℝ → (ZMod N → ℝ) → Prop, let cmp := fun (N : ℕ) [NeZero N] s r (f : ZMod N → ℝ) (g : ℝ) => ∀ v, T N s r v → (𝔼 x, (f x-g)*v x) ≤ exp (-r)
 ((∀ (N : ℕ) [NeZero N] s r, 2 ≤ r → T N s r (fun _ => 1)) ∧
 (∀ (N : ℕ) [NeZero N] s p q v, p ≤ q → T N s p v → T N s q v) ∧
 (∀ s : ℕ, 1 ≤ s → ∀ ε ∈ Ioo (0:ℝ) 1, ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] p, 2 ≤ p → Odd N → exp ((p+2)^C) ≤ N →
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

set_option maxHeartbeats 1600000 in

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro range cert
  obtain ⟨T,laws,positive,charts⟩ := cert
  refine ⟨T,laws,?_⟩
  intro k hk patch
  obtain ⟨K,hK,chart⟩ := charts (k-2) (by omega)
  refine ⟨3*K,?_⟩
  intro N hn q hq c t v hv
  letI : NeZero N := ⟨hn.ne_zero⟩
  refine ⟨positive N (k-2) q v hv,?_⟩
  intro F y hscore
  let r := q+13
  have hqr : q ≤ r := by dsimp [r]; linarith
  have bound : (r+2)^K ≤ y := by
    change (r+2)^K ≤ (q+2)^(3*K)
    rw [pow_mul]
    apply pow_le_pow_left₀ (by dsimp [r]; linarith)
    dsimp [r]; nlinarith [sq_nonneg (q-2),mul_nonneg (show 0 ≤ q-2 by linarith) (sq_nonneg q)]
  have hs : exp (-r) ≤ 𝔼 z, F z*((1+(if t.2 then 1 else -1)*(if t.1 then (c z).re else (c z).im))/2)*v z := by
    apply (exp_le_exp.mpr (neg_le_neg hqr)).trans
    simpa only [mul_assoc] using hscore
  obtain ⟨d,g,⟨w,P,φ,L,hm,hw,hP,hφ,hsub,hlip,hL,hval⟩,hgain⟩ :=
    chart N r (by dsimp [r]; linarith) v (laws.2.1 N (k-2) q r v hqr hv) c t F hs
  have hd : (d:ℝ) ≤ y := by
    have hp := log_nonneg (show 1 ≤ 2+(L:ℝ) by linarith [L.coe_nonneg])
    linarith
  have hl : (L:ℝ)+2 ≤ exp (y-d) := by
    have h := exp_le_exp.mpr (show log (2+(L:ℝ)) ≤ y-d by linarith)
    rw [exp_log (by positivity)] at h
    simpa only [add_comm 2 (L:ℝ)] using h
  refine ⟨d,fun n => g (fun _ => n),Nat.le_floor hd,⟨w,P,φ,L,hm,hw,hP,hφ,hsub,hlip,hl,fun n => hval (fun _ => n)⟩,?_,(exp_le_exp.mpr (neg_le_neg bound)).trans hgain⟩
  intro n _
  change g (fun _ => n) ∈ Icc 0 1
  rw [hval]
  exact range d (fun i z => aeval (Sum.elim (fun _ : Unit => (n:ℝ)) (fun j => (z j:ℝ))) (P i)) φ hφ hsub

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
