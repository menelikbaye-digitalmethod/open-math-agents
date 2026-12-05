import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Dense and low-mean cases for a scored positive-rank interval patch. The prime-block argument and underlying progression mathematics are due to OpenAI. Thomas Fredrickson with Codex supplied the port and registry specialization. -/
open Real MvPolynomial Set
open scoped NNReal BigOperators
private theorem R1Domain.budget (x : ℝ) (hx : 2 ≤ x) (E : ℕ) (hE : 3 ≤ E) :
    (2+(x+2))^2 + (2+(x+2))^E ≤ (2+x)^(2*E+1) := by
  have hbase : 1 ≤ 2+(x+2) := by linarith
  have hshift : 2+(x+2) ≤ (2+x)^2 := by nlinarith [sq_nonneg x]
  have hpow : (2+(x+2))^E ≤ (2+x)^(2*E) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) hshift E
  have hsmall := pow_le_pow_right₀ hbase (show 2 ≤ E by omega)
  rw [pow_succ (2+x) (2*E)]
  have hnon : 0 ≤ (2+x)^(2*E) := by positivity
  nlinarith [mul_nonneg hnon (by linarith : 0 ≤ x)]

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
  let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+1 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
  ∀ (r : ℕ) (U V : ℝ) (g : ℕ → ℝ), U ≤ V → patch r U g → ∀ m : ℕ, patch r V (fun i => g (m+i))

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
  let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+1 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
  let ok := fun (N : ℕ) (f : ℕ → ℝ) =>
    (∀ i < N, f i ∈ Icc 0 1) ∧
    ¬ ∃ u v : ℕ, 0 < v ∧ ∀ j < k, u+j*v < N ∧ f (u+j*v) ≠ 0
  let result := fun (N : ℕ) (f : ℕ → ℝ) (x b : ℝ) (D : ℕ) =>
    ∃ (d M u v : ℕ) (g : ℕ → ℝ), patch d (x-d) g ∧ d ≤ D ∧
      0 < v ∧ (∀ i < M, u+v*i < N) ∧ exp (-x)*N ≤ M ∧
      exp (-x) ≤ 𝔼 i : Fin M, (f (u+v*i.val)-b)*g i.val
  ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 → ∃ E : ℕ, 3 ≤ E ∧
  ∀ (x a b : ℝ) (D : ℕ), 2 ≤ x → exp (-x) ≤ a → a ≤ b → b ≤ 1 →
    (∀ N f, Nat.Prime N → exp x ≤ N → ok N f → a ≤ 𝔼 i : Fin N, f i.val →
      result N f x b D) →
    ∀ (N : ℕ) f, Nat.Prime N → exp ((2+x)^E) ≤ N → ok N f →
    (𝔼 i : Fin N, f i.val) < a → ∀ r g, 0 < r → patch r (x-r) g →
    exp (-x) ≤ (𝔼 i : Fin N, (f i.val-a)*g i.val) →
    ∀ t ∈ Ioc (0:ℝ) 1, exp (-x) ≤ (𝔼 i : Fin N, if t ≤ g i.val then f i.val-a else 0) →
      result N f ((2+x)^E) ((1-τ)^(k-1)*b) (D+(k-2)*r)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro move prime k hk patch ok result τ hτ ht
  obtain ⟨E,hE,handle⟩ := prime k hk τ hτ ht
  refine ⟨2*E+1,by omega,?_⟩
  intro x a b D hx ha hab hb absolute N f hN hf r g hr hg score far P m hP hPsize hm hPlen F G mean t ht' signal
  let L := (2+(x+2))^2
  let Y := (2+(x+2))^E
  let Z := (2+x)^(2*E+1)
  have budget : L+Y ≤ Z := R1Domain.budget x hx E hE
  have hL : 0 ≤ L := sq_nonneg _
  have Yle : Y ≤ Z := by linarith
  have hcover : exp (-L)*N ≤ P := hPlen.trans
    (mul_le_of_le_one_left (Nat.cast_nonneg P) (exp_le_one_iff.mpr (by linarith)))
  have hPbig : exp Y ≤ P := by
    have h := mul_le_mul_of_nonneg_left hN (exp_pos (-L)).le
    rw [← exp_add] at h
    exact ((exp_le_exp.mpr (by linarith : Y ≤ -L+Z)).trans h).trans hcover
  have upgrade (n : ℕ) (v : ℕ → ℝ) (u v' b' : ℝ) (d' : ℕ) (hu : u ≤ v')
      (good : result n v u b' d') : result n v v' b' d' := by
    obtain ⟨d,M,start,step,g',hG,hd,hs,hIn,hLen,hScore⟩ := good
    refine ⟨d,M,start,step,g',?_,hd,hs,hIn,?_,?_⟩
    · simpa only [Nat.zero_add] using move k hk d (u-d) (v'-d) g' (sub_le_sub_right hu _) hG 0
    · exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hu)) (Nat.cast_nonneg n)).trans hLen
    · exact (exp_le_exp.mpr (neg_le_neg hu)).trans hScore
  let B := fun i : ℕ => f (m*P+i)
  let K := fun i : ℕ => g (m*P+i)
  have hins (i : ℕ) (hi : i<P) : m*P+i<N := by rw [Nat.add_mul,Nat.one_mul] at hm; omega
  have hB : ok P B := by
    refine ⟨fun i hi => hf.1 _ (hins i hi),?_⟩
    rintro ⟨u,v,hv,h⟩
    apply hf.2
    refine ⟨m*P+u,v,hv,fun j hj => ?_⟩
    rw [Nat.add_assoc]
    exact ⟨hins _ (h j hj).1,(h j hj).2⟩
  have hK : patch r ((x+2)-r) K := move k hk r (x-r) ((x+2)-r) g (by linarith) hg (m*P)
  have small : exp (-(x+2)) ≤ exp (-x)/4 := by
    rw [show -(x+2) = -x-2 by ring,exp_sub]
    have he : (4:ℝ) ≤ exp 2 := by
      rw [show (2:ℝ)=1+1 by norm_num,exp_add]
      nlinarith [Real.add_one_le_exp (1:ℝ),sq_nonneg (exp 1-2)]
    exact div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) he
  have hsmall : exp (-(x+2)) ≤ a := (exp_le_exp.mpr (by linarith : -(x+2) ≤ -x)).trans ha
  have pair := signal a (Finset.mem_insert_self _ _)
  obtain ⟨d,J,u,v,H,hH,hd,hv,hIn,hLen,hScore⟩ :=
    handle (x+2) a b D (by linarith) hsmall hab hb
      (fun n z hn hsize hz mean' => upgrade n z x (x+2) b D (by linarith)
        (absolute n z hn ((exp_le_exp.mpr (by linarith : x ≤ x+2)).trans hsize) hz mean'))
      P B hP hPbig hB mean r K hr hK (small.trans pair.1) t ht' (small.trans pair.2)
  refine ⟨d,J,m*P+u,v,H,?_,hd,hv,?_,?_,?_⟩
  · simpa only [Nat.zero_add] using move k hk d (Y-d) (Z-d) H (sub_le_sub_right Yle _) hH 0
  · intro i hi; rw [Nat.add_assoc]; exact hins _ (hIn i hi)
  · have rate : exp (-Z) ≤ exp (-Y) * exp (-L) := by
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    exact (mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg N)).trans
      (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hcover (exp_pos _).le).trans hLen)
  · apply ((exp_le_exp.mpr (neg_le_neg Yle)).trans hScore).trans_eq
    apply Finset.expect_congr rfl
    intro i hi
    simp only [B,Nat.add_assoc]

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
