import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib
-- First difference of the Gowers cube average and a popularity argument. Own proof; the statement is the entry step
-- of exists_mixed_primitive_correlation_large_modulus in openai/math (Apache-2.0),
-- lean/OAI/Combinatorics/Progressions/Estimates/AxisCompression.lean; no code was copied.
namespace OMA.S21Diff
open Real
open scoped BigOperators

variable {G : Type} [AddCommGroup G]

/-- The Gowers cube average in the form used by the reductions. -/
noncomputable def cubeMass [Fintype G] (D : ℕ) (f : G → ℂ) : ℂ :=
  𝔼 h : Fin D → G, 𝔼 x, ∏ v : Fin D → Bool,
    (let z := f (x+∑ i, if v i then h i else 0)
     if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z)

theorem cube_term_norm [Fintype G] (D : ℕ) (f : G → ℂ) (h : Fin D → G) (x : G) (v : Fin D → Bool) :
    ‖(let z := f (x+∑ i, if v i then h i else 0)
      if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z)‖ =
    ‖f (x+∑ i, if v i then h i else 0)‖ := by
  dsimp only
  split_ifs
  · rfl
  · exact norm_star _

theorem norm_cubeMass_le_one [Fintype G] [Nonempty G] (D : ℕ) (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖cubeMass D f‖ ≤ 1 := by
  unfold cubeMass
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply Finset.expect_le Finset.univ_nonempty
  intro h _
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  rw [norm_prod]
  apply Finset.prod_le_one
  · intro v _
    exact norm_nonneg _
  · intro v _
    rw [cube_term_norm]
    exact hf _

theorem cube_pair (f : G → ℂ) (t y : G) (a : ℕ) :
    (if (1 + a) % 2 = 0 then f (y + t) else star (f (y + t))) *
      (if a % 2 = 0 then f y else star (f y)) =
    (if a % 2 = 0 then f y * star (f (y + t)) else star (f y * star (f (y + t)))) := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h
  · have h1 : (1 + a) % 2 ≠ 0 := by omega
    rw [if_neg h1, if_pos h, if_pos h]
    ring
  · have h1 : (1 + a) % 2 = 0 := by omega
    have h0 : a % 2 ≠ 0 := by omega
    rw [if_pos h1, if_neg h0, if_neg h0, star_mul', star_star]
    ring

theorem cubeMass_succ [Fintype G] (D : ℕ) (f : G → ℂ) :
    cubeMass (D + 1) f = 𝔼 t : G, cubeMass D (fun x => f x * star (f (x + t))) := by
  unfold cubeMass
  rw [Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (D + 1) => G)).symm
    (fun h : Fin (D + 1) → G => 𝔼 x, ∏ v : Fin (D + 1) → Bool,
      (let z := f (x+∑ i, if v i then h i else 0)
       if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z))
    (fun q : G × (Fin D → G) => 𝔼 x, ∏ v : Fin D → Bool,
      (let z := (fun x => f x * star (f (x + q.1))) (x+∑ i, if v i then q.2 i else 0)
       if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z))]
  · rw [← Finset.univ_product_univ, Finset.expect_product]
  · intro h
    apply Finset.expect_congr rfl
    intro x _
    rw [Fintype.prod_equiv (Fin.consEquiv (fun _ : Fin (D + 1) => Bool)).symm
      (fun v : Fin (D + 1) → Bool =>
        (let z := f (x+∑ i, if v i then h i else 0)
         if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z))
      (fun w : Bool × (Fin D → Bool) =>
        (if ((if w.1 then 1 else 0) + ∑ i, if w.2 i then 1 else 0 : ℕ)%2=0
          then f (x + ((if w.1 then h 0 else 0) + ∑ i : Fin D, if w.2 i then h i.succ else 0))
          else star (f (x + ((if w.1 then h 0 else 0) + ∑ i : Fin D, if w.2 i then h i.succ else 0)))))]
    · rw [Fintype.prod_prod_type, Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro v _
      rw [Fintype.prod_bool]
      simp only [if_true, Bool.false_eq_true, if_false, zero_add, Fin.consEquiv_symm_apply]
      have := cube_pair f (h 0) (x + ∑ i : Fin D, if v i then h i.succ else 0)
        (∑ i : Fin D, if v i then 1 else 0)
      simp only [add_assoc] at this ⊢
      rw [add_comm (h 0) (∑ i : Fin D, if v i then h i.succ else 0)]
      exact this
    · intro v
      simp only [Fin.consEquiv_symm_apply, Fin.sum_univ_succ]
      rfl

end OMA.S21Diff

namespace OMA.S21Diff
open Real
open scoped BigOperators

theorem many_derivatives {G : Type} [AddCommGroup G] [Fintype G] [Nonempty G] (D : ℕ) (f : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (hη : 0 ≤ η) (hmass : η ≤ (cubeMass (D + 1) f).re) :
    ∃ H : Finset G, η / 2 * (Fintype.card G : ℝ) ≤ (H.card : ℝ) ∧
      ∀ t ∈ H, η / 2 ≤ (cubeMass D (fun x => f x * star (f (x + t)))).re := by
  classical
  let r : G → ℝ := fun t => (cubeMass D (fun x => f x * star (f (x + t)))).re
  have hr1 : ∀ t, r t ≤ 1 := by
    intro t
    apply (Complex.re_le_norm _).trans
    apply norm_cubeMass_le_one
    intro x
    rw [norm_mul, norm_star]
    exact mul_le_one₀ (hf x) (norm_nonneg _) (hf _)
  have hsum : (Fintype.card G : ℝ) * (cubeMass (D + 1) f).re = ∑ t, r t := by
    rw [cubeMass_succ]
    have h := Finset.card_smul_expect (Finset.univ : Finset G)
      (fun t => cubeMass D (fun x => f x * star (f (x + t))))
    rw [Finset.card_univ, nsmul_eq_mul] at h
    have h2 := congrArg Complex.re h
    rw [Complex.re_sum] at h2
    rw [← h2]
    simp
  let H : Finset G := Finset.univ.filter (fun t => η / 2 ≤ r t)
  refine ⟨H, ?_, fun t ht => (Finset.mem_filter.mp ht).2⟩
  have hN : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset G) (fun t => η / 2 ≤ r t) r
  have h1 : ∑ t ∈ H, r t ≤ (H.card : ℝ) := by
    calc ∑ t ∈ H, r t ≤ ∑ _t ∈ H, (1 : ℝ) := Finset.sum_le_sum (fun t _ => hr1 t)
      _ = _ := by simp
  have h2 : ∑ t ∈ Finset.univ.filter (fun t => ¬ η / 2 ≤ r t), r t ≤ (Fintype.card G : ℝ) * (η / 2) := by
    calc ∑ t ∈ Finset.univ.filter (fun t => ¬ η / 2 ≤ r t), r t
        ≤ ∑ _t ∈ Finset.univ.filter (fun t => ¬ η / 2 ≤ r t), (η / 2) :=
          Finset.sum_le_sum (fun t ht => (not_le.mp (Finset.mem_filter.mp ht).2).le)
      _ = ((Finset.univ.filter (fun t => ¬ η / 2 ≤ r t)).card : ℝ) * (η / 2) := by simp
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact_mod_cast Finset.card_le_univ _
  have h3 : (Fintype.card G : ℝ) * η ≤ ∑ t, r t := by
    rw [← hsum]
    exact mul_le_mul_of_nonneg_left hmass hN.le
  have h4 : ∑ t, r t ≤ (H.card : ℝ) + (Fintype.card G : ℝ) * (η / 2) := by
    rw [← hsplit]
    exact add_le_add h1 h2
  linarith

end OMA.S21Diff


open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1
  intro A M U V Q d hV
  obtain ⟨k0, hk0, h0⟩ := hV
  refine ⟨2*k0+2^(d+4), le_add_right (by omega), ?_⟩
  intro n p hp f hunit mass
  have hk0r : (2 : ℝ) ≤ k0 := by exact_mod_cast hk0
  let E : ℕ := 2^(d+4)
  have hE1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  let k : ℝ := ((2*k0+2^(d+4) : ℕ) : ℝ)
  have hk : k = 2*k0+E := by dsimp [k, E]; push_cast; ring
  let η : ℝ := exp (-p)^(2^(d+4):ℕ)
  have hη0 : 0 < η := pow_pos (exp_pos _) _
  have hηe : η = exp (-((E:ℝ)*p)) := by
    dsimp [η, E]
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  have hhalf : exp (-1 : ℝ) ≤ 1/2 := by
    rw [exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [add_one_le_exp (1 : ℝ)]
  have hbase : 1 ≤ p + k := by rw [hk]; linarith
  have hy1 : (E:ℝ)*p + 1 ≤ (p+k)^(2*k0+2^(d+4)) := by
    calc (E:ℝ)*p + 1 ≤ (p+k)^2 := by rw [hk]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ p) (by linarith : (0:ℝ) ≤ (k0:ℝ))]
      _ ≤ _ := pow_le_pow_right₀ hbase (by generalize 2^(d+4) = e; omega)
  have hy0 : (2*p+1+k0)^k0 ≤ (p+k)^(2*k0+2^(d+4)) := by
    calc (2*p+1+k0)^k0 ≤ ((p+k)^2)^k0 := by
          apply pow_le_pow_left₀ (by linarith)
          rw [hk]
          nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ p) (by linarith : (0:ℝ) ≤ (k0:ℝ))]
      _ = (p+k)^(2*k0) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hbase (by generalize 2^(d+4) = e; omega)
  have hey : exp (-((p+k)^(2*k0+2^(d+4)))) ≤ η/2 := by
    calc exp (-((p+k)^(2*k0+2^(d+4)))) ≤ exp (-((E:ℝ)*p) + -1) := exp_le_exp.mpr (by linarith)
      _ = η * exp (-1) := by rw [exp_add, hηe]
      _ ≤ η/2 := by nlinarith
  have hmass' : η ≤ (OMA.S21Diff.cubeMass (d+3+1) f).re := mass
  obtain ⟨H, hH, hHr⟩ := OMA.S21Diff.many_derivatives (d+3) f hunit hη0.le hmass'
  rw [ZMod.card] at hH
  refine ⟨H, ?_, ?_⟩
  · calc exp (-((p+k)^(2*k0+2^(d+4))))*((n:ℕ):ℝ) ≤ η/2*((n:ℕ):ℝ) :=
          mul_le_mul_of_nonneg_right hey (Nat.cast_nonneg _)
      _ ≤ _ := hH
  · intro t ht
    have hr := hHr t ht
    have hb : ∀ x, ‖f x * star (f (x+t))‖ ≤ 1 := by
      intro x
      rw [norm_mul, norm_star]
      exact mul_le_one₀ (hunit x) (norm_nonneg _) (hunit _)
    have hm2 : exp (-(2*p+1))^(2^(d+2+1):ℕ) ≤
        (OMA.S21Diff.cubeMass (d+2+1) (fun x => f x * star (f (x+t)))).re := by
      refine le_trans ?_ hr
      rw [← exp_nat_mul]
      have h8 : ((2^(d+2+1) : ℕ) : ℝ) * (-(2*p+1)) = -((E:ℝ)*p) + -((2^(d+2+1) : ℕ) : ℝ) := by
        dsimp [E]
        push_cast
        ring
      rw [h8, exp_add, ← hηe]
      have h9 : exp (-((2^(d+2+1) : ℕ) : ℝ)) ≤ exp (-1) := by
        apply exp_le_exp.mpr
        have : (1 : ℝ) ≤ ((2^(d+2+1) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
        linarith
      nlinarith
    obtain ⟨g, ⟨dd,w,P,b,L,mono,weight,deg,unitv,sup,lip,cost,val⟩, score⟩ :=
      h0 n (2*p+1) (by linarith) (fun x => f x * star (f (x+t))) hb (fun hF => hF.elim) hm2
    exact ⟨g, ⟨dd,w,P,b,L,mono,weight,deg,unitv,sup,lip,cost.trans hy0,val⟩,
      (exp_le_exp.mpr (neg_le_neg hy0)).trans score⟩

