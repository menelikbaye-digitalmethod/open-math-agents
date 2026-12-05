import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Dense and low-mean cases for a scored positive-rank interval patch. The prime-block argument and underlying progression mathematics are due to OpenAI. Thomas Fredrickson with Codex supplied the port and registry specialization. -/
open Real MvPolynomial Set
open scoped NNReal BigOperators


open MeasureTheory Set
open scoped BigOperators

/-- A single positive superlevel of a finite patch captures its entire signed score. -/
theorem R1Level.exists_superlevel {I : Type*} [Fintype I]
    (w g : I → ℝ) (hg : ∀ i, g i ∈ Icc (0:ℝ) 1) :
    ∃ t ∈ Ioc (0:ℝ) 1, (𝔼 i, w i * g i) ≤
      𝔼 i, if t ≤ g i then w i else 0 := by
  classical
  let cut (t : ℝ) := Finset.univ.filter (fun i : I => t ≤ g i)
  let family : Finset (Finset I) := Finset.univ.filter (fun A => ∃ t ∈ Ioc (0:ℝ) 1, cut t = A)
  have hc (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : cut t ∈ family :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,ht,rfl⟩
  obtain ⟨A,hA,top⟩ := family.exists_max_image (fun B => ∑ i ∈ B, w i)
    ⟨cut 1,hc 1 ⟨zero_lt_one,le_rfl⟩⟩
  obtain ⟨t,ht,eq⟩ := (Finset.mem_filter.mp hA).2
  let term (i : I) := (Ioc 0 (g i)).indicator (fun _ : ℝ => w i)
  have integrable (i : I) : IntegrableOn (term i) (Ioc (0:ℝ) 1) :=
    (integrableOn_const measure_Ioc_lt_top.ne).indicator measurableSet_Ioc
  have integ (i : I) : (∫ u in Ioc (0:ℝ) 1, term i u) = w i * g i := by
    have hs : Ioc (0:ℝ) (g i) ⊆ Ioc 0 1 := fun _ h => ⟨h.1,h.2.trans (hg i).2⟩
    rw [show term i = _ from rfl, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr hs,setIntegral_const, Real.volume_real_Ioc_of_le (hg i).1]
    simp [mul_comm]
  have bounded (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) :
      (∑ i, term i u) ≤ ∑ i ∈ A, w i := by
    have h := top (cut u) (hc u hu)
    simpa [cut,Finset.sum_filter,term,Set.indicator,Set.mem_Ioc,hu.1] using h
  have mono := setIntegral_mono_on (μ:=volume)
    (integrable_finsetSum Finset.univ (fun i _ => integrable i))
    (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc bounded
  rw [integral_finsetSum Finset.univ (fun i _ => integrable i),setIntegral_const,
    Real.volume_real_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)] at mono
  simp only [integ,sub_zero,one_smul] at mono
  refine ⟨t,ht,?_⟩
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa only [← eq,cut,Finset.sum_filter] using mono


open Real Set
open scoped BigOperators
namespace R1Level

theorem prime_signal {N : ℕ} (f g : ℕ → ℝ) {x a : ℝ}
    (hx : 2 ≤ x) (ha : 0 ≤ a) (hN : exp ((2+(x+2))^2) ≤ (N:ℝ))
    (hf : ∀ i < N, f i ∈ Icc (0:ℝ) 1) (hg : ∀ i < N, g i ∈ Icc (0:ℝ) 1)
    (absolute : exp (-x) ≤ 𝔼 i : Fin N, (f i.val-a)*g i.val)
    (centered : exp (-x)/2 ≤ 𝔼 i : Fin N, (f i.val-(𝔼 j : Fin N, f j.val))*g i.val) :
    let μ := 𝔼 j : Fin N, f j.val
    ∃ P m : ℕ, Nat.Prime P ∧ exp (x+2) ≤ P ∧ (m+1)*P ≤ N ∧
      exp (-((2+(x+2))^2))*N ≤ exp (-(x+2))*P ∧
      ∃ t ∈ Ioc (0:ℝ) 1, ∀ b ∈ ({a,μ} : Finset ℝ),
        exp (-x)/4 ≤ (𝔼 i : Fin P, (f (m*P+i.val)-b)*g (m*P+i.val)) ∧
        exp (-x)/4 ≤ (𝔼 i : Fin P, if t ≤ g (m*P+i.val) then f (m*P+i.val)-b else 0) := by
  classical
  intro μ
  let B := max a μ
  let W := fun i => (f i-B)*g i
  have σ : exp (-x)/2 ≤ 𝔼 i : Fin N, W i.val := by
    rcases le_total a μ with h | h
    · simpa only [W,B,max_eq_right h] using centered
    · simpa only [W,B,max_eq_left h] using ((half_le_self (exp_pos _).le).trans absolute)
  have bound (i : ℕ) (hi : i < N) : W i ≤ 1 := by
    have hB : 0 ≤ B := ha.trans (le_max_left _ _)
    have h := mul_le_mul_of_nonneg_right (by linarith [(hf i hi).2] : f i-B ≤ 1) (hg i hi).1
    simpa only [one_mul] using h.trans ((one_mul (g i)).le.trans (hg i hi).2)
  have small : exp (-(x+2)) ≤ exp (-x)/4 := by
    rw [show -(x+2) = -x-2 by ring,exp_sub]
    have he : (4:ℝ) ≤ exp 2 := by
      rw [show (2:ℝ)=1+1 by norm_num,exp_add]
      nlinarith [Real.add_one_le_exp (1:ℝ),sq_nonneg (exp 1-2)]
    exact div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) he
  obtain ⟨P,m,hP,hsize,hinside,hlen,hmean⟩ := R1Mean.prime_block (x+2) (exp (-x)/4) N W
    (by linarith) (by positivity) hN bound (by linarith)
  have valid (i : Fin P) : m*P+i.val<N := by
    rw [Nat.add_mul,Nat.one_mul] at hinside
    omega
  obtain ⟨t,ht,level⟩ := exists_superlevel
    (fun i : Fin P => f (m*P+i.val)-B) (fun i : Fin P => g (m*P+i.val))
    (fun i => hg _ (valid i))
  refine ⟨P,m,hP,hsize,hinside,hlen,t,ht,?_⟩
  intro b hb
  have hB : b ≤ B := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  constructor
  · exact hmean.trans (Finset.expect_le_expect fun i _ =>
      mul_le_mul_of_nonneg_right (sub_le_sub_left hB _) (hg _ (valid i)).1)
  · apply (hmean.trans level).trans (Finset.expect_le_expect ?_)
    intro i _
    by_cases h : t ≤ g (m*P+i.val)
    · simpa only [h,if_true] using sub_le_sub_left hB (f (m*P+i.val))
    · simp [h]
end R1Level

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N f g x a hx ha hN hf hg sc co
  exact R1Level.prime_signal f g hx ha hN hf hg sc co
