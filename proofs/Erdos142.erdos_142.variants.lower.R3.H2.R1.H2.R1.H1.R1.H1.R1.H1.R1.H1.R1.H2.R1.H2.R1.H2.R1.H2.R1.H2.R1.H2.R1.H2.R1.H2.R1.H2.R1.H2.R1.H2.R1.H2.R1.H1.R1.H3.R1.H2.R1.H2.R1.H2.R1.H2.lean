import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib
-- Own proof (port-s34): a localised bracket-quadratic phase of rank m is, up to four shifts of the phase, a scalar
-- chart with m slots of weight one and one slot of weight two. The cosine bump and the four-shift identity follow
-- our own s33 library (b0, char_patch).

namespace OMA.S36
open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

/-- the top bump: positive part of a cosine, cut at a quarter (b0 of s33/own/common.lean in one variable) -/
noncomputable def bc (t : ℝ) : ℝ := Real.cos (2 * π * max (-(1/4)) (min (1/4) t))

lemma bc_mem (t : ℝ) : bc t ∈ Icc (0:ℝ) 1 := by
  refine ⟨?_, Real.cos_le_one _⟩
  apply Real.cos_nonneg_of_mem_Icc
  have h1 : -(1/4:ℝ) ≤ max (-(1/4)) (min (1/4) t) := le_max_left _ _
  have h2 : max (-(1/4)) (min (1/4) t) ≤ 1/4 := max_le (by norm_num) (min_le_left _ _)
  constructor <;> nlinarith [Real.pi_pos]

lemma bc_supp (t : ℝ) (h : bc t ≠ 0) : |t| ≤ 1/4 := by
  by_contra hc
  apply h
  rw [not_le, lt_abs] at hc
  unfold bc
  rcases hc with hc | hc
  · rw [min_eq_left hc.le, max_eq_right (by norm_num)]
    rw [show 2 * π * (1/4) = π / 2 by ring]
    exact Real.cos_pi_div_two
  · have hc' : t < -(1/4) := by linarith
    rw [min_eq_right (by linarith), max_eq_left hc'.le]
    rw [show 2 * π * -(1/4) = -(π / 2) by ring, Real.cos_neg]
    exact Real.cos_pi_div_two

lemma bc_in (t : ℝ) (h : |t| ≤ 1/4) : bc t = Real.cos (2 * π * t) := by
  unfold bc
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

lemma bc_lip (s t : ℝ) : |bc s - bc t| ≤ 7 * |s - t| := by
  unfold bc
  have h3 := Real.abs_cos_sub_cos_le (2 * π * max (-(1/4)) (min (1/4) s))
    (2 * π * max (-(1/4)) (min (1/4) t))
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)] at h3
  have h4 : (2:ℝ) * π ≤ 7 := by nlinarith [Real.pi_lt_d2]
  have h5 : |max (-(1/4:ℝ)) (min (1/4) s) - max (-(1/4)) (min (1/4) t)| ≤ |s - t| := by
    have hm := abs_min_sub_min_le_max (1/4:ℝ) s (1/4) t
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at hm
    rw [max_comm (-(1/4:ℝ)), max_comm (-(1/4:ℝ))]
    exact (abs_max_sub_max_le_abs _ _ _).trans hm
  have h6 : (0:ℝ) ≤ |s - t| := abs_nonneg _
  calc _ ≤ _ := h3
    _ ≤ 2 * π * |s - t| := by gcongr
    _ ≤ 7 * |s - t| := by gcongr

lemma int_eq_round (z : ℤ) (t : ℝ) (h : |(z : ℝ) - t| ≤ 1/4) : z = round t := by
  have h2 := abs_sub_round t
  have h3 : |((z - round t : ℤ) : ℝ)| < 1 := by
    push_cast
    calc |(z : ℝ) - round t| = |((z : ℝ) - t) + (t - round t)| := by ring_nf
      _ ≤ |(z : ℝ) - t| + |t - round t| := abs_add_le _ _
      _ < 1 := by linarith
  have h4 : |z - round t| < 1 := by exact_mod_cast h3
  have h5 := Int.abs_lt_one_iff.mp h4
  omega

lemma bc_round (t : ℝ) : bc ((round t : ℝ) - t) = max (Real.cos (2 * π * t)) 0 := by
  have hs := abs_sub_round t
  have hcos : Real.cos (2 * π * ((round t : ℝ) - t)) = Real.cos (2 * π * t) := by
    rw [show 2 * π * ((round t : ℝ) - t) = (round t : ℝ) * (2 * π) - 2 * π * t by ring,
      Real.cos_int_mul_two_pi_sub]
  by_cases h : |(round t : ℝ) - t| ≤ 1/4
  · rw [bc_in _ h, hcos, max_eq_left]
    rw [← hcos]
    apply Real.cos_nonneg_of_mem_Icc
    rw [abs_le] at h
    constructor <;> nlinarith [Real.pi_pos]
  · have hz : bc ((round t : ℝ) - t) = 0 := by
      by_contra hne
      exact h (bc_supp _ hne)
    rw [hz, max_eq_right]
    rw [← hcos, ← Real.cos_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
    rw [abs_sub_comm] at hs
    apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> nlinarith [Real.pi_pos]

/-- the tent window -/
noncomputable def tent (v : ℝ) : ℝ := max 0 (1 - 8 * |v|)

lemma tent_mem (v : ℝ) : tent v ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (by have := abs_nonneg v; linarith)⟩

lemma tent_supp (v : ℝ) (h : tent v ≠ 0) : |v| ≤ 1/4 := by
  by_contra hc
  apply h
  rw [not_le] at hc
  unfold tent
  exact max_eq_left (by linarith)

lemma tent_lip (s t : ℝ) : |tent s - tent t| ≤ 8 * |s - t| := by
  unfold tent
  have h1 := abs_max_sub_max_le_abs (1 - 8 * |s|) (1 - 8 * |t|) 0
  rw [max_comm 0, max_comm 0]
  refine h1.trans ?_
  have h2 := abs_abs_sub_abs_le s t
  rw [show 1 - 8 * |s| - (1 - 8 * |t|) = -(8 * (|s| - |t|)) by ring, abs_neg, abs_mul]
  norm_num
  exact h2

lemma prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (hb : ∀ i, b i ∈ Icc (0:ℝ) 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hA : ∏ j ∈ s, a j ∈ Icc (0:ℝ) 1 :=
      ⟨Finset.prod_nonneg fun j _ => (ha j).1, Finset.prod_le_one (fun j _ => (ha j).1) fun j _ => (ha j).2⟩
    have e : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |a i - b i| * |∏ j ∈ s, a j| ≤ |a i - b i| := by
      rw [abs_of_nonneg hA.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hA.2
    have h2 : |b i| * |∏ j ∈ s, a j - ∏ j ∈ s, b j| ≤ |∏ j ∈ s, a j - ∏ j ∈ s, b j| := by
      rw [abs_of_nonneg (hb i).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hb i).2
    linarith

/-- phase to four bumps (the device of char_patch, for an arbitrary real weight and phase) -/
lemma phase_patch {ι : Type*} [Fintype ι] (f : ι → ℂ) (W θ : ι → ℝ) :
    ∃ s : ℝ, ‖𝔼 x, f x * star (((W x : ℝ) : ℂ) * Complex.exp ((2 * π * θ x : ℝ) * Complex.I))‖ ≤
      4 * ‖𝔼 x, f x * star (((W x * max (Real.cos (2 * π * (θ x + s))) 0 : ℝ) : ℂ))‖ := by
  by_contra hcon
  push Not at hcon
  have h0 := hcon 0
  have h1 := hcon (1/2)
  have h2 := hcon (-(1/4))
  have h3 := hcon (1/4)
  have key : 𝔼 x, f x * star (((W x : ℝ) : ℂ) * Complex.exp ((2 * π * θ x : ℝ) * Complex.I)) =
      (𝔼 x, f x * star (((W x * max (Real.cos (2 * π * (θ x + 0))) 0 : ℝ) : ℂ)))
      - (𝔼 x, f x * star (((W x * max (Real.cos (2 * π * (θ x + 1/2))) 0 : ℝ) : ℂ)))
      - Complex.I * ((𝔼 x, f x * star (((W x * max (Real.cos (2 * π * (θ x + -(1/4)))) 0 : ℝ) : ℂ)))
      - (𝔼 x, f x * star (((W x * max (Real.cos (2 * π * (θ x + 1/4))) 0 : ℝ) : ℂ)))) := by
    rw [← Finset.expect_sub_distrib, ← Finset.expect_sub_distrib, Finset.mul_expect,
      ← Finset.expect_sub_distrib]
    apply Finset.expect_congr rfl
    intro x _
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have e0 : Real.cos (2 * π * (θ x + 0)) = Real.cos (2 * π * θ x) := by rw [add_zero]
    have e1 : Real.cos (2 * π * (θ x + 1/2)) = - Real.cos (2 * π * θ x) := by
      rw [show 2 * π * (θ x + 1/2) = 2 * π * θ x + π by ring]; exact Real.cos_add_pi _
    have e2 : Real.cos (2 * π * (θ x + -(1/4))) = Real.sin (2 * π * θ x) := by
      rw [show 2 * π * (θ x + -(1/4)) = 2 * π * θ x - π / 2 by ring, Real.cos_sub_pi_div_two]
    have e3 : Real.cos (2 * π * (θ x + 1/4)) = - Real.sin (2 * π * θ x) := by
      rw [show 2 * π * (θ x + 1/4) = 2 * π * θ x + π / 2 by ring]; exact Real.cos_add_pi_div_two _
    rw [e0, e1, e2, e3]
    have m1 := max_zero_sub_eq_self (Real.cos (2 * π * θ x))
    have m2 := max_zero_sub_eq_self (Real.sin (2 * π * θ x))
    have m1' : ((Real.cos (2 * π * θ x) : ℝ) : ℂ) = ((max (Real.cos (2 * π * θ x)) 0 : ℝ) : ℂ) -
        ((max (-Real.cos (2 * π * θ x)) 0 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub, m1]
    have m2' : ((Real.sin (2 * π * θ x) : ℝ) : ℂ) = ((max (Real.sin (2 * π * θ x)) 0 : ℝ) : ℂ) -
        ((max (-Real.sin (2 * π * θ x)) 0 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub, m2]
    rw [m1', m2']
    push_cast
    ring
  rw [key] at h0 h1 h2 h3
  generalize (𝔼 x, f x * star (((W x * max (Real.cos (2 * π * (θ x + 0))) 0 : ℝ) : ℂ))) = E0 at h0 h1 h2 h3
  generalize (𝔼 x, f x * star (((W x * max (Real.cos (2 * π * (θ x + 1/2))) 0 : ℝ) : ℂ))) = E1 at h0 h1 h2 h3
  generalize (𝔼 x, f x * star (((W x * max (Real.cos (2 * π * (θ x + -(1/4)))) 0 : ℝ) : ℂ))) = E2 at h0 h1 h2 h3
  generalize (𝔼 x, f x * star (((W x * max (Real.cos (2 * π * (θ x + 1/4))) 0 : ℝ) : ℂ))) = E3 at h0 h1 h2 h3
  have a1 := norm_sub_le (E0 - E1) (Complex.I * (E2 - E3))
  have a2 := norm_sub_le E0 E1
  have a3 : ‖Complex.I * (E2 - E3)‖ = ‖E2 - E3‖ := by rw [norm_mul, Complex.norm_I, one_mul]
  have a4 := norm_sub_le E2 E3
  linarith

end OMA.S36

namespace OMA.S36
open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

noncomputable def bump (m : ℕ) (v : Fin (m + 1) → ℝ) : ℝ :=
  (∏ i : Fin m, tent (v i.castSucc)) * bc (v (Fin.last m))

lemma bump_mem (m : ℕ) (v : Fin (m + 1) → ℝ) : bump m v ∈ Icc (0:ℝ) 1 := by
  have hA : ∏ i : Fin m, tent (v i.castSucc) ∈ Icc (0:ℝ) 1 :=
    ⟨Finset.prod_nonneg fun j _ => (tent_mem _).1,
      Finset.prod_le_one (fun j _ => (tent_mem _).1) fun j _ => (tent_mem _).2⟩
  have hB := bc_mem (v (Fin.last m))
  exact ⟨mul_nonneg hA.1 hB.1, mul_le_one₀ hA.2 hB.1 hB.2⟩

lemma bump_supp (m : ℕ) (v : Fin (m + 1) → ℝ) (h : bump m v ≠ 0) : ∀ i, |v i| ≤ 1/4 := by
  unfold bump at h
  have h1 := left_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul h
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact bc_supp _ h2
  · exact tent_supp _ (Finset.prod_ne_zero_iff.mp h1 j (Finset.mem_univ j))

lemma bump_lip (m : ℕ) : LipschitzWith ((8 * m + 7 : ℕ) : ℝ≥0) (bump m) := by
  apply LipschitzWith.of_dist_le_mul
  intro v v'
  rw [Real.dist_eq]
  unfold bump
  have hA : ∏ i : Fin m, tent (v i.castSucc) ∈ Icc (0:ℝ) 1 :=
    ⟨Finset.prod_nonneg fun j _ => (tent_mem _).1,
      Finset.prod_le_one (fun j _ => (tent_mem _).1) fun j _ => (tent_mem _).2⟩
  have hB := bc_mem (v' (Fin.last m))
  have hd : ∀ i, |v i - v' i| ≤ dist v v' := fun i => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist v v' i
  have h1 := prod_sub_prod_le Finset.univ (fun i : Fin m => tent (v i.castSucc))
    (fun i : Fin m => tent (v' i.castSucc)) (fun _ => tent_mem _) (fun _ => tent_mem _)
  have h2 : ∑ i : Fin m, |tent (v i.castSucc) - tent (v' i.castSucc)| ≤ ∑ _i : Fin m, 8 * dist v v' :=
    Finset.sum_le_sum fun i _ => (tent_lip _ _).trans (by have := hd i.castSucc; linarith)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 := (bc_lip (v (Fin.last m)) (v' (Fin.last m))).trans
    (by have := hd (Fin.last m); linarith : 7 * |v (Fin.last m) - v' (Fin.last m)| ≤ 7 * dist v v')
  have e : (∏ i : Fin m, tent (v i.castSucc)) * bc (v (Fin.last m)) -
      (∏ i : Fin m, tent (v' i.castSucc)) * bc (v' (Fin.last m)) =
      (∏ i : Fin m, tent (v i.castSucc)) * (bc (v (Fin.last m)) - bc (v' (Fin.last m))) +
      (∏ i : Fin m, tent (v i.castSucc) - ∏ i : Fin m, tent (v' i.castSucc)) * bc (v' (Fin.last m)) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hA.1, abs_of_nonneg hB.1]
  have h4 : (∏ i : Fin m, tent (v i.castSucc)) * |bc (v (Fin.last m)) - bc (v' (Fin.last m))| ≤
      |bc (v (Fin.last m)) - bc (v' (Fin.last m))| := mul_le_of_le_one_left (abs_nonneg _) hA.2
  have h5 : |∏ i : Fin m, tent (v i.castSucc) - ∏ i : Fin m, tent (v' i.castSucc)| * bc (v' (Fin.last m)) ≤
      |∏ i : Fin m, tent (v i.castSucc) - ∏ i : Fin m, tent (v' i.castSucc)| :=
    mul_le_of_le_one_right (abs_nonneg _) hB.2
  push_cast
  linarith

lemma mem_C {σ : Type*} (ω : σ → ℕ) (c : ℝ) (k : ℕ) :
    (C c : MvPolynomial σ ℝ) ∈ restrictSupport ℝ {mon | Finsupp.weight ω mon ≤ k} := by
  rw [MvPolynomial.mem_restrictSupport_iff]
  intro mon hm
  have hm' : mon ∈ (C c : MvPolynomial σ ℝ).support := hm
  have h0 := MvPolynomial.support_monomial_subset hm'
  rw [Finset.mem_singleton] at h0
  subst h0
  simp

lemma mem_CX {σ : Type*} (ω : σ → ℕ) (c : ℝ) (p : σ) (k : ℕ) (h : ω p ≤ k) :
    (C c * X p : MvPolynomial σ ℝ) ∈ restrictSupport ℝ {mon | Finsupp.weight ω mon ≤ k} := by
  rw [C_mul_X_eq_monomial, MvPolynomial.mem_restrictSupport_iff]
  intro mon hm
  have hm' : mon ∈ (monomial (Finsupp.single p 1) c : MvPolynomial σ ℝ).support := hm
  have h0 := MvPolynomial.support_monomial_subset hm'
  rw [Finset.mem_singleton] at h0
  subst h0
  simpa [Finsupp.weight_single] using h

lemma mem_CXX {σ : Type*} (ω : σ → ℕ) (c : ℝ) (p q : σ) (k : ℕ) (h : ω p + ω q ≤ k) :
    (C c * X p * X q : MvPolynomial σ ℝ) ∈ restrictSupport ℝ {mon | Finsupp.weight ω mon ≤ k} := by
  have e : (C c * X p * X q : MvPolynomial σ ℝ) =
      monomial (Finsupp.single p 1 + Finsupp.single q 1) c := by
    rw [C_mul_X_eq_monomial, X, monomial_mul, mul_one]
  rw [e, MvPolynomial.mem_restrictSupport_iff]
  intro mon hm
  have hm' : mon ∈ (monomial (Finsupp.single p 1 + Finsupp.single q 1) c : MvPolynomial σ ℝ).support := hm
  have h0 := MvPolynomial.support_monomial_subset hm'
  rw [Finset.mem_singleton] at h0
  subst h0
  simpa [Finsupp.weight_single] using h

noncomputable def Ptop (m : ℕ) (μ ν : Fin m → ℝ) (κ : Fin m → Fin m → ℝ) (α β s : ℝ) :
    MvPolynomial (Unit ⊕ Fin m) ℝ :=
  C α * X (Sum.inl ()) * X (Sum.inl ()) + C β * X (Sum.inl ()) +
    ∑ j, (C (μ j) * X (Sum.inl ()) * X (Sum.inr j) + C (ν j) * X (Sum.inr j)) +
    ∑ j, ∑ k, C (κ j k) * X (Sum.inr j) * X (Sum.inr k) + C s

lemma aeval_Ptop (m : ℕ) (μ ν : Fin m → ℝ) (κ : Fin m → Fin m → ℝ) (α β s x : ℝ) (zz : Fin m → ℝ) :
    aeval (Sum.elim (fun _ : Unit => x) zz) (Ptop m μ ν κ α β s) =
      α * x ^ 2 + β * x + ∑ j, (μ j * x + ν j) * zz j + ∑ j, ∑ k, κ j k * zz j * zz k + s := by
  simp only [Ptop, map_add, map_mul, map_sum, aeval_C, aeval_X, Sum.elim_inl, Sum.elim_inr]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  congr 1
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

noncomputable def Pfam (m : ℕ) (τ γ μ ν : Fin m → ℝ) (κ : Fin m → Fin m → ℝ) (α β s : ℝ) :
    (i : Fin (m + 1)) → MvPolynomial (Unit ⊕ Fin i) ℝ :=
  Fin.lastCases (motive := fun i => MvPolynomial (Unit ⊕ Fin i) ℝ) (Ptop m μ ν κ α β s)
    (fun j => C (τ j) * X (Sum.inl ()) - C (γ j))

def wt (m : ℕ) (i : Fin (m + 1)) : ℕ := if i.val < m then 1 else 2

end OMA.S36

namespace OMA.S36
open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

lemma wt_cast (m : ℕ) (k : Fin (m + 1)) (h : k.val < m) : wt m k = 1 := by
  unfold wt; rw [if_pos h]

lemma wt_last (m : ℕ) : wt m (Fin.last m) = 2 := by
  unfold wt; rw [if_neg (by simp)]

lemma chart_ok (n : ℕ+) (m : ℕ) (τ γ μ ν : Fin m → ℝ) (κ : Fin m → Fin m → ℝ) (α β s y : ℝ)
    (hm : (m:ℝ) ≤ y) :
    ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
    (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 2) ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
    (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧ d+log (2+L) ≤ 9*y+9 ∧
    ∀ u : ZMod n, ((((∏ i, max 0 (1-8*|τ i*u.val-γ i-round (τ i*u.val-γ i)|)) *
      max (Real.cos (2 * π * ((α*u.val^2+β*u.val+∑ i, (μ i*u.val+ν i)*round (τ i*u.val-γ i)+∑ i, ∑ j, κ i j*round (τ i*u.val-γ i)*round (τ j*u.val-γ j)) + s))) 0 : ℝ)) : ℂ) =
      ((∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval (Sum.elim (fun _ => (u.val:ℝ)) (fun j => (z (j.castLE i.isLt.le):ℝ))) (P i))):ℝ) := by
  refine ⟨m + 1, wt m, Pfam m τ γ μ ν κ α β s, bump m, ((8 * m + 7 : ℕ) : ℝ≥0), ?_, ?_, ?_,
    bump_mem m, bump_supp m, bump_lip m, ?_, ?_⟩
  · intro i j hij
    unfold wt
    split_ifs with h1 h2 <;> first | exact le_rfl | (exfalso; have : i.val ≤ j.val := hij; omega) | norm_num
  · intro i
    unfold wt
    split_ifs <;> simp
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [wt_last]
      have hω : ∀ j : Fin m, (Sum.elim (1 : Unit → ℕ)
          (fun j : Fin (Fin.last m).val => wt m (j.castLE (Fin.last m).isLt.le))) (Sum.inr j) = 1 := by
        intro j
        exact wt_cast m _ j.isLt
      have hPf : Pfam m τ γ μ ν κ α β s (Fin.last m) = Ptop m μ ν κ α β s := by
        unfold Pfam; rw [Fin.lastCases_last]
      rw [hPf]
      unfold Ptop
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_
      · exact mem_CXX _ _ _ _ _ (by simp)
      · exact mem_CX _ _ _ _ (by simp)
      · refine Submodule.sum_mem _ fun j _ => Submodule.add_mem _ ?_ ?_
        · exact mem_CXX _ _ _ _ _ (by rw [hω j]; simp)
        · exact mem_CX _ _ _ _ (by rw [hω j]; norm_num)
      · refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ => ?_
        exact mem_CXX _ _ _ _ _ (by rw [hω j, hω k])
      · exact mem_C _ _ _
    · rw [wt_cast m _ (by simp)]
      have hPf : Pfam m τ γ μ ν κ α β s j.castSucc = C (τ j) * X (Sum.inl ()) - C (γ j) := by
        unfold Pfam; rw [Fin.lastCases_castSucc]
      rw [hPf]
      exact Submodule.sub_mem _ (mem_CX _ _ _ _ (by simp)) (mem_C _ _ _)
  · have h1 : Real.log (2 + (((8 * m + 7 : ℕ) : ℝ≥0) : ℝ)) ≤ 8 * m + 8 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 + (((8 * m + 7 : ℕ) : ℝ≥0) : ℝ) by positivity)
      push_cast at this ⊢
      linarith
    push_cast at h1 ⊢
    linarith
  · intro u
    congr 1
    set x : ℝ := (u.val : ℝ) with hx
    set T : ℝ := α * x ^ 2 + β * x + ∑ j, (μ j * x + ν j) * (round (τ j * x - γ j) : ℝ) +
      ∑ j, ∑ k, κ j k * (round (τ j * x - γ j) : ℝ) * (round (τ k * x - γ k) : ℝ) + s with hT
    have hb : ∀ z : Fin (m + 1) → ℤ,
        bump m (fun i => (z i : ℝ) - aeval (Sum.elim (fun _ => x)
          (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (Pfam m τ γ μ ν κ α β s i)) =
        (∏ j : Fin m, tent ((z j.castSucc : ℝ) - (τ j * x - γ j))) *
          bc ((z (Fin.last m) : ℝ) - (α * x ^ 2 + β * x + ∑ j, (μ j * x + ν j) * (z j.castSucc : ℝ) +
            ∑ j, ∑ k, κ j k * (z j.castSucc : ℝ) * (z k.castSucc : ℝ) + s)) := by
      intro z
      unfold bump
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        congr 1
        have hPf : Pfam m τ γ μ ν κ α β s j.castSucc = C (τ j) * X (Sum.inl ()) - C (γ j) := by
          unfold Pfam; rw [Fin.lastCases_castSucc]
        dsimp only
        rw [hPf]
        simp
      · congr 1
        have hPf : Pfam m τ γ μ ν κ α β s (Fin.last m) = Ptop m μ ν κ α β s := by
          unfold Pfam; rw [Fin.lastCases_last]
        dsimp only
        rw [hPf]
        congr 1
        exact aeval_Ptop m μ ν κ α β s x (fun j : Fin m => (z j.castSucc : ℝ))
    let zs : Fin (m + 1) → ℤ := Fin.lastCases (round T) (fun j => round (τ j * x - γ j))
    have hzs1 : ∀ j : Fin m, zs j.castSucc = round (τ j * x - γ j) := fun j => by
      simp only [zs, Fin.lastCases_castSucc]
    have hzs2 : zs (Fin.last m) = round T := by simp only [zs, Fin.lastCases_last]
    rw [tsum_eq_single zs]
    · rw [hb zs, hzs2]
      simp only [hzs1]
      rw [← hT, bc_round T]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      unfold tent
      rw [abs_sub_comm]
    · intro z hz
      by_contra hne
      rw [hb z] at hne
      have h1 := left_ne_zero_of_mul hne
      have h2 := right_ne_zero_of_mul hne
      have hz1 : ∀ j : Fin m, z j.castSucc = round (τ j * x - γ j) := fun j =>
        int_eq_round _ _ (tent_supp _ (Finset.prod_ne_zero_iff.mp h1 j (Finset.mem_univ j)))
      simp only [hz1] at h2
      rw [← hT] at h2
      have hz2 : z (Fin.last m) = round T := int_eq_round _ _ (bc_supp _ h2)
      apply hz
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hz2, hzs2]
      · rw [hz1, hzs1]

end OMA.S36

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n y f m τ γ μ ν κ α β hm hΨ
  obtain ⟨s, hs⟩ := OMA.S36.phase_patch f
    (fun x : ZMod n => ∏ i, max 0 (1-8*|τ i*x.val-γ i-round (τ i*x.val-γ i)|))
    (fun x : ZMod n => α*x.val^2+β*x.val+∑ i, (μ i*x.val+ν i)*round (τ i*x.val-γ i)+∑ i, ∑ j, κ i j*round (τ i*x.val-γ i)*round (τ j*x.val-γ j))
  have h1 := le_trans hΨ hs
  have hy : (0:ℝ) ≤ y := le_trans (Nat.cast_nonneg m) hm
  have h4 : 4 * Real.exp (-(9*y+9)) ≤ Real.exp (-y) := by
    have e : Real.exp (-y) = Real.exp (8*y+9) * Real.exp (-(9*y+9)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    have h5 : (4:ℝ) ≤ Real.exp (8*y+9) := by
      have := Real.add_one_le_exp (8*y+9)
      linarith
    exact mul_le_mul_of_nonneg_right h5 (Real.exp_nonneg _)
  refine ⟨_, OMA.S36.chart_ok n m τ γ μ ν κ α β s y hm, ?_⟩
  linarith
