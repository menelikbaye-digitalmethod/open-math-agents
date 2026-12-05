import OMAStatements.S_oeis_a236183
import Mathlib

namespace OMA.A236183Proof

open Finset

variable {p : ℕ} [Fact p.Prime]

lemma card_pow_eq_le {q : ℕ} (hq : 0 < q) (u : ZMod p) :
    (univ.filter (fun y : ZMod p => y ^ q = u)).card ≤ q := by
  classical
  calc (univ.filter (fun y : ZMod p => y ^ q = u)).card
      ≤ (Polynomial.nthRoots q u).toFinset.card := by
        apply card_le_card
        intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        simp [Multiset.mem_toFinset, Polynomial.mem_nthRoots hq, hy]
    _ ≤ Multiset.card (Polynomial.nthRoots q u) := Multiset.toFinset_card_le _
    _ ≤ q := Polynomial.card_nthRoots q u

/-- The additive character sum. -/
noncomputable def S (q : ℕ) (t : ZMod p) : ℂ :=
  ∑ x : ZMod p, ZMod.stdAddChar (t * x ^ q)

lemma orth (b : ZMod p) :
    ∑ t : ZMod p, (ZMod.stdAddChar (t * b) : ℂ) = if b = 0 then (p : ℂ) else 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  split_ifs <;> simp

lemma parseval {q : ℕ} (hq : 0 < q) :
    ∑ t : ZMod p, ‖S (p := p) q t‖ ^ 2 ≤ (p : ℝ) ^ 2 * q := by
  classical
  have key : ((∑ t : ZMod p, ‖S (p := p) q t‖ ^ 2 : ℝ) : ℂ) =
      ((∑ x : ZMod p, ∑ y : ZMod p, (if x ^ q - y ^ q = 0 then (p : ℝ) else 0) : ℝ) : ℂ) := by
    push_cast
    have h1 : ∀ t : ZMod p, ((‖S (p := p) q t‖ : ℂ)) ^ 2 =
        ∑ x : ZMod p, ∑ y : ZMod p, (ZMod.stdAddChar (t * (x ^ q - y ^ q)) : ℂ) := by
      intro t
      rw [← Complex.mul_conj', S, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
      congr 1; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [orth]
    split_ifs <;> simp
  have key' := Complex.ofReal_injective key
  rw [key']
  calc ∑ x : ZMod p, ∑ y : ZMod p, (if x ^ q - y ^ q = 0 then (p : ℝ) else 0)
      ≤ ∑ _x : ZMod p, (p : ℝ) * q := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        gcongr
        have : (univ.filter (fun y : ZMod p => x ^ q - y ^ q = 0)) =
            univ.filter (fun y : ZMod p => y ^ q = x ^ q) := by
          ext y; simp [sub_eq_zero, eq_comm]
        rw [this]
        exact_mod_cast card_pow_eq_le hq _
    _ = (p : ℝ) ^ 2 * q := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring

lemma S_invariant (q : ℕ) (t0 s : ZMod p) (hs : s ≠ 0) :
    S (p := p) q (t0 * s ^ q) = S q t0 := by
  unfold S
  exact Fintype.sum_bijective (fun x => s * x) (mulLeft_bijective₀ s hs) _ _
    (fun x => by rw [mul_pow]; ring_nf)

lemma S_pointwise {q : ℕ} (hq : 0 < q) (t0 : ZMod p) (h0 : t0 ≠ 0) :
    ((p : ℝ) - 1) * ‖S (p := p) q t0‖ ^ 2 ≤ q * ∑ t : ZMod p, ‖S (p := p) q t‖ ^ 2 := by
  classical
  have hcard : ((univ.erase (0 : ZMod p)).card : ℝ) = (p : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card]
    have : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    push_cast [this]; ring
  calc ((p : ℝ) - 1) * ‖S (p := p) q t0‖ ^ 2
      = ∑ s ∈ univ.erase (0 : ZMod p), ‖S (p := p) q (t0 * s ^ q)‖ ^ 2 := by
        rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [S_invariant q t0 s (Finset.ne_of_mem_erase hs)]
    _ ≤ ∑ s : ZMod p, ‖S (p := p) q (t0 * s ^ q)‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ = ∑ t : ZMod p, ∑ s ∈ univ.filter (fun s : ZMod p => t0 * s ^ q = t),
          ‖S (p := p) q t‖ ^ 2 :=
        (Finset.sum_fiberwise' univ (fun s : ZMod p => t0 * s ^ q)
          (fun t => ‖S (p := p) q t‖ ^ 2)).symm
    _ ≤ ∑ t : ZMod p, (q : ℝ) * ‖S (p := p) q t‖ ^ 2 := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        have : (univ.filter (fun s : ZMod p => t0 * s ^ q = t)) ⊆
            univ.filter (fun s : ZMod p => s ^ q = t0⁻¹ * t) := by
          intro s hs
          simp only [mem_filter, mem_univ, true_and] at hs ⊢
          rw [← hs, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
        exact_mod_cast (card_le_card this).trans (card_pow_eq_le hq _)
    _ = q * ∑ t : ZMod p, ‖S (p := p) q t‖ ^ 2 := by rw [Finset.mul_sum]

lemma T_eq {q : ℕ} (hq : 0 < q) (c t : ZMod p) :
    ∑ s ∈ univ.erase (0 : ZMod p), (ZMod.stdAddChar (t * -(c * s ^ q)) : ℂ)
      = S (p := p) q (-c * t) - 1 := by
  rw [Finset.sum_erase_eq_sub (mem_univ _), S]
  simp only [zero_pow hq.ne', mul_zero, neg_zero, AddChar.map_zero_eq_one]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1; ring

lemma arith (P Q M : ℝ) (hP : 16 * Q ^ 4 + 1 < P) (hQ : 1 ≤ Q) (hM : 0 ≤ M)
    (hM2 : M ^ 2 * (P - 1) = Q ^ 2 * P ^ 2) (h : P - 1 ≤ Q * (M + 1)) : False := by
  set K := P - 1 with hK
  have hP' : P = K + 1 := by rw [hK]; ring
  rw [hP'] at hM2 hP
  have hQ4 : Q ≤ Q ^ 4 := by nlinarith [pow_le_pow_right₀ hQ (show 1 ≤ 4 by norm_num)]
  have hKpos : 16 * Q ^ 4 < K := by linarith
  have hK16 : 16 ≤ K := by nlinarith [pow_le_pow_right₀ hQ (show 1 ≤ 4 by norm_num)]
  have h1 : K - Q ≤ Q * M := by linarith
  have h2 : 15 * K / 16 ≤ K - Q := by linarith
  have h3 : 0 ≤ K - Q := by linarith
  have h4 : (K - Q) ^ 2 ≤ Q ^ 2 * M ^ 2 := by
    have := mul_le_mul h1 h1 h3 (by positivity); nlinarith
  have h5 : K * (K - Q) ^ 2 ≤ Q ^ 4 * (K + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ K by linarith); nlinarith
  have h6 : K * (15 * K / 16) ^ 2 ≤ K * (K - Q) ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact pow_le_pow_left₀ (by linarith) h2 2
  have h7 : (K + 1) ^ 2 ≤ (17 * K / 16) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h8 : Q ^ 4 * (K + 1) ^ 2 ≤ Q ^ 4 * (17 * K / 16) ^ 2 :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  have h9 : Q ^ 4 * (17 * K / 16) ^ 2 < (K / 16) * (17 * K / 16) ^ 2 :=
    mul_lt_mul_of_pos_right (by linarith) (by positivity)
  nlinarith

lemma main_large {q : ℕ} (hq : 0 < q) (hp : 16 * q ^ 4 + 1 < p) (c : ZMod p) (hc : c ≠ 0) :
    ∃ x y : ZMod p, x ^ q + y ^ q = c := by
  classical
  by_contra H
  push Not at H
  have hne : ∀ x y s : ZMod p, s ≠ 0 → x ^ q + y ^ q + -(c * s ^ q) ≠ 0 := by
    intro x y s hs h
    apply H (x / s) (y / s)
    rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero _ hs)]
    linear_combination h
  set T : ZMod p → ℂ := fun t =>
    ∑ s ∈ univ.erase (0 : ZMod p), (ZMod.stdAddChar (t * -(c * s ^ q)) : ℂ) with hT
  have hF : ∀ t : ZMod p, S (p := p) q t ^ 2 * T t = ∑ x : ZMod p, ∑ y : ZMod p,
      ∑ s ∈ univ.erase (0 : ZMod p),
        (ZMod.stdAddChar (t * (x ^ q + y ^ q + -(c * s ^ q))) : ℂ) := by
    intro t
    rw [S, sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_add, mul_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  have hsum : ∑ t : ZMod p, S (p := p) q t ^ 2 * T t = 0 := by
    simp_rw [hF]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [orth, if_neg (hne x y s (Finset.ne_of_mem_erase hs))]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hcard : ((univ.erase (0 : ZMod p)).card : ℂ) = (p : ℂ) - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card]
    have : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    push_cast [this]; ring
  have hF0 : S (p := p) q 0 ^ 2 * T 0 = (((p : ℝ) ^ 2 * ((p : ℝ) - 1) : ℝ) : ℂ) := by
    simp only [S, hT, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one]
    rw [hcard]; push_cast; ring
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p)), hF0] at hsum
  have hnorm : (p : ℝ) ^ 2 * ((p : ℝ) - 1) ≤
      ∑ t ∈ univ.erase (0 : ZMod p), ‖S (p := p) q t‖ ^ 2 * ‖T t‖ := by
    have e : (((p : ℝ) ^ 2 * ((p : ℝ) - 1) : ℝ) : ℂ) =
        -∑ t ∈ univ.erase (0 : ZMod p), S (p := p) q t ^ 2 * T t :=
      eq_neg_of_add_eq_zero_left hsum
    have := congrArg norm e
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)] at this
    rw [this]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [norm_mul, norm_pow]
  set M := Real.sqrt ((q : ℝ) ^ 2 * (p : ℝ) ^ 2 / ((p : ℝ) - 1)) with hMdef
  have hpar := parseval (p := p) hq
  have hSM : ∀ u : ZMod p, u ≠ 0 → ‖S (p := p) q u‖ ≤ M := by
    intro u hu
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by linarith)]
    have := S_pointwise hq u hu
    have hq0 : (0 : ℝ) ≤ q := by positivity
    nlinarith
  have hTM : ∀ t : ZMod p, t ≠ 0 → ‖T t‖ ≤ M + 1 := by
    intro t ht
    rw [hT]
    simp only
    rw [T_eq hq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    have := hSM (-c * t) (mul_ne_zero (neg_ne_zero.mpr hc) ht)
    linarith
  have hbound : (p : ℝ) ^ 2 * ((p : ℝ) - 1) ≤ (p : ℝ) ^ 2 * q * (M + 1) := by
    refine hnorm.trans ?_
    calc ∑ t ∈ univ.erase (0 : ZMod p), ‖S (p := p) q t‖ ^ 2 * ‖T t‖
        ≤ ∑ t ∈ univ.erase (0 : ZMod p), ‖S (p := p) q t‖ ^ 2 * (M + 1) := by
          refine Finset.sum_le_sum fun t ht => ?_
          exact mul_le_mul_of_nonneg_left (hTM t (Finset.ne_of_mem_erase ht)) (by positivity)
      _ ≤ ∑ t : ZMod p, ‖S (p := p) q t‖ ^ 2 * (M + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun _ _ _ => by positivity)
      _ = (∑ t : ZMod p, ‖S (p := p) q t‖ ^ 2) * (M + 1) := by rw [Finset.sum_mul]
      _ ≤ (p : ℝ) ^ 2 * q * (M + 1) :=
          mul_le_mul_of_nonneg_right hpar (by positivity)
  have hP2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have h' : (p : ℝ) - 1 ≤ q * (M + 1) := by
    have : (p : ℝ) ^ 2 * ((p : ℝ) - 1) ≤ (p : ℝ) ^ 2 * (q * (M + 1)) := by
      rw [← mul_assoc]; exact hbound
    exact le_of_mul_le_mul_left this hP2
  have hM2 : M ^ 2 * ((p : ℝ) - 1) = (q : ℝ) ^ 2 * (p : ℝ) ^ 2 := by
    rw [hMdef, Real.sq_sqrt (div_nonneg (by positivity) (by linarith)),
      div_mul_cancel₀ _ (by linarith : (p : ℝ) - 1 ≠ 0)]
  exact arith p q M (by exact_mod_cast hp) (by exact_mod_cast hq) (Real.sqrt_nonneg _) hM2 h'

end OMA.A236183Proof

open OMA.A236183Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a236183.main := by
  intro q hq
  apply (Set.finite_Iic (16 * q ^ 4 + 1)).subset
  rintro p ⟨hp, hbad⟩
  simp only [Set.mem_Iic]
  by_contra h
  push Not at h
  apply hbad
  have : Fact p.Prime := ⟨hp⟩
  intro a
  by_cases ha : a = 0
  · exact ⟨0, 0, by simp [zero_pow hq.ne_zero, ha]⟩
  · exact main_large hq.pos h a ha
