import OMAStatements.S_mo_451557

-- Problem: mo-451557
-- Credit: @apullin
--
-- A divisor of p + k*n in a suitable interval rules out modular primality.
-- The proof averages the number of surviving candidates over n and p.
-- The finite second moment uses an additive character window and two
-- estimates for pairs of close frequencies.
-- Background: https://mathoverflow.net/questions/451557/
-- The divisor test is related to https://mathoverflow.net/a/188094.

namespace ModularPrime451557

/-- This unfolding is definitionally equal to the predicate in the target. -/
def IsMP (n p : ℕ) : Prop :=
  1 < p ∧ ∀ a b : ℕ, 1 < a → a < p → 1 < b → b < p → ¬ Nat.ModEq n (a * b) p

noncomputable def count (n : ℕ) : ℕ := {p : ℕ | IsMP n p}.ncard

theorem prime_of_isMP {n p : ℕ} (h : IsMP n p) : p.Prime := by
  rw [Nat.prime_def_lt']
  refine ⟨h.1, ?_⟩
  intro a ha hap hd
  obtain ⟨b, hb⟩ := hd
  have hb1 : 1 < b := by
    by_contra! hle
    have := Nat.mul_le_mul_left a hle
    simp only [Nat.mul_one] at this
    omega
  have hbp : b < p := by
    have := Nat.mul_le_mul_right b ha
    omega
  exact h.2 a b ha hap hb1 hbp (hb ▸ Nat.ModEq.refl p)

theorem isMP_of_lt_modulus {n p : ℕ} (hp : p.Prime) (hpn : p * p ≤ n) :
    IsMP n p := by
  refine ⟨hp.one_lt, ?_⟩
  intro a b ha hap hb hbp hmod
  have hpn' : p < n := by
    have := Nat.mul_le_mul_right p hp.two_le
    omega
  have habn : a * b < n :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hap hbp) hpn
  have heq : a * b = p := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt habn, Nat.mod_eq_of_lt hpn'] using hmod
  exact (Nat.prime_def_lt'.mp hp).2 a ha hap ⟨b, heq.symm⟩

theorem le_modulus_succ {n p : ℕ} (hn : 0 < n) (hp : IsMP n p) : p ≤ n + 1 := by
  by_contra! h
  have ha : Nat.ModEq n (n + 1) 1 := by simp [Nat.ModEq]
  have hb : Nat.ModEq n (p - n) p := by
    apply (Nat.modEq_iff_exists_eq_add (Nat.sub_le p n)).2
    exact ⟨1, by omega⟩
  apply hp.2 (n + 1) (p - n) (by omega) (by omega) (by omega) (by omega)
  simpa only [one_mul] using ha.mul hb

theorem finite_isMP {n : ℕ} (hn : 0 < n) : {p | IsMP n p}.Finite :=
  (Set.finite_Iic (n + 1)).subset (fun _ hp => le_modulus_succ hn hp)

theorem isMP_two (n : ℕ) : IsMP n 2 := by
  refine ⟨by decide, ?_⟩
  intro a b ha hap
  omega

theorem isMP_zero_iff (p : ℕ) : IsMP 0 p ↔ p.Prime := by
  refine ⟨prime_of_isMP, fun hp => ⟨hp.one_lt, ?_⟩⟩
  intro a b ha hap hb hbp hmod
  have heq : a * b = p := by simpa [Nat.ModEq] using hmod
  exact (Nat.prime_def_lt'.mp hp).2 a ha hap ⟨b, heq.symm⟩

theorem count_zero : count 0 = 0 := by
  have h : {p | IsMP 0 p} = {p : ℕ | p.Prime} := Set.ext isMP_zero_iff
  rw [count, h]
  exact Nat.infinite_setOfPred_prime.ncard

theorem count_one : count 1 = 1 := by
  have heq : {p | IsMP 1 p} = {2} := by
    ext p
    refine ⟨fun hp => ?_, ?_⟩
    · have huv := le_modulus_succ (by decide : 0 < 1) hp
      have hl := hp.1
      exact Set.mem_singleton_iff.mpr (by omega)
    · intro hp
      obtain rfl := Set.mem_singleton_iff.mp hp
      exact isMP_two 1
  simp [count, heq]

theorem count_bounds {n : ℕ} (hn : 0 < n) :
    (Nat.sqrt n).primeCounting ≤ count n ∧ count n ≤ (n + 1).primeCounting := by
  constructor
  · rw [← Nat.primesLE_card_eq_primeCounting, count, ← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (finite_isMP hn)
    intro p hp
    have ⟨hpn, hpp⟩ := Nat.mem_primesLE.mp hp
    exact isMP_of_lt_modulus hpp ((Nat.le_sqrt).mp hpn)
  · rw [← Nat.primesLE_card_eq_primeCounting, count, ← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (Finset.finite_toSet _)
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨le_modulus_succ hn hp, prime_of_isMP hp⟩

end ModularPrime451557

open scoped BigOperators ComplexConjugate Classical
open Finset

namespace ModularPrime451557

noncomputable section

variable {L : ℕ} [NeZero L]

def ch (a : ZMod L) : ℂ := ZMod.stdAddChar a

private lemma ch_zero : ch (0 : ZMod L) = 1 := by simp [ch]

private lemma ch_add (a b : ZMod L) : ch (a + b) = ch a * ch b :=
  ZMod.stdAddChar.map_add_eq_mul _ _

private lemma ch_normSq (a : ZMod L) : Complex.normSq (ch a) = 1 := by
  rw [ch, ZMod.stdAddChar_apply, ← Complex.sq_norm]
  rw [Circle.norm_coe, one_pow]

private lemma ch_conj (a : ZMod L) : conj (ch a) = ch (-a) := by
  have h : ch a * conj (ch a) = 1 := by rw [Complex.mul_conj, ch_normSq]; simp
  calc
    conj (ch a) = (ch (-a) * ch a) * conj (ch a) := by rw [← ch_add, neg_add_cancel, ch_zero, one_mul]
    _ = ch (-a) := by rw [mul_assoc, h, mul_one]

theorem ch_sum (a : ZMod L) : ∑ n : ZMod L, ch (n * a) = if a = 0 then (L : ℂ) else 0 := by
  classical
  simpa [ch, ZMod.card] using AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar L)

private def window (M : ℕ) (n : ZMod L) : ℂ :=
  ∑ i ∈ range M, ch (n * (i : ZMod L))

private def kernel (M : ℕ) (a : ZMod L) : ℂ :=
  ∑ n : ZMod L, (Complex.normSq (window M n) : ℂ) * ch (n * a)

def nearZ (M : ℕ) (a : ZMod L) : Prop := ∃ t : ℤ, |t| < M ∧ (t : ZMod L) = a

private lemma kernel_eq (M : ℕ) (a : ZMod L) : kernel M a =
    ∑ i ∈ range M, ∑ j ∈ range M, if (j : ZMod L) - (i : ZMod L) + a = 0 then (L : ℂ) else 0 := by
  classical
  simp only [kernel, ← Complex.mul_conj, window, map_sum, ch_conj, sum_mul, mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [← ch_sum]
  apply sum_congr rfl
  intro n hn
  rw [← ch_add, ← ch_add]
  congr 1
  ring

private lemma kernel_re (M : ℕ) (a : ZMod L) : (kernel M a).re =
    ∑ i ∈ range M, ∑ j ∈ range M, if (j : ZMod L) - (i : ZMod L) + a = 0 then (L : ℝ) else 0 := by
  classical
  rw [kernel_eq]
  simp only [Complex.re_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

private lemma kernel_im (M : ℕ) (a : ZMod L) : (kernel M a).im = 0 := by
  classical
  rw [kernel_eq]
  simp only [Complex.im_sum]
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  split_ifs <;> simp

private lemma kernel_nonneg (M : ℕ) (a : ZMod L) : 0 ≤ (kernel M a).re := by
  classical
  rw [kernel_re]
  exact sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ by split_ifs <;> positivity

private lemma kernel_le {M : ℕ} (hML : M ≤ L) (a : ZMod L) :
    (kernel M a).re ≤ if nearZ M a then (L : ℝ) * M else 0 := by
  classical
  rw [kernel_re]
  by_cases h : nearZ M a
  · rw [if_pos h]
    calc
      _ ≤ ∑ i ∈ range M, (L : ℝ) := by
        apply sum_le_sum
        intro i hi
        by_cases hex : ∃ j ∈ range M, (j : ZMod L) - (i : ZMod L) + a = 0
        · obtain ⟨j, hj, hja⟩ := hex
          rw [Finset.sum_eq_single_of_mem j hj, if_pos hja]
          intro z hz hne
          apply if_neg
          intro hza
          have heqZ : (z : ZMod L) = (j : ZMod L) := by linear_combination hza - hja
          have heq := congrArg ZMod.val heqZ
          rw [ZMod.val_natCast_of_lt ((mem_range.mp hz).trans_le hML),
            ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hML)] at heq
          exact hne heq
        · apply le_trans _ (Nat.cast_nonneg L)
          apply le_of_eq
          apply sum_eq_zero
          intro j hj
          exact if_neg (fun hh ↦ hex ⟨j, hj, hh⟩)
      _ = _ := by simp [mul_comm]
  · rw [if_neg h]
    apply le_of_eq
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    apply if_neg
    intro hh
    apply h
    have hij : |(i : ℤ) - (j : ℤ)| < (M : ℤ) := by
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      rw [abs_lt]
      omega
    refine ⟨(i : ℤ) - (j : ℤ), hij, ?_⟩
    push_cast
    linear_combination -hh

private lemma window_large {X M n : ℕ} (hL : L = 32 * X * M)
    (hn : n < 2 * X) : (M : ℝ)^2 / 4 ≤ Complex.normSq (window M (n : ZMod L)) := by
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hXpos : 0 < X := by exact Nat.pos_of_ne_zero (by rintro rfl; simp_all)
  have hMpos : 0 < M := by exact Nat.pos_of_ne_zero (by rintro rfl; simp_all)
  have harg (i : ℕ) (hi : i < M) :
      (1 / 2 : ℝ) ≤ (ch ((n : ZMod L) * (i : ZMod L))).re := by
    have hLi : (L : ℝ) = 32 * (X : ℝ) * (M : ℝ) := by exact_mod_cast hL
    let t : ℝ := 2 * Real.pi * (n : ℝ) * (i : ℝ) / (L : ℝ)
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have ht' : t ≤ Real.pi / 3 := by
      dsimp [t]
      apply (div_le_iff₀ (by positivity : 0 < (L : ℝ))).2
      rw [hLi]
      have hn' : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hn.le
      have hi' : (i : ℝ) ≤ (M : ℝ) := by exact_mod_cast hi.le
      have hni := mul_le_mul hn' hi' (Nat.cast_nonneg _) (by positivity : 0 ≤ 2 * (X : ℝ))
      have hpi := Real.pi_pos
      have hh := mul_le_mul_of_nonneg_left hni hpi.le
      linarith only [hh, show 0 ≤ Real.pi * (X : ℝ) * (M : ℝ) by positivity]
    have he : ch ((n : ZMod L) * (i : ZMod L)) = Complex.exp ((t : ℂ) * Complex.I) := by
      rw [ch, ← Nat.cast_mul, ← Int.cast_natCast (R := ZMod L), ZMod.stdAddChar_coe]
      simp only [Nat.cast_mul]
      congr 1
      dsimp [t]
      push_cast
      ring
    rw [he, Complex.exp_mul_I]
    have hcos : (Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I).re = Real.cos t := by simp [← Complex.ofReal_cos]
    rw [hcos, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi ht (by linarith [Real.pi_pos]) ht'
  have hRe : (M : ℝ) / 2 ≤ (window M (n : ZMod L)).re := by
    rw [window, Complex.re_sum]
    calc
      (M : ℝ) / 2 = ∑ i ∈ range M, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ _ := sum_le_sum fun i hi ↦ harg i (mem_range.mp hi)
  have hMnonneg : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  rw [Complex.normSq_apply]
  nlinarith only [sq_nonneg (window M (n : ZMod L)).im,
    mul_nonneg (sub_nonneg.mpr hRe) (show 0 ≤ (window M (n : ZMod L)).re + (M : ℝ)/2 by linarith)]

def charPoly {ι : Type*} (S : Finset ι) (c : ι → ℝ) (u v : ι → ZMod L)
    (n p : ZMod L) : ℂ :=
  ∑ i ∈ S, (c i : ℂ) * ch (n * u i + p * v i)

private lemma poly_sq {ι : Type*} (S : Finset ι) (c : ι → ℝ) (u v : ι → ZMod L)
    (n p : ZMod L) :
    (Complex.normSq (charPoly S c u v n p) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, (c i : ℂ) * (c j : ℂ) * ch (n * (u i - u j) + p * (v i - v j)) := by
  simp only [← Complex.mul_conj, charPoly, map_sum, map_mul, Complex.conj_ofReal,
    ch_conj, sum_mul, mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  calc
    _ = (c i : ℂ) * (c j : ℂ) *
        (ch (n * u i + p * v i) * ch (-(n * u j + p * v j))) := by ring
    _ = _ := by rw [← ch_add]; congr 1; ring

private lemma sum_kernel_product (M N : ℕ) (a b : ZMod L) (z : ℂ) :
    ∑ np : ZMod L × ZMod L,
      (Complex.normSq (window M np.1) : ℂ) * (Complex.normSq (window N np.2) : ℂ) *
      (z * ch (np.1 * a + np.2 * b)) = z * kernel M a * kernel N b := by
  classical
  calc
    _ = ∑ np : ZMod L × ZMod L, z *
      ((Complex.normSq (window M np.1) : ℂ) * ch (np.1 * a)) *
      ((Complex.normSq (window N np.2) : ℂ) * ch (np.2 * b)) := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [ch_add]
        ring
    _ = _ := by
      simp only [kernel, mul_sum, sum_mul]
      rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]

private lemma full_window {ι : Type*} (S : Finset ι) (c : ι → ℝ) (u v : ι → ZMod L)
    (M N : ℕ) :
    ∑ np : ZMod L × ZMod L,
        Complex.normSq (window M np.1) * Complex.normSq (window N np.2) *
          Complex.normSq (charPoly S c u v np.1 np.2) =
      ∑ i ∈ S, ∑ j ∈ S, c i * c j * (kernel M (u i - u j)).re * (kernel N (v i - v j)).re := by
  classical
  have ht : ((∑ np : ZMod L × ZMod L,
        Complex.normSq (window M np.1) * Complex.normSq (window N np.2) *
        Complex.normSq (charPoly S c u v np.1 np.2) : ℝ) : ℂ) =
          ∑ i ∈ S, ∑ j ∈ S, (c i : ℂ) * (c j : ℂ) *
            kernel M (u i - u j) * kernel N (v i - v j) := by
    let T : Finset (ZMod L × ZMod L) := univ
    let F : (ZMod L × ZMod L) → ℂ := fun np ↦
      (Complex.normSq (window M np.1) : ℂ) * (Complex.normSq (window N np.2) : ℂ)
    let G : (ι × ι) → (ZMod L × ZMod L) → ℂ := fun ij np ↦ (c ij.1 : ℂ) * (c ij.2 : ℂ) *
      ch (np.1 * (u ij.1 - u ij.2) + np.2 * (v ij.1 - v ij.2))
    calc
      _ = ∑ np ∈ T, F np * (∑ ij ∈ S ×ˢ S, G ij np) := by
        simp only [T, F, G, Complex.ofReal_sum, Complex.ofReal_mul, poly_sq, sum_product]
      _ = ∑ ij ∈ S ×ˢ S, ∑ np ∈ T, F np * G ij np := by simp only [mul_sum]; exact sum_comm
      _ = _ := by
        rw [sum_product]
        exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_kernel_product M N _ _ _
  have hre := congrArg Complex.re ht
  simpa only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_im, kernel_im, mul_zero, zero_mul, zero_add, sub_zero] using hre

/-- A finite Fourier estimate on an interval box, with compact frequency support. -/
theorem window_bound {ι : Type*} (S : Finset ι) (c : ι → ℝ) (u v : ι → ZMod L)
    (hc : ∀ i ∈ S, 0 ≤ c i) {X P M N : ℕ} (hX : L = 32 * X * M) (hP : L = 32 * P * N) :
    ∑ np ∈ Ico X (2 * X) ×ˢ Ico P (2 * P),
      Complex.normSq (charPoly S c u v (np.1 : ZMod L) (np.2 : ZMod L)) ≤
      (16384 * (X : ℝ) * (P : ℝ)) *
      ∑ i ∈ S, ∑ j ∈ S, if nearZ M (u i - u j) ∧ nearZ N (v i - v j) then c i * c j else 0 := by
  classical
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hMpos : 0 < M := by exact Nat.pos_of_ne_zero (by rintro rfl; simp_all)
  have hNpos : 0 < N := by exact Nat.pos_of_ne_zero (by rintro rfl; simp_all)
  have hXpos : 0 < X := by exact Nat.pos_of_ne_zero (by rintro rfl; simp_all)
  have hPpos : 0 < P := by exact Nat.pos_of_ne_zero (by rintro rfl; simp_all)
  have hML : M ≤ L := by
    rw [hX]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hXpos)
  have hNL : N ≤ L := by
    rw [hP]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hPpos)
  have hXL : 2 * X ≤ L := by
    rw [hX]
    calc
      _ ≤ 32 * X := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ hMpos
  have hPL : 2 * P ≤ L := by
    rw [hP]
    calc
      _ ≤ 32 * P := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ hNpos
  let B := Ico X (2 * X) ×ˢ Ico P (2 * P)
  let g : ℕ × ℕ → ZMod L × ZMod L := fun np ↦ (np.1, np.2)
  have hg : Set.InjOn g ↑B := by
    intro x hx y hy heq
    have hx' := Finset.mem_product.mp hx
    have hy' := Finset.mem_product.mp hy
    apply Prod.ext
    · have hh := congrArg (fun w : ZMod L × ZMod L ↦ w.1.val) heq
      simpa only [g, ZMod.val_natCast_of_lt ((mem_Ico.mp hx'.1).2.trans_le hXL),
        ZMod.val_natCast_of_lt ((mem_Ico.mp hy'.1).2.trans_le hXL)] using hh
    · have hh := congrArg (fun w : ZMod L × ZMod L ↦ w.2.val) heq
      simpa only [g, ZMod.val_natCast_of_lt ((mem_Ico.mp hx'.2).2.trans_le hPL),
        ZMod.val_natCast_of_lt ((mem_Ico.mp hy'.2).2.trans_le hPL)] using hh
  let W : ZMod L × ZMod L → ℝ := fun np ↦
    Complex.normSq (window M np.1) * Complex.normSq (window N np.2) *
      Complex.normSq (charPoly S c u v np.1 np.2)
  let C : ℝ := (M : ℝ)^2 / 4 * ((N : ℝ)^2 / 4)
  let D : ℝ := ∑ i ∈ S, ∑ j ∈ S,
      if nearZ M (u i - u j) ∧ nearZ N (v i - v j) then c i * c j else 0
  have hfirst : C * (∑ np ∈ B, Complex.normSq (charPoly S c u v (g np).1 (g np).2)) ≤ ∑ np, W np := by
    calc
      _ ≤ ∑ np ∈ B, W (g np) := by
        rw [mul_sum]
        refine sum_le_sum fun np hnp ↦ ?_
        obtain ⟨hnp1, hnp2⟩ := mem_product.mp hnp
        apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
        exact mul_le_mul (window_large hX (mem_Ico.mp hnp1).2)
          (window_large hP (mem_Ico.mp hnp2).2) (by positivity) (Complex.normSq_nonneg _)
      _ = ∑ np ∈ B.image g, W np := (sum_image hg).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun np _ _ ↦ mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _))
  have hsecond : ∑ np, W np ≤ ((L : ℝ) * M * ((L : ℝ) * N)) * D := by
    dsimp [W, D]
    rw [full_window]
    simp only [mul_sum]
    refine sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ ?_
    have hM := kernel_le hML (u i - u j)
    have hN := kernel_le hNL (v i - v j)
    by_cases hm : nearZ M (u i - u j) <;> by_cases hn : nearZ N (v i - v j)
    · simp only [hm, hn, and_self, if_true] at hM hN ⊢
      calc
        _ = c i * c j * ((kernel M (u i - u j)).re * (kernel N (v i - v j)).re) := by ring
        _ ≤ c i * c j * ((L : ℝ) * M * ((L : ℝ) * N)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hM hN (kernel_nonneg _ _) (by positivity)) (by exact mul_nonneg (hc i hi) (hc j hj))
        _ = _ := by ring
    · have hh : (kernel N (v i - v j)).re = 0 := le_antisymm (by simpa [hn] using hN) (kernel_nonneg _ _)
      simp [hn, hh]
    · have hh : (kernel M (u i - u j)).re = 0 := le_antisymm (by simpa [hm] using hM) (kernel_nonneg _ _)
      simp [hm, hh]
    · have hh : (kernel M (u i - u j)).re = 0 := le_antisymm (by simpa [hm] using hM) (kernel_nonneg _ _)
      simp [hm, hh]
  change ∑ np ∈ B, _ ≤ (16384 * (X : ℝ) * (P : ℝ)) * D
  have hC : 0 < C := by dsimp [C]; positivity
  apply (mul_le_mul_iff_right₀ hC).mp
  calc
    C * _ ≤ ((L : ℝ) * M * ((L : ℝ) * N)) * D := hfirst.trans hsecond
    _ = C * ((16384 * (X : ℝ) * (P : ℝ)) * D) := by
      have hrX : (L : ℝ) = 32 * (X : ℝ) * (M : ℝ) := by exact_mod_cast hX
      have hrP : (L : ℝ) = 32 * (P : ℝ) * (N : ℝ) := by exact_mod_cast hP
      nth_rw 1 [hrX]
      nth_rw 1 [hrP]
      dsimp [C]
      ring

end
end ModularPrime451557

open Finset
open scoped BigOperators Classical

namespace ModularPrime451557

noncomputable section

variable {L : ℕ} [NeZero L]

theorem ch_scaled {a : ℕ} (ha : 0 < a) (haL : a ∣ L) (z : ℕ) :
    ch ((z * (L / a) : ℕ) : ZMod L) = @ch a ⟨ha.ne'⟩ (z : ZMod a) := by
  letI : NeZero a := ⟨ha.ne'⟩
  let m : ℕ := L/a
  have hLa : a * m = L := Nat.mul_div_cancel' haL
  have hLa' : (a : ℂ) * (m : ℂ) = (L : ℂ) := by exact_mod_cast hLa
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have ha' : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hh (n : ℕ) [NeZero n] (x : ℕ) :
      ch (x : ZMod n) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / n) := by
    simpa only [ch, Int.cast_natCast] using (@ZMod.stdAddChar_coe n _ (x : ℤ))
  change ch ((z*m:ℕ) : ZMod L) = _
  rw [hh L (z*m), hh a z, Nat.cast_mul]
  congr 1
  apply (div_eq_div_iff hL' ha').2
  linear_combination 2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) * hLa'

theorem sum_ch_range {a : ℕ} (ha : 0 < a) (haL : a ∣ L) (z : ℕ) :
    ∑ r ∈ range a, ch ((z * (r * (L/a)) : ℕ) : ZMod L) = if a ∣ z then (a : ℂ) else 0 := by
  letI : NeZero a := ⟨ha.ne'⟩
  let g : ℕ → ZMod a := fun r ↦ r
  have hg : Set.InjOn g ↑(range a) := by
    intro x hx y hy hxy
    have h := congrArg ZMod.val hxy
    simpa only [g, ZMod.val_natCast_of_lt (mem_range.mp hx),
      ZMod.val_natCast_of_lt (mem_range.mp hy)] using h
  have him : (range a).image g = univ := by
    ext x
    simp only [mem_image, mem_range, mem_univ, iff_true]
    exact ⟨x.val, x.val_lt, ZMod.natCast_zmod_val x⟩
  calc
    _ = ∑ r ∈ range a, ch (g r * (z : ZMod a)) := by
      refine sum_congr rfl fun r _ ↦ ?_
      rw [← Nat.mul_assoc, ch_scaled ha haL, Nat.cast_mul]
      congr 1
      exact mul_comm _ _
    _ = ∑ r : ZMod a, ch (r * (z : ZMod a)) := by
      simpa only [him] using (sum_image (f := fun r : ZMod a ↦ ch (r * (z : ZMod a))) hg).symm
    _ = _ := by simp only [ch_sum, ZMod.natCast_eq_zero_iff]

private theorem sum_dvd_filter {d q : ℕ} (hq : 0 < q) {T : Type*} [AddCommMonoid T]
    (g : ℕ → T) : ∑ r ∈ (range (d*q)).filter (fun r ↦ q ∣ r), g r = ∑ r ∈ range d, g (q*r) := by
  have hi : (range (d*q)).filter (fun r ↦ q ∣ r) = (range d).image (fun r ↦ q*r) := by
    ext r
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hr, s, rfl⟩
      exact ⟨s, (Nat.mul_lt_mul_left hq).mp (by simpa only [mul_comm d q] using hr), rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨by simpa only [mul_comm d q] using (Nat.mul_lt_mul_left hq).mpr hs, ⟨s, rfl⟩⟩
  rw [hi, sum_image]
  intro x hx y hy hxy
  exact Nat.eq_of_mul_eq_mul_left hq hxy

theorem centered_expansion {d q : ℕ} (hd : 0 < d) (hq : 0 < q) (hL : d*q ∣ L) (z : ℕ) :
    ∑ r ∈ (range (d*q)).filter (fun r ↦ ¬q ∣ r),
      ((1 / ((d*q : ℕ) : ℝ) : ℝ) : ℂ) * ch ((z * (r * (L/(d*q))) : ℕ) : ZMod L) =
      (if d*q ∣ z then (1 : ℂ) else 0) - (if d ∣ z then 1 / (q : ℂ) else 0) := by
  classical
  let w : ℂ := 1 / ((d*q : ℕ) : ℂ)
  let f : ℕ → ℂ := fun r ↦ ch ((z * (r * (L/(d*q))) : ℕ) : ZMod L)
  have hDa : d ∣ L := (dvd_mul_right d q).trans hL
  have hquot : q * (L/(d*q)) = L/d := by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [← mul_assoc, Nat.mul_div_cancel' hL, Nat.mul_div_cancel' hDa]
  have hreindex (s : ℕ) : f (q*s) = ch ((z * (s * (L/d)) : ℕ) : ZMod L) := by
    dsimp [f]
    rw [← hquot]
    congr 2
    ring
  have hFiltered : ∑ r ∈ (range (d*q)).filter (fun r ↦ q∣r), f r = if d∣z then (d : ℂ) else 0 := by
    rw [sum_dvd_filter hq]
    simp_rw [hreindex]
    exact sum_ch_range hd hDa z
  have hTotal : ∑ r ∈ range (d*q), f r = if d*q∣z then ((d*q : ℕ) : ℂ) else 0 :=
    sum_ch_range (Nat.mul_pos hd hq) hL z
  have hsplit := sum_filter_add_sum_filter_not (range (d*q)) (fun r ↦ q ∣ r) f
  have hGood : ∑ r ∈ (range (d*q)).filter (fun r ↦ ¬q∣r), f r =
      (if d*q∣z then ((d*q : ℕ) : ℂ) else 0) - (if d∣z then (d : ℂ) else 0) := by
    rw [hFiltered, hTotal] at hsplit
    linear_combination hsplit
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  change ∑ r ∈ (range (d*q)).filter (fun r ↦ ¬q ∣ r), w * f r = _
  rw [← mul_sum, hGood, mul_sub]
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  by_cases hdvd : d ∣ z <;> by_cases hdvd' : d*q ∣ z <;>
    simp only [hdvd, hdvd', if_true, if_false, w, Nat.cast_mul] <;> field_simp <;> ring

end
end ModularPrime451557

open Finset
open scoped BigOperators Classical

namespace ModularPrime451557

/-- A finite family whose values are at least `1/H` apart has bounded occupancy in an interval. -/
theorem card_spaced {ι : Type*} (S : Finset ι) (f : ι → ℝ) {a b H : ℝ}
    (hH : 0 < H) (hab : a ≤ b) (hS : ∀ i ∈ S, f i ∈ Set.Icc a b)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |f i - f j| * H) :
    (S.card : ℝ) ≤ (b - a) * H + 1 := by
  let g : ι → ℤ := fun i ↦ ⌊(f i - a) * H⌋
  have hm : Set.MapsTo g ↑S ↑(Icc (0 : ℤ) ⌊(b - a) * H⌋) := by
    intro i hi
    obtain ⟨hil, hiu⟩ := hS i hi
    refine mem_Icc.mpr ⟨?_, ?_⟩
    · exact Int.floor_nonneg.mpr (mul_nonneg (sub_nonneg.mpr hil) hH.le)
    · exact Int.floor_mono (mul_le_mul_of_nonneg_right (sub_le_sub_right hiu a) hH.le)
  have hi : Set.InjOn g ↑S := by
    intro i hi j hj heq
    by_contra! hne
    have hbad := hsep _ hi _ hj hne
    have hs (u v : ι) (h : f u ≤ f v) (hs' : 1 ≤ |f u - f v| * H) : g u < g v := by
      rw [abs_of_nonpos (sub_nonpos.mpr h)] at hs'
      have h' : (f u - a) * H + 1 ≤ (f v - a) * H := by linarith only [hs']
      have ht := Int.floor_mono h'
      rw [Int.floor_add_one] at ht
      dsimp only [g]
      omega
    obtain hij | hji := le_total (f i) (f j)
    · exact (ne_of_lt (hs i j hij hbad)) heq
    · rw [abs_sub_comm] at hbad
      exact (ne_of_lt (hs j i hji hbad)) heq.symm
  have hcard := card_le_card_of_injOn g hm hi
  rw [Int.card_Icc] at hcard
  have hn : 0 ≤ ⌊(b - a) * H⌋ := Int.floor_nonneg.mpr (mul_nonneg (sub_nonneg.mpr hab) hH.le)
  have hcast : (S.card : ℤ) ≤ ⌊(b - a) * H⌋ + 1 := by omega
  have hcast' : (S.card : ℝ) ≤ (⌊(b - a) * H⌋ : ℤ) + 1 := by exact_mod_cast hcast
  linarith only [hcast', Int.floor_le ((b - a) * H)]

/-- The separation of distinct fractions with bounded denominators. -/
theorem fraction_spacing {A a b r s : ℕ} (ha : 0 < a) (hb : 0 < b)
    (haA : a ≤ A) (hbA : b ≤ A) (h : (r : ℝ) / a ≠ (s : ℝ) / b) :
    1 ≤ |(r : ℝ) / a - (s : ℝ) / b| * (A : ℝ)^2 := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hd' : (r : ℝ) * b - (s : ℝ) * a ≠ 0 := by
    intro heq
    exact h ((div_eq_div_iff (ne_of_gt ha') (ne_of_gt hb')).2 (sub_eq_zero.mp heq))
  have hd : (r : ℤ) * b - (s : ℤ) * a ≠ 0 := by exact_mod_cast hd'
  have hd1 : 1 ≤ |(r : ℤ) * b - (s : ℤ) * a| := by
    by_cases hsgn : 0 ≤ (r : ℤ) * b - (s : ℤ) * a
    · rw [abs_of_nonneg hsgn]; omega
    · rw [abs_of_neg (lt_of_not_ge hsgn)]; omega
  have hd1' : (1:ℝ) ≤ |(r : ℝ) * b - (s : ℝ) * a| := by exact_mod_cast hd1
  have hle : (a : ℝ) * b ≤ (A : ℝ)^2 := by
    rw [pow_two]
    exact mul_le_mul (by exact_mod_cast haA) (by exact_mod_cast hbA) hb'.le (by positivity)
  rw [div_sub_div _ _ (ne_of_gt ha') (ne_of_gt hb'), abs_div, abs_of_pos (mul_pos ha' hb')]
  rw [mul_comm (a : ℝ) (s : ℝ)]
  calc
    1 ≤ |(r : ℝ) * b - (s : ℝ) * a| := hd1'
    _ = (|(r : ℝ) * b - (s : ℝ) * a| / (↑a * ↑b)) * (↑a * ↑b) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)

def closeF (X P : ℝ) (k l : ℕ) (β γ : ℝ) : Prop :=
  |β - γ| < 1 / (32 * P) ∧ ∃ h : ℤ, |(k : ℝ) * β - (l : ℝ) * γ - h| < 1 / (32 * X)

theorem closeF_symm {X P : ℝ} {k l : ℕ} {β γ : ℝ}
    (h : closeF X P k l β γ) : closeF X P l k γ β := by
  obtain ⟨hp, z, hz⟩ := h
  refine ⟨by simpa only [abs_sub_comm] using hp, -z, ?_⟩
  push_cast
  rw [show (l : ℝ) * γ - (k : ℝ) * β - -(z : ℝ) = -((k : ℝ) * β - (l : ℝ) * γ - z) by ring,
    abs_neg]
  exact hz

/-- For a fixed first frequency and two slopes, at most a constant number of second
frequencies can contribute to the Fourier estimate. -/
theorem close_neighbors {X P A : ℝ} {k l : ℕ} (β : ℝ) (B : Finset ℝ)
    (hX : 1 ≤ X) (hP : 1 ≤ P) (hA : 0 < A) (hl : 0 < l) (hlP : (l : ℝ) ≤ P)
    (hscale : A^2 ≤ (l : ℝ) * X)
    (hsep : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → 1 ≤ |i - j| * A^2) :
    (B.filter (closeF X P k l β)).card ≤ 1 := by
  let C := B.filter (closeF X P k l β)
  change C.card ≤ 1
  by_cases hC : C.Nonempty
  · obtain ⟨γ₀, hγ₀⟩ := hC
    obtain ⟨_, hp₀, z₀, hz₀⟩ := mem_filter.mp hγ₀
    have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
    have hXP : 0 < X ∧ 0 < P := ⟨by linarith, by linarith⟩
    let R := 1 / (32 * X * (l : ℝ))
    let m := ((k : ℝ) * β - (z₀ : ℝ)) / l
    have hr : 0 ≤ R := by dsimp [R]; positivity
    have hsubset : ∀ γ ∈ C, γ ∈ Set.Icc (m - R) (m + R) := by
      intro γ hγ
      obtain ⟨_, hp, z, hz⟩ := mem_filter.mp hγ
      have hdd : |γ - γ₀| < 2 / (32 * P) := calc
        _ ≤ |β - γ| + |β - γ₀| := by
          rw [show γ - γ₀ = -(β - γ) + (β - γ₀) by ring]
          simpa only [abs_neg] using abs_add_le (-(β - γ)) (β - γ₀)
        _ < _ := by rw [show (2:ℝ)/(32*P) = 1/(32*P)+1/(32*P) by ring]; exact add_lt_add hp hp₀
      have hlγ : (l : ℝ) * |γ - γ₀| < 1 / 16 := calc
        _ ≤ P * |γ - γ₀| := mul_le_mul_of_nonneg_right hlP (abs_nonneg _)
        _ < P * (2 / (32 * P)) := mul_lt_mul_of_pos_left hdd hXP.2
        _ = _ := by field_simp; ring
      have hZ : |(z : ℝ) - z₀| < 1 := by
        have hh : |(z : ℝ) - z₀| ≤
            |(k : ℝ) * β - (l : ℝ) * γ - z| +
            ((l : ℝ) * |γ - γ₀| + |(k : ℝ) * β - (l : ℝ) * γ₀ - z₀|) := by
          rw [show (z : ℝ) - z₀ = -((k : ℝ) * β - (l : ℝ) * γ - z) +
              (-((l : ℝ) * (γ - γ₀)) + ((k : ℝ) * β - (l : ℝ) * γ₀ - z₀)) by ring]
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg]
          apply add_le_add_right
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg, abs_mul, abs_of_nonneg hl'.le]
        have hX' : 1 / (32 * X) ≤ 1 / 32 := by
          apply one_div_le_one_div_of_le (by norm_num : 0 < (32 : ℝ))
          linarith only [hX]
        linarith only [hh, hX', hz, hz₀, hlγ]
      have hZi : |z - z₀| < 1 := by exact_mod_cast hZ
      have hZeq : z = z₀ := by rw [abs_lt] at hZi; omega
      subst z
      have hw : |m - γ| < R := by
        dsimp [m, R]
        rw [show ((k : ℝ) * β - (z₀ : ℝ)) / l - γ =
          ((k : ℝ) * β - (l : ℝ) * γ - z₀) / l by field_simp <;> ring, abs_div, abs_of_pos hl']
        rw [div_lt_iff₀ hl']
        rwa [show 1 / (32 * X * (l : ℝ)) * l = 1 / (32 * X) by field_simp]
      rw [abs_lt] at hw
      exact ⟨by linarith only [hw.2], by linarith only [hw.1]⟩
    have hc := card_spaced C id (show 0 < A^2 by positivity)
      (show m - R ≤ m + R by linarith only [hr]) hsubset
      (fun i hi j hj hn ↦ hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hn)
    have hR : 2 * R * A^2 ≤ 1/16 := calc
      _ ≤ 2 * R * ((l : ℝ) * X) := mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = _ := by dsimp [R]; field_simp <;> ring
    have hcast : (C.card : ℝ) < 2 := by linarith only [hc, hR]
    have hnat : C.card < 2 := by exact_mod_cast hcast
    omega
  · rw [not_nonempty_iff_eq_empty.mp hC, card_empty]
    norm_num

end ModularPrime451557

open Finset
open scoped BigOperators Classical

namespace ModularPrime451557

/-- A nonzero integer of magnitude below `B²` has at most one prime divisor at least `B`. -/
theorem large_prime_unique {a b : ℕ} (ha : a.Prime) (hb : b.Prime) {B : ℝ} (hB : 0 ≤ B)
    (haB : B ≤ a) (hbB : B ≤ b) {t : ℤ} (ht : t ≠ 0) (htB : |(t : ℝ)| < B^2)
    (hat : (a : ℤ) ∣ t) (hbt : (b : ℤ) ∣ t) : a = b := by
  by_contra! hab
  have hAn : a ∣ t.natAbs := by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hat
  have hBn : b ∣ t.natAbs := by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hbt
  have hmul : a*b ∣ t.natAbs := Nat.Prime.dvd_mul_of_dvd_ne hab ha hb hAn hBn
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr ht) hmul
  have hr : (a : ℝ) * b ≤ |(t : ℝ)| := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hle
  rw [pow_two] at htB
  exact (not_lt_of_ge ((mul_le_mul haB hbB hB (Nat.cast_nonneg _)).trans hr)) htB

/-- The two numerators of distinct prime denominator fractions are determined by their cross difference. -/
theorem numerators_unique {a b r s r' s' : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
    (hr : r < a) (hr' : r' < a)
    (h : (r : ℤ)*b - (s : ℤ)*a = (r' : ℤ)*b - (s' : ℤ)*a) : r = r' ∧ s = s' := by
  have hdiv : (a : ℤ) ∣ ((r : ℤ) - r') * (b : ℤ) := by
    refine ⟨(s : ℤ) - s', ?_⟩
    linear_combination h
  have hN : a ∣ ((r : ℤ) - r').natAbs * b := by
    have hh := Int.natAbs_dvd_natAbs.mpr hdiv
    simpa only [Int.natAbs_natCast, Int.natAbs_mul] using hh
  have hdivN : a ∣ ((r : ℤ) - r').natAbs := by
    apply ((ha.dvd_mul).mp hN).resolve_right
    intro h
    exact hab ((Nat.prime_dvd_prime_iff_eq ha hb).mp h)
  have hlt : ((r : ℤ) - r').natAbs < a := by omega
  have hzero : ((r : ℤ)-r').natAbs = 0 := by
    by_contra! hh
    exact (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hh) hdivN)
  have hrr : r = r' := by omega
  subst r'
  have hm : (s : ℤ)*a = (s' : ℤ)*a := by linarith only [h]
  have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne_zero
  have hs : (s : ℤ) = (s' : ℤ) := mul_right_cancel₀ ha' hm
  exact ⟨rfl, by exact_mod_cast hs⟩

/-- At fixed slopes, the two integer differences used to count Fourier collisions determine
both fractions once the two small, nonzero integers force the prime denominators. -/
theorem determinant_unique {a b a' b' r s r' s' : ℕ} (k l z z' : ℤ)
    (ha : a.Prime) (hb : b.Prime) (ha' : a'.Prime) (hb' : b'.Prime) (hab : a ≠ b)
    (hr : r < a) (hr' : r' < a') {B : ℝ} (hB : 0 ≤ B)
    (haa : B ≤ a) (hbb : B ≤ b) (haa' : B ≤ a') (hbb' : B ≤ b')
    (hu : (r : ℤ)*b - (s : ℤ)*a = (r' : ℤ)*b' - (s' : ℤ)*a')
    (hv : k*r*b - l*s*a - z*a*b = k*r'*b' - l*s'*a' - z'*a'*b')
    (hsmall₁ : |((k-l)*(s : ℤ)*a - z*a*b : ℤ)| ≠ 0)
    (hsmall₂ : |((k-l)*(r : ℤ)*b - z*a*b : ℤ)| ≠ 0)
    (hsize₁ : |(k-l)*(s : ℝ)*a - z*a*b| < B^2)
    (hsize₂ : |(k-l)*(r : ℝ)*b - z*a*b| < B^2) :
    a = a' ∧ b = b' ∧ r = r' ∧ s = s' := by
  have hcross₁ : (k-l)*(s : ℤ)*a - z*a*b = (k-l)*(s' : ℤ)*a' - z'*a'*b' := by
    linear_combination hv - k * hu
  have hcross₂ : (k-l)*(r : ℤ)*b - z*a*b = (k-l)*(r' : ℤ)*b' - z'*a'*b' := by
    linear_combination hv - l * hu
  have hda : (a : ℤ) ∣ (k-l)*(s : ℤ)*a - z*a*b := ⟨(k-l)*s - z*b, by ring⟩
  have hdb : (b : ℤ) ∣ (k-l)*(r : ℤ)*b - z*a*b := ⟨(k-l)*r - z*a, by ring⟩
  have hda' : (a' : ℤ) ∣ (k-l)*(s : ℤ)*a - z*a*b := by
    rw [hcross₁]; exact ⟨(k-l)*s' - z'*b', by ring⟩
  have hdb' : (b' : ℤ) ∣ (k-l)*(r : ℤ)*b - z*a*b := by
    rw [hcross₂]; exact ⟨(k-l)*r' - z'*a', by ring⟩
  have hn₁ : (k-l)*(s : ℤ)*a - z*a*b ≠ 0 := fun hh ↦ hsmall₁ (by simp [hh])
  have hn₂ : (k-l)*(r : ℤ)*b - z*a*b ≠ 0 := fun hh ↦ hsmall₂ (by simp [hh])
  have he₁ := large_prime_unique ha ha' hB haa haa' hn₁ (by exact_mod_cast hsize₁) hda hda'
  have he₂ := large_prime_unique hb hb' hB hbb hbb' hn₂ (by exact_mod_cast hsize₂) hdb hdb'
  subst a' b'
  exact ⟨rfl, rfl, numerators_unique ha hb hab hr hr' hu⟩

end ModularPrime451557

open Finset Filter
open scoped BigOperators Classical

namespace ModularPrime451557

def slopes (K : ℕ) : Finset ℕ := Ico K (2*K)

@[simp] theorem card_slopes (K : ℕ) : (slopes K).card = K := by
  rw [slopes,Nat.card_Ico]
  omega

noncomputable def badBox (G : Finset ℕ) (P : ℕ) : Finset (ℕ × ℕ) :=
  (G ×ˢ Ico P (2*P)).filter fun np ↦ IsMP np.1 np.2

/-- Divisibility by a candidate factor strictly between one and the candidate prime
eliminates it as soon as the complementary factor is below the candidate. -/
theorem no_test_dvd {n p a k : ℕ} (hp : IsMP n p) (ha : 1 < a) (hap : a < p)
    (hk : k*n + p < a*p) : ¬ a ∣ k*n+p := by
  rintro ⟨b, hb⟩
  have hb1 : 1 < b := by
    by_contra! h
    have h' := Nat.mul_le_mul_left a h
    rw [mul_one, ← hb] at h'
    omega
  have hbp : b < p := Nat.lt_of_mul_lt_mul_left (hb ▸ hk)
  apply hp.2 a b ha hap hb1 hbp
  rw [← hb, mul_comm k n]
  exact Nat.ModEq.modulus_mul_add

/-- The scale parameters for a box of moduli and candidates. -/
structure BoxScale (X P A K : ℕ) : Prop where
  Xpos : 0 < X
  Alarge : 128 ≤ A
  smallP : 4096*A ≤ P
  smallX : 4096*A ≤ X
  Pupper : P ≤ 3*X
  Kupper : 1024*K*X ≤ A*P
  Klower : A*P ≤ 2048*K*X

theorem BoxScale.Kpos {X P A K : ℕ} (h : BoxScale X P A K) : 0 < K := by
  have hAP : 0 < A*P := Nat.mul_pos (by have := h.Alarge; omega)
    (by have := h.Alarge; have := h.smallP; omega)
  by_contra! hn
  have hz : K = 0 := by omega
  have hz' : A*P ≤ 0 := by simpa only [hz,mul_zero,zero_mul] using h.Klower
  exact (not_le_of_gt hAP) hz'

theorem BoxScale.Ppos {X P A K : ℕ} (h : BoxScale X P A K) : 0 < P := by
  have := h.Alarge
  have := h.smallP
  omega

theorem BoxScale.scale {X P A K : ℕ} (h : BoxScale X P A K) : A^2 ≤ K*X := by
  have hm := Nat.mul_le_mul_left A h.smallP
  have hn := h.Klower
  rw [pow_two]
  nlinarith only [hm, hn]

theorem BoxScale.slopes {X P A K : ℕ} (h : BoxScale X P A K) : 2*K ≤ P := by
  have ha : A ≤ X := by have := h.smallX; omega
  have hh := (h.Kupper.trans (Nat.mul_le_mul_right P ha))
  rw [mul_comm X P] at hh
  have := Nat.le_of_mul_le_mul_right hh h.Xpos
  omega

theorem BoxScale.slopes_A {X P A K : ℕ} (h : BoxScale X P A K) : 256*K ≤ A := by
  have hh := h.Kupper.trans (Nat.mul_le_mul_left A h.Pupper)
  rw [show A*(3*X) = (3*A)*X by ring] at hh
  have := Nat.le_of_mul_le_mul_right hh h.Xpos
  omega

theorem no_box_dvd {X P A K n p k a : ℕ} (h : BoxScale X P A K)
    (hn : n ∈ Ico X (2*X)) (hp : p ∈ Ico P (2*P)) (hk : k ∈ Ico K (2*K))
    (ha : a ≤ A) (ha' : A ≤ 32*a) (hprime : IsMP n p) : ¬ a ∣ k*n+p := by
  obtain ⟨_, hn⟩ := mem_Ico.mp hn
  obtain ⟨hp, hp'⟩ := mem_Ico.mp hp
  obtain ⟨_, hk⟩ := mem_Ico.mp hk
  apply no_test_dvd hprime (by have := h.Alarge; omega)
    (by have := h.smallP; have := h.Alarge; omega)
  have h1 : k*n ≤ (2*K)*(2*X) := Nat.mul_le_mul hk.le hn.le
  have h2 := h.Kupper
  have h3 := Nat.mul_le_mul_right P ha'
  have h4 := Nat.mul_le_mul_right P h.Alarge
  have h5 := Nat.mul_le_mul_left a hp
  nlinarith only [h1, h2, h3, h4, h5, hp', h.Ppos]

/-- Any consecutive interval with length (d) hits a prescribed residue for a linear
form with coefficient coprime to (d). -/
theorem hits_dvd {d n p start : ℕ} (hd : 0 < d) (hnd : n.Coprime d) :
    ∃ k ∈ Ico start (start+d), d ∣ k*n+p := by
  letI : NeZero d := ⟨hd.ne'⟩
  let z : ZMod d := -((start*n+p : ℕ) : ZMod d) * (ZMod.unitOfCoprime n hnd).inv
  refine ⟨start+z.val, mem_Ico.mpr ⟨by omega, ?_⟩, ?_⟩
  · have := ZMod.val_lt z
    omega
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val]
    have hunit : (ZMod.unitOfCoprime n hnd).inv * (n : ZMod d) = 1 :=
      (ZMod.unitOfCoprime n hnd).inv_val
    calc
      _ = ((start*n+p : ℕ) : ZMod d) + z * (n : ZMod d) := by push_cast; ring
      _ = 0 := by
        change ((start*n+p : ℕ):ZMod d) +
          (-((start*n+p : ℕ):ZMod d) * (ZMod.unitOfCoprime n hnd).inv) * (n:ZMod d) = 0
        rw [mul_assoc, hunit, mul_one, add_neg_cancel]

/-- The expected contribution from a coprime small prime uses at least half of the
number of full periods predicted by division. -/
theorem count_hits {d n p K : ℕ} (hd : 0 < d) (hnd : n.Coprime d) (hK : 2*d ≤ K) :
    (K : ℝ) / (2*(d : ℝ)) ≤
      (((Ico K (2*K)).filter (fun k ↦ d ∣ k*n+p)).card : ℝ) := by
  choose f hf hfd using fun j : ℕ ↦ hits_dvd (start := K+j*d) (p := p) hd hnd
  have hm : Set.MapsTo f ↑(range (K/d)) ↑((Ico K (2*K)).filter (fun k ↦ d ∣ k*n+p)) := by
    intro j hj
    have hj' := Nat.succ_le_of_lt (mem_range.mp hj)
    have hmul := (Nat.mul_le_mul_right d hj').trans (Nat.div_mul_le_self K d)
    obtain ⟨hf₁, hf₂⟩ := mem_Ico.mp (hf j)
    rw [Nat.succ_mul] at hmul
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hfd j⟩
  have hi : Set.InjOn f ↑(range (K/d)) := by
    intro i hi j hj heq
    have hlt (i j : ℕ) (h : i < j) : f i < f j := by
      have hmul := Nat.mul_le_mul_right d (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at hmul
      have h1 := (mem_Ico.mp (hf i)).2
      have h2 := (mem_Ico.mp (hf j)).1
      omega
    by_contra! hn
    obtain hij | hji := lt_or_gt_of_ne hn
    · exact (hlt _ _ hij).ne heq
    · exact (hlt _ _ hji).ne heq.symm
  have hc := card_le_card_of_injOn f hm hi
  rw [card_range] at hc
  have hc' : (K/d : ℕ) ≤ ((Ico K (2*K)).filter (fun k ↦ d ∣ k*n+p)).card := hc
  have hdiv := Nat.mod_add_div K d
  have hmod := Nat.mod_lt K hd
  have hp : K ≤ 2*d*(K/d) := by
    have hratio : 1 ≤ K/d := (Nat.le_div_iff_mul_le hd).2 (by omega)
    have hprod := Nat.mul_le_mul_left d hratio
    nlinarith only [hdiv, hmod, hprod]
  have hp' : (K : ℝ) ≤ 2*(d : ℝ)*(K/d : ℕ) := by exact_mod_cast hp
  exact ((div_le_iff₀ (by positivity : 0 < 2*(d : ℝ))).2 (by linarith only [hp'])).trans
    (by exact_mod_cast hc')

end ModularPrime451557

open Finset Filter Real
open scoped BigOperators Classical

namespace ModularPrime451557

theorem prime_count_scale :
    ∀ᶠ x : ℝ in atTop,
      log 2 / 2 * x / log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 3 * log 2 * x / log x := by
  have hc := Chebyshev.eventually_primeCounting_le (log_pos (by norm_num : (1:ℝ) < 2))
  have hlog := (isLittleO_log_rpow_atTop (r := 1) (by norm_num)).bound
    (show 0 < log (2:ℝ) / 8 by positivity)
  filter_upwards [eventually_ge_atTop (4:ℝ), hc, hlog] with x hx hupper hsmall
  have hx0 : 0 < x := by linarith
  have hlg : 0 < log x := log_pos (by linarith)
  rw [rpow_one, Real.norm_of_nonneg hlg.le, Real.norm_of_nonneg hx0.le] at hsmall
  have hlog2 := log_pos (show (1:ℝ) < 2 by norm_num)
  constructor
  · apply le_trans _ (Chebyshev.pi_ge' (by linarith : (1:ℝ) < x))
    apply div_le_div_of_nonneg_right _ hlg.le
    have hh : log (x+2) ≤ 2*log x := by
      rw [show (2:ℝ)*log x = log (x^2) by rw [log_pow]; norm_num]
      exact log_le_log (by positivity) (by nlinarith [sq_nonneg (x-2)] : x+2 ≤ x^2)
    have hmul := mul_le_mul_of_nonneg_left hx hlog2.le
    nlinarith only [hsmall,hh,hmul]
  · have htwo : log (4:ℝ) = 2*log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
      norm_num
    rw [htwo] at hupper
    convert hupper using 1 <;> ring

noncomputable def realPrimeBand (x : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊x⌋₊).filter fun q ↦ x/32 < (q : ℝ)

theorem mem_realPrimeBand {x : ℝ} (hx : 0 ≤ x) (q : ℕ) :
    q ∈ realPrimeBand x ↔ q.Prime ∧ x/32 < (q : ℝ) ∧ (q : ℝ) ≤ x := by
  simp only [realPrimeBand, mem_filter, Nat.mem_primesLE, Nat.le_floor_iff hx]
  tauto

theorem prime_band_mass : ∀ᶠ x : ℝ in atTop,
    (log 2 / 4) / log x ≤ ∑ q ∈ realPrimeBand x, (1 : ℝ)/q ∧
    (∑ q ∈ realPrimeBand x, (1 : ℝ)/q) ≤ (96 * log 2) / log x := by
  have hsmall : Tendsto (fun x : ℝ ↦ x/32) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [eventually_ge_atTop (1024:ℝ), prime_count_scale, hsmall.eventually prime_count_scale]
    with x hx hpi hpi'
  have hx0 : 0 < x := by linarith
  have hlg : 0 < log x := log_pos (by linarith)
  have hx32 : 0 < x / 32 := by positivity
  have hlg' : 0 < log (x/32) := log_pos (by linarith)
  have hlog : log x ≤ 2 * log (x/32) := by
    rw [show (2:ℝ)*log (x/32) = log ((x/32)^2) by rw [log_pow]; norm_num]
    exact log_le_log hx0 (by nlinarith [mul_nonneg (show 0 ≤ x by positivity) (show 0 ≤ x-1024 by linarith)] :
      x ≤ (x/32)^2)
  have hlog2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hcount : ((realPrimeBand x).card : ℝ) +
      (Nat.primeCounting ⌊x/32⌋₊ : ℝ) = Nat.primeCounting ⌊x⌋₊ := by
    have heq : (Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦ ¬ x/32 < (q : ℝ)) =
        Nat.primesLE ⌊x/32⌋₊ := by
      ext q
      simp only [mem_filter, Nat.mem_primesLE, Nat.le_floor_iff hx0.le, Nat.le_floor_iff hx32.le, not_lt]
      exact ⟨fun h ↦ ⟨h.2,h.1.2⟩, fun h ↦ ⟨⟨by linarith only [h.1,hx0],h.2⟩,h.1⟩⟩
    have hh := card_filter_add_card_filter_not (s := Nat.primesLE ⌊x⌋₊) (fun q : ℕ ↦ x/32 < (q : ℝ))
    rw [heq,Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at hh
    exact_mod_cast hh
  have hpi32 : (Nat.primeCounting ⌊x/32⌋₊ : ℝ) ≤ (3*log 2/16) * x / log x := by
    refine hpi'.2.trans ?_
    have hh : (log x)⁻¹ * 2 ≥ (log (x/32))⁻¹ := by
      rw [inv_mul_eq_div, ge_iff_le, inv_eq_one_div]
      exact (div_le_div_iff₀ hlg' hlg).2 (by linarith only [hlog])
    have H := mul_le_mul_of_nonneg_left hh (show 0 ≤ 3*log 2*(x/32) by positivity)
    convert H using 1 <;> field_simp <;> ring
  have hlower : (log 2 / 4) * x / log x ≤ ((realPrimeBand x).card : ℝ) := by
    have H := mul_nonneg hlog2.le (show 0 ≤ x/log x by positivity)
    have h' := hpi.1
    ring_nf at hcount hpi32 h' ⊢ H
    linarith only [hcount,hpi32,h',H]
  constructor
  · calc
      (log 2 / 4) / log x = ((log 2 / 4) * x / log x) * (1/x) := by field_simp
      _ ≤ ((realPrimeBand x).card : ℝ) * (1/x) :=
        mul_le_mul_of_nonneg_right hlower (by positivity)
      _ = ∑ q ∈ realPrimeBand x, (1 : ℝ)/x := by simp [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun q hq ↦ by
        have hh := (mem_realPrimeBand hx0.le q).mp hq
        exact one_div_le_one_div_of_le (by exact_mod_cast hh.1.pos) hh.2.2
  · have hcard : ((realPrimeBand x).card : ℝ) ≤
        (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
      have : 0 ≤ (Nat.primeCounting ⌊x/32⌋₊ : ℝ) := by positivity
      linarith only [hcount,this]
    calc
      _ ≤ ∑ q ∈ realPrimeBand x, (32:ℝ)/x := sum_le_sum fun q hq ↦ by
        have hq' := (mem_realPrimeBand hx0.le q).mp hq
        rw [div_le_div_iff₀ (by exact_mod_cast hq'.1.pos : 0 < (q:ℝ)) hx0]
        linarith only [hq'.2.1]
      _ = ((realPrimeBand x).card : ℝ) * (32/x) := by simp [sum_const,nsmul_eq_mul]
      _ ≤ (3*log 2*x/log x)*(32/x) :=
        mul_le_mul_of_nonneg_right (hcard.trans hpi.2) (by positivity)
      _ = _ := by field_simp; ring

theorem primes_large_mass (T : ℝ) :
    ∃ D : Finset ℕ, (∀ d ∈ D, d.Prime ∧ 5 ≤ d) ∧ T < ∑ d ∈ D, (1:ℝ)/d := by
  by_contra! H
  apply not_summable_one_div_on_primes
  refine summable_of_sum_le (c := T + 5) (fun n ↦ ?_) fun s ↦ ?_
  · apply Set.indicator_nonneg
    intro n _
    positivity
  · simp only [Set.indicator_apply, Set.mem_setOf_eq, ← sum_filter]
    let s' := s.filter fun n : ℕ ↦ n.Prime
    let D := s'.filter fun n ↦ 5 ≤ n
    let E := s'.filter fun n ↦ ¬ 5 ≤ n
    change ∑ n ∈ s', (1:ℝ)/n ≤ T + 5
    rw [← sum_filter_add_sum_filter_not s' (fun n ↦ 5 ≤ n)]
    apply add_le_add (H D (fun d hd ↦ ⟨(mem_filter.mp (mem_filter.mp hd).1).2, (mem_filter.mp hd).2⟩))
    have hE : E ⊆ range 5 := fun d hd ↦ mem_range.mpr (by have := (mem_filter.mp hd).2; omega)
    calc
      _ ≤ ∑ d ∈ E, (1:ℝ) := sum_le_sum fun d hd ↦ by
        apply div_le_one_of_le₀
        · have hprime := (mem_filter.mp (mem_filter.mp hd).1).2
          exact_mod_cast hprime.one_lt.le
        · positivity
      _ ≤ ∑ d ∈ range 5, (1:ℝ) := sum_le_sum_of_subset_of_nonneg hE (by intros; positivity)
      _ = _ := by simp

end ModularPrime451557

open Finset
open scoped BigOperators Classical

namespace ModularPrime451557

structure RawFrac where
  d : ℕ
  q : ℕ
  r : ℕ
  deriving DecidableEq

namespace RawFrac

theorem eq_of_fields {i j : RawFrac} (hd : i.d = j.d) (hq : i.q = j.q) (hr : i.r = j.r) :
    i = j := by
  cases i
  cases j
  simp_all

def a (i : RawFrac) : ℕ := i.d*i.q

noncomputable def beta (i : RawFrac) : ℝ := (i.r : ℝ)/i.a

noncomputable def weight (i : RawFrac) : ℝ := 1/(i.a : ℝ)

theorem weight_nonneg (i : RawFrac) : 0 ≤ i.weight := by
  unfold weight
  positivity

end RawFrac

def primesIn (A B d : ℕ) : Finset ℕ :=
  (A.primesLE).filter fun q ↦ B < q ∧ d*q ≤ A ∧ A < 32*(d*q)

theorem mem_primesIn {A B d q : ℕ} :
    q ∈ primesIn A B d ↔ q.Prime ∧ B < q ∧ d*q ≤ A ∧ A < 32*(d*q) ∧ q ≤ A := by
  simp only [primesIn, mem_filter, Nat.mem_primesLE]
  tauto

def rawFracs (D : Finset ℕ) (A B : ℕ) : Finset RawFrac :=
  D.biUnion fun d ↦ (primesIn A B d).biUnion fun q ↦
    ((range (d*q)).filter fun r ↦ ¬ q ∣ r).image fun r ↦ ⟨d,q,r⟩

theorem mem_rawFracs {D : Finset ℕ} {A B : ℕ} {i : RawFrac} :
    i ∈ rawFracs D A B ↔
      i.d ∈ D ∧ i.q ∈ primesIn A B i.d ∧ i.r < i.a ∧ ¬ i.q ∣ i.r := by
  rcases i with ⟨d,q,r⟩
  simp only [rawFracs, mem_biUnion, mem_image, mem_filter, mem_range, RawFrac.mk.injEq, RawFrac.a]
  constructor
  · rintro ⟨d', hd', q', hq', r', ⟨hr', hnd'⟩, rfl, rfl, rfl⟩
    exact ⟨hd',hq',hr',hnd'⟩
  · rintro ⟨hd,hq,hr,hnd⟩
    exact ⟨d,hd,q,hq,r,⟨hr,hnd⟩,rfl,rfl,rfl⟩

theorem sum_rawFracs {M : Type*} [AddCommMonoid M] (D : Finset ℕ) (A B : ℕ) (f : RawFrac → M) :
    ∑ i ∈ rawFracs D A B, f i =
      ∑ d ∈ D, ∑ q ∈ primesIn A B d,
        ∑ r ∈ (range (d*q)).filter (fun r ↦ ¬ q ∣ r), f ⟨d,q,r⟩ := by
  unfold rawFracs
  rw [sum_biUnion]
  · refine sum_congr rfl fun d hd ↦ ?_
    rw [sum_biUnion]
    · refine sum_congr rfl fun q hq ↦ ?_
      exact sum_image fun r _ s _ h ↦ congrArg RawFrac.r h
    · intro q hq q' hq' hne
      apply disjoint_left.mpr
      rintro i hi hi'
      obtain ⟨r,_,rfl⟩ := mem_image.mp hi
      obtain ⟨r',_,hh⟩ := mem_image.mp hi'
      exact hne (congrArg RawFrac.q hh).symm
  · intro d hd e he hne
    apply disjoint_left.mpr
    rintro i hi hi'
    obtain ⟨q,_,h⟩ := mem_biUnion.mp hi
    obtain ⟨r,_,rfl⟩ := mem_image.mp h
    obtain ⟨q',_,h'⟩ := mem_biUnion.mp hi'
    obtain ⟨r',_,hh⟩ := mem_image.mp h'
    exact hne (congrArg RawFrac.d hh).symm

variable {D : Finset ℕ} {A B : ℕ} {i j : RawFrac}

theorem raw_den_bounds (hi : i ∈ rawFracs D A B) :
    0 < i.a ∧ i.a ≤ A ∧ A ≤ 32*i.a ∧ 0 < i.r ∧ i.r < i.a := by
  obtain ⟨_, hq, hr, hqr⟩ := mem_rawFracs.mp hi
  obtain ⟨_,_,ha,hA,_⟩ := mem_primesIn.mp hq
  have hr₀ : 0 < i.r := Nat.pos_of_ne_zero (fun h ↦ hqr (by rw [h]; exact dvd_zero _))
  exact ⟨hr₀.trans hr, ha, hA.le, hr₀, hr⟩

theorem raw_beta_bounds (hi : i ∈ rawFracs D A B) :
    1/(A : ℝ) ≤ i.beta ∧ i.beta ≤ 1 - 1/(A : ℝ) := by
  obtain ⟨ha, haA, _, hr, hra⟩ := raw_den_bounds hi
  have hapos : 0 < (i.a : ℝ) := by exact_mod_cast ha
  have h1 : 1/(A : ℝ) ≤ 1/(i.a : ℝ) :=
    one_div_le_one_div_of_le hapos (by exact_mod_cast haA)
  have hrr : (1:ℝ) ≤ i.r := by exact_mod_cast hr
  have hr₂ : (i.r : ℝ) ≤ i.a - 1 := by
    have h := Nat.succ_le_of_lt hra
    exact (le_sub_iff_add_le).mpr (by exact_mod_cast h)
  constructor
  · exact h1.trans (div_le_div_of_nonneg_right hrr hapos.le)
  · unfold RawFrac.beta
    have hh : (i.r : ℝ) / i.a ≤ (i.a - 1) / (i.a : ℝ) :=
      div_le_div_of_nonneg_right hr₂ hapos.le
    rw [sub_div, div_self hapos.ne'] at hh
    linarith only [hh,h1]

theorem raw_cross_eq (hi : i ∈ rawFracs D A B) (hj : j ∈ rawFracs D A B)
    (h : i.beta = j.beta) : i.r*j.a = j.r*i.a := by
  have hi₀ : (i.a : ℝ) ≠ 0 := by exact_mod_cast (raw_den_bounds hi).1.ne'
  have hj₀ : (j.a : ℝ) ≠ 0 := by exact_mod_cast (raw_den_bounds hj).1.ne'
  have hh := (div_eq_div_iff hi₀ hj₀).mp h
  exact_mod_cast hh

theorem raw_prime_eq (hD : ∀ d ∈ D, d ≤ B) (hi : i ∈ rawFracs D A B) (hj : j ∈ rawFracs D A B)
    (h : i.beta = j.beta) : i.q = j.q := by
  have hn := raw_cross_eq hi hj h
  obtain ⟨_, hiq, _, hnd⟩ := mem_rawFracs.mp hi
  obtain ⟨hjd, hjq, _, _⟩ := mem_rawFracs.mp hj
  obtain ⟨hip, hiB, _, _, _⟩ := mem_primesIn.mp hiq
  obtain ⟨hjp, _,_,_,_⟩ := mem_primesIn.mp hjq
  have hd : i.q ∣ i.r*j.a := by
    rw [hn, RawFrac.a]
    exact (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  have hdj : i.q ∣ j.a := ((hip.dvd_mul).mp hd).resolve_left hnd
  have hqj : i.q ∣ j.q := ((hip.dvd_mul).mp hdj).resolve_left fun hd' ↦ by
    have hjdpos : 0 < j.d := by
      by_contra! h
      have hh : j.d = 0 := by omega
      simp [RawFrac.a, hh] at *
    exact (not_le_of_gt ((hD _ hjd).trans_lt hiB)) (Nat.le_of_dvd hjdpos hd')
  exact (Nat.prime_dvd_prime_iff_eq hip hjp).mp hqj

theorem raw_d_beta_inj (hD : ∀ d ∈ D, d ≤ B) (hi : i ∈ rawFracs D A B) (hj : j ∈ rawFracs D A B)
    (hd : i.d = j.d) (h : i.beta = j.beta) : i = j := by
  have hq := raw_prime_eq hD hi hj h
  have hn := raw_cross_eq hi hj h
  have ha : i.a = j.a := by simp only [RawFrac.a,hd,hq]
  rw [← ha] at hn
  have hr := Nat.eq_of_mul_eq_mul_right (raw_den_bounds hi).1 hn
  cases i
  cases j
  simp_all

theorem raw_image_spacing {β γ : ℝ} (hi : β ∈ (rawFracs D A B).image RawFrac.beta)
    (hj : γ ∈ (rawFracs D A B).image RawFrac.beta) (h : β ≠ γ) :
    1 ≤ |β-γ| *(A : ℝ)^2 := by
  obtain ⟨i,hif,rfl⟩ := mem_image.mp hi
  obtain ⟨j,hjf,rfl⟩ := mem_image.mp hj
  obtain ⟨hia,hiA,_⟩ := raw_den_bounds hif
  obtain ⟨hja,hjA,_⟩ := raw_den_bounds hjf
  exact fraction_spacing hia hja hiA hjA h

noncomputable def collision (X P : ℕ) (S : Finset RawFrac) (k l : ℕ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, if closeF X P k l i.beta j.beta then i.weight*j.weight else 0

theorem collision_nonneg (X P : ℕ) (S : Finset RawFrac) (k l : ℕ) :
    0 ≤ collision X P S k l := by
  apply sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ ?_
  split_ifs <;> first | exact mul_nonneg i.weight_nonneg j.weight_nonneg | exact le_rfl

end ModularPrime451557

open Finset
open scoped BigOperators Classical

namespace ModularPrime451557

theorem close_refl {X P : ℝ} (hX : 0 < X) (hP : 0 < P) (k : ℕ) (β : ℝ) :
    closeF X P k k β β := by
  constructor
  · rw [sub_self,abs_zero]
    positivity
  · refine ⟨0,?_⟩
    simp only [sub_self,Int.cast_zero,sub_zero,abs_zero]
    positivity

theorem close_unique {X P A K k l : ℕ} (h : BoxScale X P A K) (hl : l ∈ Ico K (2*K))
    {B : Finset ℝ} (hsep : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → 1 ≤ |i-j| *(A : ℝ)^2)
    {β γ γ' : ℝ} (hγ : γ ∈ B) (hγ' : γ' ∈ B)
    (hclose : closeF X P k l β γ) (hclose' : closeF X P k l β γ') : γ = γ' := by
  have hX : (1:ℝ) ≤ X := by exact_mod_cast h.Xpos
  have hP : (1:ℝ) ≤ P := by exact_mod_cast h.Ppos
  have hA : 0 < (A:ℝ) := by exact_mod_cast (show 0 < A by have := h.Alarge; omega)
  have hl₁ := (mem_Ico.mp hl).1
  have hl₀ := h.Kpos.trans_le hl₁
  have hlP : (l:ℝ) ≤ P := by exact_mod_cast ((mem_Ico.mp hl).2.le.trans h.slopes)
  have hscale : (A:ℝ)^2 ≤ (l:ℝ)*X := by
    exact_mod_cast (h.scale.trans (Nat.mul_le_mul_right X hl₁))
  exact card_le_one_iff.mp (close_neighbors β B hX hP hA hl₀ hlP hscale hsep)
    (mem_filter.mpr ⟨hγ,hclose⟩) (mem_filter.mpr ⟨hγ',hclose'⟩)

theorem close_same_slope {X P A K k : ℕ} (h : BoxScale X P A K) (hk : k ∈ Ico K (2*K))
    {B : Finset ℝ} (hsep : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → 1 ≤ |i-j| *(A : ℝ)^2)
    {β γ : ℝ} (hβ : β ∈ B) (hγ : γ ∈ B) (hc : closeF X P k k β γ) : β = γ :=
  close_unique h hk hsep hβ hγ
    (close_refl (by exact_mod_cast h.Xpos) (by exact_mod_cast h.Ppos) k β) hc

theorem close_root {X P A K k l : ℕ} (h : BoxScale X P A K) (hl : l ∈ Ico K (2*K))
    {β γ : ℝ} (hc : closeF X P k l β γ) :
    ∃ z : ℤ, |(((k : ℤ)-l).natAbs : ℝ)*β-z| ≤ (A:ℝ)/X := by
  obtain ⟨hp,z,hz⟩ := hc
  have hX : 0 < (X:ℝ) := by exact_mod_cast h.Xpos
  have hP : 0 < (P:ℝ) := by exact_mod_cast h.Ppos
  have hA : (1:ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by have := h.Alarge; omega)
  have hupper : (1024:ℝ)*K*X ≤ A*P := by exact_mod_cast h.Kupper
  have hl₂ : (l:ℝ) ≤ 2*K := by exact_mod_cast (mem_Ico.mp hl).2.le
  have ht : (l:ℝ) * (1/(32*(P:ℝ))) ≤ (A:ℝ)/(32*X) := by
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have hm := mul_le_mul_of_nonneg_right hl₂ hX.le
    nlinarith only [hupper,hm,show 0 ≤ (K:ℝ)*X by positivity]
  have hz' : |((k:ℝ)-l)*β-z| ≤ (A:ℝ)/X := calc
    _ ≤ |(k:ℝ)*β-(l:ℝ)*γ-z| + (l:ℝ)*|β-γ| := by
      rw [show ((k:ℝ)-l)*β-z = ((k:ℝ)*β-(l:ℝ)*γ-z) - (l:ℝ)*(β-γ) by ring]
      simpa only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) l)] using
        abs_sub ((k:ℝ)*β-(l:ℝ)*γ-z) ((l:ℝ)*(β-γ))
    _ ≤ 1/(32*(X:ℝ))+(A:ℝ)/(32*X) :=
      add_le_add hz.le ((mul_le_mul_of_nonneg_left hp.le (Nat.cast_nonneg _)).trans ht)
    _ ≤ _ := by
      rw [show (1:ℝ)/(32*X)+A/(32*X) = (1+A)/(32*X) by ring,
        div_le_div_iff₀ (by positivity) hX]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hA) hX.le, hX]
  have habs : (((k : ℤ)-l).natAbs : ℝ) = |(k:ℝ)-l| := by
    rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  rw [habs]
  by_cases hkl : (l : ℝ) ≤ k
  · exact ⟨z, by rwa [abs_of_nonneg (sub_nonneg.mpr hkl)]⟩
  · refine ⟨-z,?_⟩
    push_cast
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hkl)),
      show -((k:ℝ)-l)*β - -(z:ℝ) = -(((k:ℝ)-l)*β-z) by ring,abs_neg]
    exact hz'

/-- The fractions near a rational grid have bounded occupancy, including when
the grid intersects the endpoints of the unit interval. -/
theorem count_near_roots (F : Finset ℝ) {A R : ℝ} (hA : 0 < A) (hR : 0 ≤ R) (hR' : R < 1)
    (hF : ∀ x ∈ F, x ∈ Set.Icc (0:ℝ) 1)
    (hsep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → 1 ≤ |i-j| *A^2)
    {h : ℕ} (hh : 0 < h) :
    (((F.filter fun β ↦ ∃ z : ℤ, |(h:ℝ)*β-z| ≤ R).card : ℕ) : ℝ) ≤ 2*(h:ℝ)+4*R*A^2 := by
  let Z := Icc (0:ℤ) (h:ℤ)
  let G := fun z : ℤ ↦ F.filter fun β ↦ |(h:ℝ)*β-z| ≤ R
  have hh₀ : 0 < (h:ℝ) := by exact_mod_cast hh
  have hsub : (F.filter fun β ↦ ∃ z : ℤ, |(h:ℝ)*β-z| ≤ R) ⊆ Z.biUnion G := by
    intro β hb
    obtain ⟨hβ,z,hz⟩ := mem_filter.mp hb
    refine mem_biUnion.mpr ⟨z, ?_, mem_filter.mpr ⟨hβ,hz⟩⟩
    obtain ⟨hβ₁,hβ₂⟩ := hF _ hβ
    rw [abs_le] at hz
    have hz₁ : -1 < (z:ℝ) := by nlinarith only [hz.2,hR',mul_nonneg hh₀.le hβ₁]
    have hz₂ : (z:ℝ) < (h:ℝ)+1 := by nlinarith only [hz.1,hR',mul_le_mul_of_nonneg_left hβ₂ hh₀.le]
    change z ∈ Icc (0:ℤ) (h:ℤ)
    refine mem_Icc.mpr ⟨?_,?_⟩
    · have hz' : (-1:ℤ) < z := by exact_mod_cast hz₁
      omega
    · have hz' : z < (h:ℤ)+1 := by exact_mod_cast hz₂
      omega
  have H (z : ℤ) : ((G z).card : ℝ) ≤ 2*R/(h:ℝ)*A^2+1 := by
    have hzord : ((z:ℝ)-R)/(h:ℝ) ≤ ((z:ℝ)+R)/(h:ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hR]) hh₀.le
    have hsub' : ∀ x ∈ G z, id x ∈ Set.Icc (((z:ℝ)-R)/h) (((z:ℝ)+R)/h) := by
      intro x hx
      have hx' := (mem_filter.mp hx).2
      rw [abs_le] at hx'
      exact ⟨(div_le_iff₀ hh₀).mpr (by dsimp; linarith only [hx'.1]),
        (le_div_iff₀ hh₀).mpr (by dsimp; linarith only [hx'.2])⟩
    refine (card_spaced (G z) id (pow_pos hA _) hzord hsub'
      (fun i hi j hj hij ↦ hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij)).trans_eq ?_
    ring
  have hZ : Z.card = h+1 := by
    dsimp [Z]
    rw [Int.card_Icc]
    simp
  have hsz : (((Z.biUnion G).card : ℕ) : ℝ) ≤ ∑ z ∈ Z, ((G z).card : ℝ) := by
    exact_mod_cast card_biUnion_le
  calc
    _ ≤ ((Z.biUnion G).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ z ∈ Z, ((G z).card : ℝ) := hsz
    _ ≤ ∑ z ∈ Z, (2*R/(h:ℝ)*A^2+1) := sum_le_sum fun z _ ↦ H z
    _ = ((h:ℝ)+1)*(2*R/(h:ℝ)*A^2+1) := by simp [hZ,nsmul_eq_mul]; ring
    _ ≤ 2*(h:ℝ)+4*R*A^2 := by
      have hh₁ : (1:ℝ) ≤ h := by exact_mod_cast hh
      have hratio : ((h:ℝ)+1)/(h:ℝ) ≤ 2 := (div_le_iff₀ hh₀).2 (by linarith only [hh₁])
      have hm := mul_le_mul_of_nonneg_right hratio (show 0 ≤ 2*R*A^2 by positivity)
      rw [show ((h:ℝ)+1)*(2*R/(h:ℝ)*A^2+1) = ((h:ℝ)+1)/(h:ℝ)*(2*R*A^2)+((h:ℝ)+1) by ring]
      linarith only [hm,hh₁]

end ModularPrime451557

open Finset
open scoped BigOperators Classical

namespace ModularPrime451557

noncomputable section

def expected (D : Finset ℕ) (A B K n p : ℕ) : ℝ :=
  ∑ k ∈ slopes K, ∑ d ∈ D, ∑ q ∈ primesIn A B d, if d∣k*n+p then 1/(q:ℝ) else 0

def hits (D : Finset ℕ) (A B K n p : ℕ) : ℝ :=
  ∑ k ∈ slopes K, ∑ d ∈ D, ∑ q ∈ primesIn A B d, if d*q∣k*n+p then 1 else 0

private theorem near_real_of_nat {L M X a b : ℕ} (hL₀ : 0 < L) (hX : 0 < X)
    (hL : L = 32*X*M) (h : nearZ M ((a:ZMod L)-(b:ZMod L))) :
    ∃ z : ℤ, |(a:ℝ)/(L:ℝ)-(b:ℝ)/(L:ℝ)-z| < 1/(32*(X:ℝ)) := by
  obtain ⟨t,ht,heq⟩ := h
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub t ((a:ℤ)-b) L).mp (by
    simpa only [Int.cast_sub,Int.cast_natCast] using heq)
  obtain ⟨z,hz⟩ := hdvd
  refine ⟨z,?_⟩
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL₀
  have hm : 0 < M := by
    by_contra! H
    have : M = 0 := by omega
    simp [this] at hL
    omega
  have hr : (a:ℝ)-(b:ℝ)-(t:ℝ)=(L:ℝ)*(z:ℝ) := by exact_mod_cast hz
  rw [show (a:ℝ)/(L:ℝ)-(b:ℝ)/(L:ℝ)-(z:ℝ)=(t:ℝ)/(L:ℝ) by
    apply (eq_div_iff hl.ne').2
    field_simp
    linarith only [hr],
    abs_div,abs_of_pos hl,div_lt_iff₀ hl]
  have hL' : (L:ℝ)=32*(X:ℝ)*(M:ℝ) := by exact_mod_cast hL
  rw [hL',show (1:ℝ)/(32*X)*(32*X*M)=M by field_simp]
  exact_mod_cast ht

private def natFreq (L : ℕ) (i : RawFrac) := i.r*(L/i.a)

private theorem natFreq_div {D : Finset ℕ} {A B L : ℕ} {i : RawFrac} (hi : i ∈ rawFracs D A B)
    (hL : 0 < L) (hdvd : i.a ∣ L) : (natFreq L i : ℝ)/(L:ℝ)=i.beta := by
  have hm : (i.a:ℝ)*(L/i.a:ℕ)=(L:ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
  have ha : (i.a:ℝ) ≠ 0 := by exact_mod_cast (raw_den_bounds hi).1.ne'
  have hL' : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  unfold natFreq RawFrac.beta
  rw [Nat.cast_mul]
  apply (div_eq_div_iff hL' ha).2
  linear_combination (i.r:ℝ)*hm

private theorem close_of_near {D : Finset ℕ} {X P A B K L M N k l : ℕ} {i j : RawFrac}
    (hb : BoxScale X P A K) (hi : i ∈ rawFracs D A B) (hj : j ∈ rawFracs D A B)
    (hL₀ : 0 < L) (hXL : L=32*X*M) (hPL : L=32*P*N) (hdi : i.a∣L) (hdj : j.a∣L)
    (hn : nearZ M (((k*natFreq L i:ℕ):ZMod L)-((l*natFreq L j:ℕ):ZMod L)))
    (hp : nearZ N ((natFreq L i : ZMod L)-(natFreq L j : ZMod L))) :
    closeF X P k l i.beta j.beta := by
  obtain ⟨z,hz⟩ := near_real_of_nat hL₀ hb.Xpos hXL hn
  obtain ⟨w,hw⟩ := near_real_of_nat hL₀ hb.Ppos hPL hp
  have hi₀ := natFreq_div hi hL₀ hdi
  have hj₀ := natFreq_div hj hL₀ hdj
  rw [Nat.cast_mul,Nat.cast_mul,mul_div_assoc,mul_div_assoc,hi₀,hj₀] at hz
  rw [hi₀,hj₀] at hw
  have hA : 0 < (A:ℝ) := by exact_mod_cast (show 0 < A by have := hb.Alarge; omega)
  have hP : 0 < (P:ℝ) := by exact_mod_cast hb.Ppos
  obtain ⟨hil,hiu⟩ := raw_beta_bounds hi
  obtain ⟨hjl,hju⟩ := raw_beta_bounds hj
  have hd : |i.beta-j.beta| ≤ 1-2/(A:ℝ) := by
    rw [abs_le]
    ring_nf at hil hiu hjl hju ⊢
    exact ⟨by linarith only [hil,hju],by linarith only [hiu,hjl]⟩
  have hbound : 1/(32*(P:ℝ)) ≤ 2/(A:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hp' : (4096:ℝ)*A ≤ P := by exact_mod_cast hb.smallP
    linarith only [hp',hA.le]
  have hws : |(w:ℝ)| < 1 := calc
    _ = |(i.beta-j.beta)-(i.beta-j.beta-(w:ℝ))| := congrArg abs (by ring)
    _ ≤ |i.beta-j.beta| + |i.beta-j.beta-(w:ℝ)| := abs_sub _ _
    _ < (1-2/(A:ℝ)) + 2/(A:ℝ) := add_lt_add_of_le_of_lt hd (hw.trans_le hbound)
    _ = 1 := by ring
  have hwi : |w| < (1:ℤ) := by exact_mod_cast hws
  have hw₀ : w = 0 := by rw [abs_lt] at hwi; omega
  exact ⟨by simpa only [hw₀,Int.cast_zero,sub_zero] using hw,⟨z,hz⟩⟩

theorem rect_second_moment {D : Finset ℕ} {X P A B K : ℕ} (hb : BoxScale X P A K)
    (hD : ∀ d ∈ D, 0 < d) :
    ∑ np ∈ Ico X (2*X) ×ˢ Ico P (2*P), (hits D A B K np.1 np.2 - expected D A B K np.1 np.2)^2 ≤
      (16384*(X:ℝ)*(P:ℝ)) *
        ∑ k ∈ slopes K, ∑ l ∈ slopes K, collision X P (rawFracs D A B) k l := by
  let L := 32*X*P*A.factorial
  let M := P*A.factorial
  let N := X*A.factorial
  have hL₀ : 0 < L := by
    have hX := hb.Xpos
    have hP := hb.Ppos
    dsimp [L]
    positivity
  letI : NeZero L := ⟨hL₀.ne'⟩
  let S := rawFracs D A B
  let T := slopes K ×ˢ S
  let c : ℕ × RawFrac → ℝ := fun i ↦ i.2.weight
  let u : ℕ × RawFrac → ZMod L := fun i ↦ ((i.1*natFreq L i.2:ℕ):ZMod L)
  let v : ℕ × RawFrac → ZMod L := fun i ↦ (natFreq L i.2:ZMod L)
  have hXL : L=32*X*M := by dsimp [L,M]; ring
  have hPL : L=32*P*N := by dsimp [L,N]; ring
  have hh : ∀ a : ℕ, 0 < a → a ≤ A → a∣L := by
    intro a ha ha'
    exact (Nat.dvd_factorial ha ha').trans (dvd_mul_left _ _)
  have hf (n p : ℕ) : charPoly T c u v (n:ZMod L) (p:ZMod L) =
      ((hits D A B K n p - expected D A B K n p : ℝ):ℂ) := by
    simp only [charPoly,T,sum_product,S,sum_rawFracs]
    simp only [hits,expected,Complex.ofReal_sub,Complex.ofReal_sum,← sum_sub_distrib]
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun d hd ↦ sum_congr rfl fun q hq ↦ ?_
    obtain ⟨hq',_,ha,_,_⟩ := mem_primesIn.mp hq
    have hL : d*q∣L := hh _ (Nat.mul_pos (hD _ hd) hq'.pos) ha
    simp only [apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,
      Complex.ofReal_div,Complex.ofReal_natCast]
    rw [← centered_expansion (hD _ hd) hq'.pos hL (k*n+p)]
    refine sum_congr rfl fun r _ ↦ ?_
    simp only [c,u,v,RawFrac.weight,natFreq,RawFrac.a]
    congr 2
    push_cast
    ring
  have hf' (n p : ℕ) : Complex.normSq (charPoly T c u v (n:ZMod L) (p:ZMod L)) =
      (hits D A B K n p - expected D A B K n p)^2 := by rw [hf,Complex.normSq_ofReal]; ring
  have hW := window_bound T c u v (fun i _ ↦ i.2.weight_nonneg) hXL hPL
  simp_rw [hf'] at hW
  refine hW.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc
    _ ≤ ∑ i ∈ T, ∑ j ∈ T, if closeF X P i.1 j.1 i.2.beta j.2.beta then c i*c j else 0 := by
      refine sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ ?_
      by_cases hn : nearZ M (u i-u j) ∧ nearZ N (v i-v j)
      · have hi' := (mem_product.mp hi).2
        have hj' := (mem_product.mp hj).2
        have hid := raw_den_bounds hi'
        have hjd := raw_den_bounds hj'
        have hc := close_of_near hb hi' hj' hL₀ hXL hPL
          (hh _ hid.1 hid.2.1) (hh _ hjd.1 hjd.2.1) hn.1 hn.2
        simp [hn,hc]
      · simp only [hn,if_false]
        split_ifs <;> first | exact mul_nonneg i.2.weight_nonneg j.2.weight_nonneg | exact le_rfl
    _ = _ := by
      simp only [T,sum_product,collision,c]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [sum_comm]

theorem hits_eq_zero {D : Finset ℕ} {X P A B K n p : ℕ} (hb : BoxScale X P A K)
    (hn : n ∈ Ico X (2*X)) (hp : p ∈ Ico P (2*P)) (hm : IsMP n p) :
    hits D A B K n p = 0 := by
  apply sum_eq_zero fun k hk ↦ sum_eq_zero fun d hd ↦ sum_eq_zero fun q hq ↦ ?_
  obtain ⟨_,_,ha,hA,_⟩ := mem_primesIn.mp hq
  simp [no_box_dvd hb hn hp hk ha hA.le hm]

end
end ModularPrime451557

open Finset
open scoped BigOperators Classical

namespace ModularPrime451557

noncomputable section

def closePairs (X P : ℕ) (S : Finset RawFrac) (k l : ℕ) : Finset (RawFrac × RawFrac) :=
  (S ×ˢ S).filter (fun ij ↦ closeF X P k l ij.1.beta ij.2.beta)

theorem collision_eq_pairs (X P : ℕ) (S : Finset RawFrac) (k l : ℕ) :
    collision X P S k l = ∑ ij ∈ closePairs X P S k l, ij.1.weight*ij.2.weight := by
  simp only [closePairs,sum_filter,sum_product,collision]

theorem raw_weight_bound {D : Finset ℕ} {A B : ℕ} {i : RawFrac}
    (hi : i ∈ rawFracs D A B) : i.weight ≤ 32 / (A:ℝ) := by
  obtain ⟨hia,hiA,hA,_,_⟩ := raw_den_bounds hi
  have hapos : 0 < (i.a:ℝ) := by exact_mod_cast hia
  have hApos : 0 < (A:ℝ) := by exact_mod_cast (hia.trans_le hiA)
  rw [RawFrac.weight,div_le_div_iff₀ hapos hApos,one_mul]
  exact_mod_cast hA

theorem collision_le_card {X P A B k l : ℕ} {D : Finset ℕ} :
    collision X P (rawFracs D A B) k l ≤
      ((closePairs X P (rawFracs D A B) k l).card:ℝ)*(32/(A:ℝ))^2 := by
  rw [collision_eq_pairs,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun ij hij ↦ ?_
  obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hij).1
  rw [pow_two]
  exact mul_le_mul (raw_weight_bound hi) (raw_weight_bound hj) ij.2.weight_nonneg (by positivity)

theorem collision_off_near {X P A B K k l : ℕ} {D : Finset ℕ} (hb : BoxScale X P A K)
    (hD : ∀ d ∈ D, d ≤ B) (hk : k ∈ slopes K) (hl : l ∈ slopes K) (hne : k ≠ l) :
    collision X P (rawFracs D A B) k l ≤
      (D.card:ℝ)^2*(4*(K:ℝ)+4*(A:ℝ)^3/X)*(32/(A:ℝ))^2 := by
  let S := rawFracs D A B
  let F := S.image RawFrac.beta
  let h := ((k:ℤ)-l).natAbs
  let R := (A:ℝ)/X
  let G := F.filter (fun β ↦ ∃ z : ℤ, |(h:ℝ)*β-z| ≤ R)
  let T := closePairs X P S k l
  have hA : 0 < (A:ℝ) := by exact_mod_cast (show 0 < A by have := hb.Alarge; omega)
  have hX : 0 < (X:ℝ) := by exact_mod_cast hb.Xpos
  have hAX : R < 1 := by
    apply (div_lt_one hX).mpr
    have h' : (4096:ℝ)*A ≤ X := by exact_mod_cast hb.smallX
    linarith only [h',hA]
  have hne' : 0 < h := by dsimp [h]; omega
  have hhK : h ≤ 2*K := by
    dsimp [h]
    have ha := (mem_Ico.mp hk).2
    have hb := (mem_Ico.mp hl).2
    omega
  have hF : ∀ β ∈ F, β ∈ Set.Icc (0:ℝ) 1 := by
    intro β hβ
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hβ
    obtain ⟨hl,hu⟩ := raw_beta_bounds hi
    have hA' : 0 ≤ 1/(A:ℝ) := by positivity
    exact ⟨by linarith only [hl,hA'],by linarith only [hu,hA']⟩
  let g : RawFrac × RawFrac → (ℕ × ℕ) × ℝ := fun ij ↦ ((ij.1.d,ij.2.d),ij.1.beta)
  have hm : Set.MapsTo g ↑T ↑((D ×ˢ D) ×ˢ G) := by
    intro ij hij
    obtain ⟨hij',hc⟩ := mem_filter.mp hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij'
    exact mem_product.mpr ⟨mem_product.mpr ⟨(mem_rawFracs.mp hi).1,(mem_rawFracs.mp hj).1⟩,
      mem_filter.mpr ⟨mem_image_of_mem _ hi,close_root hb hl hc⟩⟩
  have hi : Set.InjOn g ↑T := by
    intro a ha b hb' hab
    obtain ⟨ha',hca⟩ := mem_filter.mp ha
    obtain ⟨hb',hcb⟩ := mem_filter.mp hb'
    obtain ⟨ha₁,ha₂⟩ := mem_product.mp ha'
    obtain ⟨hb₁,hb₂⟩ := mem_product.mp hb'
    have hbeta := congrArg Prod.snd hab
    have hd : a.1.d = b.1.d := congrArg (fun i ↦ i.1.1) hab
    have hd' : a.2.d = b.2.d := congrArg (fun i ↦ i.1.2) hab
    have hj : a.2.beta=b.2.beta := by
      apply close_unique hb hl (fun _ hi _ hj hn ↦ raw_image_spacing hi hj hn) (B:=F) (β:=a.1.beta)
        (mem_image_of_mem _ ha₂) (mem_image_of_mem _ hb₂) hca
      change a.1.beta = b.1.beta at hbeta
      rwa [hbeta]
    exact Prod.ext (raw_d_beta_inj hD ha₁ hb₁ hd hbeta) (raw_d_beta_inj hD ha₂ hb₂ hd' hj)
  have hc0 := card_le_card_of_injOn g hm hi
  rw [card_product,card_product] at hc0
  have hc : (T.card:ℝ) ≤ (D.card:ℝ)^2*(G.card:ℝ) := by
    rw [pow_two]
    exact_mod_cast hc0
  have hg := count_near_roots F hA (show 0 ≤ R by dsimp [R]; positivity) hAX hF
    (fun _ hi _ hj hn ↦ raw_image_spacing hi hj hn) hne'
  have hhK' : (h:ℝ) ≤ 2*(K:ℝ) := by exact_mod_cast hhK
  have hg' : (G.card:ℝ) ≤ 4*(K:ℝ)+4*(A:ℝ)^3/X := by
    change (G.card:ℝ) ≤ 2*(h:ℝ)+4*R*(A:ℝ)^2 at hg
    dsimp [R] at hg
    rw [show 4*((A:ℝ)/X)*(A:ℝ)^2 = 4*(A:ℝ)^3/X by ring] at hg
    linarith only [hg,hhK']
  refine collision_le_card.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact hc.trans (mul_le_mul_of_nonneg_left hg' (by positivity))

end
end ModularPrime451557

open Finset
open scoped BigOperators Classical

namespace ModularPrime451557

noncomputable section

private def detU (i j : RawFrac) : ℤ := (i.r:ℤ)*j.a-(j.r:ℤ)*i.a
private def detV (k l : ℕ) (z : ℤ) (i j : RawFrac) : ℤ :=
  (k:ℤ)*i.r*j.a-(l:ℤ)*j.r*i.a-z*i.a*j.a

private theorem int_abs_one {z : ℤ} (h : z ≠ 0) : (1:ℝ) ≤ |(z:ℝ)| := by
  have hi : (1:ℤ) ≤ |z| := by
    rcases lt_or_gt_of_ne h with h'|h'
    · rw [abs_of_neg h']; omega
    · rw [abs_of_pos h']; omega
  exact_mod_cast hi

private theorem int_eq_zero_of_small {z : ℤ} (h : |(z:ℝ)| < 1) : z = 0 := by
  by_contra! H
  exact (not_lt_of_ge (int_abs_one H)) h

private theorem far_properties {X P A K k l : ℕ} {i j : RawFrac} {z : ℤ}
    (hb : BoxScale X P A K) (hk : k ∈ slopes K) (hl : l ∈ slopes K) (hkl : k ≠ l)
    (hi : i ∈ rawFracs {1} A 1) (hj : j ∈ rawFracs {1} A 1)
    (hp : |i.beta-j.beta| < 1/(32*(P:ℝ)))
    (hx : |(k:ℝ)*i.beta-(l:ℝ)*j.beta-(z:ℝ)| < 1/(32*(X:ℝ))) :
    let u := detU i j
    let v := detV k l z i j
    i.a ≠ j.a ∧ |(u:ℝ)| < (A:ℝ)^2/(32*(P:ℝ)) ∧ |(v:ℝ)| < (A:ℝ)^2/(32*(X:ℝ)) ∧
      (v-(k:ℤ)*u ≠ 0 ∧ |(v:ℝ)-(k:ℝ)*(u:ℝ)| < ((A:ℝ)/32)^2) ∧
      (v-(l:ℤ)*u ≠ 0 ∧ |(v:ℝ)-(l:ℝ)*(u:ℝ)| < ((A:ℝ)/32)^2) := by
  dsimp only
  let u := detU i j
  let v := detV k l z i j
  have hi' := raw_den_bounds hi
  have hj' := raw_den_bounds hj
  have hai : 0 < (i.a:ℝ) := by exact_mod_cast hi'.1
  have haj : 0 < (j.a:ℝ) := by exact_mod_cast hj'.1
  have haA : (i.a:ℝ)*(j.a:ℝ) ≤ (A:ℝ)^2 := by
    rw [pow_two]
    exact mul_le_mul (by exact_mod_cast hi'.2.1) (by exact_mod_cast hj'.2.1) haj.le (by positivity)
  have hA : 0 < (A:ℝ) := by exact_mod_cast (hi'.1.trans_le hi'.2.1)
  have hX : 0 < (X:ℝ) := by exact_mod_cast hb.Xpos
  have hP : 0 < (P:ℝ) := by exact_mod_cast hb.Ppos
  have hUi : (u:ℝ) = (i.beta-j.beta)*((i.a:ℝ)*(j.a:ℝ)) := by
    dsimp [u,detU,RawFrac.beta]
    push_cast
    field_simp <;> ring
  have hVi : (v:ℝ) = ((k:ℝ)*i.beta-(l:ℝ)*j.beta-(z:ℝ))*((i.a:ℝ)*(j.a:ℝ)) := by
    dsimp [v,detV,RawFrac.beta]
    push_cast
    field_simp <;> ring
  have hu : |(u:ℝ)| < (A:ℝ)^2/(32*(P:ℝ)) := by
    rw [hUi,abs_mul,abs_of_pos (mul_pos hai haj)]
    calc
      _ < (1/(32*(P:ℝ)))*((i.a:ℝ)*(j.a:ℝ)) := mul_lt_mul_of_pos_right hp (by positivity)
      _ ≤ (1/(32*(P:ℝ)))*(A:ℝ)^2 := mul_le_mul_of_nonneg_left haA (by positivity)
      _ = _ := by ring
  have hv : |(v:ℝ)| < (A:ℝ)^2/(32*(X:ℝ)) := by
    rw [hVi,abs_mul,abs_of_pos (mul_pos hai haj)]
    calc
      _ < (1/(32*(X:ℝ)))*((i.a:ℝ)*(j.a:ℝ)) := mul_lt_mul_of_pos_right hx (by positivity)
      _ ≤ (1/(32*(X:ℝ)))*(A:ℝ)^2 := mul_le_mul_of_nonneg_left haA (by positivity)
      _ = _ := by ring
  have hdi : i.d = 1 := mem_singleton.mp (mem_rawFracs.mp hi).1
  have hdj : j.d = 1 := mem_singleton.mp (mem_rawFracs.mp hj).1
  have hia : i.a=i.q := by simp [RawFrac.a,hdi]
  have hja : j.a=j.q := by simp [RawFrac.a,hdj]
  have hiPrime := (mem_primesIn.mp (mem_rawFracs.mp hi).2.1).1
  have hu₀ : u ≠ 0 := by
    intro huz
    have hbet : i.beta = j.beta := sub_eq_zero.mp ((mul_eq_zero.mp (by
      rw [huz,Int.cast_zero] at hUi
      exact hUi.symm)).resolve_right (by positivity))
    have hij := raw_d_beta_inj (by simp) hi hj (hdi.trans hdj.symm) hbet
    subst j
    let m : ℤ := ((k:ℤ)-l)*(i.r:ℤ)-(z:ℤ)*(i.a:ℤ)
    have hm : (m:ℝ) = ((k:ℝ)*i.beta-(l:ℝ)*i.beta-(z:ℝ))*(i.a:ℝ) := by
      dsimp [m,RawFrac.beta]
      push_cast
      field_simp
    have hm' : |(m:ℝ)| < 1 := by
      rw [hm,abs_mul,abs_of_pos hai]
      refine (mul_lt_mul_of_pos_right hx hai).trans_le ?_
      rw [one_div_mul_eq_div,div_le_one (by positivity)]
      have hsm : (4096:ℝ)*A ≤ X := by exact_mod_cast hb.smallX
      have hia' : (i.a:ℝ) ≤ A := by exact_mod_cast hi'.2.1
      linarith only [hsm,hia',hA.le]
    have hm₀ := int_eq_zero_of_small hm'
    have hmdiv : (i.q:ℤ) ∣ ((k:ℤ)-l)*(i.r:ℤ) := by
      refine ⟨z,?_⟩
      dsimp [m] at hm₀
      rw [hia] at hm₀
      linarith only [hm₀]
    have hmdiv' : i.q ∣ ((k:ℤ)-l).natAbs * i.r := by
      simpa only [Int.natAbs_mul,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hmdiv
    have hqdiv := ((hiPrime.dvd_mul).mp hmdiv').resolve_right (mem_rawFracs.mp hi).2.2.2
    have hpos : 0 < ((k:ℤ)-l).natAbs := by omega
    have haq := Nat.le_of_dvd hpos hqdiv
    have hh : ((k:ℤ)-l).natAbs ≤ 2*K := by
      have hk' := (mem_Ico.mp hk).2
      have hl' := (mem_Ico.mp hl).2
      omega
    have hK := hb.slopes_A
    have hAq := hi'.2.2.1
    rw [hia] at hAq
    have hKp := hb.Kpos
    omega
  have huA : |(u:ℝ)| < (A:ℝ)/(32*4096) := hu.trans_le (by
    have hp' : (4096:ℝ)*A ≤ P := by exact_mod_cast hb.smallP
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<32*4096)]
    nlinarith only [mul_le_mul_of_nonneg_left hp' hA.le])
  have hab : i.a ≠ j.a := by
    intro heq
    have hm : (u:ℝ) = ((i.r:ℝ)-(j.r:ℝ))*(i.a:ℝ) := by
      dsimp [u,detU]
      push_cast
      rw [heq]
      ring
    have hneq : ((i.r:ℤ)-(j.r:ℤ)) ≠ 0 := by
      intro heq'
      apply hu₀
      have heq'' : i.r=j.r := by omega
      simp [u,detU,heq,heq'']
    have h1 := int_abs_one hneq
    push_cast at h1
    have hh := mul_le_mul_of_nonneg_right h1 hai.le
    rw [one_mul,← abs_of_pos hai,← abs_mul,← hm] at hh
    rw [abs_of_pos hai] at hh
    have ha' : (A:ℝ) ≤ 32*(i.a:ℝ) := by exact_mod_cast hi'.2.2.1
    have hsmall := (lt_div_iff₀ (by norm_num : (0:ℝ)<32*4096)).1 huA
    linarith only [ha',hh,hsmall,hA]
  have hvK : |(v:ℝ)| < (K:ℝ) := hv.trans_le (by
    have hs : (A:ℝ)^2 ≤ (K:ℝ)*X := by exact_mod_cast hb.scale
    rw [div_le_iff₀ (by positivity : 0 < 32*(X:ℝ))]
    nlinarith only [hs,show 0 ≤ (K:ℝ)*X by positivity])
  have hvsmall : |(v:ℝ)| < (A:ℝ)^2 / 4096 := hv.trans_le (by
    have hXl : (128:ℝ) ≤ X := by
      exact_mod_cast (show 128 ≤ X by have := hb.Alarge; have := hb.smallX; omega)
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hXl]))
  have H (k' : ℕ) (hk' : k' ∈ slopes K) :
      v-(k':ℤ)*u ≠ 0 ∧ |(v:ℝ)-(k':ℝ)*(u:ℝ)| < ((A:ℝ)/32)^2 := by
    have hlower : (K:ℝ) ≤ k' := by exact_mod_cast (mem_Ico.mp hk').1
    have hupper : (128:ℝ)*k' ≤ A := by
      have h := (mem_Ico.mp hk').2
      have hA := hb.slopes_A
      exact_mod_cast (show 128*k' ≤ A by omega)
    constructor
    · intro h
      have h' : (v:ℝ)=(k':ℝ)*(u:ℝ) := by exact_mod_cast sub_eq_zero.mp h
      rw [h',abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hvK
      have h1 := int_abs_one hu₀
      have h' := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) k')
      linarith only [hvK,h',hlower]
    · calc
        _ ≤ |(v:ℝ)| + (k':ℝ)*|(u:ℝ)| := by
          have h := abs_sub (v:ℝ) ((k':ℝ)*(u:ℝ))
          simpa only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k')] using h
        _ < (A:ℝ)^2/4096+((A:ℝ)/128)*((A:ℝ)/(32*4096)) := by
          apply add_lt_add_of_lt_of_le hvsmall
          refine mul_le_mul ((le_div_iff₀ (by norm_num : 0<(128:ℝ))).mpr ?_) huA.le (abs_nonneg _) (by positivity)
          linarith only [hupper]
        _ ≤ _ := by
          have ha2 := sq_nonneg (A:ℝ)
          nlinarith only [ha2]
  exact ⟨hab,hu,hv,H k hk,H l hl⟩

private theorem count_int_abs (s : ℝ) (hs : 0 ≤ s) :
    ((Icc (-⌊s⌋ : ℤ) ⌊s⌋).card:ℝ) ≤ 2*s+1 := by
  have hf : 0 ≤ ⌊s⌋ := Int.floor_nonneg.mpr hs
  have hcast : ((⌊s⌋ + 1 - -⌊s⌋).toNat : ℝ) = ((⌊s⌋ + 1 - -⌊s⌋ : ℤ):ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ ⌊s⌋ + 1 - -⌊s⌋ by omega)
  rw [Int.card_Icc,hcast]
  push_cast
  linarith [Int.floor_le s]

theorem collision_off_far {X P A K k l : ℕ} (hb : BoxScale X P A K)
    (hk : k ∈ slopes K) (hl : l ∈ slopes K) (hne : k ≠ l) (hAX : X ≤ A^2) (hAP : P ≤ A^2) :
    collision X P (rawFracs {1} A 1) k l ≤ 4096*(A:ℝ)^2/((P:ℝ)*(X:ℝ)) := by
  let S := rawFracs {1} A 1
  let T := closePairs X P S k l
  let z (ij : RawFrac × RawFrac) : ℤ :=
    if h : closeF X P k l ij.1.beta ij.2.beta then Classical.choose h.2 else 0
  let g (ij : RawFrac × RawFrac) : ℤ × ℤ := (detU ij.1 ij.2,detV k l (z ij) ij.1 ij.2)
  let U : ℝ := (A:ℝ)^2/(32*(P:ℝ))
  let V : ℝ := (A:ℝ)^2/(32*(X:ℝ))
  let J (x : ℝ) := Icc (-⌊x⌋ : ℤ) ⌊x⌋
  have hA : 0 < (A:ℝ) := by exact_mod_cast (show 0 < A by have := hb.Alarge; omega)
  have hP : 0 < (P:ℝ) := by exact_mod_cast hb.Ppos
  have hX : 0 < (X:ℝ) := by exact_mod_cast hb.Xpos
  have hprop (ij : RawFrac × RawFrac) (hij : ij ∈ T) :=
    far_properties hb hk hl hne (mem_product.mp (mem_filter.mp hij).1).1
      (mem_product.mp (mem_filter.mp hij).1).2 (mem_filter.mp hij).2.1
      (show |(k:ℝ)*ij.1.beta-(l:ℝ)*ij.2.beta-(z ij:ℝ)| < 1/(32*(X:ℝ)) by
        have hh := (mem_filter.mp hij).2
        simpa only [z,dif_pos hh] using Classical.choose_spec hh.2)
  have hJ (a : ℤ) (x : ℝ) (h : |(a:ℝ)| < x) : a ∈ J x := by
    have h' : |a| ≤ ⌊x⌋ := Int.le_floor.mpr (by
      rw [Int.cast_abs]
      exact h.le)
    rw [abs_le] at h'
    exact mem_Icc.mpr h'
  have hm : Set.MapsTo g ↑T ↑(J U ×ˢ J V) := by
    intro ij hij
    obtain ⟨_,hu,hv,_,_⟩ := hprop ij hij
    exact mem_product.mpr ⟨hJ _ _ hu,hJ _ _ hv⟩
  have hinj : Set.InjOn g ↑T := by
    intro ij hij ij' hij' heq
    obtain ⟨hai,haj⟩ := mem_product.mp (mem_filter.mp hij).1
    obtain ⟨hai',haj'⟩ := mem_product.mp (mem_filter.mp hij').1
    have h1 (i : RawFrac) (hi : i ∈ S) : i.d = 1 := mem_singleton.mp (mem_rawFracs.mp hi).1
    have hq (i : RawFrac) (hi : i ∈ S) : i.a=i.q := by simp [RawFrac.a,h1 i hi]
    have hp (i : RawFrac) (hi : i ∈ S) : i.a.Prime := by
      rw [hq i hi]
      exact (mem_primesIn.mp (mem_rawFracs.mp hi).2.1).1
    have hsmall (i : RawFrac) (hi : i ∈ S) : (A:ℝ)/32 ≤ (i.a:ℝ) := by
      rw [div_le_iff₀ (by norm_num : 0<(32:ℝ)),mul_comm]
      exact_mod_cast (raw_den_bounds hi).2.2.1
    obtain ⟨hne',_,_,⟨hnz₁,hsz₁⟩,⟨hnz₂,hsz₂⟩⟩ := hprop ij hij
    have hc₁ : detV k l (z ij) ij.1 ij.2 - (k:ℤ)*detU ij.1 ij.2 =
        ((k:ℤ)-l)*(ij.2.r:ℤ)*ij.1.a-(z ij)*ij.1.a*ij.2.a := by unfold detV detU; ring
    have hc₂ : detV k l (z ij) ij.1 ij.2 - (l:ℤ)*detU ij.1 ij.2 =
        ((k:ℤ)-l)*(ij.1.r:ℤ)*ij.2.a-(z ij)*ij.1.a*ij.2.a := by unfold detV detU; ring
    rw [hc₁] at hnz₁
    rw [hc₂] at hnz₂
    have hcast₁ := congrArg (Int.cast (R:=ℝ)) hc₁
    have hcast₂ := congrArg (Int.cast (R:=ℝ)) hc₂
    push_cast at hcast₁ hcast₂
    rw [hcast₁] at hsz₁
    rw [hcast₂] at hsz₂
    have hd := determinant_unique (k:ℤ) (l:ℤ) (z ij) (z ij')
      (hp _ hai) (hp _ haj) (hp _ hai') (hp _ haj') hne'
      (raw_den_bounds hai).2.2.2.2 (raw_den_bounds hai').2.2.2.2 (by positivity)
      (hsmall _ hai) (hsmall _ haj) (hsmall _ hai') (hsmall _ haj')
      (congrArg Prod.fst heq) (congrArg Prod.snd heq)
      (abs_ne_zero.mpr hnz₁) (abs_ne_zero.mpr hnz₂) hsz₁ hsz₂
    obtain ⟨ha,hb',hr,hs⟩ := hd
    rw [hq _ hai,hq _ hai'] at ha
    rw [hq _ haj,hq _ haj'] at hb'
    apply Prod.ext
    · exact RawFrac.eq_of_fields (by rw [h1 _ hai,h1 _ hai']) ha hr
    · exact RawFrac.eq_of_fields (by rw [h1 _ haj,h1 _ haj']) hb' hs
  have hcard := card_le_card_of_injOn g hm hinj
  rw [card_product] at hcard
  have hcard' : (T.card:ℝ) ≤ ((J U).card:ℝ)*((J V).card:ℝ) := by exact_mod_cast hcard
  have hbound (p : ℕ) (hp : 0 < (p:ℝ)) (hp' : p ≤ A^2) :
      ((J ((A:ℝ)^2/(32*(p:ℝ)))).card:ℝ) ≤ 2*(A:ℝ)^2/(p:ℝ) := by
    refine (count_int_abs _ (by positivity)).trans ?_
    have h1 : (1:ℝ) ≤ (A:ℝ)^2/(p:ℝ) :=
      (le_div_iff₀ hp).2 (by rw [one_mul]; exact_mod_cast hp')
    rw [show 2*((A:ℝ)^2/(32*(p:ℝ))) = ((A:ℝ)^2/(p:ℝ))/16 by ring,
      show 2*(A:ℝ)^2/(p:ℝ)=2*((A:ℝ)^2/(p:ℝ)) by ring]
    linarith only [h1]
  calc
    _ ≤ (T.card:ℝ)*(32/(A:ℝ))^2 := collision_le_card
    _ ≤ (2*(A:ℝ)^2/(P:ℝ))*(2*(A:ℝ)^2/(X:ℝ))*(32/(A:ℝ))^2 :=
      mul_le_mul_of_nonneg_right (hcard'.trans
        (mul_le_mul (hbound P hP hAP) (hbound X hX hAX) (by positivity) (by positivity))) (by positivity)
    _ = _ := by field_simp; ring

end
end ModularPrime451557

open Finset
open scoped BigOperators Classical

namespace ModularPrime451557

noncomputable section

abbrev GoodDivisors (D : Finset ℕ) (B : ℕ) : Prop :=
  ∀ d ∈ D, (d=1 ∨ d.Prime) ∧ d≤B

theorem GoodDivisors.pos {D : Finset ℕ} {B d : ℕ} (hD : GoodDivisors D B) (hd : d ∈ D) :
    0 < d := by
  obtain h|h := (hD d hd).1
  · omega
  · exact h.pos

theorem GoodDivisors.coprime {D : Finset ℕ} {B d e : ℕ} (hD : GoodDivisors D B)
    (hd : d ∈ D) (he : e ∈ D) (hde : d ≠ e) : d.Coprime e := by
  obtain hd1|hdp := (hD d hd).1
  · simp [hd1]
  obtain he1|hep := (hD e he).1
  · simp [he1]
  exact hdp.coprime_iff_not_dvd.2 (fun h ↦ hde ((Nat.prime_dvd_prime_iff_eq hdp hep).1 h))

theorem sum_d_weights {D : Finset ℕ} {A B q : ℕ} (hD : GoodDivisors D B) (hA : 0 < A)
    (hq : 0 < q) :
    ∑ d ∈ D.filter (fun d ↦ q ∈ primesIn A B d), (1:ℝ)/((d*q:ℕ):ℝ) ≤ (32:ℝ)/q := by
  let T := D.filter (fun d ↦ q ∈ primesIn A B d)
  have hh : T ⊆ Icc 1 (A/q) := by
    intro d hd
    obtain ⟨hd,hq'⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨hD.pos hd,(Nat.le_div_iff_mul_le hq).2 (mem_primesIn.mp hq').2.2.1⟩
  have hc := card_le_card hh
  rw [Nat.card_Icc] at hc
  have hc' : T.card ≤ A/q := by simpa only [Nat.add_sub_cancel] using hc
  have hm : ((T.card:ℕ):ℝ) ≤ (A:ℝ)/(q:ℝ) := by
    have hh := (Nat.le_div_iff_mul_le hq).1 hc'
    exact (le_div_iff₀ (by exact_mod_cast hq : 0 < (q:ℝ))).2 (by exact_mod_cast hh)
  have hA₀ : 0 < (A:ℝ) := by exact_mod_cast hA
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast hq
  calc
    _ ≤ ∑ d ∈ T, (32:ℝ)/A := by
      refine sum_le_sum fun d hd ↦ ?_
      obtain ⟨hd,hd'⟩ := mem_filter.mp hd
      rw [div_le_div_iff₀ (by exact_mod_cast Nat.mul_pos (hD.pos hd) hq) hA₀,one_mul]
      exact_mod_cast (mem_primesIn.mp hd').2.2.2.1.le
    _ = (T.card:ℝ)*(32/(A:ℝ)) := by simp [nsmul_eq_mul]
    _ ≤ ((A:ℝ)/(q:ℝ))*(32/(A:ℝ)) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by field_simp

private theorem diagonal_fiber {D : Finset ℕ} {A B : ℕ} {i : RawFrac}
    (hD : GoodDivisors D B) (hA : 0 < A) (hi : i ∈ rawFracs D A B) :
    ∑ j ∈ rawFracs D A B, (if i.beta=j.beta then j.weight else 0) ≤
      i.weight + (if i.d∣i.r then (32:ℝ)/(i.q:ℝ) else 0) := by
  let S := (rawFracs D A B).filter (fun j ↦ i.beta=j.beta)
  let T := S.filter (fun j ↦ i.d ≠ j.d)
  let Q := D.filter (fun d ↦ i.q ∈ primesIn A B d)
  have hs : S = insert i T := by
    ext j
    simp only [S,T,mem_filter,mem_insert]
    constructor
    · intro h
      by_cases hd : i.d = j.d
      · exact Or.inl (raw_d_beta_inj (fun d hd ↦ (hD d hd).2) hi h.1 hd h.2).symm
      · exact Or.inr ⟨h,hd⟩
    · rintro (rfl|h)
      · exact ⟨hi,rfl⟩
      · exact h.1
  have hni : i ∉ T := by simp [T]
  rw [← sum_filter,show (rawFracs D A B).filter (fun j ↦ i.beta=j.beta) = S from rfl,
    hs,sum_insert hni]
  refine (add_le_add_iff_left i.weight).2 ?_
  by_cases hid : i.d ∣ i.r
  · rw [if_pos hid]
    have hm : Set.MapsTo RawFrac.d ↑T ↑Q := by
      intro j hj
      obtain ⟨hj,hd⟩ := mem_filter.mp hj
      obtain ⟨hj,hb⟩ := mem_filter.mp hj
      have hq := raw_prime_eq (fun d hd ↦ (hD d hd).2) hi hj hb
      exact mem_filter.mpr ⟨(mem_rawFracs.mp hj).1,hq ▸ (mem_rawFracs.mp hj).2.1⟩
    have hinj : Set.InjOn RawFrac.d ↑T := by
      intro j hj l hl h
      obtain ⟨hj,hj'⟩ := mem_filter.mp (mem_filter.mp hj).1
      obtain ⟨hl,hl'⟩ := mem_filter.mp (mem_filter.mp hl).1
      exact raw_d_beta_inj (fun d hd ↦ (hD d hd).2) hj hl h (hj'.symm.trans hl')
    have hsum : ∑ j ∈ T, j.weight ≤ ∑ d ∈ Q, (1:ℝ)/((d*i.q:ℕ):ℝ) := by
      calc
        _ = ∑ j ∈ T, (1:ℝ)/((j.d*i.q:ℕ):ℝ) := by
          refine sum_congr rfl fun j hj ↦ ?_
          obtain ⟨hj,hj'⟩ := mem_filter.mp (mem_filter.mp hj).1
          have hq := raw_prime_eq (fun d hd ↦ (hD d hd).2) hi hj hj'
          simp only [RawFrac.weight,RawFrac.a,hq]
        _ = ∑ d ∈ T.image RawFrac.d, (1:ℝ)/((d*i.q:ℕ):ℝ) :=
          (sum_image (f:=fun d : ℕ ↦ (1:ℝ)/((d*i.q:ℕ):ℝ)) hinj).symm
        _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
          rintro d hd
          obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
          exact hm hj
    exact hsum.trans (sum_d_weights hD hA (mem_primesIn.mp (mem_rawFracs.mp hi).2.1).1.pos)
  · rw [if_neg hid]
    apply le_of_eq
    apply sum_eq_zero
    intro j hj
    obtain ⟨hj,hd⟩ := mem_filter.mp hj
    obtain ⟨hj,hbet⟩ := mem_filter.mp hj
    have hq := raw_prime_eq (fun d hd ↦ (hD d hd).2) hi hj hbet
    have hh := raw_cross_eq hi hj hbet
    rw [RawFrac.a,RawFrac.a,← hq,← mul_assoc,← mul_assoc] at hh
    have heq := Nat.eq_of_mul_eq_mul_right (mem_primesIn.mp (mem_rawFracs.mp hi).2.1).1.pos hh
    have hcop := hD.coprime (mem_rawFracs.mp hi).1 (mem_rawFracs.mp hj).1 hd
    have hdvd : i.d ∣ i.r*j.d := by rw [heq]; exact dvd_mul_left _ _
    have hh' := hcop.dvd_of_dvd_mul_right hdvd
    exact (hid hh').elim

private theorem count_filter_dvd_le (d q : ℕ) (hd : 0 < d) :
    (((range (d*q)).filter fun r ↦ d∣r).card) ≤ q := by
  have hm : Set.MapsTo (fun r : ℕ ↦ r/d) ↑((range (d*q)).filter fun r ↦ d∣r) ↑(range q) := by
    intro r hr
    obtain ⟨hr,_⟩ := mem_filter.mp hr
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).2 (by simpa [mul_comm] using mem_range.mp hr))
  have hi : Set.InjOn (fun r : ℕ ↦ r/d) ↑((range (d*q)).filter fun r ↦ d∣r) := by
    intro x hx y hy hxy
    have h' := congrArg (fun y : ℕ ↦ d*y) hxy
    rwa [Nat.mul_div_cancel' (mem_filter.mp hx).2,Nat.mul_div_cancel' (mem_filter.mp hy).2] at h'
  simpa only [card_range] using card_le_card_of_injOn _ hm hi

theorem collision_diagonal {D : Finset ℕ} {X P A B K k : ℕ} (hb : BoxScale X P A K)
    (hD : GoodDivisors D B) (hk : k ∈ slopes K) :
    collision X P (rawFracs D A B) k k ≤ 33 * ∑ d ∈ D, ∑ q ∈ primesIn A B d, (1:ℝ)/((d*q:ℕ):ℝ) := by
  let S := rawFracs D A B
  have hA : 0 < A := by have := hb.Alarge; omega
  have hclose (i : RawFrac) (hi : i ∈ S) (j : RawFrac) (hj : j ∈ S) :
      closeF X P k k i.beta j.beta ↔ i.beta=j.beta := by
    refine ⟨close_same_slope hb hk (fun _ hi _ hj hn ↦ raw_image_spacing hi hj hn)
      (mem_image_of_mem _ hi) (mem_image_of_mem _ hj),?_⟩
    intro h
    rw [h]
    exact close_refl (by exact_mod_cast hb.Xpos) (by exact_mod_cast hb.Ppos) _ _
  calc
    _ = ∑ i ∈ S, i.weight*(∑ j ∈ S, if i.beta=j.beta then j.weight else 0) := by
      refine sum_congr rfl fun i hi ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      by_cases hh : i.beta=j.beta
      · rw [if_pos ((hclose i hi j hj).2 hh),if_pos hh]
      · rw [if_neg ((hclose i hi j hj).not.2 hh),if_neg hh,mul_zero]
    _ ≤ ∑ i ∈ S, i.weight*(i.weight+(if i.d∣i.r then (32:ℝ)/i.q else 0)) :=
      sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (diagonal_fiber hD hA hi) i.weight_nonneg
    _ ≤ _ := by
      rw [sum_rawFracs,mul_sum]
      refine sum_le_sum fun d hd ↦ ?_
      rw [mul_sum]
      refine sum_le_sum fun q hq ↦ ?_
      have hdpos := hD.pos hd
      have hqpos := (mem_primesIn.mp hq).1.pos
      have hdqpos : 0 < ((d*q:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hdpos hqpos
      have hqpos' : 0 < (q:ℝ) := by exact_mod_cast hqpos
      simp only [RawFrac.weight,RawFrac.a,mul_add,sum_add_distrib]
      have h₁ : ∑ r ∈ (range (d*q)).filter (fun r ↦ ¬q∣r),
          ((1:ℝ)/((d*q:ℕ):ℝ))^2 ≤ (1:ℝ)/((d*q:ℕ):ℝ) := calc
        _ ≤ ∑ r ∈ range (d*q), ((1:ℝ)/((d*q:ℕ):ℝ))^2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)
        _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]; field_simp
      have h₂ : ∑ r ∈ (range (d*q)).filter (fun r ↦ ¬q∣r),
          (1:ℝ)/((d*q:ℕ):ℝ)*(if d∣r then (32:ℝ)/q else 0) ≤ (32:ℝ)/((d*q:ℕ):ℝ) := calc
        _ ≤ ∑ r ∈ range (d*q), (1:ℝ)/((d*q:ℕ):ℝ)*(if d∣r then (32:ℝ)/q else 0) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by split_ifs <;> positivity)
        _ = (((range (d*q)).filter fun r ↦ d∣r).card:ℝ)*((1:ℝ)/((d*q:ℕ):ℝ)*(32/(q:ℝ))) := by
          simp only [mul_ite,mul_zero,← sum_filter,sum_const,nsmul_eq_mul]
        _ ≤ (q:ℝ)*((1:ℝ)/((d*q:ℕ):ℝ)*(32/(q:ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast count_filter_dvd_le d q hdpos) (by positivity)
        _ = _ := by field_simp
      simp_rw [← pow_two] at *
      exact (add_le_add h₁ h₂).trans_eq (by ring)

end
end ModularPrime451557

open Finset Filter Real
open scoped BigOperators Classical

namespace ModularPrime451557

noncomputable section

def totalMass (D : Finset ℕ) : ℝ := ∑ d ∈ D, (1:ℝ)/d

def coprimeMass (D : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ d ∈ D, if n.Coprime d then (1:ℝ)/d else 0

def goodModuli (D : Finset ℕ) (X : ℕ) : Finset ℕ :=
  (Ico X (2*X)).filter (fun n ↦ totalMass D / 2 ≤ coprimeMass D n)

def primeMass (A B d : ℕ) : ℝ := ∑ q ∈ primesIn A B d, (1:ℝ)/q

theorem eventually_primeMass {B : ℕ} (hB : 0 < B) :
    ∀ᶠ A : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ B →
      (log 2/4)/log (A:ℝ) ≤ primeMass A B d ∧
      primeMass A B d ≤ (192*log 2)/log (A:ℝ) := by
  obtain ⟨t,ht⟩ := eventually_atTop.mp (prime_band_mass.and (eventually_ge_atTop (2:ℝ)))
  obtain ⟨N,hN⟩ := exists_nat_ge t
  refine eventually_atTop.mpr ⟨max (B*N) (32*B^2),fun A hA d hd hdB ↦ ?_⟩
  have hAN := (le_max_left _ _).trans hA
  have hAB := (le_max_right _ _).trans hA
  have hA₀ : 0 < A := by
    exact (show 0 < 32*B^2 by positivity).trans_le hAB
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast hd
  have hA₁ : 0 < (A:ℝ) := by exact_mod_cast hA₀
  let x := (A:ℝ)/d
  have hx : (N:ℝ) ≤ x := by
    apply (le_div_iff₀ hd₀).2
    exact_mod_cast ((Nat.mul_le_mul_left N hdB).trans (by simpa [mul_comm] using hAN : N*B≤A))
  have hx₂ := ht _ (hN.trans hx)
  have hx₀ : 0 < x := by linarith only [hx₂.2]
  have hlgx : 0 < log x := log_pos (by linarith only [hx₂.2])
  have hxA : x ≤ (A:ℝ) := by
    apply (div_le_iff₀ hd₀).2
    have hdr : (1:ℝ) ≤ d := by exact_mod_cast hd
    exact le_mul_of_one_le_right hA₁.le hdr
  have hlgA : 0 < log (A:ℝ) := hlgx.trans_le (log_le_log hx₀ hxA)
  have hi : primesIn A B d = realPrimeBand x := by
    ext q
    rw [mem_primesIn,mem_realPrimeBand hx₀.le]
    have hr₁ : x/32 < (q:ℝ) ↔ A < 32*(d*q) := by
      change (A:ℝ)/(d:ℝ)/32 < (q:ℝ) ↔ _
      rw [div_lt_iff₀ (by norm_num : (0:ℝ)<32),div_lt_iff₀ hd₀]
      norm_cast
      rw [mul_comm q 32, mul_assoc, mul_comm q d]
    have hr₂ : (q:ℝ) ≤ x ↔ d*q ≤ A := by
      rw [le_div_iff₀ hd₀,mul_comm (q:ℝ)]
      norm_cast
    rw [hr₁,hr₂]
    constructor
    · tauto
    · rintro ⟨hq,ha,ha'⟩
      have hBq : B < q := by
        by_contra! H
        apply (not_lt_of_ge hAB) (ha.trans_le ?_)
        rw [pow_two]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hdB H)
      have hqA : q ≤ A := (Nat.le_mul_of_pos_left q hd).trans ha'
      exact ⟨hq,hBq,ha',ha,hqA⟩
  have hlog : log (A:ℝ) ≤ 2*log x := by
    rw [show (2:ℝ)*log x=log (x^2) by rw [log_pow]; norm_num]
    apply log_le_log hA₁
    have hh : (d:ℝ)^2 ≤ A := by
      have hb : d^2 ≤ B^2 := Nat.pow_le_pow_left hdB _
      have : d^2 ≤ A := hb.trans (by omega)
      exact_mod_cast this
    dsimp [x]
    rw [div_pow,le_div_iff₀ (by positivity : 0 < (d:ℝ)^2)]
    nlinarith only [mul_le_mul_of_nonneg_left hh hA₁.le]
  unfold primeMass
  rw [hi]
  refine ⟨?_,hx₂.1.2.trans ?_⟩
  · refine le_trans ?_ hx₂.1.1
    apply div_le_div_of_nonneg_left (by positivity) hlgx (log_le_log hx₀ hxA)
  · rw [div_le_div_iff₀ hlgx hlgA]
    have hh := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 96*log 2 by positivity)
    linarith only [hh]

theorem expected_lower {D : Finset ℕ} {A B K n p : ℕ}
    (hD : ∀ d ∈ D, 0 < d) (hK : ∀ d ∈ D, 2*d ≤ K) {m : ℝ} (hm : 0 ≤ m)
    (hmass : ∀ d ∈ D, m ≤ primeMass A B d) :
    (K:ℝ)*m*coprimeMass D n/2 ≤ expected D A B K n p := by
  unfold expected
  rw [sum_comm]
  unfold coprimeMass
  rw [div_eq_mul_inv,mul_assoc (K:ℝ) m,← mul_assoc (K:ℝ) m,mul_sum, sum_mul]
  refine sum_le_sum fun d hd ↦ ?_
  have hh (k : ℕ) :
      (∑ q ∈ primesIn A B d, if d ∣ k*n+p then (1:ℝ)/q else 0) =
        if d∣k*n+p then primeMass A B d else 0 := by
    by_cases h : d∣k*n+p <;> simp [h,primeMass]
  simp_rw [hh]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  by_cases hnd : n.Coprime d
  · rw [if_pos hnd]
    have hct := count_hits (hD _ hd) hnd (hK _ hd) (p := p)
    have hmass' := hmass _ hd
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hD _ hd
    calc
      _ = ((K:ℝ)/(2*(d:ℝ)))*m := by ring
      _ ≤ (((slopes K).filter (fun k ↦ d∣k*n+p)).card:ℝ)*primeMass A B d :=
        mul_le_mul hct hmass' hm (by positivity)
  · simp [hnd]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ by positivity)

private theorem count_multiples {X d : ℕ} (hd : 0 < d) :
    ((((Ico X (2*X)).filter fun n ↦ d∣n).card : ℕ):ℝ) ≤ (X:ℝ)/d+1 := by
  let T := (Ico X (2*X)).filter fun n ↦ d∣n
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hsub : ∀ i ∈ T, (i:ℝ) ∈ Set.Icc (X:ℝ) (2*(X:ℝ)) := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_Ico.mp (mem_filter.mp hi).1
    exact ⟨by exact_mod_cast ha,by exact_mod_cast hb.le⟩
  have hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 ≤ |(i:ℝ)-(j:ℝ)| * (1/(d:ℝ)) := by
    intro i hi j hj hn
    obtain ⟨a,ha⟩ := (mem_filter.mp hi).2
    obtain ⟨b,hb⟩ := (mem_filter.mp hj).2
    have hn' : a ≠ b := fun h ↦ hn (by rw [ha,hb,h])
    have h1 : (1:ℝ) ≤ |(a:ℝ)-(b:ℝ)| := by
      have h1 : (1:ℤ) ≤ |(a:ℤ)-(b:ℤ)| := by
        rcases lt_or_gt_of_ne hn' with h|h
        · rw [abs_of_nonpos (by omega)]; omega
        · rw [abs_of_nonneg (by omega)]; omega
      exact_mod_cast h1
    rw [ha,hb,Nat.cast_mul,Nat.cast_mul,← mul_sub,abs_mul,abs_of_nonneg hd'.le]
    field_simp
    exact h1
  have hcard := card_spaced T (fun i : ℕ ↦ (i:ℝ)) (show 0 < 1/(d:ℝ) by positivity)
    (show (X:ℝ) ≤ 2*(X:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) X]) hsub hsep
  exact hcard.trans_eq (by ring)

theorem good_card {D : Finset ℕ} {X : ℕ} (hX : 20 ≤ X)
    (hD : ∀ d ∈ D, d.Prime ∧ 5 ≤ d) (hS : 0 < totalMass D) :
    (X:ℝ)/2 ≤ ((goodModuli D X).card:ℝ) := by
  let N := Ico X (2*X)
  let G := goodModuli D X
  let E := N.filter (fun n ↦ ¬ totalMass D / 2 ≤ coprimeMass D n)
  let f := fun n : ℕ ↦ ∑ d ∈ D, if d∣n then (1:ℝ)/d else 0
  have hsplit : G.card+E.card = X := by
    rw [← card_slopes X]
    exact card_filter_add_card_filter_not (s := N) _
  have htot (n : ℕ) : coprimeMass D n + f n = totalMass D := by
    unfold coprimeMass f totalMass
    rw [← sum_add_distrib]
    refine sum_congr rfl fun d hd ↦ ?_
    have hprime := (hD _ hd).1
    have hh : n.Coprime d ↔ ¬ d∣n := Nat.coprime_comm.trans hprime.coprime_iff_not_dvd
    by_cases h : d∣n <;> simp [hh,h]
  have hsum : (E.card:ℝ)*(totalMass D/2) ≤ (X:ℝ)/4*totalMass D := calc
    _ = ∑ n ∈ E, totalMass D/2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ n ∈ E, f n := sum_le_sum fun n hn ↦ by
      have h := lt_of_not_ge (mem_filter.mp hn).2
      linarith only [htot n,h]
    _ ≤ ∑ n ∈ N, f n := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    _ = ∑ d ∈ D, (((N.filter (fun n ↦ d∣n)).card:ℝ)*(1/(d:ℝ))) := by
      dsimp only [f]
      rw [sum_comm]
      simp only [← sum_filter, sum_const,nsmul_eq_mul]
    _ ≤ ∑ d ∈ D, ((X:ℝ)/4*(1/(d:ℝ))) := by
      refine sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hcount := count_multiples (X:=X) (hD _ hd).1.pos
      have hd5 : (5:ℝ) ≤ d := by exact_mod_cast (hD _ hd).2
      have hdiv : (X:ℝ)/(d:ℝ) ≤ (X:ℝ)/5 := by
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hd5
      have hX' : (20:ℝ) ≤ X := by exact_mod_cast hX
      linarith only [hcount,hdiv,hX']
    _ = _ := by rw [totalMass,mul_sum]
  have hE : (E.card:ℝ) ≤ (X:ℝ)/2 := by
    apply (mul_le_mul_iff_right₀ hS).mp
    linarith only [hsum]
  have hsplit' : (G.card:ℝ)+(E.card:ℝ)=X := by exact_mod_cast hsplit
  linarith only [hE,hsplit']

theorem badBox_second_moment {D G : Finset ℕ} {X P A B K : ℕ} (hb : BoxScale X P A K)
    (hD : ∀ d ∈ D, 0 < d) (hG : G ⊆ Ico X (2*X)) {w : ℝ} (hw : 0 ≤ w)
    (hmean : ∀ n ∈ G, ∀ p ∈ Ico P (2*P), w ≤ expected D A B K n p) :
    ((badBox G P).card:ℝ)*w^2 ≤ (16384*(X:ℝ)*(P:ℝ)) *
      ∑ k ∈ slopes K, ∑ l ∈ slopes K, collision X P (rawFracs D A B) k l := by
  calc
    _ = ∑ np ∈ badBox G P, w^2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ np ∈ badBox G P, (hits D A B K np.1 np.2 - expected D A B K np.1 np.2)^2 := by
      apply sum_le_sum
      intro np hnp
      obtain ⟨hh,hmp⟩ := mem_filter.mp hnp
      obtain ⟨hn,hp⟩ := mem_product.mp hh
      rw [hits_eq_zero hb (hG hn) hp hmp,zero_sub,neg_sq]
      exact pow_le_pow_left₀ hw (hmean _ hn _ hp) 2
    _ ≤ ∑ np ∈ Ico X (2*X) ×ˢ Ico P (2*P), (hits D A B K np.1 np.2 - expected D A B K np.1 np.2)^2 := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ sq_nonneg _)
      intro np hnp
      obtain ⟨hn,hp⟩ := mem_product.mp (mem_filter.mp hnp).1
      exact mem_product.mpr ⟨hG hn,hp⟩
    _ ≤ _ := rect_second_moment hb hD

end
end ModularPrime451557

open Finset Filter Real
open scoped BigOperators Classical

namespace ModularPrime451557

noncomputable section

private theorem logTwo_bounds : (1:ℝ)/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    exact h
  · have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h

private theorem box_sum_collision {S : Finset RawFrac} {X P K : ℕ} {U V : ℝ} (hv : 0 ≤ V)
    (hdiag : ∀ k ∈ slopes K, collision X P S k k ≤ U)
    (hoff : ∀ k ∈ slopes K, ∀ l ∈ slopes K, k ≠ l → collision X P S k l ≤ V) :
    ∑ k ∈ slopes K, ∑ l ∈ slopes K, collision X P S k l ≤ (K:ℝ)*U+(K:ℝ)^2*V := by
  calc
    _ ≤ ∑ k ∈ slopes K, ∑ l ∈ slopes K, ((if k=l then U else 0)+V) := by
      refine sum_le_sum fun k hk ↦ sum_le_sum fun l hl ↦ ?_
      by_cases h : k=l
      · subst l
        simp only [if_true]
        exact (hdiag k hk).trans (le_add_of_nonneg_right hv)
      · simpa only [h,if_false,zero_add] using hoff k hk l hl h
    _ = _ := by
      calc
        _ = ∑ k ∈ slopes K, (U+(K:ℝ)*V) := by
          refine sum_congr rfl fun k hk ↦ ?_
          rw [sum_add_distrib]
          simp [Finset.sum_ite_eq,hk,nsmul_eq_mul]
        _ = _ := by simp only [sum_const,nsmul_eq_mul,card_slopes]; ring

def hugeC : ℝ := 2^70

theorem hugeC_pos : 0 < hugeC := by unfold hugeC; positivity

private theorem box_base {D G : Finset ℕ} {X P A B K : ℕ} (hb : BoxScale X P A K)
    (hD : GoodDivisors D B) (hK : ∀ d ∈ D, 2*d≤K) (hS : 0 < totalMass D)
    (hG : G ⊆ Ico X (2*X)) (hGmass : ∀ n ∈ G, totalMass D/2 ≤ coprimeMass D n)
    (hpm : ∀ d ∈ D, (log 2/4)/log (A:ℝ) ≤ primeMass A B d ∧
        primeMass A B d ≤ (192*log 2)/log (A:ℝ))
    {V : ℝ} (hV : 0 ≤ V)
    (hoff : ∀ k ∈ slopes K, ∀ l ∈ slopes K, k≠l → collision X P (rawFracs D A B) k l ≤ V) :
    ((badBox G P).card:ℝ) ≤
      (X:ℝ)*(2^24*(6336*(P:ℝ)*log (A:ℝ)/((K:ℝ)*totalMass D)+
        (P:ℝ)*V*(log (A:ℝ))^2/(totalMass D)^2)) := by
  let L := log (A:ℝ)
  let w := (K:ℝ)*totalMass D/(32*L)
  have hL : 0 < L := log_pos (by exact_mod_cast (show 1 < A by have := hb.Alarge; omega))
  have hK' : 0 < (K:ℝ) := by exact_mod_cast hb.Kpos
  have hX' : 0 < (X:ℝ) := by exact_mod_cast hb.Xpos
  have hP' : 0 < (P:ℝ) := by exact_mod_cast hb.Ppos
  have hw : 0 < w := by dsimp only [w]; positivity
  have hdiag : ∀ k ∈ slopes K,
      collision X P (rawFracs D A B) k k ≤ 6336*totalMass D/L := by
    intro k hk
    refine (collision_diagonal hb hD hk).trans ?_
    have hm : ∑ d ∈ D, ∑ q ∈ primesIn A B d, (1:ℝ)/((d*q:ℕ):ℝ) ≤
        ∑ d ∈ D, (1/(d:ℝ))*(192/L) := by
      refine sum_le_sum fun d hd ↦ ?_
      have hq : primeMass A B d ≤ 192/L :=
        (hpm d hd).2.trans (div_le_div_of_nonneg_right
          (by nlinarith only [logTwo_bounds.2]) hL.le)
      rw [show ∑ q ∈ primesIn A B d,(1:ℝ)/((d*q:ℕ):ℝ) =
          (1/(d:ℝ))*(∑ q ∈ primesIn A B d,(1:ℝ)/(q:ℝ)) by
        rw [mul_sum]
        simp only [Nat.cast_mul,one_div_mul_one_div]]
      exact mul_le_mul_of_nonneg_left hq (by positivity)
    have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ (33:ℝ) by norm_num)
    rwa [← sum_mul,← totalMass,show 33*(totalMass D*(192/L))=6336*totalMass D/L by ring] at hm'
  have hmean : ∀ n ∈ G, ∀ p ∈ Ico P (2*P), w ≤ expected D A B K n p := by
    intro n hn p hp
    have hm : ∀ d ∈ D, 1/(8*L) ≤ primeMass A B d := by
      intro d hd
      refine le_trans ?_ (hpm d hd).1
      rw [show 1/(8*L)=(1/8)/L by ring]
      exact div_le_div_of_nonneg_right (by linarith only [logTwo_bounds.1]) hL.le
    refine le_trans ?_ (expected_lower (fun d hd ↦ hD.pos hd) hK (by positivity) hm)
    have hsc := mul_le_mul_of_nonneg_left (hGmass n hn) (show 0 ≤ (K:ℝ)*(1/(8*L)) by positivity)
    have hsc' := div_le_div_of_nonneg_right hsc (by norm_num : (0:ℝ)≤2)
    exact (show w=(K:ℝ)*(1/(8*L))*(totalMass D/2)/2 by dsimp [w]; ring).le.trans hsc'
  have hmain := (badBox_second_moment hb (fun d hd ↦ hD.pos hd) hG hw.le hmean).trans
    (mul_le_mul_of_nonneg_left (box_sum_collision hV hdiag hoff) (by positivity))
  apply (le_div_iff₀ (sq_pos_of_pos hw)).2 at hmain
  refine hmain.trans_eq ?_
  dsimp only [w]
  field_simp
  ring

theorem near_box_bound {D G : Finset ℕ} {X P A B K : ℕ} (hb : BoxScale X P A K) (hPA : P≤8192*A)
    (hD : GoodDivisors D B) (hK : ∀ d ∈ D, 2*d≤K) (hS : 0 < totalMass D)
    (hG : G ⊆ Ico X (2*X)) (hGmass : ∀ n ∈ G, totalMass D/2 ≤ coprimeMass D n)
    (hpm : ∀ d ∈ D, (log 2/4)/log (A:ℝ) ≤ primeMass A B d ∧
        primeMass A B d ≤ (192*log 2)/log (A:ℝ)) :
    ((badBox G P).card:ℝ) ≤ (X:ℝ)*(hugeC*
      ((X:ℝ)*log (A:ℝ)/((P:ℝ)*totalMass D)
        +(D.card:ℝ)^2*(1+(A:ℝ)^2/(X:ℝ))*(log (A:ℝ))^2/(totalMass D)^2)) := by
  let V := (D.card:ℝ)^2*(4*(K:ℝ)+4*(A:ℝ)^3/X)*(32/(A:ℝ))^2
  have hA' : 0 < (A:ℝ) := by exact_mod_cast (show 0 < A by have := hb.Alarge; omega)
  have hX' : 0 < (X:ℝ) := by exact_mod_cast hb.Xpos
  have hP' : 0 < (P:ℝ) := by exact_mod_cast hb.Ppos
  have hK' : 0 < (K:ℝ) := by exact_mod_cast hb.Kpos
  have hL' : 0 < log (A:ℝ) := log_pos (by exact_mod_cast (show 1<A by have := hb.Alarge; omega))
  have hPA' : (P:ℝ)≤8192*(A:ℝ) := by exact_mod_cast hPA
  have ht := box_base hb hD hK hS hG hGmass hpm (show 0≤V by dsimp [V]; positivity)
    (fun k hk l hl h ↦ collision_off_near hb (fun d hd ↦ (hD d hd).2) hk hl h)
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ hX'.le)
  have hratio : (P:ℝ)/(K:ℝ) ≤ (2048*8192)*((X:ℝ)/(P:ℝ)) := calc
    _ ≤ 2048*(X:ℝ)/(A:ℝ) := by
      rw [div_le_div_iff₀ hK' hA']
      have h := hb.Klower
      exact_mod_cast (show P*A ≤ 2048*X*K by simpa only [mul_assoc,mul_left_comm,mul_comm] using h)
    _ ≤ _ := by
      have hh : (X:ℝ)/(A:ℝ) ≤ (8192*(X:ℝ))/(P:ℝ) := by
        rw [div_le_div_iff₀ hA' hP']
        nlinarith only [mul_le_mul_of_nonneg_left hPA' hX'.le]
      calc
        _ = 2048*((X:ℝ)/(A:ℝ)) := by ring
        _ ≤ 2048*((8192*(X:ℝ))/(P:ℝ)) := mul_le_mul_of_nonneg_left hh (by norm_num)
        _ = (2048*8192)*((X:ℝ)/(P:ℝ)) := by ring
  have hKscale : (K:ℝ)*(X:ℝ) ≤ 8*(A:ℝ)^2 := by
    have h := hb.Kupper
    have h' : (1024:ℝ)*(K:ℝ)*(X:ℝ) ≤ (A:ℝ)*P := by exact_mod_cast h
    nlinarith only [h',mul_le_mul_of_nonneg_left hPA' hA'.le]
  have hsmall : (P:ℝ)*(K:ℝ)/(A:ℝ)^2 ≤ 24 := by
    have h := hb.Pupper
    have hPup : (P:ℝ) ≤ 3*(X:ℝ) := by exact_mod_cast h
    rw [div_le_iff₀ (by positivity : 0 < (A:ℝ)^2)]
    nlinarith only [hKscale,mul_le_mul_of_nonneg_right hPup hK'.le]
  have hV : (P:ℝ)*V ≤ 2^25*(D.card:ℝ)^2*(1+(A:ℝ)^2/(X:ℝ)) := calc
    _ = 4096*(D.card:ℝ)^2*((P:ℝ)*(K:ℝ)/(A:ℝ)^2+(P:ℝ)*(A:ℝ)/(X:ℝ)) := by
      dsimp [V]
      field_simp
      ring
    _ ≤ 4096*(D.card:ℝ)^2*(24+8192*(A:ℝ)^2/(X:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add hsmall
      exact div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_right hPA' hA'.le]) hX'.le
    _ ≤ _ := by
      have hh : (24:ℝ)+8192*(A:ℝ)^2/(X:ℝ) ≤ 8192*(1+(A:ℝ)^2/(X:ℝ)) := by
        rw [show 8192*(1+(A:ℝ)^2/(X:ℝ))=8192+8192*(A:ℝ)^2/(X:ℝ) by ring]
        exact add_le_add (by norm_num : (24:ℝ)≤8192) le_rfl
      have hm := mul_le_mul_of_nonneg_left hh (show 0≤4096*(D.card:ℝ)^2 by positivity)
      exact hm.trans_eq (by ring)
  let U₁ := (X:ℝ)*log (A:ℝ)/((P:ℝ)*totalMass D)
  let U₂ := (D.card:ℝ)^2*(1+(A:ℝ)^2/(X:ℝ))*(log (A:ℝ))^2/(totalMass D)^2
  have h₁ : 6336*(P:ℝ)*log (A:ℝ)/((K:ℝ)*totalMass D) ≤ (6336*2048*8192)*U₁ := calc
    _ = (6336*log (A:ℝ)/totalMass D)*((P:ℝ)/(K:ℝ)) := by ring
    _ ≤ (6336*log (A:ℝ)/totalMass D)*((2048*8192)*((X:ℝ)/(P:ℝ))) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by dsimp [U₁]; ring
  have h₂ : (P:ℝ)*V*(log (A:ℝ))^2/(totalMass D)^2 ≤ 2^25*U₂ := calc
    _ = ((P:ℝ)*V)*((log (A:ℝ))^2/(totalMass D)^2) := by ring
    _ ≤ (2^25*(D.card:ℝ)^2*(1+(A:ℝ)^2/(X:ℝ)))*((log (A:ℝ))^2/(totalMass D)^2) :=
      mul_le_mul_of_nonneg_right hV (by positivity)
    _ = _ := by dsimp [U₂]; ring
  calc
    _ ≤ (2^24:ℝ)*((6336*2048*8192)*U₁+2^25*U₂) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
    _ = ((2^24:ℝ)*(6336*2048*8192))*U₁+(2^24*2^25)*U₂ := by ring
    _ ≤ _ := by
      change _ ≤ hugeC*(U₁+U₂)
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (by norm_num [hugeC]) (by dsimp [U₁]; positivity))
        (mul_le_mul_of_nonneg_right (by norm_num [hugeC]) (by dsimp [U₂]; positivity))

theorem far_box_bound {G : Finset ℕ} {X P A K : ℕ} (hb : BoxScale X P A K)
    (hAX : X≤A^2) (hAP : P≤A^2) (hK : 2≤K) (hG : G ⊆ Ico X (2*X))
    (hpm : (log 2/4)/log (A:ℝ) ≤ primeMass A 1 1 ∧
        primeMass A 1 1 ≤ (192*log 2)/log (A:ℝ)) :
    ((badBox G P).card:ℝ) ≤ (X:ℝ)*(hugeC*
      ((X:ℝ)*log (A:ℝ)/(A:ℝ)+(A:ℝ)^2/(X:ℝ)*(log (A:ℝ))^2)) := by
  have hA' : 0 < (A:ℝ) := by exact_mod_cast (show 0 < A by have := hb.Alarge; omega)
  have hX' : 0 < (X:ℝ) := by exact_mod_cast hb.Xpos
  have hP' : 0 < (P:ℝ) := by exact_mod_cast hb.Ppos
  have hK' : 0 < (K:ℝ) := by exact_mod_cast hb.Kpos
  have hL' : 0 < log (A:ℝ) := log_pos (by exact_mod_cast (show 1<A by have := hb.Alarge; omega))
  have ht := box_base (D:={1}) (B:=1) hb (by simp [GoodDivisors]) (by simpa using hK)
    (by simp [totalMass]) hG (by norm_num [totalMass,coprimeMass])
    (by simpa using hpm) (V:=4096*(A:ℝ)^2/((P:ℝ)*(X:ℝ))) (by positivity)
    (fun k hk l hl hn ↦ collision_off_far hb hk hl hn hAX hAP)
  simp only [totalMass,sum_singleton,Nat.cast_one,div_one,one_pow,mul_one] at ht
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ hX'.le)
  have hratio : (P:ℝ)/(K:ℝ) ≤ 2048*(X:ℝ)/(A:ℝ) := by
    rw [div_le_div_iff₀ hK' hA']
    have h := hb.Klower
    exact_mod_cast (show P*A ≤ 2048*X*K by simpa only [mul_assoc,mul_left_comm,mul_comm] using h)
  rw [show (P:ℝ)*(4096*(A:ℝ)^2/((P:ℝ)*(X:ℝ)))*(log (A:ℝ))^2 =
    4096*((A:ℝ)^2/(X:ℝ)*(log (A:ℝ))^2) by field_simp]
  have h₁ := mul_le_mul_of_nonneg_right hratio (show 0≤6336*log (A:ℝ) by positivity)
  have h₂ : 0≤(X:ℝ)*log (A:ℝ)/(A:ℝ) := by positivity
  have h₃ : 0≤(A:ℝ)^2/(X:ℝ)*(log (A:ℝ))^2 := by positivity
  unfold hugeC
  ring_nf at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

end
end ModularPrime451557

open Finset Real
open scoped BigOperators Classical

namespace ModularPrime451557

noncomputable section

def dyadicWidth (P0 j : ℕ) := 2^j * P0

def dyadicBudget (X : ℕ) := Nat.log 2 (2*X)+1

def dyadicRows (X P0 : ℕ) := (range (dyadicBudget X)).filter (fun j ↦ dyadicWidth P0 j ≤ 2*X)

theorem dyadic_cover {X P0 p : ℕ} (hP0 : 0 < P0) (hp : P0≤p) (hp' : p≤2*X) :
    ∃ j ∈ dyadicRows X P0, p ∈ Ico (dyadicWidth P0 j) (2*dyadicWidth P0 j) := by
  let j := Nat.log 2 (p/P0)
  have hpdiv : 0 < p/P0 := (Nat.le_div_iff_mul_le hP0).mpr (by simpa using hp : 1*P0≤p)
  have hl : dyadicWidth P0 j ≤ p :=
    (Nat.le_div_iff_mul_le hP0).1 (Nat.pow_log_le_self 2 hpdiv.ne')
  have hu : p < 2*dyadicWidth P0 j := by
    have hh := (Nat.div_lt_iff_lt_mul hP0).1 (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) (p/P0))
    dsimp [dyadicWidth]
    rwa [pow_succ,show (2:ℕ)^j*2*P0=2*(2^j*P0) by ring] at hh
  have hj : j≤Nat.log 2 (2*X) := Nat.log_mono_right ((Nat.div_le_self _ _).trans hp')
  exact ⟨j,mem_filter.mpr ⟨mem_range.mpr (by exact Nat.lt_succ_of_le hj),hl.trans hp'⟩,mem_Ico.mpr ⟨hl,hu⟩⟩

theorem dyadic_lower {P0 j : ℕ} : P0≤dyadicWidth P0 j := by
  unfold dyadicWidth
  exact Nat.le_mul_of_pos_left _ (by positivity)

theorem dyadic_sum {X P0 : ℕ} (hP : 0 < P0) :
    ∑ j ∈ dyadicRows X P0, (1:ℝ)/(dyadicWidth P0 j:ℝ) ≤ 2/(P0:ℝ) := by
  have hP' : 0 < (P0:ℝ) := by exact_mod_cast hP
  have hgeom (n : ℕ) : ∑ j ∈ range n, (1/2:ℝ)^j = 2-2*(1/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,pow_succ]
      ring
  calc
    _ ≤ ∑ j ∈ range (dyadicBudget X), (1:ℝ)/(dyadicWidth P0 j:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)
    _ = (1/(P0:ℝ))*(∑ j ∈ range (dyadicBudget X), (1/2:ℝ)^j) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      simp only [dyadicWidth,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,one_div_mul_one_div,mul_comm (P0:ℝ)]
    _ ≤ _ := by
      rw [hgeom,show 2/(P0:ℝ)=(1/(P0:ℝ))*2 by ring]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

theorem dyadic_budget_log {t : ℕ} (ht : 1 ≤ log (t:ℝ)) (ht₀ : 0<t) :
    (dyadicBudget (t^10):ℝ) ≤ 24*log (t:ℝ) := by
  let j := Nat.log 2 (2*t^10)
  have hp : 0 < 2*t^10 := by positivity
  have hj₀ : (2:ℝ)^j ≤ 2*(t:ℝ)^10 := by exact_mod_cast Nat.pow_log_le_self 2 hp.ne'
  have hj := log_le_log (by positivity : 0 < (2:ℝ)^j) hj₀
  rw [log_pow, log_mul (by norm_num : (2:ℝ)≠0) (by positivity), log_pow] at hj
  have hb := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  have hb' : (1:ℝ)/2≤log 2 := by norm_num at hb ⊢; exact hb
  have hh := mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (α:=ℝ) j)
  have hc := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hc' : log 2≤1 := by norm_num at hc; exact hc
  change ((j+1:ℕ):ℝ) ≤ _
  push_cast
  norm_num at hj
  linarith only [hj,hh,hc',ht]

theorem card_of_moduli {G : Finset ℕ} {X P0 : ℕ} (hX : 0 < X) (hP0 : 0 < P0)
    (hG : G ⊆ Ico X (2*X)) :
    ∑ n ∈ G, (count n : ℝ) ≤ (G.card:ℝ)*(P0.primeCounting:ℝ) +
      ∑ j ∈ dyadicRows X P0, ((badBox G (dyadicWidth P0 j)).card:ℝ) := by
  let T := (G ×ˢ range (2*X+1)).filter (fun np ↦ IsMP np.1 np.2)
  have hn (n : ℕ) (hn : n ∈ G) :
      count n = ((range (2*X+1)).filter (fun p ↦ IsMP n p)).card := by
    have hp : ∀ p, IsMP n p → p≤2*X := by
      intro p h
      have hn' := mem_Ico.mp (hG hn)
      have hp' := le_modulus_succ (hX.trans_le hn'.1) h
      omega
    rw [count,← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [Set.mem_setOf_eq,mem_coe,mem_filter,mem_range]
    exact ⟨fun h ↦ ⟨Nat.lt_succ_of_le (hp p h),h⟩,fun h ↦ h.2⟩
  have hT : (T.card:ℝ) = ∑ n ∈ G, (count n:ℝ) := by
    dsimp only [T]
    rw [card_eq_sum_ones,sum_filter,sum_product]
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    refine sum_congr rfl fun n hb ↦ ?_
    rw [hn n hb,card_eq_sum_ones,sum_filter,Nat.cast_sum]
    simp
  let U := G ×ˢ P0.primesLE
  let V := (dyadicRows X P0).biUnion fun j ↦ badBox G (dyadicWidth P0 j)
  have hTV : T ⊆ U∪V := by
    intro np hnp
    obtain ⟨hmem,hmp⟩ := mem_filter.mp hnp
    obtain ⟨hn,hp⟩ := mem_product.mp hmem
    have hp' : np.2≤2*X := by have := mem_range.mp hp; omega
    by_cases hh : np.2≤P0
    · exact mem_union.mpr (Or.inl (mem_product.mpr ⟨hn,Nat.mem_primesLE.mpr ⟨hh,prime_of_isMP hmp⟩⟩))
    · obtain ⟨j,hj,hp⟩ := dyadic_cover hP0 (le_of_not_ge hh) hp'
      exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_product.mpr ⟨hn,hp⟩,hmp⟩⟩))
  rw [← hT]
  calc
    _ ≤ ((U∪V).card:ℝ) := by exact_mod_cast card_le_card hTV
    _ ≤ (U.card:ℝ)+(V.card:ℝ) := by exact_mod_cast card_union_le U V
    _ ≤ _ := by
      have hV : (V.card:ℝ) ≤ ∑ j ∈ dyadicRows X P0, ((badBox G (dyadicWidth P0 j)).card:ℝ) := by
        exact_mod_cast card_biUnion_le
      apply add_le_add _ hV
      simp [U,card_product,Nat.primesLE_card_eq_primeCounting]

end
end ModularPrime451557

open Finset Filter Real
open scoped BigOperators Classical

namespace ModularPrime451557

noncomputable section

def startP (δ : ℝ) (t : ℕ) := ⌊δ*(t:ℝ)^5*log (t:ℝ)⌋₊+1

def widthA (t P : ℕ) := min (P/4096) (t^6)

def slopeK (X P A : ℕ) := (A*P)/(1024*X)

theorem startP_pos (δ : ℝ) (t : ℕ) : 0 < startP δ t := by
  unfold startP
  omega

theorem startP_ge (δ : ℝ) (t : ℕ) : δ*(t:ℝ)^5*log (t:ℝ) ≤ (startP δ t:ℝ) := by
  exact (Nat.lt_floor_add_one _).le.trans_eq (by simp [startP])

theorem startP_le {δ : ℝ} {t : ℕ} (h : 1 ≤ δ*(t:ℝ)^5*log (t:ℝ)) :
    (startP δ t:ℝ) ≤ 2*δ*(t:ℝ)^5*log (t:ℝ) := by
  unfold startP
  push_cast
  have ha := Nat.floor_le (zero_le_one.trans h)
  nlinarith only [ha,h]

theorem widthA_cases (t P : ℕ) : widthA t P = P/4096 ∨ widthA t P = t^6 := by
  unfold widthA
  exact min_cases _ _ |>.imp And.left And.left

theorem widthA_near {t P : ℕ} (h : widthA t P=P/4096) (hp : 4096≤P) : P≤8192*widthA t P := by
  rw [h]
  have hd := Nat.mod_add_div P 4096
  have hm := Nat.mod_lt P (by decide : 0 < (4096:ℕ))
  have hn : 1 ≤ P/4096 := (Nat.le_div_iff_mul_le (by decide : 0<(4096:ℕ))).2 (by simpa using hp)
  omega

theorem log_widthA {t P : ℕ} (hA : 0 < widthA t P) (ht : 0 < t) :
    log (widthA t P:ℝ) ≤ 6*log (t:ℝ) := by
  have hz : (widthA t P:ℝ) ≤ (t:ℝ)^6 := by exact_mod_cast (min_le_right (P/4096) (t^6))
  have hh := log_le_log (by exact_mod_cast hA : 0 < (widthA t P:ℝ)) hz
  rw [log_pow] at hh
  exact hh

theorem eventually_box_scales {δ : ℝ} (hδ : 0 < δ) (B N : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ P : ℕ, startP δ t≤P → P≤2*t^10 →
      BoxScale (t^10) P (widthA t P) (slopeK (t^10) P (widthA t P)) ∧
        N ≤ widthA t P ∧ 2*B ≤ slopeK (t^10) P (widthA t P) ∧ 4096 ≤ P := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (max N 4096),
    hlog.eventually_ge_atTop ((8192*((B:ℝ)+1))/δ)] with t ht hlg P hp₀ hp'
  let A := widthA t P
  let X := t^10
  let K := slopeK X P A
  have h4096 := (le_max_right N 4096).trans ht
  have ht₀ : 0 < t := by omega
  have htR : 0 < (t:ℝ) := by exact_mod_cast ht₀
  have hlg' : (8192:ℝ)*((B:ℝ)+1) ≤ δ*log (t:ℝ) := by
    have hh := (div_le_iff₀ hδ).1 hlg
    simpa only [Function.comp_apply,mul_comm δ] using hh
  have hp0 : 8192*(B+1)*t^5 ≤ P := by
    have hh := (mul_le_mul_of_nonneg_right hlg' (show 0≤(t:ℝ)^5 by positivity)).trans
      (show δ*log (t:ℝ)*(t:ℝ)^5 ≤ (P:ℝ) from
        (show δ*log (t:ℝ)*(t:ℝ)^5=δ*(t:ℝ)^5*log (t:ℝ) by ring).le.trans
          ((startP_ge δ t).trans (by exact_mod_cast hp₀)))
    exact_mod_cast hh
  have htl (j : ℕ) (hj : 0 < j) : t ≤ t^j := Nat.le_self_pow (Nat.ne_of_gt hj) _
  have h5 : t^5 ≤ A := by
    apply le_min
    · apply (Nat.le_div_iff_mul_le (by decide : 0<(4096:ℕ))).2
      have hz : 4096 ≤ 8192*(B+1) := by omega
      exact (by simpa [mul_comm] using Nat.mul_le_mul_right (t^5) hz :
        t^5*4096 ≤ 8192*(B+1)*t^5).trans hp0
    · rw [show (6:ℕ)=5+1 by decide,pow_succ]
      exact Nat.le_mul_of_pos_right _ ht₀
  have hA₀ : 0 < A := (pow_pos ht₀ _).trans_le h5
  have hXX : 0 < X := pow_pos ht₀ _
  have hAA : 128 ≤ A := (show 128 ≤ t by omega).trans ((htl 5 (by decide)).trans h5)
  have hAX : 4096*A ≤ X := by
    have h5' : 4096 ≤ t^4 := h4096.trans (htl 4 (by decide))
    calc
      _ ≤ 4096*t^6 := Nat.mul_le_mul_left _ (min_le_right _ _)
      _ ≤ t^4*t^6 := Nat.mul_le_mul_right _ h5'
      _ = _ := by dsimp [X]; rw [← pow_add]
  have hAP : 4096*A ≤ P := by
    have ha : A ≤ P/4096 := min_le_left _ _
    exact (by simpa [mul_comm] using Nat.mul_le_mul_right 4096 ha :
      4096*A ≤ P/4096*4096).trans (Nat.div_mul_le_self _ _)
  have hPA : 8192*(B+1)*X ≤ A*P := by
    have := Nat.mul_le_mul h5 hp0
    rwa [show t^5*(8192*(B+1)*t^5)=8192*(B+1)*X by dsimp [X]; ring] at this
  have hK : 8*(B+1) ≤ K := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0<1024*X)).2
    calc
      _ = 8192*(B+1)*X := by ring
      _ ≤ _ := hPA
  have hKle : 1024*K*X ≤ A*P := by
    have hh := Nat.div_mul_le_self (A*P) (1024*X)
    change K*(1024*X) ≤ _ at hh
    convert hh using 1 <;> ring
  have hKge : A*P ≤ 2048*K*X := by
    have hh := Nat.mod_add_div (A*P) (1024*X)
    have hrem := Nat.mod_lt (A*P) (by positivity : 0<1024*X)
    have h1 : 1≤K := by omega
    have hm := Nat.mul_le_mul_right (1024*X) h1
    dsimp only [K,slopeK] at *
    nlinarith only [hh,hrem,hm]
  have h4096P : 4096≤P := (Nat.le_mul_of_pos_right 4096 hA₀).trans hAP
  refine ⟨⟨hXX,hAA,hAP,hAX,?_,hKle,hKge⟩,?_,?_,h4096P⟩
  · change P≤2*X at hp'
    omega
  · exact (le_max_left _ _).trans (ht.trans ((htl 5 (by decide)).trans h5))
  · change 2*B ≤ K
    omega

end
end ModularPrime451557

open Finset Filter Real
open scoped BigOperators Classical

namespace ModularPrime451557

noncomputable section

def errorCoeff (D : Finset ℕ) : ℝ :=
  72*hugeC*((D.card:ℝ)^2/(totalMass D)^2+1)

theorem errorCoeff_pos (D : Finset ℕ) : 0 < errorCoeff D := by
  unfold errorCoeff
  have := hugeC_pos
  positivity

theorem eventual_row_bound {δ : ℝ} (hδ : 0 < δ) {D : Finset ℕ} {B : ℕ}
    (hB : 0 < B) (hD : GoodDivisors D B) (hS : 0 < totalMass D) :
    ∀ᶠ t : ℕ in atTop, ∀ P : ℕ, startP δ t≤P → P≤2*t^10 →
      let X := t^10
      let G := goodModuli D X
      ((badBox G P).card:ℝ) ≤ (X:ℝ)*
        (6*hugeC*(X:ℝ)*log (t:ℝ)/((P:ℝ)*totalMass D)
          +errorCoeff D*(t:ℝ)^4*(log (t:ℝ))^2) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_primeMass hB)
  obtain ⟨N',hN'⟩ := eventually_atTop.mp (eventually_primeMass (by decide : 0<(1:ℕ)))
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_box_scales hδ B (max N N'),eventually_ge_atTop (2:ℕ),
    hlog.eventually_ge_atTop 1] with t hsc ht hH P hPl hPu
  let X := t^10
  let G := goodModuli D X
  let A := widthA t P
  let K := slopeK X P A
  let H := log (t:ℝ)
  obtain ⟨hb,hAN,hK,hP⟩ := hsc P hPl hPu
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hc := hugeC_pos
  have ht₀ : 0 < (t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have ht₁ : (1:ℝ) ≤ t := by exact_mod_cast (show 1≤t by omega)
  have hX₀ : 0 < (X:ℝ) := by exact_mod_cast hb.Xpos
  have hA₀ : 0 < (A:ℝ) := by exact_mod_cast (show 0<A by have := hb.Alarge; omega)
  have hAl : 0 < log (A:ℝ) := log_pos (by exact_mod_cast (show 1<A by have := hb.Alarge; omega))
  have hp₀ : 0 < (P:ℝ) := by exact_mod_cast hb.Ppos
  have hlogA : log (A:ℝ) ≤ 6*H := log_widthA (by exact_mod_cast hA₀) (by omega)
  have hlogA₂ : (log (A:ℝ))^2 ≤ (6*H)^2 := pow_le_pow_left₀ hAl.le hlogA _
  have hG : G ⊆ Ico X (2*X) := filter_subset _ _
  have ht₂ : (t:ℝ)^2 ≤ (t:ℝ)^4 := by
    have hh : (1:ℝ) ≤ (t:ℝ)^2 := one_le_pow₀ ht₁
    nlinarith only [mul_le_mul_of_nonneg_right hh (show 0≤(t:ℝ)^2 by positivity)]
  have hA₂ : (A:ℝ)^2/(X:ℝ) ≤ (t:ℝ)^2 := by
    have hh : (A:ℝ)≤(t:ℝ)^6 := by exact_mod_cast (min_le_right (P/4096) (t^6))
    have hp := pow_le_pow_left₀ hA₀.le hh 2
    rw [div_le_iff₀ hX₀]
    dsimp only [X]
    push_cast
    convert hp using 1 <;> ring
  obtain hnear|hfar := widthA_cases t P
  · have hm := near_box_bound hb (widthA_near hnear hP) hD
      (fun d hd ↦ (Nat.mul_le_mul_left 2 (hD d hd).2).trans hK) hS hG
      (fun _ hn ↦ (mem_filter.mp hn).2)
      (fun d hd ↦ hN A ((le_max_left N N').trans hAN) d (hD.pos hd) (hD d hd).2)
    refine hm.trans (mul_le_mul_of_nonneg_left ?_ hX₀.le)
    rw [mul_add]
    apply add_le_add
    · calc
        _ ≤ hugeC*((X:ℝ)*(6*H)/((P:ℝ)*totalMass D)) := by gcongr
        _ = _ := by ring
    · have hA' : (1:ℝ)+(A:ℝ)^2/(X:ℝ) ≤ 2*(t:ℝ)^4 := by
        have ht4 : (1:ℝ) ≤ (t:ℝ)^4 := one_le_pow₀ ht₁
        linarith only [ht4,hA₂,ht₂]
      calc
        _ ≤ hugeC*((D.card:ℝ)^2*(2*(t:ℝ)^4)*(6*H)^2/(totalMass D)^2) := by gcongr
        _ = (72*hugeC*((D.card:ℝ)^2/(totalMass D)^2))*(t:ℝ)^4*H^2 := by ring
        _ ≤ _ := by
          unfold errorCoeff
          gcongr
          linarith
  · have hfar' : A=t^6 := hfar
    have hAZ : 2*X≤A^2 := by
      rw [hfar']
      dsimp only [X]
      have hh : 2≤t^2 := le_trans ht (Nat.le_self_pow (by decide : (2:ℕ)≠0) _)
      have hp := Nat.mul_le_mul_right (t^10) hh
      convert hp using 1 <;> ring
    have hk₂ : 2≤K := (Nat.mul_le_mul_left 2 hB).trans hK
    have hm := far_box_bound hb (by omega : X≤A^2) ((show P≤2*X from hPu).trans hAZ)
      hk₂ hG (hN' A ((le_max_right N N').trans hAN) 1 (by decide) (by decide))
    refine hm.trans (mul_le_mul_of_nonneg_left ?_ hX₀.le)
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have hXA : (X:ℝ)/(A:ℝ) = (t:ℝ)^4 := by
      rw [hfar']
      dsimp only [X]
      push_cast
      field_simp
    have hXA' : (X:ℝ)*log (A:ℝ)/(A:ℝ) ≤ 6*(t:ℝ)^4*H := by
      rw [show (X:ℝ)*log (A:ℝ)/(A:ℝ)=((X:ℝ)/(A:ℝ))*log (A:ℝ) by ring,hXA]
      exact (mul_le_mul_of_nonneg_left hlogA (by positivity)).trans_eq (by ring)
    have hHX : H ≤ H^2 := by
      have hh : 1 ≤ H := hH
      nlinarith only [mul_le_mul_of_nonneg_left hh hH₀.le]
    have hAX' : (A:ℝ)^2/(X:ℝ)*(log (A:ℝ))^2 ≤ 36*(t:ℝ)^4*H^2 := by
      refine (mul_le_mul (hA₂.trans ht₂) hlogA₂ (sq_nonneg _) (by positivity)).trans_eq ?_
      ring
    have hsum : (X:ℝ)*log (A:ℝ)/(A:ℝ)+(A:ℝ)^2/(X:ℝ)*(log (A:ℝ))^2 ≤ 42*(t:ℝ)^4*H^2 := by
      have hh := hXA'.trans (mul_le_mul_of_nonneg_left hHX (show 0≤6*(t:ℝ)^4 by positivity))
      exact (add_le_add hh hAX').trans_eq (by ring)
    calc
      _ ≤ hugeC*(42*(t:ℝ)^4*H^2) := mul_le_mul_of_nonneg_left hsum hc.le
      _ = (42*hugeC)*(t:ℝ)^4*H^2 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        unfold errorCoeff
        have hh : 0 ≤ (D.card:ℝ)^2/(totalMass D)^2 := by positivity
        nlinarith only [mul_nonneg hc.le hh,hc.le]

theorem eventual_small_bound {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℕ in atTop, ((startP δ t).primeCounting:ℝ) ≤ 2*δ*(t:ℝ)^5 := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp prime_count_scale
  obtain ⟨N,hN⟩ := exists_nat_ge a
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (max N 2), hlog.eventually_ge_atTop (max 1 (1/δ))]
    with t ht hH
  let H := log (t:ℝ)
  let P := startP δ t
  have ht₀ : 0 < (t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have ht₁ : (1:ℝ) ≤ t := by exact_mod_cast (show 1≤t by omega)
  have hH₁ : 1≤H := (le_max_left _ _).trans hH
  have hδH : 1≤δ*H := by
    have hh : 1/δ ≤ H := (le_max_right _ _).trans hH
    rw [div_le_iff₀ hδ,mul_comm] at hh
    exact hh
  have hP : (t:ℝ)^5≤(P:ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hδH (show 0≤(t:ℝ)^5 by positivity)
    have hh' : (t:ℝ)^5 ≤ δ*(t:ℝ)^5*H := by nlinarith only [hh]
    exact hh'.trans (startP_ge δ t)
  have ht₅ : (t:ℝ) ≤ (t:ℝ)^5 := by
    exact_mod_cast Nat.le_self_pow (by decide : (5:ℕ)≠0) t
  have haP : a≤(P:ℝ) := hN.trans ((by exact_mod_cast (le_max_left N 2).trans ht : (N:ℝ) ≤ t).trans (ht₅.trans hP))
  have hpLg : 5*H ≤ log (P:ℝ) := by
    have h := log_le_log (by positivity : 0<(t:ℝ)^5) hP
    rwa [log_pow] at h
  have hpLg' : 0 < log (P:ℝ) := by linarith only [hpLg,hH₁]
  have hstart : (P:ℝ)≤2*δ*(t:ℝ)^5*H := startP_le (by
    have hh : (1:ℝ) ≤ (t:ℝ)^5 := one_le_pow₀ ht₁
    nlinarith only [mul_le_mul_of_nonneg_right hδH (show 0≤(t:ℝ)^5 by positivity),hh])
  have hlog2 : log 2≤1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh
    exact hh
  calc
    (P.primeCounting:ℝ) ≤ 3*log 2*(P:ℝ)/log (P:ℝ) := by simpa only [Nat.floor_natCast] using (ha _ haP).2
    _ ≤ _ := by
      apply (div_le_iff₀ hpLg').2
      have h1 := mul_le_mul_of_nonneg_right hlog2 (show 0≤3*(P:ℝ) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hpLg (show 0≤2*δ*(t:ℝ)^5 by positivity)
      have h3 := mul_le_mul_of_nonneg_left hstart (show 0≤(3:ℝ) by norm_num)
      have h4 : 0≤δ*(t:ℝ)^5*H := by positivity
      nlinarith only [h1,h2,h3,h4]

theorem no_eventual_lower {c : ℝ} (hc : 0<c) :
    ¬ (∀ᶠ n : ℕ in atTop, c*sqrt (n:ℝ)≤(count n:ℝ)) := by
  intro hlower
  let δ := c/100
  have hδ : 0<δ := by dsimp only [δ]; positivity
  obtain ⟨D,hD,hSmin⟩ := primes_large_mass (1000*hugeC/(δ*c))
  have hSmin : 1000*hugeC/(δ*c) < totalMass D := hSmin
  have hcC := hugeC_pos
  have hS : 0<totalMass D := (by positivity : 0<1000*hugeC/(δ*c)).trans hSmin
  let B := D.sup id+1
  have hB : 0<B := by dsimp [B]; omega
  have hDiv : GoodDivisors D B := by
    intro d hd
    refine ⟨Or.inr (hD d hd).1,?_⟩
    have hh := Finset.le_sup (f:=id) hd
    dsimp [B] at *
    omega
  obtain ⟨n0,hn0⟩ := eventually_atTop.mp hlower
  let E := errorCoeff D
  have hE : 0<E := errorCoeff_pos D
  have hsmall := (isLittleO_log_rpow_rpow_atTop (s:=1) 3 (by norm_num)).bound
    (show 0 < c/(240*E) by positivity)
  have hg := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hsmall
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hall := (eventual_row_bound hδ hB hDiv hS).and (eventual_small_bound hδ)
  have hev := (hall.and hg).and ((hlog.eventually_ge_atTop 1).and (eventually_ge_atTop (max 20 n0)))
  obtain ⟨t,⟨⟨hrows,hpcount⟩,hsmall'⟩,hH,ht⟩ := hev.exists
  let X := t^10
  let P := startP δ t
  let G := goodModuli D X
  let H := log (t:ℝ)
  let J := dyadicRows X P
  have ht₀ : 0<t := by omega
  have htr : 0<(t:ℝ) := by exact_mod_cast ht₀
  have hHr : 0<H := zero_lt_one.trans_le hH
  have hX : 0<X := pow_pos ht₀ _
  have hX' : 0<(X:ℝ) := by exact_mod_cast hX
  have hP : 0<P := startP_pos _ _
  have hP' : 0<(P:ℝ) := by exact_mod_cast hP
  have hG : G ⊆ Ico X (2*X) := filter_subset _ _
  have hXt : t≤X := Nat.le_self_pow (by decide : (10:ℕ)≠0) _
  have hGlo := good_card (show 20≤X by omega) hD hS
  have hGup : (G.card:ℝ)≤(X:ℝ) := by
    have hle := card_le_card hG
    change G.card≤(slopes X).card at hle
    rw [card_slopes] at hle
    exact_mod_cast hle
  have hslo : (X:ℝ)*(c*(t:ℝ)^5)/2 ≤ ∑ n ∈ G,(count n:ℝ) := calc
    _ ≤ (G.card:ℝ)*(c*(t:ℝ)^5) := by
      rw [show (X:ℝ)*(c*(t:ℝ)^5)/2=((X:ℝ)/2)*(c*(t:ℝ)^5) by ring]
      exact mul_le_mul_of_nonneg_right hGlo (by positivity)
    _ = ∑ n ∈ G,c*(t:ℝ)^5 := by simp [nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun n hn ↦ by
      have hnX := (mem_Ico.mp (hG hn)).1
      have hnN : n0≤n := by omega
      have hs : (t:ℝ)^5 ≤ sqrt (n:ℝ) := by
        have hh := Real.sqrt_le_sqrt (show (t:ℝ)^10≤(n:ℝ) by exact_mod_cast hnX)
        rwa [show (t:ℝ)^10=((t:ℝ)^5)^2 by ring,Real.sqrt_sq (by positivity)] at hh
      exact (mul_le_mul_of_nonneg_left hs hc.le).trans (hn0 n hnN)
  have hsmallBox : (G.card:ℝ)*(P.primeCounting:ℝ) ≤ (X:ℝ)*(c*(t:ℝ)^5/50) := by
    refine (mul_le_mul hGup hpcount (by positivity) hX'.le).trans_eq ?_
    dsimp only [δ]
    ring
  have hJ : (J.card:ℝ)≤24*H := by
    apply le_trans _ (dyadic_budget_log hH ht₀)
    have hh := card_le_card (filter_subset (fun j ↦ dyadicWidth P j≤2*X) (range (dyadicBudget X)))
    rw [card_range] at hh
    exact_mod_cast hh
  have hmainCoeff :
      (6*hugeC*(X:ℝ)*H/totalMass D)*(2/(P:ℝ)) ≤ c*(t:ℝ)^5/20 := by
    have hbase : δ*(t:ℝ)^5*H≤(P:ℝ) := startP_ge δ t
    have h1 : 12*hugeC/(δ*totalMass D) ≤ c/20 := by
      have hh := (div_lt_iff₀ (show 0<δ*c by positivity)).1 hSmin
      apply (div_le_iff₀ (show 0<δ*totalMass D by positivity)).2
      nlinarith only [hh,hcC.le]
    calc
      _ ≤ (12*hugeC/(δ*totalMass D))*(t:ℝ)^5 := by
        have hinv := one_div_le_one_div_of_le (show 0<δ*(t:ℝ)^5*H by positivity) hbase
        have hh := mul_le_mul_of_nonneg_left hinv (show 0≤12*hugeC*(X:ℝ)*H/(totalMass D) by positivity)
        refine (show (6*hugeC*(X:ℝ)*H/totalMass D)*(2/(P:ℝ)) =
            (12*hugeC*(X:ℝ)*H/totalMass D)*(1/(P:ℝ)) by ring).le.trans (hh.trans_eq ?_)
        dsimp only [X]
        push_cast
        field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring)
  have herror : (J.card:ℝ)*(E*(t:ℝ)^4*H^2) ≤ c*(t:ℝ)^5/10 := by
    have hlg : H^3 ≤ (c/(240*E))*(t:ℝ) := by
      have ha := hsmall'
      change ‖(log (t:ℝ))^(3:ℝ)‖ ≤ _ at ha
      rw [Real.rpow_ofNat,rpow_one,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg htr.le] at ha
      exact ha
    calc
      _ ≤ 24*H*(E*(t:ℝ)^4*H^2) := mul_le_mul_of_nonneg_right hJ (by positivity)
      _ = (24*E*(t:ℝ)^4)*H^3 := by ring
      _ ≤ (24*E*(t:ℝ)^4)*((c/(240*E))*(t:ℝ)) :=
        mul_le_mul_of_nonneg_left hlg (by positivity)
      _ = _ := by field_simp; ring
  have hsums : ∑ j ∈ J, ((badBox G (dyadicWidth P j)).card:ℝ) ≤
      (X:ℝ)*(c*(t:ℝ)^5/20+c*(t:ℝ)^5/10) := calc
    _ ≤ ∑ j ∈ J, (X:ℝ)*((6*hugeC*(X:ℝ)*H/totalMass D)*(1/(dyadicWidth P j:ℝ))+
        E*(t:ℝ)^4*H^2) := by
      refine sum_le_sum fun j hj ↦ ?_
      have hh := hrows _ dyadic_lower (mem_filter.mp hj).2
      refine hh.trans_eq ?_
      change (X:ℝ)*(6*hugeC*(X:ℝ)*H/((dyadicWidth P j:ℝ)*totalMass D)+E*(t:ℝ)^4*H^2)=_
      ring
    _ = (X:ℝ)*((6*hugeC*(X:ℝ)*H/totalMass D)*(∑ j ∈ J, 1/(dyadicWidth P j:ℝ))+
        (J.card:ℝ)*(E*(t:ℝ)^4*H^2)) := by
      rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      ((mul_le_mul_of_nonneg_left (dyadic_sum hP) (by positivity)).trans hmainCoeff) herror) hX'.le
  have hupper := (card_of_moduli hX hP hG).trans (add_le_add hsmallBox hsums)
  have hpositive : 0 < (X:ℝ)*(c*(t:ℝ)^5) := by positivity
  nlinarith only [hslo.trans hupper,hpositive]

end
end ModularPrime451557

open Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_451557.main) := by
  rintro ⟨c, u, hc, hu, hl⟩
  exact ModularPrime451557.no_eventual_lower hc (hl.mono fun _ h ↦ h.1)
