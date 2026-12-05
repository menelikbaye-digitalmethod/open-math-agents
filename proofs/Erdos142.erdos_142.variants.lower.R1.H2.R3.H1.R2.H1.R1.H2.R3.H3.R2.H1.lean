import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R3_H3_R2

/-! A Cauchy–Schwarz bound for five-term progressions. -/

open Finset
open scoped BigOperators

namespace FiveCount

variable {K : Type*} [Field K]

abbrev delta (f : K → ℝ) (h x : K) := f x * f (x + h)

def cube {A R : Type*} [Add A] [Fintype A] [AddCommMonoid R] [Module ℚ≥0 R] [Mul R] :
    ℕ → (A → R) → R
  | 0, f => 𝔼 x, f x
  | n + 1, f => 𝔼 h, cube n (fun x => f x * f (x + h))

/-- A product of bounded functions of the forms x + c d, each with nonzero slope. -/
def Factors : ℕ → (K → K → ℝ) → Prop
  | 0, W => ∀ x d, W x d = 1
  | n + 1, W => ∃ (c : K) (g : K → ℝ) (V : K → K → ℝ), c ≠ 0 ∧
      (∀ x, |g x| ≤ 1) ∧ Factors n V ∧ ∀ x d, W x d = g (x + c * d) * V x d

lemma factors_shift {n : ℕ} {W : K → K → ℝ} (H : Factors n W) (h t : K) :
    Factors n (fun x d => W x d * W (x + h) (d + t)) := by
  induction n generalizing W with
  | zero => intro x d; dsimp only; rw [H x d, H (x + h) (d + t), one_mul]
  | succ n ih =>
    obtain ⟨c, g, V, hc, hg, hV, he⟩ := H
    refine ⟨c, delta g (h + c * t), _, hc, ?_, ih hV, ?_⟩
    · intro x
      simpa only [delta, abs_mul, one_mul] using
        mul_le_mul (hg x) (hg (x + (h + c * t))) (abs_nonneg _) zero_le_one
    · intro x d
      dsimp only
      rw [he x d, he (x + h) (d + t)]
      simp only [delta]
      rw [show x + h + c * (d + t) = x + c * d + (h + c * t) by ring]
      ring

lemma factors_cons {n : ℕ} {V : K → K → ℝ} (c : K) (hc : c ≠ 0)
    (g : K → ℝ) (hg : ∀ x, |g x| ≤ 1) (hV : Factors n V) :
    Factors (n + 1) (fun x d => g (x + c * d) * V x d) :=
  ⟨c, g, V, hc, hg, hV, fun _ _ => rfl⟩

variable [Fintype K]

lemma cs (g v : K → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    (𝔼 x, g x * v x) ^ 2 ≤ 𝔼 x, v x ^ 2 := by
  have hg2 : (𝔼 x, g x ^ 2) ≤ 1 := Finset.expect_le univ_nonempty fun x _ => by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hg x) 2
  exact (expect_mul_sq_le_sq_mul_sq univ g v).trans
    ((mul_le_mul_of_nonneg_right hg2 (expect_nonneg fun _ _ => sq_nonneg _)).trans_eq (one_mul _))

lemma jensen (n : ℕ) (v : K → ℝ) : (𝔼 x, v x) ^ (2 ^ n) ≤ 𝔼 x, (v x) ^ (2 ^ n) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    have hs : (𝔼 x, v x) ^ 2 ≤ 𝔼 x, v x ^ 2 := by
      simpa using cs (fun _ => 1) v (by simp)
    simp only [pow_succ' 2 n, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) hs _).trans (ih fun x => v x ^ 2)

lemma avg_shift (v : K → ℝ) (b : K) : (𝔼 x, v (x + b)) = 𝔼 x, v x :=
  Fintype.expect_equiv (Equiv.addRight b) _ _ (fun _ => rfl)

lemma correlation_shift (c : K) (v : K → K → ℝ) :
    (𝔼 d, 𝔼 x, v (x + c * d) d) = 𝔼 d, 𝔼 x, v x d := by
  exact expect_congr rfl fun d _ => avg_shift (fun x => v x d) _

/-- Holding x + c d fixed allows Cauchy–Schwarz to remove its bounded factor. -/
lemma cs_step (c : K) (g : K → ℝ) (P : K → K → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    (𝔼 d, 𝔼 x, g (x + c * d) * P x d) ^ 2 ≤
      𝔼 t, 𝔼 d, 𝔼 x, P x d * P (x + (-c) * t) (d + t) := by
  let Q (y d : K) := P (y - c * d) d
  have hchange : (𝔼 d, 𝔼 x, g (x + c * d) * P x d) = 𝔼 y, g y * 𝔼 d, Q y d := by
    calc
      _ = 𝔼 d, 𝔼 x, g x * Q x d := by
        simpa only [Q, add_sub_cancel_right] using
          correlation_shift c (fun x d => g x * Q x d)
      _ = _ := by simp_rw [mul_expect]; exact expect_comm ..
  rw [hchange]
  refine (cs g (fun y => 𝔼 d, Q y d) hg).trans_eq ?_
  have hsq (y : K) : (𝔼 d, Q y d) ^ 2 = 𝔼 t, 𝔼 d, Q y d * Q y (d + t) := by
    calc
      _ = 𝔼 d, 𝔼 t, Q y d * Q y (d + t) := by
        rw [sq, Fintype.expect_mul_expect]
        apply expect_congr rfl
        intro d _
        simpa only [add_comm d] using (avg_shift (fun t => Q y d * Q y t) d).symm
      _ = _ := expect_comm ..
  simp_rw [hsq]
  rw [expect_comm]
  apply expect_congr rfl
  intro t _
  rw [expect_comm]
  apply expect_congr rfl
  intro d _
  simpa only [Q, sub_eq_add_neg, mul_add, neg_add_rev, neg_mul, add_assoc, add_comm, add_left_comm] using
    avg_shift (fun x => P x d * P (x + (-c) * t) (d + t)) (-(c * d))

lemma uniformity_bound {n : ℕ} (f : K → ℝ) {W : K → K → ℝ} (H : Factors n W) :
    (𝔼 d, 𝔼 x, f x * W x d) ^ (2 ^ n) ≤ cube n f := by
  induction n generalizing f W with
  | zero =>
    simp only [show ∀ x d, W x d = 1 from H, mul_one, Fintype.expect_const, pow_zero,
      pow_one, cube, le_refl]
  | succ n ih =>
    obtain ⟨c, g, V, hc, hg, hV, he⟩ := H
    let B (t : K) := 𝔼 d, 𝔼 x, delta f ((-c) * t) x * (V x d * V (x + (-c) * t) (d + t))
    have hs : (𝔼 d, 𝔼 x, f x * W x d) ^ 2 ≤ 𝔼 t, B t := by
      simpa only [he, B, delta, mul_assoc, mul_comm, mul_left_comm] using
        cs_step c g (fun x d => f x * V x d) hg
    calc
      _ = ((𝔼 d, 𝔼 x, f x * W x d) ^ 2) ^ (2 ^ n) := by rw [pow_succ' 2 n, pow_mul]
      _ ≤ (𝔼 t, B t) ^ (2 ^ n) := pow_le_pow_left₀ (sq_nonneg _) hs _
      _ ≤ 𝔼 t, B t ^ (2 ^ n) := jensen n B
      _ ≤ 𝔼 t, cube n (delta f ((-c) * t)) := by
        exact expect_le_expect fun t _ => ih _ (factors_shift hV ((-c) * t) t)
      _ = _ := Fintype.expect_equiv (Equiv.mulLeft₀ (-c) (neg_ne_zero.mpr hc)) _ _ (fun _ => rfl)

lemma four_other (f u v w z : K → ℝ) (k a b c e : K)
    (ha : a ≠ k) (hb : b ≠ k) (hc : c ≠ k) (he : e ≠ k)
    (hu : ∀ x, |u x| ≤ 1) (hv : ∀ x, |v x| ≤ 1)
    (hw : ∀ x, |w x| ≤ 1) (hz : ∀ x, |z x| ≤ 1) :
    (𝔼 d, 𝔼 x, f (x + k * d) * u (x + a * d) * v (x + b * d) * w (x + c * d) * z (x + e * d)) ^ 16 ≤
      cube 4 f := by
  let W (x d : K) := u (x + (a - k) * d) * (v (x + (b - k) * d) * (w (x + (c - k) * d) *
    (z (x + (e - k) * d) * 1)))
  have hW : Factors 4 W :=
    factors_cons _ (sub_ne_zero.mpr ha) u hu <|
    factors_cons _ (sub_ne_zero.mpr hb) v hv <|
    factors_cons _ (sub_ne_zero.mpr hc) w hw <|
    factors_cons _ (sub_ne_zero.mpr he) z hz (fun _ _ => rfl)
  have h := uniformity_bound f hW
  rw [← correlation_shift k (fun x d => f x * W x d)] at h
  have shift (x d s : K) : x + k * d + (s - k) * d = x + s * d := by ring
  simpa only [W, shift, mul_one, mul_assoc, show 2 ^ 4 = 16 by decide] using h

def progression {R : Type*} [AddCommMonoid R] [Module ℚ≥0 R] [Mul R] (u v w z s : K → R) :=
  𝔼 d, 𝔼 x, u x * v (x + d) * w (x + 2 * d) * z (x + 3 * d) * s (x + 4 * d)

lemma four_sum {a b c d C : ℝ} (ha : a ^ 16 ≤ C) (hb : b ^ 16 ≤ C)
    (hc : c ^ 16 ≤ C) (hd : d ^ 16 ≤ C) : (a + b + c + d) ^ 16 ≤ 4 ^ 16 * C := by
  have hC : 0 ≤ C := (Even.pow_nonneg (by decide : Even 16) a).trans ha
  let B := C ^ (16 : ℝ)⁻¹
  have hB {x : ℝ} (hx : x ^ 16 ≤ C) : |x| ≤ B := by
    apply (Real.le_rpow_inv_iff_of_pos (abs_nonneg x) hC (by norm_num : (0 : ℝ) < 16)).2
    simpa only [Real.rpow_ofNat, Even.pow_abs (by decide : Even 16)] using hx
  have hs : |a + b + c + d| ≤ 4 * B := by
    linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b, hB ha, hB hb, hB hc, hB hd]
  have hpow : B ^ 16 = C := Real.rpow_inv_natCast_pow hC (by decide : (16 : ℕ) ≠ 0)
  simpa only [Even.pow_abs (by decide : Even 16), mul_pow, hpow] using
    pow_le_pow_left₀ (abs_nonneg _) hs 16

lemma discrepancy {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (I : ZMod p → ℝ) (α : ℝ) (hI : ∀ x, |I x| ≤ 1) (hα : |α| ≤ 1) :
    (progression I I I I I - progression I (fun _ => α) (fun _ => α)
        (fun _ => α) (fun _ => α)) ^ 16 ≤
      4 ^ 16 * cube 4 (fun x => I x - α) := by
  let f := fun x => I x - α
  let A : ZMod p → ℝ := fun _ => α
  have hA : ∀ x, |A x| ≤ 1 := fun _ => hα
  have hne (i j : ℕ) (sep : i < 7 ∧ j < 7 ∧ i ≠ j) :
      (i : ZMod p) ≠ (j : ZMod p) := by
    intro eq
    have eqv := congrArg ZMod.val eq
    apply sep.2.2
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (sep.1.trans_le hp),
      Nat.mod_eq_of_lt (sep.2.1.trans_le hp)] using eqv
  -- Replace the last four indicator factors by their mean, one at a time.
  have h₁ : (progression I f I I I) ^ 16 ≤ cube 4 f := by
    simpa only [progression, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      mul_zero, mul_one, zero_mul, add_zero, one_mul, mul_assoc, mul_comm, mul_left_comm] using
      four_other f I I I I _ _ _ _ _
        (hne 0 1 (by decide)) (hne 2 1 (by decide))
        (hne 3 1 (by decide)) (hne 4 1 (by decide))
        hI hI hI hI
  have h₂ : (progression I A f I I) ^ 16 ≤ cube 4 f := by
    simpa only [progression, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      mul_zero, mul_one, zero_mul, add_zero, one_mul, mul_assoc, mul_comm, mul_left_comm] using
      four_other f I A I I _ _ _ _ _
        (hne 0 2 (by decide)) (hne 1 2 (by decide))
        (hne 3 2 (by decide)) (hne 4 2 (by decide))
        hI hA hI hI
  have h₃ : (progression I A A f I) ^ 16 ≤ cube 4 f := by
    simpa only [progression, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      mul_zero, mul_one, zero_mul, add_zero, one_mul, mul_assoc, mul_comm, mul_left_comm] using
      four_other f I A A I _ _ _ _ _
        (hne 0 3 (by decide)) (hne 1 3 (by decide))
        (hne 2 3 (by decide)) (hne 4 3 (by decide))
        hI hA hA hI
  have h₄ : (progression I A A A f) ^ 16 ≤ cube 4 f := by
    simpa only [progression, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      mul_zero, mul_one, zero_mul, add_zero, one_mul, mul_assoc, mul_comm, mul_left_comm] using
      four_other f I A A A _ _ _ _ _
        (hne 0 4 (by decide)) (hne 1 4 (by decide))
        (hne 2 4 (by decide)) (hne 3 4 (by decide))
        hI hA hA hA
  have ht : progression I I I I I - progression I A A A A =
      progression I f I I I + progression I A f I I + progression I A A f I + progression I A A A f := by
    unfold progression
    simp only [← expect_add_distrib, ← expect_sub_distrib]
    apply expect_congr rfl
    intro d _
    apply expect_congr rfl
    intro x _
    dsimp [f, A]
    ring
  rw [show (fun _ : ZMod p => α) = A from rfl, ht]
  exact four_sum h₁ h₂ h₃ h₄

lemma free_count {p : ℕ} [Fact p.Prime] (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E) :
    let I := fun x => if x ∈ E then (1 : ℝ) else 0
    progression I I I I I = (E.card : ℝ) / (p : ℝ) ^ 2 := by
  classical
  intro I
  have hsum : (∑ x, I x) = (E.card : ℝ) := by simp [I]
  have hprod (d x : ZMod p) :
      I x * I (x + d) * I (x + 2 * d) * I (x + 3 * d) * I (x + 4 * d) =
        if d = 0 then I x else 0 := by
    by_cases hd : d = 0
    · subst d
      by_cases hx : x ∈ E <;> simp [I, hx]
    · have hm : ¬ ∀ i : ℕ, i < 5 → x + (i : ZMod p) * d ∈ E :=
        fun H => hfree ⟨x, d, hd, H⟩
      push Not at hm
      obtain ⟨i, hi, hi'⟩ := hm
      interval_cases i <;> norm_num at hi' <;> simp [I, hd, hi']
  simp only [progression, Fintype.expect_eq_sum_div_card, ZMod.card, hprod, ← Finset.sum_div]
  rw [sum_eq_single (0 : ZMod p)]
  · simp [hsum, div_div, sq]
  · intro d _ hd
    simp [hd]
  · simp

/-- Clear the two progression averages and the five cube averages. -/
lemma rescale {N A α S : ℝ} (hN : 0 < N)
    (h : (A / N ^ 2 - α ^ 5) ^ 16 ≤ 4 ^ 16 * (S / N ^ 5)) :
    (A - α ^ 5 * N ^ 2) ^ 16 ≤ 4 ^ 16 * N ^ 27 * S := by
  calc
    _ = (A / N ^ 2 - α ^ 5) ^ 16 * (N ^ 2) ^ 16 := by
      rw [← mul_pow, sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ hN.ne')]
    _ ≤ (4 ^ 16 * (S / N ^ 5)) * (N ^ 2) ^ 16 :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by field_simp

lemma cube_four {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) :
    cube 4 f = (∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
          (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
          (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
          ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
          (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))) / (p : ℝ) ^ 5 := by
  simp only [cube, Fintype.expect_eq_sum_div_card, ZMod.card, ← Finset.sum_div, div_div,
    pow_succ, pow_zero, one_mul, add_comm, add_left_comm, mul_assoc]

end FiveCount

open FiveCount

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R3_H3_R2.H1 := by
  classical
  intro p hp hp7 E hfree
  let I (x : ZMod p) : ℝ := if x ∈ E then 1 else 0
  let α : ℝ := (E.card : ℝ) / (p : ℝ)
  let f (x : ZMod p) := I x - α
  have hpR : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hI : ∀ x, |I x| ≤ 1 := by
    intro x
    by_cases hx : x ∈ E <;> simp [I, hx]
  have hmean : (𝔼 x, I x) = α := by
    simp [I, α, Fintype.expect_eq_sum_div_card]
  have hα : |α| ≤ 1 := by
    rw [← hmean]
    exact (abs_expect_le univ I).trans (expect_le univ_nonempty fun x _ => hI x)
  have hconst : progression I (fun _ => α) (fun _ => α) (fun _ => α) (fun _ => α) = α ^ 5 := by
    simp only [progression, ← expect_mul, Fintype.expect_const, hmean]
    ring
  have hbound := discrepancy hp7 I α hI hα
  rw [hconst, show progression I I I I I = (E.card : ℝ) / (p : ℝ) ^ 2 from free_count E hfree] at hbound
  apply rescale hpR
  calc
    _ ≤ 4 ^ 16 * cube 4 f := hbound
    _ = _ := congrArg (fun v : ℝ => 4 ^ 16 * v) (cube_four f)
