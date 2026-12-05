import OMAStatements.S_oeis_a327995

open OMA.S_oeis_a327995

-- Problem: A327995, Gamma(3/4) / Pi^(1/4) = Sum_{k>=0} A004402(k) / exp(k Pi), 1 / theta_3.
-- Ported from the merged proof of oeis-a004405 (by @sobrien032), which does the same for
-- 1 / theta_3^4: its theta-function lemmas are reused verbatim, and its majorant argument for
-- the reciprocal series is run with theta_3 in place of theta_3^4; the value is the positive
-- fourth root of theta_3(exp(-Pi))^4 = Pi / Gamma(3/4)^4.

namespace NeonProof

open MeasureTheory Filter Topology

/- Part 1: Theta functions and algebraic/modular identities -/

def sgn (n : ℤ) : ℝ := if n % 2 = 0 then 1 else -1

lemma q46 (m n : ℤ) : sgn (m + n) = sgn m * sgn n := by
  unfold sgn
  split_ifs <;> first | omega | norm_num

lemma q59 (m n : ℤ) : sgn (m - n) = sgn m * sgn n := by
  unfold sgn
  split_ifs <;> first | omega | norm_num

lemma q65 (n : ℤ) : sgn (-n) = sgn n := by
  unfold sgn
  split_ifs <;> first | omega | norm_num

lemma q41 (k : ℤ) : sgn (2 * k) = 1 := by
  unfold sgn
  split_ifs <;> first | omega | norm_num

lemma q16 (k : ℤ) : sgn (2 * k + 1) = -1 := by
  unfold sgn
  split_ifs <;> first | omega | norm_num

lemma q64 : sgn 0 = 1 := by
  simp [sgn]

lemma q34 (n : ℤ) : |sgn n| = 1 := by
  unfold sgn
  split_ifs <;> norm_num

lemma q60 (n : ℤ) : sgn n ≤ 1 := by
  unfold sgn
  split_ifs <;> norm_num

noncomputable def θ3 (q : ℝ) : ℝ := ∑' n : ℤ, q ^ (n.natAbs ^ 2)

noncomputable def θ4 (q : ℝ) : ℝ := ∑' n : ℤ, sgn n * q ^ (n.natAbs ^ 2)

noncomputable def q50 (q : ℝ) : ℝ := ∑' n : ℤ, q ^ ((2 * n + 1).natAbs ^ 2)

def q56 : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | Sum.inl (j, k) => (j + k, j - k)
    | Sum.inr (j, k) => (j + k + 1, j - k)
  invFun p :=
    if (p.1 + p.2) % 2 = 0 then
      Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else
      Sum.inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)
  left_inv x := by
    rcases x with ⟨j, k⟩ | ⟨j, k⟩ <;> simp only <;> split_ifs <;>
      first | (congr 1; ext <;> omega) | omega
  right_inv p := by
    rcases p with ⟨m, n⟩
    simp only
    split_ifs <;> dsimp <;> ext <;> omega

def q13 : ℤ ⊕ ℤ ≃ ℤ where
  toFun
    | Sum.inl k => 2 * k
    | Sum.inr k => 2 * k + 1
  invFun n :=
    if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr ((n - 1) / 2)
  left_inv x := by
    rcases x with k | k <;> simp only <;> split_ifs <;>
      first | omega | (congr 1; omega)
  right_inv n := by
    simp only
    split_ifs <;> dsimp <;> omega

def q2 : Unit ⊕ (ℕ ⊕ ℕ) ≃ ℤ where
  toFun
    | Sum.inl () => 0
    | Sum.inr (Sum.inl k) => (k : ℤ) + 1
    | Sum.inr (Sum.inr k) => -((k : ℤ) + 1)
  invFun n :=
    if n = 0 then Sum.inl ()
    else if 0 < n then Sum.inr (Sum.inl (n.natAbs - 1))
    else Sum.inr (Sum.inr (n.natAbs - 1))
  left_inv x := by
    rcases x with ⟨⟩ | (k | k) <;> simp only <;> split_ifs <;>
      first | rfl | omega
  right_inv n := by
    simp only
    split_ifs <;> dsimp <;> omega

lemma q27 (j k : ℤ) :
    (j + k).natAbs ^ 2 + (j - k).natAbs ^ 2 = 2 * (j.natAbs ^ 2 + k.natAbs ^ 2) := by
  zify
  simp only [sq_abs]
  ring

lemma q45 (j k : ℤ) :
    2 * ((j + k + 1).natAbs ^ 2 + (j - k).natAbs ^ 2) =
      (2 * j + 1).natAbs ^ 2 + (2 * k + 1).natAbs ^ 2 := by
  zify
  simp only [sq_abs]
  ring

lemma q33 (k : ℤ) : (2 * k).natAbs ^ 2 = 4 * k.natAbs ^ 2 := by
  zify
  simp only [sq_abs]
  ring

lemma q26 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℤ => q ^ n.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa using summable_geometric_of_lt_one hq0 hq1
  · simpa using summable_geometric_of_lt_one hq0 hq1

lemma q4 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℤ => q ^ (n.natAbs ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun n => pow_nonneg hq0 _) (fun n => ?_)
    (q26 hq0 hq1)
  exact pow_le_pow_of_le_one hq0 hq1.le (Nat.le_self_pow (by decide) n.natAbs)

lemma q10 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℤ => ‖q ^ (n.natAbs ^ 2)‖) := by
  simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using q4 hq0 hq1

lemma q5 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℤ => ‖sgn n * q ^ (n.natAbs ^ 2)‖) := by
  have h : (fun n : ℤ => ‖sgn n * q ^ (n.natAbs ^ 2)‖) = fun n : ℤ => q ^ (n.natAbs ^ 2) := by
    ext n
    rw [Real.norm_eq_abs, abs_mul, q34, one_mul, abs_of_nonneg (pow_nonneg hq0 _)]
  rw [h]
  exact q4 hq0 hq1

lemma q18 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℤ => sgn n * q ^ (n.natAbs ^ 2)) :=
  (q5 hq0 hq1).of_norm

lemma q47 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℤ => q ^ ((2 * n + 1).natAbs ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun n => pow_nonneg hq0 _) (fun n => ?_)
    (q26 hq0 hq1)
  have hle : n.natAbs ≤ (2 * n + 1).natAbs ^ 2 := by
    have h1 : n.natAbs ≤ (2 * n + 1).natAbs := by omega
    exact h1.trans (Nat.le_self_pow (by decide) _)
  exact pow_le_pow_of_le_one hq0 hq1.le hle

lemma q23 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℤ => ‖q ^ ((2 * n + 1).natAbs ^ 2)‖) := by
  simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using q47 hq0 hq1

lemma q12 {α β γ : Type*} (e : α ⊕ β ≃ γ) {f : γ → ℝ} (hf : Summable f) :
    ∑' c : γ, f c = (∑' a : α, f (e (Sum.inl a))) + (∑' b : β, f (e (Sum.inr b))) := by
  rw [← e.tsum_eq f]
  have hf' : Summable (fun x : α ⊕ β => f (e x)) := e.summable_iff.2 hf
  have hL : Summable (fun a : α => f (e (Sum.inl a))) := hf'.comp_injective Sum.inl_injective
  have hR : Summable (fun b : β => f (e (Sum.inr b))) := hf'.comp_injective Sum.inr_injective
  let gL : α ⊕ β → ℝ := fun x => match x with | Sum.inl a => f (e (Sum.inl a)) | Sum.inr _ => 0
  let gR : α ⊕ β → ℝ := fun x => match x with | Sum.inl _ => 0 | Sum.inr b => f (e (Sum.inr b))
  have hgL : HasSum gL (∑' a : α, f (e (Sum.inl a))) := by
    refine (Sum.inl_injective.hasSum_iff ?_).1 hL.hasSum
    rintro (a | b) hx
    · exact absurd ⟨a, rfl⟩ hx
    · rfl
  have hgR : HasSum gR (∑' b : β, f (e (Sum.inr b))) := by
    refine (Sum.inr_injective.hasSum_iff ?_).1 hR.hasSum
    rintro (a | b) hx
    · rfl
    · exact absurd ⟨b, rfl⟩ hx
  have hadd : HasSum (fun x : α ⊕ β => f (e x))
      ((∑' a : α, f (e (Sum.inl a))) + (∑' b : β, f (e (Sum.inr b)))) := by
    have heq : (fun x : α ⊕ β => f (e x)) = fun x => gL x + gR x := by
      ext (a | b) <;> simp [gL, gR]
    rw [heq]
    exact hgL.add hgR
  exact hadd.tsum_eq

lemma q35 {f : ℤ → ℝ} (hf : Summable f) (heven : ∀ n, f (-n) = f n) :
    ∑' n : ℤ, f n = f 0 + 2 * ∑' k : ℕ, f ((k : ℤ) + 1) := by
  rw [q12 q2 hf]
  have hf' : Summable (fun x : Unit ⊕ (ℕ ⊕ ℕ) => f (q2 x)) :=
    q2.summable_iff.2 hf
  have hsum_in : Summable (fun x : ℕ ⊕ ℕ => f (q2 (Sum.inr x))) :=
    hf'.comp_injective Sum.inr_injective
  have h0 : ∑' u : Unit, f (q2 (Sum.inl u)) = f 0 := by
    rw [tsum_fintype]
    simp [q2]
  rw [h0, q12 (Equiv.refl (ℕ ⊕ ℕ)) hsum_in]
  have hEq : (fun k : ℕ => f (q2 (Sum.inr (Equiv.refl (ℕ ⊕ ℕ) (Sum.inr k))))) =
      fun k : ℕ => f ((k : ℤ) + 1) := by
    ext k
    change f (-((k : ℤ) + 1)) = f ((k : ℤ) + 1)
    exact heven _
  have hEqL : (fun k : ℕ => f (q2 (Sum.inr (Equiv.refl (ℕ ⊕ ℕ) (Sum.inl k))))) =
      fun k : ℕ => f ((k : ℤ) + 1) := rfl
  rw [hEq, hEqL]
  ring

lemma q11 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q = 1 + 2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2) := by
  unfold θ3
  rw [q35 (q4 hq0 hq1) (fun n => by simp)]
  simp only [Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero]
  have h : (fun k : ℕ => q ^ (((k : ℤ) + 1).natAbs ^ 2)) = fun k : ℕ => q ^ ((k + 1) ^ 2) := by
    ext k
    have hk : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [hk]
  rw [h]

lemma q39 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ4 q = 1 + 2 * ∑' k : ℕ, sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) := by
  unfold θ4
  rw [q35 (q18 hq0 hq1) (fun n => by simp [q65])]
  simp only [q64, Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    pow_zero, mul_one]
  have h : (fun k : ℕ => sgn ((k : ℤ) + 1) * q ^ (((k : ℤ) + 1).natAbs ^ 2)) =
      fun k : ℕ => sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) := by
    ext k
    have hk : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [hk]
  rw [h]

lemma q24 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' k : ℕ, q ^ ((k + 1) ^ 2) ≤ q / (1 - q) := by
  have hgeom : Summable (fun k : ℕ => q * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left q
  have hsq : Summable (fun k : ℕ => q ^ ((k + 1) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun k => pow_nonneg hq0 _) (fun k => ?_) hgeom
    rw [← pow_succ']
    exact pow_le_pow_of_le_one hq0 hq1.le (Nat.le_self_pow (by decide) (k + 1))
  calc ∑' k : ℕ, q ^ ((k + 1) ^ 2)
      ≤ ∑' k : ℕ, q * q ^ k := by
        refine hsq.tsum_le_tsum (fun k => ?_) hgeom
        rw [← pow_succ']
        exact pow_le_pow_of_le_one hq0 hq1.le (Nat.le_self_pow (by decide) (k + 1))
    _ = q * ∑' k : ℕ, q ^ k := tsum_mul_left
    _ = q * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq0 hq1]
    _ = q / (1 - q) := by ring

lemma q29 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : 1 ≤ θ3 q := by
  rw [q11 hq0 hq1]
  have hnn : 0 ≤ ∑' k : ℕ, q ^ ((k + 1) ^ 2) :=
    tsum_nonneg (fun k => pow_nonneg hq0 _)
  linarith

lemma q49 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q ≤ 1 + 2 * (q / (1 - q)) := by
  rw [q11 hq0 hq1]
  linarith [q24 hq0 hq1]

lemma q63 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : θ4 q ≤ θ3 q := by
  unfold θ4 θ3
  refine (q18 hq0 hq1).tsum_le_tsum (fun n => ?_) (q4 hq0 hq1)
  nlinarith [q60 n, pow_nonneg hq0 (n.natAbs ^ 2)]

lemma q22 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    |θ4 q - 1| ≤ 2 * (q / (1 - q)) := by
  rw [q39 hq0 hq1]
  have h1 : 1 + 2 * ∑' k : ℕ, sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) - 1 =
      2 * ∑' k : ℕ, sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) := by ring
  rw [h1, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq : Summable (fun k : ℕ => q ^ ((k + 1) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun k => pow_nonneg hq0 _) (fun k => ?_)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left q)
    rw [← pow_succ']
    exact pow_le_pow_of_le_one hq0 hq1.le (Nat.le_self_pow (by decide) (k + 1))
  have hnorm : Summable (fun k : ℕ => ‖sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)‖) := by
    have heq : (fun k : ℕ => ‖sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)‖) =
        fun k : ℕ => q ^ ((k + 1) ^ 2) := by
      ext k
      rw [Real.norm_eq_abs, abs_mul, q34, one_mul, abs_of_nonneg (pow_nonneg hq0 _)]
    rw [heq]
    exact hsq
  have habs : |∑' k : ℕ, sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)| ≤
      ∑' k : ℕ, q ^ ((k + 1) ^ 2) := by
    have hle := norm_tsum_le_tsum_norm hnorm
    rw [Real.norm_eq_abs] at hle
    refine hle.trans_eq ?_
    congr 1
    ext k
    rw [Real.norm_eq_abs, abs_mul, q34, one_mul, abs_of_nonneg (pow_nonneg hq0 _)]
  linarith [q24 hq0 hq1]

lemma q44 {q : ℝ} (hq0 : 0 ≤ q) (hq3 : q < 1 / 3) : 0 < θ4 q := by
  have hq1 : q < 1 := by linarith
  have h := (abs_le.1 (q22 hq0 hq1)).1
  have hfrac : 2 * (q / (1 - q)) < 1 := by
    rw [mul_div_assoc', div_lt_one (by linarith)]
    linarith
  linarith

lemma q25 {F : ℤ × ℤ → ℝ} (hF : Summable F) :
    ∑' p : ℤ × ℤ, F p =
      (∑' p : ℤ × ℤ, F (p.1 + p.2, p.1 - p.2)) +
      (∑' p : ℤ × ℤ, F (p.1 + p.2 + 1, p.1 - p.2)) :=
  q12 q56 hF

lemma q3 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun p : ℤ × ℤ => q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) := by
  have h := (q4 hq0 hq1).mul_of_nonneg (q4 hq0 hq1)
    (fun _ => pow_nonneg hq0 _) (fun _ => pow_nonneg hq0 _)
  simpa [pow_add] using h

lemma q9 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun p : ℤ × ℤ => sgn (p.1 + p.2) * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) := by
  refine Summable.of_norm ?_
  have heq : (fun p : ℤ × ℤ => ‖sgn (p.1 + p.2) * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)‖) =
      fun p : ℤ × ℤ => q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
    ext p
    rw [Real.norm_eq_abs, abs_mul, q34, one_mul, abs_of_nonneg (pow_nonneg hq0 _)]
  rw [heq]
  exact q3 hq0 hq1

lemma q32 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q ^ 2 = ∑' p : ℤ × ℤ, q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
  rw [sq, θ3, tsum_mul_tsum_of_summable_norm (q10 hq0 hq1)
    (q10 hq0 hq1)]
  congr 1; ext p; rw [pow_add]

lemma q31 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ4 q ^ 2 = ∑' p : ℤ × ℤ, sgn (p.1 + p.2) * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
  rw [sq, θ4, tsum_mul_tsum_of_summable_norm (q5 hq0 hq1)
    (q5 hq0 hq1)]
  congr 1; ext p; rw [q46, pow_add]; ring

lemma q51 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    q50 q ^ 2 = ∑' p : ℤ × ℤ, q ^ ((2 * p.1 + 1).natAbs ^ 2 + (2 * p.2 + 1).natAbs ^ 2) := by
  rw [sq, q50, tsum_mul_tsum_of_summable_norm (q23 hq0 hq1)
    (q23 hq0 hq1)]
  congr 1; ext p; rw [pow_add]

lemma q38 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q ^ 2 + θ4 q ^ 2 = 2 * θ3 (q ^ 2) ^ 2 := by
  rw [q32 hq0 hq1, q31 hq0 hq1]
  rw [← (q3 hq0 hq1).tsum_add (q9 hq0 hq1)]
  have hsum : Summable (fun p : ℤ × ℤ =>
      q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) +
      sgn (p.1 + p.2) * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) :=
    (q3 hq0 hq1).add (q9 hq0 hq1)
  rw [q25 hsum]
  have hodd : (fun p : ℤ × ℤ =>
      q ^ ((p.1 + p.2 + 1).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2) +
      sgn (p.1 + p.2 + 1 + (p.1 - p.2)) *
        q ^ ((p.1 + p.2 + 1).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2)) = fun _ => 0 := by
    ext ⟨j, k⟩
    have h2 : j + k + 1 + (j - k) = 2 * j + 1 := by ring
    rw [h2, q16]
    ring
  rw [hodd, tsum_zero, add_zero]
  have hq20 : 0 ≤ q ^ 2 := sq_nonneg q
  have hq21 : q ^ 2 < 1 := by nlinarith
  rw [q32 hq20 hq21, ← tsum_mul_left]
  congr 1
  ext ⟨j, k⟩
  have h2 : j + k + (j - k) = 2 * j := by ring
  rw [h2, q41, q27, pow_mul]
  ring

lemma q52 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    θ3 (r ^ 2) ^ 2 - θ4 (r ^ 2) ^ 2 = 2 * q50 r ^ 2 := by
  have hq0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hq1 : r ^ 2 < 1 := by nlinarith
  rw [q32 hq0 hq1, q31 hq0 hq1]
  rw [← (q3 hq0 hq1).tsum_sub (q9 hq0 hq1)]
  have hsum : Summable (fun p : ℤ × ℤ =>
      (r ^ 2) ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) -
      sgn (p.1 + p.2) * (r ^ 2) ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) :=
    (q3 hq0 hq1).sub (q9 hq0 hq1)
  rw [q25 hsum]
  have heven : (fun p : ℤ × ℤ =>
      (r ^ 2) ^ ((p.1 + p.2).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2) -
      sgn (p.1 + p.2 + (p.1 - p.2)) *
        (r ^ 2) ^ ((p.1 + p.2).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2)) = fun _ => 0 := by
    ext ⟨j, k⟩
    have h2 : j + k + (j - k) = 2 * j := by ring
    rw [h2, q41]
    ring
  rw [heven, tsum_zero, zero_add, q51 hr0 hr1, ← tsum_mul_left]
  congr 1
  ext ⟨j, k⟩
  have h2 : j + k + 1 + (j - k) = 2 * j + 1 := by ring
  rw [h2, q16, ← pow_mul, q45]
  ring

lemma q54 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q * θ4 q = θ4 (q ^ 2) ^ 2 := by
  have h1 : θ3 q * θ4 q =
      ∑' p : ℤ × ℤ, sgn p.2 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
    rw [θ3, θ4, tsum_mul_tsum_of_summable_norm (q10 hq0 hq1)
      (q5 hq0 hq1)]
    congr 1; ext p; rw [pow_add]; ring
  have h2 : θ4 q * θ3 q =
      ∑' p : ℤ × ℤ, sgn p.1 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
    rw [θ4, θ3, tsum_mul_tsum_of_summable_norm (q5 hq0 hq1)
      (q10 hq0 hq1)]
    congr 1; ext p; rw [pow_add]; ring
  have hs1 : Summable (fun p : ℤ × ℤ => sgn p.2 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) := by
    refine Summable.of_norm ?_
    have heq : (fun p : ℤ × ℤ => ‖sgn p.2 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)‖) =
        fun p : ℤ × ℤ => q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
      ext p
      rw [Real.norm_eq_abs, abs_mul, q34, one_mul, abs_of_nonneg (pow_nonneg hq0 _)]
    rw [heq]; exact q3 hq0 hq1
  have hs2 : Summable (fun p : ℤ × ℤ => sgn p.1 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) := by
    refine Summable.of_norm ?_
    have heq : (fun p : ℤ × ℤ => ‖sgn p.1 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)‖) =
        fun p : ℤ × ℤ => q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
      ext p
      rw [Real.norm_eq_abs, abs_mul, q34, one_mul, abs_of_nonneg (pow_nonneg hq0 _)]
    rw [heq]; exact q3 hq0 hq1
  have hdouble : 2 * (θ3 q * θ4 q) = 2 * θ4 (q ^ 2) ^ 2 := by
    have hadd : 2 * (θ3 q * θ4 q) = θ3 q * θ4 q + θ4 q * θ3 q := by ring
    rw [hadd, h1, h2, ← hs1.tsum_add hs2, q25 (hs1.add hs2)]
    have hodd : (fun p : ℤ × ℤ =>
        sgn (p.1 - p.2) * q ^ ((p.1 + p.2 + 1).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2) +
        sgn (p.1 + p.2 + 1) * q ^ ((p.1 + p.2 + 1).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2)) =
        fun _ => 0 := by
      ext ⟨j, k⟩
      have hsgn : sgn (j + k + 1) = -sgn (j - k) := by
        rw [q46, q46, q59]
        have : sgn 1 = -1 := by simp [sgn]
        rw [this]; ring
      rw [hsgn]; ring
    rw [hodd, tsum_zero, add_zero]
    have hq20 : 0 ≤ q ^ 2 := sq_nonneg q
    have hq21 : q ^ 2 < 1 := by nlinarith
    rw [q31 hq20 hq21, ← tsum_mul_left]
    congr 1
    ext ⟨j, k⟩
    rw [q59, q46, q27, pow_mul]
    ring
  linarith

lemma q53 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    θ3 r = θ3 (r ^ 4) + q50 r := by
  unfold θ3 q50
  rw [q12 q13 (q4 hr0 hr1)]
  congr 1
  congr 1
  ext k
  change r ^ ((2 * k).natAbs ^ 2) = (r ^ 4) ^ (k.natAbs ^ 2)
  rw [q33, pow_mul]

lemma q61 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q + θ4 q = 2 * θ3 (q ^ 4) := by
  unfold θ3 θ4
  rw [← (q4 hq0 hq1).tsum_add (q18 hq0 hq1)]
  have hsum : Summable (fun n : ℤ => q ^ (n.natAbs ^ 2) + sgn n * q ^ (n.natAbs ^ 2)) :=
    (q4 hq0 hq1).add (q18 hq0 hq1)
  rw [q12 q13 hsum]
  have hodd : (fun k : ℤ =>
      q ^ ((q13 (Sum.inr k)).natAbs ^ 2) +
        sgn (q13 (Sum.inr k)) * q ^ ((q13 (Sum.inr k)).natAbs ^ 2)) =
      fun _ => 0 := by
    ext k
    change q ^ ((2 * k + 1).natAbs ^ 2) + sgn (2 * k + 1) * q ^ ((2 * k + 1).natAbs ^ 2) = 0
    rw [q16]; ring
  rw [hodd, tsum_zero, add_zero, ← tsum_mul_left]
  congr 1
  ext k
  change q ^ ((2 * k).natAbs ^ 2) + sgn (2 * k) * q ^ ((2 * k).natAbs ^ 2) =
    2 * (q ^ 4) ^ (k.natAbs ^ 2)
  rw [q41, q33, pow_mul]
  ring

lemma q42 (a : ℝ) :
    θ3 (Real.exp (-Real.pi * a)) = ∑' n : ℤ, Real.exp (-Real.pi * a * (n : ℝ) ^ 2) := by
  unfold θ3
  congr 1
  ext n
  rw [← Real.exp_nat_mul]
  congr 1
  have hn : ((n.natAbs ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
    rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [hn]
  ring

lemma q1 : Real.exp (-Real.pi) < 1 / 20 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (20 : ℝ) < Real.exp 3 := by
    have heq : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [heq]
    nlinarith [sq_nonneg (Real.exp 1 - 2.718)]
  have hlt : (20 : ℝ) < Real.exp Real.pi := h3.trans (Real.exp_lt_exp.2 hpi)
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  simpa using hlt

lemma q20 :
    θ3 (Real.exp (-Real.pi)) ^ 2 = Real.sqrt 2 * θ4 (Real.exp (-Real.pi)) ^ 2 := by
  set r := Real.exp (-Real.pi / 4)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  have hr4 : r ^ 4 = Real.exp (-Real.pi) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hr16 : (r ^ 4) ^ 4 = Real.exp (-Real.pi * 4) := by
    rw [← pow_mul, ← Real.exp_nat_mul]; congr 1; ring
  have hmod : 2 * θ3 ((r ^ 4) ^ 4) = θ3 r := by
    rw [hr16, q42 4]
    have h := Real.tsum_exp_neg_mul_int_sq (by norm_num : (0 : ℝ) < 4)
    rw [h]
    have h4half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow]
      norm_num
    rw [h4half]
    have hrec : ∑' n : ℤ, Real.exp (-Real.pi / 4 * (n : ℝ) ^ 2) = θ3 r := by
      have hr_eq : r = Real.exp (-Real.pi * (1 / 4)) := by
        simp only [r]; congr 1; ring
      rw [hr_eq, q42 (1 / 4)]
      congr 1; ext n; congr 1; ring
    rw [hrec]
    ring
  have h4eq_odd : θ4 (Real.exp (-Real.pi)) = q50 r := by
    have hsplit := q53 hr0 hr1
    have hq40 : 0 ≤ r ^ 4 := pow_nonneg hr0 4
    have hq41 : r ^ 4 < 1 := by
      rw [hr4, Real.exp_lt_one_iff]; linarith [Real.pi_pos]
    have hadd := q61 hq40 hq41
    rw [hr4] at hsplit hadd hmod
    linarith
  have hq0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hq1 : r ^ 2 < 1 := by nlinarith
  have hsum := q38 hq0 hq1
  have hdiff := q52 hr0 hr1
  have hprod := q54 hq0 hq1
  have hq2 : (r ^ 2) ^ 2 = Real.exp (-Real.pi) := by rw [← pow_mul]; exact hr4
  rw [hq2] at hsum hprod
  set A := θ3 (r ^ 2) ^ 2
  set B := θ4 (r ^ 2) ^ 2
  have hAB : (θ4 (Real.exp (-Real.pi)) ^ 2) ^ 2 = A * B := by
    rw [← hprod]; ring
  have hdiff2 : (θ4 (Real.exp (-Real.pi)) ^ 2) ^ 2 = ((A - B) / 2) ^ 2 := by
    rw [h4eq_odd]
    have : q50 r ^ 2 = (A - B) / 2 := by linarith
    rw [this]
  have hsq : (θ3 (Real.exp (-Real.pi)) ^ 2) ^ 2 =
      (Real.sqrt 2 * θ4 (Real.exp (-Real.pi)) ^ 2) ^ 2 := by
    have hA_plus_B : θ3 (Real.exp (-Real.pi)) ^ 2 = (A + B) / 2 := by linarith
    rw [hA_plus_B, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h4AB : ((A - B) / 2) ^ 2 = A * B := by linarith
    have halg : ((A + B) / 2) ^ 2 = ((A - B) / 2) ^ 2 + A * B := by ring
    linarith
  have hnonneg1 : 0 ≤ θ3 (Real.exp (-Real.pi)) ^ 2 := sq_nonneg _
  have hnonneg2 : 0 ≤ Real.sqrt 2 * θ4 (Real.exp (-Real.pi)) ^ 2 :=
    mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  exact (sq_eq_sq₀ hnonneg1 hnonneg2).1 hsq

/- Part 2: AGM integral and evaluation via the Beta/Gamma integral -/

noncomputable def J (a b : ℝ) : ℝ :=
  ∫ t : ℝ, (Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)))⁻¹

lemma q36 {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => (t ^ 2 + c ^ 2)⁻¹) := by
  have h1 : Integrable (fun t : ℝ => (1 + (c⁻¹ * t) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hc.ne')
  have h2 := h1.const_mul (c ^ 2)⁻¹
  refine h2.congr (ae_of_all _ fun t => ?_)
  field_simp [hc.ne']
  ring

lemma q19 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun t : ℝ => (Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)))⁻¹) := by
  set c := min a b
  have hc : 0 < c := lt_min ha hb
  have hca : c ≤ a := min_le_left a b
  have hcb : c ≤ b := min_le_right a b
  refine (q36 hc).mono' ?_ (ae_of_all _ fun t => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    refine Continuous.inv₀ ?_ (fun t => ?_)
    · fun_prop
    · exact (Real.sqrt_pos.2 (by positivity)).ne'
  · rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    have hle : (t ^ 2 + c ^ 2) ^ 2 ≤ (t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) := by
      have ha2 : c ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith) hca
      have hb2 : c ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith) hcb
      nlinarith [sq_nonneg t]
    have hsqrt : t ^ 2 + c ^ 2 ≤ Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ t ^ 2 + c ^ 2)]
      exact Real.sqrt_le_sqrt hle
    exact inv_anti₀ (by positivity) hsqrt

lemma q62 {c : ℝ} (hc : 0 < c) : J c c = Real.pi / c := by
  unfold J
  have heq : (fun t : ℝ => (Real.sqrt ((t ^ 2 + c ^ 2) * (t ^ 2 + c ^ 2)))⁻¹) =
      fun t : ℝ => (c ^ 2)⁻¹ * (1 + (c⁻¹ * t) ^ 2)⁻¹ := by
    ext t
    rw [Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ t ^ 2 + c ^ 2)]
    field_simp [hc.ne']
    ring
  rw [heq, integral_const_mul]
  rw [Measure.integral_comp_mul_left (fun y : ℝ => (1 + y ^ 2)⁻¹) c⁻¹]
  rw [inv_inv, smul_eq_mul, abs_of_pos hc, integral_univ_inv_one_add_sq]
  field_simp [hc.ne']

lemma q58 {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) : J a a ≤ J a b := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  unfold J
  refine integral_mono (q19 ha ha) (q19 ha hb) (fun t => ?_)
  have h1 : (t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) ≤ (t ^ 2 + a ^ 2) * (t ^ 2 + a ^ 2) := by
    have hb2 : b ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith) hba
    nlinarith [sq_nonneg t, sq_nonneg a]
  exact inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt h1)

lemma q57 {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) : J a b ≤ J b b := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  unfold J
  refine integral_mono (q19 ha hb) (q19 hb hb) (fun t => ?_)
  have h1 : (t ^ 2 + b ^ 2) * (t ^ 2 + b ^ 2) ≤ (t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) := by
    have hb2 : b ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith) hba
    nlinarith [sq_nonneg t, sq_nonneg b]
  exact inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt h1)

lemma q66 {a b l : ℝ} (hl : 0 < l) :
    J (l * a) (l * b) = l⁻¹ * J a b := by
  unfold J
  have h := Measure.integral_comp_mul_left
    (fun t : ℝ => (Real.sqrt ((t ^ 2 + (l * a) ^ 2) * (t ^ 2 + (l * b) ^ 2)))⁻¹) l
  rw [smul_eq_mul, abs_of_pos (inv_pos.2 hl)] at h
  have hlhs : (fun s : ℝ => (Real.sqrt (((l * s) ^ 2 + (l * a) ^ 2) *
      ((l * s) ^ 2 + (l * b) ^ 2)))⁻¹) =
      fun s : ℝ => (l ^ 2)⁻¹ * (Real.sqrt ((s ^ 2 + a ^ 2) * (s ^ 2 + b ^ 2)))⁻¹ := by
    ext s
    have hfac : ((l * s) ^ 2 + (l * a) ^ 2) * ((l * s) ^ 2 + (l * b) ^ 2) =
        (l ^ 2) ^ 2 * ((s ^ 2 + a ^ 2) * (s ^ 2 + b ^ 2)) := by ring
    rw [hfac, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_inv]
  rw [hlhs, integral_const_mul] at h
  have hmul := congrArg (l * ·) h
  field_simp [hl.ne'] at hmul ⊢
  linarith

lemma q28 {f : ℝ → ℝ} (hf : Integrable f) (heven : ∀ t, f (-t) = f t) :
    ∫ t : ℝ, f t = 2 * ∫ t in Set.Ioi (0 : ℝ), f t := by
  rw [← integral_add_compl measurableSet_Ioi hf]
  rw [Set.compl_Ioi, ← setIntegral_congr_set Iio_ae_eq_Iic]
  have himg : (fun x : ℝ => -x) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
    constructor
    · rintro ⟨x, hx, rfl⟩; linarith
    · intro hy; exact ⟨-y, by linarith, neg_neg y⟩
  have hneg : ∫ t in Set.Iio (0 : ℝ), f t = ∫ t in Set.Ioi (0 : ℝ), f t := by
    rw [← himg]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp [heven t]
  rw [hneg]
  ring

lemma q67 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    J a b = J ((a + b) / 2) (Real.sqrt (a * b)) := by
  have ha1 : 0 < (a + b) / 2 := by positivity
  have hb1 : 0 < Real.sqrt (a * b) := Real.sqrt_pos.2 (by positivity)
  set φ : ℝ → ℝ := fun t => (t - a * b * t⁻¹) / 2
  set φ' : ℝ → ℝ := fun t => (1 + a * b * (t ^ 2)⁻¹) / 2
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ' t) (Set.Ioi 0) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hd : HasDerivAt φ ((1 - a * b * -(t ^ 2)⁻¹) / 2) t :=
      ((hasDerivAt_id t).sub ((hasDerivAt_inv ht0).const_mul (a * b))).div_const 2
    have hEq : (1 - a * b * -(t ^ 2)⁻¹) / 2 = φ' t := by simp only [φ']; ring
    rw [hEq] at hd
    exact hd.hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Ioi 0) := by
    have hmono : StrictMonoOn φ (Set.Ioi 0) := by
      intro x hx y hy hxy
      simp only [φ]
      have hinv : y⁻¹ < x⁻¹ := inv_strictAnti₀ hx hxy
      have hmul : a * b * y⁻¹ < a * b * x⁻¹ := mul_lt_mul_of_pos_left hinv (by positivity)
      linarith
    exact hmono.injOn
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.univ := by
    refine Set.eq_univ_iff_forall.2 fun u => ?_
    set s := Real.sqrt (u ^ 2 + a * b)
    have hs2 : s ^ 2 = u ^ 2 + a * b := Real.sq_sqrt (by positivity)
    have habs : |u| < s := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith [mul_pos ha hb])
    have ht_pos : 0 < u + s := by linarith [neg_le_abs u]
    refine ⟨u + s, ht_pos, ?_⟩
    simp only [φ]
    have hprod : (u + s) * (s - u) = a * b := by nlinarith
    have hinv : a * b * (u + s)⁻¹ = s - u := by
      field_simp [ht_pos.ne']
      linarith
    rw [hinv]
    ring
  have hJ1 : J ((a + b) / 2) (Real.sqrt (a * b)) =
      ∫ t in Set.Ioi (0 : ℝ), |φ' t| •
        (Real.sqrt ((φ t ^ 2 + ((a + b) / 2) ^ 2) *
          (φ t ^ 2 + Real.sqrt (a * b) ^ 2)))⁻¹ := by
    unfold J
    rw [← setIntegral_univ, ← himg]
    exact integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj _
  rw [hJ1]
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), |φ' t| •
      (Real.sqrt ((φ t ^ 2 + ((a + b) / 2) ^ 2) *
        (φ t ^ 2 + Real.sqrt (a * b) ^ 2)))⁻¹ =
      ∫ t in Set.Ioi (0 : ℝ), 2 * (Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)))⁻¹ := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hφ'_pos : 0 < φ' t := by simp only [φ']; positivity
    rw [smul_eq_mul, abs_of_pos hφ'_pos, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ a * b)]
    have hfac : (φ t ^ 2 + ((a + b) / 2) ^ 2) * (φ t ^ 2 + a * b) =
        ((t ^ 2 + a * b) / (4 * t ^ 2)) ^ 2 * ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) := by
      simp only [φ]
      field_simp [ht0]
      ring
    rw [hfac, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_inv]
    have hφ'_eq : φ' t = 2 * ((t ^ 2 + a * b) / (4 * t ^ 2)) := by
      simp only [φ']
      field_simp [ht0]
      ring
    have hpos_fac : (t ^ 2 + a * b) / (4 * t ^ 2) ≠ 0 := by positivity
    rw [hφ'_eq]
    field_simp [hpos_fac]
  rw [hcongr, integral_const_mul]
  unfold J
  exact q28 (q19 ha hb) (fun t => by simp)

lemma q55 :
    J (θ3 (Real.exp (-Real.pi)) ^ 2) (θ4 (Real.exp (-Real.pi)) ^ 2) = Real.pi := by
  set q : ℕ → ℝ := fun k => Real.exp (-((2 : ℝ) ^ k * Real.pi))
  set a : ℕ → ℝ := fun k => θ3 (q k) ^ 2
  set b : ℕ → ℝ := fun k => θ4 (q k) ^ 2
  have hq_sq : ∀ k, q k ^ 2 = q (k + 1) := by
    intro k
    simp only [q, ← Real.exp_nat_mul]
    congr 1
    rw [pow_succ]
    ring
  have hq_pos : ∀ k, 0 < q k := fun k => Real.exp_pos _
  have hq_le_q0 : ∀ k, q k ≤ Real.exp (-Real.pi) := by
    intro k
    simp only [q]
    rw [Real.exp_le_exp]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith [Real.pi_pos]
  have hq_lt_third : ∀ k, q k < 1 / 3 := fun k =>
    (hq_le_q0 k).trans_lt (q1.trans (by norm_num))
  have hq_lt_one : ∀ k, q k < 1 := fun k => (hq_lt_third k).trans (by norm_num)
  have hθ3_pos : ∀ k, 0 < θ3 (q k) := fun k =>
    lt_of_lt_of_le (by norm_num) (q29 (hq_pos k).le (hq_lt_one k))
  have hθ4_pos : ∀ k, 0 < θ4 (q k) := fun k =>
    q44 (hq_pos k).le (hq_lt_third k)
  have ha_pos : ∀ k, 0 < a k := fun k => sq_pos_of_pos (hθ3_pos k)
  have hb_pos : ∀ k, 0 < b k := fun k => sq_pos_of_pos (hθ4_pos k)
  have hb_le_a : ∀ k, b k ≤ a k := fun k =>
    sq_le_sq' (by linarith [hθ4_pos k, hθ3_pos k]) (q63 (hq_pos k).le (hq_lt_one k))
  have hJ_const : ∀ k, J (a k) (b k) = J (a 0) (b 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih, q67 (ha_pos k) (hb_pos k)]
      have h1 : (a k + b k) / 2 = a (k + 1) := by
        simp only [a, b]
        rw [q38 (hq_pos k).le (hq_lt_one k), hq_sq k]
        ring
      have h2 : Real.sqrt (a k * b k) = b (k + 1) := by
        simp only [a, b]
        rw [← mul_pow, Real.sqrt_sq (mul_nonneg (hθ3_pos k).le (hθ4_pos k).le)]
        rw [q54 (hq_pos k).le (hq_lt_one k), hq_sq k]
      rw [h1, h2]
  have hq_tendsto : Tendsto q atTop (nhds 0) := by
    have hpow : Tendsto (fun k : ℕ => (Real.exp (-Real.pi)) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (q1.trans (by norm_num))
    refine squeeze_zero (fun k => (hq_pos k).le) (fun k => ?_) hpow
    simp only [q]
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hkn : (k : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    nlinarith [Real.pi_pos]
  have hbound_tendsto : Tendsto (fun k => 2 * (q k / (1 - q k))) atTop (nhds 0) := by
    have h1 : Tendsto (fun k => 1 - q k) atTop (nhds (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hq_tendsto
    have h2 : Tendsto (fun k => q k / (1 - q k)) atTop (nhds (0 / (1 - 0))) :=
      hq_tendsto.div h1 (by norm_num)
    have h3 : Tendsto (fun k => 2 * (q k / (1 - q k))) atTop (nhds (2 * (0 / (1 - 0)))) :=
      h2.const_mul 2
    simpa using h3
  have hθ3_tendsto : Tendsto (fun k => θ3 (q k)) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hbound_tendsto)
      (fun k => q29 (hq_pos k).le (hq_lt_one k))
      (fun k => q49 (hq_pos k).le (hq_lt_one k))
  have hθ4_tendsto : Tendsto (fun k => θ4 (q k)) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hbound_tendsto)
      (by simpa using tendsto_const_nhds.add hbound_tendsto)
      (fun k => by linarith [(abs_le.1 (q22 (hq_pos k).le (hq_lt_one k))).1])
      (fun k => by linarith [(abs_le.1 (q22 (hq_pos k).le (hq_lt_one k))).2])
  have ha_tendsto : Tendsto a atTop (nhds 1) := by
    simpa [a] using hθ3_tendsto.pow 2
  have hb_tendsto : Tendsto b atTop (nhds 1) := by
    simpa [b] using hθ4_tendsto.pow 2
  have hpi_a : Tendsto (fun k => Real.pi / a k) atTop (nhds Real.pi) := by
    have h : Tendsto (fun k => Real.pi / a k) atTop (nhds (Real.pi / 1)) :=
      (tendsto_const_nhds (x := Real.pi)).div ha_tendsto one_ne_zero
    simpa using h
  have hpi_b : Tendsto (fun k => Real.pi / b k) atTop (nhds Real.pi) := by
    have h : Tendsto (fun k => Real.pi / b k) atTop (nhds (Real.pi / 1)) :=
      (tendsto_const_nhds (x := Real.pi)).div hb_tendsto one_ne_zero
    simpa using h
  have hle : Real.pi ≤ J (a 0) (b 0) := by
    refine le_of_tendsto' hpi_a (fun k => ?_)
    rw [← q62 (ha_pos k), ← hJ_const k]
    exact q58 (hb_pos k) (hb_le_a k)
  have hge : J (a 0) (b 0) ≤ Real.pi := by
    refine ge_of_tendsto' hpi_b (fun k => ?_)
    rw [← q62 (hb_pos k), ← hJ_const k]
    exact q57 (hb_pos k) (hb_le_a k)
  have hq0 : q 0 = Real.exp (-Real.pi) := by simp [q]
  have ha0 : a 0 = θ3 (Real.exp (-Real.pi)) ^ 2 := by simp [a, hq0]
  have hb0 : b 0 = θ4 (Real.exp (-Real.pi)) ^ 2 := by simp [b, hq0]
  rw [← ha0, ← hb0]
  linarith

lemma q48 :
    J 2 (Real.sqrt 2) = ∫ s in Set.Ioi (0 : ℝ), (Real.sqrt (s ^ 4 + 1))⁻¹ := by
  set ψ : ℝ → ℝ := fun s => s - s⁻¹
  set ψ' : ℝ → ℝ := fun s => 1 + (s ^ 2)⁻¹
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' s) (Set.Ioi 0) s := by
    intro s hs
    have hs0 : s ≠ 0 := ne_of_gt hs
    have hd : HasDerivAt ψ (1 - -(s ^ 2)⁻¹) s :=
      (hasDerivAt_id s).sub (hasDerivAt_inv hs0)
    have hEq : 1 - -(s ^ 2)⁻¹ = ψ' s := by simp only [ψ']; ring
    rw [hEq] at hd
    exact hd.hasDerivWithinAt
  have hinj : Set.InjOn ψ (Set.Ioi 0) := by
    have hmono : StrictMonoOn ψ (Set.Ioi 0) := by
      intro x hx y hy hxy
      simp only [ψ]
      linarith [inv_strictAnti₀ hx hxy]
    exact hmono.injOn
  have himg : ψ '' Set.Ioi (0 : ℝ) = Set.univ := by
    refine Set.eq_univ_iff_forall.2 fun u => ?_
    set r := Real.sqrt (u ^ 2 + 4)
    have hr2 : r ^ 2 = u ^ 2 + 4 := Real.sq_sqrt (by positivity)
    have habs : |u| < r := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
    have hs_pos : 0 < (u + r) / 2 := by linarith [neg_le_abs u]
    refine ⟨(u + r) / 2, hs_pos, ?_⟩
    simp only [ψ]
    have hprod : ((u + r) / 2) * ((r - u) / 2) = 1 := by nlinarith
    have hinv : ((u + r) / 2)⁻¹ = (r - u) / 2 := inv_eq_of_mul_eq_one_right hprod
    rw [hinv]
    ring
  unfold J
  rw [← setIntegral_univ, ← himg]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hψ'_pos : 0 < ψ' s := by simp only [ψ']; positivity
  rw [smul_eq_mul, abs_of_pos hψ'_pos, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hfac : (ψ s ^ 2 + 2 ^ 2) * (ψ s ^ 2 + 2) = (ψ' s) ^ 2 * (s ^ 4 + 1) := by
    simp only [ψ, ψ']
    field_simp [hs0]
    ring
  rw [hfac, Real.sqrt_mul (by positivity), Real.sqrt_sq hψ'_pos.le, mul_inv]
  field_simp [hψ'_pos.ne']

lemma q21 :
    ∫ s in Set.Ioi (0 : ℝ), (Real.sqrt (s ^ 4 + 1))⁻¹ =
      Real.Gamma (1 / 4) ^ 2 / (4 * Real.sqrt Real.pi) := by
  set σ : ℝ → ℝ := fun x => x ^ (1 / 4 : ℝ) * (1 - x) ^ (-(1 / 4 : ℝ))
  set σ' : ℝ → ℝ := fun x => (1 / 4 : ℝ) * x ^ (-(3 / 4 : ℝ)) * (1 - x) ^ (-(5 / 4 : ℝ))
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt σ (σ' x) (Set.Ioo 0 1) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun t : ℝ => t ^ (1 / 4 : ℝ))
        ((1 / 4 : ℝ) * x ^ ((1 / 4 : ℝ) - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
    have hd2_inner : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (-(1 / 4 : ℝ)))
        ((-(1 / 4 : ℝ) * (1 - x) ^ (-(1 / 4 : ℝ) - 1)) * (-1)) x :=
      (Real.hasDerivAt_rpow_const (Or.inl h1x.ne')).comp x hd2_inner
    have hd := hd1.mul hd2
    have hEq : (1 / 4 : ℝ) * x ^ ((1 / 4 : ℝ) - 1) * (1 - x) ^ (-(1 / 4 : ℝ)) +
        x ^ (1 / 4 : ℝ) * (-(1 / 4 : ℝ) * (1 - x) ^ (-(1 / 4 : ℝ) - 1) * -1) = σ' x := by
      have hxpow : x ^ (1 / 4 : ℝ) = x * x ^ (-(3 / 4 : ℝ)) := by
        conv_lhs => rw [show (1 / 4 : ℝ) = 1 + (-(3 / 4 : ℝ)) by norm_num]
        rw [Real.rpow_add hx0, Real.rpow_one]
      have h1xpow : (1 - x) ^ (-(1 / 4 : ℝ)) = (1 - x) * (1 - x) ^ (-(5 / 4 : ℝ)) := by
        conv_lhs => rw [show -(1 / 4 : ℝ) = 1 + (-(5 / 4 : ℝ)) by norm_num]
        rw [Real.rpow_add h1x, Real.rpow_one]
      have hsub1 : (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) := by norm_num
      have hsub2 : -(1 / 4 : ℝ) - 1 = -(5 / 4 : ℝ) := by norm_num
      rw [hsub1, hsub2, hxpow, h1xpow]
      simp only [σ']
      ring
    rw [hEq] at hd
    exact hd.hasDerivWithinAt
  have hinj : Set.InjOn σ (Set.Ioo 0 1) := by
    have hmono : StrictMonoOn σ (Set.Ioo 0 1) := by
      intro x hx y hy hxy
      simp only [σ]
      have h1 : x ^ (1 / 4 : ℝ) < y ^ (1 / 4 : ℝ) :=
        Real.rpow_lt_rpow hx.1.le hxy (by norm_num)
      have h2 : (1 - x) ^ (-(1 / 4 : ℝ)) < (1 - y) ^ (-(1 / 4 : ℝ)) := by
        rw [Real.rpow_neg (by linarith [hx.2]), Real.rpow_neg (by linarith [hy.2])]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by linarith [hy.2]) _)
          (Real.rpow_lt_rpow (by linarith [hy.2]) (by linarith) (by norm_num))
      exact mul_lt_mul'' h1 h2 (Real.rpow_nonneg hx.1.le _)
        (Real.rpow_nonneg (by linarith [hx.2]) _)
    exact hmono.injOn
  have himg : σ '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
    ext s
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      exact mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos (by linarith) _)
    · intro hs
      set d := 1 + s ^ 4
      have hd : 0 < d := by positivity
      refine ⟨s ^ 4 / d, ⟨by positivity, by rw [div_lt_one hd]; linarith⟩, ?_⟩
      have h1sub : 1 - s ^ 4 / d = d⁻¹ := by field_simp [hd.ne']; simp only [d]; ring
      simp only [σ, h1sub]
      rw [Real.div_rpow (by positivity) hd.le, Real.inv_rpow hd.le,
        Real.rpow_neg hd.le, inv_inv]
      have hpow : (s ^ 4) ^ (1 / 4 : ℝ) = s := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
        norm_num
      rw [hpow]
      have hdq : d ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hd _).ne'
      field_simp [hdq]
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  have hcongr : ∫ x in Set.Ioo (0 : ℝ) 1, |σ' x| • (Real.sqrt (σ x ^ 4 + 1))⁻¹ =
      (1 / 4 : ℝ) * ∫ x in Set.Ioo (0 : ℝ) 1,
        x ^ (-(3 / 4 : ℝ)) * (1 - x) ^ (-(3 / 4 : ℝ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
    have hx0 : 0 < x := hx.1
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hσ'_pos : 0 < σ' x := by
      simp only [σ']
      exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hx0 _))
        (Real.rpow_pos_of_pos h1x _)
    rw [smul_eq_mul, abs_of_pos hσ'_pos]
    have hσ4 : σ x ^ 4 = x * (1 - x)⁻¹ := by
      simp only [σ, mul_pow]
      have h1 : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
      have h2 : ((1 - x) ^ (-(1 / 4 : ℝ))) ^ 4 = (1 - x)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h1x.le]
        norm_num
        rw [Real.rpow_neg_one]
      rw [h1, h2]
    have hσ4_add : σ x ^ 4 + 1 = (1 - x)⁻¹ := by
      rw [hσ4]; field_simp [h1x.ne']; ring
    have hsqrt : (Real.sqrt (σ x ^ 4 + 1))⁻¹ = (1 - x) ^ (1 / 2 : ℝ) := by
      rw [hσ4_add, Real.sqrt_inv, inv_inv, Real.sqrt_eq_rpow]
    rw [hsqrt]
    simp only [σ']
    have hcomb : (1 - x) ^ (-(5 / 4 : ℝ)) * (1 - x) ^ (1 / 2 : ℝ) = (1 - x) ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add h1x]; norm_num
    calc (1 / 4 : ℝ) * x ^ (-(3 / 4 : ℝ)) * (1 - x) ^ (-(5 / 4 : ℝ)) * (1 - x) ^ (1 / 2 : ℝ)
        = (1 / 4 : ℝ) * x ^ (-(3 / 4 : ℝ)) * ((1 - x) ^ (-(5 / 4 : ℝ)) * (1 - x) ^ (1 / 2 : ℝ)) := by
          ring
      _ = (1 / 4 : ℝ) * (x ^ (-(3 / 4 : ℝ)) * (1 - x) ^ (-(3 / 4 : ℝ))) := by rw [hcomb]; ring
  rw [hcongr]
  have hbeta : ∫ x in Set.Ioo (0 : ℝ) 1, x ^ (-(3 / 4 : ℝ)) * (1 - x) ^ (-(3 / 4 : ℝ)) =
      Real.Gamma (1 / 4) ^ 2 / Real.sqrt Real.pi := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hC : ((∫ x in (0 : ℝ)..1, x ^ (-(3 / 4 : ℝ)) * (1 - x) ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) =
        Complex.betaIntegral (1 / 4) (1 / 4) := by
      rw [← intervalIntegral.integral_ofReal]
      unfold Complex.betaIntegral
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      have hx0 : 0 ≤ x := hx.1
      have h1x : 0 ≤ 1 - x := by linarith [hx.2]
      push_cast
      have hpow1 : ((x ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) = (x : ℂ) ^ ((1 / 4 : ℂ) - 1) := by
        rw [Complex.ofReal_cpow hx0]
        congr 1; norm_num
      have hpow2 : (((1 - x) ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) = (1 - (x : ℂ)) ^ ((1 / 4 : ℂ) - 1) := by
        rw [Complex.ofReal_cpow h1x]
        push_cast; congr 1; norm_num
      rw [hpow1, hpow2]
    have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral
      (s := (1 / 4 : ℂ)) (t := (1 / 4 : ℂ)) (by norm_num) (by norm_num)
    rw [← hC] at hG
    have h14 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
    have h12 : (1 / 4 : ℂ) + (1 / 4 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h12, h14, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Real.Gamma_one_half_eq] at hG
    have hR : Real.Gamma (1 / 4) * Real.Gamma (1 / 4) =
        Real.sqrt Real.pi *
          ∫ x in (0 : ℝ)..1, x ^ (-(3 / 4 : ℝ)) * (1 - x) ^ (-(3 / 4 : ℝ)) := by
      exact Complex.ofReal_injective (by push_cast; exact hG)
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    field_simp [hsqrt_ne]
    nlinarith
  rw [hbeta]
  ring

lemma q40 :
    θ3 (Real.exp (-Real.pi)) ^ 4 = Real.pi / Real.Gamma (3 / 4) ^ 4 := by
  set t := θ3 (Real.exp (-Real.pi))
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num)
    (q29 (Real.exp_pos _).le (q1.trans (by norm_num)))
  have hratio : θ4 (Real.exp (-Real.pi)) ^ 2 = t ^ 2 / Real.sqrt 2 := by
    have h := q20
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    field_simp [hsq2]
    linarith
  have hJ_val : J (t ^ 2) (θ4 (Real.exp (-Real.pi)) ^ 2) = Real.pi := q55
  have hscale : J (t ^ 2) (θ4 (Real.exp (-Real.pi)) ^ 2) =
      (t ^ 2 / 2)⁻¹ * J 2 (Real.sqrt 2) := by
    have h1 : t ^ 2 = (t ^ 2 / 2) * 2 := by ring
    have h2 : θ4 (Real.exp (-Real.pi)) ^ 2 = (t ^ 2 / 2) * Real.sqrt 2 := by
      rw [hratio]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      field_simp [hne]
      nlinarith
    conv_lhs => rw [h1, h2]
    exact q66 (by positivity)
  have ht2 : t ^ 2 = Real.Gamma (1 / 4) ^ 2 / (2 * Real.pi * Real.sqrt Real.pi) := by
    rw [hJ_val, q48, q21] at hscale
    have ht2_ne : t ^ 2 ≠ 0 := (sq_pos_of_pos ht_pos).ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    field_simp [ht2_ne, hpi_ne, hspi_ne] at hscale ⊢
    nlinarith
  have ht4 : t ^ 4 = Real.Gamma (1 / 4) ^ 4 / (4 * Real.pi ^ 3) := by
    have hsq : t ^ 4 = (t ^ 2) ^ 2 := by ring
    rw [hsq, ht2, div_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  have hrefl : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.pi * Real.sqrt 2 := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
    have h1 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    have h2 : Real.pi * (1 / 4 : ℝ) = Real.pi / 4 := by ring
    rw [h1, h2, Real.sin_pi_div_four] at h
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    rw [h]
    field_simp [hne]
    nlinarith
  have hrefl4 : Real.Gamma (1 / 4) ^ 4 * Real.Gamma (3 / 4) ^ 4 = 4 * Real.pi ^ 4 := by
    have h := congrArg (· ^ 4) hrefl
    rw [mul_pow, mul_pow] at h
    have hs4 : Real.sqrt 2 ^ 4 = 4 := by
      have : Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      rw [this, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hs4] at h
    linarith
  have hG34_pos : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [ht4]
  field_simp [hpi_ne, hG34_pos.ne']
  nlinarith

/- Part 3: Series convergence, Cauchy products, and final solution -/

lemma q8 (n : ℕ) : (0 : ℤ) ≤ theta3Coeff n := by
  unfold theta3Coeff
  split_ifs <;> norm_num

lemma q15 : theta3Coeff 0 = 1 := by
  simp [theta3Coeff]

lemma q30 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ => (theta3Coeff n : ℝ) * q ^ n) (θ3 q) := by
  set f : ℕ → ℝ := fun n => (theta3Coeff n : ℝ) * q ^ n
  have hsq_inj : Function.Injective (fun k : ℕ => k ^ 2) := by
    intro i j hij
    have : i * i = j * j := by simpa [sq] using hij
    exact Nat.mul_self_inj.1 this
  have hsupport : ∀ n, n ∉ Set.range (fun k : ℕ => k ^ 2) → f n = 0 := by
    intro n hn
    have hnsq : ¬ IsSquare n := by
      rintro ⟨k, rfl⟩
      exact hn ⟨k, by ring⟩
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hn ⟨0, by ring⟩
    simp [f, theta3Coeff, hn0, hnsq]
  rw [← hsq_inj.hasSum_iff hsupport]
  have hcomp : (f ∘ fun k : ℕ => k ^ 2) = fun k : ℕ => if k = 0 then 1 else 2 * q ^ (k ^ 2) := by
    ext k
    cases k with
    | zero => simp [f, q15]
    | succ k =>
      have hsq : IsSquare ((k + 1) ^ 2) := ⟨k + 1, by ring⟩
      simp [f, theta3Coeff, hsq]
  rw [hcomp]
  have hsumm : Summable (fun k : ℕ => q ^ ((k + 1) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun k => pow_nonneg hq0 _) (fun k => ?_)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left q)
    rw [← pow_succ']
    exact pow_le_pow_of_le_one hq0 hq1.le (Nat.le_self_pow (by decide) (k + 1))
  have hhs : HasSum (fun k : ℕ => 2 * q ^ ((k + 1) ^ 2)) (2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2)) :=
    (hsumm.hasSum).mul_left 2
  rw [q11 hq0 hq1]
  rw [← hasSum_nat_add_iff' 1]
  simpa using hhs

noncomputable def q17 : ℕ → ℝ
  | 0 => 1
  | n + 1 => ∑ k : Fin (n + 1), q17 k.1 * (theta3Coeff (n + 1 - k.1) : ℝ)

lemma q6 (n : ℕ) :
    0 ≤ q17 n ∧ |(A004402 n : ℝ)| ≤ q17 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp [q17, A004402]
    | succ n =>
      constructor
      · simp only [q17]
        refine Finset.sum_nonneg (fun k _ => ?_)
        exact mul_nonneg (ih k.1 k.2).1 (by exact_mod_cast q8 _)
      · simp only [q17, A004402, Int.cast_neg, Int.cast_sum, Int.cast_mul, abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum (fun k _ => ?_)
        have hr4 : (0 : ℝ) ≤ (theta3Coeff (n + 1 - k.1) : ℝ) := by
          exact_mod_cast q8 _
        rw [abs_mul, abs_of_nonneg hr4]
        exact mul_le_mul_of_nonneg_right (ih k.1 k.2).2 hr4

lemma q43 : θ3 (Real.exp (-Real.pi)) < 2 := by
  set x := Real.exp (-Real.pi)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx20 : x < 1 / 20 := q1
  have hx1 : x < 1 := hx20.trans (by norm_num)
  have hle : θ3 x ≤ 1 + 2 * (x / (1 - x)) := q49 hx0 hx1
  have hfrac : x / (1 - x) < 1 / 19 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

lemma q37 :
    Summable (fun n : ℕ => ‖(A004402 n : ℝ) * Real.exp (-Real.pi) ^ n‖) := by
  set x := Real.exp (-Real.pi)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x < 1 := q1.trans (by norm_num)
  have hr4_has : HasSum (fun n : ℕ => (theta3Coeff n : ℝ) * x ^ n) (θ3 x) :=
    q30 hx0 hx1
  have hr4_shift : HasSum (fun m : ℕ => (theta3Coeff (m + 1) : ℝ) * x ^ (m + 1))
      (θ3 x - 1) := by
    have h := (hasSum_nat_add_iff' 1).2 hr4_has
    simp only [Finset.sum_range_one, q15, Int.cast_one, pow_zero, mul_one] at h
    simpa [add_comm] using h
  set P := θ3 x - 1
  have hP0 : 0 ≤ P := by
    have h1 := q29 hx0 hx1
    linarith
  have hP1 : P < 1 := by linarith [q43]
  have hb_summ : Summable (fun n : ℕ => q17 n * x ^ n) := by
    refine summable_of_sum_range_le
      (fun n => mul_nonneg (q6 n).1 (pow_nonneg hx0 n))
      (c := (1 - P)⁻¹) (fun N => ?_)
    cases N with
    | zero =>
      simp only [Finset.sum_range_zero]
      exact inv_nonneg.2 (by linarith)
    | succ N =>
      set S := ∑ n ∈ Finset.range (N + 1), q17 n * x ^ n
      have hS_split : S = 1 + ∑ n ∈ Finset.range N, q17 (n + 1) * x ^ (n + 1) := by
        simp only [S, Finset.sum_range_succ']
        simp only [q17, pow_zero, mul_one]
        ring
      have hdouble : ∑ n ∈ Finset.range N, q17 (n + 1) * x ^ (n + 1) ≤ S * P := by
        have hrew : ∑ n ∈ Finset.range N, q17 (n + 1) * x ^ (n + 1) =
            ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
              (q17 k * x ^ k) * ((theta3Coeff (n + 1 - k) : ℝ) * x ^ (n + 1 - k)) := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          simp only [q17]
          rw [Fin.sum_univ_eq_sum_range (fun k => q17 k * (theta3Coeff (n + 1 - k) : ℝ)),
            Finset.sum_mul]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
          have hpow : x ^ k * x ^ (n + 1 - k) = x ^ (n + 1) := by
            rw [← pow_add]; congr 1; omega
          calc q17 k * (theta3Coeff (n + 1 - k) : ℝ) * x ^ (n + 1)
              = q17 k * (theta3Coeff (n + 1 - k) : ℝ) *
                  (x ^ k * x ^ (n + 1 - k)) := by rw [hpow]
            _ = _ := by ring
        rw [hrew]
        set fB : ℕ → ℝ := fun k => q17 k * x ^ k
        set fR : ℕ → ℝ := fun m => (theta3Coeff (m + 1) : ℝ) * x ^ (m + 1)
        have hsub : ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
            fB k * ((theta3Coeff (n + 1 - k) : ℝ) * x ^ (n + 1 - k)) ≤
            (∑ k ∈ Finset.range (N + 1), fB k) * (∑ m ∈ Finset.range N, fR m) := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_sigma']
          set Dom := (Finset.range N).sigma (fun n => Finset.range (n + 1))
          set Cod := Finset.range (N + 1) ×ˢ Finset.range N
          set φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
          have hmap : ∑ p ∈ Dom,
              fB p.2 * ((theta3Coeff (p.1 + 1 - p.2) : ℝ) * x ^ (p.1 + 1 - p.2)) =
              ∑ q ∈ Dom.image φ, fB q.1 * fR q.2 := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl (fun p hp => ?_)
              rcases p with ⟨n, k⟩
              simp only [Dom, Finset.mem_sigma, Finset.mem_range] at hp
              simp only [φ, fR]
              have hidx : n - k + 1 = n + 1 - k := by omega
              rw [hidx]
            · intro p₁ hp₁ p₂ hp₂ heq
              rcases p₁ with ⟨n₁, k₁⟩
              rcases p₂ with ⟨n₂, k₂⟩
              simp only [Dom, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
              simp only [φ, Prod.mk.injEq] at heq
              have hk : k₁ = k₂ := heq.1
              have hn : n₁ = n₂ := by omega
              subst hk; subst hn; rfl
          rw [hmap]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => ?_)
          · intro q hq
            rcases Finset.mem_image.1 hq with ⟨⟨n, k⟩, hnk, rfl⟩
            simp only [Dom, Finset.mem_sigma, Finset.mem_range] at hnk
            simp only [Cod, φ, Finset.mem_product, Finset.mem_range]
            omega
          · exact mul_nonneg (mul_nonneg (q6 q.1).1 (pow_nonneg hx0 _))
              (mul_nonneg (by exact_mod_cast q8 _) (pow_nonneg hx0 _))
        have hP_ge : ∑ m ∈ Finset.range N, fR m ≤ P := by
          rw [← hr4_shift.tsum_eq]
          exact hr4_shift.summable.sum_le_tsum (Finset.range N) (fun m _ =>
            mul_nonneg (by exact_mod_cast q8 _) (pow_nonneg hx0 _))
        have hS0 : 0 ≤ S := Finset.sum_nonneg (fun k _ =>
          mul_nonneg (q6 k).1 (pow_nonneg hx0 k))
        exact hsub.trans (mul_le_mul_of_nonneg_left hP_ge hS0)
      have hS_le : S ≤ 1 + S * P := by linarith
      have h1mP : 0 < 1 - P := by linarith
      have hmul : S * (1 - P) ≤ 1 := by linarith
      rw [← one_div, le_div_iff₀ h1mP]
      exact hmul
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hb_summ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 n)]
  exact mul_le_mul_of_nonneg_right (q6 n).2 (pow_nonneg hx0 n)

lemma main_proof :
    HasSum (fun k : ℕ => (A004402 k : ℝ) / Real.exp ((k : ℝ) * Real.pi))
      (Real.Gamma (3 / 4) / Real.pi ^ (1 / 4 : ℝ)) := by
  set x := Real.exp (-Real.pi)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x < 1 := q1.trans (by norm_num)
  have ha_norm : Summable (fun k : ℕ => ‖(A004402 k : ℝ) * x ^ k‖) :=
    q37
  have ha_summ : Summable (fun k : ℕ => (A004402 k : ℝ) * x ^ k) :=
    ha_norm.of_norm
  have hr4_has : HasSum (fun m : ℕ => (theta3Coeff m : ℝ) * x ^ m) (θ3 x) :=
    q30 hx0 hx1
  have hr4_norm : Summable (fun m : ℕ => ‖(theta3Coeff m : ℝ) * x ^ m‖) := by
    have heq : (fun m : ℕ => ‖(theta3Coeff m : ℝ) * x ^ m‖) =
        fun m => (theta3Coeff m : ℝ) * x ^ m := by
      ext m
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (by exact_mod_cast q8 m) (pow_nonneg hx0 m))]
    rw [heq]
    exact hr4_has.summable
  have hmul := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha_norm hr4_norm
  rw [hr4_has.tsum_eq] at hmul
  have hinner : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1),
        ((A004402 k : ℝ) * x ^ k) *
          ((theta3Coeff (n - k) : ℝ) * x ^ (n - k))) =
      if n = 0 then 1 else 0 := by
    intro n
    cases n with
    | zero =>
      simp [A004402, q15]
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hfactor : (∑ k ∈ Finset.range (n + 2),
          ((A004402 k : ℝ) * x ^ k) *
            ((theta3Coeff (n + 1 - k) : ℝ) * x ^ (n + 1 - k))) =
          (∑ k ∈ Finset.range (n + 2),
            (A004402 k : ℝ) * (theta3Coeff (n + 1 - k) : ℝ)) *
            x ^ (n + 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hkn : k ≤ n + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have hpow : x ^ k * x ^ (n + 1 - k) = x ^ (n + 1) := by
          rw [← pow_add, Nat.add_sub_of_le hkn]
        calc (A004402 k : ℝ) * x ^ k *
              ((theta3Coeff (n + 1 - k) : ℝ) * x ^ (n + 1 - k))
            = (A004402 k : ℝ) * (theta3Coeff (n + 1 - k) : ℝ) *
                (x ^ k * x ^ (n + 1 - k)) := by ring
          _ = _ := by rw [hpow]
      rw [hfactor]
      have hzero : (∑ k ∈ Finset.range (n + 2),
          (A004402 k : ℝ) * (theta3Coeff (n + 1 - k) : ℝ)) = 0 := by
        rw [Finset.sum_range_succ, Nat.sub_self, q15, Int.cast_one, mul_one]
        simp only [A004402, Int.cast_neg, Int.cast_sum, Int.cast_mul]
        rw [Fin.sum_univ_eq_sum_range (fun k =>
          (A004402 k : ℝ) * (theta3Coeff (n + 1 - k) : ℝ))]
        ring
      rw [hzero, zero_mul]
  have hrhs : (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
      ((A004402 k : ℝ) * x ^ k) *
        ((theta3Coeff (n - k) : ℝ) * x ^ (n - k))) = 1 := by
    simp only [hinner, tsum_ite_eq]
  have hG : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hs : 0 < Real.pi ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos Real.pi_pos _
  have hs4 : (Real.pi ^ (1 / 4 : ℝ)) ^ 4 = Real.pi := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    norm_num
  have hθ : θ3 x = Real.pi ^ (1 / 4 : ℝ) / Real.Gamma (3 / 4) := by
    have h4 : θ3 x ^ 4 = (Real.pi ^ (1 / 4 : ℝ) / Real.Gamma (3 / 4)) ^ 4 := by
      rw [q40, div_pow, hs4]
    have ht0 : 0 ≤ θ3 x := by linarith [q29 hx0 hx1]
    exact (pow_left_inj₀ ht0 (by positivity) (by norm_num)).1 h4
  rw [hrhs, hθ] at hmul
  have htsum : (∑' k : ℕ, (A004402 k : ℝ) * x ^ k) =
      Real.Gamma (3 / 4) / Real.pi ^ (1 / 4 : ℝ) := by
    rw [eq_div_iff hs.ne']
    field_simp at hmul
    linarith
  have heq_fn : (fun k : ℕ => (A004402 k : ℝ) / Real.exp ((k : ℝ) * Real.pi)) =
      fun k : ℕ => (A004402 k : ℝ) * x ^ k := by
    ext k
    simp only [x, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  rw [heq_fn, ← htsum]
  exact ha_summ.hasSum

end NeonProof

theorem OMA.solution : type_of% @OMA.S_oeis_a327995.main :=
  NeonProof.main_proof
