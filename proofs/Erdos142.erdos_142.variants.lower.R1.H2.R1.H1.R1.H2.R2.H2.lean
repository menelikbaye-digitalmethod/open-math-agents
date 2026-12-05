import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R2

/-!
# General Gowers `U^s` generalized von Neumann inequality on `ZMod p`

Proved over any finite field `K`, by induction on `s` starting from `s = 0`, where the
inequality is the identity `∑ x, ∑ d, f₀ (x + c₀ * d) = |K| * ∑ x, f₀ x`.

Inductive step `s → s + 1`: shifting `x ↦ x - c₀ * d` isolates the 1-bounded `f₀` at the base point,
Cauchy-Schwarz over `x` costs one factor `|K|`, and expanding the square with `e = d + h` writes it as
`∑ h, Λ_h`, where `Λ_h` is the `(s + 1)`-term fm with shifts `cᵢ₊₁ - c₀` (still injective) and the
1-bounded multiplicative derivatives `z ↦ fᵢ₊₁ z * fᵢ₊₁ (z + (cᵢ₊₁ - c₀) * h)`. The power mean inequality
`(∑ h, Λ_h) ^ (2 ^ s) ≤ |K| ^ (2 ^ s - 1) * ∑ h, Λ_h ^ (2 ^ s)` and the inductive hypothesis bound each
term by a `U^s` cb sum of a derivative of the last function. Rescaling `h` by the unit
`c_last - c₀ ≠ 0` turns their sum into the `U^(s+1)` cb sum, and the exponents add up:
`2 ^ s + (2 ^ s - 1) + (2 ^ (s + 1) - s - 1) = 2 ^ (s + 2) - (s + 1) - 1`.
-/

open Finset

namespace G

variable {K : Type*} [Field K] [Fintype K]

/-- Gowers `U^s` cb sum of `g`. -/
noncomputable def cb (s : ℕ) (g : K → ℝ) : ℝ :=
  ∑ x : K, ∑ h : Fin s → K, ∏ ω : Fin s → Bool, g (x + ∑ j : Fin s, if ω j then h j else 0)

/-- The `(s + 1)`-term linear fm with shifts `c`. -/
noncomputable def fm (s : ℕ) (c : Fin (s + 1) → K) (f : Fin (s + 1) → K → ℝ) : ℝ :=
  ∑ x : K, ∑ d : K, ∏ i : Fin (s + 1), f i (x + c i * d)

/-- Power mean inequality for exponents `2 ^ n`, by repeated Cauchy-Schwarz. -/
theorem pm {ι : Type*} [Fintype ι] (n : ℕ) (A : ι → ℝ) :
    (∑ i, A i) ^ (2 ^ n) ≤ (Fintype.card ι : ℝ) ^ (2 ^ n - 1) * ∑ i, A i ^ (2 ^ n) := by
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
    have hcs : (∑ i, A i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, A i ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := A)
    have hpos : 0 ≤ (Fintype.card ι : ℝ) ^ (2 ^ n) := by positivity
    have he : 2 ^ n + (2 ^ n - 1) = 2 ^ (n + 1) - 1 := by
      have := Nat.one_le_two_pow (n := n)
      rw [pow_succ]
      omega
    calc (∑ i, A i) ^ (2 ^ (n + 1)) = ((∑ i, A i) ^ 2) ^ (2 ^ n) := by rw [pow_succ, pow_mul']
      _ ≤ ((Fintype.card ι : ℝ) * ∑ i, A i ^ 2) ^ (2 ^ n) :=
          pow_le_pow_left₀ (sq_nonneg _) hcs _
      _ = (Fintype.card ι : ℝ) ^ (2 ^ n) * (∑ i, A i ^ 2) ^ (2 ^ n) := mul_pow _ _ _
      _ ≤ (Fintype.card ι : ℝ) ^ (2 ^ n) *
            ((Fintype.card ι : ℝ) ^ (2 ^ n - 1) * ∑ i, (A i ^ 2) ^ (2 ^ n)) :=
          mul_le_mul_of_nonneg_left (ih fun i => A i ^ 2) hpos
      _ = (Fintype.card ι : ℝ) ^ (2 ^ (n + 1) - 1) * ∑ i, A i ^ (2 ^ (n + 1)) := by
          rw [← mul_assoc, ← pow_add, he]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          rw [pow_succ' 2 n, pow_mul]

theorem sq_le_one_of_abs {a : ℝ} (ha : |a| ≤ 1) : a ^ 2 ≤ 1 := by
  have h0 := abs_nonneg a
  rw [← sq_abs]
  nlinarith

theorem abs_mul_le_one' {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ ha (abs_nonneg b) hb

theorem sum_shift (e : K) (F : K → ℝ) :
    ∑ x, ∑ d, F (x + e * d) = (Fintype.card K : ℝ) * ∑ z, F z := by
  rw [sum_comm]
  have hd : ∀ d : K, ∑ x, F (x + e * d) = ∑ z, F z := fun d =>
    Equiv.sum_comp (Equiv.addRight (e * d)) F
  simp only [hd, sum_const, card_univ, nsmul_eq_mul]

/-- Moving the first function to the base point. -/
theorem shift_out (b : K) (u : K → ℝ) (R : K → K → ℝ) :
    ∑ x, ∑ d, u (x + b * d) * R x d = ∑ y, u y * ∑ d, R (y - b * d) d := by
  calc ∑ x, ∑ d, u (x + b * d) * R x d
      = ∑ d, ∑ x, u (x + b * d) * R x d := sum_comm
    _ = ∑ d, ∑ y, u y * R (y - b * d) d := by
        refine sum_congr rfl fun d _ => ?_
        rw [← Equiv.sum_comp (Equiv.subRight (b * d)) (fun x => u (x + b * d) * R x d)]
        simp only [Equiv.subRight_apply, sub_add_cancel]
    _ = ∑ y, ∑ d, u y * R (y - b * d) d := sum_comm
    _ = ∑ y, u y * ∑ d, R (y - b * d) d := by simp only [mul_sum]

/-- Expanding a square of a `d`-sum with the difference `h = e - d`. -/
theorem sq_expand (P : K → K → ℝ) :
    ∑ y, (∑ d, P y d) ^ 2 = ∑ h, ∑ y, ∑ d, P y d * P y (d + h) := by
  calc ∑ y, (∑ d, P y d) ^ 2 = ∑ y, ∑ d, ∑ e, P y d * P y e := by
        simp only [sq, sum_mul_sum]
    _ = ∑ y, ∑ d, ∑ h, P y d * P y (d + h) := by
        refine sum_congr rfl fun y _ => sum_congr rfl fun d _ => ?_
        exact (Equiv.sum_comp (Equiv.addLeft d) (fun e => P y d * P y e)).symm
    _ = ∑ y, ∑ h, ∑ d, P y d * P y (d + h) :=
        sum_congr rfl fun y _ => sum_comm
    _ = ∑ h, ∑ y, ∑ d, P y d * P y (d + h) := sum_comm

/-- Summing the `U^s` cb sums of the multiplicative derivatives of `F` in all directions
`b * h` gives the `U^(s+1)` cb sum. -/
theorem cube_collapse (s : ℕ) (F : K → ℝ) {b : K} (hb : b ≠ 0) :
    ∑ h, cb s (fun z => F z * F (z + b * h)) = cb (s + 1) F := by
  have e1 : ∑ h, cb s (fun z => F z * F (z + b * h)) = ∑ h, cb s (fun z => F z * F (z + h)) :=
    Equiv.sum_comp (Equiv.mulLeft₀ b hb) (fun h => cb s (fun z => F z * F (z + h)))
  rw [e1]
  unfold cb
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← (Fin.consEquiv fun _ => K).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
  rw [← (Fin.consEquiv fun _ => Bool).prod_comp, Fintype.prod_prod_type, Fintype.prod_bool,
    ← prod_mul_distrib]
  refine prod_congr rfl fun ω _ => ?_
  simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, if_true,
    Bool.false_eq_true, if_false, zero_add]
  ring_nf

/-- The generalized von Neumann inequality, by induction on `s`. -/
theorem gvn (s : ℕ) : ∀ (c : Fin (s + 1) → K), Function.Injective c →
    ∀ (f : Fin (s + 1) → K → ℝ), (∀ i : Fin s, ∀ x, |f i.castSucc x| ≤ 1) →
    fm s c f ^ (2 ^ s) ≤
      (Fintype.card K : ℝ) ^ (2 ^ (s + 1) - s - 1) * cb s (f (Fin.last s)) := by
  induction s with
  | zero =>
    intro c _ f _
    apply le_of_eq
    simp only [fm, cb, pow_zero, pow_one, Fin.prod_univ_succ, prod_empty, mul_one,
      univ_unique,
      sum_singleton, prod_singleton, univ_eq_empty, sum_empty,
      add_zero, Fin.last_zero]
    rw [sum_shift]
    norm_num
  | succ s ih =>
    intro c hc f hf
    set q : ℝ := (Fintype.card K : ℝ) with hq
    -- shifts and derivatives for the inductive hypothesis
    set c' : Fin (s + 1) → K := fun i => c i.succ - c 0 with hc'
    have hc'inj : Function.Injective c' := by
      intro i j hij
      exact Fin.succ_injective _ (hc (sub_left_inj.1 hij))
    let g : K → Fin (s + 1) → K → ℝ := fun h i z => f i.succ z * f i.succ (z + c' i * h)
    have hg : ∀ h, ∀ i : Fin s, ∀ x, |g h i.castSucc x| ≤ 1 := by
      intro h i x
      exact abs_mul_le_one' (by rw [Fin.succ_castSucc]; exact hf i.succ _)
        (by rw [Fin.succ_castSucc]; exact hf i.succ _)
    have hf0 : ∀ x, |f 0 x| ≤ 1 := hf 0
    -- the Cauchy-Schwarz step
    set T : K → ℝ := fun y => ∑ d, ∏ i : Fin (s + 1), f i.succ (y + c' i * d) with hT
    have hL : fm (s + 1) c f = ∑ y, f 0 y * T y := by
      unfold fm
      simp only [Fin.prod_univ_succ (n := s + 1)]
      rw [shift_out]
      refine sum_congr rfl fun y _ => ?_
      congr 1
      refine sum_congr rfl fun d _ => prod_congr rfl fun i _ => ?_
      congr 1
      simp only [hc']
      ring
    have hCS : fm (s + 1) c f ^ 2 ≤ q * ∑ y, T y ^ 2 := by
      rw [hL]
      calc (∑ y, f 0 y * T y) ^ 2 ≤ (∑ y, f 0 y ^ 2) * ∑ y, T y ^ 2 :=
            sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ q * ∑ y, T y ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun y _ => sq_nonneg _)
            calc ∑ y, f 0 y ^ 2 ≤ ∑ _y : K, (1 : ℝ) :=
                  sum_le_sum fun y _ => sq_le_one_of_abs (hf0 y)
              _ = q := by simp [hq]
    have hT2 : ∑ y, T y ^ 2 = ∑ h, fm s c' (g h) := by
      rw [hT, sq_expand]
      refine sum_congr rfl fun h _ => sum_congr rfl fun y _ =>
        sum_congr rfl fun d _ => ?_
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      congr 2
      ring
    have hlast : ∀ h, g h (Fin.last s) =
        fun z => f (Fin.last (s + 1)) z *
          f (Fin.last (s + 1)) (z + (c (Fin.last (s + 1)) - c 0) * h) := by
      intro h
      funext z
      simp only [g, hc', Fin.succ_last]
    have hb : c (Fin.last (s + 1)) - c 0 ≠ 0 := by
      refine sub_ne_zero.2 fun h => ?_
      exact absurd (hc h) (Fin.last_pos.ne')
    have hIH : ∀ h, fm s c' (g h) ^ (2 ^ s) ≤
        q ^ (2 ^ (s + 1) - s - 1) * cb s (g h (Fin.last s)) :=
      fun h => ih c' hc'inj (g h) (hg h)
    have hcollapse : ∑ h, cb s (g h (Fin.last s)) = cb (s + 1) (f (Fin.last (s + 1))) := by
      simp only [hlast]
      exact cube_collapse s _ hb
    have hJ := pm s (fun h => fm s c' (g h))
    rw [Fintype.card_eq_nat_card] at hJ
    have hexp : 2 ^ s + (2 ^ s - 1) + (2 ^ (s + 1) - s - 1) = 2 ^ (s + 1 + 1) - (s + 1) - 1 := by
      have h1 : s < 2 ^ s := Nat.lt_two_pow_self
      have h2 : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
      have h3 : 2 ^ (s + 1 + 1) = 4 * 2 ^ s := by ring
      omega
    have hq0 : 0 ≤ q := by positivity
    calc fm (s + 1) c f ^ (2 ^ (s + 1)) = (fm (s + 1) c f ^ 2) ^ (2 ^ s) := by
          rw [pow_succ, pow_mul']
      _ ≤ (q * ∑ h, fm s c' (g h)) ^ (2 ^ s) := by
          rw [← hT2]
          exact pow_le_pow_left₀ (sq_nonneg _) hCS _
      _ = q ^ (2 ^ s) * (∑ h, fm s c' (g h)) ^ (2 ^ s) := mul_pow _ _ _
      _ ≤ q ^ (2 ^ s) * (q ^ (2 ^ s - 1) * ∑ h, fm s c' (g h) ^ (2 ^ s)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa [hq, Nat.card_eq_fintype_card] using hJ
      _ ≤ q ^ (2 ^ s) * (q ^ (2 ^ s - 1) *
            ∑ h, q ^ (2 ^ (s + 1) - s - 1) * cb s (g h (Fin.last s))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (by positivity)
          exact sum_le_sum fun h _ => hIH h
      _ = q ^ (2 ^ (s + 1 + 1) - (s + 1) - 1) * cb (s + 1) (f (Fin.last (s + 1))) := by
          rw [← mul_sum, hcollapse, ← hexp, pow_add, pow_add]
          ring

end G

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R2.H2 := by
  intro s p _ _ c hc f hf
  have h := G.gvn s c hc f hf
  rw [ZMod.card] at h
  exact h
