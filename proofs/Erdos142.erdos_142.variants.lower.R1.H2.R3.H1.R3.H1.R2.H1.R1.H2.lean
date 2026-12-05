import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H1_R1
import Mathlib
namespace OMAProofDirichletCircle
theorem core (p : ℕ) [hp : Fact p.Prime] (F : Finset (ZMod p)) (m : ℕ) (hm : 0 < m)
    (hcard : m ^ F.card < p) :
    ∃ q : ZMod p, q ≠ 0 ∧ ∀ s ∈ F, ∃ t : ℤ, (t : ZMod p) = s * q ∧ (m : ℤ) * |t| < p := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hpos : 0 < p := hp.out.pos
  let G : ZMod p → (F → Fin m) := fun x s =>
    ⟨m * (s.1 * x).val / p, by
      rw [Nat.div_lt_iff_lt_mul hpos]
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hm⟩
  have hc : Fintype.card (F → Fin m) < Fintype.card (ZMod p) := by
    simpa [Fintype.card_fun, ZMod.card] using hcard
  obtain ⟨x, y, hxy, hG⟩ := Fintype.exists_ne_map_eq_of_card_lt G hc
  refine ⟨x - y, sub_ne_zero.mpr hxy, fun s hs => ⟨((s * x).val : ℤ) - ((s * y).val : ℤ), ?_, ?_⟩⟩
  · push_cast [ZMod.natCast_zmod_val]
    ring
  · have hq : m * (s * x).val / p = m * (s * y).val / p := by
      have := congrArg Fin.val (congrFun hG ⟨s, hs⟩)
      simpa [G] using this
    have e1 := Nat.div_add_mod (m * (s * x).val) p
    have e2 := Nat.div_add_mod (m * (s * y).val) p
    have m1 := Nat.mod_lt (m * (s * x).val) hpos
    have m2 := Nat.mod_lt (m * (s * y).val) hpos
    rw [hq] at e1
    have hbox : ((m * (s * x).val : ℕ) : ℤ) - (m * (s * y).val : ℕ) < p ∧
        ((m * (s * y).val : ℕ) : ℤ) - (m * (s * x).val : ℕ) < p := by
      generalize m * (s * x).val = A at *
      generalize m * (s * y).val = B at *
      generalize p * (B / p) = w at *
      omega
    push_cast at hbox
    rw [← abs_of_nonneg (show (0 : ℤ) ≤ m by positivity), ← abs_mul, abs_lt]
    constructor <;> nlinarith [hbox.1, hbox.2]
theorem norm_le_abs (x : ℝ) : ‖(x : AddCircle (1 : ℝ))‖ ≤ |x| := by
  rw [AddCircle.norm_eq]
  simpa using round_le x 0
theorem solve (p : ℕ) [hp : Fact p.Prime] (F : Finset (ZMod p)) (u D : ℝ)
    (hu : 0 < u) (hu8 : u ≤ 1/8) (hD : 2*(max 1 F.card:ℕ)*Real.log (8/u) ≤ D)
    (hDp : D ≤ Real.log (p:ℝ)) :
    ∃ (L : ℕ) (q : ZMod p), q ≠ 0 ∧ 3 ≤ L ∧
      Real.exp (Real.log (p:ℝ)/D) ≤ (L:ℝ) ∧ L ≤ p ∧
      ∀ j ∈ Finset.range L, ∀ s ∈ F, ‖ZMod.toAddCircle (s*(j • q))‖ < u := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp2 : 2 ≤ p := hp.out.two_le
  have hpR : (0:ℝ) < p := by positivity
  set n := F.card
  have hlog8 : 1 ≤ Real.log (8/u) :=
    (Real.le_log_iff_exp_le (by positivity)).2 (by rw [le_div_iff₀ hu]; nlinarith [Real.exp_one_lt_d9])
  have hmax : (1:ℝ) ≤ ((max 1 n : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 n
  have hD2 : 2 ≤ D := by nlinarith
  have hDpos : 0 < D := by linarith
  have hratio : 1 ≤ Real.log p / D := by rw [le_div_iff₀ hDpos]; linarith
  set E := Real.exp (Real.log p / D) with hE
  have hE2 : 2 < E := by linarith [Real.exp_le_exp.mpr hratio, Real.exp_one_gt_d9]
  have hEp : E ≤ p :=
    (Real.exp_le_exp.2 (div_le_self (by linarith) (by linarith))).trans_eq (Real.exp_log hpR)
  set L := ⌈E⌉₊
  have hL3 : 3 ≤ L := Nat.lt_ceil.mpr (by norm_num; linarith)
  have hEL : E ≤ L := Nat.le_ceil E
  have hLp : L ≤ p := Nat.ceil_le.mpr hEp
  have hLE : (L:ℝ) < E + 1 := Nat.ceil_lt_add_one (by linarith)
  set m := ⌈(L:ℝ)/u⌉₊ with hm
  have hLu : (L:ℝ)/u ≤ m := Nat.le_ceil _
  have hmlt : (m:ℝ) < L/u + 1 := Nat.ceil_lt_add_one (by positivity)
  have hLR : (3:ℝ) ≤ L := by exact_mod_cast hL3
  have hmR : (0:ℝ) < m := lt_of_lt_of_le (by positivity) hLu
  have hmpos : 0 < m := by exact_mod_cast hmR
  have hm4 : (m:ℝ) ≤ 4 * E / u := by
    rw [le_div_iff₀ hu]
    nlinarith [mul_lt_mul_of_pos_right hmlt hu, div_mul_cancel₀ (L:ℝ) hu.ne']
  have hcard : m ^ n < p := by
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · rw [h0, pow_zero]; omega
    have hmax' : ((max 1 n : ℕ) : ℝ) = n := by rw [max_eq_right hn]
    rw [hmax'] at hD
    have hnR : (0:ℝ) < n := by exact_mod_cast hn
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_pow,
      ← Real.log_lt_log_iff (by positivity) hpR, Real.log_pow]
    have hlm : Real.log m ≤ Real.log (4/u) + Real.log p / D := by
      calc Real.log m ≤ Real.log (4*E/u) := Real.log_le_log hmR hm4
        _ = Real.log (4/u) + Real.log p / D := by
          rw [show 4*E/u = (4/u) * E by ring, Real.log_mul (by positivity) (by positivity), hE,
            Real.log_exp]
    have h48 : Real.log (4/u) < Real.log (8/u) :=
      Real.log_lt_log (by positivity) (by rw [div_lt_div_iff_of_pos_right hu]; norm_num)
    have hA : (n:ℝ) * Real.log (4/u) < Real.log p / 2 := by
      nlinarith [mul_lt_mul_of_pos_left h48 hnR]
    have hlp : 0 ≤ Real.log p := by linarith
    have hB : (n:ℝ) * (Real.log p / D) ≤ Real.log p / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ hDpos (by norm_num)]
      have h2n : 2 * (n:ℝ) ≤ D := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2n hlp]
    calc (n:ℝ) * Real.log m ≤ n * (Real.log (4/u) + Real.log p / D) :=
          mul_le_mul_of_nonneg_left hlm hnR.le
      _ < Real.log p := by nlinarith
  obtain ⟨q, hq0, hq⟩ := core p F m hmpos hcard
  refine ⟨L, q, hq0, hL3, hEL, hLp, ?_⟩
  intro j hj s hs
  obtain ⟨t, ht, hmt⟩ := hq s hs
  have hz : s * (j • q) = (((j:ℤ) * t : ℤ) : ZMod p) := by
    rw [nsmul_eq_mul]; push_cast; rw [ht]; ring
  rw [hz, ZMod.toAddCircle_intCast]
  refine lt_of_le_of_lt (norm_le_abs _) ?_
  have hjL : (j:ℝ) < L := by exact_mod_cast Finset.mem_range.mp hj
  have hmt' : (m:ℝ) * |(t:ℝ)| < p := by exact_mod_cast hmt
  have hLum : (L:ℝ) ≤ u * m := by rwa [div_le_iff₀ hu, mul_comm] at hLu
  rw [abs_div, abs_of_pos hpR, div_lt_iff₀ hpR]
  push_cast
  rw [abs_mul, Nat.abs_cast]
  nlinarith [mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ u * m by linarith) (abs_nonneg (t:ℝ)),
    mul_lt_mul_of_pos_left hmt' hu]
end OMAProofDirichletCircle
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H1_R1.H2 :=
  fun p _ F u D => OMAProofDirichletCircle.solve p F u D
