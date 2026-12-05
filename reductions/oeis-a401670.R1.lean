import OMAStatements.S_oeis_a401670

open OMA.S_oeis_a401670 Filter
open scoped Topology

namespace KingDimer

/-- A subquadratic error is determined by the defect of its doubling equation. -/
theorem dyadic_stability (b : ℕ → ℝ)
    (hb : Tendsto (fun n : ℕ => b n / (n:ℝ)^2) atTop (𝓝 0))
    (hd : Tendsto (fun n => b (2*n) - 4 * b n) atTop (𝓝 0)) :
    Tendsto b atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 hd ε hε
  refine ⟨max 1 N, ?_⟩
  intro n hn
  have hn₁ : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN : N ≤ n := le_trans (le_max_right _ _) hn
  have hpow (j : ℕ) : n ≤ 2^j*n := by
    calc n = 1*n := by omega
         _ ≤ 2^j*n := Nat.mul_le_mul_right n Nat.one_le_two_pow
  have grow : Tendsto (fun j : ℕ => 2^j*n) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m] with j hj
    calc m ≤ j := hj
         _ ≤ 2^j := Nat.lt_two_pow_self.le
         _ = 2^j*1 := by simp
         _ ≤ _ := Nat.mul_le_mul_left _ hn₁
  have tail : Tendsto (fun j : ℕ => |b (2^j*n)| / (4:ℝ)^j) atTop (𝓝 0) := by
    have lim := ((hb.comp grow).abs).mul_const ((n:ℝ)^2)
    convert lim using 1
    · funext j
      simp only [Function.comp_apply, abs_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      rw [mul_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul, show (2:ℝ)^2=4 by norm_num]
      rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 4^j * (n:ℝ)^2)]
      field_simp
    · simp
  have step (k : ℕ) (hk : N ≤ k) : 4 * |b k| ≤ |b (2*k)| + ε := by
    have h := hN k hk
    simp only [Real.dist_eq, sub_zero] at h
    have htriangle := abs_sub (b (2*k)) (b (2*k) - 4*b k)
    rw [show b (2*k) - (b (2*k) - 4*b k) = 4*b k by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)] at htriangle
    linarith
  have estimates (j : ℕ) : (4:ℝ)^j * (|b n| - ε/3) ≤ |b (2^j*n)| - ε/3 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := step _ (hnN.trans (hpow j))
      rw [pow_succ, pow_succ, show 2^j * 2 * n = 2*(2^j*n) by ring]
      nlinarith
  have bound : |b n| - ε/3 ≤ (0:ℝ) := by
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds tail
    intro j
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 4^j)).2
    have h := estimates j
    linarith [mul_comm ((4:ℝ)^j) (|b n| - ε/3)]
  rw [Real.dist_eq, sub_zero]
  linarith

end KingDimer

namespace OMA.R_oeis_a401670_R1

open KingDimer

/-- Existence of the free-square entropy. -/
def H1 : Prop := ∃ s : ℝ, Tendsto
  (fun n : ℕ => Real.log (tilingCount false n : ℝ) / (4*(n:ℝ)^2)) atTop (𝓝 s)

/-- Boundary effects vanish after division by area. -/
def H2 : Prop := Tendsto (fun n : ℕ =>
  (Real.log (tilingCount true n : ℝ) - Real.log (tilingCount false n : ℝ)) / (4*(n:ℝ)^2)) atTop (𝓝 0)

/-- Compare one doubled torus with four tori of the original size. -/
def H3 : Prop := Tendsto (fun n : ℕ => Real.log (tilingCount true (2*n) : ℝ) -
  4*Real.log (tilingCount true n : ℝ)) atTop (𝓝 (-3*Real.log 2))

lemma torus_pos (n : ℕ) : 0 < tilingCount true n := by
  let flip (i : Fin (2*n)) : Fin (2*n) :=
    ⟨if i.val % 2 = 0 then i.val+1 else i.val-1, by split <;> omega⟩
  have invFlip (i : Fin (2*n)) : flip (flip i) = i := by
    apply Fin.ext
    simp only [flip]
    split_ifs <;> omega
  have neFlip (i : Fin (2*n)) : flip i ≠ i := by
    intro h
    have h' := congrArg Fin.val h
    simp only [flip] at h'
    split_ifs at h' <;> omega
  have distFlip (i : Fin (2*n)) : Nat.dist (flip i).val i.val ≤ 1 := by
    simp only [flip, Nat.dist]
    split_ifs <;> omega
  let mate : Cell n → Cell n := fun p => (p.1, flip p.2)
  have valid : ∀ p, mate p ≠ p ∧ Near true n (mate p).1 p.1 ∧ Near true n (mate p).2 p.2 := by
    rintro ⟨x,y⟩
    simp [mate, Near, neFlip, distFlip]
  have inv : Function.Involutive mate := by rintro ⟨x,y⟩; simp [mate, invFlip]
  exact Nat.card_pos_iff.2 ⟨⟨⟨mate, inv, valid⟩⟩, inferInstance⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a401670.main := by
  rintro ⟨s, hs⟩ h2 h3
  refine ⟨s, hs, ?_⟩
  let torusLog (n : ℕ) := Real.log (tilingCount true n : ℝ)
  have hbulk : Tendsto (fun n : ℕ => torusLog n / (4*(n:ℝ)^2)) atTop (𝓝 s) := by
    have H := (show Tendsto _ _ _ from h2).add hs
    simp only [zero_add] at H
    apply H.congr'
    filter_upwards with n
    dsimp [torusLog]
    ring
  let b : ℕ → ℝ := fun n => torusLog n - 4*s*(n:ℝ)^2 - Real.log 2
  have ln2 : Tendsto (fun n:ℕ => Real.log 2 / (n:ℝ)^2) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).mul (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
    simpa only [div_mul_div_comm, mul_one, ← sq, zero_pow (by decide : 2 ≠ 0)] using h
  have hb : Tendsto (fun n:ℕ => b n/(n:ℝ)^2) atTop (𝓝 0) := by
    have h := ((hbulk.const_mul 4).sub (tendsto_const_nhds (x := 4*s))).sub ln2
    simp only [sub_self] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    dsimp [b]
    field_simp
  have hd : Tendsto (fun n => b (2*n) - 4*b n) atTop (𝓝 0) := by
    have h := (show Tendsto _ _ _ from h3).add_const (3*Real.log 2)
    rw [show -3*Real.log 2 + 3*Real.log 2 = 0 by ring] at h
    apply h.congr'
    filter_upwards with n
    dsimp [b]
    push_cast
    ring
  have he := (Real.continuous_exp.tendsto (0:ℝ)).comp (dyadic_stability b hb hd)
  convert he using 1
  · funext n
    have hn : 0 < (tilingCount true n:ℝ) := by exact_mod_cast torus_pos n
    simp [b, torusLog, Real.exp_sub, Real.exp_log hn, Real.exp_log (by norm_num : (0:ℝ)<2), div_div, mul_comm]
  · simp

end OMA.R_oeis_a401670_R1
