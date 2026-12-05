import OMAStatements.S_oeis_a260952

/-! A proof of the late-coefficient asymptotic for OEIS A260952. -/

section

namespace OMA.S_oeis_a260952

open Finset Filter

def indecomp : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1).factorial - ∑ i : Fin (n + 1),
      indecomp i.val * (n + 1 - i.val).factorial
termination_by n => n

theorem indecomp_le_factorial (n : ℕ) : indecomp n ≤ n.factorial := by
  cases n <;> rw [indecomp]
  · decide
  · exact Nat.sub_le _ _

theorem prod_factorial_bound (a b : ℕ) :
    (a + 2).factorial * (b + 2).factorial ≤ 2 * (a + b + 2).factorial := by
  induction a with
  | zero => simp [Nat.factorial]
  | succ a ih =>
    rw [show a + 1 + b + 2 = (a + b + 2) + 1 by omega, Nat.factorial_succ (a+b+2),
      Nat.factorial_succ (a+2)]
    calc
      _ = (a+3) * ((a+2).factorial * (b+2).factorial) := by ring
      _ ≤ (a+b+3) * (2*(a+b+2).factorial) :=
        Nat.mul_le_mul (by omega) ih
      _ = _ := by ring

theorem indecomp_gap (m : ℕ) :
    (m+3).factorial ≤ indecomp (m+3) + 4 * (m+2).factorial := by
  let f := fun i => indecomp i * (m+3-i).factorial
  have hmid : ∑ i ∈ range m, f (i+2) ≤ m * (2*(m+1).factorial) := by
    calc
      _ ≤ ∑ _i ∈ range m, 2*(m+1).factorial := by
        apply sum_le_sum
        intro i hi
        have h := mem_range.mp hi
        have hk : m + 3 - (i+2) = (m-i-1)+2 := by omega
        have hj : i + (m-i-1) + 2 = m+1 := by omega
        dsimp [f]
        rw [hk, ← hj]
        exact (Nat.mul_le_mul_right _ (indecomp_le_factorial _)).trans
          (prod_factorial_bound i (m-i-1))
      _ = _ := by simp
  have hsum : ∑ i ∈ range (m+3), f i ≤ 4*(m+2).factorial := by
    rw [sum_range_succ, sum_range_succ' (n := m+1), sum_range_succ' (n := m)]
    have h0 : f 0 = 0 := by simp [f, indecomp]
    have h1 : f 1 ≤ (m+2).factorial := by
      dsimp [f]
      simpa using Nat.mul_le_mul_right (m+2).factorial (indecomp_le_factorial 1)
    have hlast : f (m+2) ≤ (m+2).factorial := by simpa [f] using indecomp_le_factorial (m+2)
    have hm : m * (2*(m+1).factorial) ≤ 2*(m+2).factorial := by
      rw [Nat.factorial_succ (m+1)]
      nlinarith
    change (∑ i ∈ range m, f (i+2)) + f 1 + f 0 + f (m+2) ≤ _
    omega
  have hx : indecomp (m+3) = (m+3).factorial - ∑ i ∈ range (m+3), f i := by
    rw [indecomp, ← Fin.sum_univ_eq_sum_range f]
  omega

theorem indecomp_ratio : Tendsto (fun n => (indecomp n : ℝ) / (n.factorial : ℝ))
    atTop (nhds 1) := by
  have lo : Tendsto (fun n : ℕ => (1:ℝ) - 4 / n) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (4:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 3] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
    have hg : (((m+3).factorial : ℕ) : ℝ) ≤ (indecomp (m+3) : ℝ) + 4 * (m+2).factorial := by
      exact_mod_cast indecomp_gap m
    have hf : (((m+3).factorial : ℕ) : ℝ) = ((m:ℝ)+3) * (m+2).factorial := by
      rw [Nat.factorial_succ (m+2)]
      push_cast
      ring
    have hpos : 0 < (((m+3).factorial : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hpos, hf]
    push_cast
    field_simp
    nlinarith
  · exact Eventually.of_forall fun n => (div_le_one (by positivity)).mpr (by exact_mod_cast indecomp_le_factorial n)

end OMA.S_oeis_a260952

end

section

open Finset

namespace OMA.S_oeis_a260952

theorem indecomp_product_bound (a b : ℕ) :
    (a+1).factorial * (b+1).factorial ≤ (a+b+1).factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a+1+b+1 = (a+b+1)+1 by omega, Nat.factorial_succ (a+b+1),
      Nat.factorial_succ (a+1), mul_assoc]
    exact Nat.mul_le_mul (by omega) ih

theorem indecomp_convolution (n : ℕ) :
    ∑ j ∈ range (n+2), indecomp j * (n+1-j).factorial = (n+1).factorial := by
  let f := fun j => indecomp j * (n+1-j).factorial
  have sub (i : ℕ) (hi : i < n) : f (i+1) ≤ n.factorial := by
    change indecomp (i+1) * (n+1-(i+1)).factorial ≤ n.factorial
    rw [show n+1-(i+1) = (n-1-i)+1 by omega]
    have h := (Nat.mul_le_mul_right ((n-1-i)+1).factorial (indecomp_le_factorial (i+1))).trans
      (indecomp_product_bound i (n-1-i))
    rwa [show i+(n-1-i)+1 = n by omega] at h
  have bound : ∑ j ∈ range (n+1), f j ≤ (n+1).factorial := by
    rw [sum_range_succ', show f 0 = 0 by simp [f, indecomp], add_zero]
    calc
      _ ≤ ∑ _j ∈ range n, n.factorial := sum_le_sum fun i hi => sub i (mem_range.mp hi)
      _ ≤ _ := by simp [Nat.factorial_succ, Nat.succ_mul]
  rw [sum_range_succ]
  change (∑ j ∈ range (n+1), f j) + indecomp (n+1) * _ = _
  rw [Nat.sub_self, Nat.factorial_zero, mul_one, indecomp]
  rw [← Fin.sum_univ_eq_sum_range f] at bound ⊢
  exact Nat.add_sub_of_le bound

theorem factorial_inverse :
    (PowerSeries.mk fun k => (k.factorial : ℚ))⁻¹ =
      1 - (PowerSeries.mk fun k => (indecomp k : ℚ)) := by
  let G := PowerSeries.mk fun k => (k.factorial : ℚ)
  let D := PowerSeries.mk fun k => (indecomp k : ℚ)
  have hu : PowerSeries.constantCoeff G ≠ 0 := by simp [G, PowerSeries.constantCoeff_mk]
  have hf : (1-D)*G = 1 := by
    rw [sub_mul, one_mul]
    ext n
    rw [map_sub, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_one]
    simp only [D,G,PowerSeries.coeff_mk]
    cases n with
    | zero => simp [indecomp]
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, sub_eq_zero]
      exact_mod_cast (indecomp_convolution n).symm
  change G⁻¹ = 1-D
  calc
    G⁻¹ = 1 * G⁻¹ := (one_mul _).symm
    _ = ((1-D)*G) * G⁻¹ := congrArg (fun x => x * G⁻¹) hf.symm
    _ = 1-D := by rw [mul_assoc, PowerSeries.mul_inv_cancel G hu, mul_one]

theorem normalized_A109253 (n : ℕ) :
    (A109253 n : ℝ) / ((n.factorial : ℝ)*2^n) =
      1 - ∑ j ∈ range (n+1), (indecomp j : ℝ) / (2^j*(n.descFactorial j : ℝ)) := by
  have hex : A109253 n = 2^n*(n.factorial:ℚ) -
      ∑ j ∈ range (n+1), (indecomp j:ℚ) * (2^(n-j) * (n-j).factorial) := by
    rw [A109253, factorial_inverse, mul_sub, mul_one, map_sub, mul_comm _ (PowerSeries.mk fun k => (indecomp k : ℚ)),
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [PowerSeries.coeff_mk]
  rw [hex]
  push_cast
  rw [sub_div, Finset.sum_div]
  congr 1
  · rw [mul_comm]; exact div_self (by positivity)
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    have he : ((n-j).factorial:ℝ) * (n.descFactorial j : ℝ) = n.factorial := by
      exact_mod_cast Nat.factorial_mul_descFactorial hj'
    have hp : (2:ℝ)^n = 2^(n-j)*2^j := by rw [← pow_add, Nat.sub_add_cancel hj']
    have hdesc : (n.descFactorial j : ℝ) ≠ 0 := by
      intro h
      rw [h, mul_zero] at he
      have hf : (0:ℝ) < n.factorial := by positivity
      linarith
    rw [hp, ← he]
    field_simp

end OMA.S_oeis_a260952

end

section

open Filter Topology

namespace A260952Falling

noncomputable def kernel : ℕ → ℕ → ℝ
  | 0, _ => 1
  | j + 1, n => kernel j n / ((n : ℝ) - (j + 1 : ℝ))

noncomputable def row : ℕ → ℕ → ℕ → ℝ
  | 0, j, n => kernel j n
  | _ + 1, 0, _ => 0
  | k + 1, j + 1, n => (j + 1 : ℝ) * row k (j + 1) n + row k j n

lemma kernel_limit (j : ℕ) :
    Tendsto (kernel j) atTop (𝓝 ((0:ℕ).stirlingSecond j : ℝ)) := by
  induction j with
  | zero => simpa [kernel] using (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ)))
  | succ j ih =>
    have ht : Tendsto (fun n : ℕ => (n : ℝ) - (j+1 : ℝ)) atTop atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop
        (-(j+1 : ℝ)) (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [kernel] using ih.div_atTop ht

lemma row_limit (k j : ℕ) :
    Tendsto (row k j) atTop (𝓝 (k.stirlingSecond j : ℝ)) := by
  induction k generalizing j with
  | zero => exact kernel_limit j
  | succ k ih =>
    cases j with
    | zero =>
      simpa [row] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))
    | succ j =>
      simpa [row, Nat.stirlingSecond_succ_succ] using
        ((ih (j+1)).const_mul (j+1:ℝ)).add (ih j)

lemma row_step (k j : ℕ) : ∀ᶠ n : ℕ in atTop,
    (n : ℝ) * row k j n = n * (k.stirlingSecond j : ℝ) + row (k+1) j n := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => simp [row, kernel]
    | succ j =>
      filter_upwards [eventually_gt_atTop (j+1)] with n hn
      have h : (n : ℝ) - (j+1 : ℝ) ≠ 0 := by
        have : (j : ℝ) + 1 < n := by exact_mod_cast hn
        linarith
      simp only [row, kernel, Nat.stirlingSecond_zero_succ, Nat.cast_zero, mul_zero, zero_add]
      field_simp
      ring
  | succ k ih =>
    cases j with
    | zero => simp [row]
    | succ j =>
      filter_upwards [ih (j+1), ih j] with n hn₁ hn₂
      simp only [row, Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul,
        Nat.cast_one] at hn₁ hn₂ ⊢
      linear_combination (j+1 : ℝ)*hn₁ + hn₂

lemma exact_remainder (K j : ℕ) : ∀ᶠ n : ℕ in atTop,
    (n : ℝ)^K * (kernel j n - ∑ k ∈ Finset.range K, (k.stirlingSecond j : ℝ) / (n : ℝ)^k)
      = row K j n := by
  induction K with
  | zero => simp [row]
  | succ K ih =>
    filter_upwards [ih, row_step K j, eventually_gt_atTop (0 : ℕ)] with n heq hstep hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Finset.sum_range_succ, pow_succ]
    calc
      _ = n * ((n : ℝ)^K * (kernel j n - ∑ k ∈ Finset.range K,
          (k.stirlingSecond j : ℝ) / (n : ℝ)^k)) - n * (K.stirlingSecond j : ℝ) := by
        field_simp
        ring
      _ = _ := by rw [heq]; linarith

lemma kernel_desc (j : ℕ) : ∀ᶠ n : ℕ in atTop,
    kernel j n = (n : ℝ) / (n.descFactorial (j+1) : ℝ) := by
  induction j with
  | zero =>
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp [kernel, hn.ne']
  | succ j ih =>
    filter_upwards [ih, eventually_ge_atTop (j+1)] with n heq hn
    rw [kernel, heq, Nat.descFactorial_succ n (j+1), Nat.cast_mul, Nat.cast_sub hn,
      Nat.cast_add_one, div_div]
    rw [mul_comm (n.descFactorial (j+1) : ℝ)]

theorem falling_expansion (j K : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)^(K+1) * (1 / (n.descFactorial (j+1) : ℝ) -
      ∑ k ∈ Finset.range (K+1), (k.stirlingSecond j : ℝ) / (n : ℝ)^(k+1))) atTop (𝓝 0) := by
  have ht := (row_limit (K+1) j).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  apply ht.congr'
  filter_upwards [exact_remainder (K+1) j, kernel_desc j, eventually_gt_atTop (0:ℕ)]
    with n heq hk hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change row (K+1) j n / (n:ℝ) = _
  rw [← heq, hk]
  have hs : ∑ k ∈ Finset.range (K+1), (k.stirlingSecond j : ℝ) / (n : ℝ)^(k+1) =
      (∑ k ∈ Finset.range (K+1), (k.stirlingSecond j : ℝ) / (n : ℝ)^k) * (n : ℝ)⁻¹ := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_succ]
    ring
  rw [hs]
  field_simp

end A260952Falling

end

section

open Filter Finset Topology

namespace A260952Tail

lemma bound_falling (n j K : ℕ) (hn : 2*K ≤ n) (hj : K ≤ j) (hjn : j ≤ n) :
    n ^ K * j.factorial ≤ 2 ^ K * j^K * n.descFactorial j := by
  have hp : n ^ K ≤ 2 ^ K * n.descFactorial K := by
    calc
      _ ≤ (2*(n+1-K))^K := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := by rw [Nat.mul_pow]; gcongr; exact Nat.pow_sub_le_descFactorial n K
  have hc : n.choose K ≤ n.choose j * j.choose K := by
    rw [Nat.choose_mul hj]
    exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))
  have hd : n.descFactorial K ≤ j^K * n.choose j := by
    calc
      _ = K.factorial * n.choose K := Nat.descFactorial_eq_factorial_mul_choose _ _
      _ ≤ K.factorial * (n.choose j * j.choose K) := Nat.mul_le_mul_left _ hc
      _ = j.descFactorial K * n.choose j := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow _ _)
  rw [Nat.descFactorial_eq_factorial_mul_choose n j]
  calc
    _ ≤ (2^K * (j^K * n.choose j)) * j.factorial :=
      Nat.mul_le_mul_right _ (hp.trans (Nat.mul_le_mul_left _ hd))
    _ = _ := by ring

theorem tail_limit (d : ℕ → ℕ) (hd : ∀ j, d j ≤ j.factorial) (K : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)^K *
      ∑ j ∈ Ico (K+1) (n+1), (d j : ℝ)/(2^j * (n.descFactorial j : ℝ)))
      atTop (𝓝 0) := by
  let B := fun j : ℕ => (j : ℝ)^(K+1) * (1/2 : ℝ)^j
  have hB : Summable B := summable_pow_mul_geometric_of_norm_lt_one _ (by norm_num)
  have hlim : Tendsto (fun n : ℕ => ((2:ℝ)^(K+1)*(∑' j : ℕ, B j))/n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall (fun _ => by positivity)
  filter_upwards [eventually_ge_atTop (2*(K+1))] with n hn
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (le_div_iff₀ hnpos).mpr
  rw [mul_right_comm, ← pow_succ, mul_sum]
  calc
    _ ≤ ∑ j ∈ Ico (K+1) (n+1), (2:ℝ)^(K+1) * B j := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hl,hu⟩ := mem_Ico.mp hj
      have hpos : 0 < (n.descFactorial j : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (fun h => by have := Nat.descFactorial_eq_zero_iff_lt.mp h; omega)
      have hb : (n : ℝ)^(K+1) * (d j : ℝ) ≤ (2:ℝ)^(K+1) * (j:ℝ)^(K+1) *
          (n.descFactorial j : ℝ) := by
        exact_mod_cast (Nat.mul_le_mul_left (n^(K+1)) (hd j)).trans
          (bound_falling n j (K+1) hn hl (by omega))
      dsimp [B]
      rw [one_div, inv_pow]
      apply (le_of_mul_le_mul_right (a := (2:ℝ)^j * (n.descFactorial j : ℝ)) ?_ (by positivity))
      field_simp
      linarith
    _ ≤ _ := by
      rw [← mul_sum]
      gcongr
      exact hB.sum_le_tsum _ fun _ _ => by dsimp [B]; positivity

end A260952Tail

end

section

open Filter Finset Topology

namespace A260952Expansion

noncomputable def trunc (c : ℕ → ℝ) (K n : ℕ) : ℝ := ∑ k ∈ range K, c k /(2*(n:ℝ))^k

def recovers (b c : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, Tendsto (fun n : ℕ => (n:ℝ)^k * (b n - trunc c (k+1) n)) atTop (𝓝 0)

theorem recovers_of_bound (b c : ℕ → ℝ) (h : ∀ K : ℕ, Asymptotics.IsBigO atTop
    (fun n : ℕ => b n - trunc c K n) (fun n : ℕ => 1/(n:ℝ)^K)) : recovers b c := by
  intro k
  obtain ⟨C, hC⟩ := (h (k+1)).isBigOWith
  apply squeeze_zero_norm' _ (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [hC.bound, eventually_gt_atTop 0] with n hn hp
  have hnp : (0:ℝ) < n := by exact_mod_cast hp
  simp only [norm_mul, Real.norm_eq_abs, abs_pow, abs_of_pos hnp, abs_div, abs_one] at hn ⊢
  calc
    _ ≤ (n:ℝ)^k * (C * (1/(n:ℝ)^(k+1))) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

theorem unique (b c d : ℕ → ℝ) (hc : recovers b c) (hd : recovers b d) : c = d := by
  funext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hz := (hd k).sub (hc k)
    have ht : Tendsto (fun _ : ℕ => (c k - d k)/2^k) atTop (𝓝 (0-0:ℝ)) := by
      apply hz.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hnpos : (0:ℝ) < n := by exact_mod_cast hn
      have heq : trunc c k n = trunc d k n := by
        apply sum_congr rfl
        intro j hj
        rw [ih j (mem_range.mp hj)]
      have htr (e : ℕ → ℝ) : trunc e (k+1) n = trunc e k n + e k/(2*(n:ℝ))^k :=
        sum_range_succ _ _
      simp only [htr, heq, mul_pow]
      field_simp
      ring
    have h0 : (c k - d k)/2^k = 0 := by
      simpa using tendsto_nhds_unique tendsto_const_nhds ht
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right (by positivity))

end A260952Expansion

end

section

open Finset Filter Topology

namespace A260952Expansion

noncomputable def block (d : ℕ → ℕ) (j n : ℕ) : ℝ := (d j : ℝ)/(2^j*(n.descFactorial j : ℝ))

noncomputable def scalar (d : ℕ → ℕ) (j : ℕ) : ℝ := (d (j+1) : ℝ)/2^(j+1)

noncomputable def coeff (d : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => -((2:ℝ)^(k+1) * ∑ j ∈ range (k+1), scalar d j * k.stirlingSecond j)

noncomputable def poly (d : ℕ → ℕ) (j K n : ℕ) : ℝ :=
  scalar d j * ∑ k ∈ range K, (k.stirlingSecond j : ℝ)/(n:ℝ)^(k+1)

lemma trunc_coeff (d : ℕ → ℕ) (K n : ℕ) (hn : 0 < n) :
    trunc (coeff d) (K+1) n = 1 - ∑ j ∈ range K, poly d j K n := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  rw [trunc, sum_range_succ']
  simp only [coeff, pow_zero, div_one]
  have hblock (k : ℕ) (hk : k ∈ range K) :
      -((2:ℝ)^(k+1) * ∑ j ∈ range (k+1), scalar d j * k.stirlingSecond j) /
        (2*(n:ℝ))^(k+1) =
      -(∑ j ∈ range K, scalar d j * ((k.stirlingSecond j : ℝ)/(n:ℝ)^(k+1))) := by
    have he : ∑ j ∈ range (k+1), scalar d j * k.stirlingSecond j =
        ∑ j ∈ range K, scalar d j * k.stirlingSecond j := by
      apply sum_subset (range_mono (mem_range.mp hk))
      intro j _ hj
      simp only [mem_range, not_lt] at hj
      simp [Nat.stirlingSecond_eq_zero_of_lt (show k < j by omega)]
    rw [he, mul_pow]
    simp_rw [← mul_div_assoc, ← sum_div]
    field_simp
  rw [sum_congr rfl hblock, sum_neg_distrib, sum_comm]
  simp only [poly, mul_sum]
  ring

theorem recover_coeff (d : ℕ → ℕ) (hd : ∀ j, d j ≤ j.factorial) (h0 : d 0 = 0)
    (b : ℕ → ℝ) (hb : ∀ n, b n = 1 - ∑ j ∈ range (n+1), block d j n)
    (hfall : ∀ j K : ℕ, Tendsto (fun n : ℕ => (n : ℝ)^(K+1) *
      (1 / (n.descFactorial (j+1) : ℝ) - ∑ k ∈ range (K+1),
      (k.stirlingSecond j : ℝ) / (n:ℝ)^(k+1))) atTop (𝓝 0)) :
    recovers b (coeff d) := by
  intro K
  have hfinite : Tendsto (fun n : ℕ =>
      ∑ j ∈ range K, (n:ℝ)^K * (block d (j+1) n - poly d j K n)) atTop (𝓝 0) := by
    cases K with
    | zero => simp
    | succ K =>
      have hs (j : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)^(K+1) *
          (block d (j+1) n - poly d j (K+1) n)) atTop (𝓝 0) := by
        have h := (hfall j K).const_mul (scalar d j)
        rw [mul_zero] at h
        apply h.congr
        intro n
        simp only [block, poly, scalar, div_eq_mul_inv, mul_inv_rev]
        ring
      simpa using tendsto_finsetSum (range (K+1)) (fun j _ => hs j)
  have ht := (A260952Tail.tail_limit d hd K).add hfinite
  apply (show Tendsto (fun n : ℕ => -( (n:ℝ)^K *
      ∑ j ∈ Ico (K+1) (n+1), block d j n +
      ∑ j ∈ range K, (n:ℝ)^K * (block d (j+1) n - poly d j K n))) atTop (𝓝 0) by
    simpa [block] using ht.neg).congr'
  filter_upwards [eventually_ge_atTop (K+1)] with n hn
  rw [hb, trunc_coeff _ _ _ (by omega), ← sum_range_add_sum_Ico (f := fun j => block d j n)
    (show K+1 ≤ n+1 by omega), sum_range_succ']
  simp only [block, h0, Nat.cast_zero, zero_div, add_zero, ← mul_sum, sum_sub_distrib]
  ring

end A260952Expansion

end

section

open Filter Topology

namespace A260952Transfer

noncomputable def weight (n j : ℕ) : ℝ :=
  (2 : ℝ) ^ (n - j) * n.stirlingSecond j

noncomputable def transform (d : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), weight n j * d (j + 1)

noncomputable def fac (j : ℕ) : ℝ := j.factorial

lemma weight_nonneg (n j : ℕ) : 0 ≤ weight n j := by
  unfold weight
  positivity

lemma stirling_le (n j : ℕ) : n.stirlingSecond j ≤ (j + 1) ^ n := by
  induction n generalizing j with
  | zero => cases j <;> simp
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.stirlingSecond_succ_succ, pow_succ]
      have h := (ih j).trans (Nat.pow_le_pow_left (show j+1 ≤ j+1+1 by omega) n)
      nlinarith [Nat.mul_le_mul_left (j+1) (ih (j+1))]

lemma fac_le_transform (n : ℕ) : fac (n+1) ≤ transform fac n := by
  unfold transform
  have h := Finset.single_le_sum
    (s := Finset.range (n+1)) (f := fun j => weight n j * fac (j+1))
    (fun j _ => mul_nonneg (weight_nonneg n j) (Nat.cast_nonneg _))
    (Finset.mem_range_succ_iff.mpr (le_refl n))
  simpa [weight, Nat.stirlingSecond_self] using h

lemma fac_pos (n : ℕ) : 0 < fac n := by
  unfold fac
  exact_mod_cast Nat.factorial_pos n

lemma transform_fac_pos (n : ℕ) : 0 < transform fac n :=
  (fac_pos _).trans_le (fac_le_transform n)

lemma column_limit (j : ℕ) :
    Tendsto (fun n => weight n j / transform fac n) atTop (𝓝 0) := by
  have h := FloorSemiring.tendsto_pow_div_factorial_atTop (2 * ((j : ℝ)+1))
  refine squeeze_zero (fun n => div_nonneg (weight_nonneg n j) (transform_fac_pos n).le)
    (fun n => ?_) h
  apply div_le_div₀ (by positivity)
  · unfold weight
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
      (by exact_mod_cast stirling_le n j) (by positivity) (by positivity)
  · exact_mod_cast Nat.factorial_pos n
  · calc
      (n.factorial : ℝ) ≤ fac (n+1) := by
        unfold fac
        exact_mod_cast Nat.factorial_le (Nat.le_succ n)
      _ ≤ transform fac n := fac_le_transform n

lemma normalized_sum (d : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), weight n j / transform fac n * d (j+1) =
      transform d n / transform fac n := by
  unfold transform
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem transfer (d : ℕ → ℝ)
    (hd : Tendsto (fun j => d j / fac j) atTop (𝓝 1)) :
    Tendsto (fun n => transform d n / transform fac n) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop] at hd ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hd (ε/2) (half_pos hε)
  have hhead : Tendsto
      (fun n => ∑ j ∈ Finset.range N, weight n j / transform fac n * |d (j+1) - fac (j+1)|)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range N)
      (fun j _ => (column_limit j).mul_const |d (j+1) - fac (j+1)|)
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hhead) (ε/2) (half_pos hε)
  refine ⟨max N M, fun n hn => ?_⟩
  have hnm : M ≤ n := (le_max_right ..).trans hn
  have hnn : N ≤ n+1 := by omega
  have head := hM n hnm
  rw [Real.dist_eq, sub_zero] at head
  have hweight (j : ℕ) : 0 ≤ weight n j / transform fac n :=
    div_nonneg (weight_nonneg n j) (transform_fac_pos n).le
  have htail (j : ℕ) (hj : N ≤ j) :
      |d (j+1) - fac (j+1)| ≤ ε/2 * fac (j+1) := by
    have q := hN (j+1) (by omega)
    rw [Real.dist_eq, div_sub_one (fac_pos _).ne', abs_div, abs_of_pos (fac_pos _),
      div_lt_iff₀ (fac_pos _)] at q
    exact q.le
  rw [Real.dist_eq]
  have heq : transform d n / transform fac n - 1 =
      ∑ j ∈ Finset.range (n+1), (weight n j / transform fac n) * (d (j+1) - fac (j+1)) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, normalized_sum, normalized_sum, div_self (transform_fac_pos n).ne']
  rw [heq]
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), weight n j / transform fac n * |d (j+1) - fac (j+1)| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans_eq
      apply Finset.sum_congr rfl
      intro j hj
      rw [abs_mul, abs_of_nonneg (hweight j)]
    _ = _ + _ := (Finset.sum_range_add_sum_Ico _ hnn).symm
    _ ≤ (∑ j ∈ Finset.range N, weight n j / transform fac n * |d (j+1) - fac (j+1)|)
        + ε/2 * (∑ j ∈ Finset.range (n+1), weight n j / transform fac n * fac (j+1)) := by
      apply add_le_add_right
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ j ∈ Finset.Ico N (n+1), ε/2 * (weight n j / transform fac n * fac (j+1)) := by
          apply Finset.sum_le_sum
          intro j hj
          simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left
            (htail j (Finset.mem_Ico.mp hj).1) (hweight j)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
          (fun j _ _ => mul_nonneg (half_pos hε).le (mul_nonneg (hweight j) (fac_pos _).le))
    _ < ε := by
      rw [normalized_sum, div_self (transform_fac_pos n).ne', mul_one]
      linarith [le_abs_self (∑ j ∈ Finset.range N,
        weight n j / transform fac n * |d (j+1) - fac (j+1)|)]

end A260952Transfer

end

section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace OMA.Moments

lemma increasingGap (f : ℝ → ℝ) (N : ℕ) (h : MonotoneOn f (Icc 0 N)) :
    0 ≤ (∫ x in (0:ℝ)..N, f x) - ∑ j ∈ Finset.range N, f j ∧
    (∫ x in (0:ℝ)..N, f x) - ∑ j ∈ Finset.range N, f j ≤ f N - f 0 := by
  have h₁ := MonotoneOn.sum_le_integral_Ico (a := 0) (b := N) (Nat.zero_le _) (by simpa using h)
  have h₂ := MonotoneOn.integral_le_sum_Ico (a := 0) (b := N) (Nat.zero_le _) (by simpa using h)
  simp only [Nat.cast_zero, Nat.Ico_zero_eq_range] at h₁ h₂
  have h₃ := Finset.sum_range_succ' (fun j : ℕ => f j) N
  rw [Finset.sum_range_succ] at h₃
  simp only [Nat.cast_zero] at h₃
  constructor <;> linarith

lemma unimodalGap (f : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t) (hc : Continuous f)
    (hf : ∀ x, 0 ≤ x → 0 ≤ f x) (hm : MonotoneOn f (Icc 0 t))
    (ha : AntitoneOn f (Ici t)) (N : ℕ) :
    |(∑ j ∈ Finset.range N, f j) - ∫ x in (0:ℝ)..N, f x| ≤ f t := by
  let g := fun x : ℝ => f (min x t)
  let h := fun x : ℝ => f t - f (max x t)
  have hfg (x : ℝ) : f x = g x - h x := by
    rcases le_total x t with hx | hx <;> simp [g, h, hx]
  have hgm : MonotoneOn g (Icc 0 N) := by
    intro a ha b hb hab
    exact hm ⟨le_min ha.1 ht, min_le_right ..⟩ ⟨le_min hb.1 ht, min_le_right ..⟩ (min_le_min_right _ hab)
  have hhm : MonotoneOn h (Icc 0 N) := by
    intro a _ b _ hab
    exact sub_le_sub_left (ha (show t ≤ max a t from le_max_right ..)
      (show t ≤ max b t from le_max_right ..) (max_le_max_right _ hab)) _
  have hg := increasingGap g N hgm
  have hh := increasingGap h N hhm
  have bg : g N - g 0 ≤ f t := by
    have h1 := hm (a := min (N:ℝ) t) (b := t) ⟨le_min (by positivity) ht, min_le_right ..⟩ ⟨ht, le_rfl⟩ (min_le_right ..)
    have h2 := hf (min 0 t) (le_min le_rfl ht)
    dsimp [g]
    linarith
  have bh : h N - h 0 ≤ f t := by
    have h1 := hf (max (N:ℝ) t) (ht.trans (le_max_right ..))
    simp [h, max_eq_right ht, h1]
  have hgcont : Continuous g := hc.comp (continuous_id.min continuous_const)
  have hhcont : Continuous h := continuous_const.sub (hc.comp (continuous_id.max continuous_const))
  conv_lhs => arg 1; rw [show f = fun x => g x - h x from funext hfg]
  rw [Finset.sum_sub_distrib, intervalIntegral.integral_sub (hgcont.intervalIntegrable ..) (hhcont.intervalIntegrable ..)]
  rw [abs_le]
  constructor <;> linarith [hg.1, hg.2, hh.1, hh.2]

noncomputable def weight (r : ℝ) (n : ℕ) (x : ℝ) : ℝ := x ^ n * Real.exp (-r * x)

lemma derivWeight (r : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (weight r (n+1))
      (x^n * Real.exp (-r*x) * ((n+1:ℕ) - r*x)) x := by
  have hd : HasDerivAt (fun y : ℝ => -r*y) (-r) x := by
    simpa using (hasDerivAt_id x).const_mul (-r)
  have h' := (hasDerivAt_pow (n+1) x).mul hd.exp
  apply h'.congr_deriv
  simp [pow_succ]
  ring

lemma momentGap (r : ℝ) (hr : 0 < r) (n : ℕ) :
    |(∑' j : ℕ, weight r (n+1) j) - ((n+1).factorial : ℝ) / r^(n+2)| ≤
      weight r (n+1) ((n+1:ℕ)/r) := by
  let t : ℝ := (n+1:ℕ)/r
  let f := weight r (n+1)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hc : Continuous f := by
    change Continuous (fun x : ℝ => x ^ (n+1) * Real.exp (-r*x))
    fun_prop
  have hd (x : ℝ) : DifferentiableAt ℝ f x := (derivWeight r n x).differentiableAt
  have hm : MonotoneOn f (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hc.continuousOn (fun x _ => (hd x).differentiableWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(derivWeight r n x).deriv]
    have h1 := (lt_div_iff₀ hr).mp hx.2
    have h2 := hx.1
    exact mul_nonneg (mul_nonneg (pow_nonneg h2.le _) (Real.exp_pos _).le) (by linarith)
  have ha : AntitoneOn f (Ici t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hc.continuousOn (fun x _ => (hd x).differentiableWithinAt)
    intro x hx
    rw [interior_Ici] at hx
    rw [(derivWeight r n x).deriv]
    have h1 := (div_lt_iff₀ hr).mp hx
    have h2 := ht.trans (le_of_lt hx)
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_nonneg h2 _) (Real.exp_pos _).le) (by linarith)
  have hg (N : ℕ) := unimodalGap f t ht hc (fun x hx => mul_nonneg (pow_nonneg hx _) (Real.exp_pos _).le) hm ha N
  have he : ∫ x in Ioi (0:ℝ), f x = ((n+1).factorial:ℝ) / r^(n+2) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ((n+1:ℕ):ℝ) + 1) (by positivity) hr
    simp_rw [add_sub_cancel_right, Real.rpow_natCast] at h
    rw [Real.Gamma_nat_eq_factorial,
      show ((n+1:ℕ):ℝ)+1 = ((n+2:ℕ):ℝ) by push_cast; ring,
      Real.rpow_natCast] at h
    simpa [weight, f, neg_mul, one_div, div_eq_mul_inv, mul_comm] using h
  have hi : IntegrableOn f (Ioi 0) := by
    by_contra h
    have h0 := MeasureTheory.integral_undef h
    rw [he] at h0
    exact (ne_of_gt (by positivity)) h0
  have hl := (Real.summable_pow_mul_exp_neg_nat_mul (n+1) hr).hasSum.tendsto_sum_nat
  have hl' := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_natCast_atTop_atTop
  rw [he] at hl'
  exact le_of_tendsto (hl.sub hl').abs (Eventually.of_forall hg)

lemma momentRelativeBound (r : ℝ) (hr : 0 < r) (k : ℕ) (hk : 0 < k) :
    |(∑' j : ℕ, weight r k j) / (k.factorial / r^(k+1)) - 1| ≤
      r / Real.sqrt (2 * Real.pi * k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let k := n+1
  have hgap : |(∑' j : ℕ, weight r k j) - (k.factorial:ℝ)/r^(k+1)| ≤
      weight r k ((k:ℝ)/r) := momentGap r hr n
  have hpeak : weight r k ((k:ℝ)/r) = ((k:ℝ)/Real.exp 1)^k/r^k := by
    rw [weight, show -r*((k:ℝ)/r) = - (k:ℝ) by field_simp]
    have hexp : Real.exp (k:ℝ) = Real.exp 1 ^ k := by simpa using Real.exp_nat_mul 1 k
    rw [Real.exp_neg, hexp]
    simp only [div_pow]
    ring
  have hf : 0 < (k.factorial:ℝ) := by positivity
  have hp : 0 < r^(k+1) := by positivity
  have hs : 0 < Real.sqrt (2 * Real.pi * k) := by positivity
  have he := Stirling.le_factorial_stirling k
  change |(∑' j : ℕ, weight r k j) / (k.factorial / r^(k+1)) - 1| ≤ _
  have hrat (a : ℝ) : |a / (k.factorial/r^(k+1)) - 1| =
      |a - (k.factorial:ℝ)/r^(k+1)| / ((k.factorial:ℝ)/r^(k+1)) := by
    calc
      _ = |(a - (k.factorial:ℝ)/r^(k+1)) / ((k.factorial:ℝ)/r^(k+1))| := by
        congr 1
        field_simp
      _ = _ := by rw [abs_div, abs_of_pos (div_pos hf hp)]
  rw [hrat]
  apply (div_le_div_of_nonneg_right hgap (div_pos hf hp).le).trans
  rw [hpeak, pow_succ r k]
  have hh (b : ℝ) : (b/r^k) / ((k.factorial:ℝ)/(r^k*r)) =
      r*b/k.factorial := by field_simp <;> ring
  rw [hh, div_le_div_iff₀ hf hs]
  nlinarith only [mul_le_mul_of_nonneg_left he hr.le]

theorem momentLimit (r : ℝ) (hr : 0 < r) :
    Tendsto (fun k : ℕ => (∑' j : ℕ, weight r k j) / (k.factorial / r^(k+1)))
      atTop (𝓝 1) := by
  have ht : Tendsto (fun k : ℕ => 2 * Real.pi * (k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have htop := Real.tendsto_sqrt_atTop.comp ht
  have hz : Tendsto (fun k : ℕ => r / Real.sqrt (2 * Real.pi * k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  rw [← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm' _ hz
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  exact momentRelativeBound r hr k hk

end OMA.Moments

end

section

open Finset

namespace A260952Moments

lemma extend_falling (m j : ℕ) :
    m * m.descFactorial j = j * m.descFactorial j + m.descFactorial (j+1) := by
  by_cases h : j ≤ m
  · rw [Nat.descFactorial_succ, ← Nat.add_mul, Nat.add_sub_of_le h]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : m < j),
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : m < j+1)]
    simp

lemma expand_power (m n : ℕ) :
    ∑ j ∈ range (n+1), n.stirlingSecond j * m.descFactorial j = m^n := by
  induction n with
  | zero => simp [Nat.descFactorial]
  | succ n ih =>
    rw [pow_succ', ← ih, mul_sum, sum_range_succ']
    simp only [Nat.stirlingSecond_succ_zero, zero_mul, add_zero,
      Nat.stirlingSecond_succ_succ]
    simp_rw [show ∀ j, ((j+1)*n.stirlingSecond (j+1) + n.stirlingSecond j) *
      m.descFactorial (j+1) = ((j+1)*n.stirlingSecond (j+1))*m.descFactorial (j+1) +
        n.stirlingSecond j*m.descFactorial (j+1) from fun _ => add_mul _ _ _]
    rw [sum_add_distrib]
    simp_rw [show ∀ j, m * (n.stirlingSecond j * m.descFactorial j) =
      (j * n.stirlingSecond j) * m.descFactorial j +
        n.stirlingSecond j * m.descFactorial (j+1) from fun j => by
        rw [mul_left_comm, extend_falling, mul_add]; ring]
    rw [sum_add_distrib]
    congr 1
    let f := fun j => (j * n.stirlingSecond j) * m.descFactorial j
    change ∑ j ∈ range (n+1), f (j+1) = ∑ j ∈ range (n+1), f j
    have h0 : f 0 = 0 := by simp [f]
    have hlast : f (n+1) = 0 := by simp [f, Nat.stirlingSecond_eq_zero_of_lt]
    have hs := sum_range_succ' f (n+1)
    rwa [sum_range_succ, hlast, h0, add_zero, add_zero, eq_comm] at hs

lemma binomial_moment (j : ℕ) :
    HasSum (fun m : ℕ => ((m+1).choose (j+1) : ℝ) * (1/3 : ℝ)^m)
      ((9/4 : ℝ) / 2^j) := by
  have hzero : ∑ m ∈ range j, ((m+1).choose (j+1) : ℝ) * (1/3 : ℝ)^m = 0 := by
    apply sum_eq_zero
    intro m hm
    simp [Nat.choose_eq_zero_of_lt (show m+1 < j+1 by have := mem_range.mp hm; omega)]
  apply (hasSum_nat_add_iff' j).mp
  rw [hzero, sub_zero]
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (j+1)
    (r := (1/3 : ℝ)) (by norm_num)).mul_right ((1/3 : ℝ)^j)
  convert h using 1 <;> try rfl
  · ext m
    simp [Nat.add_assoc, pow_add, mul_assoc]
  · rw [pow_succ]
    norm_num
    field_simp
    ring_nf
    rw [← mul_pow]
    norm_num

lemma weighted_falling (j : ℕ) :
    HasSum (fun m : ℕ => (m+1 : ℝ) * (m.descFactorial j : ℝ) * (1/3 : ℝ)^m)
      (((j+1).factorial : ℝ) * ((9/4 : ℝ) / 2^j)) := by
  apply HasSum.congr_fun ((binomial_moment j).mul_left ((j+1).factorial : ℝ))
  intro m
  symm
  rw [← mul_assoc]
  congr 1
  exact_mod_cast ((Nat.succ_descFactorial_succ m j).symm.trans
    (Nat.descFactorial_eq_factorial_mul_choose (m+1) (j+1))).symm

lemma power_moment (n : ℕ) :
    HasSum (fun m : ℕ => (m+1 : ℝ) * (m : ℝ)^n * (1/3 : ℝ)^m)
      (∑ j ∈ range (n+1), (n.stirlingSecond j : ℝ) *
        (((j+1).factorial : ℝ) * ((9/4 : ℝ) / 2^j))) := by
  have h := hasSum_sum (s := range (n+1)) (fun j _ =>
    (weighted_falling j).mul_left (n.stirlingSecond j : ℝ))
  apply HasSum.congr_fun h
  intro m
  symm
  have hp : (m : ℝ)^n = ∑ j ∈ range (n+1),
      (n.stirlingSecond j : ℝ) * (m.descFactorial j : ℝ) := by
    exact_mod_cast (expand_power m n).symm
  rw [hp, mul_sum, sum_mul]
  apply sum_congr rfl
  intros
  ring

end A260952Moments

end

section

open Filter Finset Topology

namespace OMA.S_oeis_a260952

open A260952Transfer

theorem factorial_transform_limit :
    Tendsto (fun n : ℕ => transform fac n /
      (((n+1).factorial : ℝ) * 2^(n+2) / (9 * Real.log 3 ^ (n+2)))) atTop (𝓝 1) := by
  let r : ℝ := Real.log 3
  have hr : 0 < r := Real.log_pos (by norm_num)
  let M (n : ℕ) := ∑' m : ℕ, OMA.Moments.weight r n m
  let C (n : ℕ) : ℝ := (n.factorial : ℝ) / r^(n+1)
  have hc (n : ℕ) : 0 < C n := by dsimp [C]; positivity
  have hR : Tendsto (fun n => M n / C n) atTop (𝓝 1) := OMA.Moments.momentLimit r hr
  have hgeom (m : ℕ) : Real.exp (-r*(m:ℝ)) = (1/3 : ℝ)^m := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 3)]
    norm_num
  have hsum (n : ℕ) : M (n+1) + M n =
      ∑ j ∈ range (n+1), (n.stirlingSecond j : ℝ) *
        (((j+1).factorial : ℝ) * ((9/4 : ℝ) / 2^j)) := by
    have hs (k : ℕ) : HasSum (fun m : ℕ => OMA.Moments.weight r k m) (M k) :=
      (Real.summable_pow_mul_exp_neg_nat_mul k hr).hasSum
    apply ((hs (n+1)).add (hs n)).unique
    convert A260952Moments.power_moment n using 1
    ext m
    simp only [OMA.Moments.weight, hgeom, pow_succ]
    ring
  have hT (n : ℕ) : transform fac n = ((2:ℝ)^n * (4/9)) * (M (n+1) + M n) := by
    rw [hsum, transform, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hi := mem_range.mp hj
    have hp : (2:ℝ) ^ n = 2^(n-j) * 2^j := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    unfold weight fac
    rw [hp]
    field_simp
  have hratio (n : ℕ) : C n / C (n+1) = r / ((n:ℝ)+1) := by
    dsimp [C]
    rw [Nat.factorial_succ]
    push_cast
    rw [pow_succ r (n+1)]
    field_simp [hr.ne', Nat.factorial_ne_zero]
  have hrzero : Tendsto (fun n : ℕ => r / ((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_const_div_atTop_nhds_zero_nat r).comp (tendsto_add_atTop_nat 1)
  have hshift : Tendsto (fun n => M (n+1) / C (n+1)) atTop (𝓝 1) :=
    hR.comp (tendsto_add_atTop_nat 1)
  have hboth : Tendsto (fun n : ℕ => M (n+1) / C (n+1) + (M n / C n) * (r / ((n:ℝ)+1)))
      atTop (𝓝 1) := by simpa using hshift.add (hR.mul hrzero)
  apply hboth.congr
  intro n
  rw [hT, ← hratio]
  have hne : C n ≠ 0 := (hc n).ne'
  have hne' : C (n+1) ≠ 0 := (hc _).ne'
  have hden : (((n+1).factorial : ℝ) * 2^(n+2) / (9 * Real.log 3 ^ (n+2))) =
      ((2:ℝ)^n * (4/9)) * C (n+1) := by
    dsimp [C, r]
    rw [pow_add (2:ℝ) n 2]
    ring
  rw [hden]
  field_simp

end OMA.S_oeis_a260952

end

section

namespace OMA.S_oeis_a260952

open A260952Transfer A260952Expansion Filter Topology Finset

theorem coeff_transform (d : ℕ → ℕ) (n : ℕ) :
    A260952Expansion.coeff d (n+1) = -transform (fun j => (d j : ℝ)) n := by
  rw [A260952Expansion.coeff, transform, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hi : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have hp : (2:ℝ)^(n+1) = 2^(n-j) * 2^(j+1) := by
    rw [← pow_add, show n-j+(j+1) = n+1 by omega]
  rw [hp]
  unfold A260952Expansion.scalar weight
  field_simp

theorem coeff_limit : Filter.Tendsto (fun k : ℕ => A260952Expansion.coeff indecomp k /
      (-((k.factorial : ℝ) * 2^(k+1)) / (9 * Real.log 3 ^ (k+1)))) Filter.atTop (nhds 1) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := (transfer (fun j => (indecomp j : ℝ)) indecomp_ratio).mul factorial_transform_limit
  simp only [one_mul] at h
  apply h.congr
  intro n
  rw [coeff_transform]
  have hp : transform fac n ≠ 0 := (transform_fac_pos n).ne'
  simp [neg_div, div_neg, hp, div_mul_div_cancel₀]

end OMA.S_oeis_a260952

end

section

open OMA.S_oeis_a260952 A260952Expansion

theorem OMA.solution : type_of% @OMA.S_oeis_a260952.main := by
  intro c hc
  let b := fun n : ℕ => (A109253 n : ℝ) / ((n.factorial : ℝ) * 2^n)
  have h₁ : recovers b c := recovers_of_bound b c hc
  have h₂ : recovers b (coeff indecomp) :=
    recover_coeff indecomp indecomp_le_factorial (by rw [indecomp]) b
      normalized_A109253 A260952Falling.falling_expansion
  rw [unique b c (coeff indecomp) h₁ h₂]
  exact Asymptotics.isEquivalent_of_tendsto_one coeff_limit

end
