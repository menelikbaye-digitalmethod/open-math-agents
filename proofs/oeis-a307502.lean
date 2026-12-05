import OMAStatements.S_oeis_a307502
import Mathlib

namespace OMA.P_oeis_a307502

open Filter Finset

/-- the integer form of psi. -/
def psiN (n : ℕ) : ℕ := ∑ d ∈ n.divisors with Squarefree d, n / d

lemma psi_eq (n : ℕ) : OMA.S_oeis_a307502.psi n = (psiN n : ℚ) := by
  unfold OMA.S_oeis_a307502.psi psiN
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hP : (↑n.primeFactorsList : Multiset ℕ).toFinset = n.primeFactors := rfl
  rw [Nat.sum_divisors_filter_squarefree hn.ne', Nat.factors_eq, hP, Finset.prod_one_add, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_powerset] at ht
  have hval : t.val.prod = ∏ p ∈ t, p := Finset.prod_val t
  have hdvd : (∏ p ∈ t, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset _ _ _ ht).trans (Nat.prod_primeFactors_dvd n)
  have hne : ((∏ p ∈ t, p : ℕ) : ℚ) ≠ 0 := by
    rw [Nat.cast_prod]
    refine Finset.prod_ne_zero_iff.2 fun p hp => ?_
    have := Nat.prime_of_mem_primeFactors (ht hp)
    exact_mod_cast this.ne_zero
  rw [hval, Nat.cast_div hdvd hne, Nat.cast_prod, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  simp [one_div]

/-- squarefree indicator as an arithmetic function. -/
def sqf : ArithmeticFunction ℕ := ⟨fun n => if Squarefree n then 1 else 0, by simp⟩

lemma sqf_apply (n : ℕ) : sqf n = if Squarefree n then 1 else 0 := rfl

lemma psiN_eq_mul (n : ℕ) : psiN n = (sqf * ArithmeticFunction.id) n := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => sqf a * ArithmeticFunction.id b),
    psiN, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [sqf_apply, ArithmeticFunction.id_apply]
  split_ifs <;> simp

lemma psiN_sum (m : ℕ) :
    ∑ n ∈ Ioc 0 m, psiN n = ∑ d ∈ Ioc 0 m, sqf d * ∑ q ∈ Ioc 0 (m / d), q := by
  simp_rw [psiN_eq_mul]
  rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  rfl

end OMA.P_oeis_a307502

namespace OMA.P_oeis_a307502

open Filter Finset

lemma one_of_sq_dvd {x y a : ℕ} (hc : Nat.Coprime x y) (ha : Squarefree a)
    (h : x ^ 2 ∣ a * y ^ 2) : x = 1 := by
  have h2 : x ^ 2 ∣ a := (Nat.Coprime.pow 2 2 hc).dvd_of_dvd_mul_right h
  have h3 : x * x ∣ a := by rw [← sq]; exact h2
  exact Nat.isUnit_iff.1 (ha x h3)

lemma uniq {a1 b1 a2 b2 : ℕ} (h1 : Squarefree a1) (h2 : Squarefree a2) (hb1 : 0 < b1)
    (h : a1 * b1 ^ 2 = a2 * b2 ^ 2) : a1 = a2 ∧ b1 = b2 := by
  set g := Nat.gcd b1 b2 with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hb1
  have hc := Nat.coprime_div_gcd_div_gcd hg0
  set x := b1 / g
  set y := b2 / g
  have hx : b1 = x * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left b1 b2)).symm
  have hy : b2 = y * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right b1 b2)).symm
  have h' : a1 * x ^ 2 = a2 * y ^ 2 := by
    rw [hx, hy] at h
    have hg2 : 0 < g ^ 2 := by positivity
    apply Nat.eq_of_mul_eq_mul_right hg2
    calc a1 * x ^ 2 * g ^ 2 = a1 * (x * g) ^ 2 := by ring
      _ = a2 * (y * g) ^ 2 := h
      _ = a2 * y ^ 2 * g ^ 2 := by ring
  have hx1 : x = 1 := one_of_sq_dvd hc h2 ⟨a1, by rw [← h']; ring⟩
  have hy1 : y = 1 := one_of_sq_dvd hc.symm h1 ⟨a2, by rw [h']; ring⟩
  rw [hx1, hy1] at h'
  refine ⟨by simpa using h', ?_⟩
  rw [hx, hy, hx1, hy1]

/-- squarefree indicator, real. -/
noncomputable def sq (d : ℕ) : ℝ := if Squarefree d then 1 else 0

noncomputable def F (d : ℕ) : ℝ := sq d / (d : ℝ) ^ 2

noncomputable def G (m : ℕ) : ℝ := 1 / (m : ℝ) ^ 4

lemma sq_nonneg' (d : ℕ) : 0 ≤ sq d := by unfold sq; split_ifs <;> norm_num

lemma sq_le_one (d : ℕ) : sq d ≤ 1 := by unfold sq; split_ifs <;> norm_num

lemma F_nonneg (d : ℕ) : 0 ≤ F d := div_nonneg (sq_nonneg' d) (by positivity)

lemma F_le (d : ℕ) : F d ≤ 1 / (d : ℝ) ^ 2 :=
  div_le_div_of_nonneg_right (sq_le_one d) (by positivity)

lemma summF : Summable F :=
  Summable.of_nonneg_of_le F_nonneg F_le (Real.summable_one_div_nat_pow.2 (by norm_num))

lemma summG : Summable G := Real.summable_one_div_nat_pow.2 (by norm_num)

lemma G_nonneg (m : ℕ) : 0 ≤ G m := by unfold G; positivity

lemma supp_iff (z : ℕ × ℕ) : F z.1 * G z.2 ≠ 0 ↔ Squarefree z.1 ∧ z.2 ≠ 0 := by
  unfold F G sq
  constructor
  · intro h
    by_cases hs : Squarefree z.1
    · refine ⟨hs, fun h0 => h ?_⟩
      simp [h0]
    · exact absurd (by simp [hs]) h
  · rintro ⟨hs, h0⟩
    have h1 : z.1 ≠ 0 := by rintro h; rw [h] at hs; exact not_squarefree_zero hs
    simp [hs, h0, h1]

lemma key : ∑' n : ℕ, 1 / (n : ℝ) ^ 2 = ∑' z : ℕ × ℕ, F z.1 * G z.2 := by
  refine tsum_eq_tsum_of_ne_zero_bij (fun x => x.1.1 * x.1.2 ^ 2) ?_ ?_ ?_
  · rintro ⟨⟨a1, b1⟩, hx⟩ ⟨⟨a2, b2⟩, hy⟩ hxy
    rw [Function.mem_support, supp_iff] at hx hy
    have := uniq hx.1 hy.1 (Nat.pos_of_ne_zero hx.2) hxy
    exact Subtype.ext (Prod.ext this.1 this.2)
  · intro n hn
    rw [Function.mem_support] at hn
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · simp at hn
      · exact h
    obtain ⟨a, b, _, hb, hab, hs⟩ := Nat.sq_mul_squarefree_of_pos hn0
    refine ⟨⟨(a, b), ?_⟩, ?_⟩
    · rw [Function.mem_support, supp_iff]; exact ⟨hs, hb.ne'⟩
    · simp only; rw [← hab]; ring
  · rintro ⟨⟨d, m⟩, hx⟩
    rw [Function.mem_support, supp_iff] at hx
    have hd : d ≠ 0 := by rintro rfl; exact not_squarefree_zero hx.1
    simp only [F, G, sq, if_pos hx.1]
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hx.2
    push_cast
    field_simp

lemma tsumF : ∑' d : ℕ, F d = 15 / Real.pi ^ 2 := by
  have hF : Summable fun d => ‖F d‖ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (F_nonneg _)] using summF
  have hG : Summable fun m => ‖G m‖ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (G_nonneg _)] using summG
  have h := tsum_mul_tsum_of_summable_norm hF hG
  rw [← key, hasSum_zeta_two.tsum_eq] at h
  have h4 : ∑' m : ℕ, G m = Real.pi ^ 4 / 90 := hasSum_zeta_four.tsum_eq
  rw [h4] at h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp at h ⊢
  nlinarith [h, Real.pi_pos]

/-- the constant `c = Σ_{i ≥ 0} sq(i+1)/(i+1)^2`. -/
noncomputable def c : ℝ := ∑' i : ℕ, F (i + 1)

lemma c_eq : c = 15 / Real.pi ^ 2 := by
  rw [c, ← tsumF, tsum_eq_zero_add' ((summable_nat_add_iff 1).2 summF)]
  simp [F]

end OMA.P_oeis_a307502
namespace OMA.P_oeis_a307502

open Filter Finset

/-- psi as a real function; `s 0 = 0`. -/
noncomputable def s (i : ℕ) : ℝ := ((OMA.S_oeis_a307502.psi i : ℚ) : ℝ)

lemma s_eq (i : ℕ) : s i = (psiN i : ℝ) := by
  rw [s, psi_eq]; simp

lemma s_nonneg (i : ℕ) : 0 ≤ s i := by rw [s_eq]; positivity

lemma s_zero : s 0 = 0 := by rw [s_eq]; simp [psiN]

/-- Prefix sums `S m = Σ_{j ≤ m} psi j`. -/
noncomputable def S (m : ℕ) : ℝ := ∑ j ∈ range (m + 1), s j

lemma S_zero : S 0 = 0 := by simp [S, s_zero]

lemma S_succ (m : ℕ) : S (m + 1) = S m + s (m + 1) := by
  unfold S; rw [sum_range_succ]

lemma S_nonneg (m : ℕ) : 0 ≤ S m := Finset.sum_nonneg fun j _ => s_nonneg j

lemma T_eq (t : ℕ) : ((∑ q ∈ Ioc 0 t, q : ℕ) : ℝ) = (t : ℝ) ^ 2 / 2 + (t : ℝ) / 2 := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), Nat.cast_add, ih]
    push_cast; ring

lemma sq_cast (d : ℕ) : ((sqf d : ℕ) : ℝ) = sq d := by
  rw [sqf_apply, sq]; split_ifs <;> simp

lemma S_eq (m : ℕ) : S m = ∑ i ∈ range m, sq (i + 1) *
    (((m / (i + 1) : ℕ) : ℝ) ^ 2 / 2 + ((m / (i + 1) : ℕ) : ℝ) / 2) := by
  have h1 : S m = ((∑ j ∈ Ioc 0 m, psiN j : ℕ) : ℝ) := by
    rw [S, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), s_zero, zero_add,
      Nat.cast_sum]
    have hI : Ico (0 + 1) (m + 1) = Ioc 0 m := by
      ext j; simp only [mem_Ico, mem_Ioc]; omega
    rw [hI]
    exact Finset.sum_congr rfl fun j _ => s_eq j
  rw [h1, psiN_sum, Nat.cast_sum]
  simp_rw [Nat.cast_mul, T_eq, sq_cast]
  have hI : Ioc 0 m = Ico (0 + 1) (m + 1) := by
    ext j; simp only [mem_Ico, mem_Ioc]; omega
  rw [hI, ← Finset.sum_Ico_add' (fun x => sq x * (((m / x : ℕ) : ℝ) ^ 2 / 2 +
    ((m / x : ℕ) : ℝ) / 2)) 0 m 1, Finset.range_eq_Ico]

lemma t_le (m i : ℕ) : ((m / (i + 1) : ℕ) : ℝ) ≤ (m : ℝ) / ((i : ℝ) + 1) := by
  have := Nat.cast_div_le (α := ℝ) (m := m) (n := i + 1)
  simpa using this

lemma t_gt (m i : ℕ) : (m : ℝ) / ((i : ℝ) + 1) - 1 < ((m / (i + 1) : ℕ) : ℝ) := by
  have h := Nat.lt_floor_add_one ((m : ℝ) / ((i + 1 : ℕ) : ℝ))
  rw [Nat.floor_div_eq_div] at h
  push_cast at h
  linarith

lemma F_succ (i : ℕ) : F (i + 1) = sq (i + 1) / ((i : ℝ) + 1) ^ 2 := by
  simp [F]

lemma summF1 : Summable (fun i : ℕ => F (i + 1)) := (summable_nat_add_iff 1).2 summF

lemma P2_le (m : ℕ) : ∑ i ∈ range m, F (i + 1) ≤ c :=
  summF1.sum_le_tsum _ (fun i _ => F_nonneg _)

lemma tail_part (m n : ℕ) :
    ∑ j ∈ range n, 1 / ((j : ℝ) + m + 1) ^ 2 ≤ 2 / ((m : ℝ) + 1) - 2 / ((m : ℝ) + n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hm : (0 : ℝ) ≤ m := by positivity
    have hn : (0 : ℝ) ≤ n := by positivity
    have key : 1 / ((n : ℝ) + m + 1) ^ 2 ≤ 2 / ((m : ℝ) + n + 1) - 2 / ((m : ℝ) + (n + 1 : ℕ) + 1) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma P2_ge (m : ℕ) : c - 2 / ((m : ℝ) + 1) ≤ ∑ i ∈ range m, F (i + 1) := by
  have h := summF1.sum_add_tsum_nat_add m
  have ht : ∑' j : ℕ, F (j + m + 1) ≤ 2 / ((m : ℝ) + 1) := by
    refine Real.tsum_le_of_sum_range_le (fun j => F_nonneg _) fun n => ?_
    calc ∑ j ∈ range n, F (j + m + 1) ≤ ∑ j ∈ range n, 1 / ((j : ℝ) + m + 1) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have := F_le (j + m + 1)
          push_cast at this
          exact this
      _ ≤ 2 / ((m : ℝ) + 1) - 2 / ((m : ℝ) + n + 1) := tail_part m n
      _ ≤ 2 / ((m : ℝ) + 1) := by
          have : 0 ≤ 2 / ((m : ℝ) + n + 1) := by positivity
          linarith
  have h' : c = ∑ i ∈ range m, F (i + 1) + ∑' j : ℕ, F (j + m + 1) := by
    rw [c, ← h]
  linarith

lemma H_le (m : ℕ) : ∑ i ∈ range m, 1 / ((i : ℝ) + 1) ≤ 1 + Real.log m := by
  have h := harmonic_le_one_add_log m
  have e : ((harmonic m : ℚ) : ℝ) = ∑ i ∈ range m, 1 / ((i : ℝ) + 1) := by
    simp [harmonic]
  rw [← e]; exact h

/-- the error function `B N = N (2 + log N)`. -/
noncomputable def B (N : ℕ) : ℝ := (N : ℝ) * (2 + Real.log N)

lemma B_nonneg (N : ℕ) : 0 ≤ B N := by
  have := Real.log_natCast_nonneg N
  unfold B; positivity

lemma B_mono {a b : ℕ} (h : a ≤ b) : B a ≤ B b := by
  unfold B
  have ha := Real.log_natCast_nonneg a
  have hab : (a : ℝ) ≤ b := by exact_mod_cast h
  have hl : Real.log a ≤ Real.log b := by
    rcases Nat.eq_zero_or_pos a with rfl | ha'
    · simpa using Real.log_natCast_nonneg b
    · exact Real.log_le_log (by exact_mod_cast ha') hab
  exact mul_le_mul hab (by linarith) (by linarith) (by positivity)

lemma S_upper (m : ℕ) : S m ≤ c / 2 * (m : ℝ) ^ 2 + B m := by
  have hm : (0 : ℝ) ≤ m := by positivity
  have h1 : S m ≤ ∑ i ∈ range m, ((m : ℝ) ^ 2 / 2 * F (i + 1) + (m : ℝ) / 2 * (1 / ((i : ℝ) + 1))) := by
    rw [S_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    have ht := t_le m i
    have ht0 : (0 : ℝ) ≤ ((m / (i + 1) : ℕ) : ℝ) := by positivity
    have hs0 := sq_nonneg' (i + 1)
    have hs1 := sq_le_one (i + 1)
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hx : (m : ℝ) / ((i : ℝ) + 1) = (m : ℝ) * (1 / ((i : ℝ) + 1)) := by ring
    have e1 : (m : ℝ) ^ 2 / 2 * F (i + 1) = sq (i + 1) * ((m : ℝ) / ((i : ℝ) + 1)) ^ 2 / 2 := by
      rw [F_succ]; field_simp
    have e2 : (m : ℝ) / 2 * (1 / ((i : ℝ) + 1)) = ((m : ℝ) / ((i : ℝ) + 1)) / 2 := by ring
    rw [e1, e2]
    have h2 : ((m / (i + 1) : ℕ) : ℝ) ^ 2 ≤ ((m : ℝ) / ((i : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ ht0 ht 2
    have h3 := mul_le_mul_of_nonneg_left h2 hs0
    have h4 : sq (i + 1) * ((m / (i + 1) : ℕ) : ℝ) ≤ ((m : ℝ) / ((i : ℝ) + 1)) := by
      calc sq (i + 1) * ((m / (i + 1) : ℕ) : ℝ) ≤ 1 * ((m / (i + 1) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hs1 ht0
        _ ≤ _ := by linarith
    nlinarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  have a2 := mul_le_mul_of_nonneg_left (P2_le m) (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 / 2)
  have a1 := mul_le_mul_of_nonneg_left (H_le m) (by positivity : (0 : ℝ) ≤ (m : ℝ) / 2)
  have hl := Real.log_natCast_nonneg m
  unfold B
  nlinarith

lemma S_lower (m : ℕ) : c / 2 * (m : ℝ) ^ 2 - B m ≤ S m := by
  have hm : (0 : ℝ) ≤ m := by positivity
  have h1 : ∑ i ∈ range m, ((m : ℝ) ^ 2 / 2 * F (i + 1) - (m : ℝ) * (1 / ((i : ℝ) + 1))) ≤ S m := by
    rw [S_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    have ht := t_gt m i
    have ht0 : (0 : ℝ) ≤ ((m / (i + 1) : ℕ) : ℝ) := by positivity
    have hs0 := sq_nonneg' (i + 1)
    have hs1 := sq_le_one (i + 1)
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    set x := (m : ℝ) / ((i : ℝ) + 1) with hxdef
    have hx0 : 0 ≤ x := by positivity
    have e1 : (m : ℝ) ^ 2 / 2 * F (i + 1) = sq (i + 1) * x ^ 2 / 2 := by
      rw [F_succ, hxdef]; field_simp
    have e2 : (m : ℝ) * (1 / ((i : ℝ) + 1)) = x := by rw [hxdef]; ring
    rw [e1, e2]
    set t := ((m / (i + 1) : ℕ) : ℝ)
    have hq : x ^ 2 / 2 - x ≤ t ^ 2 / 2 + t / 2 := by
      rcases le_or_gt 1 x with hx1 | hx1
      · have h3 : (x - 1) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) ht.le 2
        nlinarith
      · nlinarith
    have hq2 := mul_le_mul_of_nonneg_left hq hs0
    have : sq (i + 1) * x ≤ x := by nlinarith
    nlinarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  have a2 := mul_le_mul_of_nonneg_left (P2_ge m) (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 / 2)
  have a1 := mul_le_mul_of_nonneg_left (H_le m) hm
  have hq : (m : ℝ) ^ 2 / 2 * (2 / ((m : ℝ) + 1)) ≤ m := by
    rw [show (m : ℝ) ^ 2 / 2 * (2 / ((m : ℝ) + 1)) = (m : ℝ) ^ 2 / ((m : ℝ) + 1) by ring,
      div_le_iff₀ (by positivity)]
    nlinarith
  unfold B
  nlinarith

end OMA.P_oeis_a307502
namespace OMA.P_oeis_a307502

open Filter Finset

/-- `w t = t^2 - (t-1)^2` for `t ≥ 1`, `w 0 = 0`. -/
noncomputable def w (t : ℕ) : ℝ := if t = 0 then 0 else 2 * (t : ℝ) - 1

lemma w_nonneg (t : ℕ) : 0 ≤ w t := by
  unfold w
  split_ifs with h
  · exact le_refl _
  · have ht : (1 : ℝ) ≤ t := by
      have : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr h
      exact_mod_cast this
    linarith

lemma w_succ (t : ℕ) : w (t + 1) = 2 * ((t : ℝ) + 1) - 1 := by
  unfold w; simp

lemma sum_w (M : ℕ) : ∑ t ∈ range (M + 1), w t = (M : ℝ) ^ 2 := by
  induction M with
  | zero => simp [w]
  | succ M ih =>
    rw [sum_range_succ, ih, w_succ]
    push_cast; ring

lemma inner_ite (g : ℕ → ℝ) (N i : ℕ) (hi : i ≤ N) :
    ∑ j ∈ range (N - i + 1), g j = ∑ j ∈ range (N + 1), if i + j ≤ N then g j else 0 := by
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_range, mem_filter]
  omega

lemma swap (f g : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (N + 1), f i * ∑ j ∈ range (N - i + 1), g j =
      ∑ j ∈ range (N + 1), g j * ∑ i ∈ range (N - j + 1), f i := by
  have hL : ∑ i ∈ range (N + 1), f i * ∑ j ∈ range (N - i + 1), g j =
      ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), f i * (if i + j ≤ N then g j else 0) := by
    refine sum_congr rfl (fun i hi => ?_)
    rw [inner_ite g N i (by rw [mem_range] at hi; omega), mul_sum]
  have hR : ∑ j ∈ range (N + 1), g j * ∑ i ∈ range (N - j + 1), f i =
      ∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1), g j * (if j + i ≤ N then f i else 0) := by
    refine sum_congr rfl (fun j hj => ?_)
    rw [inner_ite f N j (by rw [mem_range] at hj; omega), mul_sum]
  rw [hL, hR, sum_comm]
  refine sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => ?_))
  by_cases h : i + j ≤ N
  · rw [if_pos h, if_pos (by omega)]
    ring
  · rw [if_neg h, if_neg (by omega)]
    ring

lemma a_cast (k : ℕ) :
    ((OMA.S_oeis_a307502.a (k + 1) : ℚ) : ℝ) = ∑ i ∈ range (k + 1), s i * s (k + 1 - i) := by
  unfold OMA.S_oeis_a307502.a
  rw [show k + 1 - 1 = k by omega]
  push_cast
  have hI : Ico (0 + 1) (k + 1) = Icc 1 k := by
    ext j
    simp only [mem_Ico, mem_Icc]
    omega
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), s_zero, zero_mul, zero_add, hI]
  rfl

/-- the convolution `DD`. -/
noncomputable def DD (N : ℕ) : ℝ := ∑ i ∈ range (N + 1), s i * S (N - i)

lemma psum_eq (n : ℕ) :
    ((∑ k ∈ Icc 1 n, OMA.S_oeis_a307502.a k : ℚ) : ℝ) = DD n := by
  induction n with
  | zero =>
    simp [DD, s_zero]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), Rat.cast_add, ih, a_cast, DD, DD,
      sum_range_succ _ (n + 1), show n + 1 - (n + 1) = 0 by omega, S_zero, mul_zero, add_zero,
      ← sum_add_distrib]
    refine sum_congr rfl (fun i hi => ?_)
    rw [mem_range] at hi
    rw [show n + 1 - i = (n - i) + 1 by omega, S_succ]
    ring

/-- the weighted sum `E`. -/
noncomputable def E (N : ℕ) : ℝ := ∑ i ∈ range (N + 1), s i * ((N - i : ℕ) : ℝ) ^ 2

/-- the weighted sum `Q`. -/
noncomputable def Q (N : ℕ) : ℝ := ∑ t ∈ range (N + 1), w t * ((N - t : ℕ) : ℝ) ^ 2

lemma E_eq (N : ℕ) : E N = ∑ t ∈ range (N + 1), w t * S (N - t) := by
  unfold E
  simp_rw [← sum_w]
  rw [swap s w N]
  rfl

lemma Q_poly (X : ℝ) (M : ℕ) :
    ∑ t ∈ range (M + 1), w t * (X - t) ^ 2 =
      X ^ 2 * (M : ℝ) ^ 2 - 2 * X * ((M : ℝ) * ((M : ℝ) + 1) * (4 * (M : ℝ) - 1) / 6)
      + (M : ℝ) ^ 2 * ((M : ℝ) + 1) ^ 2 / 2 - (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) / 6 := by
  induction M with
  | zero => simp [w]
  | succ M ih =>
    rw [sum_range_succ, ih, w_succ]
    push_cast
    ring

lemma Q_eq (N : ℕ) :
    Q N = (N : ℝ) ^ 4 / 6 - (N : ℝ) ^ 3 / 3 + (N : ℝ) ^ 2 / 3 - (N : ℝ) / 6 := by
  have h : Q N = ∑ t ∈ range (N + 1), w t * ((N : ℝ) - t) ^ 2 := by
    refine sum_congr rfl (fun t ht => ?_)
    rw [mem_range] at ht
    rw [Nat.cast_sub (by omega)]
  rw [h, Q_poly]
  ring

lemma cast_sub_le (N i : ℕ) : ((N - i : ℕ) : ℝ) ≤ (N : ℝ) := by
  exact_mod_cast Nat.sub_le N i

lemma S_upper' (N i : ℕ) : S (N - i) ≤ c / 2 * ((N - i : ℕ) : ℝ) ^ 2 + B N := by
  have h := S_upper (N - i)
  have h2 := B_mono (Nat.sub_le N i)
  linarith

lemma S_lower' (N i : ℕ) : c / 2 * ((N - i : ℕ) : ℝ) ^ 2 - B N ≤ S (N - i) := by
  have h := S_lower (N - i)
  have h2 := B_mono (Nat.sub_le N i)
  linarith

lemma DD_upper (N : ℕ) : DD N ≤ c / 2 * E N + B N * S N := by
  unfold DD E
  rw [S, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (S_upper' N i) (s_nonneg i)
  linarith

lemma DD_lower (N : ℕ) : c / 2 * E N - B N * S N ≤ DD N := by
  unfold DD E
  rw [S, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (S_lower' N i) (s_nonneg i)
  linarith

lemma E_upper (N : ℕ) : E N ≤ c / 2 * Q N + B N * (N : ℝ) ^ 2 := by
  have hw : ∑ t ∈ range (N + 1), w t * B N = B N * (N : ℝ) ^ 2 := by
    rw [← Finset.sum_mul, sum_w]; ring
  rw [E_eq, Q, ← hw, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  have h := mul_le_mul_of_nonneg_left (S_upper' N t) (w_nonneg t)
  linarith

lemma E_lower (N : ℕ) : c / 2 * Q N - B N * (N : ℝ) ^ 2 ≤ E N := by
  have hw : ∑ t ∈ range (N + 1), w t * B N = B N * (N : ℝ) ^ 2 := by
    rw [← Finset.sum_mul, sum_w]; ring
  rw [E_eq, Q, ← hw, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro t _
  have h := mul_le_mul_of_nonneg_left (S_lower' N t) (w_nonneg t)
  linarith

lemma c_pos : 0 < c := by
  rw [c_eq]; have := Real.pi_pos; positivity

lemma B_le (N : ℕ) : B N ≤ 3 * (N : ℝ) ^ 2 := by
  unfold B
  have hl := Real.log_le_self (Nat.cast_nonneg (α := ℝ) N)
  have hN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp
    · have : (1 : ℝ) ≤ N := by exact_mod_cast h
      nlinarith
  have h0 : (0 : ℝ) ≤ N := by positivity
  nlinarith

lemma DD_close (N : ℕ) :
    |DD N - (c / 2) ^ 2 * Q N| ≤ (c + 3) * ((N : ℝ) ^ 2 * B N) := by
  have hc : 0 ≤ c / 2 := by have := c_pos; positivity
  have hB := B_nonneg N
  have hS := S_upper N
  have hS0 := S_nonneg N
  have hu := DD_upper N
  have hl := DD_lower N
  have heu := mul_le_mul_of_nonneg_left (E_upper N) hc
  have hel := mul_le_mul_of_nonneg_left (E_lower N) hc
  have hBl := B_le N
  have hb := mul_le_mul_of_nonneg_left hS hB
  have hb0 := mul_nonneg hB hS0
  have hb2 := mul_le_mul_of_nonneg_left hBl hB
  rw [abs_sub_le_iff]
  constructor <;> nlinarith

lemma Q_close (N : ℕ) (hN : 1 ≤ (N : ℝ)) :
    |Q N - (N : ℝ) ^ 4 / 6| ≤ (N : ℝ) ^ 2 * B N := by
  have hQ : Q N - (N : ℝ) ^ 4 / 6 = - (N : ℝ) ^ 3 / 3 + (N : ℝ) ^ 2 / 3 - (N : ℝ) / 6 := by
    rw [Q_eq]; ring
  have hB : 2 * (N : ℝ) ≤ B N := by
    unfold B; have := Real.log_natCast_nonneg N; nlinarith
  have h2 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := pow_le_pow_right₀ hN (by norm_num)
  have h1 : (N : ℝ) ≤ (N : ℝ) ^ 3 := by
    calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (N : ℝ) ^ 3 := pow_le_pow_right₀ hN (by norm_num)
  have h3 : 2 * (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 2 * B N := by
    have := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2)
    nlinarith
  have h0 : (0 : ℝ) ≤ N := by positivity
  rw [hQ, abs_le]
  constructor <;> nlinarith

lemma main_bound (n : ℕ) (hn : 1 ≤ n) :
    |((∑ k ∈ Icc 1 n, OMA.S_oeis_a307502.a k : ℚ) : ℝ) - c ^ 2 / 24 * (n : ℝ) ^ 4|
      ≤ (c + 3 + (c / 2) ^ 2) * ((n : ℝ) ^ 2 * B n) := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [psum_eq]
  have h1 := DD_close n
  have h2 := Q_close n hN
  have hc2 : 0 ≤ (c / 2) ^ 2 := by positivity
  have h2' : |(c / 2) ^ 2 * Q n - c ^ 2 / 24 * (n : ℝ) ^ 4| ≤ (c / 2) ^ 2 * ((n : ℝ) ^ 2 * B n) := by
    rw [show (c / 2) ^ 2 * Q n - c ^ 2 / 24 * (n : ℝ) ^ 4 = (c / 2) ^ 2 * (Q n - (n : ℝ) ^ 4 / 6) by ring,
      abs_mul, abs_of_nonneg hc2]
    exact mul_le_mul_of_nonneg_left h2 hc2
  have t1 := abs_sub_le (DD n) ((c / 2) ^ 2 * Q n) (c ^ 2 / 24 * (n : ℝ) ^ 4)
  have e : (c + 3 + (c / 2) ^ 2) * ((n : ℝ) ^ 2 * B n)
      = (c + 3) * ((n : ℝ) ^ 2 * B n) + (c / 2) ^ 2 * ((n : ℝ) ^ 2 * B n) := by ring
  rw [e]
  linarith

lemma littleO_B : (fun n : ℕ => (n : ℝ) ^ 2 * B n) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 4) := by
  have h1 : (fun x : ℝ => 2 + Real.log x) =o[atTop] (fun x : ℝ => x) :=
    (Asymptotics.isLittleO_const_id_atTop (2 : ℝ)).add Real.isLittleO_log_id_atTop
  have h2 : (fun n : ℕ => 2 + Real.log n) =o[atTop] (fun n : ℕ => (n : ℝ)) :=
    h1.comp_tendsto tendsto_natCast_atTop_atTop
  have h3 := (Asymptotics.isBigO_refl (fun n : ℕ => (n : ℝ) ^ 3) atTop).mul_isLittleO h2
  refine (h3.congr_left fun n => ?_).congr_right fun n => ?_
  · unfold B; ring
  · ring

lemma isEquivalent_of_bound (u : ℕ → ℝ) (b C : ℝ) (hb : b ≠ 0)
    (h : ∀ n : ℕ, 1 ≤ n → |u n - b * (n : ℝ) ^ 4| ≤ C * ((n : ℝ) ^ 2 * B n)) :
    Asymptotics.IsEquivalent atTop u (fun n : ℕ => b * (n : ℝ) ^ 4) := by
  have h1 : (u - fun n : ℕ => b * (n : ℝ) ^ 4) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2 * B n) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0 : ℝ) ≤ (n : ℝ) ^ 2 * B n := by have := B_nonneg n; positivity
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg hp]
    exact h n hn
  have h4 : (fun n : ℕ => (n : ℝ) ^ 4) =O[atTop] (fun n : ℕ => b * (n : ℝ) ^ 4) :=
    Asymptotics.isBigO_self_const_mul hb _ _
  exact h1.trans_isLittleO (littleO_B.trans_isBigO h4)

end OMA.P_oeis_a307502

theorem OMA.solution : type_of% @OMA.S_oeis_a307502.main := by
  have h := OMA.P_oeis_a307502.isEquivalent_of_bound _ (OMA.P_oeis_a307502.c ^ 2 / 24) _
    (by have := OMA.P_oeis_a307502.c_pos; positivity) OMA.P_oeis_a307502.main_bound
  refine h.congr_right ?_
  filter_upwards with n
  rw [OMA.P_oeis_a307502.c_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring
