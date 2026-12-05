import OMAReductions.R_Erdos270_erdos_270_variants_monotone_R1
import Mathlib

/-!
# Factorial gaps for the monotone Erdős 270 series

Bound the tail by keeping its first length fixed. When the normalized positive
tail is smaller than one infinitely often, no rational denominator is possible.
In the remaining case integer partial sums give explicit exclusion tests.
-/

namespace E270

theorem jump_gap {n m K : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (h : m + n ≤ K) :
    (n + m).factorial * (n + 1).factorial < (K - 1) * (n + K).factorial := by
  have hbase : (2 : ℕ).ascFactorial n = (n + 1).factorial := by
    simpa [Nat.add_comm] using Nat.factorial_mul_ascFactorial 1 n
  calc
    (n + m).factorial * (n + 1).factorial
        ≤ (n + m).factorial * (n + m + 1).ascFactorial n := by
          rw [← hbase]
          exact Nat.mul_le_mul_left _ (Nat.ascFactorial_le _ (by omega))
    _ = (n + m + n).factorial := Nat.factorial_mul_ascFactorial _ _
    _ ≤ (n + K).factorial := Nat.factorial_le (by omega)
    _ < (K - 1) * (n + K).factorial := by
      simpa using (Nat.mul_lt_mul_of_pos_right (show 1 < K - 1 by omega)
        (Nat.factorial_pos (n + K)))

private theorem prod_Icc_factorial (n m : ℕ) :
    (∏ i ∈ Finset.Icc (n + 1) (n + m), (i : ℝ)) * (n.factorial : ℝ) =
      ((n + m).factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show n + (m + 1) = n + m + 1 by omega,
        Finset.prod_Icc_succ_top (a := n + 1) (b := n + m) (by omega),
        mul_right_comm, ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]

theorem term_eq (n m : ℕ) :
    (∏ i ∈ Finset.Icc (n + 1) (n + m), (i : ℝ))⁻¹ =
      (n.factorial : ℝ) / ((n + m).factorial : ℝ) := by
  have hfac : ((n + m).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + m))
  have hprod : (∏ i ∈ Finset.Icc (n + 1) (n + m), (i : ℝ)) ≠ 0 := by
    intro hz
    apply hfac
    rw [← prod_Icc_factorial, hz, zero_mul]
  apply (eq_div_iff hfac).2
  rw [← prod_Icc_factorial, ← mul_assoc, inv_mul_cancel₀ hprod, one_mul]

theorem series_eq (f : ℕ → ℕ) :
    Erdos270.series f =
      ∑' j : ℕ, ((j + 1).factorial : ℝ) / (((j + 1) + f (j + 1)).factorial : ℝ) := by
  unfold Erdos270.series
  exact tsum_congr fun j => term_eq (j + 1) (f (j + 1))

theorem factorial_dvd_of_monotone {f : ℕ → ℕ} (hf : Monotone f)
    {j n : ℕ} (hj : j ≤ n) :
    (j + f j).factorial ∣ (n + f n).factorial :=
  Nat.factorial_dvd_factorial (Nat.add_le_add hj (hf hj))

end E270

open scoped BigOperators

namespace E270

theorem scaled_prefix (f : ℕ → ℕ) (hf : Monotone f) (n : ℕ) :
    ((n + f n).factorial : ℝ) *
      (∑ i ∈ Finset.range n, ((i + 1).factorial : ℝ) /
        ((i + 1 + f (i + 1)).factorial : ℝ)) =
    ((∑ i ∈ Finset.range n, (i + 1).factorial *
      ((n + f n).factorial / (i + 1 + f (i + 1)).factorial)) : ℕ) := by
  rw [Finset.mul_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
  have hdvd := Nat.factorial_dvd_factorial (Nat.add_le_add hin (hf hin))
  have hquot : (((n + f n).factorial / (i + 1 + f (i + 1)).factorial : ℕ) : ℝ) =
      ((n + f n).factorial : ℝ) / ((i + 1 + f (i + 1)).factorial : ℝ) := by
    apply (eq_div_iff (by positivity)).mpr
    exact_mod_cast Nat.div_mul_cancel hdvd
  rw [Nat.cast_mul, hquot]
  ring

theorem rational_denom {x : ℝ} (hx : 0 ≤ x) (hr : ¬ Irrational x) :
    ∃ a b : ℕ, 0 < b ∧ x = (a : ℝ) / b := by
  obtain ⟨q, rfl⟩ := Classical.not_not.mp hr
  have hq : 0 ≤ q := by exact_mod_cast hx
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  refine ⟨q.num.toNat, q.den, q.den_pos, ?_⟩
  rw [Rat.cast_def]
  exact congrArg (fun a : ℤ => (a : ℝ) / q.den) (Int.toNat_of_nonneg hnum).symm

theorem cleared_strip {a b D P n : ℕ} (hb : 0 < b) (hD : 0 < D) :
    ((a : ℝ) / b ≤ (P : ℝ) / D ∨ (P : ℝ) / D + 1 / (n + 2 : ℝ) < (a : ℝ) / b) ↔
    (a * D ≤ P * b ∨ P * b * (n + 2) + b * D < a * D * (n + 2)) := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hn' : 0 < (n + 2 : ℝ) := by positivity
  have hadd : (P : ℝ) / D + 1 / (n + 2 : ℝ) =
      ((P : ℝ) * (n + 2) + D) / (D * (n + 2)) := by
    field_simp
  rw [hadd, div_le_div_iff₀ hb' hD', div_lt_div_iff₀ (mul_pos hD' hn') hb']
  rw [show ((P : ℝ) * (n + 2) + D) * b = P * b * (n + 2) + b * D by ring,
    ← mul_assoc]
  exact_mod_cast (Iff.rfl :
    (a * D ≤ P * b ∨ P * b * (n + 2) + b * D < a * D * (n + 2)) ↔
    (a * D ≤ P * b ∨ P * b * (n + 2) + b * D < a * D * (n + 2)))

end E270

namespace E270

theorem grid_gap {a b D P : ℕ} {x s : ℝ} (hb : 0 < b) (hD : 0 < D)
    (hd : b ∣ D) (hx : x = (a : ℝ) / b) (hP : (D : ℝ) * s = P) (hs : s < x) :
    1 ≤ (D : ℝ) * (x - s) := by
  obtain ⟨k, hk⟩ := hd
  have hb' : (b : ℝ) ≠ 0 := by positivity
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hscale : (D : ℝ) * x = ((k * a : ℕ) : ℝ) := by
    rw [hk, hx]
    push_cast
    field_simp
  have hlt := mul_lt_mul_of_pos_left hs hD'
  rw [hP, hscale] at hlt
  have hnat : P < k * a := by exact_mod_cast hlt
  have hgap : (P : ℝ) + 1 ≤ ((k * a : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hnat
  rw [mul_sub, hscale, hP]
  linarith

theorem small_gap {D F B : ℕ} {t : ℝ} (hB : 0 < B) (h : D * F < B)
    (ht : t ≤ (F : ℝ) / B) : (D : ℝ) * t < 1 := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have h' : (D : ℝ) * F < B := by exact_mod_cast h
  calc
    (D : ℝ) * t ≤ D * (F / (B : ℝ)) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = (D : ℝ) * F / B := (mul_div_assoc _ _ _).symm
    _ < 1 := (div_lt_iff₀ hB').mpr (by simpa using h')

end E270

open Filter Topology

namespace E270

theorem escapes_iff {x r : ℝ} {P : ℕ → ℝ}
    (hp : Tendsto P atTop (𝓝 x))
    (hlo : ∀ᶠ n in atTop, P n < x)
    (hhi : ∀ᶠ n in atTop, x ≤ P n + 1 / (n + 2 : ℝ)) :
    x ≠ r ↔ ∀ N : ℕ, ∃ n ≥ N, r ≤ P n ∨ P n + 1 / (n + 2 : ℝ) < r := by
  constructor
  · intro h N
    have hEscape : ∀ᶠ n in atTop, r ≤ P n ∨ P n + 1 / (n + 2 : ℝ) < r := by
      rcases lt_or_gt_of_ne h with hxr | hrx
      · have hWidth : Tendsto (fun n : ℕ => 1 / (n + 2 : ℝ)) atTop (𝓝 0) := by
          simpa using (tendsto_add_atTop_iff_nat 2).2
            (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hUpper : Tendsto (fun n : ℕ => P n + 1 / (n + 2 : ℝ)) atTop (𝓝 x) := by
          simpa only [add_zero] using hp.add hWidth
        exact (hUpper.eventually (gt_mem_nhds hxr)).mono fun _ hn => Or.inr hn
      · exact (hp.eventually (lt_mem_nhds hrx)).mono fun _ hn => Or.inl hn.le
    obtain ⟨n, hn, he⟩ := ((eventually_ge_atTop N).and hEscape).exists
    exact ⟨n, hn, he⟩
  · intro h hx
    subst r
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlo.and hhi)
    obtain ⟨n, hn, he⟩ := h N
    rcases he with hLeft | hRight
    · exact (not_le_of_gt (hN n hn).1) hLeft
    · exact (not_lt_of_ge (hN n hn).2) hRight

theorem tail_bound_simple {n K : ℕ} (hK : 2 ≤ K) :
    ((n + 1).factorial : ℝ) / (((K - 1 : ℕ) : ℝ) * ((n + K).factorial : ℝ)) ≤
      1 / (n + 2 : ℝ) := by
  have hFactorial : ((n + 2).factorial : ℝ) ≤ ((n + K).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.add_le_add_left hK n)
  have hKReal : (1 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ K - 1 by omega)
  have hProduct : ((n + K).factorial : ℝ) ≤
      ((K - 1 : ℕ) : ℝ) * ((n + K).factorial : ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hKReal (by positivity :
      (0 : ℝ) ≤ ((n + K).factorial : ℝ))
  have hDenom : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) * ((n + K).factorial : ℝ) :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < ((n + 2).factorial : ℝ))
      (hFactorial.trans hProduct)
  apply (div_le_div_iff₀ hDenom (by positivity)).2
  have hF : ((n + 2).factorial : ℝ) = (n + 2 : ℝ) * ((n + 1).factorial : ℝ) := by
    rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  simpa only [one_mul, mul_comm ((n + 1).factorial : ℝ) (n + 2 : ℝ), ← hF]
    using hFactorial.trans hProduct

end E270

namespace E270

open Filter

theorem frequent_jump_of_triangular (f : ℕ → ℕ)
    (h : ∃ᶠ n in atTop, n * (n - 1) ≤ 2 * f n) :
    ∃ᶠ n in atTop, f n + n ≤ f (n + 1) := by
  rw [frequently_atTop] at h ⊢
  by_contra! hno
  obtain ⟨M, hM⟩ := hno
  let N := M + 1
  have hinv (k : ℕ) :
      2 * f (N + k) + 2 * k ≤ (N + k) * (N + k - 1) + 2 * f N := by
    induction k with
    | zero => simp
    | succ k ih =>
        let n := N + k
        change 2 * f n + 2 * k ≤ n * (n - 1) + 2 * f N at ih
        change 2 * f (n + 1) + 2 * (k + 1) ≤ (n + 1) * n + 2 * f N
        have hn : M ≤ n := by dsimp [n, N]; omega
        have hnpos : 1 ≤ n := by dsimp [n, N]; omega
        have hstep : f (n + 1) < f n + n := by
          have := hM n hn
          omega
        have hpred : n - 1 + 1 = n := by omega
        have htriangle : (n + 1) * n = n * (n - 1) + 2 * n := by
          nlinarith [congrArg (fun x : ℕ => n * x) hpred]
        omega
  obtain ⟨n, hn, htri⟩ := h (N + f N + 1)
  have hbound := hinv (n - N)
  have hindex : N + (n - N) = n := by omega
  rw [hindex] at hbound
  omega

end E270

namespace E270

theorem prefix_lt (γ : ℕ → ℝ) (hS : Summable γ) (hg : ∀ i, 0 < γ i) (n : ℕ) :
    (∑ i ∈ Finset.range n, γ i) < ∑' i, γ i := by
  calc
    (∑ i ∈ Finset.range n, γ i) < ∑ i ∈ Finset.range (n + 1), γ i := by
      rw [Finset.sum_range_succ]
      exact lt_add_of_pos_right _ (hg n)
    _ ≤ ∑' i, γ i := hS.sum_le_tsum _ fun i _ ↦ (hg i).le

theorem sum_split (γ : ℕ → ℝ) (hS : Summable γ) (n : ℕ) :
    (∑' i, γ i) = (∑ i ∈ Finset.range n, γ i) + ∑' i, γ (n + i) := by
  simpa only [Nat.add_comm n] using (hS.sum_add_tsum_nat_add n).symm

end E270

namespace E270

open Filter Topology

theorem arithmetic_iff (f : ℕ → ℕ) (hm : Monotone f)
    (hS : Summable (fun i : ℕ => ((i + 1).factorial : ℝ) /
      ((i + 1 + f (i + 1)).factorial : ℝ)))
    (hupper : ∀ᶠ n in atTop, Erdos270.series f ≤
      (∑ i ∈ Finset.range n, ((i + 1).factorial : ℝ) /
        ((i + 1 + f (i + 1)).factorial : ℝ)) + 1 / (n + 2 : ℝ)) :
    Irrational (Erdos270.series f) ↔
      ∀ a b : ℕ, 0 < b → ∀ N : ℕ, ∃ n ≥ N,
        let D := (n + f n).factorial
        let P := ∑ i ∈ Finset.range n, (i + 1).factorial *
          (D / (i + 1 + f (i + 1)).factorial)
        a * D ≤ P * b ∨ P * b * (n + 2) + b * D < a * D * (n + 2) := by
  classical
  let γ (i : ℕ) : ℝ := ((i + 1).factorial : ℝ) /
    ((i + 1 + f (i + 1)).factorial : ℝ)
  let prefixSum (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, γ i
  let D (n : ℕ) := (n + f n).factorial
  let P (n : ℕ) := ∑ i ∈ Finset.range n, (i + 1).factorial *
    (D n / (i + 1 + f (i + 1)).factorial)
  have hpos (i : ℕ) : 0 < γ i := by
    dsimp [γ]
    positivity
  have hlim : Tendsto prefixSum atTop (𝓝 (Erdos270.series f)) := by
    rw [series_eq]
    exact hS.hasSum.tendsto_sum_nat
  have hlower : ∀ᶠ n in atTop, prefixSum n < Erdos270.series f :=
    Filter.Eventually.of_forall fun n => by
      rw [series_eq]
      exact prefix_lt γ hS hpos n
  have hD (n : ℕ) : 0 < D n := Nat.factorial_pos _
  have hprefix (n : ℕ) : prefixSum n = (P n : ℝ) / (D n : ℝ) := by
    rw [eq_div_iff (by exact_mod_cast (hD n).ne'), mul_comm]
    exact scaled_prefix f hm n
  have hstrip (a b : ℕ) (hb : 0 < b) (n : ℕ) :
      ((a : ℝ) / b ≤ prefixSum n ∨ prefixSum n + 1 / (n + 2 : ℝ) < (a : ℝ) / b) ↔
        (a * D n ≤ P n * b ∨ P n * b * (n + 2) + b * D n < a * D n * (n + 2)) := by
    rw [hprefix]
    exact cleared_strip hb (hD n)
  constructor
  · intro hirr a b hb N
    have hne : Erdos270.series f ≠ (a : ℝ) / b := by
      intro heq
      apply hirr
      refine ⟨(a : ℚ) / b, ?_⟩
      simpa using heq.symm
    obtain ⟨n, hn, he⟩ := (escapes_iff hlim hlower hupper).1 hne N
    exact ⟨n, hn, (hstrip a b hb n).1 he⟩
  · intro harith
    by_contra hrat
    have hnonneg : 0 ≤ Erdos270.series f := by
      rw [series_eq]
      exact tsum_nonneg fun i => (hpos i).le
    obtain ⟨a, b, hb, hab⟩ := rational_denom hnonneg hrat
    apply (escapes_iff hlim hlower hupper).2 _ hab
    intro N
    obtain ⟨n, hn, he⟩ := harith a b hb N
    exact ⟨n, hn, (hstrip a b hb n).2 he⟩

end E270

namespace OMA.R_Erdos270_erdos_270_variants_monotone_R1_H2_R1

open Filter E270

/-- Summability and the bound obtained by freezing the length at the first tail term. -/
def H1 : Prop := ∀ f : ℕ → ℕ, Monotone f → Tendsto f atTop atTop →
    let g := fun i : ℕ => ((i+1).factorial : ℝ) / ((i+1+f (i+1)).factorial : ℝ)
    Summable g ∧ ∀ n : ℕ, 2 ≤ f (n+1) → (∑' i, g (n+i)) ≤
      ((n+1).factorial : ℝ) / (((f (n+1)-1 : ℕ) : ℝ)*((n+f (n+1)).factorial : ℝ))

/-- Outside the proved growth cases, every rational candidate must eventually be excluded
by a finite computation with integer partial-sum numerators. -/
def H2 : Prop := ∀ f : ℕ → ℕ, Monotone f → Tendsto f atTop atTop →
    (∃ᶠ n in atTop, n < f n) →
    (∀ᶠ n in atTop, (f (n+1)-1)*(n+f (n+1)).factorial ≤
      (n+f n).factorial*(n+1).factorial ∧ f (n+1) < f n+n ∧ 2*f n < n*(n-1)) →
    ∀ a b : ℕ, 0 < b → ∀ N : ℕ, ∃ n ≥ N,
      let D := (n+f n).factorial
      let P := ∑ i ∈ Finset.range n, (i+1).factorial*(D/(i+1+f (i+1)).factorial)
      a*D ≤ P*b ∨ P*b*(n+2)+b*D < a*D*(n+2)

theorem prefix_upper (h1 : H1) (f : ℕ → ℕ) (hm : Monotone f)
    (hf : Tendsto f atTop atTop) :
    ∀ᶠ n in atTop, Erdos270.series f ≤ (∑ i ∈ Finset.range n,
      ((i+1).factorial : ℝ) / ((i+1+f (i+1)).factorial : ℝ)) + 1/(n+2 : ℝ) := by
  let g := fun i : ℕ => ((i+1).factorial : ℝ) / ((i+1+f (i+1)).factorial : ℝ)
  obtain ⟨hS, ht⟩ := h1 f hm hf
  filter_upwards [tendsto_atTop.mp hf 2] with n hn
  have hk : 2 ≤ f (n+1) := hn.trans (hm (Nat.le_succ n))
  rw [series_eq f, sum_split g hS n]
  exact add_le_add le_rfl ((ht n hk).trans (tail_bound_simple hk))

/-- A factorial gap makes the positive normalized remainder smaller than an integer unit. -/
theorem irrational_of_factorial_gap (h1 : H1) (f : ℕ → ℕ) (hm : Monotone f)
    (hf : Tendsto f atTop atTop)
    (hgap : ∃ᶠ n in atTop, (n+f n).factorial*(n+1).factorial <
        (f (n+1)-1)*(n+f (n+1)).factorial) : Irrational (Erdos270.series f) := by
  let g := fun i : ℕ => ((i+1).factorial : ℝ) / ((i+1+f (i+1)).factorial : ℝ)
  have hg (i : ℕ) : 0 < g i := by dsimp only [g]; positivity
  obtain ⟨hS, ht⟩ := h1 f hm hf
  have hx : Erdos270.series f = ∑' i, g i := series_eq f
  by_contra hr
  obtain ⟨a,b,hb,hab⟩ := rational_denom (show 0 ≤ Erdos270.series f by
    rw [hx]; exact tsum_nonneg fun i => (hg i).le) hr
  obtain ⟨M,hM⟩ := eventually_atTop.mp (tendsto_atTop.mp hf 2)
  obtain ⟨n,hn,hs⟩ := frequently_atTop.mp hgap (max b M)
  have hK : 2 ≤ f (n+1) := hM _ (by omega)
  have hp : (∑ i ∈ Finset.range n, g i) < Erdos270.series f := hx ▸ prefix_lt g hS hg n
  have hd : b ∣ (n+f n).factorial := Nat.dvd_factorial hb (by omega)
  have hu := grid_gap hb (Nat.factorial_pos _) hd hab (scaled_prefix f hm n) hp
  have hB : 0 < (f (n+1)-1)*(n+f (n+1)).factorial :=
    Nat.mul_pos (by omega) (Nat.factorial_pos _)
  have hv := small_gap hB hs (t := ∑' i, g (n+i)) (by
    rw [Nat.cast_mul]; exact ht n hK)
  have heq := (sum_split g hS n)
  rw [← hx] at heq
  change 1 ≤ ((n+f n).factorial : ℝ)*(Erdos270.series f - ∑ i ∈ Finset.range n, g i) at hu
  rw [heq, add_sub_cancel_left] at hu
  exact (not_lt_of_ge hu) hv

private theorem factorial_gaps_of_jumps (f : ℕ → ℕ) (hf : Tendsto f atTop atTop)
    (hj : ∃ᶠ n in atTop, f n+n ≤ f (n+1)) :
    ∃ᶠ n in atTop, (n+f n).factorial*(n+1).factorial <
        (f (n+1)-1)*(n+f (n+1)).factorial := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (tendsto_atTop.mp hf 2)
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n,hn,hj⟩ := frequently_atTop.mp hj (max N (max M 2))
  exact ⟨n, by omega, jump_gap (by omega) (hM n (by omega)) hj⟩

/-- Crossing the triangular numbers infinitely often suffices for irrationality. -/
theorem irrational_of_triangular (h1 : H1) (f : ℕ → ℕ) (hm : Monotone f)
    (hf : Tendsto f atTop atTop) (h : ∃ᶠ n in atTop, n*(n-1) ≤ 2*f n) :
    Irrational (Erdos270.series f) :=
  irrational_of_factorial_gap h1 f hm hf
    (factorial_gaps_of_jumps f hf (frequent_jump_of_triangular f h))

theorem main : H1 → H2 → OMA.R_Erdos270_erdos_270_variants_monotone_R1.H2 := by
  intro h1 h2 f hm hf hfast _
  by_cases h : ∃ᶠ n in atTop, (n+f n).factorial*(n+1).factorial <
        (f (n+1)-1)*(n+f (n+1)).factorial
  · exact irrational_of_factorial_gap h1 f hm hf h
  have hj : ¬ ∃ᶠ n in atTop, f n+n ≤ f (n+1) := fun hj => h (factorial_gaps_of_jumps f hf hj)
  have ht : ¬ ∃ᶠ n in atTop, n*(n-1) ≤ 2*f n := fun ht => hj (frequent_jump_of_triangular f ht)
  simp only [not_frequently, not_lt, not_le] at h hj ht
  apply (arithmetic_iff f hm (h1 f hm hf).1 (prefix_upper h1 f hm hf)).mpr
  exact h2 f hm hf hfast (h.and (hj.and ht))

/-- The integral obstruction is necessary for the original monotone step as well. -/
theorem obstruction_of_original (h1 : H1) (h : OMA.R_Erdos270_erdos_270_variants_monotone_R1.H2) :
    H2 := by
  intro f hm hf hfast hslow
  apply (arithmetic_iff f hm (h1 f hm hf).1 (prefix_upper h1 f hm hf)).mp
  apply h f hm hf hfast
  filter_upwards [hslow] with n hn
  have hle := hn.2.1
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (n+f n)]

end OMA.R_Erdos270_erdos_270_variants_monotone_R1_H2_R1
