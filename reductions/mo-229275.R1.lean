import OMAStatements.S_mo_229275

/-!
# From short-interval prime counts to the distribution of the in-between prime

For a prime `p`, count the other primes in `[p - s log p, p + t log p]`. The two
hypotheses concern averages of the number of unordered subsets of size `j`
among those primes. Bonferroni inequalities recover the frequency of an empty
window from these averages. Emptiness specifies a rectangle in the two
adjacent gaps. A mesh of such rectangles bounds each strict comparison of
the scaled gaps and gives the required closed-interval limit.

Włodzimierz Holsztyński posed the original question. William D. Banks gives the
corresponding ratio law as a conjecture in equation (2). [Banks, 2023](https://math.colgate.edu/~integers/x50/x50.pdf)

Gallagher used moments to study short intervals sampled at integers. The two
estimates here sample at primes, and both remain open. [Gallagher, 1976](https://doi.org/10.1112/S0025579300016442)

Lean statement credited to @jarrettbranch. Reduction by @UlteriorAI.
-/

namespace OMA.R_mo_229275_R1

open Filter Finset Real
open scoped Topology Classical

/-- Binomial moments of the number of other primes just to the right of a prime,
in a window of width `w * log p`. -/
def H1 : Prop :=
  let p := Nat.nth Nat.Prime
  let C (k : ℕ) (s t : ℝ) := ((Icc (p k - ⌊s * log (p k)⌋₊) (p k + ⌊t * log (p k)⌋₊)).filter
    (fun q => Nat.Prime q ∧ q ≠ p k)).card
  ∀ (w : ℝ), 0 ≤ w → ∀ j : ℕ,
    Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, ((C k 0 w).choose j : ℝ)) / n)
      atTop (𝓝 (w ^ j / j.factorial))

/-- The mean difference of the two binomial counts tends to zero when the
distinguished prime moves from the left endpoint into a window of the same scaled width. -/
def H2 : Prop :=
  let p := Nat.nth Nat.Prime
  let C (k : ℕ) (s t : ℝ) := ((Icc (p k - ⌊s * log (p k)⌋₊) (p k + ⌊t * log (p k)⌋₊)).filter
    (fun q => Nat.Prime q ∧ q ≠ p k)).card
  ∀ (s t : ℝ), 0 ≤ s → 0 ≤ t → ∀ j : ℕ,
    Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n,
      (((C k s t).choose j : ℝ) - ((C k 0 (s + t)).choose j : ℝ))) / n) atTop (𝓝 0)

section

private lemma prime_window_empty {k : ℕ} (hk : 1 ≤ k) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let p := Nat.nth Nat.Prime
    let C (k : ℕ) (s t : ℝ) := ((Icc (p k - ⌊s * log (p k)⌋₊)
      (p k + ⌊t * log (p k)⌋₊)).filter (fun q => Nat.Prime q ∧ q ≠ p k)).card
    C k s t = 0 ↔
      s < ((p k - p (k - 1) : ℕ) : ℝ) / log (p k) ∧ t < ((p (k + 1) - p k : ℕ) : ℝ) / log (p k) := by
  intro p C
  have hprime (i : ℕ) : Nat.Prime (p i) := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have hmono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hleft : p (k - 1) < p k := hmono (by omega)
  have hright : p k < p (k + 1) := hmono (by omega)
  have hlog : 0 < log (p k) := log_pos (by exact_mod_cast (hprime k).one_lt)
  rw [lt_div_iff₀ hlog, lt_div_iff₀ hlog, ← Nat.floor_lt (mul_nonneg hs hlog.le),
    ← Nat.floor_lt (mul_nonneg ht hlog.le)]
  dsimp only [C]
  rw [card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro empty
    constructor
    · by_contra! h
      apply @empty (p (k - 1)) (mem_Icc.2 ⟨by omega, by omega⟩)
      exact ⟨hprime _, ne_of_lt hleft⟩
    · by_contra! h
      apply @empty (p (k + 1)) (mem_Icc.2 ⟨by omega, by omega⟩)
      exact ⟨hprime _, ne_of_gt hright⟩
  · rintro ⟨h₁, h₂⟩ q hq ⟨pq, neq⟩
    obtain ⟨i, rfl⟩ : ∃ i, p i = q := Nat.subset_range_nth (p := Nat.Prime) pq
    obtain ⟨hl, hr⟩ := mem_Icc.1 hq
    rcases lt_trichotomy i k with hi | rfl | hi
    · have : p i ≤ p (k - 1) := hmono.monotone (show i ≤ k - 1 by omega)
      omega
    · exact neq rfl
    · have : p (k + 1) ≤ p i := hmono.monotone (show k + 1 ≤ i by omega)
      omega

private lemma window_moments (h₁ : H1) (h₂ : H2) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (i : ℕ) :
    let p := Nat.nth Nat.Prime
    let C (k : ℕ) (s t : ℝ) := ((Icc (p k - ⌊s * log (p k)⌋₊)
      (p k + ⌊t * log (p k)⌋₊)).filter (fun q => Nat.Prime q ∧ q ≠ p k)).card
    Tendsto (fun n => (∑ k ∈ Icc 1 n, ((C k s t).choose i : ℝ)) / (n : ℝ)) atTop
      (𝓝 ((s + t) ^ i / i.factorial)) := by
  intro p C
  have hh := (h₂ s t hs ht i).add (h₁ (s + t) (add_nonneg hs ht) i)
  simpa [p, C, sum_sub_distrib, sub_div] using hh

private lemma fraction_comparisons {k : ℕ} (hk : 1 ≤ k) {w : ℝ} (hw : 0 < w) (hw' : w < 1) :
    let p := Nat.nth Nat.Prime
    let U := ((p k - p (k - 1) : ℕ) : ℝ) / log (p k) / w
    let V := ((p (k + 1) - p k : ℕ) : ℝ) / log (p k) / (1 - w)
    (S_mo_229275.d k < w ↔ U < V) ∧ (S_mo_229275.d k ≤ w ↔ U ≤ V) := by
  intro p
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have prev : p (k - 1) < p k := mono (by omega)
  have next : p k < p (k + 1) := mono (by omega)
  have den : (0 : ℝ) < (p (k + 1) : ℝ) - p (k - 1) := by
    exact sub_pos.2 (by exact_mod_cast prev.trans next)
  have hp := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).one_lt
  have hl : 0 < log (p k) := log_pos (by exact_mod_cast hp)
  have hv : 0 < 1 - w := by linarith
  dsimp [S_mo_229275.d]
  dsimp only [p] at prev next den hl ⊢
  rw [Nat.cast_sub prev.le, Nat.cast_sub next.le]
  simp only [div_lt_iff₀ den, div_le_iff₀ den, div_lt_div_iff₀ hw hv, div_le_div_iff₀ hw hv]
  simp only [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hl, div_le_div_iff_of_pos_right hl]
  constructor <;> constructor <;> intro h <;> linarith

private lemma binomial_bounds (m j : ℕ) :
    let hit (P : Prop) : ℝ := if P then 1 else 0
    (∑ i ∈ range (2 * j + 2), (-1 : ℝ) ^ i * (m.choose i : ℝ)) ≤ hit (m = 0) ∧
    hit (m = 0) ≤ ∑ i ∈ range (2 * j + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ) := by
  intro hit
  cases m with
  | zero =>
    simp [hit, sum_range_succ', Nat.choose_zero_succ]
  | succ m =>
    have alt (d : ℕ) : (∑ i ∈ range (d + 1), (-1 : ℝ) ^ i * ((m + 1).choose i : ℝ)) =
        (-1 : ℝ) ^ d * (m.choose d : ℝ) := by
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := m) (m := d))
    rw [alt (2 * j + 1), alt (2 * j)]
    simp [hit, pow_add, pow_mul]

/-- The even and odd Bonferroni sums converge to the same exponential series. -/
lemma empty_frequency_of_binomial_moments (C : ℕ → ℕ) (w : ℝ) :
    let sampleMean (n : ℕ) (f : ℕ → ℝ) := (∑ k ∈ Icc 1 n, f k) / (n : ℝ)
    let frequency (n : ℕ) (P : ℕ → Prop) : ℝ :=
      (∑ k ∈ Icc 1 n, if P k then 1 else 0) / n
    (∀ i : ℕ, Tendsto (fun n => sampleMean n (fun k => ((C k).choose i : ℝ)))
      atTop (𝓝 (w ^ i / i.factorial))) →
    Tendsto (fun n => frequency n (fun k => C k = 0)) atTop (𝓝 (exp (-w))) := by
  intro sampleMean frequency hm
  let partialSum (r : ℕ) (k : ℕ) := ∑ i ∈ range r, (-1 : ℝ) ^ i * ((C k).choose i : ℝ)
  let value (r : ℕ) := ∑ i ∈ range r, (-w) ^ i / i.factorial
  have hsum (r : ℕ) : Tendsto (fun n => sampleMean n (partialSum r)) atTop (𝓝 (value r)) := by
    have h := tendsto_finsetSum (range r) (fun i _ => (hm i).const_mul ((-1 : ℝ) ^ i))
    convert h using 1
    · funext n
      dsimp [sampleMean, partialSum]
      rw [sum_comm, sum_div]
      apply sum_congr rfl
      intro i _
      rw [← mul_sum, mul_div_assoc]
    · dsimp [value]
      apply congrArg _
      apply sum_congr rfl
      intro i _
      rw [show -w = (-1) * w by ring, mul_pow]
      ring
  have hvalue : Tendsto value atTop (𝓝 (exp (-w))) := by
    simpa [value, Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (-w)).tendsto_sum_nat
  have bounds (n j : ℕ) :
      sampleMean n (partialSum (2 * j + 2)) ≤ frequency n (fun k => C k = 0) ∧
      frequency n (fun k => C k = 0) ≤ sampleMean n (partialSum (2 * j + 1)) := by
    dsimp only [sampleMean, frequency]
    exact ⟨div_le_div_of_nonneg_right (sum_le_sum fun k _ => (binomial_bounds (C k) j).1)
             (Nat.cast_nonneg n),
           div_le_div_of_nonneg_right (sum_le_sum fun k _ => (binomial_bounds (C k) j).2)
             (Nat.cast_nonneg n)⟩
  apply tendsto_order.2
  constructor
  · intro lo hlo
    obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_order.1 hvalue).1 lo hlo)
    have hcut := hK (2 * K + 2) (by omega)
    filter_upwards [(tendsto_order.1 (hsum (2 * K + 2))).1 lo hcut] with n hn
    exact hn.trans_le (bounds n K).1
  · intro hi hhi
    obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_order.1 hvalue).2 hi hhi)
    have hcut := hK (2 * K + 1) (by omega)
    filter_upwards [(tendsto_order.1 (hsum (2 * K + 1))).2 hi hcut] with n hn
    exact (bounds n K).2.trans_lt hn

private lemma sum_strips_le (x y h : ℝ) (hh : 0 < h) (J : ℕ) :
    let hit (P : Prop) : ℝ := if P then 1 else 0
    (∑ j ∈ range J,
      (hit ((j : ℝ) * h < x ∧ ((j + 1 : ℕ) : ℝ) * h < y) -
       hit (((j + 1 : ℕ) : ℝ) * h < x ∧ ((j + 1 : ℕ) : ℝ) * h < y))) ≤
      hit (x < y ∧ x ≤ (J : ℝ) * h) := by
  intro hit
  dsimp only [hit]
  induction J with
  | zero => simp; split <;> norm_num
  | succ J ih =>
    rw [sum_range_succ]
    refine (add_le_add ih le_rfl).trans ?_
    have hstep : (J : ℝ) * h ≤ ((J + 1 : ℕ) : ℝ) * h := by push_cast; linarith
    split_ifs <;> grind

private lemma strips_frequency_le (U V : ℕ → ℝ) (h : ℝ) (hh : 0 < h) (J n : ℕ) :
    let frequency (n : ℕ) (P : ℕ → Prop) : ℝ :=
      (∑ k ∈ Icc 1 n, if P k then 1 else 0) / n
    (∑ j ∈ range J,
      (frequency n (fun k => (j : ℝ) * h < U k ∧ ((j + 1 : ℕ) : ℝ) * h < V k) -
       frequency n (fun k => ((j + 1 : ℕ) : ℝ) * h < U k ∧ ((j + 1 : ℕ) : ℝ) * h < V k))) ≤
    frequency n (fun k => U k < V k) := by
  intro frequency
  dsimp only [frequency]
  simp_rw [← sub_div, ← sum_div, ← sum_sub_distrib]
  rw [sum_comm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply sum_le_sum
  intro k _
  refine (sum_strips_le (U k) (V k) h hh J).trans ?_
  split_ifs <;> grind

/-- The strips `jh < U ≤ (j + 1)h < V` are disjoint and are contained in `U < V`.
Their limiting masses form a geometric sum. Convexity of the exponential bounds
that sum below as the mesh shrinks. -/
private lemma race_lower (U V : ℕ → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    let frequency (n : ℕ) (P : ℕ → Prop) : ℝ :=
      (∑ k ∈ Icc 1 n, if P k then 1 else 0) / n
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      Tendsto (fun n => frequency n (fun k => s < U k ∧ t < V k)) atTop
        (𝓝 (exp (-(a * s + b * t))))) → ∀ lo : ℝ, lo < a →
    ∀ᶠ n in atTop, lo < frequency n (fun k => U k < V k) := by
  intro frequency tails lo hlo
  have hsmall : Tendsto (fun h : ℝ => a * exp (-(b * h))) (𝓝[>] 0) (𝓝 a) := by
    have hc : ContinuousAt (fun h : ℝ => a * exp (-(b * h))) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨h, hh, hlarge⟩ := (hpos.and ((tendsto_order.1 hsmall).1 lo hlo)).exists
  change 0 < h at hh
  let r := exp (-h)
  let v := exp (-(b * h))
  have hr : 0 < r := exp_pos _
  have hr1 : r < 1 := exp_lt_one_iff.2 (neg_lt_zero.2 hh)
  have hv : 0 < v := exp_pos _
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1
  have htrunc : Tendsto (fun J : ℕ => a * v * (1 - r ^ J)) atTop (𝓝 (a * v)) := by
    simpa using (tendsto_const_nhds (x := a * v)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow)
  obtain ⟨J, hJ⟩ := ((tendsto_order.1 htrunc).1 lo hlarge).exists
  have hfactor : a * v * (1 - r) ≤ v - r := by
    have hx := convexOn_exp.2 (Set.mem_univ (-h)) (Set.mem_univ (0 : ℝ)) ha.le hb.le hab
    simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at hx
    have hprod : exp (a * (-h)) * v = r := by
      dsimp [v, r]
      rw [← exp_add]
      congr 1
      nlinarith [congrArg (fun z : ℝ => z * h) hab]
    have hineq : a * (1 - r) ≤ 1 - exp (a * (-h)) := by dsimp [r]; linarith
    nlinarith [mul_le_mul_of_nonneg_right hineq hv.le]
  have hgeom : lo < ∑ j ∈ range J, r ^ j * (v - r) := by
    calc
      lo < a * v * (1 - r ^ J) := hJ
      _ = (∑ j ∈ range J, r ^ j) * (a * v * (1 - r)) := by rw [← geom_sum_mul_neg r J]; ring
      _ ≤ (∑ j ∈ range J, r ^ j) * (v - r) :=
        mul_le_mul_of_nonneg_left hfactor (sum_nonneg fun _ _ => pow_nonneg hr.le _)
      _ = _ := sum_mul ..
  have hstrip (j : ℕ) : Tendsto (fun n =>
      frequency n (fun k => (j : ℝ) * h < U k ∧ ((j + 1 : ℕ) : ℝ) * h < V k) -
      frequency n (fun k => ((j + 1 : ℕ) : ℝ) * h < U k ∧ ((j + 1 : ℕ) : ℝ) * h < V k)) atTop
      (𝓝 (r ^ j * (v - r))) := by
    have H := (tails ((j : ℝ) * h) ((j + 1 : ℕ) * h) (by positivity) (by positivity)).sub
      (tails ((j + 1 : ℕ) * h) ((j + 1 : ℕ) * h) (by positivity) (by positivity))
    convert H using 2
    dsimp [r, v]
    have h₁ : -(a * ((j : ℝ) * h) + b * ((j + 1 : ℕ) * h)) = (j : ℝ) * (-h) + -(b * h) := by
      push_cast
      linear_combination -(j : ℝ) * h * hab
    have h₂ : -(a * ((j + 1 : ℕ) * h) + b * ((j + 1 : ℕ) * h)) = (j : ℝ) * (-h) + (-h) := by
      push_cast
      linear_combination -((j : ℝ) + 1) * h * hab
    rw [h₁, h₂, exp_add, exp_add, exp_nat_mul]
    ring
  have hlim := tendsto_finsetSum (range J) (fun j _ => hstrip j)
  filter_upwards [(tendsto_order.1 hlim).1 lo hgeom] with n hn
  exact hn.trans_le (strips_frequency_le U V h hh J n)

private lemma frequency_congr {P Q : ℕ → Prop} (n : ℕ)
    (h : ∀ k, 1 ≤ k → (P k ↔ Q k)) :
    let frequency (n : ℕ) (P : ℕ → Prop) : ℝ :=
      (∑ k ∈ Icc 1 n, if P k then 1 else 0) / n
    frequency n P = frequency n Q := by
  intro frequency
  apply congrArg (fun z : ℝ => z / n)
  apply sum_congr rfl
  intro k hk
  exact congrArg (fun R : Prop => if R then (1 : ℝ) else 0) (propext (h k (mem_Icc.1 hk).1))

private lemma frequency_mono {P Q : ℕ → Prop} (n : ℕ)
    (h : ∀ k, P k → Q k) :
    let frequency (n : ℕ) (P : ℕ → Prop) : ℝ :=
      (∑ k ∈ Icc 1 n, if P k then 1 else 0) / n
    frequency n P ≤ frequency n Q := by
  intro frequency
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply sum_le_sum
  intro k _
  by_cases hp : P k
  · simp [hp, h k hp]
  · simp only [hp, if_false]
    split <;> norm_num

private lemma frequencies_complement (P : ℕ → Prop) {n : ℕ} (hn : 0 < n) :
    let frequency (n : ℕ) (P : ℕ → Prop) : ℝ :=
      (∑ k ∈ Icc 1 n, if P k then 1 else 0) / n
    frequency n P + frequency n (fun k => ¬P k) = 1 := by
  intro frequency
  calc
    _ = (∑ _k ∈ Icc 1 n, (1 : ℝ)) / n := by
      dsimp only [frequency]
      rw [← add_div, ← sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro k _
      by_cases hp : P k <;> simp [hp]
    _ = 1 := by simp [Nat.card_Icc, hn.ne']

/-- If the joint survival frequencies are exponential with rates `a, b` summing
to one, then the frequencies of both `U < V` and `U ≤ V` tend to `a`. -/
lemma comparison_frequencies_of_exp_tails (U V : ℕ → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    let frequency (n : ℕ) (P : ℕ → Prop) : ℝ :=
      (∑ k ∈ Icc 1 n, if P k then 1 else 0) / n
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      Tendsto (fun n => frequency n (fun k => s < U k ∧ t < V k)) atTop
        (𝓝 (exp (-(a * s + b * t))))) →
    Tendsto (fun n => frequency n (fun k => U k < V k)) atTop (𝓝 a) ∧
    Tendsto (fun n => frequency n (fun k => U k ≤ V k)) atTop (𝓝 a) := by
  intro frequency tails
  have rev (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      Tendsto (fun n => frequency n (fun k => s < V k ∧ t < U k)) atTop
        (𝓝 (exp (-(b * s + a * t)))) := by
    rw [add_comm (b * s)]
    exact (tails t s ht hs).congr fun n => frequency_congr n (fun _ _ => and_comm)
  have lower := race_lower U V a b ha hb hab tails
  have upper := race_lower V U b a hb ha (by linarith) rev
  have limit (P : ℕ → Prop) (includes : ∀ k, U k < V k → P k)
      (excludes : ∀ k, V k < U k → ¬P k) :
      Tendsto (fun n => frequency n P) atTop (𝓝 a) := by
    apply tendsto_order.2
    constructor
    · intro lo hlo
      filter_upwards [lower lo hlo] with n hn
      exact hn.trans_le (frequency_mono n includes)
    · intro hi hhi
      filter_upwards [upper (1 - hi) (by linarith), eventually_gt_atTop 0] with n hn hnpos
      linarith [frequency_mono n excludes, frequencies_complement P hnpos]
  exact ⟨limit _ (fun _ => id) (fun _ h => not_lt_of_gt h),
         limit _ (fun _ => le_of_lt) (fun _ h => not_le_of_gt h)⟩

private lemma gap_distribution (h₁ : H1) (h₂ : H2) (w : ℝ) (hw : 0 < w) (hw' : w < 1) :
    let frequency (n : ℕ) (P : ℕ → Prop) : ℝ :=
      (∑ k ∈ Icc 1 n, if P k then 1 else 0) / n
    Tendsto (fun n => frequency n (fun k => S_mo_229275.d k < w)) atTop (𝓝 w) ∧
    Tendsto (fun n => frequency n (fun k => S_mo_229275.d k ≤ w)) atTop (𝓝 w) := by
  intro frequency
  let p := Nat.nth Nat.Prime
  let X (k : ℕ) := ((p k - p (k - 1) : ℕ) : ℝ) / log (p k)
  let Y (k : ℕ) := ((p (k + 1) - p k : ℕ) : ℝ) / log (p k)
  have tail (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      Tendsto (fun n => frequency n (fun k => s < X k ∧ t < Y k)) atTop (𝓝 (exp (-(s + t)))) :=
    (empty_frequency_of_binomial_moments _ _ (window_moments h₁ h₂ s t hs ht)).congr fun n =>
      frequency_congr n (fun _ hk => prime_window_empty hk hs ht)
  let U (k : ℕ) := X k / w
  let V (k : ℕ) := Y k / (1 - w)
  have hw'' : 0 < 1 - w := by linarith
  have scaled (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      Tendsto (fun n => frequency n (fun k => s < U k ∧ t < V k)) atTop
        (𝓝 (exp (-(w * s + (1 - w) * t)))) := by
    apply (tail (w * s) ((1 - w) * t) (mul_nonneg hw.le hs) (mul_nonneg hw''.le ht)).congr
    intro n
    exact frequency_congr n (fun k _ => by simp [U, V, lt_div_iff₀ hw, lt_div_iff₀ hw'', mul_comm])
  obtain ⟨hstrict, hweak⟩ := comparison_frequencies_of_exp_tails U V w (1 - w) hw hw'' (by ring) scaled
  exact ⟨hstrict.congr (fun n => frequency_congr n (fun _ hk => (fraction_comparisons hk hw hw').1.symm)),
         hweak.congr (fun n => frequency_congr n (fun _ hk => (fraction_comparisons hk hw hw').2.symm))⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_229275.main := by
  intro h₁ h₂ a b ha hab hb
  have hb' := (gap_distribution h₁ h₂ b (ha.trans hab) hb).2
  have ha' := (gap_distribution h₁ h₂ a ha (hab.trans hb)).1
  apply (hb'.sub ha').congr
  intro n
  dsimp only
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  calc
    _ = ∑ k ∈ Icc 1 n, if a ≤ S_mo_229275.d k ∧ S_mo_229275.d k ≤ b then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro k _
      split_ifs <;> grind
    _ = _ := by simp

end

end OMA.R_mo_229275_R1
