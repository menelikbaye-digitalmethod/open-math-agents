import OMAStatements.S_arxiv_2411_06953

/-! The single-coefficient argument follows the sign perturbations in
Rosler, arXiv:2411.06953, Section 6. The diagonal case uses a greedy
digit expansion on the interval [1/2, 1). -/

open Filter Set
open scoped Topology

namespace LocusApproximation

section

variable (series : (ℕ → ℤ) → ℝ → ℝ)

private theorem norm_coefficient (a : ℕ → ℤ) (ha : (∀ n, -1 ≤ a n ∧ a n ≤ 1)) (n : ℕ) :
    |(a n : ℝ)| ≤ 1 := by
  apply abs_le.mpr
  exact ⟨by exact_mod_cast (ha n).1, by exact_mod_cast (ha n).2⟩

private theorem term_bound (a : ℕ → ℤ) (ha : (∀ n, -1 ≤ a n ∧ a n ≤ 1)) (x R : ℝ)
    (h : |x| ≤ R) (n : ℕ) : ‖(a n : ℝ) * x ^ (n + 1)‖ ≤ R ^ (n + 1) := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    _ ≤ 1 * |x| ^ (n + 1) := mul_le_mul_of_nonneg_right (norm_coefficient a ha n) (by positivity)
    _ ≤ _ := by simpa using pow_le_pow_left₀ (abs_nonneg x) h (n+1)

private theorem powers_summable {R : ℝ} (hR : 0 ≤ R) (hR' : R < 1) :
    Summable (fun n : ℕ => R ^ (n + 1)) := by
  simpa only [pow_succ'] using (summable_geometric_of_lt_one hR hR').mul_left R

private theorem terms_summable (a : ℕ → ℤ) (ha : (∀ n, -1 ≤ a n ∧ a n ≤ 1)) (x : ℝ) (hx : |x| < 1) :
    Summable (fun n : ℕ => (a n : ℝ) * x ^ (n + 1)) :=
  (powers_summable (abs_nonneg _) hx).of_norm_bounded (term_bound a ha x |x| le_rfl)

private theorem continuousOn_series
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (a : ℕ → ℤ) (ha : (∀ n, -1 ≤ a n ∧ a n ≤ 1)) (l r : ℝ)
    (hl : |l| < 1) (hr : |r| < 1) : ContinuousOn (series a) (Icc l r) := by
  let R := max |l| |r|
  have hR : 0 ≤ R := (abs_nonneg l).trans (le_max_left ..)
  have hR' : R < 1 := max_lt hl hr
  have hBound (x : ℝ) (hx : x ∈ Icc l r) : |x| ≤ R := by
    apply abs_le.mpr
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le l).trans hx.1),
      hx.2.trans ((le_abs_self r).trans (le_max_right _ _))⟩
  have he : series a = _ := funext (series_eq a)
  rw [he]
  apply continuousOn_const.add
  apply continuousOn_tsum (u := fun n => R ^ (n + 1))
  · intro i
    exact ((continuous_const : Continuous fun _ : ℝ => (a i : ℝ)).mul
      (continuous_id.pow (i+1))).continuousOn
  · exact powers_summable hR hR'
  · exact fun n x hx => term_bound a ha x R (hBound x hx) n

private theorem edit_series
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (a b : ℕ → ℤ)
    (ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, -1 ≤ b i ∧ b i ≤ 1)
    (n : ℕ) (hab : ∀ i, i ≠ n → b i = a i) (x : ℝ) (hx : |x| < 1) :
    series b x - series a x = ((b n : ℝ) - a n) * x ^ (n + 1) := by
  have hsum := (terms_summable b hb x hx).tsum_sub (terms_summable a ha x hx)
  rw [tsum_eq_single n] at hsum
  · simp only [series_eq]
    calc
      _ = (∑' i, (b i : ℝ) * x^(i+1)) - (∑' i, (a i : ℝ) * x^(i+1)) := by ring
      _ = _ := by rw [← hsum]; ring
  · intro i hi
    rw [hab i hi, sub_self]

private theorem edits_small
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (a : ℕ → ℤ) (ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1)
    (x : ℝ) (hx : |x| < 1) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ → ℤ, (∀ i, -1 ≤ b i ∧ b i ≤ 1) →
      (∀ i, i ≠ n → b i = a i) → |series b x - series a x| < η := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg x) hx).eventually
    (gt_mem_nhds (show 0 < η / 2 by positivity))
  filter_upwards [h] with n hn b hb hab
  rw [edit_series series series_eq a b ha hb n hab x hx, abs_mul, abs_pow, pow_succ]
  have hn' : |x|^n < η/2 := hn
  have hd : |(b n : ℝ) - a n| ≤ 2 := by
    calc
      _ ≤ |(b n : ℝ)| + |(a n : ℝ)| := abs_sub _ _
      _ ≤ 2 := by linarith [norm_coefficient b hb n, norm_coefficient a ha n]
  calc
    _ ≤ 2 * |x|^n := by
      gcongr
      exact mul_le_of_le_one_right (by positivity) hx.le
    _ < η := by linarith

private theorem sign_preserved {x y : ℝ} (h : |y-x| < |x|) :
    (0 < x → 0 < y) ∧ (x < 0 → y < 0) := by
  constructor
  · intro hx
    rw [abs_of_pos hx, abs_lt] at h
    linarith
  · intro hx
    rw [abs_of_neg hx, abs_lt] at h
    linarith

private theorem exists_root_near
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (a : ℕ → ℤ) (ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1)
    (x δ l r : ℝ) (hδ : δ ≤ 1 - |x|)
    (hl : |l - x| < δ) (hr : |r - x| < δ) (hlr : l < r) (hs : series a l * series a r < 0) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ → ℤ, (∀ i, -1 ≤ b i ∧ b i ≤ 1) →
      (∀ i, i ≠ n → b i = a i) →
      ∃ y : ℝ, |y - x| < δ ∧ |y| < 1 ∧ series b y = 0 := by
  have hnorm (z : ℝ) (hz : |z - x| < δ) : |z| < 1 := by
    calc
      |z| = |(z-x)+x| := by ring_nf
      _ ≤ |z-x|+|x| := abs_add_le _ _
      _ < 1 := by linarith
  have hsl : 0 < |series a l| := abs_pos.mpr (fun h => by rw [h,zero_mul] at hs; linarith)
  have hsr : 0 < |series a r| := abs_pos.mpr (fun h => by rw [h,mul_zero] at hs; linarith)
  filter_upwards [edits_small series series_eq a ha l (hnorm l hl) _ hsl,
    edits_small series series_eq a ha r (hnorm r hr) _ hsr] with n hn hm b hb hab
  have hc := continuousOn_series series series_eq b hb l r (hnorm l hl) (hnorm r hr)
  have hzero : (0 : ℝ) ∈ (series b) '' Icc l r := by
    rcases mul_neg_iff.mp hs with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact intermediate_value_Icc' hlr.le hc
        ⟨((sign_preserved (hm b hb hab)).2 h₂).le, ((sign_preserved (hn b hb hab)).1 h₁).le⟩
    · exact intermediate_value_Icc hlr.le hc
        ⟨((sign_preserved (hn b hb hab)).2 h₁).le, ((sign_preserved (hm b hb hab)).1 h₂).le⟩
  obtain ⟨y,hy,hzero⟩ := hzero
  have hd : |y - x| < δ := by
    rw [abs_lt] at hl hr ⊢
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact ⟨y,hd,hnorm y hd,hzero⟩

theorem transverse_accumulation
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (p : ℝ × ℝ) (hp₁ : |p.1| < 1) (hp₂ : |p.2| < 1)
    (a : ℕ → ℤ) (ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1) (hzero : series a p.1 = 0)
    (hc : ∀ x ∈ ({p.1, p.2} : Set ℝ), ∀ ε > 0, ∃ l r : ℝ,
      |l - x| < ε ∧ |r - x| < ε ∧ l < r ∧ series a l * series a r < 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℝ × ℝ, q ≠ p ∧ dist q p < ε ∧ |q.1| < 1 ∧ |q.2| < 1 ∧
      ∃ b : ℕ → ℤ, (∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ series b q.1 = 0 ∧ series b q.2 = 0 := by
  let δ₁ := min ε (1 - |p.1|)
  let δ₂ := min ε (1 - |p.2|)
  have δ₁_pos : 0 < δ₁ := lt_min hε (sub_pos.mpr hp₁)
  have δ₂_pos : 0 < δ₂ := lt_min hε (sub_pos.mpr hp₂)
  obtain ⟨l₁,r₁,hl₁,hr₁,hlr₁,hs₁⟩ := hc p.1 (by simp) δ₁ δ₁_pos
  obtain ⟨l₂,r₂,hl₂,hr₂,hlr₂,hs₂⟩ := hc p.2 (by simp) δ₂ δ₂_pos
  have h₁ := exists_root_near series series_eq a ha _ δ₁ l₁ r₁ (min_le_right ..) hl₁ hr₁ hlr₁ hs₁
  have h₂ := exists_root_near series series_eq a ha _ δ₂ l₂ r₂ (min_le_right ..) hl₂ hr₂ hlr₂ hs₂
  obtain ⟨n,hn₁,hn₂⟩ := (h₁.and h₂).exists
  let b (i : ℕ) := if i = n then (if a n = 1 then 0 else a n + 1) else a i
  have hb : ∀ i, -1 ≤ b i ∧ b i ≤ 1 := by
    intro i
    by_cases hi : i = n
    · subst i
      have hb := ha n
      by_cases hb' : a n = 1 <;> simp [b,hb'] <;> omega
    · simpa [b,hi] using ha i
  have hab (i : ℕ) (hi : i ≠ n) : b i = a i := if_neg hi
  obtain ⟨x,hx,hx',hx0⟩ := hn₁ b hb hab
  obtain ⟨y,hy,hy',hy0⟩ := hn₂ b hb hab
  refine ⟨(x,y),?_,?_,hx',hy',b,hb,hx0,hy0⟩
  · intro h
    have hxp : x = p.1 := congrArg Prod.fst h
    have hp0 : p.1 ≠ 0 := by
      intro hp
      simp [series_eq,hp] at hzero
    have he := edit_series series series_eq a b ha hb n hab p.1 hp₁
    rw [← hxp, hx0, hxp, hzero, sub_zero] at he
    have hd : (b n : ℝ) - a n ≠ 0 := by
      by_cases ha' : a n = 1 <;> simp [b,ha']
    exact (mul_ne_zero hd (pow_ne_zero _ hp0)) he.symm
  · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨hx.trans_le (min_le_left ..), hy.trans_le (min_le_left ..)⟩

end

end LocusApproximation


namespace LocusApproximation

private theorem digit_expansion {r : ℝ} (hr : 1/2 ≤ r) (hr₁ : r < 1) :
    ∃ digits : ℕ → ℤ, (∀ n, digits n = 0 ∨ digits n = 1) ∧
      (∑' n : ℕ, (digits n : ℝ) * r ^ (n + 1)) = 1 := by
  classical
  let pick (z : ℝ) : ℤ := if r ≤ z then 1 else 0
  let carry : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) (1 : ℝ) (fun _ z => z / r - (pick z : ℝ))
  let digits (n : ℕ) := pick (carry n)
  have digits_cases (n : ℕ) : digits n = 0 ∨ digits n = 1 := by
    rcases le_or_gt r (carry n) with h | h
    · exact Or.inr (by simp [digits,pick,h])
    · exact Or.inl (by simp [digits,pick,not_le_of_gt h])
  have carry_bounds (n : ℕ) : 0 ≤ carry n ∧ carry n ≤ r / (1-r) := by
    let M := r / (1-r)
    have hpos : 0 < r := by linarith
    have hden : 0 < 1-r := by linarith
    have hM : 1 ≤ M := (le_div_iff₀ hden).mpr (by linarith)
    have he : M / r = M+1 := by
      dsimp only [M]
      field_simp
      ring
    induction n with
    | zero => exact ⟨zero_le_one,hM⟩
    | succ n ih =>
      rw [show carry (n+1) = carry n / r - (pick (carry n) : ℝ) from rfl]
      rcases le_or_gt r (carry n) with h | h
      · simp only [pick, if_pos h, Int.cast_one]
        exact ⟨sub_nonneg.mpr ((le_div_iff₀ hpos).mpr (by simpa using h)), by
          have hb := div_le_div_of_nonneg_right ih.2 hpos.le
          rw [he] at hb
          linarith⟩
      · simp only [pick, if_neg (not_le_of_gt h), Int.cast_zero, sub_zero]
        exact ⟨div_nonneg ih.1 hpos.le,
          ((div_lt_iff₀ hpos).mpr (by simpa using h)).le.trans hM⟩
  have hr₀ : 0 < r := by linarith
  have carry_identity (n : ℕ) :
      (∑ k ∈ Finset.range n, (digits k : ℝ) * r ^ (k + 1)) + carry n * r ^ n = 1 := by
    induction n with
    | zero => simp [carry]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hstep : ((carry n / r - (digits n : ℝ)) * r ^ (n+1)) =
          carry n * r ^ n - (digits n : ℝ) * r ^ (n+1) := by
        rw [sub_mul]
        have he : (carry n / r) * r^(n+1) = carry n * r^n := by
          rw [pow_succ']
          field_simp
        rw [he]
      change (∑ k ∈ Finset.range n, (digits k : ℝ) * r ^ (k+1)) +
        (digits n : ℝ) * r ^ (n+1) +
        (carry n / r - (digits n : ℝ)) * r ^ (n+1) = 1
      rw [hstep]
      linarith
  have hs := terms_summable digits (fun i => by
    rcases digits_cases i with h | h <;> rw [h] <;> decide) r
    (by rwa [abs_of_pos hr₀])
  have hu : Tendsto (fun n : ℕ => (r / (1-r)) * r^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁).const_mul (r / (1-r))
  have hc : Tendsto (fun n : ℕ => carry n * r^n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    · exact fun n => mul_nonneg (carry_bounds n).1 (pow_nonneg hr₀.le n)
    · exact fun n => mul_le_mul_of_nonneg_right (carry_bounds n).2 (pow_nonneg hr₀.le n)
  have h := hs.hasSum.tendsto_sum_nat.add hc
  have he : (fun n : ℕ => (∑ k ∈ Finset.range n, (digits k : ℝ) * r^(k+1)) +
      carry n * r^n) = fun _ => 1 := funext (carry_identity)
  rw [he, add_zero] at h
  exact ⟨digits, digits_cases, tendsto_nhds_unique h tendsto_const_nhds⟩


section

variable (series : (ℕ → ℤ) → ℝ → ℝ)

private theorem root_lower_bound
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (a : ℕ → ℤ) (ha : (∀ n, -1 ≤ a n ∧ a n ≤ 1)) (x : ℝ)
    (hx : |x| < 1) (hzero : series a x = 0) : 1/2 ≤ |x| := by
  have hnorm : ‖∑' n : ℕ, (a n : ℝ) * x^(n+1)‖ = 1 := by
    have hsum : (∑' n : ℕ, (a n : ℝ) * x^(n+1)) = -1 := by
      rw [series_eq] at hzero
      linarith
    rw [hsum, norm_neg, norm_one]
  have hgeom : (∑' n : ℕ, |x|^(n+1)) = |x| / (1-|x|) := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one (abs_nonneg _) hx, div_eq_mul_inv]
  have h := tsum_of_norm_bounded
    ((powers_summable (abs_nonneg _) hx).hasSum) (term_bound a ha x |x| le_rfl)
  rw [hnorm,hgeom] at h
  linarith [(le_div_iff₀ (sub_pos.mpr hx)).mp h]

private theorem diagonal_member
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) {x : ℝ} (hx₁ : 1/2 ≤ |x|) (hx₂ : |x| < 1) :
    ∃ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) ∧ series a x = 0 := by
  obtain ⟨digits,digits_cases,hExpansion⟩ := digit_expansion hx₁ hx₂
  let a : ℕ → ℤ := fun n => if 0 ≤ x then -digits n else -digits n * (-1)^(n+1)
  have ha : (∀ n, -1 ≤ a n ∧ a n ≤ 1) := by
    intro n
    rcases digits_cases n with h | h
    · simp [a,h]
    · by_cases hx : 0 ≤ x
      · simp [a,h,hx]
      · simp only [a,h,if_neg hx]
        rcases neg_one_pow_eq_or ℤ (n+1) with hp | hp <;> rw [hp] <;> decide
  have hterm (n : ℕ) :
      (a n : ℝ) * x^(n+1) = -((digits n : ℝ) * |x|^(n+1)) := by
    by_cases hx : 0 ≤ x
    · simp [a,hx,abs_of_nonneg hx]
    · have hab : x = -|x| := by rw [abs_of_neg (lt_of_not_ge hx),neg_neg]
      calc
        _ = -((digits n : ℝ) * (((-1 : ℝ) * x)^(n+1))) := by
          simp only [a,if_neg hx,Int.cast_mul,Int.cast_neg,Int.cast_pow,Int.cast_one,mul_pow]
          ring
        _ = _ := by rw [neg_one_mul, abs_of_neg (lt_of_not_ge hx)]
  have hz : series a x = 0 := by
    rw [series_eq]
    simp_rw [hterm]
    rw [tsum_neg, hExpansion]
    norm_num
  exact ⟨a,ha,hz⟩

theorem diagonal_accumulation
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (x : ℝ) (hx : |x| < 1)
    (a : ℕ → ℤ) (ha : ∀ n, -1 ≤ a n ∧ a n ≤ 1) (hz : series a x = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y : ℝ, y ≠ x ∧ dist y x < ε ∧ |y| < 1 ∧
      ∃ b : ℕ → ℤ, (∀ n, -1 ≤ b n ∧ b n ≤ 1) ∧ series b y = 0 := by
  have hl := root_lower_bound series series_eq a ha x hx hz
  let δ := min ε (1-|x|) / 2
  have hδ : 0 < δ := div_pos (lt_min hε (sub_pos.mpr hx)) (by norm_num)
  have hδ₁ : δ < ε := by dsimp [δ]; linarith [min_le_left ε (1-|x|)]
  have hδ₂ : δ < 1-|x| := by dsimp [δ]; linarith [min_le_right ε (1-|x|)]
  let y := if 0 ≤ x then x + δ else x - δ
  have hy : |y| = |x| + δ := by
    by_cases hx' : 0 ≤ x
    · rw [show y = x+δ from if_pos hx', abs_of_nonneg (by linarith), abs_of_nonneg hx']
    · have hx'' := lt_of_not_ge hx'
      rw [show y = x-δ from if_neg hx', abs_of_neg (by linarith), abs_of_neg hx'']
      ring
  have hy' : |y| < 1 := by rw [hy]; linarith
  refine ⟨y,?_,?_,hy',diagonal_member series series_eq (by rw [hy]; linarith) hy'⟩
  · intro h
    rw [h] at hy
    linarith
  · rw [Real.dist_eq]
    by_cases hx' : 0 ≤ x
    · simpa [y,hx',abs_of_pos hδ] using hδ₁
    · simp only [y,if_neg hx']
      rw [show x-δ-x = -δ by ring, abs_neg, abs_of_pos hδ]
      exact hδ₁

end

end LocusApproximation


namespace OMA.R_arxiv_2411_06953_R1


/-- Handle distinct roots of the same sign when no witness changes sign at both roots. -/
def H1 : Prop :=
  let series := fun (a : ℕ → ℤ) (x : ℝ) => 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)
  ∀ p : ℝ × ℝ, |p.1| < 1 → |p.2| < 1 → p.1 ≠ p.2 → 0 < p.1 * p.2 →
    (∃ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) ∧ series a p.1 = 0 ∧ series a p.2 = 0) →
    (∀ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) → series a p.1 = 0 → series a p.2 = 0 →
      ¬ (∀ x ∈ ({p.1, p.2} : Set ℝ), ∀ δ > 0, ∃ l r : ℝ,
        |l-x| < δ ∧ |r-x| < δ ∧ l < r ∧ series a l * series a r < 0)) →
    ∀ ε : ℝ, 0 < ε → ∃ q : ℝ × ℝ, q ≠ p ∧ dist q p < ε ∧ |q.1| < 1 ∧ |q.2| < 1 ∧
      ∃ b : ℕ → ℤ, (∀ n, -1 ≤ b n ∧ b n ≤ 1) ∧ series b q.1 = 0 ∧ series b q.2 = 0

/-- Handle roots of opposite signs when no witness changes sign at both roots. -/
def H2 : Prop :=
  let series := fun (a : ℕ → ℤ) (x : ℝ) => 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)
  ∀ p : ℝ × ℝ, |p.1| < 1 → |p.2| < 1 → p.1 ≠ p.2 → p.1 * p.2 < 0 →
    (∃ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) ∧ series a p.1 = 0 ∧ series a p.2 = 0) →
    (∀ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) → series a p.1 = 0 → series a p.2 = 0 →
      ¬ (∀ x ∈ ({p.1, p.2} : Set ℝ), ∀ δ > 0, ∃ l r : ℝ,
        |l-x| < δ ∧ |r-x| < δ ∧ l < r ∧ series a l * series a r < 0)) →
    ∀ ε : ℝ, 0 < ε → ∃ q : ℝ × ℝ, q ≠ p ∧ dist q p < ε ∧ |q.1| < 1 ∧ |q.2| < 1 ∧
      ∃ b : ℕ → ℤ, (∀ n, -1 ≤ b n ∧ b n ≤ 1) ∧ series b q.1 = 0 ∧ series b q.2 = 0

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2411_06953.main := by
  intro h₁ h₂ p hp ε hε
  let series := fun (a : ℕ → ℤ) (x : ℝ) => 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)
  have hs (a : ℕ → ℤ) (x : ℝ) : series a x =
      1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1) := rfl
  change |p.1| < 1 ∧ |p.2| < 1 ∧
    ∃ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) ∧ series a p.1 = 0 ∧ series a p.2 = 0 at hp
  obtain ⟨hp₁,hp₂,a,ha,hza,hzb⟩ := hp
  have hp' : ∃ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) ∧ series a p.1 = 0 ∧ series a p.2 = 0 :=
    ⟨a,ha,hza,hzb⟩
  change ∃ q : ℝ × ℝ, (|q.1| < 1 ∧ |q.2| < 1 ∧
    ∃ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) ∧ series a q.1 = 0 ∧ series a q.2 = 0) ∧
    q ≠ p ∧ dist q p < ε
  suffices ∃ q : ℝ × ℝ, q ≠ p ∧ dist q p < ε ∧ |q.1| < 1 ∧ |q.2| < 1 ∧
      ∃ b : ℕ → ℤ, (∀ n, -1 ≤ b n ∧ b n ≤ 1) ∧ series b q.1 = 0 ∧ series b q.2 = 0 by
    obtain ⟨q,hne,hd,hq₁,hq₂,b,hb,hq₁z,hq₂z⟩ := this
    exact ⟨q,⟨hq₁,hq₂,b,hb,hq₁z,hq₂z⟩,hne,hd⟩
  by_cases hdiag : p.1 = p.2
  · obtain ⟨y,hy,hd,hy₁,b,hb,hyz⟩ :=
      LocusApproximation.diagonal_accumulation series hs p.1 hp₁ a ha hza ε hε
    refine ⟨(y,y),fun h => hy (congrArg Prod.fst h),?_,hy₁,hy₁,b,hb,hyz,hyz⟩
    simpa [Prod.dist_eq, ← hdiag] using hd
  by_cases hTrans : ∃ a : ℕ → ℤ,
      (∀ n, -1 ≤ a n ∧ a n ≤ 1) ∧ series a p.1 = 0 ∧ series a p.2 = 0 ∧
      (∀ x ∈ ({p.1, p.2} : Set ℝ), ∀ δ > 0, ∃ l r : ℝ,
        |l-x| < δ ∧ |r-x| < δ ∧ l < r ∧ series a l * series a r < 0)
  · obtain ⟨c,hc,hc₀,_,hcb⟩ := hTrans
    exact LocusApproximation.transverse_accumulation series hs p hp₁ hp₂ c hc hc₀ hcb ε hε
  · have hmul : p.1 * p.2 ≠ 0 := by
      apply mul_ne_zero
      · intro hz
        simp [hs,hz] at hza
      · intro hz
        simp [hs,hz] at hzb
    have hn (b : ℕ → ℤ) (hb : ∀ n, -1 ≤ b n ∧ b n ≤ 1)
        (h₁ : series b p.1 = 0) (h₂ : series b p.2 = 0) :
        ¬ (∀ x ∈ ({p.1, p.2} : Set ℝ), ∀ δ > 0, ∃ l r : ℝ,
          |l-x| < δ ∧ |r-x| < δ ∧ l < r ∧ series b l * series b r < 0) :=
      fun h => hTrans ⟨b,hb,h₁,h₂,h⟩
    rcases hmul.lt_or_gt with h | h
    · exact h₂ p hp₁ hp₂ hdiag h hp' hn ε hε
    · exact h₁ p hp₁ hp₂ hdiag h hp' hn ε hε

end OMA.R_arxiv_2411_06953_R1
