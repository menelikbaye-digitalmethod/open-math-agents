import OMAStatements.S_oeis_a216275

/-! The golden ratio limit is equivalent to unboundedness of the orbit and
asymptotically negligible smaller Goldbach summands on its large values. -/
namespace OMA.R_oeis_a216275_R1
open OMA.S_oeis_a216275 Filter Topology

/-- Arbitrarily late terms reach every height. -/
def H1 : Prop := ∀ B N : ℕ, ∃ n ≥ N, B ≤ a n

/-- At large values visited by the recurrence, the maximal Goldbach prime
accounts for arbitrarily close to the whole value. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ n : ℕ, B ≤ a n →
    (1 - ε) * (a n : ℝ) ≤ g (a n)

lemma gle (x : ℕ) : g x ≤ x := by
  unfold g
  by_cases h : {p : ℕ | p.Prime ∧ p < x ∧ (x-p).Prime}.Nonempty
  · exact csSup_le h fun _ hp => hp.2.1.le
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

private lemma rec_eq (n : ℕ) (h : 1 ≤ n) :
    a (n+2) = g (a (n+1)) + g (a n) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rfl

/-- Two successive terms above a threshold stay above it as soon as each
large term contributes at least half its size. A single sufficiently high
term supplies the initial pair. -/
private lemma escape (large : H1) (short : H2) : Tendsto a atTop atTop := by
  obtain ⟨B,hB⟩ := short (1/2) (by norm_num)
  have half (i : ℕ) (hi : B ≤ a i) : a i ≤ 2*g (a i) := by
    have h := hB i hi
    exact_mod_cast (show (a i : ℝ) ≤ 2*(g (a i) : ℝ) by linarith)
  apply tendsto_atTop.2
  intro K
  let T := max K B
  obtain ⟨n,hn,hpeak⟩ := large (2*T) 2
  have hTb : B ≤ T := le_max_right _ _
  have hstart : T ≤ a n := by omega
  have hnext : T ≤ a (n+1) := by
    have hg := half n (by omega)
    have he := rec_eq (n-1) (by omega)
    rw [show n-1+2=n+1 by omega, show n-1+1=n by omega] at he
    omega
  have stay (j : ℕ) : T ≤ a (n+j) ∧ T ≤ a (n+j+1) := by
    induction j with
    | zero => simpa using And.intro hstart hnext
    | succ j ih =>
      obtain ⟨h0,h1⟩ := ih
      refine ⟨h1, ?_⟩
      have e := rec_eq (n+j) (by omega)
      have h := half (n+j) (by omega)
      have k := half (n+j+1) (by omega)
      change T ≤ a (n+j+2)
      omega
  apply eventually_atTop.2
  refine ⟨n, fun m hm => ?_⟩
  have h := (stay (m-n)).1
  rw [Nat.add_sub_of_le hm] at h
  exact le_trans (le_max_left K B) h

/-- Vanishing additive perturbations of a strict linear contraction. -/
private lemma contract (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, e (n+1) ≤ (9/10)*e n + δ) :
    Tendsto e atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h (ε/20) (by positivity))
  have bound (j : ℕ) : e (N+j) ≤ (9/10:ℝ)^j * e N + ε/2 := by
    induction j with
    | zero => simp; positivity
    | succ j ih =>
      have hj := hN (N+j) (by omega)
      rw [pow_succ]
      change e (N+j+1) ≤ _
      nlinarith
  have lim : Tendsto (fun j : ℕ => (9/10:ℝ)^j * e N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (9/10:ℝ)) (by norm_num)).mul_const (e N)
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (lim.eventually_lt_const (by linarith : 0 < ε/2))
  refine ⟨N+J, fun m hm => ?_⟩
  have h₁ := hJ (m-N) (by omega)
  have h₂ := bound (m-N)
  rw [Nat.add_sub_of_le (by omega : N ≤ m)] at h₂
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (he m)]
  linarith

private lemma ratio_bound (r x y φ δ : ℝ) (hr : 3/4 ≤ r)
    (hφ : 3/2 < φ) (hsq : φ^2=φ+1) (hx : |x-1| ≤ δ/4) (hy : |y-1| ≤ δ/4) :
    |y+x/r-φ| ≤ (9/10)*|r-φ| +δ := by
  have hr0 : 0 < r := by linarith
  have hφ0 : 0 < φ := by linarith
  have hden : 1/(r*φ) ≤ 9/10 := by
    apply (div_le_iff₀ (mul_pos hr0 hφ0)).2
    have hprod := mul_le_mul_of_nonneg_right hr hφ0.le
    nlinarith
  have hinv : 1/r ≤ 2 := (div_le_iff₀ hr0).2 (by linarith)
  have hid : y+x/r-φ = ((y-1)+(x-1)/r) - (r-φ)/(r*φ) := by
    field_simp
    nlinarith [congrArg (fun z : ℝ => r*z) hsq]
  rw [hid]
  calc
    _ ≤ (|(y-1)+(x-1)/r| + |(r-φ)/(r*φ)|) := abs_sub _ _
    _ ≤ (|y-1| + |(x-1)/r|) + |(r-φ)/(r*φ)| := by gcongr; exact abs_add_le _ _
    _ = |y-1| + |x-1| * (1/r) + |r-φ| * (1/(r*φ)) := by
      rw [abs_div, abs_div, abs_of_pos hr0, abs_of_pos (mul_pos hr0 hφ0)]
      ring
    _ ≤ |y-1| + |x-1| *2 + |r-φ| *(9/10) := by gcongr
    _ ≤ _ := by linarith [abs_nonneg (x-1)]

/-- Both arithmetic conditions are necessary. In particular, the relative
deficit of one summand is bounded by the total deficit over two terms. -/
lemma arithmetic_conditions_of_limit (h : Tendsto
    (fun n : ℕ => (a (n+1) : ℝ) / a n) atTop (𝓝 Real.goldenRatio)) : H1 ∧ H2 := by
  let r (n : ℕ) : ℝ := (a (n+1) : ℝ) / a n
  change Tendsto r _ _ at h
  have inc : ∀ᶠ n in atTop, 1 < r n := h.eventually_const_lt Real.one_lt_goldenRatio
  have pos : ∀ᶠ n in atTop, 0 < a n := by
    filter_upwards [inc] with n hn
    by_contra! hz
    simp [r, show a n = 0 by omega] at hn
    norm_num at hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 (inc.and pos)
  have grows (j : ℕ) : j ≤ a (N+j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      obtain ⟨hr,hp⟩ := hN (N+j) (by omega)
      have hp' : (0:ℝ) < a (N+j) := by exact_mod_cast hp
      have hr' := (lt_div_iff₀ hp').mp hr
      have gt : a (N+j) < a (N+j+1) := by exact_mod_cast (by simpa using hr' : (a (N+j) : ℝ) < a (N+j+1))
      change j+1 ≤ a (N+j+1)
      omega
  constructor
  · intro B M
    exact ⟨N+(B+M),by omega,le_trans (by omega : B ≤ B+M) (grows _)⟩
  · intro ε hε
    have hdef : Tendsto (fun n => 1 + r n - r (n+1)*r n) atTop (𝓝 0) := by
      have hx := (tendsto_const_nhds (x := (1:ℝ)) |>.add h).sub ((h.comp (tendsto_add_atTop_nat 1)).mul h)
      have hz : 1+Real.goldenRatio-Real.goldenRatio*Real.goldenRatio = 0 := by nlinarith [Real.goldenRatio_sq]
      simpa [Function.comp_def,hz] using hx
    obtain ⟨J,hJ⟩ := eventually_atTop.1 ((hdef.eventually_lt_const hε).and
      (pos.and (((tendsto_add_atTop_nat 1).eventually pos).and (eventually_ge_atTop 1))))
    refine ⟨(Finset.range J).sup a + 1, ?_⟩
    intro n hn
    have late : J ≤ n := by
      by_contra! hlt
      have := Finset.le_sup (f := a) (Finset.mem_range.mpr hlt)
      omega
    obtain ⟨hd,hp,hq,h1⟩ := hJ n late
    have hp' : (a n : ℝ) ≠ 0 := by positivity
    have hq' : (a (n+1) : ℝ) ≠ 0 := by positivity
    have hid : (1+r n-r (n+1)*r n) * (a n : ℝ) =
        (a n : ℝ) + a (n+1) - a (n+2) := by
      dsimp [r]; field_simp <;> ring
    have hh := mul_le_mul_of_nonneg_right hd.le (show 0 ≤ (a n : ℝ) by positivity)
    rw [hid,rec_eq n h1,Nat.cast_add] at hh
    have hle : (g (a (n+1)) : ℝ) ≤ a (n+1) := by exact_mod_cast gle (a (n+1))
    linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a216275.main := by
  intro large short
  have esc := escape large short
  let w (n : ℕ) : ℝ := (g (a n) : ℝ) / a n
  let r (n : ℕ) : ℝ := (a (n+1) : ℝ) / a n
  have pos : ∀ᶠ n in atTop, 0 < a n := esc.eventually_ge_atTop 1
  have near (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, |w n-1| ≤ η := by
    obtain ⟨B,hB⟩ := short η hη
    filter_upwards [pos, esc.eventually_ge_atTop B] with n hn hnB
    have hn' : 0 < (a n : ℝ) := by exact_mod_cast hn
    have lo : 1-η ≤ w n := (le_div_iff₀ hn').2 (hB n hnB)
    have hi : w n ≤ 1 := (div_le_iff₀ hn').2 (by simpa using (show (g (a n) : ℝ) ≤ (a n : ℝ) by exact_mod_cast gle (a n)))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have lower : ∀ᶠ n in atTop, 3/4 ≤ r n := by
    filter_upwards [near (1/4) (by norm_num), pos, eventually_ge_atTop 2] with n hn hp h2
    have hrec := rec_eq (n-1) (by omega)
    rw [show n-1+2=n+1 by omega, show n-1+1=n by omega] at hrec
    have hwr : w n ≤ r n := by
      apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ (a n : ℝ))
      exact_mod_cast (show g (a n) ≤ a (n+1) by omega)
    linarith [(abs_le.mp hn).1]
  have φbig : 3/2 < Real.goldenRatio := by
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio,
      mul_nonneg (sub_nonneg.mpr (le_of_lt Real.one_lt_goldenRatio)) (by norm_num : (0:ℝ) ≤ 1)]
  have clos := contract (fun n => |r n - Real.goldenRatio|) (fun n => abs_nonneg _) (by
    intro δ hδ
    have hh := near (δ/4) (by positivity)
    filter_upwards [hh,(tendsto_add_atTop_nat 1).eventually hh,lower,pos,
      (tendsto_add_atTop_nat 1).eventually pos,eventually_ge_atTop 1] with n h₁ h₂ hr hp hq hn
    have e : r (n+1) = w (n+1) + w n / r n := by
      dsimp only [w,r]
      have hp' : (a n : ℝ) ≠ 0 := by positivity
      have hq' : (a (n+1) : ℝ) ≠ 0 := by positivity
      rw [show n+1+1=n+2 by omega, rec_eq n hn, Nat.cast_add]
      field_simp
    rw [e]
    exact ratio_bound _ _ _ _ _ hr φbig Real.goldenRatio_sq h₁ h₂)
  exact (tendsto_iff_dist_tendsto_zero).2 (by simpa [Real.dist_eq] using clos)

end OMA.R_oeis_a216275_R1
