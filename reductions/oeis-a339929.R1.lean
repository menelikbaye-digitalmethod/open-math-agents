import OMAStatements.S_oeis_a339929

namespace OMA.R_oeis_a339929_R1
open OMA.S_oeis_a339929 Filter Topology

/-- The index of a referenced entry escapes every finite initial part of the table. -/
def H1 : Prop := ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B ≤ n-1-a n^2-1+1

/-- Consecutive tree depths have small relative changes whenever both are large. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ n : ℕ, B ≤ a n → B ≤ a (n+1) →
    |(a (n+1) : ℝ) / a n - 1| ≤ ε

section

private lemma table_len (n : ℕ) : (table n).length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table,extend,ih]

private lemma entry (s t i : ℕ) (hst : s ≤ t) (hi : i < s+2) :
    (table t).getD i 0 = (table s).getD i 0 := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    change ((table t) ++ [_]).getD i 0 = _
    rw [List.getD_append _ _ _ _ (by rw [table_len]; omega), ih]

private lemma last_at (j : ℕ) : (table j).getLastD 0 = a (j+2) := by
  unfold a
  rw [entry j (j+2) (j+2-1) (by omega) (by omega)]
  have hlen := table_len j
  cases h : table j with
  | nil => simp [h] at hlen
  | cons x xs =>
    simp [h] at hlen
    rw [show j+2-1 = xs.length by omega]
    simp [List.getD_eq_getElem?_getD, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]

/-- The saturated parent index is at least one. The source stores a(1) at index zero. -/
private def parent (n : ℕ) := n-1-a n^2-1+1

private lemma back (n : ℕ) (hn : 2 ≤ n) : a (n+1) = a (parent n)+1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  let i := 2+j-1-a (2+j)^2-1
  have hi : i < j+2 := by dsimp [i]; omega
  have hp : parent (2+j) = i+1 := rfl
  have ia : a (i+1) = (table j).getD i 0 := by
    unfold a
    simp only [Nat.add_sub_cancel]
    rcases le_total (i+1) j with h | h
    · exact (entry (i+1) j i h (by omega)).symm
    · exact entry j (i+1) i h hi
  rw [hp,ia]
  unfold a
  rw [entry (j+1) (2+j+1) (2+j+1-1) (by omega) (by omega)]
  change ((table j) ++ [_]).getD (2+j+1-1) 0 = _
  rw [List.getD_append_right _ _ _ _ (by rw [table_len]; omega),table_len]
  simp only [show 2+j+1-1-(j+2)=0 by omega, List.getD_cons_zero]
  rw [last_at, show j+2=2+j by omega]

/-- Even without assuming any growth rate, the depth cannot stay bounded on a tail.
A bounded delay would force the parent index to escape to infinity, and then the
recurrence would force the lower bound on every sufficiently late depth up by one. -/
lemma unbounded_depth : ∀ B N : ℕ, ∃ n ≥ N, B ≤ a n := by
  intro B N
  by_contra! h
  have hp : Tendsto parent atTop atTop := by
    apply tendsto_atTop.2
    intro K
    filter_upwards [eventually_ge_atTop (N+K+B^2+3)] with n hn
    have hd := h n (by omega)
    have hsq : a n ^ 2 ≤ B ^ 2 := by gcongr
    unfold parent
    omega
  have grows (b : ℕ) : ∀ᶠ n in atTop, b ≤ a n := by
    induction b with
    | zero => exact Eventually.of_forall fun n => Nat.zero_le _
    | succ b ih =>
      obtain ⟨M,hM⟩ := eventually_atTop.1 (hp.eventually ih)
      filter_upwards [eventually_ge_atTop (M+3)] with n hn
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [back j (by omega)]
      have := hM j (by omega)
      omega
  obtain ⟨n,hn⟩ := (eventually_atTop.1 (grows B))
  exact (h (max n N) (le_max_right _ _)).not_ge (hn _ (le_max_left _ _))

private lemma escape (smooth : Tendsto (fun n : ℕ => (a (n+1) : ℝ) / a n) atTop (𝓝 1)) : Tendsto a atTop atTop := by
  apply tendsto_atTop.2
  intro K
  let c : ℝ := (K : ℝ) / (K+1)
  have hc : c < 1 := (div_lt_one (by positivity)).2 (by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (smooth.eventually_const_lt hc)
  obtain ⟨n,hn,hh⟩ := unbounded_depth (K+1) N
  apply eventually_atTop.2
  refine ⟨n, fun m hm => ?_⟩
  suffices K+1 ≤ a m by omega
  induction m, hm using Nat.le_induction with
  | base => exact hh
  | succ m hm ih =>
    have hr := hN m (by omega)
    have hp : 0 < (a m : ℝ) := by exact_mod_cast (by omega : 0 < a m)
    have hmul := (lt_div_iff₀ hp).mp hr
    have hle : c*((K:ℝ)+1) ≤ c*a m := by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast ih) (by dsimp [c]; positivity)
    have hid : c*((K:ℝ)+1) = K := by dsimp [c]; field_simp
    rw [hid] at hle
    exact_mod_cast (hle.trans_lt hmul : (K:ℝ) < a (m+1))

/-- A local error bound along descending edges accumulates in proportion to the
sum of their lengths. On a path to the root these lengths telescope. -/
private lemma tree_limit (F : ℕ → ℝ) (p : ℕ → ℕ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, p n < n ∧
      |(F n - F (p n)) - ((n : ℝ) - p n)| ≤ ε*((n : ℝ) - p n)) :
    Tendsto (fun n : ℕ => F n / n) atTop (𝓝 1) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h (ε/2) (by positivity))
  let C := ∑ j ∈ Finset.range N, |F j - (j:ℝ)|
  have hb (n : ℕ) : |F n - (n:ℝ)| ≤ C + ε/2*n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < N
      · have hle : |F n - (n:ℝ)| ≤ C :=
          Finset.single_le_sum (f := fun j : ℕ => |F j - (j:ℝ)|)
            (fun i _ => abs_nonneg _) (Finset.mem_range.mpr hn)
        linarith [show 0 ≤ ε/2*(n:ℝ) by positivity]
      · obtain ⟨hp,he⟩ := hN n (by omega)
        have hold := ih _ hp
        calc
          _ = |((F n - F (p n))-((n:ℝ)-p n)) + (F (p n)-p n)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
          _ ≤ C + ε/2*n := by linarith
  have hc : Tendsto (fun n : ℕ => C / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (hc.eventually_lt_const (by linarith : 0 < ε/2))
  refine ⟨J+1, fun n hn => ?_⟩
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hj := (div_lt_iff₀ hp).mp (hJ n (by omega))
  rw [Real.dist_eq, show F n / (n:ℝ) - 1 = (F n - n)/n by field_simp, abs_div, abs_of_pos hp]
  apply (div_lt_iff₀ hp).2
  linarith [hb n]

private lemma local_rate (smooth : Tendsto (fun n : ℕ => (a (n+1) : ℝ) / a n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ =>
      ((a (n+1) : ℝ)^2 - a (n+1) + 1/3) / ((a n : ℝ)^2 + 2)) atTop (𝓝 1) := by
  let r (n : ℕ) : ℝ := (a (n+1) : ℝ) / a n
  let u (n : ℕ) : ℝ := 1 / a n
  have hr : Tendsto r atTop (𝓝 1) := smooth
  have hu : Tendsto u atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (escape smooth))
  have hh := (((hr.pow 2).sub (hr.mul hu)).add ((hu.pow 2).div_const 3)).div
    (tendsto_const_nhds (x := (1:ℝ)) |>.add ((hu.pow 2).const_mul 2)) (by norm_num)
  have he : (fun n => ((r n)^2 - r n*u n + (u n)^2/3)/(1+2*(u n)^2))
      =ᶠ[atTop] (fun n => ((a (n+1) : ℝ)^2 - a (n+1) + 1/3)/((a n : ℝ)^2+2)) := by
    filter_upwards [(escape smooth).eventually_ge_atTop 1] with n hn
    have h₀ : (a n : ℝ) ≠ 0 := by positivity
    dsimp only [r,u]
    field_simp
  apply Tendsto.congr' he
  simpa [Pi.div_def,Pi.mul_def] using hh

/-- Smooth consecutive depths alone force the cubic growth law. -/
lemma growth_of_smooth (smooth : Tendsto (fun n : ℕ => (a (n+1) : ℝ) / a n) atTop (𝓝 1)) :
    type_of% @OMA.S_oeis_a339929.main := by
  let F (n : ℕ) := (a n : ℝ)^3 / 3
  let p (n : ℕ) := parent (n-1)
  have loc := local_rate smooth
  have cube := tree_limit F p (by
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 loc ε hε
    obtain ⟨M,hM⟩ := eventually_atTop.1 ((escape smooth).eventually_ge_atTop 2)
    filter_upwards [eventually_ge_atTop (N+M+4)] with m hm
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have h2 : 2 ≤ n := by omega
    have hb := back n h2
    have depth := hM (n+1) (by omega)
    have notFirst : 1 < parent n := by
      have h₁ : a 1 = 0 := by decide
      by_contra! hh
      have hpos : 1 ≤ parent n := by unfold parent; omega
      rw [show parent n=1 by omega,h₁] at hb
      omega
    have edge : n+1 = parent n + (a n)^2 + 2 := by unfold parent at *; omega
    have edgeR : ((n:ℝ)+1) - parent n = (a n : ℝ)^2+2 := by
      exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (show n+1 = (a n)^2+2+parent n by omega))
    have hcube : F (n+1) - F (parent n) = (a (n+1) : ℝ)^2 - a (n+1) + 1/3 := by
      dsimp [F]
      rw [hb, Nat.cast_add, Nat.cast_one]
      ring
    change parent n < n+1 ∧ _
    refine ⟨by omega, ?_⟩
    change |(F (n+1)-F (parent n))-((↑(n+1) : ℝ)-parent n)| ≤ ε*((↑(n+1) : ℝ)-parent n)
    simp only [Nat.cast_add, Nat.cast_one, edgeR, hcube]
    have hd : 0 < (a n : ℝ)^2+2 := by positivity
    have h := hN n (by omega)
    rw [Real.dist_eq, div_sub_one hd.ne', abs_div, abs_of_pos hd] at h
    exact ((div_lt_iff₀ hd).mp h).le)
  have hroot := (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).continuousAt.tendsto.comp cube
  apply Asymptotics.isEquivalent_of_tendsto_one
  have he : (fun n : ℕ => (F n / n) ^ (1/3 : ℝ)) =ᶠ[atTop]
      (fun n : ℕ => (a n : ℝ)/((3*(n:ℝ))^(1/3 : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hf : F n / n = (a n : ℝ)^3/(3*(n:ℝ)) := by dsimp [F]; ring
    rw [hf,Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity)]
    norm_num
  apply Tendsto.congr' he
  simpa [Function.comp_def] using hroot

private lemma deep_of_parent (h : H1) : Tendsto a atTop atTop := by
  have hp : Tendsto parent atTop atTop := tendsto_atTop.2 fun B => eventually_atTop.2 (h B)
  apply tendsto_atTop.2
  intro B
  induction B with
  | zero => exact Eventually.of_forall fun n => Nat.zero_le _
  | succ B ih =>
    obtain ⟨M,hM⟩ := eventually_atTop.1 (hp.eventually ih)
    filter_upwards [eventually_ge_atTop (M+3)] with n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [back j (by omega)]
    have := hM j (by omega)
    omega

/-- Conversely the proposed cube-root asymptotic implies smoothness, since its
comparison function changes by a factor tending to one in a single step. -/
lemma smooth_of_growth (hg : type_of% @OMA.S_oeis_a339929.main) :
    Tendsto (fun n : ℕ => (a (n+1) : ℝ)/a n) atTop (𝓝 1) := by
  let b (n : ℕ) := (3*(n:ℝ))^(1/3 : ℝ)
  have bp (n : ℕ) (hn : 0 < n) : 0 < b n := by dsimp [b]; positivity
  have pos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_ge_atTop 1
  have h : Tendsto (fun n : ℕ => (a n : ℝ)/b n) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (pos.mono fun n hn => (bp n hn).ne')).mp hg
  have hr : Tendsto (fun n : ℕ => 1 + 1/(n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hb : Tendsto (fun n : ℕ => b (n+1)/b n) atTop (𝓝 1) := by
    have hh := (Real.continuous_rpow_const (by norm_num : 0 ≤ (1/3 : ℝ))).continuousAt.tendsto.comp hr
    have eq : (fun n : ℕ => (1+1/(n:ℝ))^(1/3 : ℝ)) =ᶠ[atTop] fun n => b (n+1)/b n := by
      filter_upwards [pos] with n hn
      have hn' : (n:ℝ) ≠ 0 := by positivity
      dsimp [b]
      rw [← Real.div_rpow (by positivity) (by positivity), Nat.cast_add, Nat.cast_one]
      congr 1
      field_simp
    apply Tendsto.congr' eq
    simpa [Function.comp_def] using hh
  have hz := ((h.comp (tendsto_add_atTop_nat 1)).div h (by norm_num)).mul hb
  have eq : (fun n : ℕ => ((a (n+1) : ℝ)/b (n+1))/((a n : ℝ)/b n)*(b (n+1)/b n))
      =ᶠ[atTop] fun n => (a (n+1) : ℝ) / a n := by
    filter_upwards [pos] with n hn
    have h₀ := (bp n hn).ne'
    have h₁ := (bp (n+1) (by omega)).ne'
    by_cases ha : a n = 0
    · simp [ha]
    · have ha' : (a n : ℝ) ≠ 0 := by exact_mod_cast ha
      field_simp
  apply Tendsto.congr' eq
  simpa [Function.comp_def, Pi.div_def, Pi.mul_def] using hz

/-- The two conditions on tree depths and reference indices are also necessary. -/
lemma conditions_of_growth (hg : type_of% @OMA.S_oeis_a339929.main) : H1 ∧ H2 := by
  have hs := smooth_of_growth hg
  have esc := escape hs
  constructor
  · intro B
    let K := (Finset.range B).sup a
    obtain ⟨N,hN⟩ := eventually_atTop.1 (esc.eventually_ge_atTop (K+2))
    refine ⟨N+2, fun n hn => ?_⟩
    change B ≤ parent n
    by_contra! hlt
    have hbound : a (parent n) ≤ K := Finset.le_sup (f := a) (Finset.mem_range.mpr hlt)
    have := hN (n+1) (by omega)
    have := back n (by omega)
    omega
  · intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 hs ε hε
    refine ⟨(Finset.range N).sup a + 1, fun n hn _ => ?_⟩
    have late : N ≤ n := by
      by_contra! hlt
      have := Finset.le_sup (f := a) (Finset.mem_range.mpr hlt)
      omega
    exact (hN n late).le

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339929.main := by
  intro parents adjacent
  apply growth_of_smooth
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨B,hB⟩ := adjacent (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((deep_of_parent parents).eventually_ge_atTop B)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact (hB n (hN _ hn) (hN _ (by omega))).trans_lt (by linarith)

end
end OMA.R_oeis_a339929_R1
