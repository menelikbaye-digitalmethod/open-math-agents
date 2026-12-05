import OMAStatements.S_oeis_a124380

/-! # Coefficients of the series in A124380 -/

namespace A124380
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

/-- The kth summand in the generating function. The factor indexed by zero is one. -/
def summand (k : ℕ) : ℕ⟦X⟧ := X^k * ∏ i ∈ range k, (1+C (i+1:ℕ)*X)

def a (n : ℕ) : ℕ := coeff n (∑ j ∈ range (n+1), summand j)

theorem original_summand (k : ℕ) :
    X^k * (∏ i ∈ range (k+1), (1+C i*X : ℕ⟦X⟧)) = summand k := by
  rw [prod_range_succ']
  simp [summand]

theorem stabilizes {n N : ℕ} (h : n+1≤N) :
    coeff n (∑ j ∈ range N,summand j) = a n := by
  induction N,h using Nat.le_induction with
  | base => rfl
  | succ N h ih =>
    rw [sum_range_succ,map_add,ih,summand,coeff_X_pow_mul']
    simp [show ¬N≤n by omega]

private def weight (s : Finset ℕ) := ∏ i ∈ s, (i+1)

private def contribution (n k : ℕ) := ∑ s ∈ (range k).powerset,
  if n=k+s.card then weight s else 0

private theorem expansion (n : ℕ) : a n = ∑ k ∈ range (n+1), contribution n k := by
  rw [a,map_sum]
  apply sum_congr rfl
  intro k hk
  rw [summand,prod_one_add,mul_sum,map_sum]
  apply sum_congr rfl
  intro s hs
  simp only [prod_mul_distrib,prod_const,← map_prod]
  change coeff n (X^k*(C (weight s)*X^s.card)) = _
  rw [show X^k*(C (weight s) * X^s.card) = C (weight s)*X^(k+s.card) by rw [pow_add]; ring,
    coeff_C_mul_X_pow]

/-- The middle factorial comes from choosing every one of the first floor(n/2) factors. -/
theorem bounds (n : ℕ) (hn : 1 ≤ n) :
    (n/2).factorial ≤ a n ∧ a n ≤ (n+1)*2^n*n^(n/2) := by
  rw [expansion]
  let k := n/2
  let j := n-k
  have hk : k≤j := by dsimp [j,k]; omega
  have hj : j≤n := Nat.sub_le _ _
  have hmem : range k ∈ (range j).powerset := mem_powerset.mpr (range_mono hk)
  have hjmem : j∈range (n+1) := by simp only [mem_range]; omega
  have hnj : n=j+k := by dsimp [j,k]; omega
  constructor
  · have hinner := Finset.single_le_sum (f := fun s : Finset ℕ =>
        if n=j+s.card then weight s else 0) (fun _ _ => Nat.zero_le _) hmem
    have houter := Finset.single_le_sum (f := contribution n) (fun _ _ => Nat.zero_le _) hjmem
    apply le_trans ?_ houter
    simpa only [contribution,weight,card_range,if_pos hnj,prod_range_add_one_eq_factorial] using hinner
  · calc
      _ ≤ ∑ _k ∈ range (n+1), 2^n*n^(n/2) := by
        apply sum_le_sum
        intro j hj
        have hjn : j≤n := by simpa using hj
        calc
          contribution n j ≤ ∑ _s ∈ (range j).powerset, n^(n/2) := by
            apply sum_le_sum
            intro s hs
            split_ifs with he
            · have hsub := mem_powerset.mp hs
              have hc : s.card≤j := by simpa using card_le_card hsub
              have hc' : s.card≤n/2 := by omega
              calc
                weight s ≤ ∏ _i ∈ s,n := by
                  apply prod_le_prod'
                  intro i hi
                  have := mem_range.mp (hsub hi)
                  omega
                _ = n^s.card := prod_const _
                _ ≤ _ := Nat.pow_le_pow_right hn hc'
            · exact Nat.zero_le _
          _ = 2^j*n^(n/2) := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hjn)
      _ = _ := by simp [mul_assoc]

end
end A124380

/-! # Kotesovec’s logarithmic asymptotic for A124380 -/

namespace A124380
open Filter Asymptotics
open scoped Topology Asymptotics
noncomputable section

def mainTerm (n : ℕ) : ℝ := n*Real.log n/2-n*(1+Real.log 2)/2

/-- An elementary lower bound follows by summing k log(1+1/k) ≤ 1. -/
private theorem factorial_lower (k : ℕ) (hk : 1 ≤ k) :
    (k:ℝ)*Real.log k-k ≤ Real.log (k.factorial:ℝ) := by
  induction k,hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
    have hq : 0<(k:ℝ)+1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h hp.le
    have hc : (k:ℝ)*(((k:ℝ)+1)/k-1)=1 := by field_simp; ring
    rw [hc] at h'
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Real.log_mul hq.ne' (by positivity)]
    linarith only [ih,h']

private theorem estimate (n : ℕ) (hn : 4 ≤ n) :
    mainTerm n - 4*n ≤ Real.log (a n) ∧ Real.log (a n) ≤ mainTerm n + 4*n := by
  let k := n/2
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hk' : k ≤ n := by dsimp [k]; omega
  have hkn₁ : 2*k ≤ n := by dsimp [k]; omega
  have hkn₂ : n ≤ 2*k+1 := by dsimp [k]; omega
  have hk₁ : (2:ℝ)*k ≤ n := by exact_mod_cast hkn₁
  have hk₂ : (n:ℝ) ≤ 2*k+1 := by exact_mod_cast hkn₂
  have hk₃ : (1:ℝ)≤k := by exact_mod_cast hk
  have hnreal : (4:ℝ)≤n := by exact_mod_cast hn
  have hnpos : (0:ℝ)<n := by linarith
  have hkpos : (0:ℝ)<k := by linarith
  have hlogn : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by linarith)
  have hlogk : 0 ≤ Real.log (k:ℝ) := Real.log_nonneg hk₃
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2' : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hlog4 : Real.log 4 ≤ 3 := by linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]
  have hlogn' : Real.log (n:ℝ) ≤ n-1 := Real.log_le_sub_one_of_pos hnpos
  have hlognk : Real.log n - 3 ≤ Real.log k := by
    have hx : Real.log ((n:ℝ)/4) ≤ Real.log k := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_div hnpos.ne' (by norm_num)] at hx
    linarith
  obtain ⟨hl,hu⟩ := bounds n (by omega)
  have hL : (k.factorial:ℝ)≤(a n:ℝ) := by exact_mod_cast hl
  have hU : (a n:ℝ)≤((n:ℝ)+1)*2^n*(n:ℝ)^k := by exact_mod_cast hu
  have hf : (0:ℝ)<k.factorial := by exact_mod_cast Nat.factorial_pos k
  have logl := Real.log_le_log hf hL
  have logu := Real.log_le_log (lt_of_lt_of_le hf hL) hU
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at logu
  have l1 : Real.log ((n:ℝ)+1) ≤ n := by simpa using Real.log_le_sub_one_of_pos (show 0<(n:ℝ)+1 by positivity)
  have st := factorial_lower k hk
  dsimp only [mainTerm]
  constructor
  · linarith only [st,logl,hk₁,hlogn',hnreal,mul_le_mul_of_nonneg_left hlognk hkpos.le,
      mul_le_mul_of_nonneg_right hk₂ hlogn, mul_nonneg hnpos.le hlog2]
  · linarith only [logu,l1,hnreal,mul_le_mul_of_nonneg_right hk₁ hlogn,mul_le_mul_of_nonneg_left hlog2' hnpos.le]

/-- The quotient converges even after including the linear term specified in the conjecture. -/
theorem ratio_limit : Tendsto (fun n : ℕ => Real.log (a n)/mainTerm n) atTop (𝓝 1) := by
  let d := fun n : ℕ => Real.log (n:ℝ)-(1+Real.log 2)
  have hd : Tendsto d atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (eventually_ge_atTop (b+(1+Real.log 2)))] with n hn
    dsimp only [d]
    linarith
  have he : Tendsto (fun n => 8/d n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  have low : Tendsto (fun n => 1-8/d n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub he
  have high : Tendsto (fun n => 1+8/d n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add he
  have both : ∀ᶠ n in atTop, 1-8/d n ≤ Real.log (a n)/mainTerm n ∧
      Real.log (a n)/mainTerm n ≤ 1+8/d n := by
    filter_upwards [eventually_ge_atTop 4, hd.eventually (eventually_gt_atTop 0)] with n hn hdn
    have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have heq : mainTerm n=(n:ℝ)*d n/2 := by dsimp [mainTerm,d]; ring
    have hpos : 0<mainTerm n := heq ▸ by positivity
    rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
    obtain ⟨hl,hu⟩ := estimate n hn
    constructor
    · calc
        (1-8/d n)*mainTerm n = mainTerm n-4*n := by rw [heq]; field_simp [hdn.ne']; ring
        _ ≤ _ := hl
    · calc
        _ ≤ mainTerm n+4*n := hu
        _ = (1+8/d n)*mainTerm n := by rw [heq]; field_simp [hdn.ne']; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)

theorem asymptotic : (fun n : ℕ => Real.log (a n)) ~[atTop] mainTerm :=
  isEquivalent_of_tendsto_one ratio_limit

end
end A124380

/-! # The original infinite generating series for A124380 -/

namespace A124380
open PowerSeries Filter Finset
open scoped PowerSeries PowerSeries.WithPiTopology Topology Asymptotics
noncomputable section

def series : ℕ⟦X⟧ := ∑' j : ℕ, X^j * ∏ i ∈ range (j+1), (1+C i*X : ℕ⟦X⟧)

theorem summable : Summable summand := by
  apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro b
  filter_upwards [eventually_gt_atTop b] with k hk
  have h : (b:ℕ∞)<(k:ℕ∞) := by exact_mod_cast hk
  refine lt_of_lt_of_le h ?_
  rw [summand, ← order_X_pow (R := ℕ) k]
  exact le_trans le_self_add (le_order_mul _ _)

theorem coeff_series (n : ℕ) : coeff n series=a n := by
  have ht := summable.hasSum.tendsto_sum_nat
  have hc := (WithPiTopology.continuous_coeff ℕ n).continuousAt.tendsto.comp ht
  have he : Tendsto (fun N => coeff n (∑ j ∈ range N,summand j)) atTop (𝓝 (a n)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (n+1)] with N hN using (stabilizes hN).symm)
  have eq : series=∑' j, summand j := by simp only [series,original_summand]
  rw [eq]
  exact tendsto_nhds_unique hc he

/-- Kotesovec's logarithmic asymptotic for the coefficients of the original infinite sum. -/
theorem series_asymptotic : (fun n : ℕ => Real.log ((coeff n series : ℕ):ℝ)) ~[atTop]
    (fun n : ℕ => n*Real.log n/2-n*(1+Real.log 2)/2) := by
  change (fun n : ℕ => Real.log ((coeff n series : ℕ):ℝ)) ~[atTop] mainTerm
  simpa only [coeff_series] using asymptotic

end
end A124380

theorem OMA.solution : type_of% @OMA.S_oeis_a124380.main :=
  A124380.series_asymptotic
