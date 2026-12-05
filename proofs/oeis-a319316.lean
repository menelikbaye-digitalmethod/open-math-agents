import OMAStatements.S_oeis_a319316

namespace OMA.S_oeis_a319316.Proof

open Filter Topology Finset

private def digitsum (b n : ℕ) := (Nat.digits b n).sum

private theorem block_sum (f : ℕ → ℝ) (m b : ℕ) :
    (∑ n ∈ range (m*b),f n)=∑ q ∈ range m, ∑ d ∈ range b,f (q*b+d) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]

private theorem digit_append {b d : ℕ} (hb : 1 < b) (q : ℕ) (hd : d < b) :
    digitsum b (q*b+d)=digitsum b q+d := by
  by_cases h : d ≠ 0 ∨ q ≠ 0
  · simp only [digitsum,show q*b+d=d+b*q by ring,Nat.digits_add b hb d q hd h,List.sum_cons,add_comm]
  · push Not at h
    simp [h.1,h.2,digitsum]

/-- The digit-sum generating polynomial evaluated at a real weight. -/
private theorem digit_moment {b : ℕ} (hb : 1 < b) (w : ℝ) (l : ℕ) :
    (∑ n ∈ range (b^l), w^(digitsum b n))=(∑ d ∈ range b, w^d)^l := by
  induction l with
  | zero => simp [digitsum]
  | succ l ih =>
    rw [pow_succ b,block_sum,pow_succ]
    simp_rw [Finset.sum_congr rfl (fun d hd => congrArg (fun e => w^e)
      (digit_append hb _ (Finset.mem_range.1 hd)))]
    simp_rw [pow_add,← Finset.mul_sum,← Finset.sum_mul,ih]

private theorem weight_bound {b l N : ℕ} {w t : ℝ} (hb : 1 < b) (hw : 0 ≤ w) (hN : N ≤ b^l)
    (P : ℕ → Prop) [DecidablePred P] (hp : ∀ n, P n → t ≤ w^(digitsum b n)) :
    (((range N).filter P).card:ℝ)*t ≤ (∑ d ∈ range b,w^d)^l := by
  rw [← digit_moment hb w l,← nsmul_eq_mul,← Finset.sum_const]
  apply le_trans (Finset.sum_le_sum (fun n hn => hp n (Finset.mem_filter.1 hn).2))
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact (Finset.filter_subset _ _).trans (Finset.range_mono hN)
  · intros; positivity

private theorem digit_test {n k : ℕ} (hu : digitsum 2 n < 23*k) (hl : 23*k+1 < digitsum 3 n) :
    threes n < fours n := by
  have h2 := Nat.sub_one_mul_factorization_factorial (n:=n) Nat.prime_two
  have h3 := Nat.sub_one_mul_factorization_factorial (n:=n) Nat.prime_three
  norm_num at h2 h3
  have := Nat.digit_sum_le 2 n
  have := Nat.digit_sum_le 3 n
  dsimp [digitsum] at hu hl
  dsimp [threes,fours]
  omega

private def block := 3^25
private noncomputable def upperWeight : ℝ := 5/4
private noncomputable def lowerWeight : ℝ := 9/10

private theorem real_bound {F mass w c : ℝ} {N k : ℕ} (hF : 0 ≤ F)
    (hw : 0 < w) (hmass : 0 < mass) (hc : 0 < c) (hN : (block : ℝ)^k ≤ N)
    (h : F*(w^23)^k*c ≤ mass^(k+1)) (hr : mass/((block:ℝ)*w^23) ≤ 9/10) :
    F/(N:ℝ) ≤ (mass/c)*(9/10:ℝ)^k := by
  have hb : 0 < (block:ℝ) := by norm_num [block]
  have hNp : 0 < (N:ℝ) := (pow_pos hb k).trans_le hN
  calc
    _ ≤ F/(block:ℝ)^k := div_le_div_of_nonneg_left hF (pow_pos hb _) hN
    _ ≤ (mass/c)*(mass/((block:ℝ)*w^23))^k := by
      rw [div_pow,mul_pow]
      apply (div_le_iff₀ (pow_pos hb k)).2
      field_simp [ne_of_gt hw,ne_of_gt hc,ne_of_gt hb]
      rw [pow_succ mass k] at h
      nlinarith only [h]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) hr _

set_option maxHeartbeats 1200000 in
private theorem exceptions_bound (N : ℕ) (hNp : 0 < N) :
    proportion (fun n => fours n ≤ threes n) N ≤
      ((1+upperWeight)^40+(1+lowerWeight+lowerWeight^2)^25/lowerWeight)*(9/10:ℝ)^(Nat.log block N) := by
  classical
  let k := Nat.log block N
  have hb : 1 < block := by decide
  have hN := Nat.pow_log_le_self block (Nat.ne_of_gt hNp)
  have hlo : (block:ℝ)^k ≤ (N:ℝ) := by exact_mod_cast hN
  have htop : N ≤ block^(k+1) := (Nat.lt_pow_succ_log_self hb N).le
  have hbin : N ≤ 2^(40*(k+1)) := by
    rw [pow_mul]
    exact htop.trans (Nat.pow_le_pow_left (by decide : block ≤ 2^40) _)
  have htern : N ≤ 3^(25*(k+1)) := by simpa [block,pow_mul] using htop
  let E := (range N).filter (fun n => fours n ≤ threes n)
  let U := (range N).filter (fun n => 23*k ≤ digitsum 2 n)
  let V := (range N).filter (fun n => digitsum 3 n ≤ 23*k+1)
  have hcard : E.card ≤ U.card+V.card := by
    apply le_trans (Finset.card_le_card (t:=U∪V) ?_) (Finset.card_union_le _ _)
    intro n hn
    obtain ⟨hn,he⟩ := Finset.mem_filter.1 hn
    by_cases h : 23*k ≤ digitsum 2 n
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hn,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hn,le_of_not_gt (fun h' => he.not_gt (digit_test (by omega) h'))⟩)
  have hw : 1 ≤ upperWeight := by norm_num [upperWeight]
  have hu := weight_bound (w:=upperWeight) (t:=upperWeight^(23*k)) (by decide : 1 < 2) (by linarith)
    hbin (fun n => 23*k ≤ digitsum 2 n) (fun n hn => pow_le_pow_right₀ hw hn)
  have hU : (U.card:ℝ)/(N:ℝ) ≤ (1+upperWeight)^40*(9/10:ℝ)^k := by
    have hh := real_bound (F:=U.card) (mass:=(1+upperWeight)^40)
      (w:=upperWeight) (c:=1) (N:=N) (k:=k) (Nat.cast_nonneg _) (by norm_num [upperWeight])
      (pow_pos (by linarith [hw]) _) zero_lt_one hlo
    rw [div_one] at hh
    apply hh
    · simpa only [U,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,pow_mul,mul_one] using hu
    · norm_num [upperWeight,block]
  have hw' : 0 ≤ lowerWeight := by norm_num [lowerWeight]
  have hv := weight_bound (w:=lowerWeight) (t:=lowerWeight^(23*k+1)) (by decide : 1 < 3) hw'
    htern (fun n => digitsum 3 n ≤ 23*k+1)
    (fun n hn => pow_le_pow_of_le_one hw' (by norm_num [lowerWeight]) hn)
  have hV : (V.card:ℝ)/(N:ℝ) ≤ ((1+lowerWeight+lowerWeight^2)^25/lowerWeight)*(9/10:ℝ)^k := by
    apply real_bound (N:=N) (k:=k) (w:=lowerWeight) (Nat.cast_nonneg _) (by norm_num [lowerWeight]) (pow_pos (by positivity) _)
      (by norm_num [lowerWeight]) hlo
    · simpa only [V,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,pow_add,pow_mul, mul_assoc] using hv
    · norm_num [lowerWeight,block]
  change (E.card:ℝ)/N ≤ _
  have hcards : (E.card:ℝ)/(N:ℝ) ≤ ((U.card:ℝ)+(V.card:ℝ))/(N:ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  rw [add_div] at hcards
  calc
    _ ≤ _ := hcards
    _ ≤ _ := add_le_add hU hV
    _ = _ := by ring

private theorem exceptional_density : Tendsto (proportion (fun n => fours n ≤ threes n)) atTop (𝓝 0) := by
  have hl : Tendsto (Nat.log block) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun k => ⟨block^k,fun _ hn => Nat.le_log_of_pow_le (by decide) hn⟩
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 9/10)
    (by norm_num : (9/10:ℝ) < 1)).comp hl
  have hu := h.const_mul ((1+upperWeight)^40+(1+lowerWeight+lowerWeight^2)^25/lowerWeight)
  rw [mul_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Filter.Eventually.of_forall (fun N => by unfold proportion; positivity))
    ((Filter.eventually_gt_atTop 0).mono exceptions_bound)

private theorem subset_density (P : ℕ → Prop) [DecidablePred P] (hp : ∀ n, P n → fours n ≤ threes n) :
    Tendsto (proportion P) atTop (𝓝 0) := by
  classical
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds exceptional_density
  · exact Filter.Eventually.of_forall (fun N => by unfold proportion; positivity)
  · apply Filter.Eventually.of_forall
    intro N
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro n hn
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hn).1,hp n (Finset.mem_filter.1 hn).2⟩

theorem three_densities :
    Tendsto (proportion (fun n => threes n < fours n)) atTop (𝓝 1) ∧
    Tendsto (proportion (fun n => fours n < threes n)) atTop (𝓝 0) ∧
    Tendsto (proportion (fun n => fours n=threes n)) atTop (𝓝 0) := by
  classical
  refine ⟨?_,subset_density _ (fun _ h => h.le),subset_density _ (fun _ h => h.le)⟩
  have h := (tendsto_const_nhds (x:= (1:ℝ))).sub exceptional_density
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [Filter.eventually_gt_atTop 0] with N hN
  unfold proportion
  have hc := Finset.card_filter_add_card_filter_not (s:=range N) (fun n => fours n ≤ threes n)
  simp only [not_le,card_range] at hc
  have hN' : (N:ℝ) ≠ 0 := by positivity
  field_simp
  have hreal := congrArg (fun k : ℕ => (k:ℝ)) hc
  push_cast at hreal
  linarith

end OMA.S_oeis_a319316.Proof

open OMA.S_oeis_a319316.Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a319316.main := by
  exact three_densities
