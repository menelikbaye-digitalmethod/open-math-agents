import OMAStatements.S_mo_479618

/-!
# Residue frequencies and potential functions for the randomized Pascal triangle

Every fixed finite pattern of zeros and twos modulo four has limiting expected
frequency 2 to the minus the number of offsets. The second step may choose
a pattern depending on the bias and the target lower bound. Its potential
inequality pays in proportion to the number of occurrences. A linear bound
in the row width makes the telescoping boundary vanish. The third step supplies
a geometric row-mass bound throughout the complementary upper bias interval.

Source https://mathoverflow.net/questions/479618
Credit @Oceanswave
-/

section
namespace PascalFiniteLaw
open OMA.S_mo_479618 MeasureTheory ProbabilityTheory Filter
theorem row_agrees {a b : ℕ × ℕ → Bool} {n : ℕ}
    (h : ∀ i j, i ≤ n → 0 < j → j < i → a (i,j) = b (i,j)) : row a n = row b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hr := ih (fun i j hi hj hk => h i j (by omega) hj hk)
    simp only [row,hr]
    congr 1
    funext j
    split
    · rfl
    · rw [h _ _ (by omega) (by omega) (by omega)]


theorem finite_coin_formula {Ω J : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (C : J → Ω → Bool) (hm : ∀ j, Measurable (C j)) (hi : iIndepFun C μ)
    (h : ∀ j, μ {ω | C j ω = true} = ENNReal.ofReal p)
    (f : (J → Bool) → ℝ) :
    (∫ ω, f (fun j => C j ω) ∂μ) =
      ∑ e : J → Bool, (∏ j, if e j then p else 1-p) * f e := by
  classical
  let ν := fun j => Measure.map (C j) μ
  have prob (j) (b : Bool) : ((ν j) {b}).toReal = if b then p else 1-p := by
    rw [Measure.map_apply (hm _) (measurableSet_singleton _)]
    cases b with
    | true => exact (congrArg ENNReal.toReal (h j)).trans (ENNReal.toReal_ofReal hp)
    | false =>
      have hs : C j ⁻¹' {false} = {ω | C j ω = true}ᶜ := by ext x; cases h' : C j x <;> simp [h']
      have hme : MeasurableSet {ω | C j ω = true} := hm j (measurableSet_singleton true)
      rw [hs,measure_compl hme (measure_ne_top _ _),measure_univ,h]
      rw [ENNReal.toReal_sub_of_le (by simpa using ENNReal.ofReal_le_ofReal hp') ENNReal.one_ne_top]
      simp [hp]
  have he := (iIndepFun_iff_map_fun_eq_pi_map (fun j => (hm j).aemeasurable)).mp hi
  rw [← integral_map (measurable_pi_lambda _ hm).aemeasurable
    (show AEStronglyMeasurable f (μ.map (fun ω j => C j ω)) from (show Measurable f from Measurable.of_discrete).aestronglyMeasurable),
    he,integral_fintype .of_finite]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Measure.real,Measure.pi_singleton,ENNReal.toReal_prod,smul_eq_mul]
  exact congrArg (· * f e) (Finset.prod_congr rfl (fun j _ => prob j (e j)))


theorem past_future_nonneg {Ω J K : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (C : J ⊕ K → Ω → Bool) (hm : ∀ j, Measurable (C j))
    (hi : iIndepFun C μ) (h : ∀ j, μ {ω | C j ω = true} = ENNReal.ofReal p)
    (f : (J → Bool) → (K → Bool) → ℝ)
    (hf : ∀ past, 0 ≤ ∑ next : K → Bool, (∏ k, if next k then p else 1-p) * f past next) :
    0 ≤ ∫ ω, f (fun j => C (.inl j) ω) (fun k => C (.inr k) ω) ∂μ := by
  classical
  rw [finite_coin_formula μ p hp hp' C hm hi h
    (fun e => f (fun j => e (.inl j)) (fun k => e (.inr k)))]
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow J K Bool).symm,
    Fintype.sum_prod_type]
  apply Finset.sum_nonneg
  intro past _
  simp only [Fintype.prod_sum_type,Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr,mul_assoc]
  change 0 ≤ ∑ y : K → Bool, (∏ j, if past j then p else 1-p) * ((∏ k, if y k then p else 1-p) * f past y)
  rw [← Finset.mul_sum]
  exact mul_nonneg (Finset.prod_nonneg (fun j _ => by split <;> linarith)) (hf past)

end PascalFiniteLaw
end

section
open OMA.S_mo_479618 Finset
namespace DriftBoundary

private def entry (c : ℕ × ℕ → Bool) (n j : ℕ) := (row c n).getD j 0

theorem row_length (c : ℕ × ℕ → Bool) (n : ℕ) : (row c n).length = n+1 := by
  cases n <;> simp [row]

theorem left_edge (c : ℕ × ℕ → Bool) (n : ℕ) : (row c n).getD 0 0 = 1 := by
  cases n <;> simp [row,List.getD_eq_getElem?_getD,List.getElem?_ofFn]

theorem right_edge (c : ℕ × ℕ → Bool) (n : ℕ) : (row c n).getD n 0 = 1 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [List.getD_eq_getElem _ _ (by rw [row_length]; omega)]
    simp only [row,List.getElem_ofFn,or_true,ite_true]

theorem entry_inner (c : ℕ × ℕ → Bool) {n j : ℕ} (hj : j<n) :
    entry c (n+1) (j+1) = combine (c (n+1,j+1)) (entry c n j) (entry c n (j+1)) := by
  unfold entry
  rw [List.getD_eq_getElem _ _ (by rw [row_length]; omega)]
  simp only [row,List.getElem_ofFn,show ¬(j+1=0 ∨ j+1=n+1) by omega,if_false,Nat.add_one_sub_one]

theorem combine_mod (h : Bool) (a b : ℕ) : combine h a b % 2 = (a+b)%2 := by
  cases h <;> simp [combine,Nat.dist] <;> omega

theorem entry_parity (c : ℕ × ℕ → Bool) (n j : ℕ) (hj : j≤n) :
    entry c n j % 2 = n.choose j % 2 := by
  induction n generalizing j with
  | zero => simp [show j=0 by omega,entry,row]
  | succ n ih =>
    cases j with
    | zero => simp only [entry,left_edge,Nat.choose_zero_right]
    | succ j =>
      by_cases eq : j=n
      · subst j
        simp only [entry,right_edge,Nat.choose_self]
      · have lt : j<n := by omega
        rw [entry_inner c lt,combine_mod,Nat.choose_succ_succ']
        have a := ih j lt.le
        have b := ih (j+1) lt
        omega

end DriftBoundary
end

section
open Finset MeasureTheory ProbabilityTheory OMA.S_mo_479618
open PascalFiniteLaw (row_agrees)
namespace DriftIntegral
theorem integrable_row {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ℕ × ℕ → Ω → Bool) (hm : ∀ i, Measurable (C i)) (n : ℕ) (f : List ℕ → ℝ) :
    Integrable (fun ω => f (row (fun i => C i ω) n)) μ := by
  let J := Fin (n+1) × Fin (n+1)
  let H (ω : Ω) (j : J) := C (j.1.val,j.2.val) ω
  let ext (e : J → Bool) (i : ℕ × ℕ) :=
    if h : i.1 ≤ n ∧ i.2 ≤ n then e (⟨i.1,by omega⟩,⟨i.2,by omega⟩) else false
  let F (e : J → Bool) := f (row (ext e) n)
  have hH : Measurable H := measurable_pi_lambda _ (fun _ => hm _)
  have hF : Integrable F (μ.map H) := .of_finite
  apply (hF.comp_aemeasurable hH.aemeasurable).congr
  refine .of_forall fun ω => congrArg f (row_agrees ?_)
  intro i j le _ lt
  simp [ext,H,le,show j ≤ n by omega]

end DriftIntegral
end

section
open Filter Finset MeasureTheory ProbabilityTheory OMA.S_mo_479618 DriftBoundary DriftIntegral
open scoped Topology
namespace PascalAlways

theorem value (n j : ℕ) (hj : j ≤ n) : entry (fun _ => true) n j = n.choose j := by
  induction n generalizing j with
  | zero => simp [show j=0 by omega,entry,row]
  | succ n ih =>
    cases j with
    | zero => simp only [entry,left_edge,Nat.choose_zero_right]
    | succ j =>
      by_cases eq : j=n
      · subst j; simp only [entry,right_edge,Nat.choose_self]
      · have lt : j < n := by omega
        rw [entry_inner _ lt,Nat.choose_succ_succ',combine]
        simp [ih j lt.le,ih (j+1) lt,add_comm]

theorem row_mass (n : ℕ) : (row (fun _ => true) n).sum = 2^n := by
  have L := row_length (fun _ => true) n
  have copy : (List.ofFn (fun j : Fin (n+1) => entry (fun _ => true) n j)) = row (fun _ => true) n := by
    apply List.ext_getElem
    · simp [L]
    · intro i hi hj
      simp only [List.getElem_ofFn,entry,List.getD_eq_getElem _ _ hj]
  rw [←copy,Fin.sum_ofFn,Fin.sum_univ_eq_sum_range]
  exact (sum_congr rfl (fun j hj => value n j (by have := mem_range.mp hj; omega))).trans (Nat.sum_range_choose n)

theorem cube (n : ℕ) (hn : 10 ≤ n) : n^3 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    have h1 : 30*n ≤ 3*n^2 := by nlinarith [Nat.mul_le_mul_left n hn]
    have h2 : 10*n^2 ≤ n^3 := by nlinarith [Nat.mul_le_mul_left (n^2) hn]
    nlinarith

theorem endpoint {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ℕ × ℕ → Ω → Bool) (hm : ∀ i, Measurable (C i))
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal 1) :
    Tendsto (fun N : ℕ => ∫ ω, mean (fun i => C i ω) N ∂μ) atTop atTop := by
  have alltrue : ∀ᵐ ω ∂μ, ∀ i, C i ω=true := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    change μ {ω | C i ω=true}ᶜ=0
    have meas : MeasurableSet {ω | C i ω=true} := hm i (measurableSet_singleton true)
    rw [measure_compl meas (measure_ne_top _ _),h]
    simp
  have ex (N : ℕ) : (∫ ω, mean (fun i => C i ω) N ∂μ) = mean (fun _ => true) N := by
    have ae : (fun ω => mean (fun i => C i ω) N) =ᵐ[μ] (fun _ => mean (fun _ => true) N) := by
      filter_upwards [alltrue] with ω hw
      rw [show (fun i => C i ω)=(fun _ => true) from funext hw]
    rw [integral_congr_ae ae]
    simp
  apply tendsto_atTop.2
  intro b
  obtain ⟨k,hk⟩ := exists_nat_gt (4*b)
  filter_upwards [eventually_ge_atTop (max 10 k + 1)] with N hn
  rw [ex,mean]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hnk : k ≤ n := by omega
  have hc : (n:ℝ)^3 ≤ (2:ℝ)^n := by exact_mod_cast cube n (by omega)
  have n10 : (10:ℝ) ≤ n := by exact_mod_cast (by omega : 10 ≤ n)
  have ha : b ≤ n/4 := by have := (show (k:ℝ) ≤ n by exact_mod_cast hnk); linarith
  apply ha.trans
  rw [Nat.cast_succ,le_div_iff₀ (by positivity),sum_range_succ,row_mass,Nat.cast_pow,Nat.cast_ofNat]
  have non : 0 ≤ ∑ i ∈ range n, ((row (fun _ => true) i).sum : ℝ) := by positivity
  have h₁ := mul_nonneg (sub_nonneg.mpr n10) (sq_nonneg (n:ℝ))
  have h₂ := mul_nonneg (sub_nonneg.mpr n10) (Nat.cast_nonneg (α:=ℝ) n)
  nlinarith

end PascalAlways
end

section
open Filter Finset MeasureTheory ProbabilityTheory OMA.S_mo_479618 DriftBoundary DriftIntegral
open PascalFiniteLaw (past_future_nonneg row_agrees)
open scoped Topology
namespace PascalDrift

private def advance (n : ℕ) (l : List ℕ) (s : Fin (n+2) → Bool) := List.ofFn fun j : Fin (n+2) =>
  if j.val=0 ∨ j.val=n+1 then 1 else combine (s j) (l.getD (j.val-1) 0) (l.getD j.val 0)

private noncomputable def hits (T : Finset ℕ) (v : ℕ → Bool) (n : ℕ) (l : List ℕ) : ℝ := ∑ j ∈ range (n+1), if ∀ d ∈ T, l.getD (j+d) 0 % 4 = (if v d then 2 else 0) then (1:ℝ) else 0

theorem transfer {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (n : ℕ) (g : List ℕ → List ℕ → ℝ)
    (good : ∀ l : List ℕ, l.length=n+1 → l.getD 0 0=1 → l.getD n 0=1 →
      (∀ j ≤ n, l.getD j 0 % 2 = n.choose j % 2) →
      0 ≤ ∑ s : Fin (n+2) → Bool, (∏ i, if s i then p else 1-p)*g l (advance n l s)) :
    0 ≤ ∫ ω, g (row (fun i => C i ω) n) (row (fun i => C i ω) (n+1)) ∂μ := by
  let J := Fin (n+1) × Fin (n+1)
  let K := Fin (n+2)
  let idx : J ⊕ K → ℕ × ℕ := Sum.elim (fun x : J => (x.1.val,x.2.val)) (fun j : K => (n+1,j.val))
  have inj : Function.Injective idx := by
    rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e)))
    · have eq : a.1.val=n+1 := congrArg Prod.fst e
      have := a.1.isLt
      omega
    · have eq : n+1=b.1.val := congrArg Prod.fst e
      have := b.1.isLt
      omega
    · exact congrArg Sum.inr (Fin.ext (congrArg Prod.snd e))
  let ext (e : J → Bool) (i : ℕ × ℕ) :=
    if h : i.1 ≤ n ∧ i.2 ≤ n then e (⟨i.1,by omega⟩,⟨i.2,by omega⟩) else false
  let f (a : J → Bool) (s : K → Bool) := g (row (ext a) n) (advance n (row (ext a) n) s)
  have hv := past_future_nonneg μ p hp hp' (fun i => C (idx i)) (fun _ => hm _)
    (hi.precomp inj) (fun _ => h _) f (fun a => good _ (row_length ..) (left_edge ..) (right_edge ..) (fun j hj => entry_parity _ n j hj))
  have eq (ω : Ω) : row (ext (fun j => C (idx (.inl j)) ω)) n = row (fun i => C i ω) n := by
    apply row_agrees
    intro i j le _ lt
    simp [ext,idx,le,show j ≤ n by omega]
  simp only [f,eq] at hv
  exact hv

theorem telescope (S W V : ℕ → ℝ) (B L u : ℝ) (hB : 0 ≤ B)
    (bounded : ∀ n, |V n| ≤ B*(n+1))
    (step : ∀ n, L*W n ≤ S n + V (n+1)-V n+B)
    (freq : Tendsto (fun N => (∑ n ∈ range N,W n)/((N:ℝ)*(N+1)/2)) atTop (𝓝 u)) :
    ∀ t < L*u, ∀ᶠ N : ℕ in atTop, t ≤ (∑ n ∈ range N,S n)/((N:ℝ)*(N+1)/2) := by
  intro t ht
  have freq' := freq.const_mul L
  have eps := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (8*B)
  have lim := freq'.sub eps
  simp only [mul_zero,sub_zero] at lim
  have ev : ∀ᶠ N : ℕ in atTop, t < L*((∑ n ∈ range N,W n)/((N:ℝ)*(N+1)/2)) -
      (8*B)*(1/((N:ℝ)+1)) := lim (Ioi_mem_nhds ht)
  filter_upwards [ev,eventually_ge_atTop 1] with N he hn
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hn' : 0 < N := by omega
  have pos : 0 < (N:ℝ)*(N+1)/2 := by positivity
  have sum := sum_le_sum (s:=range N) fun n _ => step n
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at sum
  have diff := sum_range_succ' V N
  have endp := sum_range_succ V N
  have lo := (abs_le.mp (bounded 0)).1
  have up := (abs_le.mp (bounded N)).2
  simp only [Nat.cast_zero,zero_add,mul_one] at lo
  have b := mul_nonneg hB (sub_nonneg.mpr hN)
  have econ : L*(∑ n ∈ range N,W n) ≤ (∑ n ∈ range N,S n)+4*B*N := by
    nlinarith only [sum,diff,endp,lo,up,b,hB]
  apply he.le.trans
  rw [sub_le_iff_le_add]
  field_simp
  nlinarith only [econ]

end PascalDrift
end

section
open Filter Finset MeasureTheory ProbabilityTheory OMA.S_mo_479618 PascalDrift DriftIntegral
open scoped Topology
namespace OMA.R_mo_479618_R2

/-- The limiting expected frequency of any finite pattern of even residues modulo four. -/
def H1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (C : ℕ × ℕ → Ω → Bool), 0 < p → p < 1 →
    (∀ i, Measurable (C i)) → iIndepFun C μ →
    (∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) →
    ∀ (T : Finset ℕ) (v : ℕ → Bool),
    let hits (n : ℕ) (l : List ℕ) : ℝ := ∑ j ∈ range (n+1), if ∀ d ∈ T, l.getD (j+d) 0 % 4 = (if v d then 2 else 0) then (1:ℝ) else 0
    Tendsto (fun N : ℕ =>
      (∑ n ∈ range N, ∫ ω, hits n (row (fun i => C i ω) n) ∂μ) / ((N:ℝ)*(N+1)/2))
      atTop (𝓝 (1/(2:ℝ)^T.card))

/-- Find a potential on finite rows. Its variation over a whole prefix telescopes
to a boundary term. The one-row inequality only involves a finite Bernoulli sum. -/
def H2 : Prop :=
  ∀ p : ℝ, 0 < p → p < 41/200 → ∀ L : ℝ, 0 < L →
    ∃ (T : Finset ℕ) (v : ℕ → Bool),
    let hits (n : ℕ) (l : List ℕ) : ℝ := ∑ j ∈ range (n+1), if ∀ d ∈ T, l.getD (j+d) 0 % 4 = (if v d then 2 else 0) then (1:ℝ) else 0
    let advance (n : ℕ) (l : List ℕ) (s : Fin (n+2) → Bool) := List.ofFn fun j : Fin (n+2) =>
      if j.val=0 ∨ j.val=n+1 then 1 else combine (s j) (l.getD (j.val-1) 0) (l.getD j.val 0)
  ∃ B : ℝ, 0 ≤ B ∧ ∃ V : List ℕ → ℝ,
    (∀ l, |V l| ≤ B*l.length) ∧
    ∀ (n : ℕ) (l : List ℕ), l.length=n+1 → l.getD 0 0=1 → l.getD n 0=1 →
      (∀ j ≤ n, l.getD j 0 % 2 = n.choose j % 2) →
      (L*(2:ℝ)^T.card)*hits n l ≤ (l.sum:ℝ) +
        (∑ s : Fin (n+2) → Bool, (∏ i, if s i then p else 1-p) * V (advance n l s)) - V l + B

/-- A quantitative, finite-depth row bound for the upper bias interval. -/
def H3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (C : ℕ × ℕ → Ω → Bool), 41/200 ≤ p → p ≤ 1 →
    (∀ i, Measurable (C i)) → iIndepFun C μ →
    (∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) → ∀ n : ℕ,
    (10001/10000:ℝ)^n ≤ 2 * ∫ ω, ((row (fun i => C i ω) n).sum : ℝ) ∂μ

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_479618.main := by
  intro freq cert geometric Ω _ μ _ p C hp hp' hm hi h
  let R (n : ℕ) (ω : Ω) := row (fun i => C i ω) n
  let S (n : ℕ) := ∫ ω, ((R n ω).sum:ℝ) ∂μ
  have avg (N : ℕ) : (∫ ω, mean (fun i => C i ω) N ∂μ) = (∑ n ∈ range N,S n)/((N:ℝ)*(N+1)/2) := by
    simp only [mean,integral_div,integral_finsetSum _ (fun n _ => integrable_row μ C hm n (fun l => (l.sum:ℝ))),S,R]
  by_cases upper : 41/200 ≤ p
  · apply tendsto_atTop_mono' atTop _ tendsto_natCast_atTop_atTop
    let r : ℝ := 10001/10000
    have hr : 1 < r := by norm_num [r]
    have hmS (n : ℕ) : r^n ≤ 2*S n := geometric Ω μ p C upper hp' hm hi h n
    have he := (tendsto_pow_const_div_const_pow_of_one_lt 3 hr).eventually_lt_const
      (by norm_num : (0:ℝ)<1/12)
    obtain ⟨k,hk⟩ := eventually_atTop.1 he
    filter_upwards [eventually_ge_atTop (max k 2+1)] with N hN
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have hn : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    have hsmall := (div_lt_div_iff₀ (pow_pos (by linarith : 0 < r) _) (by norm_num : (0:ℝ)<12)).mp (hk n (by omega))
    have hsum : 0 ≤ ∑ j ∈ Finset.range n, S j :=
      Finset.sum_nonneg (fun j _ => integral_nonneg (fun _ => Nat.cast_nonneg _))
    rw [avg,Finset.sum_range_succ]
    apply (le_div_iff₀ (by positivity)).mpr
    push_cast
    have hden : ((n:ℝ)+1)*(((n:ℝ)+1)*((n:ℝ)+1+1)/2) ≤ 6*(n:ℝ)^3 := by
      have hn0 : 0 ≤ (n:ℝ) := by positivity
      have hquad : (n:ℝ)^2 ≥ 2*n := by nlinarith [mul_nonneg hn0 (sub_nonneg.mpr hn)]
      nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr hn)]
    nlinarith only [hden,hsmall,hmS n,hsum]
  have small : p < 41/200 := lt_of_not_ge upper
  apply tendsto_atTop.2
  intro t
  let threshold : ℝ := |t|+1
  have positive : 0 < threshold := by dsimp [threshold]; positivity
  obtain ⟨T,v,B,b,V,vbound,vstep⟩ := cert p hp small threshold positive
  let L := threshold*(2:ℝ)^T.card
  let W (n : ℕ) := ∫ ω, hits T v n (R n ω) ∂μ
  let U (n : ℕ) := ∫ ω, V (R n ω) ∂μ
  have ub (n : ℕ) : |U n| ≤ B*(n+1) := by
    have ib : Integrable (fun ω => V (R n ω)) μ := integrable_row μ C hm n V
    apply abs_integral_le_integral_abs.trans
    calc
      _ ≤ ∫ _ : Ω, B*(n+1:ℝ) ∂μ := by
        apply integral_mono ib.abs (integrable_const _)
        intro ω
        simpa only [R,DriftBoundary.row_length,Nat.cast_add,Nat.cast_one] using vbound (R n ω)
      _ = _ := by simp
  have ss (n : ℕ) : L*W n ≤ S n + U (n+1)-U n+B := by
    let G (a d : List ℕ) := (a.sum:ℝ)+V d-V a+B-L*hits T v n a
    have hv := transfer μ p hp.le hp' C hm hi h n G (by
      intro l len le re par
      have m := vstep n l len le re par
      let wt (s : Fin (n+2) → Bool) := ∏ i, if s i then p else 1-p
      have total : ∑ s, wt s = 1 := by
        dsimp [wt]
        rw [← Fintype.prod_sum (fun (_ : Fin (n+2)) (v : Bool) => if v then p else 1-p)]
        simp [Fintype.sum_bool]
      change 0 ≤ ∑ s, wt s * ((l.sum:ℝ)+V (advance n l s)-V l+B-L*hits T v n l)
      simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,←sum_mul,total,one_mul]
      change L*hits T v n l ≤ (l.sum:ℝ)+(∑ s, wt s*V (advance n l s))-V l+B at m
      linarith)
    have iS := integrable_row μ C hm n (fun l => (l.sum:ℝ))
    have iU := integrable_row μ C hm n V
    have iU' := integrable_row μ C hm (n+1) V
    have iW := integrable_row μ C hm n (hits T v n)
    dsimp only [G] at hv
    rw [integral_sub,integral_add,integral_sub,integral_add,integral_const_mul,integral_const] at hv
    · simp only [probReal_univ,smul_eq_mul,one_mul] at hv
      dsimp only [W,S,U,R]
      linarith
    all_goals first | assumption | exact iS.add iU' | exact (iS.add iU').sub iU | exact ((iS.add iU').sub iU).add (integrable_const B) | exact iW.const_mul L | exact integrable_const _
  have result := telescope S W U B L (1/(2:ℝ)^T.card) b ub ss (freq Ω μ p C hp (by linarith only [small]) hm hi h T v) t
    (by dsimp [L]; rw [mul_assoc,mul_one_div_cancel (by positivity),mul_one]; dsimp [threshold]; linarith [le_abs_self t])
  simpa only [avg] using result

end OMA.R_mo_479618_R2
end
