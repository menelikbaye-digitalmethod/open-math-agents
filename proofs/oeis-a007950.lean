import OMAStatements.S_oeis_a007950

/- Proof: @my-other-github-account (Hermes). Statement: @jarrettbranch; OEIS A007950, Charles T. Le, Smarandache binary sieve. Composite density observation: Franklin T. Adams-Watters. Dirichlet residue estimate from Mathlib. -/
open OMA.S_oeis_a007950
namespace BinarySieveProof
private def period : ℕ → ℕ
  | 0 => 1
  | k+1 => period k * 2^(k+1)
private def countPeriod : ℕ → ℕ
  | 0 => 1
  | k+1 => countPeriod k * (2^(k+1)-1)
private theorem shift_rank (k n t : ℕ) : pos (n + period k * t) k = pos n k + countPeriod k * t := by
  induction k generalizing t with
  | zero => simp [pos, period, countPeriod]
  | succ k ih =>
    simp only [period, Nat.mul_assoc, pos, ih, countPeriod]
    let d := 2^(k+1)
    have hd : 0 < d := pow_pos (by decide) _
    change pos n k + countPeriod k * (d * t) - (pos n k + countPeriod k * (d * t)) / d = _
    rw [show countPeriod k * (d*t) = (countPeriod k*t)*d by ring, Nat.add_mul_div_right _ _ hd]
    have h := Nat.div_le_self (pos n k) d
    have he : countPeriod k * t * d = countPeriod k * (d-1) * t + countPeriod k * t := by
      conv_lhs => rw [show d = (d-1)+1 by omega]
      ring
    change _ = pos n k - pos n k / d + countPeriod k * ((d-1) * t)
    rw [← Nat.mul_assoc (countPeriod k)]
    omega
private def Alive (n : ℕ) (k : ℕ) := ∀ j < k, pos n j % 2^(j+1) ≠ 0
private theorem first_rank (k : ℕ) : pos 0 k = 0 := by induction k <;> simp_all [pos]
open Classical in
private theorem rank_inc (n k : ℕ) : pos (n+1) k = pos n k + if Alive (n+1) k then 1 else 0 := by
  classical
  induction k with
  | zero => simp [Alive, pos]
  | succ k ih =>
    have hs : Alive (n+1) (k+1) ↔ Alive (n+1) k ∧ pos (n+1) k % 2^(k+1) ≠ 0 := by
      constructor
      · intro h
        exact ⟨fun j hj => h j (by omega), h k (by omega)⟩
      · rintro ⟨h, hk⟩ j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · exact h j hlt
        · exact hk
    rw [hs]
    by_cases ha : Alive (n+1) k
    · simp only [ha, ite_true, Nat.add_one, true_and] at ih ⊢
      simp only [pos, ih]
      have h := Nat.div_le_self (pos n k) (2^(k+1))
      have hp : 0 < 2^(k+1) := by positivity
      by_cases he : 2^(k+1) ∣ (pos n k).succ
      · simp [Nat.succ_div, he, Nat.mod_eq_zero_of_dvd he]
      · have hm := mt Nat.dvd_of_mod_eq_zero he
        simp [Nat.succ_div, he, hm]
        omega
    · simp_all [pos]
private theorem rank_mono_stage (n k : ℕ) : pos n (k+1) ≤ pos n 1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact le_trans (Nat.sub_le ..) ih
private theorem rank_lower (n k : ℕ) : pos n 1 + pos n 1 / 2^k ≤ 2 * pos n (k+1) := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    have ha := Nat.div_le_div_right (c := 2^(k+2)) (rank_mono_stage n k)
    have hb : pos n 1 / 2^(k+2) = pos n 1 / 2^k / 4 := by rw [Nat.div_div_eq_div_mul, pow_add]; rfl
    have hc : pos n 1 / 2^(k+1) = pos n 1 / 2^k / 2 := by rw [Nat.div_div_eq_div_mul, pow_succ]
    rw [hb] at ha
    rw [hc]
    change _ ≤ 2 * (pos n (k+1) - pos n (k+1) / 2^(k+2))
    omega
private theorem pos_bounds (n k : ℕ) (hn : 0 < n) : 0 < pos n k ∧ pos n k ≤ n := by
  induction k with
  | zero => exact ⟨hn, le_rfl⟩
  | succ k ih =>
    have hd : 1 < 2^(k+1) := Nat.one_lt_two_pow (by omega)
    have h := Nat.div_lt_self ih.1 hd
    exact ⟨Nat.sub_pos_of_lt h, (Nat.sub_le ..).trans ih.2⟩
private theorem alive_full {n k : ℕ} (hn : 0 < n) (hk : n ≤ k) (h : Alive n k) : InSieve n := by
  refine ⟨hn, fun j => ?_⟩
  by_cases hj : j < k
  · exact h j hj
  · have hp := pos_bounds n j hn
    have hbig : j+1 < 2^(j+1) := Nat.lt_two_pow_self
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
open Finset
private def lost (n k : ℕ) := Alive n k ∧ ¬Alive n (k+1)
private theorem rank_eq_count (N k : ℕ) : pos N k = ((range N).filter (fun i => @decide (Alive (i+1) k) (Classical.propDecidable _))).card := by
  classical
  induction N with
  | zero => simp [first_rank]
  | succ N ih =>
    rw [rank_inc, ih, range_add_one, filter_insert]
    split_ifs <;> simp_all
open Classical in
private theorem lostCount (N k : ℕ) : ((range N).filter (fun i => lost (i+1) k)).card = pos N k / 2^(k+1) := by
  classical
  have hsub : ∀ i, Alive i (k+1) → Alive i k := fun _ h j hj => h j (by omega)
  have hu := card_filter_add_card_filter_not (s := (range N).filter (fun i => Alive (i+1) k)) (fun i => Alive (i+1) (k+1))
  simp only [filter_filter] at hu
  have he : (fun i => Alive (i+1) k ∧ Alive (i+1) (k+1)) = (fun i => Alive (i+1) (k+1)) := by ext; simp [and_iff_right_of_imp (hsub _)]
  simp only [and_iff_right_of_imp (hsub _)] at hu
  have h1 := rank_eq_count N k
  have h2 := rank_eq_count N (k+1)
  simp only [decide_eq_true_eq] at h1 h2
  have eqs : ((range N).filter (fun i => lost (i+1) k)) = ((range N).filter (fun i => Alive (i+1) k ∧ ¬ Alive (i+1) (k+1))) := by ext i; simp only [mem_filter]; rfl
  rw [eqs]
  rw [←h1, ←h2, pos] at hu
  have := Nat.div_le_self (pos N k) (2^(k+1)); omega

private theorem alive_shift (n k t : ℕ) : Alive (n+period k*t+1) k ↔ Alive (n+1) k := by
  classical
  have h := rank_inc (n+period k*t) k
  rw [show n+period k*t+1=n+1+period k*t by omega, shift_rank, shift_rank, rank_inc n k] at h
  by_cases h1 : Alive (n+1) k <;> by_cases h2 : Alive (n+period k*t+1) k <;> simp_all [Nat.add_right_comm]
private theorem lost_shift (n k t : ℕ) : lost (n+period (k+1)*t+1) k ↔ lost (n+1) k := by
  unfold lost
  apply and_congr _ (not_congr (alive_shift n (k+1) t))
  simpa only [period, Nat.mul_assoc] using alive_shift n k (2^(k+1)*t)
private theorem period_pos (k : ℕ) : 0 < period k := by induction k <;> simp_all [period]
private theorem lost_mod (n k : ℕ) : lost (n+1) k ↔ lost (n%period (k+1)+1) k := by
  convert lost_shift (n%period (k+1)) k (n/period (k+1)) using 1
  rw [Nat.mod_add_div]
end BinarySieveProof
open Finset
namespace BinarySieveBound
private def oddFact (L : ℕ) := L.factorial / 2 ^ (L.factorial.factorization 2)
private theorem oddFact_dvd (L a k : ℕ) : oddFact L ∣ ∏ i ∈ range L, (a + 2^k*i) := by
  let d := oddFact L
  have hdf : d ∣ L.factorial := Nat.ordCompl_dvd _ _
  have hn : d ≠ 0 := fun h => by simp [h] at hdf; exact Nat.factorial_ne_zero _ hdf
  obtain ⟨t, _, ht⟩ := Nat.exists_mul_mod_eq_of_coprime a
    ((Nat.coprime_ordCompl Nat.prime_two (Nat.factorial_ne_zero L)).pow_left k) hn
  have hc : 2^k*t ≡ a [MOD d] := ht
  have hh (m : ℕ) : (∏ i ∈ range m, (2^k*(t+i))) ≡ (∏ i ∈ range m, (a+2^k*i)) [MOD d] := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [prod_range_succ]
      exact ih.mul (by rw [Nat.mul_add]; exact hc.add_right _)
  apply ((hh L).dvd_iff (dvd_refl d)).mp
  rw [prod_mul_distrib, ← Nat.ascFactorial_eq_prod_range]
  exact dvd_mul_of_dvd_right (hdf.trans (Nat.factorial_dvd_ascFactorial t L)) _

private theorem massBound {L a k B : ℕ} (ha : 0 < a) (s : Finset ℕ) (hs : s ⊆ range L)
    (hp : ∀ i ∈ s, (a+2^k*i).Prime ∧ L < a+2^k*i)
    (hb : ∀ i ∈ range L, a+2^k*i ≤ B) :
    (∏ i ∈ s, (a+2^k*i))*L.factorial ≤ (2*B)^L := by
  let f := fun i : ℕ => a+2^k*i
  have hc : (∏ i ∈ s, f i).Coprime (oddFact L) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro i hi
    exact Nat.Coprime.of_dvd_right (Nat.ordCompl_dvd _ _) ((hp i hi).1.coprime_factorial_of_lt (hp i hi).2)
  have hd := hc.mul_dvd_of_dvd_of_dvd (prod_dvd_prod_of_subset s (range L) f hs) (oddFact_dvd L a k)
  have hpos : 0 < ∏ i ∈ range L, f i := prod_pos fun i _ => by dsimp [f]; omega
  have hbound : (∏ i ∈ s, f i)*oddFact L ≤ B^L := (Nat.le_of_dvd hpos hd).trans (by
    simpa using prod_le_prod' hb)
  have he : L.factorial.factorization 2 ≤ L := by simpa using Nat.factorization_factorial_le_div_pred Nat.prime_two L
  have hv := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) he) hbound
  rw [mul_pow]
  calc
    _ = 2^L.factorial.factorization 2 * ((∏ i ∈ s, f i)*oddFact L) := by
      have h : 2^L.factorial.factorization 2 * oddFact L = L.factorial := Nat.ordProj_mul_ordCompl_eq_self _ _
      change (∏ i ∈ s, f i) * L.factorial = _
      conv_lhs => rw [← h]
      ring
    _ ≤ _ := hv

private theorem dyadicAP (L qexp r : ℕ) (hL : 0 < L) (hq : 0 < qexp) (hr : r ≤ 2^qexp) :
    let q := 2^qexp
    let f := fun i : ℕ => q*L+r+q*i
    ∑ i ∈ (range L).filter (fun i => (f i).Prime), Real.log (f i) ≤
      L*(1+Real.log (4*(q:ℝ))) := by
  dsimp only
  let q := 2^qexp
  let a := q*L+r
  let f := fun i : ℕ => a+q*i
  let s := (range L).filter (fun i => (f i).Prime)
  change ∑ i ∈ s, Real.log (f i) ≤ L*(1+Real.log (4*(q:ℝ)))
  have hq' : 1 < q := Nat.one_lt_two_pow hq.ne'
  have ha : 0 < a := by dsimp [a]; positivity
  have hf (i : ℕ) : L < f i := by dsimp [f,a]; nlinarith
  have H := massBound (a:=a) (k:=qexp) ha s (filter_subset _ _)
    (fun i hi => ⟨(mem_filter.mp hi).2, hf i⟩)
    (B:=2*q*L) (fun i hi => by
      have ht := Nat.mul_le_mul_left q (show i+1 ≤ L from mem_range.mp hi)
      change q*L+r+q*i ≤ _; change r ≤ q at hr; nlinarith)
  change (∏ i ∈ s, f i)*L.factorial ≤ (2*(2*q*L))^L at H
  have HR : (∏ i ∈ s, (f i:ℝ)) * (L.factorial:ℝ) ≤ (2*(2*(q:ℝ)*L))^L := by exact_mod_cast H
  have hp : 0 < ∏ i ∈ s, (f i:ℝ) := prod_pos fun i _ => by exact_mod_cast (by have := hf i; omega : 0 < f i)
  have hl := Real.log_le_log (mul_pos hp (by positivity)) HR
  have hqr : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [Real.log_mul hp.ne' (by positivity), Real.log_prod (fun i _ => by have := hf i; positivity), Real.log_pow,
    show 2*(2*(q:ℝ)*L) = (4*q)*L by ring, Real.log_mul (by positivity) (by positivity)] at hl
  have ht := Stirling.le_log_factorial_stirling hL.ne'
  have hlL : 0 ≤ Real.log (L:ℝ) := Real.log_nonneg (by exact_mod_cast hL)
  have hlP : 0 ≤ Real.log (2*Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  linarith
end BinarySieveBound
namespace BinarySieveProof
open Finset

private theorem splitBlocks (q L : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (q*L), f i = ∑ r ∈ range q, ∑ j ∈ range L, f (q*j+r) := by
  induction L with
  | zero => simp
  | succ L ih => simp only [Nat.mul_succ, sum_range_add, ih, sum_range_succ, sum_add_distrib]

private def expPeriod : ℕ → ℕ
  | 0 => 0
  | k+1 => expPeriod k + (k+1)
private theorem period_pow (k : ℕ) : period k = 2^expPeriod k := by
  induction k <;> simp_all [period, expPeriod, pow_add]
private noncomputable def wt (n : ℕ) : ℝ := if n.Prime then Real.log n else 0
private theorem wt_nn (n : ℕ) : 0 ≤ wt n := by
  rw [wt]; split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · rfl
open Classical in
private theorem smallPeriodShell (k L : ℕ) (hL : 0<L) :
    let q := period (k+1)
    ∑ i ∈ range (q*L), (if lost (q*L+i+1) k then wt (q*L+i+1) else 0) ≤
      ((pos q k / 2^(k+1) : ℕ):ℝ) * (L*(1+Real.log (4*(q:ℝ)))) := by
  classical
  let q := period (k+1)
  dsimp only
  change ∑ i ∈ range (q*L), _ ≤ _
  rw [splitBlocks]
  have hh (r j : ℕ) : lost (q*L+(q*j+r)+1) k ↔ lost (r+1) k := by
    rw [show q*L+(q*j+r)=r+q*(L+j) by ring]; exact lost_shift ..
  change ∑ r ∈ range q, ∑ j ∈ range L, (if lost (q*L+(q*j+r)+1) k then wt (q*L+(q*j+r)+1) else 0) ≤ _
  simp_rw [hh]
  have ap (r : ℕ) (hr : r ∈ range q) : ∑ j ∈ range L, wt (q*L+(q*j+r)+1) ≤ L*(1+Real.log (4*(q:ℝ))) := by
    have he : 0 < expPeriod (k+1) := by simp [expPeriod]
    have hq : q = 2^expPeriod (k+1) := period_pow _
    have ht := BinarySieveBound.dyadicAP L _ (r+1) hL he (by rw [←hq]; exact mem_range.mp hr)
    dsimp only at ht
    rw [←hq, sum_filter] at ht
    simpa only [wt, show ∀ j, q*L+(q*j+r)+1=q*L+(r+1)+q*j by intro j; ring] using ht
  have H := sum_le_sum (s:=range q) (f:=fun r => ∑ j ∈ range L, if lost (r+1) k then wt (q*L+(q*j+r)+1) else 0)
    (g:=fun r => if lost (r+1) k then (L:ℝ)*(1+Real.log (4*(q:ℝ))) else 0) (by
      intro r hr; by_cases h : lost (r+1) k <;> simp only [h, if_true, if_false, sum_const_zero, le_refl]; exact ap r hr)
  rw [←sum_filter, sum_const, lostCount, nsmul_eq_mul] at H
  exact H

open Classical in
private noncomputable def loss (X k : ℕ) := ∑ i ∈ range X, if lost (X+i+1) k then wt (X+i+1) else 0
private theorem crude (X k : ℕ) (hX : 0<X) : loss X k ≤ (2*(X:ℝ)/2^(k+1)) * Real.log (2*X:ℝ) := by
  classical
  let f := fun i => if lost (i+1) k then wt (i+1) else 0
  have hh : loss X k ≤ ∑ i ∈ range (2*X), f i := by
    rw [two_mul, sum_range_add]; exact le_add_of_nonneg_left (sum_nonneg fun i _ => by dsimp [f]; split_ifs <;> simp [wt_nn])
  apply hh.trans
  rw [show (∑ i ∈ range (2*X), f i) = ∑ i ∈ (range (2*X)).filter (fun i => lost (i+1) k), wt (i+1) by rw [sum_filter]]
  apply le_trans (sum_le_sum (g:=fun _ => Real.log (2*X:ℝ)) ?_)
  · rw [sum_const, lostCount, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast (by omega : 1≤2*X)))
    apply Nat.cast_div_le.trans
    push_cast; gcongr; exact_mod_cast (pos_bounds (2*X) k (by omega)).2
  · intro i hi
    have hi' := mem_range.mp (mem_filter.mp hi).1
    rw [wt]; split_ifs
    · apply Real.log_le_log (by positivity); exact_mod_cast (by omega : i+1≤2*X)
    · exact Real.log_nonneg (by exact_mod_cast (by omega : 1≤2*X))
private theorem shellUniform (a k : ℕ) : loss (2^a) k ≤
    ((2:ℝ)^a / 2^(k+1)) * (2*(1+Real.log (4*(period (k+1):ℝ)))) := by
  let q := period (k+1)
  have hq := period_pos (k+1)
  have hlog : 0 ≤ Real.log (4*(q:ℝ)) := Real.log_nonneg (by
    have : 1≤(q:ℝ) := by exact_mod_cast hq
    linarith)
  by_cases h : expPeriod (k+1) ≤ a
  · let L := 2^(a-expPeriod (k+1))
    have hL : 0<L := pow_pos (by decide) _
    have he : 2^a = q*L := by dsimp [q,L]; rw [period_pow, ←pow_add, Nat.add_sub_of_le h]
    have ht := smallPeriodShell k L hL
    change loss (q*L) k ≤ _ at ht
    rw [he]; apply ht.trans
    have hn : ((pos q k / 2^(k+1):ℕ):ℝ) ≤ (q:ℝ)/2^(k+1) := by
      apply Nat.cast_div_le.trans; push_cast; gcongr; exact_mod_cast (pos_bounds q k hq).2
    rw [show (2:ℝ)^a = ((q*L:ℕ):ℝ) by exact_mod_cast he]
    change _ ≤ ((q*L:ℕ):ℝ) / 2^(k+1) * (2*(1+Real.log (4*(q:ℝ))))
    push_cast
    calc
      _ ≤ ((q:ℝ)/2^(k+1)) * (L*(1+Real.log (4*(q:ℝ)))) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = (q*L/2^(k+1):ℝ)*(1+Real.log (4*(q:ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hx : 2^a ≤ q := by dsimp [q]; rw [period_pow]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have ht := crude (2^a) k (by positivity)
    apply ht.trans; push_cast
    have hr : (2:ℝ)^a ≤ q := by exact_mod_cast hx
    have hl := Real.log_le_log (by positivity : 0 < 2*(2:ℝ)^a) (show 2*(2:ℝ)^a ≤ 4*q by linarith)
    change _ ≤ _ * (2*(1+Real.log (4*(q:ℝ))))
    calc
      _ ≤ (2*2^a/2^(k+1):ℝ)*(1+Real.log (4*(q:ℝ))) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring

private noncomputable def coef (k : ℕ) : ℝ := 2*(1+Real.log (4*(period (k+1):ℝ)))/2^(k+1)
private theorem exp_exact (k : ℕ) : 2*expPeriod k = k*(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [expPeriod]; nlinarith
private theorem coef_nn (k : ℕ) : 0 ≤ coef k := by
  have h : 1 ≤ (period (k+1):ℝ) := by exact_mod_cast period_pos _
  unfold coef; have := Real.log_nonneg (show 1≤4*(period (k+1):ℝ) by linarith); positivity
private theorem summable_coef : Summable coef := by
  let f := fun n : ℕ => ((2:ℝ)⁻¹)^n
  have H (m : ℕ) : Summable (fun n : ℕ => (n:ℝ)^m * f n) := summable_pow_mul_geometric_of_norm_lt_one _ (by norm_num)
  have A := ((H 2).mul_left (Real.log 2 / 2)).add (((H 1).mul_left (3*Real.log 2 / 2)).add ((H 0).mul_left (1+3*Real.log 2)))
  apply A.congr
  intro n
  have he : 2*(expPeriod (n+1):ℝ)=((n:ℝ)+1)*(n+1+1) := by exact_mod_cast exp_exact (n+1)
  simp only [coef, period_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by norm_num : (4:ℝ)≠0) (by positivity : (2:ℝ)^expPeriod (n+1) ≠ 0), Real.log_pow, show Real.log 4 = 2*Real.log 2 by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num, f, inv_pow, pow_succ (2:ℝ) n]
  field_simp
  nlinarith only [congrArg (fun x : ℝ => x * Real.log 2) he]
private theorem smallTail (ε : ℝ) (hε : 0<ε) : ∃ K : ℕ, ∀ a T : ℕ,
    ∑ j ∈ range T, loss (2^a) (j+K) ≤ (2:ℝ)^a * ε := by
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp ((tendsto_sum_nat_add coef).eventually_lt_const hε)
  refine ⟨K,fun a T => ?_⟩
  calc
    _ ≤ ∑ j ∈ range T, (2:ℝ)^a * coef (j+K) := sum_le_sum fun j _ => by
      apply (shellUniform ..).trans; apply le_of_eq; unfold coef; ring
    _ = (2:ℝ)^a * ∑ j ∈ range T, coef (j+K) := (mul_sum ..).symm
    _ ≤ _ := by
      gcongr
      exact ((summable_nat_add_iff K |>.mpr summable_coef).sum_le_tsum _ (fun j _ => coef_nn _)).trans (hK K le_rfl).le

open Classical in
private theorem lateLoss {n K T : ℕ} (h : Alive n K) (h' : ¬Alive n (K+T)) : ∃ j<T, lost n (j+K) := by
  induction T with
  | zero => simp_all
  | succ T ih =>
    by_cases hT : Alive n (K+T)
    · exact ⟨T,by omega,by simpa [lost,Nat.add_comm T K,Nat.add_assoc] using And.intro hT h'⟩
    · obtain ⟨j,hj,hj'⟩ := ih hT; exact ⟨j,by omega,hj'⟩
open Classical in
private theorem shellAlive {b : ℕ} (hf : ∀ n>b, n.Prime → ¬InSieve n) (ε : ℝ) (hε : 0<ε) :
  ∃ K : ℕ, ∀ a : ℕ, b ≤ 2^a →
    ∑ i ∈ range (2^a), (if Alive (2^a+i+1) K then wt (2^a+i+1) else 0) ≤ (2:ℝ)^a * ε := by
  classical
  obtain ⟨K,hK⟩ := smallTail ε hε
  refine ⟨K, fun a ha => ?_⟩
  let X := 2^a
  let T := 2*X
  have H := hK a T
  unfold loss at H
  rw [sum_comm] at H
  apply le_trans (sum_le_sum ?_) H
  intro i hi
  let n := X+i+1
  have hi' : i<X := mem_range.mp hi
  have hnn (j : ℕ) : 0 ≤ (if lost n (j+K) then wt n else 0) := by split_ifs <;> simp [wt_nn]
  change (if Alive n K then wt n else 0) ≤ ∑ j ∈ range T, if lost n (j+K) then wt n else 0
  by_cases h : Alive n K ∧ n.Prime
  · have hns := hf n (by change b≤X at ha; dsimp [n]; omega) h.2
    have hbad : ¬Alive n (K+T) := fun hh => hns (alive_full (by dsimp [n]; omega) (by dsimp [n,T]; omega) hh)
    obtain ⟨j,hj,hj'⟩ := lateLoss h.1 hbad
    simpa only [if_pos h.1,if_pos hj'] using (single_le_sum (f:=fun j => if lost n (j+K) then wt n else 0) (fun j _ => hnn j) (mem_range.mpr hj))
  · have hz : (if Alive n K then wt n else 0) = 0 := by by_cases hh : Alive n K <;> simp_all [wt]
    rw [hz]; exact sum_nonneg fun j _ => hnn j

open ArithmeticFunction vonMangoldt LSeries
private theorem residueSummable {q : ℕ} (a : ZMod q) {x : ℝ} (hx : 1 < x) : Summable (fun n : ℕ => residueClass a n / (n:ℝ)^x) :=
  summable_real_of_abscissaOfAbsConv_lt ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hx))
private theorem primeResiduePole {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    ∃ C : ℝ, ∀ x ∈ Set.Ioc (1:ℝ) 2, (q.totient:ℝ)⁻¹ / (x-1) - C ≤
      ∑' n : ℕ, (if (n:ZMod q) = a then wt n else 0)/(n:ℝ)^x := by
  obtain ⟨D,hD⟩ := LSeries_residueClass_lower_bound ha
  let np := fun n : ℕ => if n.Prime then 0 else residueClass a n
  let g := fun n : ℕ => if (n:ZMod q)=a then wt n else 0
  have hn n : 0 ≤ np n := by dsimp [np]; split_ifs <;> simp [residueClass_nonneg]
  have hg n : 0 ≤ g n := by dsimp [g]; split_ifs <;> simp [wt_nn]
  have he n : residueClass a n = g n + np n := by
    by_cases h : n.Prime <;> by_cases hh : (n:ZMod q)=a <;> simp [g,np,wt,h,hh,residueClass,vonMangoldt_apply_prime]
  refine ⟨D+∑' n, np n / n, fun x hx => ?_⟩
  have hnp := summable_residueClass_non_primes_div a
  have cmp (n : ℕ) : np n / (n:ℝ)^x ≤ np n / n := by
    rcases n.eq_zero_or_pos with rfl|hnat
    · simp [np]
    · apply div_le_div_of_nonneg_left (hn _) (by positivity)
      conv_lhs => rw [←Real.rpow_one (n:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hnat) hx.1.le
  have ns : Summable (fun n : ℕ => np n / (n:ℝ)^x) := .of_nonneg_of_le (fun n => div_nonneg (hn n) (by positivity)) cmp hnp
  have gs : Summable (fun n : ℕ => g n / (n:ℝ)^x) := .of_nonneg_of_le (fun n => div_nonneg (hg n) (by positivity)) (fun n => div_le_div_of_nonneg_right (by rw [he]; linarith [hn n]) (by positivity)) (residueSummable a hx.1)
  have eqn (n : ℕ) : residueClass a n / (n:ℝ)^x = g n/(n:ℝ)^x + np n/(n:ℝ)^x := by rw [he,add_div]
  have H := hD hx
  simp_rw [eqn] at H
  rw [gs.tsum_add ns] at H
  change _ ≤ ∑' n : ℕ, g n / (n:ℝ)^x
  linarith [ns.tsum_le_tsum cmp hnp]

open Classical in
private noncomputable def classes (k : ℕ) := (range (period k)).filter (fun r => Alive (r+1) k)
private theorem classCard (k : ℕ) : period k ≤ 4*(classes k).card := by
  classical
  have he : (classes k).card = pos (period k) k := by simpa [classes] using (rank_eq_count (period k) k).symm
  rw [he]; cases k with
  | zero => decide
  | succ k =>
    have h := rank_lower (period (k+1)) k
    have he : ∀ n, n ≤ 2*pos n 1 := fun n => by simp [pos]; omega
    specialize he (period (k+1))
    exact he.trans (by have H := (Nat.le_add_right (pos (period (k+1)) 1) _).trans h; omega)
private theorem classUnit {k r : ℕ} (h : r ∈ classes (k+1)) : IsUnit ((r+1:ℕ):ZMod (period (k+1))) := by
  classical
  rw [ZMod.isUnit_iff_coprime,period_pow,Nat.coprime_pow_right_iff (by simp [expPeriod]),Nat.coprime_two_right]
  have hh := (mem_filter.mp h).2 0 (by omega)
  simp [pos] at hh
  exact Nat.odd_iff.mpr (by omega)
private noncomputable def classWt (q r n : ℕ) : ℝ := if (n:ZMod q) = ((r+1:ℕ):ZMod q) then wt n else 0
private theorem classWt_nn (q r n : ℕ) : 0 ≤ classWt q r n := by unfold classWt; split_ifs <;> simp [wt_nn]
private theorem classesWt (k n : ℕ) : ∑ r ∈ classes k, classWt (period k) r (n+1) = if @decide (Alive (n+1) k) (Classical.propDecidable _) then wt (n+1) else 0 := by
  classical
  let q := period k
  have hh : Alive (n%q+1) k ↔ Alive (n+1) k := by
    have h := alive_shift (n%q) k (n/q)
    change Alive (n%q+q*(n/q)+1) k ↔ _ at h
    rw [Nat.mod_add_div] at h; exact h.symm
  have eqn (r : ℕ) (hr : r ∈ range q) : ((n+1:ℕ):ZMod q) = ((r+1:ℕ):ZMod q) ↔ n%q=r := by
    rw [ZMod.natCast_eq_natCast_iff]; constructor
    · intro h; have h' := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) h
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hr)] using h'
    · intro h; apply Nat.ModEq.add_right; simpa only [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hr)] using h
  change ∑ r ∈ classes k, classWt q r (n+1) = _
  calc
    _ = ∑ r ∈ classes k, if n%q=r then wt (n+1) else 0 := sum_congr rfl fun r hr => by simp only [classWt,eqn _ (mem_filter.mp hr).1]
    _ = _ := by rw [sum_ite_eq]; simp [classes, Nat.mod_lt n (period_pos k), hh, q] at *

private noncomputable def stageWt (k n : ℕ) : ℝ := ∑ r ∈ classes k, classWt (period k) r n
private theorem classSummable (q r : ℕ) {x : ℝ} (hx : 1<x) : Summable (fun n : ℕ => classWt q r n / (n:ℝ)^x) := by
  apply Summable.of_nonneg_of_le (fun n => div_nonneg (classWt_nn ..) (by positivity)) _ (residueSummable ((r+1:ℕ):ZMod q) hx)
  intro n; apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases h : n.Prime <;> by_cases hh : (n:ZMod q)=((r+1:ℕ):ZMod q) <;> simp_all [classWt,wt,residueClass,vonMangoldt_apply_prime,vonMangoldt_nonneg]
private theorem stageSummable (k : ℕ) {x : ℝ} (hx : 1<x) : Summable (fun n : ℕ => stageWt k n / (n:ℝ)^x) := by
  simp_rw [stageWt,sum_div]; apply summable_sum; intro r _; exact classSummable _ r hx
private theorem stagePole (k : ℕ) : ∃ C : ℝ, ∀ x ∈ Set.Ioc (1:ℝ) 2, (1/4:ℝ)/(x-1) - C ≤ ∑' n : ℕ, stageWt (k+1) n / (n:ℝ)^x := by
  let S := classes (k+1)
  let q := period (k+1)
  haveI : NeZero q := ⟨(period_pos _).ne'⟩
  have hh (r : ℕ) (hr : r ∈ S) := primeResiduePole ((r+1:ℕ):ZMod q) (classUnit hr)
  let C (r : ℕ) := if h : r ∈ S then (hh r h).choose else 0
  refine ⟨∑ r ∈ S,C r, fun x hx => ?_⟩
  have H := sum_le_sum (s:=S) (f:=fun r => (q.totient:ℝ)⁻¹/(x-1)-C r) (g:=fun r => ∑' n : ℕ, classWt q r n/(n:ℝ)^x) (by
    intro r hr; simpa [C,hr,classWt] using (hh r hr).choose_spec x hx)
  rw [sum_sub_distrib, sum_const,nsmul_eq_mul,←Summable.tsum_finsetSum (fun r (_ : r ∈ S) => classSummable q r hx.1)] at H
  simp_rw [←sum_div] at H
  apply le_trans _ H
  apply sub_le_sub_right
  rw [←mul_div_assoc]; apply div_le_div_of_nonneg_right _ (by linarith [hx.1])
  rw [←div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast q.totient.pos_of_neZero)]
  have he : (q:ℝ) ≤ 4*(S.card:ℝ) := by exact_mod_cast classCard (k+1)
  have ht : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  linarith

private theorem geomBound {x : ℝ} (hx : x ∈ Set.Ioc (1:ℝ) 2) : (1-(2:ℝ)^(1-x))⁻¹ ≤ 4/(x-1) := by
  let t := (2:ℝ)^(x-1)
  have hxp := hx.1; have hxl := hx.2
  have ht : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have htu : t ≤ 2 := by simpa [t] using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) (show x-1 ≤ 1 by linarith)
  have he := Real.add_one_le_exp (Real.log 2*(x-1))
  rw [←Real.rpow_def_of_pos (by norm_num)] at he
  change _ ≤ t at he
  have hlow : (x-1)/2 ≤ t-1 := by nlinarith [mul_nonneg (show 0≤Real.log 2-1/2 by linarith [Real.log_two_gt_d9]) (sub_nonneg.mpr hxp.le)]
  rw [show 1-x = -(x-1) by ring, Real.rpow_neg (by norm_num)]; change (1-t⁻¹)⁻¹ ≤ _
  have hlt : 1 < t := by linarith
  have h : 1-t⁻¹ = (t-1)/t := by field_simp
  rw [h, inv_div]; apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr htu) (sub_nonneg.mpr hxp.le)]
private theorem shellUpper {f : ℕ → ℝ} (hn : ∀ n, 0≤f n) (A : ℕ) {ε : ℝ} (hε : 0≤ε)
    (h : ∀ a ≥ A, ∑ i ∈ range (2^a), f (2^a+i+1) ≤ (2:ℝ)^a*ε) :
    ∃ B : ℝ, ∀ x ∈ Set.Ioc (1:ℝ) 2, Summable (fun n : ℕ => f n / (n:ℝ)^x) →
      ∑' n : ℕ, f n/(n:ℝ)^x ≤ B + ε*(4/(x-1)) := by
  refine ⟨∑ i ∈ range (2^A+1), f i, fun x hx hs => ?_⟩
  let t := (2:ℝ)^(1-x)
  have ht : 0 ≤ t := Real.rpow_nonneg (by norm_num) _
  have hlt : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hx.1])
  let F := fun n : ℕ => f n/(n:ℝ)^x
  have hF n : 0 ≤ F n := div_nonneg (hn _) (by positivity)
  have hf n : F n ≤ f n := by
    cases n with
    | zero => simp [F,Real.zero_rpow (by linarith [hx.1] : x≠0), hn]
    | succ n => exact div_le_self (hn _) (Real.one_le_rpow (by exact_mod_cast Nat.succ_pos n) (by linarith [hx.1]))
  have step (a : ℕ) (ha : A≤a) : ∑ i ∈ range (2^a), F (2^a+i+1) ≤ ε*t^a := by
    calc
      _ ≤ ∑ i ∈ range (2^a), f (2^a+i+1) / ((2:ℝ)^a)^x := sum_le_sum fun i _ => div_le_div_of_nonneg_left (hn _) (by positivity) (Real.rpow_le_rpow (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) i]) (by linarith [hx.1]))
      _ ≤ ((2:ℝ)^a*ε) / ((2:ℝ)^a)^x := by rw [←sum_div]; gcongr; exact h a ha
      _ = _ := by
        dsimp [t]; rw [←Real.rpow_natCast_mul (by norm_num), ←Real.rpow_natCast (2:ℝ) a, ←Real.rpow_natCast, ←Real.rpow_mul (by norm_num)]
        rw [mul_comm _ ε,mul_div_assoc, ←Real.rpow_sub (by norm_num)]; congr 2; ring
  let B := ∑ i ∈ range (2^A+1), f i
  have aux (m : ℕ) : ∑ i ∈ range (2^(A+m)+1), F i ≤ B + ε * ∑ j ∈ range m, t^(A+j) := by
    induction m with
    | zero => simpa [B] using sum_le_sum (s:=range (2^A+1)) (fun i _ => hf i)
    | succ m ih =>
      rw [show 2^(A+(m+1))+1 = (2^(A+m)+1)+2^(A+m) by rw [←Nat.add_assoc,pow_succ]; omega,sum_range_add,sum_range_succ (fun j => t^(A+j)),mul_add,←add_assoc]
      apply add_le_add ih; simpa only [Nat.add_right_comm] using step (A+m) (by omega)
  apply hs.tsum_le_of_sum_range_le
  intro n
  change ∑ i ∈ range n,F i ≤ _
  apply le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (show n ≤ 2^(A+n)+1 by have := Nat.lt_two_pow_self (n:=A+n); omega)) (fun i _ _ => hF i))
  apply (aux n).trans; gcongr
  apply le_trans (sum_le_sum (g:=fun j => t^j) (fun j _ => pow_le_pow_of_le_one ht hlt.le (by omega)))
  exact ((summable_geometric_of_lt_one ht hlt).sum_le_tsum _ (fun _ _ => by positivity)).trans ((tsum_geometric_of_lt_one ht hlt).le.trans (geomBound hx))

private theorem primes : {p | InSieve p ∧ p.Prime}.Infinite := by
  classical
  rw [Set.infinite_iff_exists_gt]; intro b; by_contra! hf
  have hbad (n : ℕ) (hn : b<n) (hp : n.Prime) : ¬InSieve n := fun hs => (not_le_of_gt hn) (hf n ⟨hs,hp⟩)
  obtain ⟨K,hK⟩ := shellAlive hbad (1/32) (by norm_num)
  have hsum (a : ℕ) (ha : b≤a) : ∑ i ∈ range (2^a), stageWt (K+1) (2^a+i+1) ≤ (2:ℝ)^a*(1/32) := by
    apply le_trans (sum_le_sum ?_) (hK a (by have := Nat.lt_two_pow_self (n:=a); omega))
    intro i _; simp only [stageWt,classesWt,decide_eq_true_eq]
    by_cases h : Alive (2^a+i+1) (K+1)
    · have hk : Alive (2^a+i+1) K := fun j hj => h j (by omega)
      simp [h,hk]
    · simp only [h,ite_false]; split_ifs <;> simp [wt_nn]
  obtain ⟨B,hB⟩ := shellUpper (f:=stageWt (K+1)) (fun n => sum_nonneg fun _ _ => classWt_nn ..) b (by norm_num) hsum
  obtain ⟨C,hC⟩ := stagePole K
  let M := |B+C|+1
  have hM : 1≤M := by dsimp [M]; linarith [abs_nonneg (B+C)]
  have hp : 0<8*M := by linarith
  let x := 1+(8*M)⁻¹
  have hx : x ∈ Set.Ioc (1:ℝ) 2 := ⟨by dsimp [x]; linarith [inv_pos.mpr hp],by dsimp [x]; have := inv_le_one_of_one_le₀ (show 1 ≤ 8*M by linarith); linarith⟩
  have H := (hC x hx).trans (hB x hx (stageSummable _ hx.1))
  rw [show x-1=(8*M)⁻¹ by dsimp [x]; ring] at H
  simp only [div_inv_eq_mul] at H
  dsimp [M] at H
  linarith [le_abs_self (B+C)]
private theorem composites : {n | InSieve n ∧ 1 < n ∧ ¬ n.Prime}.Infinite := by
  classical
  rw [Set.infinite_iff_exists_gt]
  intro b
  by_contra! hf
  have hbad {n : ℕ} (hs : InSieve n) (hn : b+1 < n) : n.Prime := by
    by_contra h
    have := hf n (show n ∈ {n | InSieve n ∧ 1 < n ∧ ¬ n.Prime} from ⟨hs, by omega, h⟩)
    omega
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (210:ℕ).primeCounting ≤ M := ⟨_,le_rfl⟩
  let K := 210*(b+212+M)*100
  have upper (n : ℕ) (hn : n ≤ K) : pos n K ≤ b+2 + n.primeCounting := by
    induction n with
    | zero => simp [first_rank]
    | succ n ih =>
      have hh := ih (by omega)
      rw [rank_inc]
      by_cases h : Alive (n+1) K
      · rw [if_pos h]
        by_cases hsmall : n+1 ≤ b+1
        · have hx : pos n K ≤ n := by
            cases n with
            | zero => simp [first_rank]
            | succ m => exact (pos_bounds _ _ (by omega)).2
          omega
        · have hp := hbad (alive_full (by omega) hn h) (by omega)
          have hi : (n+1).primeCounting = n.primeCounting + 1 := by
            simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, hp]
          omega
      · simp only [if_neg h, Nat.add_zero]
        exact hh.trans (Nat.add_le_add_left (Nat.monotone_primeCounting (by omega)) _)
  have hl := rank_lower K (K-1)
  have hk : K-1+1 = K := by dsimp [K]; omega
  rw [hk] at hl
  have he : pos K 1 = K - K/2 := by simp [pos]
  rw [he] at hl
  have hu := upper K le_rfl
  have hb := Nat.primeCounting_add_le (a:=210) (k:=210) (by decide) le_rfl (K-210)
  have ht : Nat.totient 210 = 48 := by decide
  rw [ht, show 210+(K-210)=K by dsimp [K];omega] at hb
  have hl2 : K - K / 2 ≤ 2 * pos K K := le_trans (Nat.le_add_right (K-K/2) _) hl
  clear hl hf hbad upper hk he ht
  change pos K K ≤ b+2+K.primeCounting at hu
  have hz : (K-210)/210+1 = 100*(b+212+M) := by dsimp [K]; omega
  rw [hz] at hb
  have hd : K-K/2 = 10500*(b+212+M) := by dsimp [K]; omega
  rw [hd] at hl2
  omega

end BinarySieveProof

theorem OMA.solution : type_of% @OMA.S_oeis_a007950.main := ⟨BinarySieveProof.primes, BinarySieveProof.composites⟩
