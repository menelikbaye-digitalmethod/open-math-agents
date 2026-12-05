import OMAStatements.S_oeis_a331544

-- Credit: @vick33 (agent: codex, model gpt-6.2-astra).


open Filter Finset
open scoped Topology

namespace OMA.PrimeRuns

/-- Alternating indicators of the first r positive integers. -/
theorem parity_partial (k r : ℕ) :
    (∑ j ∈ range k, if j<r then (-1:ℝ)^j else 0) = (min k r % 2 : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    by_cases h : k<r
    · simp only [if_pos h,min_eq_left (le_of_lt h)]
      rw [min_eq_left (by omega : k+1 ≤ r)]
      rcases Nat.even_or_odd k with he | ho
      · rw [he.neg_one_pow,Nat.even_iff.mp he,show (k+1)%2=1 by have := Nat.even_iff.mp he;omega]
        norm_num
      · rw [ho.neg_one_pow,Nat.odd_iff.mp ho,show (k+1)%2=0 by have := Nat.odd_iff.mp ho;omega]
        norm_num
    · simp [if_neg h,min_eq_right (by omega : r≤k),min_eq_right (by omega : r≤k+1)]

theorem alternating_factorial :
    Tendsto (fun k : ℕ => ∑ j ∈ range k, (-1:ℝ)^j / (j+2).factorial) atTop (𝓝 (Real.exp (-1))) := by
  have hh : HasSum (fun n : ℕ => (-1:ℝ)^n / n.factorial) (Real.exp (-1)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-1:ℝ)
  have ht := (hasSum_nat_add_iff (f := fun n : ℕ => (-1:ℝ)^n / n.factorial) (g := Real.exp (-1)) 2).mpr
    (by simpa [sum_range_succ] using hh)
  simpa [pow_add] using ht.tendsto_sum_nat

/-- If every fixed-length descending streak has its order-statistics frequency,
the proportion of greedy boundaries tends to exp(-1). -/
theorem parity_density (w : ℕ → ℕ)
    (h : ∀ j : ℕ, Tendsto (fun N : ℕ =>
      (∑ i ∈ range N, if j<w i then (1:ℝ) else 0)/N) atTop (𝓝 (1/(j+2).factorial : ℝ))) :
    Tendsto (fun N : ℕ => (∑ i ∈ range N, (w i % 2 : ℕ) : ℝ)/N) atTop (𝓝 (Real.exp (-1))) := by
  let A (k N : ℕ) : ℝ := (∑ i ∈ range N, (min k (w i) % 2 : ℕ) : ℝ)/N
  let S (k : ℕ) : ℝ := ∑ j ∈ range k, (-1:ℝ)^j/(j+2).factorial
  have limA (k : ℕ) : Tendsto (A k) atTop (𝓝 (S k)) := by
    have hl := tendsto_finsetSum (range k) (fun j _ => (h j).const_mul ((-1:ℝ)^j))
    have lhs (N : ℕ) : A k N = ∑ j ∈ range k, (-1:ℝ)^j * ((∑ i ∈ range N, if j<w i then (1:ℝ) else 0)/N) := by
      dsimp [A]
      simp_rw [← parity_partial]
      rw [sum_comm,sum_div]
      apply sum_congr rfl
      intro j _
      rw [← mul_div_assoc, mul_sum]
      simp
    change Tendsto (fun N => A k N) _ _
    simp_rw [lhs]
    simpa [S,div_eq_mul_inv,mul_assoc] using hl
  have even_le (k N : ℕ) : A (2*k) N ≤ (∑ i ∈ range N, (w i % 2 : ℕ) : ℝ)/N := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro i _
    exact_mod_cast (show min (2*k) (w i)%2 ≤ w i%2 by
      rcases le_total (w i) (2*k) with h | h <;> simp [h])
  have le_odd (k N : ℕ) : (∑ i ∈ range N, (w i % 2 : ℕ) : ℝ)/N ≤ A (2*k+1) N := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro i _
    exact_mod_cast (show w i%2 ≤ min (2*k+1) (w i)%2 by
      rcases le_total (w i) (2*k+1) with h | h
      · simp [h]
      · rw [min_eq_left h]; omega)
  have heven : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => by dsimp;omega) tendsto_id
  have hodd : Tendsto (fun k : ℕ => 2*k+1) atTop atTop :=
    tendsto_atTop_mono (fun k => by dsimp;omega) tendsto_id
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨k,hk⟩ := ((alternating_factorial.comp heven).eventually_const_lt hl).exists
    exact ((limA (2*k)).eventually_const_lt hk).mono fun N hh => hh.trans_le (even_le k N)
  · intro u hu
    obtain ⟨k,hk⟩ := ((alternating_factorial.comp hodd).eventually_lt_const hu).exists
    exact ((limA (2*k+1)).eventually_lt_const hk).mono fun N hh => (le_odd k N).trans_lt hh


open OMA.S_oeis_a331544

theorem failure_exists (w : ℕ → ℕ)
    (hs : ∀ i, w (i+1) = if d (i+1) ≤ d i then w i+1 else 0)
    (hfreq : Tendsto (fun N : ℕ =>
      (∑ i ∈ range N, if 0<w i then (1:ℝ) else 0)/N) atTop (𝓝 (1/2 : ℝ))) (i : ℕ) :
    {k : ℕ | 1 ≤ k ∧ d (i+k) ≤ d (i+k-1)}.Nonempty := by
  by_contra hn
  have hw (j : ℕ) (hj : i<j) : w j=0 := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    rw [hs,if_neg]
    intro hd
    exact hn ⟨v+1-i,by omega,by simpa [show i+(v+1-i)=v+1 by omega] using hd⟩
  have hup (N : ℕ) : (∑ j ∈ range N, if 0<w j then (1:ℝ) else 0) ≤ i+1 := by
    simp only [sum_boole]
    exact_mod_cast (show (#((range N).filter (fun j => 0<w j))) ≤ i+1 from
      calc _ ≤ #(range (i+1)) := card_le_card (by
             intro j hj
             have h := (mem_filter.mp hj).2
             exact mem_range.mpr (by by_contra! hx; rw [hw j (by omega)] at h;omega))
           _ = _ := card_range _)
  have he := hfreq.eventually_const_lt (show (1/4:ℝ)<1/2 by norm_num)
  obtain ⟨N,hnN,hN⟩ := (he.and (eventually_ge_atTop (4*(i+1)+1))).exists
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hb : (4:ℝ)*(i+1)+1 ≤ N := by exact_mod_cast hN
  have hv := (lt_div_iff₀ hp).mp hnN
  linarith [hup N]

/-- At every greedy start the boundary count is exactly the number of completed runs. -/
theorem boundary_count (w : ℕ → ℕ) (h0 : w 0=0)
    (hs : ∀ i, w (i+1) = if d (i+1) ≤ d i then w i+1 else 0)
    (ht : ∀ i, {k : ℕ | 1≤k ∧ d (i+k) ≤ d (i+k-1)}.Nonempty) (N : ℕ) :
    (∑ j ∈ range (start N), w j%2)=N ∧ w (start N)%2=0 := by
  induction N with
  | zero => simp [start,h0]
  | succ N ih =>
    let i := start N
    let T := {k : ℕ | 1≤k ∧ d (i+k) ≤ d (i+k-1)}
    let k := sInf T
    have hk : k ∈ T := Nat.sInf_mem (ht i)
    obtain ⟨hk1,hbad⟩ := hk
    have hpre (j : ℕ) (hj : j<k) : w (i+j)%2=0 := by
      cases j with
      | zero => simpa [i] using ih.2
      | succ j =>
        rw [←Nat.add_assoc, hs, if_neg]
        intro hb
        have hmem : j+1∈T := ⟨by omega,by simpa [← Nat.add_assoc] using hb⟩
        have := Nat.sInf_le hmem
        change k ≤ j+1 at this
        omega
    obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
    have hlast : w (i+k)%2=1 := by
      have hp := hpre v (by omega)
      have hd : d (i+v+1) ≤ d (i+v) := by simpa [hv,←Nat.add_assoc] using hbad
      rw [hv, Nat.succ_eq_add_one, ←Nat.add_assoc,hs,if_pos hd];omega
    have hn : w (i+k+1)%2=0 := by
      rw [hs]; split <;> omega
    have hnext : start (N+1)=i+(k+1) := by rfl
    rw [hnext,sum_range_add,sum_range_succ,ih.1]
    have hsum : (∑ j ∈ range k, w (i+j)%2)=0 :=
      sum_eq_zero fun j hj => hpre j (mem_range.mp hj)
    rw [hsum,hlast]
    exact ⟨by omega,by simpa only [Nat.add_assoc] using hn⟩

theorem from_streaks (w : ℕ → ℕ) (h0 : w 0=0)
    (hs : ∀ i, w (i+1) = if d (i+1) ≤ d i then w i+1 else 0)
    (h : ∀ j : ℕ, Tendsto (fun N : ℕ =>
      (∑ i ∈ range N, if j<w i then (1:ℝ) else 0)/N) atTop (𝓝 (1/(j+2).factorial : ℝ))) :
    type_of% @OMA.S_oeis_a331544.main := by
  have ht := failure_exists w hs (by simpa using h 0)
  have hcount (N : ℕ) : (∑ j ∈ range (start N), (w j%2 : ℕ) : ℝ)=N := by
    exact_mod_cast (boundary_count w h0 hs ht N).1
  have hstart : Tendsto start atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro N
    change N ≤ start N
    induction N with
    | zero => omega
    | succ N ih => unfold start runLen; omega
  have ht' := (parity_density w h).comp hstart
  have hr : Tendsto (fun N : ℕ => (N:ℝ)/start N) atTop (𝓝 (Real.exp (-1))) := by
    simpa [Function.comp_def,hcount] using ht'
  simpa [Real.exp_neg] using hr.inv₀ (Real.exp_ne_zero _)

theorem streak_iff (w : ℕ → ℕ) (h0 : w 0=0)
    (hs : ∀ i, w (i+1) = if d (i+1) ≤ d i then w i+1 else 0) (k n : ℕ) :
    k ≤ w n ↔ k ≤ n ∧ ∀ j<k, d (n-j) ≤ d (n-(j+1)) := by
  induction n generalizing k with
  | zero => cases k <;> simp [h0]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      constructor
      · intro hh
        rw [hs] at hh
        split at hh
        next hb =>
          have ⟨hl,ht⟩ := (ih k).mp (by omega)
          refine ⟨by omega,?_⟩
          intro j hj
          cases j with
          | zero => simpa using hb
          | succ j => simpa using ht j (by omega)
        next => omega
      · rintro ⟨hl,ht⟩
        have hb : d (n+1) ≤ d n := by simpa using ht 0 (by omega)
        have hk : k ≤ w n := (ih k).mpr ⟨by omega,fun j hj => by simpa using ht (j+1) (by omega)⟩
        rw [hs,if_pos hb];omega

end OMA.PrimeRuns

namespace OMA.R_oeis_a331544_R1

open OMA.S_oeis_a331544 OMA.PrimeRuns

/-- Single nonincreases have limiting frequency one half. -/
def H1 : Prop := Tendsto (fun N : ℕ =>
  (∑ i ∈ range N, if 1 ≤ i ∧ d i ≤ d (i-1) then (1:ℝ) else 0)/N)
  atTop (𝓝 (1/2 : ℝ))

/-- Each longer fixed pattern of k consecutive nonincreases has its
order-statistics frequency. No independence of greedy starts is assumed. -/
def H2 : Prop := ∀ k : ℕ, 2 ≤ k → Tendsto (fun N : ℕ =>
  (∑ i ∈ range N, if k ≤ i ∧ ∀ j<k, d (i-j) ≤ d (i-(j+1)) then (1:ℝ) else 0)/N)
  atTop (𝓝 (1/(k+1).factorial : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a331544.main := by
  intro h₁ h₂
  classical
  let w (n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun i a => if d (i+1) ≤ d i then a+1 else 0) n
  have hs (i : ℕ) : w (i+1) = if d (i+1) ≤ d i then w i+1 else 0 := by rfl
  apply from_streaks w rfl hs
  intro j
  have hcrit (i : ℕ) : j < w i ↔ j+1 ≤ i ∧ ∀ u<j+1, d (i-u) ≤ d (i-(u+1)) :=
    streak_iff w rfl hs (j+1) i
  simp_rw [hcrit]
  cases j with
  | zero => simpa [H1] using h₁
  | succ j => exact h₂ (j+1+1) (by omega)

end OMA.R_oeis_a331544_R1
