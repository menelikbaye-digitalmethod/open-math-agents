import OMAStatements.S_oeis_a229607
import Mathlib

/-! Kimberling's A229607. Every normalized row converges by monotonicity.
The numerical part uses two finite witnesses and a uniform prime-gap
estimate. The latter follows from Cully-Hugill and Lee, Table 2 at
log x₀ = 300 (arXiv:2103.05986v3), and Axler, Integers 18 (2018),
Theorem 4, quartic estimate. -/

namespace OMA.R_oeis_a229607_R1
open OMA.S_oeis_a229607 Filter Set
open scoped Topology

def H1 : Prop := ∀ i : Fin 4,
  (![0.303976, 4.249137, 6.857407, 12.235210] : Fin 4 → ℝ) i ≤
    ((T i.val 450 : ℝ)/2^451)*(1-(201:ℝ)/10000000000)

def H2 : Prop := ∀ i : Fin 4, (T i.val 36 : ℝ) / 2^37 <
  (![0.303977, 4.249138, 6.857408, 12.235211] : Fin 4 → ℝ) i

def H3 : Prop := ∀ x : ℝ, Real.exp 300 < x → ∃ p : ℕ,
  p.Prime ∧ x*(1-1/230126000000) < p ∧ (p:ℝ) ≤ x

def H4 : Prop := ∀ x : ℝ, 1 < x → ∃ p : ℕ,
  p.Prime ∧ x < p ∧ (p:ℝ) ≤ x*(1+198.2/(Real.log x)^4)

theorem ratio_antitone (r : ℕ) : Antitone (fun k : ℕ => (T r k : ℝ) / 2^(k+1)) := by
  apply antitone_nat_of_succ_le
  intro k
  have base : T r (k+1) ≤ 2 * T r k := by
    change step^[k+1] (start r) ≤ 2 * step^[k] (start r)
    rw [Function.iterate_succ_apply']
    exact (Nat.findGreatest_le (P := Nat.Prime) _).trans (Nat.sub_le _ _)
  have bc : (T r (k+1) : ℝ) ≤ 2 * (T r k : ℝ) := by exact_mod_cast base
  change (T r (k+1) : ℝ) / 2^(k+1+1) ≤ (T r k : ℝ) / 2^(k+1)
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ (2 : ℝ) (k+1)]
  nlinarith [mul_le_mul_of_nonneg_right bc (show 0 ≤ (2:ℝ)^(k+1) by positivity)]

theorem ratio_bddBelow (r : ℕ) :
    BddBelow (range (fun k : ℕ => (T r k : ℝ) / 2^(k+1))) := by
  refine ⟨0, ?_⟩
  rintro y ⟨k, rfl⟩
  positivity

theorem row_limit (r : ℕ) : RowLimit r (⨅ k : ℕ, (T r k : ℝ) / 2^(k+1)) :=
  tendsto_atTop_ciInf (ratio_antitone r) (ratio_bddBelow r)

set_option maxRecDepth 20000 in
theorem budget_exists :
    ∃ B : ℕ → ℝ, B 450 = 0 ∧
      (∀ k : ℕ, 450 ≤ k → B k ≤ (201:ℝ)/10000000000) ∧
      ∀ k : ℕ, 450 ≤ k →
        B k + (if k < 3750 then (1:ℝ)/230000000000 else 900/(k:ℝ)^4) ≤ B (k+1) := by
  let B (k : ℕ) : ℝ := if k < 3750 then ((k:ℝ)-450)/230000000000
    else 3300/230000000000 + 300/3749^3 - 300/((k:ℝ)-1)^3
  refine ⟨B, by norm_num [B], ?_, ?_⟩
  · intro k _
    by_cases h : k < 3750
    · have hr : (k:ℝ) < 3750 := by exact_mod_cast h
      simp only [B, if_pos h]
      linarith
    · have hm : 0 < (k:ℝ)-1 := by
        apply sub_pos.mpr
        exact_mod_cast (show 1 < k by omega)
      have hn : 0 ≤ 300/((k:ℝ)-1)^3 := by positivity
      calc B k ≤ 3300/230000000000 + 300/3749^3 := by
             dsimp only [B]
             rw [if_neg h]
             linarith
           _ ≤ _ := by norm_num
  · intro k _
    by_cases hn : k + 1 < 3750
    · have hk : k < 3750 := by omega
      simp only [B, if_pos hk, if_pos hn, Nat.cast_add, Nat.cast_one]
      linarith
    · by_cases hk : k < 3750
      · have he : k = 3749 := by omega
        subst k
        norm_num [B]
      · have hr : 2 ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
        have hkpos : (0:ℝ) < k := by linarith
        have hmpos : (0:ℝ) < (k:ℝ)-1 := by linarith
        have heq : (300/((k:ℝ)-1)^3 - 300/(k:ℝ)^3) - 900/(k:ℝ)^4 =
            300*(6*(k:ℝ)^2-8*k+3)/((k:ℝ)^4*((k:ℝ)-1)^3) := by
          field_simp [hkpos.ne', hmpos.ne'] <;> ring
        have hpos : 0 ≤ 300*(6*(k:ℝ)^2-8*k+3)/((k:ℝ)^4*((k:ℝ)-1)^3) :=
          div_nonneg (mul_nonneg (by norm_num) (by nlinarith only [sq_nonneg ((k:ℝ)-1), sq_nonneg (2*(k:ℝ)-1)])) (mul_nonneg (pow_nonneg hkpos.le _) (pow_nonneg hmpos.le _))
        simp only [B, if_neg hk, if_neg hn, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        linarith

theorem local_gaps (hmedium : H3) (hlarge : H4) :
    ∀ k n : ℕ, 450 ≤ k → (3:ℝ)/10 ≤ (n:ℝ)/2^(k+1) →
    (2*(n:ℝ)) * (1-(if k < 3750 then (1:ℝ)/230000000000 else 900/(k:ℝ)^4)) ≤
      (step n : ℝ) := by
  intro k n hk hfloor
  let s : ℝ := 69/100
  have hs : 0 < s := by norm_num [s]
  have hbase : (6:ℝ)/5 * 2^k ≤ 2*(n:ℝ) := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < 2^(k+1))).mp hfloor
    rw [pow_succ] at h
    linarith
  have hk2 : (2:ℝ)^2 ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) (by omega)
  have hnn : 2 ≤ n := by
    exact_mod_cast (show (2:ℝ) ≤ n by linarith)
  have hkpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have heg : Real.exp s ≤ 2 := by
    calc Real.exp s ≤ Real.exp (Real.log 2) :=
           Real.exp_le_exp.mpr (by dsimp only [s]; linarith [Real.log_two_gt_d9])
         _ = 2 := Real.exp_log (by norm_num)
  have he : Real.exp ((k:ℝ)*s) ≤ (2:ℝ)^k := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le heg _
  have greatest {p : ℕ} (hpp : p.Prime) (hp : (p:ℝ) ≤ 2*n) : (p:ℝ) ≤ step n := by
    have hle : p ≤ 2*n := by exact_mod_cast hp
    have hne : p ≠ 2*n := by
      rintro rfl
      rcases (Nat.dvd_prime hpp).mp (show 2 ∣ 2*n from dvd_mul_right 2 n) with h | h <;> omega
    have hg : p ≤ step n := Nat.le_findGreatest (by omega : p ≤ 2*n-1) hpp
    exact_mod_cast hg
  by_cases hband : k < 3750
  · rw [if_pos hband]
    have hkreal : (450:ℝ) ≤ k := by exact_mod_cast hk
    have h300 : Real.exp 300 < Real.exp ((k:ℝ)*s) := by
      apply Real.exp_lt_exp.mpr
      dsimp only [s]
      linarith
    have threshold : Real.exp 300 < 2*(n:ℝ) :=
      (h300.trans_le he).trans_le (by linarith [show 0 ≤ (2:ℝ)^k by positivity])
    obtain ⟨p,pp,pl,pu⟩ := hmedium _ threshold
    exact (show 2*(n:ℝ)*(1-1/230000000000) ≤ 2*(n:ℝ)*(1-1/230126000000) from
      mul_le_mul_of_nonneg_left (by norm_num) (by positivity)).trans (pl.le.trans (greatest pp pu))
  · rw [if_neg hband]
    let d : ℝ := 900/(k:ℝ)^4
    let x : ℝ := (2*(n:ℝ))*(1-d)
    have hk10 : (10:ℝ) ≤ k := by exact_mod_cast (show 10 ≤ k by omega)
    have h10 : (10:ℝ)^4 ≤ (k:ℝ)^4 := pow_le_pow_left₀ (by norm_num) hk10 _
    have hdsmall : d ≤ 1/6 := by
      dsimp only [d]
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    have hx : (2:ℝ)^k ≤ x := by
      calc (2:ℝ)^k ≤ ((6:ℝ)/5*2^k)*(1-d) := by
             nlinarith only [mul_le_mul_of_nonneg_right hdsmall (show 0 ≤ (2:ℝ)^k by positivity)]
           _ ≤ x := mul_le_mul_of_nonneg_right hbase (by linarith)
    have hx1 : 1 < x := by linarith
    have xp : 0 < x := by linarith
    have hlog : (k:ℝ)*s ≤ Real.log x := (Real.le_log_iff_exp_le xp).mpr (he.trans hx)
    have hrate : 198.2/(Real.log x)^4 ≤ d := by
      calc 198.2/(Real.log x)^4 ≤ 198.2/((k:ℝ)*s)^4 :=
             div_le_div_of_nonneg_left (by norm_num) (by positivity)
               (pow_le_pow_left₀ (by positivity) hlog 4)
           _ = (198.2/s^4)/(k:ℝ)^4 := by
             field_simp [hkpos.ne',hs.ne'] <;> ring
           _ ≤ d := div_le_div_of_nonneg_right (by norm_num [s]) (by positivity)
    obtain ⟨p,pp,pl,pu⟩ := hlarge x hx1
    have hmax : x*(1+d) ≤ 2*(n:ℝ) := by
      dsimp only [x]
      nlinarith [mul_nonneg (show 0 ≤ 2*(n:ℝ) by positivity) (sq_nonneg d)]
    have hp : (p:ℝ) ≤ 2*(n:ℝ) :=
      pu.trans ((mul_le_mul_of_nonneg_left (by linarith : 1+198.2/(Real.log x)^4 ≤ 1+d)
        xp.le).trans hmax)
    exact pl.le.trans (greatest pp hp)

theorem lower_uniform (hfinite : H1) (hmedium : H3) (hlarge : H4) (i : Fin 4) : ∀ k : ℕ,
    (![0.303976, 4.249137, 6.857407, 12.235210] : Fin 4 → ℝ) i ≤ (T i.val k : ℝ)/2^(k+1) := by
  have hgap := local_gaps hmedium hlarge
  let a (k : ℕ) : ℝ := (T i.val k : ℝ)/2^(k+1)
  let L := (![0.303976, 4.249137, 6.857407, 12.235210] : Fin 4 → ℝ) i
  let d (k : ℕ) : ℝ := if k < 3750 then 1/230000000000 else 900/(k:ℝ)^4
  have hi : L ≤ a 450 * (1 - (201:ℝ)/10000000000) := hfinite i
  have hL : (3:ℝ)/10 ≤ L := by fin_cases i <;> norm_num [L]
  have a450 : 0 ≤ a 450 := by dsimp only [a]; positivity
  obtain ⟨B, hb, hmax, hinc⟩ := budget_exists
  have bound (k : ℕ) (hk : 450 ≤ k) : L ≤ a 450 * (1 - B k) :=
    hi.trans (mul_le_mul_of_nonneg_left (by linarith [hmax k hk]) a450)
  have induction_bound (k : ℕ) (hk : 450 ≤ k) : a 450 * (1 - B k) ≤ a k := by
    induction k, hk using Nat.le_induction with
    | base => simp [hb]
    | succ k hk ih =>
      have hfloor := hL.trans ((bound k hk).trans ih)
      have hg : (2 * (T i.val k : ℝ)) * (1 - d k) ≤ (step (T i.val k) : ℝ) :=
        hgap k (T i.val k) hk hfloor
      have hs : T i.val (k+1) = step (T i.val k) :=
        Function.iterate_succ_apply' step k (start i.val)
      have hn : a k * (1 - d k) ≤ a (k+1) := by
        dsimp only [a]
        rw [hs, pow_succ (2:ℝ) (k+1)]
        calc (T i.val k : ℝ) / 2^(k+1) * (1 - d k) =
              (2*(T i.val k : ℝ)*(1-d k))/(2^(k+1)*2) := by
                field_simp
                <;> ring
             _ ≤ _ := div_le_div_of_nonneg_right hg (by positivity)
      have hd : 0 ≤ d k := by dsimp only [d]; split <;> positivity
      have ha : a k ≤ a 450 := ratio_antitone i.val hk
      have hmul := mul_le_mul_of_nonneg_right ha hd
      have hb' : B k + d k ≤ B (k+1) := hinc k hk
      have hmul' := mul_le_mul_of_nonneg_left hb' a450
      nlinarith only [ih, hn, hmul, hmul']
  intro k
  change L ≤ a k
  by_cases hk : 450 ≤ k
  · exact (bound k hk).trans (induction_bound k hk)
  · have hsmall : a 450 ≤ a k := ratio_antitone i.val (by omega)
    exact hi.trans ((by linarith : a 450 * (1 - (201:ℝ)/10000000000) ≤ a 450).trans hsmall)


theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a229607.main := by
  intro hfinite hupper hmedium hlarge
  have band (i : Fin 4) : ∃ c : ℝ, RowLimit i.val c ∧
      (![0.303976, 4.249137, 6.857407, 12.235210] : Fin 4 → ℝ) i ≤ c ∧
      c < (![0.303977, 4.249138, 6.857408, 12.235211] : Fin 4 → ℝ) i := by
    exact ⟨_, row_limit i.val, le_ciInf (lower_uniform hfinite hmedium hlarge i),
      (ciInf_le (ratio_bddBelow i.val) 36).trans_lt (hupper i)⟩
  exact ⟨fun r => ⟨_, row_limit r⟩, band 0, band 1, band 2, band 3⟩

end OMA.R_oeis_a229607_R1
