import OMAStatements.S_mo_233818
import Mathlib
open Filter Finset
open scoped Topology BigOperators
namespace OMA.S_mo_233818
private def good (s : Finset ℕ) (n : ℕ) := (Icc 1 n).filter fun m => ∀ p ∈ s, ¬ p ∣ m
private lemma counts (s : Finset ℕ) (p n : ℕ) (hp : p.Prime) (hn : p ∉ s) (hs : ∀ q ∈ s, Nat.Prime q) : (good s (n/p)).card + (good (insert p s) n).card = (good s n).card := by
  let t := good s n
  have pass (m : ℕ) : (∀ q ∈ s, ¬ q ∣ m*p) ↔ (∀ q ∈ s, ¬ q ∣ m) := by
    constructor
    · intro h q hq hd
      exact h q hq (dvd_mul_of_dvd_left hd _)
    · intro h q hq hd
      rcases ((hs q hq).dvd_mul.mp hd) with hd|hd
      · exact h q hq hd
      · exact hn (((Nat.prime_dvd_prime_iff_eq (hs q hq) hp).mp hd) ▸ hq)
  have eq1 : (good s (n/p)).card = (t.filter (p ∣ ·)).card := by
    apply card_bij (fun m _ => m*p)
    · intro m hm
      simp only [good, mem_filter, mem_Icc] at hm
      simp only [t, good, mem_filter, mem_Icc]
      exact ⟨⟨⟨Nat.mul_pos hm.1.1 hp.pos, (Nat.le_div_iff_mul_le hp.pos).mp hm.1.2⟩, (pass m).mpr hm.2⟩, dvd_mul_left ..⟩
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_right hp.pos h
    · intro b hb
      simp only [t, good, mem_filter, mem_Icc] at hb
      obtain ⟨m, rfl⟩ := hb.2
      refine ⟨m, ?_, Nat.mul_comm ..⟩
      simp only [good, mem_filter, mem_Icc]
      rw [Nat.mul_comm p m] at hb
      exact ⟨⟨by by_contra! hh; simp [show m = 0 by omega] at hb, (Nat.le_div_iff_mul_le hp.pos).mpr hb.1.1.2⟩, (pass m).mp hb.1.2⟩
  have eq2 : good (insert p s) n = t.filter (fun m => ¬ p ∣ m) := by ext m; simp [good,t]; tauto
  rw [eq1, eq2]; exact card_filter_add_card_filter_not _
private lemma divlim (p : ℕ) (hp : 0 < p) : Tendsto (fun n : ℕ => ((n/p : ℕ):ℝ) / n) atTop (𝓝 (1/(p:ℝ))) := by
  have hr : Tendsto (fun n : ℕ => ((n%p : ℕ):ℝ)/n) atTop (𝓝 0) := squeeze_zero' (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun n => div_le_div_of_nonneg_right (by exact_mod_cast (Nat.mod_lt n hp).le) (by positivity)) (tendsto_const_div_atTop_nhds_zero_nat (p:ℝ))
  have hh := (tendsto_const_nhds (x := (1:ℝ)) |>.sub hr).div_const (p:ℝ)
  simp only [sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h : ((n%p:ℕ):ℝ) + (p:ℝ)*((n/p:ℕ):ℝ) = n := by exact_mod_cast Nat.mod_add_div n p
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  change (1 - ((n%p:ℕ):ℝ)/n)/p = ((n/p:ℕ):ℝ)/n
  field_simp; linarith
end OMA.S_mo_233818
open OMA.S_mo_233818
theorem OMA.solution : type_of% @OMA.S_mo_233818.main := by
  constructor
  · intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _; simp only [prod_empty]; apply tendsto_const_nhds.congr'; filter_upwards [eventually_ge_atTop 1] with n hn; simp [sieveFreq, Nat.ne_of_gt (show 0 < n by omega)]
    | @insert p s hn ih =>
      intro h
      have hp := h p (mem_insert_self ..)
      have hs := fun q (hq : q ∈ s) => h q (mem_insert_of_mem hq)
      have H := ih hs
      rw [prod_insert hn, sub_mul, one_mul, mul_comm (1 / _)]
      apply (H.sub ((H.comp (Nat.tendsto_div_const_atTop hp.ne_zero)).mul (divlim p hp.pos))).congr'
      filter_upwards [(Nat.tendsto_div_const_atTop hp.ne_zero).eventually (eventually_ge_atTop 1)] with n hn'
      have eq : ((good s (n/p)).card : ℝ) + ((good (insert p s) n).card : ℝ) = (good s n).card := by exact_mod_cast counts s p n hp hn hs
      change (good s n).card / (n:ℝ) - ((good s (n/p)).card / ((n/p:ℕ):ℝ)) * (((n/p:ℕ):ℝ)/n) = (good (insert p s) n).card / (n:ℝ)
      rw [div_mul_div_cancel₀ (by exact_mod_cast (show n/p ≠ 0 by omega)), ← sub_div]; congr 1; linarith
  · intro h
    have he := (tendsto_order.mp h).1 (1/2 : ℝ) (by norm_num)
    obtain ⟨n, hn⟩ := eventually_atTop.mp he
    let k := max n 100
    have hk := hn (2*k) (by dsimp [k]; omega)
    unfold ratio at hk
    have hb : (4:ℝ) * k ≤ ∑ m ∈ Icc 1 (2*k), Real.log m := by
      calc
        _ = ∑ m ∈ Icc (k+1) (2*k), (4:ℝ) := by simp [show 2*k+1-(k+1) = k by omega]; ring
        _ ≤ ∑ m ∈ Icc (k+1) (2*k), Real.log m := by
          apply sum_le_sum
          intro m hm
          have hm' : (100:ℝ) ≤ m := by exact_mod_cast (show 100 ≤ m by have := (mem_Icc.mp hm).1; dsimp [k] at this; omega)
          apply (Real.le_log_iff_exp_le (by linarith)).2
          calc
            Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ (3:ℝ)^4 := by gcongr; linarith [Real.exp_one_lt_d9]
            _ ≤ (100:ℝ) := by norm_num
            _ ≤ _ := hm'
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by intro a ha; simp_all [mem_Icc]; omega) (by intro a ha _; apply Real.log_nonneg; exact_mod_cast (mem_Icc.mp ha).1)
    have hc := card_filter_le (range (2*k)) Nat.Prime
    simp only [card_range] at hc
    have hc' : ((((range (2*k)).filter Nat.Prime).card : ℕ) : ℝ) ≤ 2*k := by exact_mod_cast hc
    have kpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by dsimp [k]; omega)
    have := (lt_div_iff₀ (by linarith : 0 < ∑ m ∈ Icc 1 (2*k), Real.log m)).mp hk
    linarith
