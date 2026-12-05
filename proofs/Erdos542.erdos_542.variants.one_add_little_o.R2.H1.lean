import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R2
import Mathlib

/-!
A finite-prime localization of reciprocal-weight LCM packings.
-/

namespace Localization542
open Finset
open scoped BigOperators
open Erdos542

private def rough (x a : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ a → x < a*p

private theorem compare_rough {x a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hr : rough x a) (hl : a.lcm b ≤ x) : a ∣ b := by
  obtain ⟨u,hu⟩ := Nat.gcd_dvd_left a b
  obtain ⟨v,hv⟩ := Nat.gcd_dvd_right a b
  have hg := Nat.gcd_pos_of_pos_left b ha
  have huv : u ≤ v := by
    exact Nat.le_of_mul_le_mul_left (show a.gcd b*u ≤ a.gcd b*v by simpa only [← hu, ← hv] using hab) hg
  by_cases h : u = 1
  · have he : a = a.gcd b := by simpa [h] using hu
    exact he ▸ Nat.gcd_dvd_right a b
  obtain ⟨p,hp,hpu⟩ := Nat.exists_prime_and_dvd h
  have hu0 : 0 < u := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hu; omega
  have hpa : p ∣ a := hu ▸ dvd_trans hpu (dvd_mul_left u _)
  have hprod : a.lcm b = a*v := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc a.gcd b * a.lcm b = a*b := Nat.gcd_mul_lcm _ _
         _ = a.gcd b * (a*v) := by
           calc a*b = a*(a.gcd b*v) := congrArg (a*·) hv
                _ = _ := by ac_rfl
  exact False.elim ((hr p hp hpa).not_ge ((Nat.mul_le_mul_left a
    ((Nat.le_of_dvd hu0 hpu).trans huv)).trans (hprod ▸ hl)))

private noncomputable def candidates (x K : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 x).filter (fun a => x < K*a ∧ rough x a)

private noncomputable def packing (x K : ℕ) : Finset ℕ := by
  classical
  exact (candidates x K).filter (fun a => ∀ b ∈ candidates x K, b ∣ a → a ≤ b)

private theorem cand_spec {x K a : ℕ} : a ∈ candidates x K ↔
    (1 ≤ a ∧ a ≤ x) ∧ x < K*a ∧ rough x a := by classical simp [candidates]

private theorem pack_spec {x K a : ℕ} : a ∈ packing x K ↔
    a ∈ candidates x K ∧ ∀ b ∈ candidates x K, b ∣ a → a ≤ b := by classical simp [packing]

private theorem pack_free (x K : ℕ) : IsLcmFree x (packing x K) := by
  constructor
  · intro a h
    exact mem_Icc.mpr (cand_spec.mp (pack_spec.mp h).1).1
  · intro a ha b hb hne
    by_contra! h
    obtain ⟨hca,hma⟩ := pack_spec.mp ha
    obtain ⟨hcb,hmb⟩ := pack_spec.mp hb
    have A := cand_spec.mp hca
    have B := cand_spec.mp hcb
    rcases le_total a b with hab|hba
    · exact hne (hab.antisymm (hmb a hca (compare_rough A.1.1 hab A.2.2 h)))
    · exact hne ((hma b hcb (compare_rough B.1.1 hba B.2.2 (by rwa [Nat.lcm_comm]))).antisymm hba)

private theorem pack_div {x K a : ℕ} (ha : a ∈ candidates x K) :
    ∃ b ∈ packing x K, b ∣ a := by
  classical
  let S := (candidates x K).filter (· ∣ a)
  have h : S.Nonempty := ⟨a, mem_filter.mpr ⟨ha,dvd_refl _⟩⟩
  have hm := mem_filter.mp (show S.min' h ∈ S from min'_mem _ _)
  refine ⟨_, pack_spec.mpr ⟨hm.1, fun c hc hcd => min'_le S c (mem_filter.mpr
    ⟨hc, hcd.trans hm.2⟩)⟩, hm.2⟩

private def primes (K : ℕ) := (range (K+1)).filter Nat.Prime
private def omegaK (K m : ℕ) := ∑ p ∈ primes K, m.factorization p

private theorem extract {D r x m : ℕ} (hD : 1 ≤ D) (hm : 0 < m) (hmx : m ≤ x)
    (hx : x ≤ D*m) (hw : omegaK (D^(2^r)) m < r) :
    ∃ b ∈ packing x (D^(2^r)+1), b ∣ m := by
  let K := D^(2^r)
  let rec aux (i : ℕ) (hi : i ≤ r) (d a : ℕ) (hd : 0 < d) (ha : 0 < a)
      (hda : m = d*a) (hs : D*d ≤ D^(2^i)) (hc : omegaK K a + i < r) :
      ∃ b ∈ packing x (K+1), b ∣ m := by
    have hscale : D*d ≤ K := hs.trans (Nat.pow_le_pow_right hD (Nat.pow_le_pow_right (by decide) hi))
    have hxa : x ≤ D*d*a := by simpa only [hda, Nat.mul_assoc] using hx
    by_cases hh : rough x a
    · have hcan : a ∈ candidates x (K+1) := cand_spec.mpr
          ⟨⟨ha,(Nat.le_of_dvd hm (hda ▸ dvd_mul_left a d)).trans hmx⟩,
           lt_of_le_of_lt hxa (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hscale) ha),hh⟩
      obtain ⟨b,hb,hba⟩ := pack_div hcan
      exact ⟨b,hb,hba.trans (hda ▸ dvd_mul_left a d)⟩
    · unfold rough at hh
      push Not at hh
      obtain ⟨p,hp,hpa,hap⟩ := hh
      obtain ⟨t,ht⟩ := hpa
      have htp : 0 < t := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at ht; omega
      have hpd : p ≤ D*d := Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_comm (D*d) a] using hap.trans hxa) ha
      have hpK : p ∈ primes K := mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
      have ho : omegaK K a = 1 + omegaK K t := by
        simp only [omegaK, ht, Nat.factorization_mul hp.ne_zero htp.ne', Finsupp.add_apply, sum_add_distrib]
        simp [hp.factorization, hpK, Finsupp.single_apply, eq_comm]
      have hs' : D*(d*p) ≤ D^(2^(i+1)) := by
        calc D*(d*p) ≤ (D*d)*(D*d) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpd
             _ ≤ D^(2^i)*D^(2^i) := Nat.mul_le_mul hs hs
             _ = _ := by rw [← pow_add, pow_succ (2:ℕ) i]; congr 1; omega
      exact aux (i+1) (by omega) (d*p) t (Nat.mul_pos hd hp.pos) htp
        (by rw [hda,ht,Nat.mul_assoc]) hs' (by omega)
  termination_by r-i
  decreasing_by omega
  exact aux 0 (Nat.zero_le _) 1 m (by decide) hm (by simp) (by simp) (by simpa [K] using hw)

open Filter Topology Real ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt

private noncomputable def mu (K : ℕ) : ℝ := ∑ p ∈ primes K, 1/(p:ℝ)

private theorem zeta_mu {K : ℕ} {s : ℝ} (hs : 1 < s) :
    ∑ p ∈ primes K, 1/(p:ℝ)^s ≤ Real.log (riemannZeta (s:ℂ)).re := by
  let f (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n / ((n:ℝ)^s * Real.log n)
  have hn (n : ℕ) : 0 ≤ f n := by
    rcases n with _|n
    · simp [f]
    · exact div_nonneg (vonMangoldt_nonneg) (mul_nonneg (by positivity)
          (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)))
  have hsum : Summable f := by
    apply (Real.summable_one_div_nat_rpow.mpr hs).of_nonneg_of_le hn
    intro n
    by_cases h : 1 < n
    · have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast h)
      have hr : 0 < (n:ℝ)^s := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
      exact (div_le_div_iff₀ (mul_pos hr hl) hr).mpr (by
        nlinarith [mul_le_mul_of_nonneg_right (vonMangoldt_le_log (n := n)) hr.le])
    · interval_cases n <;> simp [f, Real.zero_rpow (by linarith : s ≠ 0)]
  rw [log_riemannZeta_eq hs]
  calc ∑ p ∈ primes K, 1/(p:ℝ)^s = ∑ p ∈ primes K, f p := by
         apply sum_congr rfl
         intro p hp
         have h := (mem_filter.mp hp).2
         simp [f, vonMangoldt_apply_prime h, h.log_ne_zero, field]
       _ ≤ _ := hsum.sum_le_tsum _ (fun n _ => hn n)

private theorem mean_bound {D : ℕ} (hD : 2 ≤ D) :
    ∀ᶠ r : ℕ in atTop, mu (D^(2^r)) ≤ (9/10:ℝ)*r := by
  let t (r : ℕ) : ℝ := (1/2:ℝ)^r / (10*D)
  have hD' : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have ht (r : ℕ) : 0 < t r := by dsimp [t]; positivity
  have htlim : Tendsto t atTop (𝓝 0) := by
    simpa [t] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).div_const (10*(D:ℝ))
  have hs1 : Tendsto (fun r => 1+t r) atTop (𝓝 1) := by simpa using tendsto_const_nhds.add htlim
  have hc : ContinuousAt (fun u : ℝ => Real.log (riemannZeta₁ (u:ℂ)).re) 1 := by
    exact ((Complex.continuous_re.comp (differentiable_riemannZeta₁.continuous.comp Complex.continuous_ofReal)).continuousAt).log (by simp)
  have hsmall : ∀ᶠ r in atTop, Real.log (riemannZeta₁ ((1+t r:ℝ):ℂ)).re ≤ 1 := by
    have H := hc.tendsto.comp hs1
    exact H.eventually_le_const (by simp)
  have hex : ∀ᶠ r : ℕ in atTop, (6/5:ℝ)*(Real.log (10*D)+1) ≤ r/20 := by
    have H := eventually_ge_atTop (⌈20*((6/5:ℝ)*(Real.log (10*D)+1))⌉₊)
    filter_upwards [H] with r hr
    have := (Nat.le_ceil (20*((6/5:ℝ)*(Real.log (10*D)+1)))).trans (Nat.cast_le.mpr hr)
    linarith
  filter_upwards [hsmall,hex] with r hr hsize
  let K := D^(2^r)
  have hs : 1 < 1+t r := by linarith [ht r]
  have hpow (p : ℕ) (hp : p ∈ primes K) : (p:ℝ)^(t r) ≤ 6/5 := by
    have h := mem_filter.mp hp
    have hp' : (0:ℝ) < p := by exact_mod_cast h.2.pos
    have hpk : p ≤ D^(2^r) := Nat.le_of_lt_succ (mem_range.mp h.1)
    have hlog := Real.log_le_log hp' (Nat.cast_le.mpr hpk)
    push_cast at hlog
    rw [Real.log_pow] at hlog
    push_cast at hlog
    rw [Real.rpow_def_of_pos hp']
    have hg : Real.log p*t r ≤ 1/10 := by
      apply le_trans (mul_le_mul_of_nonneg_right hlog (ht r).le)
      have hcancel : (2:ℝ)^r*(1/2:ℝ)^r = 1 := by rw [←mul_pow]; norm_num
      dsimp [t]
      field_simp
      nlinarith [Real.log_le_sub_one_of_pos hD', congrArg (·*Real.log D) hcancel]
    exact (Real.exp_le_exp.mpr hg).trans ((Real.exp_bound_div_one_sub_of_interval
      (by norm_num : 0 ≤ (1/10:ℝ)) (by norm_num)).trans (by norm_num))
  have hmu : mu K ≤ 6/5 * Real.log (riemannZeta ((1+t r : ℝ):ℂ)).re := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (zeta_mu (K:=K) hs) (by norm_num : (0:ℝ) ≤ 6/5))
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hp0 : (0:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.pos
    rw [Real.rpow_add hp0, Real.rpow_one]
    have := hpow p hp
    have : 0 < (p:ℝ) ^ t r := Real.rpow_pos_of_pos hp0 _
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (hpow p hp) hp0.le]
  rw [log_riemannZeta_eq_neg_log_sub_add_ofReal hs, add_sub_cancel_left] at hmu
  have htlog : Real.log (t r) = -(r*Real.log 2)-Real.log (10*D) := by
    simp [t, Real.log_div, Real.log_pow, hD'.ne', neg_mul, mul_neg]
  rw [htlog] at hmu
  nlinarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg r : (0:ℝ) ≤ r)]

private def ind (d m : ℕ) : ℝ := if d ∣ m then 1 else 0
private noncomputable def W (K m : ℕ) : ℝ := ∑ p ∈ primes K, ind p m
private theorem ind_nn (d m : ℕ) : 0 ≤ ind d m := by simp [ind]; split <;> norm_num

private theorem sum_ind (d x : ℕ) :
    ∑ j ∈ range x, ind d (j+1) = (↑(x/d):ℝ) := by simp [ind, Nat.card_multiples]

private theorem floor_lower {x p : ℕ} (hp : 0 < p) : (x:ℝ)/p - 1 ≤ (↑(x/p):ℝ) := by
  have h : x < (x/p+1)*p := by simpa only [Nat.mul_comm p _] using Nat.lt_mul_div_succ x hp
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  rw [sub_le_iff_le_add, div_le_iff₀ hp']
  exact_mod_cast h.le

private theorem variance (x K : ℕ) (hx : (primes K).card ≤ x) :
    ∑ j ∈ range x, (W K (j+1)-mu K)^2 ≤ 3*x*mu K := by
  let P := primes K
  have hm : 0 ≤ mu K := by dsimp [mu]; positivity
  have h1 : (x:ℝ)*mu K-P.card ≤ ∑ j ∈ range x, W K (j+1) := by
    simp only [W,sum_comm (s := range x) (t := primes K),sum_ind]
    unfold mu
    rw [mul_sum]
    calc _ = ∑ p ∈ P, ((x:ℝ)/p-1) := by simp [sum_sub_distrib,P,div_eq_mul_inv]
         _ ≤ _ := sum_le_sum (fun p hp => floor_lower (mem_filter.mp hp).2.pos)
  have pair (p q : ℕ) (hp : p ∈ P) (hq : q ∈ P) :
      (∑ j ∈ range x, ind p (j+1)*ind q (j+1)) ≤
      (x:ℝ)*(1/(p:ℝ))*(1/(q:ℝ)) + if p=q then (x:ℝ)/p else 0 := by
    by_cases h : p=q
    · subst q
      have hi (j : ℕ) : ind p j * ind p j = ind p j := by by_cases h : p ∣ j <;> simp [ind,h]
      simp only [hi,sum_ind,if_true,ite_true]
      linarith [Nat.cast_div_le (m:=x) (n:=p) (α:=ℝ), show 0 ≤ (x:ℝ)*(1/(p:ℝ))*(1/(p:ℝ)) by positivity]
    · have hco := (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr h
      have hi (j : ℕ) : ind p j * ind q j = ind (p*q) j := by
        simp only [ind]
        by_cases hp' : p ∣ j <;> by_cases hq' : q ∣ j
        · simp [hp',hq',hco.mul_dvd_of_dvd_of_dvd hp' hq']
        · have hn : ¬p*q ∣ j := fun hh => hq' ((dvd_mul_left q p).trans hh)
          simp [hp',hq',hn]
        · have hn : ¬p*q ∣ j := fun hh => hp' ((dvd_mul_right p q).trans hh)
          simp [hp',hq',hn]
        · have hn : ¬p*q ∣ j := fun hh => hp' ((dvd_mul_right p q).trans hh)
          simp [hp',hq',hn]
      simp only [hi,sum_ind,if_neg h,add_zero]
      simpa [Nat.cast_mul,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using (Nat.cast_div_le (m:=x) (n:=p*q) (α:=ℝ))
  have h2 : ∑ j ∈ range x, (W K (j+1))^2 ≤ (x:ℝ)*mu K*mu K + x*mu K := by
    calc _ = ∑ p ∈ P, ∑ q ∈ P, ∑ j ∈ range x, ind p (j+1)*ind q (j+1) := by
            simp only [W,sq,sum_mul,mul_sum,P]
            rw [sum_comm (s:=range x)]
            apply sum_congr rfl
            intro p hp
            rw [sum_comm]
            simp only [mul_comm]
         _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((x:ℝ)*(1/(p:ℝ))*(1/(q:ℝ)) + if p=q then (x:ℝ)/p else 0) :=
           sum_le_sum fun p hp => sum_le_sum fun q hq => pair p q hp hq
         _ = _ := by
           simp [sum_add_distrib, ←mul_sum, ←sum_mul, mu, P, div_eq_mul_inv, eq_comm]
  have hcard : (P.card:ℝ) ≤ x := by exact_mod_cast hx
  calc _ = (∑ j ∈ range x, (W K (j+1))^2) - 2*mu K*(∑ j ∈ range x, W K (j+1)) +
           x*(mu K)^2 := by
            rw [show (fun j => (W K (j+1)-mu K)^2) = (fun j => (W K (j+1))^2 - (2*mu K)*W K (j+1) + (mu K)^2) by funext; ring]
            simp [sum_add_distrib,sum_sub_distrib,mul_sum]
       _ ≤ _ := by
         nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hm),
           mul_le_mul_of_nonneg_right hcard hm]

private noncomputable def C : ℝ := 2 * ∑' n : ℕ, 1/(n:ℝ)^2

private theorem excess_point {p m x : ℕ} (hp : p.Prime) (hm : 0 < m) (hmx : m ≤ x) :
    (m.factorization p : ℝ) = ind p m + ∑ e ∈ range x, ind (p^(e+2)) m := by
  have hb : m < p^(x+2) := lt_of_le_of_lt hmx (lt_trans (Nat.lt_succ_self x)
    ((Nat.lt_two_pow_self (n:=x+1)).trans_le (Nat.pow_le_pow_left hp.two_le _)
      |>.trans_le (Nat.pow_le_pow_right hp.one_le (by omega))))
  rw [Nat.factorization_eq_card_pow_dvd_of_lt hp hm hb, ←sum_boole, sum_Ico_eq_sum_range]
  rw [show x+2-1=x+1 by omega, sum_range_succ']
  simp [ind, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, add_comm]

private theorem excess_nonneg {K m : ℕ} (hm : 0 < m) : W K m ≤ (omegaK K m:ℝ) := by
  simp only [W,omegaK,Nat.cast_sum]
  apply sum_le_sum
  intro p hp
  rw [excess_point (mem_filter.mp hp).2 hm (le_refl m)]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => ind_nn _ _)

private theorem excess (x K : ℕ) :
    (∑ j ∈ range x, ((omegaK K (j+1):ℝ)-W K (j+1))) ≤ x*C := by
  let P := primes K
  have hi (j : ℕ) (hj : j ∈ range x) : (omegaK K (j+1):ℝ)-W K (j+1) =
      ∑ p ∈ P, ∑ e ∈ range x, ind (p^(e+2)) (j+1) := by
    simp only [omegaK,W,Nat.cast_sum, ←sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    rw [excess_point (mem_filter.mp hp).2 (Nat.succ_pos _) (mem_range.mp hj)]
    ring
  have hb (p : ℕ) (hp : p ∈ P) : (∑ e ∈ range x, (↑(x/(p^(e+2))):ℝ)) ≤ x*(2/(p:ℝ)^2) := by
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have hpow (e : ℕ) : ((1/(p:ℝ))^e) ≤ (1/2:ℝ)^e := by
      gcongr
    calc _ ≤ ∑ e ∈ range x, ((x:ℝ)/(p:ℝ)^2)*(1/2:ℝ)^e := by
            apply sum_le_sum
            intro e he
            apply (Nat.cast_div_le (α:=ℝ)).trans
            push_cast
            calc _ = ((x:ℝ)/(p:ℝ)^2)*(1/(p:ℝ))^e := by simp [pow_add,div_eq_mul_inv]; ring
                 _ ≤ _ := mul_le_mul_of_nonneg_left (hpow e) (by positivity)
         _ ≤ _ := by
           rw [←mul_sum]
           have := mul_le_mul_of_nonneg_left (sum_geometric_two_le x) (show (0:ℝ) ≤ x/(p:ℝ)^2 by positivity)
           simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
  calc _ = ∑ p ∈ P, ∑ e ∈ range x, (↑(x/(p^(e+2))):ℝ) := by
          rw [sum_congr rfl hi, sum_comm]
          apply sum_congr rfl
          intro p hp
          rw [sum_comm]
          simp only [sum_ind]
       _ ≤ ∑ p ∈ P, (x:ℝ)*(2/(p:ℝ)^2) := sum_le_sum hb
       _ ≤ _ := by
         have H : Summable (fun n : ℕ => 1/(n:ℝ)^2) := by
           simpa using (Real.summable_one_div_nat_rpow.mpr (show (1:ℝ)<2 by norm_num))
         have HH := H.sum_le_tsum P (by intros; positivity)
         dsimp [C]
         calc _ = (x*2:ℝ)*∑ p ∈ P, 1/(p:ℝ)^2 := by simp [mul_sum,div_eq_mul_inv,mul_assoc]
              _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left HH (show (0:ℝ) ≤ x*2 by positivity)]

/-- Deficient coverage is paid for by a short initial interval, by large deviations
of the number of distinct small prime divisors, or by repeated prime factors. -/
private theorem weight_bound {D r x : ℕ} (hD : 2 ≤ D) (hr : 0 < r) (hx : 0 < x)
    (hcard : (primes (D^(2^r))).card ≤ x) (hmu : mu (D^(2^r)) ≤ 9/10*r) :
    1 - (1/(D:ℝ) + (1200+20*C)/r) ≤ ∑ b ∈ packing x (D^(2^r)+1), (1:ℝ)/b := by
  classical
  let K := D^(2^r)
  let B := packing x (K+1)
  let small (j : ℕ) : ℝ := if j < x/D then 1 else 0
  let cov (j : ℕ) := ∑ b ∈ B, ind b (j+1)
  have hc (j : ℕ) : 0 ≤ cov j := sum_nonneg (fun _ _ => ind_nn _ _)
  have hs (j : ℕ) : 0 ≤ small j := by dsimp [small]; split <;> norm_num
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hm' : (0:ℝ) ≤ mu K := by dsimp [mu]; positivity
  have hs1 : (∑ j ∈ range x, small j) ≤ (x:ℝ)/D := by
    have h : ((range x).filter (· < x/D)) = range (x/D) := by
      ext j
      simp only [mem_filter,mem_range,and_iff_right_iff_imp]
      exact fun h => lt_of_lt_of_le h (Nat.div_le_self _ _)
    simpa only [small,sum_boole,h,card_range] using (show (↑(x/D):ℝ) ≤ (x:ℝ)/D from Nat.cast_div_le)
  have hcov : (∑ j ∈ range x, cov j) ≤ x*∑ b ∈ B, (1:ℝ)/b := by
    simp only [cov,sum_comm (s:=range x) (t:=B),sum_ind,mul_sum]
    exact sum_le_sum (fun b _ => by simpa [div_eq_mul_inv] using (Nat.cast_div_le (m:=x) (n:=b) (α:=ℝ)))
  let U (j : ℕ) := (W K (j+1)-mu K)^2
  let V (j : ℕ) := (omegaK K (j+1):ℝ)-W K (j+1)
  have hu (j : ℕ) : 0 ≤ U j := sq_nonneg _
  have hv (j : ℕ) : 0 ≤ V j := sub_nonneg.mpr (excess_nonneg (Nat.succ_pos _))
  have hmajor (j : ℕ) (hj : j ∈ range x) :
      1 ≤ small j + cov j + (400/(r:ℝ)^2)*U j + (20/(r:ℝ))*V j := by
    have h1 : 0 ≤ (400/(r:ℝ)^2)*U j := mul_nonneg (by positivity) (hu j)
    have h2 : 0 ≤ (20/(r:ℝ))*V j := mul_nonneg (by positivity) (hv j)
    by_cases h : j < x/D
    · have : small j = 1 := if_pos h
      linarith [hc j]
    by_cases hh : omegaK K (j+1) < r
    · have hxm : x ≤ D*(j+1) := by
        have := Nat.lt_mul_div_succ x (show 0<D by omega)
        exact this.le.trans (Nat.mul_le_mul_left _ (by omega))
      obtain ⟨b,hb,hd⟩ := extract (by omega : 1≤D) (Nat.succ_pos j) (mem_range.mp hj) hxm hh
      have Hb := single_le_sum (f:=fun b => ind b (j+1)) (fun b _ => ind_nn _ _) (show b ∈ B from hb)
      have HH : 1 ≤ cov j := by simpa [ind,hd,cov] using Hb
      linarith [hs j]
    have hn : (r:ℝ) ≤ omegaK K (j+1) := by exact_mod_cast (Nat.le_of_not_gt hh)
    by_cases hd : (r:ℝ)/20 ≤ V j
    · have : 1 ≤ (20/(r:ℝ))*V j := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hr']; linarith
      linarith [hs j,hc j]
    · have hg : (r:ℝ)/20 ≤ W K (j+1)-mu K := by dsimp [V] at hd; change mu K ≤ _ at hmu; linarith
      have hh' : ((r:ℝ)/20)^2 ≤ U j := by
        exact sq_le_sq' (by linarith) hg
      have : 1 ≤ (400/(r:ℝ)^2)*U j := by
        rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hr')]
        nlinarith
      linarith [hs j,hc j]
  have H := sum_le_sum hmajor
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one,sum_add_distrib,←mul_sum] at H
  have hvar : ∑ j ∈ range x, U j ≤ 3*x*mu K := variance _ _ hcard
  have hexc : ∑ j ∈ range x, V j ≤ x*C := excess _ _
  have hmu' : mu K ≤ r := by change mu K ≤ _ at hmu; linarith
  have hvar' : ∑ j ∈ range x, U j ≤ 3*x*r :=
    hvar.trans (mul_le_mul_of_nonneg_left hmu' (by positivity))
  have HH : (x:ℝ) ≤ x/D + x*(∑ b ∈ B, (1:ℝ)/b) + (400/(r:ℝ)^2)*(3*x*r) + (20/(r:ℝ))*(x*C) := by
    linarith [mul_le_mul_of_nonneg_left hvar' (show (0:ℝ) ≤ 400/(r:ℝ)^2 by positivity),
              mul_le_mul_of_nonneg_left hexc (show (0:ℝ) ≤ 20/(r:ℝ) by positivity)]
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  change _ ≤ ∑ b ∈ B, (1:ℝ)/b
  apply le_of_mul_le_mul_left (a:= (x:ℝ)) _ hx'
  calc _ = (x:ℝ) - (x/D + (400/(r:ℝ)^2)*(3*x*r) + (20/(r:ℝ))*(x*C)) := by
             field_simp; ring
       _ ≤ _ := by linarith

end Localization542

open Localization542 Finset Filter Erdos542 in
theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2.H1 := by
  classical
  intro η hη
  obtain ⟨D,hD0⟩ := exists_nat_gt (2/η+2)
  have hd : (2:ℝ)/η > 0 := by positivity
  have hD : 2 ≤ D := by exact_mod_cast (show (2:ℝ) ≤ D by linarith)
  have hD' : (0:ℝ) < D := by linarith
  have hinv : 1/(D:ℝ) ≤ η/2 := by
    have hh := (div_lt_iff₀ hη).mp (show 2/η < D by linarith)
    rw [div_le_iff₀ hD']; nlinarith
  have hC : 0 ≤ C := by unfold C; positivity
  have hp := mean_bound hD
  have ht := eventually_ge_atTop (⌈(2*(1200+20*C))/η⌉₊ + 1)
  obtain ⟨r,hmu,hr0⟩ := (hp.and ht).exists
  have hr : 0 < r := by omega
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hb := (Nat.le_ceil ((2*(1200+20*C))/η)).trans (Nat.cast_le.mpr (by omega : ⌈(2*(1200+20*C))/η⌉₊ ≤ r))
  have he : (1200+20*C)/r ≤ η/2 := by
    rw [div_le_iff₀ hr']
    have := (div_le_iff₀ hη).mp hb
    linarith
  let K := D^(2^r)
  let N := (primes K).card
  refine ⟨max (K+1) (N+1), by omega, fun x hx => ?_⟩
  by_cases h : N ≤ x
  · refine ⟨packing x (K+1), pack_free _ _, ?_, ?_⟩
    · intro b hb
      exact (cand_spec.mp (pack_spec.mp hb).1).2.1.trans_le
        (Nat.mul_le_mul_right _ (le_max_left _ _))
    · have H := weight_bound hD hr hx h hmu
      linarith
  · refine ⟨{1}, ?_, ?_, ?_⟩
    · constructor
      · simpa using hx
      · simp
    · intro b hb
      have := mem_singleton.mp hb
      subst b
      simp only [mul_one]
      omega
    · simp; linarith
