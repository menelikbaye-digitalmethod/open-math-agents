import OMAStatements.S_oeis_a275975

-- Problem: oeis-a275975
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a275975.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A275975

open Finset PowerSeries

noncomputable section

noncomputable def phi (e : ℕ) : ℤ := by
  classical
  exact if h : ∃ k : ℕ, e = 2 ^ k then (-1 : ℤ) ^ h.choose else 0

noncomputable def base : PowerSeries ℤ := PowerSeries.mk phi

theorem phi_pow (k : ℕ) : phi (2 ^ k) = (-1 : ℤ) ^ k := by
  classical
  simp [phi]

theorem phi_other {e : ℕ} (h : ¬ ∃ k : ℕ, e = 2 ^ k) : phi e = 0 := by
  classical
  simp [phi, h]

private abbrev wt (e : ℕ) : ℕ := e.bitIndices.length

theorem base_pow_coeff (k : ℕ) : coeff (2^k) base = (-1 : ℤ)^k := by
  simp [base, coeff_mk, phi_pow]

theorem base_other_coeff (e : ℕ) (h : ¬ ∃ k : ℕ, e = 2^k) :
    coeff e base = 0 := by
  simp [base, coeff_mk, phi_other h]

theorem base_coeff_bound (e : ℕ) : |coeff e base| ≤ 1 := by
  by_cases h : ∃ k : ℕ, e = 2^k
  · obtain ⟨k,rfl⟩ := h
    simp [base_pow_coeff, abs_pow]
  · simp [base_other_coeff e h]

private theorem wt_even (e : ℕ) : wt (2*e) = wt e := by simp [wt]
private theorem wt_odd (e : ℕ) : wt (2*e+1) = wt e + 1 := by simp [wt]

private theorem wt_succ (e : ℕ) : wt (e+1) ≤ wt e + 1 := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rcases Nat.even_or_odd' e with ⟨v, rfl | rfl⟩
    · rw [wt_even, wt_odd]
    · rw [show 2*v+1+1 = 2*(v+1) by omega, wt_even, wt_odd]
      have := ih v (by omega)
      omega

private theorem wt_add_bit (k e : ℕ) :
    wt (e+2^k) ≤ wt e + 1 ∧
    (k ∉ (e+2^k).bitIndices → wt (e+2^k) ≤ wt e) := by
  induction k generalizing e with
  | zero =>
    simp only [pow_zero]
    refine ⟨wt_succ e, ?_⟩
    rcases Nat.even_or_odd' e with ⟨v, rfl | rfl⟩
    · simp
    · rw [show 2*v+1+1 = 2*(v+1) by omega, wt_even, wt_odd]
      exact fun _ => wt_succ v
  | succ k ih =>
    rcases Nat.even_or_odd' e with ⟨v, rfl | rfl⟩
    · rw [show 2*v+2^(k+1) = 2*(v+2^k) by rw [pow_succ]; omega, wt_even, wt_even]
      simpa using ih v
    · rw [show 2*v+1+2^(k+1) = 2*(v+2^k)+1 by rw [pow_succ]; omega, wt_odd, wt_odd]
      simpa using ih v

theorem support_pow {e j : ℕ} (h : j < e.bitIndices.length) :
    PowerSeries.coeff e (base ^ j) = 0 := by
  induction j generalizing e with
  | zero =>
    have he : e ≠ 0 := by rintro rfl; simp at h
    simp [coeff_one, he]
  | succ j ih =>
    rw [pow_succ, coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨x,y⟩ hxy
    have hsum : x+y=e := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
    by_cases hy : ∃ k : ℕ, y=2^k
    · obtain ⟨k,rfl⟩ := hy
      have hw := (wt_add_bit k x).1
      rw [hsum] at hw
      change j+1 < wt e at h
      rw [ih (e := x) (by change j < wt x; omega), zero_mul]
    · simp [base,coeff_mk,phi_other hy]

private theorem bits_card (s : Finset ℕ) :
    wt (∑ i ∈ s, 2^i) = s.card := by
  exact (List.toFinset_card_of_nodup Nat.bitIndices_nodup).symm.trans (congrArg Finset.card (Finset.toFinset_bitIndices_sum_two_pow s))

private theorem erase_bit (s : Finset ℕ) {k : ℕ} (hk : k ∈ s) :
    (∑ i ∈ s.erase k, 2^i) + 2^k = ∑ i ∈ s, 2^i := by
  exact Finset.sum_erase_add _ _ hk

theorem coeff_at_set (s : Finset ℕ) (hs : ∀ i ∈ s, Even i) :
    PowerSeries.coeff (∑ i ∈ s, 2^i) (base^s.card) = (s.card.factorial : ℤ) := by
  classical
  suffices ∀ J : ℕ, ∀ s : Finset ℕ, s.card = J → (∀ i ∈ s, Even i) →
      coeff (∑ i ∈ s, 2^i) (base^J) = (J.factorial : ℤ) from this _ s rfl hs
  intro J
  induction J with
  | zero =>
    intro s h _
    have he := Finset.card_eq_zero.mp h
    simp [he]
  | succ J ih =>
    intro s hc hs
    let m := ∑ i ∈ s, 2^i
    let pair := fun k : ℕ => (m - 2^k, 2^k)
    have hsub : s.image pair ⊆ Finset.HasAntidiagonal.antidiagonal m := by
      intro z hz
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
      have hh := erase_bit s hk
      change (∑ i ∈ s.erase k, 2^i) + 2^k = m at hh
      apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
      change m-2^k+2^k=m
      omega
    have hzero : ∀ z ∈ Finset.HasAntidiagonal.antidiagonal m, z ∉ s.image pair →
        coeff z.1 (base^J) * coeff z.2 base = 0 := by
      rintro ⟨x,y⟩ hxy hnot
      have he : x+y=m := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
      by_cases hy : ∃ k : ℕ, y=2^k
      · obtain ⟨k,rfl⟩ := hy
        have hks : k ∉ s := fun hk => hnot <| Finset.mem_image.mpr
          ⟨k,hk,Prod.ext (by change m-2^k=x; omega) rfl⟩
        have hkbit : k ∉ (x+2^k).bitIndices := by
          rw [he]
          simpa only [← List.mem_toFinset,Finset.toFinset_bitIndices_sum_two_pow,m] using hks
        have hh := (wt_add_bit k x).2 hkbit
        rw [he] at hh
        have hw : wt m = J+1 := (bits_card s).trans hc
        rw [show coeff x (base^J) = 0 from support_pow (by change J < wt x; omega),zero_mul]
      · simp [base,coeff_mk,phi_other hy]
    change coeff m (base^(J+1)) = _
    rw [pow_succ, coeff_mul, ← Finset.sum_subset hsub hzero]
    rw [Finset.sum_image (by
      intro k hk l hl hkl
      exact Nat.pow_right_injective (by decide : 2 ≤ 2) (congrArg Prod.snd hkl))]
    calc
      _ = ∑ _k ∈ s, (J.factorial : ℤ) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hcard : (s.erase k).card = J := by rw [Finset.card_erase_of_mem hk,hc]; omega
        have herase := ih (s.erase k) hcard (fun i hi => hs i (Finset.mem_of_mem_erase hi))
        have he := erase_bit s hk
        change (∑ i ∈ s.erase k, 2^i) + 2^k = m at he
        change coeff (m-2^k) (base^J) * coeff (2^k) base = _
        rw [show m-2^k = ∑ i ∈ s.erase k, 2^i by omega, herase]
        simp [base, coeff_mk, phi_pow, (hs k hk).neg_one_pow]
      _ = _ := by simp [hc, Nat.factorial_succ, mul_comm]

private theorem wt_join (q u d : ℕ) (hd : d < 2^q) :
    wt (2^q*u+d) = wt u + wt d := by
  induction q generalizing d with
  | zero =>
    have : d = 0 := by simpa only [pow_zero, Nat.lt_one_iff] using hd
    simp [this, wt]
  | succ q ih =>
    rcases Nat.even_or_odd' d with ⟨v, rfl | rfl⟩
    · have hv : v < 2^q := by rw [pow_succ] at hd; omega
      rw [show 2^(q+1)*u+2*v = 2*(2^q*u+v) by rw [pow_succ]; ring,
        wt_even, wt_even, ih _ hv]
    · have hv : v < 2^q := by rw [pow_succ] at hd; omega
      rw [show 2^(q+1)*u+(2*v+1) = 2*(2^q*u+v)+1 by rw [pow_succ]; ring,
        wt_odd, wt_odd, ih _ hv]
      omega

private theorem wt_ones (q : ℕ) : wt (2^q-1) = q := by
  induction q with
  | zero => simp [wt]
  | succ q ih =>
    have hp : 0 < 2^q := by positivity
    rw [show 2^(q+1)-1 = 2*(2^q-1)+1 by rw [pow_succ]; omega, wt_odd, ih]

private theorem wt_positive (d : ℕ) (hd : 0 < d) : 0 < wt d := by
  by_contra! h
  have hz : d.bitIndices = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
  have he := Nat.sum_map_two_pow_bitIndices d
  simp [hz] at he
  omega

private theorem wt_left (q u d h : ℕ) (hu : 0 < u) (hd : 0 < d)
    (hdh : d ≤ h) (hh : h ≤ q) : q-h ≤ wt (2^q*u-d) := by
  have hdh' : d < 2^h := lt_of_le_of_lt hdh h.lt_two_pow_self
  have hq : d < 2^q := hdh'.trans_le (Nat.pow_le_pow_right (by decide) hh)
  have hu' : u-1+1=u := by omega
  have hsplit : 2^q*(u-1) + 2^q = 2^q*u := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, hu']
  rw [show 2^q*u-d = 2^q*(u-1)+(2^q-d) by omega,
      wt_join _ _ _ (by omega)]
  have hprod : 2^h * 2^(q-h) = 2^q := by rw [← pow_add, Nat.add_sub_of_le hh]
  have hpow : 0 < 2^(q-h) := by positivity
  have hsplit' : 2^h*(2^(q-h)-1) + 2^h = 2^q := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), hprod]
  rw [show 2^q-d = 2^h*(2^(q-h)-1)+(2^h-d) by omega,
      wt_join _ _ _ (by omega), wt_ones]
  omega

private def bits (a J : ℕ) : Finset ℕ :=
  (Finset.range J).image (fun i => 2*(a+i))

private theorem bits_count (a J : ℕ) : (bits a J).card = J := by
  rw [bits,Finset.card_image_of_injective _ (by intro i j he; dsimp at he; omega),
    Finset.card_range]

private theorem bits_sum (a J : ℕ) : (∑ i ∈ bits a J, 2^i) =
    2^(2*a) * ∑ i ∈ Finset.range J, 2^(2*i) := by
  rw [bits,Finset.sum_image (by intro i hi j hj he; dsimp at he; omega),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.mul_add,pow_add]

theorem coeff_gaps (J h : ℕ) (hJ : 0 < J) :
    ∃ u : ℕ, 0 < u ∧ ∀ a : ℕ, h + J + 1 ≤ a →
      let t := 2^(2*a)
      let m := t*u
      m.bitIndices.length = J ∧
      PowerSeries.coeff m (base^J) = (J.factorial : ℤ) ∧
      (∀ e : ℕ, e < m → m ≤ e + h → J < e.bitIndices.length) ∧
      (∀ e : ℕ, m < e → e < m+t → J < e.bitIndices.length) := by
  let u := ∑ i ∈ Finset.range J, 2^(2*i)
  have hu : 0 < u := by
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨0,Finset.mem_range.mpr hJ,by simp⟩
  refine ⟨u,hu,?_⟩
  intro a ha
  dsimp only
  have he : (∑ i ∈ bits a J, 2^i) = 2^(2*a)*u := bits_sum a J
  have hw := bits_card (bits a J)
  rw [he,bits_count] at hw
  refine ⟨hw, ?_, ?_, ?_⟩
  · have hh := coeff_at_set (bits a J) (by
          intro k hk
          obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
          exact even_two_mul _)
    rwa [he,bits_count] at hh
  · intro e hlow hhigh
    have hw' := wt_left (2*a) u (2^(2*a)*u-e) h hu (by omega) (by omega) (by omega)
    have hsub : 2^(2*a)*u-(2^(2*a)*u-e)=e := by omega
    rw [hsub] at hw'
    change J < wt e
    omega
  · intro e hlow hhigh
    let d := e-2^(2*a)*u
    have hd : 0 < d := by dsimp [d]; omega
    have hd' : d < 2^(2*a) := by dsimp [d]; omega
    have hsum : 2^(2*a)*u+d=e := by dsimp [d]; omega
    have hw' := wt_join (2*a) u d hd'
    rw [hsum] at hw'
    have hwu : wt u = J := by simpa [wt] using hw
    have := wt_positive d hd
    change J < wt e
    omega

end
end A275975

open Finset Filter
open scoped BigOperators Topology

namespace A275975

noncomputable section

def weighted (f : PowerSeries ℤ) (x : ℝ) (e : ℕ) : ℝ :=
  (PowerSeries.coeff e f : ℤ) * x^e

theorem weighted_mul (f g : PowerSeries ℤ) (x : ℝ) (e : ℕ) :
    weighted (f*g) x e =
      ∑ kl ∈ antidiagonal e, weighted f x kl.1 * weighted g x kl.2 := by
  simp only [weighted, PowerSeries.coeff_mul, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  refine sum_congr rfl fun kl hk => ?_
  have hkl : kl.1 + kl.2 = e := by simpa using hk
  rw [← hkl, pow_add]
  ring

theorem pow_hasSum {f : PowerSeries ℤ} {x y : ℝ}
    (hf : HasSum (weighted f x) y) (j : ℕ) :
    HasSum (weighted (f^j) x) (y^j) := by
  induction j with
  | zero =>
    convert (hasSum_ite_eq (0 : ℕ) (1 : ℝ)) using 1
    · funext e
      simp [weighted, PowerSeries.coeff_one]
      split <;> simp_all
    · simp
  | succ j ih =>
    simp only [pow_succ, funext (weighted_mul (f^j) f x)]
    have h₁ := ih.summable.norm
    have h₂ := hf.summable.norm
    rw [← ih.tsum_eq, ← hf.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h₁ h₂]
    exact (summable_norm_sum_mul_antidiagonal_of_summable_norm h₁ h₂).of_norm.hasSum

def polySeries (p : Polynomial ℤ) (f : PowerSeries ℤ) : PowerSeries ℤ :=
  ∑ j ∈ p.support, PowerSeries.C (p.coeff j) * f^j

theorem polyCoeff (p : Polynomial ℤ) (f : PowerSeries ℤ) (e : ℕ) :
    PowerSeries.coeff e (polySeries p f) =
      ∑ j ∈ p.support, p.coeff j * PowerSeries.coeff e (f^j) := by
  simp only [polySeries, map_sum, PowerSeries.coeff_C_mul]

theorem poly_hasSum {f : PowerSeries ℤ} {x y : ℝ}
    (hf : HasSum (weighted f x) y) (p : Polynomial ℤ) :
    HasSum (weighted (polySeries p f) x) (Polynomial.aeval y p) := by
  have h := hasSum_sum (s := p.support)
    (fun j _ => (pow_hasSum hf j).mul_left (p.coeff j : ℝ))
  have hval : Polynomial.aeval y p = ∑ j ∈ p.support, (p.coeff j : ℝ)*y^j := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
    rfl
  rw [hval]
  have hfun : weighted (polySeries p f) x = fun e => ∑ j ∈ p.support, (p.coeff j : ℝ)*weighted (f^j) x e := by
    funext e
    simp [weighted, polyCoeff, Finset.sum_mul, mul_assoc]
  rw [hfun]
  exact h

theorem sparse_summable {f : PowerSeries ℤ}
    (h : ∀ e, |PowerSeries.coeff e f| ≤ 1) {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    Summable (weighted f x) := by
  apply Summable.of_norm_bounded (g := fun e : ℕ => x^e)
    (summable_geometric_of_lt_one hx.le hx')
  intro e
  have he : |((PowerSeries.coeff e f : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h e
  simpa [weighted, Real.norm_eq_abs, abs_mul, abs_of_pos hx] using
    (mul_le_mul_of_nonneg_right he (pow_nonneg hx.le e))

theorem sparse_half {f : PowerSeries ℤ}
    (hpow : ∀ k : ℕ, PowerSeries.coeff (2^k) f = (-1 : ℤ)^k)
    (hrest : ∀ e : ℕ, (¬ ∃ k : ℕ, e = 2^k) → PowerSeries.coeff e f = 0)
    (hb : ∀ e, |PowerSeries.coeff e f| ≤ 1) :
    HasSum (weighted f (1/2)) OMA.S_oeis_a275975.c := by
  have hs := sparse_summable hb (x := 1/2) (by norm_num) (by norm_num)
  convert hs.hasSum using 1
  unfold OMA.S_oeis_a275975.c
  have hi : Function.Injective (fun k : ℕ => 2^k : ℕ → ℕ) := by
    exact pow_right_injective₀ (by decide : 0 < (2 : ℕ)) (by decide)
  rw [← hi.tsum_eq (f := weighted f (1/2)) (by
    intro e he
    simp only [Function.mem_support, ne_eq] at he
    by_contra hn
    apply he
    simp [weighted, hrest e (by simpa [Set.mem_range, eq_comm] using hn)])]
  apply tsum_congr
  intro k
  simp [weighted, hpow, div_eq_mul_inv]

end

end A275975


open Finset Filter
open scoped Topology

namespace A275975

theorem prefix_large (f : ℕ → ℤ) (m t h : ℕ) (ht : 0 < t)
    (hb : f m ≠ 0) (hh : (f m).natAbs < 2^h)
    (hl : ∀ e < m, m ≤ e+h → f e = 0)
    (hr : ∀ e, m < e → e < m+t → f e = 0) :
    1 ≤ |(2:ℝ)^m * ∑ e ∈ range (m+t), (f e : ℝ)*(1/2 : ℝ)^e| := by
  let z : ℤ := ∑ e ∈ range m, f e * 2^(m-e)
  have hz : (2:ℤ)^h ∣ z := by
    apply Finset.dvd_sum
    intro e he
    have he' := mem_range.mp he
    by_cases H : m ≤ e+h
    · simp [hl e he' H]
    · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : h ≤ m-e)) _
  have hn : z + f m ≠ 0 := by
    intro H
    have H' : (2:ℤ)^h ∣ f m := by simpa [show f m = -z by omega] using (dvd_neg.mpr hz)
    have := Int.natAbs_le_of_dvd_ne_zero H' hb
    simp at this
    omega
  have heq : ∑ e ∈ range (m+t), (f e : ℝ)*(1/2:ℝ)^e =
      ∑ e ∈ range (m+1), (f e : ℝ)*(1/2:ℝ)^e := by
    symm
    apply sum_subset (range_mono (by omega))
    intro e he hne
    simp only [mem_range] at he hne
    simp [hr e (by omega) he]
  rw [heq, sum_range_succ, mul_add, Finset.mul_sum]
  have term (e : ℕ) (he : e ≤ m) :
      (2:ℝ)^m * ((f e : ℝ)*(1/2:ℝ)^e) = ((f e * 2^(m-e) : ℤ) : ℝ) := by
    push_cast
    conv_lhs => rw [show m = (m-e)+e by omega, pow_add]
    simp only [div_pow, one_pow]
    field_simp
  rw [sum_congr rfl (fun e he => term e (Nat.le_of_lt (mem_range.mp he))), term m le_rfl]
  simp only [Nat.sub_self, pow_zero, mul_one, ← Int.cast_sum, ← Int.cast_add]
  change 1 ≤ |((z + f m : ℤ) : ℝ)|
  exact_mod_cast (show (1 : ℤ) ≤ |z + f m| by have := abs_pos.mpr hn; omega)

theorem tail_bound (f : ℕ → ℤ) (u t : ℕ) {r : ℝ} (hr : 1/2 < r) (hr' : r < 1)
    (hf : Summable fun e : ℕ => |(f e : ℝ)| * r^e) :
    |(2:ℝ)^(t*u) * ∑' i : ℕ, (f (i+(t*u+t)) : ℝ)*(1/2:ℝ)^(i+(t*u+t))| ≤
      (1 / (2*r^(u+1)))^t * ∑' e : ℕ, |(f e : ℝ)| *r^e := by
  let N := t*u+t
  let s := (1/2)/r
  have rp : 0 < r := by linarith
  have hs : 0 < s := div_pos (by norm_num) rp
  have hs' : s ≤ 1 := (div_le_one rp).mpr hr.le
  have hshift := (summable_nat_add_iff N).mpr hf
  have hfac : s*r = 1/2 := div_mul_cancel₀ _ rp.ne'
  have hbound (i : ℕ) : ‖(f (i+N) : ℝ)*(1/2:ℝ)^(i+N)‖ ≤
        s^N * (|(f (i+N) : ℝ)| * r^(i+N)) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)^(i+N))]
    rw [← hfac, mul_pow]
    have H : s^(i+N) ≤ s^N := pow_le_pow_of_le_one hs.le hs' (by omega)
    calc
      _ = s^(i+N) * (|(f (i+N) : ℝ)| * r^(i+N)) := by ring
      _ ≤ _ := by gcongr
  have hsums := hshift.mul_left (s^N)
  have habs := Summable.of_nonneg_of_le (fun i => norm_nonneg _) hbound hsums
  have H := (norm_tsum_le_tsum_norm habs).trans (habs.tsum_le_tsum hbound hsums)
  rw [Real.norm_eq_abs, tsum_mul_left] at H
  have htotal : (∑' i : ℕ, |(f (i+N) : ℝ)| *r^(i+N)) ≤ ∑' e : ℕ, |(f e : ℝ)| *r^e := by
    rw [← hf.sum_add_tsum_nat_add N]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => by positivity)
  have hconst : (2:ℝ)^(t*u)*s^N = (1/(2*r^(u+1)))^t := by
    dsimp [N,s]
    rw [show t*u+t=t*(u+1) by ring, Nat.mul_comm t (u+1),
      Nat.mul_comm t u, pow_mul, pow_mul, ← mul_pow]
    congr 1
    rw [div_pow, div_pow, pow_succ (2:ℝ)]
    field_simp
    simp
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^(t*u)), ← hconst, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact H.trans (mul_le_mul_of_nonneg_left htotal (pow_nonneg hs.le _))

theorem choose_radius (u : ℕ) : ∃ r : ℝ, 1/2 < r ∧ r < 1 ∧ 1/2 < r^(u+1) := by
  let n : ℝ := u+1
  have hn : 1 ≤ n := by dsimp [n]; linarith [Nat.cast_nonneg (α := ℝ) u]
  have hp : 0 < n := by linarith
  let b := -(1/(4*n))
  have hb : -(1/2 : ℝ) < b := by dsimp [b]; rw [neg_lt_neg_iff, div_lt_div_iff₀] <;> nlinarith
  refine ⟨1+b, by linarith, ?_, ?_⟩
  · have H : 0 < 1/(4*n) := by positivity
    dsimp only [b]
    linarith
  · apply lt_of_lt_of_le _ (one_add_mul_le_pow (by linarith : -2 ≤ b) (u+1))
    change (1/2 : ℝ) < 1+((u+1 : ℕ) : ℝ)*b
    push_cast
    change (1/2 : ℝ) < 1+n * -(1/(4*n))
    field_simp
    linarith

end A275975


namespace A275975

open Finset Filter
open scoped Topology

theorem transcendental_of_gaps (f : PowerSeries ℤ) (c : ℝ)
    (hhf : HasSum (weighted f (1/2)) c)
    (hconv : ∀ r : ℝ, 0 < r → r < 1 → Summable (weighted f r))
    (hsupp : ∀ {e j : ℕ}, j < e.bitIndices.length → PowerSeries.coeff e (f^j) = 0)
    (hgaps : ∀ J h : ℕ, 0 < J → ∃ u : ℕ, 0 < u ∧ ∀ a : ℕ, h+J+1 ≤ a →
        let t := 2^(2*a)
        let m := t*u
        m.bitIndices.length = J ∧ PowerSeries.coeff m (f^J) = (J.factorial : ℤ) ∧
        (∀ e : ℕ, e < m → m ≤ e+h → J < e.bitIndices.length) ∧
        (∀ e : ℕ, m < e → e < m+t → J < e.bitIndices.length)) :
    Transcendental ℚ c := by
  intro halg
  obtain ⟨p, hp, hpc⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr halg
  let J := p.natDegree
  have hj : 0 < J := by
    by_contra! H
    have hc := Polynomial.eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega)
    rw [hc, Polynomial.aeval_C] at hpc
    change ((p.coeff 0 : ℤ) : ℝ) = 0 at hpc
    have hz : p.coeff 0 = 0 := by exact_mod_cast hpc
    exact hp (hc.trans (by simp [hz]))
  let b : ℤ := p.coeff J * (J.factorial : ℤ)
  have hb : b ≠ 0 := mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)
    (by exact_mod_cast Nat.factorial_ne_zero J)
  let h := b.natAbs+1
  have hh : b.natAbs < 2^h := by
    have : h < 2^h := Nat.lt_two_pow_self
    omega
  obtain ⟨u, hu, hgap⟩ := hgaps J h hj
  obtain ⟨r, hr, hr', hrpow⟩ := choose_radius u
  have hsum := poly_hasSum hhf p
  rw [hpc] at hsum
  let g := fun e => PowerSeries.coeff e (polySeries p f)
  have hrpos : 0 < r := by linarith
  have hc := (poly_hasSum (hconv r hrpos hr').hasSum p).summable.norm
  have hnorm : Summable (fun e : ℕ => |(g e : ℝ)| * r^e) := by
    simpa [g, weighted, Real.norm_eq_abs, abs_mul, abs_of_pos hrpos] using hc
  let B := ∑' e : ℕ, |(g e : ℝ)| *r^e
  let q := 1/(2*r^(u+1))
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : q < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hev : ∀ᶠ t : ℕ in atTop, q^t * B < 1 := by
    have H := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').mul_const B
    exact H.eventually_lt_const (by simp)
  obtain ⟨T,hT⟩ := eventually_atTop.mp hev
  let a := h+J+1+T
  let t := 2^(2*a)
  let m := t*u
  obtain ⟨hm, hval, hleft, hright⟩ := hgap a (by dsimp [a]; omega)
  have hcoef : g m = b := by
    dsimp only [g,b]
    rw [polyCoeff, Finset.sum_eq_single J, hval]
    · intro j hjp hjne
      have hle : j ≤ J := Polynomial.le_natDegree_of_mem_supp j hjp
      rw [hsupp (e := m) (by change m.bitIndices.length = J at hm; omega), mul_zero]
    · intro hn
      exact False.elim (hn (Polynomial.natDegree_mem_support_of_nonzero hp))
  have hzero (e : ℕ) (he : J < e.bitIndices.length) : g e = 0 := by
    dsimp only [g]
    rw [polyCoeff]
    exact Finset.sum_eq_zero fun j hjp => by
      rw [hsupp (lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp j hjp) he), mul_zero]
  have L := prefix_large g m t h (by dsimp [t]; positivity) (hcoef ▸ hb) (hcoef ▸ hh)
    (fun e he he' => hzero e (hleft e he he')) (fun e he he' => hzero e (hright e he he'))
  have U := tail_bound g u t hr hr' hnorm
  have heq := hsum.summable.sum_add_tsum_nat_add (m+t)
  rw [hsum.tsum_eq] at heq
  change (∑ e ∈ range (m+t), (g e : ℝ)*(1/2 : ℝ)^e) +
    (∑' i : ℕ, (g (i+(m+t)) : ℝ)*(1/2 : ℝ)^(i+(m+t))) = 0 at heq
  rw [eq_neg_of_add_eq_zero_left heq, mul_neg, abs_neg] at L
  have htT : T ≤ t := by
    have : 2*a < 2^(2*a) := Nat.lt_two_pow_self
    change T ≤ 2^(2*a)
    have ha : T ≤ a := by dsimp [a]; omega
    omega
  exact (not_le_of_gt (hT t htT)) (L.trans U)

end A275975

open A275975 in
theorem OMA.solution : type_of% @OMA.S_oeis_a275975.main :=
  transcendental_of_gaps base _ (sparse_half base_pow_coeff base_other_coeff base_coeff_bound)
    (fun _ hr hr' => sparse_summable base_coeff_bound hr hr') (fun h => support_pow h) coeff_gaps
