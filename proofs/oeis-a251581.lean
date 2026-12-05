import OMAStatements.S_oeis_a251581

namespace CompositionRatios

open Finset PowerSeries

noncomputable section

/-- Binomial weights with success probability q and failure probability p. -/
def binomial (p q : ℝ) (k d : ℕ) : ℝ :=
  (k.choose d : ℝ) * p^(k-d) * q^d

/-- The probability that k steps of sizes two and three have total length m. -/
def weight (p q : ℝ) (k m : ℕ) : ℝ :=
  if 2*k ≤ m then binomial p q k (m-2*k) else 0

def steps (p q : ℝ) : ℝ⟦X⟧ :=
  monomial 2 p + monomial 3 q

theorem binomial_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (k d : ℕ) :
    0 ≤ binomial p q k d := by unfold binomial; positivity

theorem binomial_zero {p q : ℝ} {k d : ℕ} (hd : k < d) :
    binomial p q k d = 0 := by simp [binomial, Nat.choose_eq_zero_of_lt hd]

theorem binomial_mass {p q : ℝ} (hpq : p+q=1) (k : ℕ) :
    (∑ d ∈ range (k+1), binomial p q k d) = 1 := by
  calc
    _ = (q+p)^k := by
      rw [add_pow]
      exact sum_congr rfl fun d _ => by unfold binomial; ring
    _ = 1 := by rw [add_comm, hpq, one_pow]

theorem binomial_le_one {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=1) (k d : ℕ) :
    binomial p q k d ≤ 1 := by
  by_cases hd : d ≤ k
  · rw [← binomial_mass hpq k]
    exact single_le_sum (f := binomial p q k) (fun _ _ => binomial_nonneg hp hq _ _)
      (mem_range.mpr (Nat.lt_succ_iff.mpr hd))
  · simp [binomial_zero (by omega : k < d)]

theorem weight_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (k m : ℕ) :
    0 ≤ weight p q k m := by
  unfold weight
  split
  · exact binomial_nonneg hp hq _ _
  · rfl

theorem weight_le_one {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=1) (k m : ℕ) :
    weight p q k m ≤ 1 := by
  unfold weight
  split
  · exact binomial_le_one hp hq hpq _ _
  · norm_num

theorem weight_zero_left {p q : ℝ} {k m : ℕ} (hm : m < 2*k) :
    weight p q k m = 0 := by simp [weight, Nat.not_le.mpr hm]

theorem weight_zero_right {p q : ℝ} {k m : ℕ} (hm : 3*k < m) :
    weight p q k m = 0 := by
  simp [weight, show 2*k ≤ m by omega, binomial_zero (show k < m-2*k by omega)]

theorem weight_at {p q : ℝ} {k m : ℕ} (hm : 2*k ≤ m) :
    weight p q k m = binomial p q k (m-2*k) := by simp [weight, hm]

theorem neighbor {p q : ℝ} {k d : ℕ} (hd : d < k) :
    ((d:ℝ)+1)*p * binomial p q k (d+1) =
      ((k:ℝ)-d)*q * binomial p q k d := by
  have hc : (k.choose (d+1) : ℝ)*((d:ℝ)+1) =
      (k.choose d : ℝ)*((k:ℝ)-d) := by
    rw [← Nat.cast_sub hd.le]
    exact_mod_cast Nat.choose_succ_right_eq k d
  unfold binomial
  rw [show k-d=(k-(d+1))+1 by omega, pow_succ p, pow_succ q]
  linear_combination (p^(k-(d+1))*q^d*p*q)*hc

theorem coeff_steps_pow (p q : ℝ) (k m : ℕ) :
    coeff m (steps p q ^ k) = weight p q k m := by
  unfold steps
  rw [add_comm, (Commute.all _ _).add_pow', map_sum,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [map_nsmul, monomial_pow, monomial_mul_monomial, coeff_monomial]
  simp only [nsmul_eq_mul]
  have hterm (i : ℕ) (hi : i ∈ range (k+1)) : i*3+(k-i)*2=2*k+i := by
    have := mem_range.mp hi
    omega
  by_cases h : 2*k ≤ m ∧ m ≤ 3*k
  · rw [sum_eq_single (m-2*k)]
    · have hmem : m-2*k ∈ range (k+1) := mem_range.mpr (by have := h.2; omega)
      rw [hterm _ hmem, if_pos (by have := h.1; omega), weight_at h.1]
      unfold binomial
      ring
    · intro i hi hne
      rw [hterm i hi, if_neg (by omega), mul_zero]
    · intro hn
      exact (hn (mem_range.mpr (by have := h.2; omega))).elim
  · have hz : weight p q k m = 0 := by
      by_cases hl : m < 2*k
      · exact weight_zero_left hl
      · exact weight_zero_right (by omega)
    rw [hz]
    apply sum_eq_zero
    intro i hi
    rw [hterm i hi, if_neg (by have := mem_range.mp hi; omega), mul_zero]

end
end CompositionRatios

namespace CompositionRatios

open Finset PowerSeries

noncomputable section

private theorem monomial_as_product (d : ℕ) (c : ℝ) :
    monomial d c = C c * X^d := by
  ext n
  rw [coeff_monomial, coeff_C_mul_X_pow]

theorem weight_step (p q : ℝ) (k m : ℕ) :
    weight p q (k+1) (m+3) = p*weight p q k (m+1) + q*weight p q k m := by
  simp only [← coeff_steps_pow]
  rw [pow_succ', steps, add_mul, map_add, monomial_as_product, monomial_as_product,
    mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul']
  simp [show 2 ≤ m+3 by omega, show 3 ≤ m+3 by omega, show m+3-2 = m+1 by omega]

def renewal (p q : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), weight p q k n

theorem renewal_extend (p q : ℝ) (n m : ℕ) (hm : n/2+1 ≤ m) :
    renewal p q n = ∑ k ∈ range m, weight p q k n := by
  have hsmall (l : ℕ) (hl : n/2+1 ≤ l) :
      (∑ k ∈ range (n/2+1), weight p q k n) = ∑ k ∈ range l, weight p q k n := by
    apply sum_subset (range_mono hl)
    intro k _ h
    have hkn : ¬ k < n/2+1 := fun hn => h (mem_range.mpr hn)
    exact weight_zero_left (by omega)
  exact (hsmall (n+1) (by omega)).symm.trans (hsmall m hm)

theorem renewal_step (p q : ℝ) (n : ℕ) :
    renewal p q (n+3) = p*renewal p q (n+1) + q*renewal p q n := by
  rw [renewal, sum_range_succ', weight_zero_right (show 3*0 < n+3 by omega), add_zero]
  simp_rw [weight_step, sum_add_distrib, ← Finset.mul_sum]
  rw [← renewal_extend p q (n+1) (n+3) (by omega),
    ← renewal_extend p q n (n+3) (by omega)]

@[simp] theorem renewal_zero (p q : ℝ) : renewal p q 0 = 1 := by
  norm_num [renewal, weight, binomial]

@[simp] theorem renewal_one (p q : ℝ) : renewal p q 1 = 0 := by
  norm_num [renewal, weight, binomial, sum_range_succ]

@[simp] theorem renewal_two (p q : ℝ) : renewal p q 2 = p := by
  norm_num [renewal, weight, binomial, sum_range_succ]

@[simp] theorem renewal_three (p q : ℝ) : renewal p q 3 = q := by
  rw [renewal_step p q 0]
  simp

@[simp] theorem renewal_four (p q : ℝ) : renewal p q 4 = p^2 := by
  rw [renewal_step p q 1]
  simp [pow_two]

theorem renewal_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) :
    0 ≤ renewal p q n :=
  sum_nonneg fun k _ => weight_nonneg hp hq k n

theorem renewal_le_one {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=1) (n : ℕ) :
    renewal p q n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | n
    · simp
    · simp
    · change renewal p q 2 ≤ 1
      rw [renewal_two]
      linarith
    · rw [renewal_step]
      calc
        _ ≤ p*1+q*1 :=
          add_le_add (mul_le_mul_of_nonneg_left (ih (n+1) (by omega)) hp)
            (mul_le_mul_of_nonneg_left (ih n (by omega)) hq)
        _ = 1 := by simpa only [mul_one] using hpq

def lowerMass (p q : ℝ) : ℝ := min p (min q (p^2))

theorem lowerMass_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < lowerMass p q := by
  exact lt_min hp (lt_min hq (pow_pos hp 2))

theorem renewal_ge {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=1)
    (n : ℕ) (hn : 2 ≤ n) : lowerMass p q ≤ renewal p q n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | _ | _ | n
    · omega
    · omega
    · rw [renewal_two]
      exact min_le_left _ _
    · rw [renewal_three]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [renewal_four]
      exact (min_le_right _ _).trans (min_le_right _ _)
    · rw [show n+1+1+1+1+1 = (n+2)+3 by omega, renewal_step]
      calc
        lowerMass p q = p*lowerMass p q + q*lowerMass p q := by rw [← add_mul, hpq, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (ih (n+2+1) (by omega) (by omega)) hp)
          (mul_le_mul_of_nonneg_left (ih (n+2) (by omega) (by omega)) hq)

end
end CompositionRatios

namespace CompositionRatios

open Filter
open scoped Topology

noncomputable section

private theorem forward {p q δ : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hpq : p+q=1)
    (hδ : 0 ≤ δ) {n k d : ℕ} (hk : k ≤ n) (hd : d < k)
    (hfar : q*k+δ*n ≤ (d:ℝ)) :
    binomial p q k (d+1) ≤ (1-δ)*binomial p q k d := by
  let D := ((d:ℝ)+1)*p
  let N := ((k:ℝ)-d)*q
  have hpos : 0 < D := by dsimp [D]; positivity
  have hp1 : p ≤ 1 := by linarith
  have hd1 : (d:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast (show d+1 ≤ n by omega)
  have hD : D ≤ (n:ℝ) := by
    dsimp [D]
    exact (mul_le_of_le_one_right (by positivity) hp1).trans hd1
  have hgap : D-N = (d:ℝ)+p-q*k := by
    dsimp [D,N]
    linear_combination (d:ℝ)*hpq
  have hgap' : δ*D ≤ D-N := by
    exact (mul_le_mul_of_nonneg_left hD hδ).trans (by rw [hgap]; linarith)
  have hcoef : N ≤ (1-δ)*D := by nlinarith
  apply (mul_le_mul_iff_right₀ hpos).mp
  calc
    _ = N*binomial p q k d := neighbor hd
    _ ≤ ((1-δ)*D)*binomial p q k d :=
      mul_le_mul_of_nonneg_right hcoef (binomial_nonneg hp.le hq _ _)
    _ = _ := by ring

private theorem backward {p q δ : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hpq : p+q=1)
    (hδ : 0 ≤ δ) {n k d : ℕ} (hk : k ≤ n) (hd : d < k)
    (hfar : (d:ℝ)+1+δ*n ≤ q*k) :
    binomial p q k d ≤ (1-δ)*binomial p q k (d+1) := by
  let D := ((k:ℝ)-d)*q
  let N := ((d:ℝ)+1)*p
  have hd' : (d:ℝ) < (k:ℝ) := by exact_mod_cast hd
  have hpos : 0 < D := by dsimp [D]; positivity
  have hq1 : q ≤ 1 := by linarith
  have hk' : (k:ℝ) ≤ (n:ℝ) := by exact_mod_cast hk
  have hD : D ≤ (n:ℝ) := by
    dsimp [D]
    exact (mul_le_of_le_one_right (by positivity) hq1).trans (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hgap : D-N = q*k-(d:ℝ)-p := by
    dsimp [D,N]
    linear_combination -(d:ℝ)*hpq
  have hgap' : δ*D ≤ D-N := by
    exact (mul_le_mul_of_nonneg_left hD hδ).trans (by rw [hgap]; linarith)
  have hcoef : N ≤ (1-δ)*D := by nlinarith
  apply (mul_le_mul_iff_right₀ hpos).mp
  calc
    _ = N*binomial p q k (d+1) := (neighbor hd).symm
    _ ≤ ((1-δ)*D)*binomial p q k (d+1) :=
      mul_le_mul_of_nonneg_right hcoef (binomial_nonneg hp hq.le _ _)
    _ = _ := by ring

private theorem forward_chain {p q δ : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (hpq : p+q=1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {n k a : ℕ}
    (hk : k ≤ n) (hfar : q*k+δ*n ≤ (a:ℝ)) (h : ℕ) (hh : a+h ≤ k) :
    binomial p q k (a+h) ≤ (1-δ)^h := by
  induction h with
  | zero => simpa only [add_zero,pow_zero] using binomial_le_one hp.le hq hpq k a
  | succ h ih =>
    rw [show a+(h+1)=a+h+1 by omega]
    have hfar' : q*k+δ*n ≤ ((a+h:ℕ):ℝ) :=
      hfar.trans (by exact_mod_cast (show a ≤ a+h by omega))
    calc
      _ ≤ (1-δ)*binomial p q k (a+h) := forward hp hq hpq hδ0 hk (by omega) hfar'
      _ ≤ (1-δ)*(1-δ)^h := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)
      _ = _ := by rw [pow_succ']

private theorem backward_chain {p q δ : ℝ} (hp : 0 ≤ p) (hq : 0 < q)
    (hpq : p+q=1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {n k : ℕ}
    (hk : k ≤ n) (h a : ℕ) (hh : a+h ≤ k)
    (hfar : ((a+h:ℕ):ℝ)+δ*n ≤ q*k) :
    binomial p q k a ≤ (1-δ)^h := by
  induction h generalizing a with
  | zero => simpa only [pow_zero] using binomial_le_one hp hq.le hpq k a
  | succ h ih =>
    have hfar' : (a:ℝ)+1+δ*n ≤ q*k := by
      have hle : a+1 ≤ a+(h+1) := by omega
      have hc : ((a+1:ℕ):ℝ) ≤ ((a+(h+1):ℕ):ℝ) := by exact_mod_cast hle
      simpa only [Nat.cast_add, Nat.cast_one] using (add_le_add_left hc _).trans hfar
    calc
      _ ≤ (1-δ)*binomial p q k (a+1) := backward hp hq hpq hδ0 hk (by omega) hfar'
      _ ≤ (1-δ)*(1-δ)^h := by
        refine mul_le_mul_of_nonneg_left (ih (a+1) (by omega) ?_) (by linarith)
        rwa [show a+1+h=a+(h+1) by omega]
      _ = _ := by rw [pow_succ']

/-- Off-center entries of the binomial kernel are uniformly exponentially small. -/
theorem exponential_tails {p q η : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ rate : ℝ, 0 < rate ∧ rate < 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, ∀ d : ℕ,
        η*n ≤ |(d:ℝ)-q*k| → binomial p q k d ≤ rate^n := by
  let R : ℝ := 1-η/2
  let rate : ℝ := R^(η/4)
  have hR0 : 0 < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  refine ⟨rate, Real.rpow_pos_of_pos hR0 _, Real.rpow_lt_one hR0.le hR1 (by positivity), ?_⟩
  have hn' : ∀ᶠ n : ℕ in atTop, (4/η : ℝ) ≤ (n:ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop _
  filter_upwards [hn'] with n hn k hk d hd
  have hn4 : 1 ≤ η*(n:ℝ)/4 := by
    have := (div_le_iff₀ hη0).mp hn
    nlinarith
  by_cases hdk : k < d
  · rw [binomial_zero hdk]
    positivity
  let h : ℕ := ⌊η*(n:ℝ)/2⌋₊
  have hh : (h:ℝ) ≤ η*(n:ℝ)/2 := Nat.floor_le (by positivity)
  have hh' : η*(n:ℝ)/4 ≤ (h:ℝ) := by
    have ht := Nat.lt_floor_add_one (η*(n:ℝ)/2)
    change η*(n:ℝ)/2 < (h:ℝ)+1 at ht
    linarith
  have hpower : R^h ≤ rate^n := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast]
    change R^(h:ℝ) ≤ (R^(η/4))^(n:ℝ)
    rw [← Real.rpow_mul hR0.le]
    exact Real.rpow_le_rpow_of_exponent_ge hR0 hR1.le (by linarith)
  apply le_trans _ hpower
  by_cases hsign : 0 ≤ (d:ℝ)-q*k
  · rw [abs_of_nonneg hsign] at hd
    have hh_le : h ≤ d := by
      have hc : (h:ℝ) ≤ (d:ℝ) := by nlinarith [mul_nonneg hq.le (Nat.cast_nonneg (α := ℝ) k)]
      exact_mod_cast hc
    have hfar : q*k+(η/2)*n ≤ ((d-h:ℕ):ℝ) := by
      rw [Nat.cast_sub hh_le]
      linarith
    have hchain := forward_chain hp hq.le hpq (show 0 ≤ η/2 by positivity)
      (show η/2 ≤ 1 by linarith) hk hfar h (by omega)
    rwa [Nat.sub_add_cancel hh_le] at hchain
  · rw [abs_of_neg (lt_of_not_ge hsign)] at hd
    have hq1 : q ≤ 1 := by linarith [hp.le]
    have hbound : q*(k:ℝ) ≤ (k:ℝ) := by
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hq1
    have hdk' : d+h ≤ k := by
      have hc : (d:ℝ)+(h:ℝ) ≤ (k:ℝ) := by linarith
      exact_mod_cast hc
    apply backward_chain hp.le hq hpq (show 0 ≤ η/2 by positivity)
      (show η/2 ≤ 1 by linarith) hk h d hdk'
    push_cast
    linarith

end
end CompositionRatios

namespace CompositionRatios

open Finset

noncomputable section

/-- The normalized coefficient recurrence. -/
structure Recurrence (r p q : ℝ) (b : ℕ → ℝ) : Prop where
  first : b 0 = 1
  equation (n : ℕ) (hn : 0 < n) :
    b n = ∑ j ∈ range (n+1), r^j *
      ∑ k ∈ range (n/2+1), b k * weight p q k (n-j)

theorem recurrence_one {r p q : ℝ} {b : ℕ → ℝ} (hb : Recurrence r p q b) :
    b 1 = r := by
  rw [hb.equation 1 (by decide)]
  norm_num [sum_range_succ, hb.first, weight, binomial]

private theorem power_degree {r p q : ℝ} (hr : r < 1) (hp : 0 < p) (hq : 0 < q) :
    ∃ D : ℕ, (2/3 : ℝ)^D ≤ 1-r ∧ (2/3 : ℝ)^D ≤ lowerMass p q := by
  have hpos : 0 < min (1-r) (lowerMass p q) := lt_min (sub_pos.mpr hr) (lowerMass_pos hp hq)
  obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (2/3 : ℝ) < 1)
  exact ⟨D, (hD.trans_le (min_le_left _ _)).le, (hD.trans_le (min_le_right _ _)).le⟩

theorem polynomial_bounds {r p q : ℝ} {b : ℕ → ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    (hb : Recurrence r p q b) :
    ∃ D : ℕ, ∀ n : ℕ, r/((n:ℝ)+1)^D ≤ b n ∧ b n ≤ ((n:ℝ)+1)^D := by
  obtain ⟨D,hD1,hD2⟩ := power_degree hr1 hp hq
  refine ⟨D, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n=0
    · subst n
      simp only [hb.first, Nat.cast_zero, zero_add, one_pow, div_one, le_refl, and_true]
      exact hr1.le
    have hn : 0 < n := Nat.pos_of_ne_zero hn0
    let M : ℝ := ((n/2:ℕ):ℝ)+1
    let N : ℝ := (n:ℝ)+1
    have hMpos : 0 < M := by dsimp [M]; positivity
    have hNpos : 0 < N := by dsimp [N]; positivity
    have hMN : M ≤ (2/3)*N := by
      have hnat : 3*(n/2+1) ≤ 2*(n+1) := by omega
      have hc : (3:ℝ)*(((n/2:ℕ):ℝ)+1) ≤ 2*((n:ℝ)+1) := by exact_mod_cast hnat
      dsimp [M,N]
      linarith
    have hpow : M^D ≤ (2/3)^D*N^D := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hMpos.le hMN D
    have hkle {k : ℕ} (hk : k ∈ range (n/2+1)) : (k:ℝ)+1 ≤ M := by
      have h := mem_range.mp hk
      dsimp [M]
      gcongr
      omega
    have hnlt {k : ℕ} (hk : k ∈ range (n/2+1)) : k < n := by
      have h := mem_range.mp hk
      omega
    have hkBounds {k : ℕ} (hk : k ∈ range (n/2+1)) :
        r/M^D ≤ b k ∧ b k ≤ M^D := by
      have hD := pow_le_pow_left₀ (by positivity : 0 ≤ (k:ℝ)+1) (hkle hk) D
      exact ⟨(div_le_div_of_nonneg_left hr0.le (by positivity) hD).trans (ih k (hnlt hk)).1,
        (ih k (hnlt hk)).2.trans hD⟩
    have hrow_upper (j : ℕ) :
        (∑ k ∈ range (n/2+1), b k * weight p q k (n-j)) ≤ M^D := by
      calc
        _ ≤ M^D * (∑ k ∈ range (n/2+1), weight p q k (n-j)) := by
          rw [Finset.mul_sum]
          exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hkBounds hk).2
            (weight_nonneg hp.le hq.le _ _)
        _ = M^D * renewal p q (n-j) := by
          rw [← renewal_extend p q (n-j) (n/2+1) (by omega)]
        _ ≤ M^D := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left
            (renewal_le_one hp.le hq.le hpq _) (pow_nonneg hMpos.le _)
    have hupper : b n ≤ N^D := by
      have hgeo := (summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum (range (n+1))
        (fun j _ => pow_nonneg hr0.le j)
      rw [tsum_geometric_of_lt_one hr0.le hr1] at hgeo
      rw [hb.equation n hn]
      calc
        _ ≤ (∑ j ∈ range (n+1), r^j*M^D) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hrow_upper j) (pow_nonneg hr0.le _)
        _ = (∑ j ∈ range (n+1), r^j)*M^D := by rw [sum_mul]
        _ ≤ (1-r)⁻¹ * M^D := mul_le_mul_of_nonneg_right hgeo (pow_nonneg hMpos.le D)
        _ = M^D/(1-r) := by rw [div_eq_mul_inv, mul_comm]
        _ ≤ N^D := by
          apply (div_le_iff₀ (sub_pos.mpr hr1)).mpr
          rw [mul_comm (N^D)]
          exact hpow.trans (mul_le_mul_of_nonneg_right hD1 (pow_nonneg hNpos.le _))
    refine ⟨?_, hupper⟩
    by_cases hn1 : n=1
    · subst n
      rw [recurrence_one hb]
      apply div_le_self hr0.le
      exact one_le_pow₀ (by norm_num)
    have hn2 : 2 ≤ n := by omega
    have hrow_lower :
        r/M^D * renewal p q n ≤ ∑ k ∈ range (n/2+1), b k * weight p q k n := by
      rw [renewal_extend p q n (n/2+1) le_rfl, Finset.mul_sum]
      exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hkBounds hk).1
        (weight_nonneg hp.le hq.le _ _)
    have hnonneg : ∀ j ∈ range (n+1),
        0 ≤ r^j * ∑ k ∈ range (n/2+1), b k * weight p q k (n-j) := by
      intro j _
      apply mul_nonneg (pow_nonneg hr0.le _)
      exact sum_nonneg fun k hk => mul_nonneg ((div_nonneg hr0.le (pow_nonneg hMpos.le _)).trans
        (hkBounds hk).1) (weight_nonneg hp.le hq.le _ _)
    change r/N^D ≤ b n
    calc
      _ ≤ r/M^D * lowerMass p q := by
        have hcomp : M^D ≤ lowerMass p q*N^D :=
          hpow.trans (mul_le_mul_of_nonneg_right hD2 (pow_nonneg hNpos.le _))
        apply (div_le_iff₀ (pow_pos hNpos _)).mpr
        calc
          r ≤ (r*(lowerMass p q*N^D))/M^D :=
            (le_div_iff₀ (pow_pos hMpos _)).mpr (mul_le_mul_of_nonneg_left hcomp hr0.le)
          _ = _ := by simp only [div_eq_mul_inv]; ring
      _ ≤ r/M^D * renewal p q n :=
        mul_le_mul_of_nonneg_left (renewal_ge hp.le hq.le hpq n hn2) (by positivity)
      _ ≤ ∑ k ∈ range (n/2+1), b k * weight p q k n := hrow_lower
      _ ≤ b n := by
        rw [hb.equation n hn]
        have hh := single_le_sum (f := fun j => r^j *
          ∑ k ∈ range (n/2+1), b k * weight p q k (n-j)) hnonneg
          (mem_range.mpr (Nat.zero_lt_succ n))
        simpa only [pow_zero, one_mul, Nat.sub_zero] using hh

end
end CompositionRatios

namespace CompositionRatios

open Finset PowerSeries

noncomputable section

abbrev Series := PowerSeries ℝ

theorem steps_subst (p q : ℝ) : HasSubst (steps p q) := by
  apply HasSubst.of_constantCoeff_zero'
  simp [steps, ← coeff_zero_eq_constantCoeff, coeff_monomial]

def geom (r : ℝ) : Series := mk fun n => r^n

theorem geom_spec (r : ℝ) : geom r * (1-C r*X) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub,
    show geom r * (C r*X) = C r*(X*geom r) by ac_rfl,
    coeff_C_mul]
  cases n with
  | zero => simp [geom, coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [coeff_succ_X_mul, geom, coeff_mk, coeff_mk, coeff_one,
      if_neg (by omega), pow_succ]
    ring

theorem coeff_subst_steps (B : Series) (p q : ℝ) (n L : ℕ)
    (hL : n/2+1 ≤ L) :
    coeff n (B.subst (steps p q)) = ∑ k ∈ range L, coeff k B * weight p q k n := by
  rw [coeff_subst' (steps_subst p q)]
  simp only [smul_eq_mul, coeff_steps_pow]
  rw [finsum_eq_finsetSum_of_support_subset (s := range L)]
  intro k hk
  change k ∈ range L
  by_contra! h
  have hd := Nat.le_of_not_gt (fun hl => h (mem_range.mpr hl))
  exact hk (by
    change coeff k B * weight p q k n = 0
    rw [weight_zero_left (by omega), mul_zero])

theorem coeff_geom_subst (B : Series) (r p q : ℝ) (n : ℕ) :
    coeff n (geom r * B.subst (steps p q)) =
      ∑ j ∈ range (n+1), r^j * ∑ k ∈ range (n/2+1), coeff k B * weight p q k (n-j) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [geom, coeff_mk]
  exact sum_congr rfl fun j _ => by
    rw [coeff_subst_steps B p q (n-j) (n/2+1) (by omega)]

theorem recurrence_of_series {B : Series} {r p q : ℝ}
    (h0 : constantCoeff B = 1) (he : (1-C r*X)*B = B.subst (steps p q)) :
    Recurrence r p q (fun n => coeff n B) := by
  refine ⟨by simpa only [coeff_zero_eq_constantCoeff] using h0, ?_⟩
  intro n _
  have hb : B = geom r * B.subst (steps p q) := by
    rw [← he, ← mul_assoc, geom_spec, one_mul]
  conv_lhs => rw [hb]
  exact coeff_geom_subst B r p q n

private def coefficients (r p q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => ∑ j ∈ range (n+2), r^j *
      ∑ k : Fin ((n+1)/2+1), coefficients r p q k * weight p q k (n+1-j)
termination_by n => n
decreasing_by
  have := k.isLt
  omega

private theorem coefficients_recurrence (r p q : ℝ) :
    Recurrence r p q (coefficients r p q) := by
  refine ⟨by rw [coefficients], ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [coefficients]
    apply sum_congr rfl
    intro j _
    congr 1
    exact Fin.sum_univ_eq_sum_range
      (fun k : ℕ => coefficients r p q k * weight p q k (n+1-j)) ((n+1)/2+1)

theorem existsUnique_series (r p q : ℝ) :
    ∃! B : Series, constantCoeff B = 1 ∧ (1-C r*X)*B = B.subst (steps p q) := by
  let B : Series := mk (coefficients r p q)
  have hcoeff (n : ℕ) : coeff n B = coefficients r p q n := coeff_mk _ _
  have hrec := coefficients_recurrence r p q
  have h0 : constantCoeff B = 1 := by rw [← coeff_zero_eq_constantCoeff, hcoeff, hrec.first]
  have hB : B = geom r * B.subst (steps p q) := by
    ext n
    rw [coeff_geom_subst]
    cases n with
    | zero => simp [hcoeff, weight, binomial]
    | succ n =>
      simp only [hcoeff]
      exact hrec.equation (n+1) (by omega)
  refine ⟨B, ⟨h0, ?_⟩, ?_⟩
  · calc
      _ = ((1-C r*X)*geom r) * B.subst (steps p q) := by
        rw [mul_assoc, ← hB]
      _ = _ := by rw [mul_comm (1-C r*X), geom_spec, one_mul]
  · intro A hA
    have hrec' := recurrence_of_series hA.1 hA.2
    ext n
    rw [hcoeff]
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => rw [hrec'.first, hrec.first]
      | succ n =>
        rw [hrec'.equation (n+1) (by omega), hrec.equation (n+1) (by omega)]
        apply sum_congr rfl
        intro j _
        congr 1
        apply sum_congr rfl
        intro k hk
        have hkn : k < n+1 := by have := mem_range.mp hk; omega
        rw [ih k hkn]

theorem existsUnique_original_series (α β : ℝ) :
    ∃! A : Series, constantCoeff A = 1 ∧ (1-X)*A = A.subst (steps α β) := by
  simpa only [map_one, one_mul] using existsUnique_series 1 α β

private theorem rescale_steps (r α β : ℝ) :
    rescale r (steps α β) = r • steps (α*r) (β*r^2) := by
  ext n
  rw [coeff_rescale, map_smul]
  simp only [steps, map_add, coeff_monomial, smul_eq_mul]
  split_ifs with h h' <;> first | omega | subst n <;> ring | ring

private theorem rescale_subst_steps (A : Series) (r α β : ℝ) :
    rescale r (A.subst (steps α β)) = (rescale r A).subst (steps (α*r) (β*r^2)) := by
  rw [rescale_eq_subst, rescale_eq_subst r A, subst_comp_subst_apply (steps_subst α β)
    (HasSubst.smul_X' r), subst_comp_subst_apply (HasSubst.smul_X' r)
    (steps_subst (α*r) (β*r^2)), ← rescale_eq_subst, rescale_steps,
    subst_smul (steps_subst (α*r) (β*r^2)), subst_X (steps_subst (α*r) (β*r^2))]

theorem normalized_recurrence {A : Series} {r α β : ℝ} (h0 : constantCoeff A = 1)
    (he : (1-X)*A=A.subst (steps α β)) :
    Recurrence r (α*r) (β*r^2) (fun n => r^n*coeff n A) := by
  have hz : constantCoeff (rescale r A) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff, h0]
  have h := congrArg (rescale r) he
  simp only [map_mul, map_sub, map_one, rescale_X] at h
  rw [rescale_subst_steps] at h
  have hrec := recurrence_of_series hz h
  have heq : (fun n => coeff n (rescale r A)) = (fun n => r^n*coeff n A) :=
    funext fun n => coeff_rescale A r n
  rwa [heq] at hrec

end
end CompositionRatios

namespace CompositionRatios

open Filter

noncomputable section

theorem exponential_weights {p q η : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ rate : ℝ, 0 < rate ∧ rate < 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, ∀ m : ℕ,
        η*n ≤ |(m:ℝ)-(2+q)*k| → weight p q k m ≤ rate^n := by
  obtain ⟨rate,h0,h1,he⟩ := exponential_tails hp hq hpq hη0 hη1
  refine ⟨rate,h0,h1,?_⟩
  filter_upwards [he] with n hn k hk m hm
  by_cases hh : 2*k ≤ m
  · rw [weight_at hh]
    apply hn k hk _
    convert hm using 2
    rw [Nat.cast_sub hh, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · rw [weight_zero_left (by omega : m < 2*k)]
    positivity

theorem near_adjacent {p q ε η : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    (hε : 0 < ε) (hηp : η ≤ p/24) (hηq : η ≤ q/24) (hηε : η ≤ ε*p*q/16)
    {N k m : ℕ} (hN : 0 < N) (hl : (N:ℝ)/6 ≤ (k:ℝ)) (hlarge : 16 ≤ ε*q*N)
    (hnear : |(m:ℝ)-(2+q)*k| ≤ η*N) :
    |weight p q k (m+1)-weight p q k m| ≤ ε * weight p q k m := by
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast hN
  obtain ⟨hlo,hhi⟩ := abs_le.mp hnear
  have hmd : q*(N:ℝ)/8 ≤ (m:ℝ)-2*(k:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hl hq.le,
      mul_le_mul_of_nonneg_right hηq hN0.le]
  have hpk : p*(N:ℝ)/8 ≤ (k:ℝ)-((m:ℝ)-2*(k:ℝ)) := by
    have he : (k:ℝ)-((m:ℝ)-2*(k:ℝ)) = p*k - ((m:ℝ)-(2+q)*k) := by
      linear_combination -(k:ℝ)*hpq
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hl hp.le,
      mul_le_mul_of_nonneg_right hηp hN0.le]
  have hm : 2*k ≤ m := by
    have h : (2:ℝ)*(k:ℝ) ≤ (m:ℝ) := by nlinarith [mul_pos hq hN0]
    exact_mod_cast h
  let d := m-2*k
  have hd : (d:ℝ) = (m:ℝ)-2*(k:ℝ) := by
    dsimp [d]
    simp [Nat.cast_sub hm]
  have hdlt : d < k := by
    have hdk : (d:ℝ) < (k:ℝ) := by rw [hd]; nlinarith [mul_pos hp hN0]
    exact_mod_cast hdk
  have hex : m+1-2*k = d+1 := by dsimp [d]; omega
  rw [weight_at (show 2*k ≤ m+1 by omega), weight_at hm, hex]
  change |binomial p q k (d+1)-binomial p q k d| ≤ ε*binomial p q k d
  let D := ((d:ℝ)+1)*p
  let E := q*k-(d:ℝ)-p
  have hdpos : 0 < D := by dsimp [D]; positivity
  have he : D*(binomial p q k (d+1)-binomial p q k d) = E*binomial p q k d := by
    rw [mul_sub]
    change ((d:ℝ)+1)*p * binomial p q k (d+1) - D*binomial p q k d = _
    rw [neighbor hdlt, ← sub_mul]
    congr 1
    dsimp [D,E]
    linear_combination -(d:ℝ)*hpq
  have hab : |E| ≤ η*N+p := by
    have h : |q*k-(d:ℝ)| ≤ η*N := by
      rw [abs_sub_comm, hd]
      convert hnear using 2
      ring
    have ht := abs_sub_le (q*k-(d:ℝ)) 0 p
    simp only [sub_zero, zero_sub, abs_neg, abs_of_pos hp] at ht
    exact ht.trans (add_le_add_left h p)
  have hsmall : η*N+p ≤ ε*D := by
    have hleft : η*N ≤ ε*p*q*N/16 := by
      have h := mul_le_mul_of_nonneg_right hηε hN0.le
      linarith
    have hright : p ≤ ε*p*q*N/16 := by
      have h := mul_le_mul_of_nonneg_left hlarge hp.le
      linarith
    have hDn : p*q*N/8 ≤ D := by
      have hd' : q*(N:ℝ)/8 ≤ (d:ℝ)+1 := by rw [hd]; linarith
      have h := mul_le_mul_of_nonneg_right hd' hp.le
      dsimp [D]
      linarith
    have h := mul_le_mul_of_nonneg_left hDn hε.le
    linarith
  apply (mul_le_mul_iff_right₀ hdpos).mp
  have hAbs := congrArg abs he
  rw [abs_mul D (binomial p q k (d+1)-binomial p q k d),
    abs_mul E (binomial p q k d), abs_of_pos hdpos,
    abs_of_nonneg (binomial_nonneg hp.le hq.le k d)] at hAbs
  rw [hAbs]
  calc
    _ ≤ (ε*D)*binomial p q k d :=
      mul_le_mul_of_nonneg_right (hab.trans hsmall) (binomial_nonneg hp.le hq.le _ _)
    _ = _ := by ring

end
end CompositionRatios

namespace CompositionRatios

open Finset Filter
open scoped Topology

noncomputable section

def draw (r p q : ℝ) (b : ℕ → ℝ) (n : ℕ) (jk : ℕ × ℕ) : ℝ :=
  if jk.1 ≤ n then r^jk.1 * b jk.2 * weight p q jk.2 (n-jk.1) else 0

theorem sum_draw {r p q : ℝ} {b : ℕ → ℝ} (hb : Recurrence r p q b)
    (n L : ℕ) (hn : 0 < n) (hL : n+1 ≤ L) :
    b n = ∑ jk ∈ (range L).product (range L), draw r p q b n jk := by
  change b n = ∑ jk ∈ range L ×ˢ range L, draw r p q b n jk
  rw [hb.equation n hn, Finset.sum_product]
  have houter :
      (∑ j ∈ range (n+1), ∑ k ∈ range L, draw r p q b n (j,k)) =
        ∑ j ∈ range L, ∑ k ∈ range L, draw r p q b n (j,k) := by
    apply sum_subset (range_mono hL)
    intro j _ hj
    have hj' : ¬j ≤ n := fun h => hj (mem_range.mpr (Nat.lt_succ_iff.mpr h))
    simp [draw,hj']
  rw [← houter]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [Finset.mul_sum]
  simp only [draw, if_pos hj', mul_assoc]
  apply sum_subset (range_mono (by omega))
  intro k _ hk
  have hkn : ¬ k < n/2+1 := fun h => hk (mem_range.mpr h)
  simp only [weight_zero_left (show n-j < 2*k by omega), mul_zero]

theorem eventual_draw_difference {r p q : ℝ} {b : ℕ → ℝ} {D : ℕ}
    (hr : 0 < r) (hr' : r < 1) (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    (hb : ∀ n, 0 ≤ b n) (hbD : ∀ n : ℕ, b n ≤ ((n:ℝ)+1)^D) {ε : ℝ} (hε : 0 < ε) :
    ∃ rate : ℝ, 0 < rate ∧ rate < 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ j ≤ n+1, ∀ k ≤ n+1,
        |draw r p q b (n+1) (j,k) - draw r p q b n (j,k)| ≤
          ε*draw r p q b n (j,k) + 2*((n:ℝ)+2)^D*rate^(n+1) := by
  let η : ℝ := min (1/8) (min (p/24) (min (q/24) (ε*p*q/16)))
  have hη : 0 < η := by
    dsimp [η]
    exact lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hη8 : η ≤ 1/8 := min_le_left _ _
  have hηp : η ≤ p/24 := (min_le_right _ _).trans (min_le_left _ _)
  have hηq : η ≤ q/24 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηε : η ≤ ε*p*q/16 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨tailRate, ht0, ht1, htail⟩ :=
    exponential_weights hp hq hpq (show 0 < η/2 by positivity) (show η/2 < 1 by linarith)
  let geometricRate := r^η
  have hg0 : 0 < geometricRate := Real.rpow_pos_of_pos hr _
  have hg1 : geometricRate < 1 := Real.rpow_lt_one hr.le hr' hη
  let rate := max geometricRate tailRate
  have hrt0 : 0 < rate := hg0.trans_le (le_max_left _ _)
  have hrt1 : rate < 1 := max_lt hg1 ht1
  refine ⟨rate,hrt0,hrt1,?_⟩
  have hNat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ t : ℕ in atTop, 4 ≤ t ∧ 2 ≤ η*(t:ℝ) ∧ 16 ≤ ε*q*(t:ℝ) := by
    filter_upwards [eventually_ge_atTop (4:ℕ), hNat.eventually_ge_atTop (2/η),
      hNat.eventually_ge_atTop (16/(ε*q))] with t ht ht' ht''
    exact ⟨ht, by have := (div_le_iff₀ hη).mp ht'; linarith,
      by have := (div_le_iff₀ (mul_pos hε hq)).mp ht''; linarith⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hlarge,
    (tendsto_add_atTop_nat 1).eventually htail] with n hn hnTail j hj k hk
  let t : ℕ := n+1
  have ht4 : (4:ℝ) ≤ (t:ℝ) := by exact_mod_cast hn.1
  have htpos : 0 < (t:ℝ) := by linarith
  have hηt : η*(t:ℝ) ≤ (t:ℝ)/8 := by
    have := mul_le_mul_of_nonneg_right hη8 htpos.le
    linarith
  let M : ℝ := ((n:ℝ)+2)^D
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbM : b k ≤ M := by
    apply (hbD k).trans
    dsimp [M]
    have hcast : (k:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hk
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have draw_nonneg (m : ℕ) : 0 ≤ draw r p q b m (j,k) := by
    simp only [draw]
    split
    · exact mul_nonneg (mul_nonneg (pow_nonneg hr.le _) (hb k))
        (weight_nonneg hp.le hq.le _ _)
    · rfl
  have draw_le (m : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
      (hpow : r^j ≤ x) (hw : j ≤ m → weight p q k (m-j) ≤ y) :
      draw r p q b m (j,k) ≤ M*x*y := by
    unfold draw
    split
    · rename_i h
      change r^j*b k*weight p q k (m-j) ≤ M*x*y
      rw [mul_comm M x]
      exact mul_le_mul (mul_le_mul hpow hbM (hb k) hx) (hw h)
        (weight_nonneg hp.le hq.le _ _) (mul_nonneg hx hM)
    · positivity
  have bad (h₀ : draw r p q b n (j,k) ≤ M*rate^t)
      (h₁ : draw r p q b (n+1) (j,k) ≤ M*rate^t) :
      |draw r p q b (n+1) (j,k)-draw r p q b n (j,k)| ≤
        ε*draw r p q b n (j,k)+2*M*rate^t := by
    have ha := abs_sub_le (draw r p q b (n+1) (j,k)) 0 (draw r p q b n (j,k))
    simp only [sub_zero, zero_sub, abs_neg] at ha
    rw [abs_of_nonneg (draw_nonneg (n+1)), abs_of_nonneg (draw_nonneg n)] at ha
    linarith [mul_nonneg hε.le (draw_nonneg n)]
  change _ ≤ ε*draw r p q b n (j,k)+2*M*rate^t
  by_cases hlate : η*(t:ℝ) ≤ (j:ℝ)
  · have hgeo : r^j ≤ geometricRate^t := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast]
      change r^(j:ℝ) ≤ (r^η)^(t:ℝ)
      rw [← Real.rpow_mul hr.le]
      exact Real.rpow_le_rpow_of_exponent_ge hr hr'.le hlate
    have hpow : r^j ≤ rate^t :=
      hgeo.trans (pow_le_pow_left₀ hg0.le (le_max_left _ _) _)
    have bd (m : ℕ) : draw r p q b m (j,k) ≤ M*rate^t := by
      simpa only [mul_one] using draw_le m (rate^t) 1 (pow_nonneg hrt0.le _) zero_le_one hpow
        (fun _ => weight_le_one hp.le hq.le hpq _ _)
    exact bad (bd n) (bd (n+1))
  have hjn : j ≤ n := by
    by_contra! h
    have htj : j = t := by dsimp [t]; omega
    rw [htj] at hlate
    linarith
  let m := n-j
  have hm1 : n+1-j=m+1 := by dsimp [m]; omega
  by_cases hfar : η*(t:ℝ) ≤ |(m:ℝ)-(2+q)*k|
  · have hdist :
        |(m:ℝ)-(2+q)*k| ≤ |((m+1:ℕ):ℝ)-(2+q)*k|+1 := by
      have h := abs_sub_le (((m+1:ℕ):ℝ)-(2+q)*k) 0 (1:ℝ)
      simp only [sub_zero, zero_sub, abs_neg] at h
      rw [abs_one] at h
      rw [show ((m+1:ℕ):ℝ)-(2+q)*k-1=(m:ℝ)-(2+q)*k by push_cast; ring] at h
      exact h
    have hdist₀ : η/2*(t:ℝ) ≤ |(m:ℝ)-(2+q)*k| := by
      nlinarith [mul_nonneg hη.le htpos.le]
    have hdist₁ : η/2*(t:ℝ) ≤ |((m+1:ℕ):ℝ)-(2+q)*k| := by linarith [hn.2.1]
    have htw₀ : weight p q k m ≤ rate^t := (hnTail k hk m hdist₀).trans
      (pow_le_pow_left₀ ht0.le (le_max_right _ _) _)
    have htw₁ : weight p q k (m+1) ≤ rate^t := (hnTail k hk (m+1) hdist₁).trans
      (pow_le_pow_left₀ ht0.le (le_max_right _ _) _)
    have hrj : r^j ≤ 1 := pow_le_one₀ hr.le hr'.le
    apply bad
    · simpa only [mul_one] using draw_le n 1 (rate^t) zero_le_one
        (pow_nonneg hrt0.le _) hrj (fun _ => htw₀)
    · simpa only [mul_one] using draw_le (n+1) 1 (rate^t) zero_le_one
        (pow_nonneg hrt0.le _) hrj (fun _ => by rw [hm1]; exact htw₁)
  have hnear : |(m:ℝ)-(2+q)*k| ≤ η*(t:ℝ) := le_of_lt (lt_of_not_ge hfar)
  have hmk : (m:ℝ)+(j:ℝ) = (t:ℝ)-1 := by
    dsimp [m,t]
    rw [Nat.cast_sub hjn, Nat.cast_add, Nat.cast_one]
    ring
  have hq1 : q ≤ 1 := by linarith [hp.le]
  have hqk : q*(k:ℝ) ≤ (k:ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) hq1
  have hkl : (t:ℝ)/6 ≤ (k:ℝ) := by
    have hnear' := (abs_le.mp hnear).2
    linarith
  have hrel := near_adjacent hp hq hpq hε hηp hηq hηε
    (show 0 < t by dsimp [t]; omega) hkl hn.2.2 hnear
  simp only [draw, if_pos hjn, if_pos hj, hm1]
  rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hr.le _) (hb k))]
  calc
    _ ≤ (r^j*b k) * (ε * weight p q k m) :=
      mul_le_mul_of_nonneg_left hrel (mul_nonneg (pow_nonneg hr.le _) (hb k))
    _ = ε*(r^j*b k*weight p q k m) := by ring
    _ ≤ _ := le_add_of_nonneg_right (by positivity)

end
end CompositionRatios

namespace CompositionRatios

open Finset Filter PowerSeries
open scoped Topology

noncomputable section

set_option maxHeartbeats 1000000 in
theorem normalized_ratio {r p q : ℝ} {b : ℕ → ℝ} (hr : 0 < r) (hr' : r < 1)
    (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hb : Recurrence r p q b) :
    Tendsto (fun n => b (n+1)/b n) atTop (𝓝 1) := by
  obtain ⟨D,hD⟩ := polynomial_bounds hr hr' hp hq hpq hb
  have hb0 (n : ℕ) : 0 < b n := (div_pos hr (by positivity)).trans_le (hD n).1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨rate,hRate0,hRate1,hnear⟩ :=
    eventual_draw_difference hr hr' hp hq hpq (fun n => (hb0 n).le)
      (fun n => (hD n).2) (show 0 < ε/2 by positivity)
  let error (n : ℕ) : ℝ := (2/(r*rate))*(((n:ℝ)+2)^(D+D+2)*rate^(n+2))
  have herr : Tendsto error atTop (𝓝 0) := by
    have ht := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (D+D+2)
      (show |rate| < 1 by rwa [abs_of_pos hRate0])).comp (tendsto_add_atTop_nat 2)
    simpa [error, Function.comp_def] using ht.const_mul (2/(r*rate))
  have hsmall : ∀ᶠ n in atTop, error n < ε/2 := herr.eventually_lt_const (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℕ), hnear, hsmall] with n hn hcompare herrn
  let L : ℕ := n+2
  let s := (range L).product (range L)
  have hSum0 : b n = ∑ jk ∈ s, draw r p q b n jk := sum_draw hb n L hn (by dsimp [L]; omega)
  have hSum1 : b (n+1) = ∑ jk ∈ s, draw r p q b (n+1) jk :=
    sum_draw hb (n+1) L (by omega) (by dsimp [L]; omega)
  have htot : |b (n+1)-b n| ≤ (ε/2)*b n +
      2*((n:ℝ)+2)^D*rate^(n+1)*((n:ℝ)+2)^2 := by
    calc
      _ = |∑ jk ∈ s, (draw r p q b (n+1) jk-draw r p q b n jk)| := by
        rw [sum_sub_distrib, ← hSum1, ← hSum0]
      _ ≤ ∑ jk ∈ s, |draw r p q b (n+1) jk-draw r p q b n jk| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le s
          (fun jk => draw r p q b (n+1) jk-draw r p q b n jk)
      _ ≤ ∑ jk ∈ s, ((ε/2)*draw r p q b n jk + 2*((n:ℝ)+2)^D*rate^(n+1)) := by
        apply sum_le_sum
        intro jk hjk
        have hmem := Finset.mem_product.mp hjk
        exact hcompare jk.1 (by have := mem_range.mp hmem.1; dsimp [L] at this; omega)
          jk.2 (by have := mem_range.mp hmem.2; dsimp [L] at this; omega)
      _ = _ := by
        rw [sum_add_distrib, ← Finset.mul_sum, ← hSum0, sum_const, nsmul_eq_mul]
        have hs : s.card = L*L := by
          change (range L ×ˢ range L).card = L*L
          rw [card_product, card_range]
        rw [hs]
        simp only [Nat.cast_mul, L, Nat.cast_add, Nat.cast_ofNat, pow_two]
        ring
  have hbase : r/((n:ℝ)+2)^D ≤ b n := by
    apply (div_le_div_of_nonneg_left hr.le (by positivity) ?_).trans (hD n).1
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have her0 : 0 ≤ error n := by dsimp [error]; positivity
  have hep : 2*((n:ℝ)+2)^D*rate^(n+1)*((n:ℝ)+2)^2 ≤ error n*b n := by
    have hf := mul_le_mul_of_nonneg_left hbase her0
    refine le_trans ?_ hf
    change _ ≤ (2/(r*rate))*(((n:ℝ)+2)^(D+D+2)*rate^(n+2))*(r/((n:ℝ)+2)^D)
    apply le_of_eq
    simp only [pow_add, pow_one]
    have hL0 : (n:ℝ)+2 ≠ 0 := by positivity
    field_simp [hr.ne', hRate0.ne', hL0]
  change dist (b (n+1)/b n) 1 < ε
  rw [Real.dist_eq, show b (n+1)/b n-1 = (b (n+1)-b n)/b n by field_simp [(hb0 n).ne'],
    abs_div, abs_of_pos (hb0 n)]
  apply (div_lt_iff₀ (hb0 n)).mpr
  exact htot.trans_lt (by nlinarith [mul_lt_mul_of_pos_right herrn (hb0 n)])

theorem ratio_limit {A : Series} {r α β : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hα : 0 < α) (hβ : 0 < β) (hsum : α*r+β*r^2=1)
    (h0 : constantCoeff A = 1) (hA : (1-X)*A=A.subst (steps α β)) :
    Tendsto (fun n => coeff (n+1) A / coeff n A) atTop (𝓝 r⁻¹) := by
  have hb : Recurrence r (α*r) (β*r^2) (fun n => r^n*coeff n A) := normalized_recurrence h0 hA
  have hlim := normalized_ratio hr hr' (by positivity) (by positivity) hsum hb
  have hscaled := hlim.const_mul r⁻¹
  rw [mul_one] at hscaled
  convert hscaled using 1
  ext n
  by_cases hn : coeff n A = 0
  · simp [hn]
  · rw [pow_succ]
    field_simp [hr.ne', hn]


end
end CompositionRatios

namespace CompositionRatios

open Filter PowerSeries
open scoped Topology

theorem ratio_a251581 {A : Series} (h0 : constantCoeff A = 1)
    (hA : (1-X)*A=A.subst (steps 1 2)) :
    Tendsto (fun n => coeff (n+1) A / coeff n A) atTop (𝓝 2) := by
  have h := ratio_limit (r := 1/2) (α := 1) (β := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 hA
  norm_num at h ⊢
  exact h

theorem ratio_a251572 {A : Series} (h0 : constantCoeff A = 1)
    (hA : (1-X)*A=A.subst (steps 1 1)) :
    Tendsto (fun n => coeff (n+1) A / coeff n A) atTop
      (𝓝 ((Real.sqrt 5+1)/2)) := by
  let s := Real.sqrt 5
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = 5 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < s := by
    by_contra! h
    have := pow_le_pow_left₀ hs0 h 2
    linarith
  have hs3 : s < 3 := by
    by_contra! h
    have := pow_le_pow_left₀ (by norm_num : 0 ≤ (3:ℝ)) h 2
    linarith
  let r := (s-1)/2
  have hr : 0 < r := by dsimp [r]; linarith
  have hlt : r < 1 := by dsimp [r]; linarith
  have hsum : 1*r+1*r^2=1 := by dsimp [r]; nlinarith
  have hprod : r*((s+1)/2)=1 := by dsimp [r]; nlinarith
  have hinv : r⁻¹ = (s+1)/2 := by
    have h := congrArg (fun x : ℝ => r⁻¹*x) hprod
    change r⁻¹*(r*((s+1)/2)) = r⁻¹*1 at h
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul, mul_one] at h
    exact h.symm
  have h := ratio_limit hr hlt (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1) hsum h0 hA
  rwa [hinv] at h

theorem ratio_a251582 {A : Series} (h0 : constantCoeff A = 1)
    (hA : (1-X)*A=A.subst (steps 2 1)) :
    Tendsto (fun n => coeff (n+1) A / coeff n A) atTop (𝓝 (Real.sqrt 2+1)) := by
  let s := Real.sqrt 2
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < s := by
    by_contra! h
    have := pow_le_pow_left₀ hs0 h 2
    linarith
  have hlt2 : s < 2 := by
    by_contra! h
    have := pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) h 2
    linarith
  let r := s-1
  have hr : 0 < r := by dsimp [r]; linarith
  have hlt : r < 1 := by dsimp [r]; linarith
  have hsum : 2*r+1*r^2=1 := by dsimp [r]; nlinarith
  have hprod : r*(s+1)=1 := by dsimp [r]; nlinarith
  have hinv : r⁻¹ = s+1 := by
    have h := congrArg (fun x : ℝ => r⁻¹*x) hprod
    change r⁻¹*(r*(s+1)) = r⁻¹*1 at h
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul, mul_one] at h
    exact h.symm
  have h := ratio_limit hr hlt (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<1) hsum h0 hA
  rwa [hinv] at h


end CompositionRatios


namespace CompositionRatios251581

open Finset PowerSeries OMA.S_oeis_a251581
open Filter
open scoped Topology

theorem table_length (n : ℕ) : (table n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table, ih]

theorem table_getD (n : ℕ) : ∀ j, j ≤ n → (table n).getD j 0 = a j := by
  induction n with
  | zero =>
    intro j hj
    have : j = 0 := by omega
    subst this; rfl
  | succ n ih =>
    intro j hj
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · rw [show table (n + 1) = table n ++ [(table n).getD n 0 +
          substCoeff (fun j => (table n).getD j 0) (n + 1)] from rfl]
      rw [List.getD_append _ _ _ _ (by rw [table_length]; omega)]
      exact ih j (by omega)
    · have : j = n + 1 := by omega
      subst this; rfl

theorem a_succ (n : ℕ) : a (n + 1) = a n + substCoeff a (n + 1) := by
  have h1 : a (n + 1) = (table n).getD n 0 + substCoeff (fun j => (table n).getD j 0) (n + 1) := by
    show (table (n + 1)).getD (n + 1) 0 = _
    rw [show table (n + 1) = table n ++ [(table n).getD n 0 +
        substCoeff (fun j => (table n).getD j 0) (n + 1)] from rfl]
    rw [List.getD_append_right _ _ _ _ (by rw [table_length]), table_length, Nat.sub_self]
    rfl
  rw [h1, table_getD n n le_rfl]
  congr 1
  unfold substCoeff
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  split_ifs with h2
  · rw [show (fun j => (table n).getD j 0) j = a j from table_getD n j (by omega)]
  · rfl

theorem a_zero : a 0 = 1 := rfl

noncomputable def Aser : PowerSeries ℝ := PowerSeries.mk fun n => (a n : ℝ)

theorem coeff_subst_eq (n : ℕ) :
    coeff n (Aser.subst (CompositionRatios.steps 1 2)) = (substCoeff a n : ℝ) := by
  rw [CompositionRatios.coeff_subst_steps Aser 1 2 n (n + 1) (by omega)]
  unfold substCoeff
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  simp only [Aser, coeff_mk, CompositionRatios.weight, CompositionRatios.binomial, one_pow,
    mul_one]
  split_ifs <;> push_cast <;> ring

theorem functional_eq : (1 - X) * Aser = Aser.subst (CompositionRatios.steps 1 2) := by
  ext n
  rw [coeff_subst_eq, sub_mul, one_mul, map_sub]
  cases n with
  | zero =>
    simp only [coeff_zero_X_mul, sub_zero, Aser, coeff_mk]
    unfold substCoeff
    simp [a_zero]
  | succ n =>
    rw [coeff_succ_X_mul]
    simp only [Aser, coeff_mk]
    rw [a_succ n]
    push_cast
    ring

theorem constant_one : constantCoeff Aser = 1 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [Aser, a_zero]

end CompositionRatios251581

theorem OMA.solution : type_of% @OMA.S_oeis_a251581.main := by
  have h := CompositionRatios.ratio_a251581 CompositionRatios251581.constant_one
    CompositionRatios251581.functional_eq
  simpa [CompositionRatios251581.Aser, PowerSeries.coeff_mk] using h
