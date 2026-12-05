import OMAStatements.S_oeis_a280352
import Mathlib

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

namespace TriangularCompositions

open Finset Filter
open scoped Topology

noncomputable section

def triangle (k : ℕ) : ℕ := k*(k+1)/2

/-- Index zero of the sum corresponds to one part. -/
def index (k : ℕ) : ℕ := triangle (k+1)-1

def count (N : ℕ) : ℕ := ∑ k ∈ range (N+1), N.choose (index k)

def mass (N d : ℕ) : ℝ := (N.choose d : ℝ)*(1/2:ℝ)^N

def normalized (N : ℕ) : ℝ := ∑ k ∈ range (N+1), mass N (index k)

theorem triangular_exact (k : ℕ) : 2*triangle k = k*(k+1) := by
  have he : (k*(k+1))%2 = 0 := by
    rw [Nat.mul_mod]
    by_cases hk : k%2=0
    · simp [hk]
    · have hk' : (k+1)%2=0 := by omega
      simp [hk']
  unfold triangle
  omega

theorem triangular_ge (k : ℕ) : k ≤ triangle k := by
  have h := triangular_exact k
  cases k with
  | zero => simp [triangle]
  | succ k =>
    have hc : (k+1)*2 ≤ (k+1)*(k+1+1) := Nat.mul_le_mul_left _ (by omega)
    omega

theorem index_ge (k : ℕ) : k ≤ index k := by
  unfold index
  have := triangular_ge (k+1)
  omega

theorem mass_nonneg (N d : ℕ) : 0 ≤ mass N d := by unfold mass; positivity

theorem mass_zero {N d : ℕ} (h : N < d) : mass N d = 0 := by
  simp [mass, Nat.choose_eq_zero_of_lt h]

theorem sum_normalized (N L : ℕ) (hL : N+1 ≤ L) :
    normalized N = ∑ k ∈ range L, mass N (index k) := by
  unfold normalized
  apply sum_subset (range_mono hL)
  intro k _ hk
  have hn := Nat.le_of_not_lt (fun h => hk (mem_range.mpr h))
  exact mass_zero (by have := index_ge k; omega)

theorem normalized_eq (N : ℕ) : normalized N = (count N:ℝ)*(1/2:ℝ)^N := by
  simp only [normalized, count, Nat.cast_sum, sum_mul, mass]

theorem mass_eq_binomial (N d : ℕ) : mass N d = CompositionRatios.binomial (1/2) (1/2) N d := by
  by_cases h : d ≤ N
  · unfold mass CompositionRatios.binomial
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]
  · rw [mass_zero (by omega), CompositionRatios.binomial_zero (by omega)]

theorem central_mass (N : ℕ) : (1:ℝ)/((N:ℝ)+1) ≤ mass N (N/2) := by
  have htotal : (∑ d ∈ range (N+1), mass N d) = 1 := by
    simp_rw [mass_eq_binomial]
    exact CompositionRatios.binomial_mass (by norm_num) N
  have h := calc
    (1:ℝ) = ∑ d ∈ range (N+1), mass N d := htotal.symm
    _ ≤ ∑ _d ∈ range (N+1), mass N (N/2) := by
      apply sum_le_sum
      intro d _
      unfold mass
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_middle d N) (by positivity)
    _ = ((N:ℝ)+1)*mass N (N/2) := by simp
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

theorem near_mass_lower {N d : ℕ} (h : 2*d ≤ N) :
    (1/2:ℝ)^(N-2*d)/((N:ℝ)+1) ≤ mass N d := by
  have hmid : (2*d)/2=d := by omega
  have hcentral := central_mass (2*d)
  rw [hmid] at hcentral
  calc
    _ ≤ (1/2:ℝ)^(N-2*d)*(1/(((2*d:ℕ):ℝ)+1)) := by
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_) (by positivity)
      exact_mod_cast (show 2*d+1 ≤ N+1 by omega)
    _ ≤ (1/2:ℝ)^(N-2*d)*mass (2*d) d := mul_le_mul_of_nonneg_left hcentral (by positivity)
    _ = (((2*d).choose d:ℕ):ℝ)*(1/2:ℝ)^N := by
      unfold mass
      rw [← mul_left_comm, ← pow_add, Nat.sub_add_cancel h]
    _ ≤ _ := by
      unfold mass
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_mono d h) (by positivity)

theorem mass_reflect {N d : ℕ} (h : d ≤ N) : mass N (N-d) = mass N d := by
  unfold mass
  rw [Nat.choose_symm h]

theorem normalized_lower {N : ℕ} (hN : 4 ≤ N) :
    (1/2:ℝ)^(N.sqrt+2)/((N:ℝ)+1) ≤ normalized N := by
  let k := N.sqrt
  let d := triangle k-1
  have hk0 : 0 < k := Nat.sqrt_pos.mpr (by omega)
  have hkx : k ≤ N := Nat.sqrt_le_self _
  have hk₁ : k*k ≤ N := Nat.sqrt_le _
  have hk₂ : N ≤ k*k+k+k := Nat.sqrt_le_add _
  have htri : 2*triangle k = k*k+k := by
    rw [triangular_exact]
    ring
  have htri1 := triangular_ge k
  have hd : 2*d+2 = k*k+k := by dsimp [d]; omega
  have hdN : d ≤ N := by omega
  have hs : mass N d ≤ normalized N := by
    have hidx : index (k-1) = d := by unfold index; dsimp [d]; rw [Nat.sub_add_cancel (by omega)]
    rw [← hidx]
    unfold normalized
    exact single_le_sum (fun i _ => mass_nonneg _ _) (mem_range.mpr (by omega))
  apply le_trans _ hs
  by_cases h : 2*d ≤ N
  · apply (div_le_div_of_nonneg_right ?_ (by positivity)).trans (near_mass_lower h)
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    change N-2*d ≤ k+2
    omega
  · rw [← mass_reflect hdN]
    apply (div_le_div_of_nonneg_right ?_ (by positivity)).trans
      (near_mass_lower (d := N-d) (by omega))
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    change N-2*(N-d) ≤ k+2
    omega

end
end TriangularCompositions

namespace TriangularCompositions

open Finset Filter
open scoped Topology

noncomputable section

private theorem mass_growth {n d : ℕ} (hd : d ≤ n+1) :
    2*((n:ℝ)+1-d)*mass (n+1) d = ((n:ℝ)+1)*mass n d := by
  have hchoose : (n.choose d:ℝ)*((n:ℝ)+1) =
      ((n+1).choose d:ℝ)*((n:ℝ)+1-d) := by
    have h := Nat.choose_mul_succ_eq n d
    have hc := congrArg (fun x : ℕ => (x:ℝ)) h
    push_cast [Nat.cast_sub hd] at hc
    exact hc
  unfold mass
  rw [pow_succ (1/2:ℝ) n]
  linear_combination -(1/2:ℝ)^n*hchoose

private theorem near_growth {n d : ℕ} {η ε : ℝ} (hd : d ≤ n+1)
    (hη : η ≤ 1/8) (hηε : η ≤ ε/16) (hε : 0 < ε)
    (hlarge : 4 ≤ ε*((n:ℝ)+1)) (hcenter : |(d:ℝ)-(n:ℝ)/2| ≤ η*((n:ℝ)+1)) :
    |mass (n+1) d-mass n d| ≤ ε*mass n d := by
  let D := 2*((n:ℝ)+1-d)
  have hpos : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hupper := (abs_le.mp hcenter).2
  have hD : ((n:ℝ)+1)/2 ≤ D := by
    dsimp [D]
    linarith [mul_le_mul_of_nonneg_right hη hpos.le]
  have hD0 : 0 < D := (by positivity : (0:ℝ) < ((n:ℝ)+1)/2).trans_le hD
  have h : D*(mass (n+1) d-mass n d) = (2*(d:ℝ)-(n:ℝ)-1)*mass n d := by
    dsimp [D]
    linear_combination mass_growth hd
  have hdist : |2*(d:ℝ)-(n:ℝ)-1| ≤ 2*η*((n:ℝ)+1)+1 := by
    calc
      _ = |2*((d:ℝ)-(n:ℝ)/2)-1| := by ring_nf
      _ ≤ |2*((d:ℝ)-(n:ℝ)/2)|+1 := by
        have h := abs_sub_le (2*((d:ℝ)-(n:ℝ)/2)) 0 (1:ℝ)
        simpa only [sub_zero, zero_sub, abs_neg, abs_one] using h
      _ ≤ _ := by rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; linarith
  have hdist' : |2*(d:ℝ)-(n:ℝ)-1| ≤ ε*D := by
    have hid := mul_le_mul_of_nonneg_right hηε hpos.le
    have hDε := mul_le_mul_of_nonneg_left hD hε.le
    linarith
  have habs := congrArg abs h
  rw [abs_mul, abs_of_pos hD0, abs_mul, abs_of_nonneg (mass_nonneg n d)] at habs
  apply le_of_mul_le_mul_left _ hD0
  rw [habs]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_right hdist' (mass_nonneg n d)

theorem eventual_comparison {ε : ℝ} (hε : 0 < ε) :
    ∃ rate : ℝ, 0 < rate ∧ rate < 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ d : ℕ,
        |mass (n+1) d-mass n d| ≤ ε*mass n d+2*rate^(n+1) := by
  let η : ℝ := min (1/8) (ε/16)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1/8 := min_le_left _ _
  have hηε : η ≤ ε/16 := min_le_right _ _
  obtain ⟨rate,hr0,hr1,htail⟩ := CompositionRatios.exponential_tails
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2) (by norm_num)
    (show 0<η/2 by positivity) (show η/2<1 by linarith)
  refine ⟨rate,hr0,hr1,?_⟩
  have hN : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually htail,
    hN.eventually_ge_atTop (4/ε), hN.eventually_ge_atTop (1/η)] with n ht hnε hnη d
  have hnε' : 4 ≤ ε*((n:ℝ)+1) := by
    have := (div_le_iff₀ hε).mp hnε
    push_cast at this
    linarith
  have hnη' : 1 ≤ η*((n:ℝ)+1) := by
    have := (div_le_iff₀ hη).mp hnη
    push_cast at this
    linarith
  by_cases hd : n+1 < d
  · rw [mass_zero hd, mass_zero (show n<d by omega), sub_zero, abs_zero]
    positivity
  by_cases hc : |(d:ℝ)-(n:ℝ)/2| ≤ η*((n:ℝ)+1)
  · exact (near_growth (Nat.le_of_not_gt hd) hη1 hηε hε hnε' hc).trans
      (le_add_of_nonneg_right (by positivity))
  have hdist : |(d:ℝ)-(n:ℝ)/2| ≤ |(d:ℝ)-((n:ℝ)+1)/2|+1/2 := by
    have h := abs_sub_le ((d:ℝ)-((n:ℝ)+1)/2) 0 (-1/2:ℝ)
    simp only [sub_zero, zero_sub, abs_neg] at h
    rw [show |(-1/2:ℝ)|=1/2 by norm_num] at h
    rw [show (d:ℝ)-((n:ℝ)+1)/2-(-1/2)=(d:ℝ)-(n:ℝ)/2 by ring] at h
    exact h
  have h0 : η/2*((n:ℝ)+1) ≤ |(d:ℝ)-(n:ℝ)/2| := by linarith
  have h1 : η/2*((n:ℝ)+1) ≤ |(d:ℝ)-((n:ℝ)+1)/2| := by linarith
  have hw0 : mass n d ≤ rate^(n+1) := by
    rw [mass_eq_binomial]
    apply ht n (by omega) d
    simpa only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_mul, mul_comm (2:ℝ)⁻¹] using h0
  have hw1 : mass (n+1) d ≤ rate^(n+1) := by
    rw [mass_eq_binomial]
    apply ht (n+1) le_rfl d
    simpa only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_mul, mul_comm (2:ℝ)⁻¹] using h1
  have ha := abs_sub_le (mass (n+1) d) 0 (mass n d)
  rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (mass_nonneg _ _),
    abs_of_nonneg (mass_nonneg _ _)] at ha
  linarith [mul_nonneg hε.le (mass_nonneg n d)]

end
end TriangularCompositions

namespace TriangularCompositions

open Finset Filter
open scoped Topology

noncomputable section

private theorem sqrt_sublinear {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ((n.sqrt+2:ℕ):ℝ) ≤ δ*(n:ℝ) := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hN.eventually_ge_atTop (4/δ^2), hN.eventually_ge_atTop (4/δ)] with n hn hsmall
  have hn' : 4 ≤ δ^2*(n:ℝ) := by
    have := (div_le_iff₀ (sq_pos_of_pos hδ)).mp hn
    linarith
  have hsmall' : (2:ℝ) ≤ δ*(n:ℝ)/2 := by
    have := (div_le_iff₀ hδ).mp hsmall
    linarith
  have hsq : ((n.sqrt:ℝ))^2 ≤ (n:ℝ) := by exact_mod_cast Nat.sqrt_le' n
  have hs : (n.sqrt:ℝ) ≤ δ*(n:ℝ)/2 := by
    by_contra! h
    have hpow := pow_lt_pow_left₀ h (by positivity : 0 ≤ δ*(n:ℝ)/2) (by decide : 2≠0)
    have hm := mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (α:=ℝ) n)
    nlinarith
  push_cast
  linarith

private theorem choose_exponent {rate : ℝ} (hr1 : rate < 1) :
    ∃ δ : ℝ, 0 < δ ∧ rate*(2:ℝ)^δ < 1 := by
  have hc : ContinuousAt (fun δ : ℝ => rate*(2:ℝ)^δ) 0 :=
    continuousAt_const.mul (Real.continuousAt_const_rpow (by norm_num))
  have hnear : {δ : ℝ | rate*(2:ℝ)^δ<1} ∈ 𝓝 0 :=
    hc.eventually_lt_const (by simpa only [Real.rpow_zero, mul_one] using hr1)
  obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨e/2, by positivity, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

private theorem sum_comparison {n : ℕ} {ε rate : ℝ}
    (h : ∀ d : ℕ, |mass (n+1) d-mass n d| ≤ ε*mass n d+2*rate^(n+1)) :
    |normalized (n+1)-normalized n| ≤ ε*normalized n+2*rate^(n+1)*((n:ℝ)+2) := by
  let S := range (n+2)
  have h0 : normalized n = ∑ k ∈ S, mass n (index k) := sum_normalized n _ (by omega)
  have h1 : normalized (n+1) = ∑ k ∈ S, mass (n+1) (index k) := sum_normalized (n+1) _ le_rfl
  calc
    _ = |∑ k ∈ S, (mass (n+1) (index k)-mass n (index k))| := by rw [sum_sub_distrib, ← h0, ← h1]
    _ ≤ ∑ k ∈ S, |mass (n+1) (index k)-mass n (index k)| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le S
        (fun k => mass (n+1) (index k)-mass n (index k))
    _ ≤ ∑ k ∈ S, (ε*mass n (index k)+2*rate^(n+1)) := sum_le_sum (fun k _ => h (index k))
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← h0, sum_const, nsmul_eq_mul]
      simp only [S, card_range, Nat.cast_add, Nat.cast_ofNat]
      ring

theorem normalized_ratio : Tendsto (fun n : ℕ => normalized (n+1)/normalized n) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨rate,hr0,hr1,hcomp⟩ := eventual_comparison (show 0 < ε/2 by positivity)
  obtain ⟨δ,hδ,hδrate⟩ := choose_exponent hr1
  let θ := rate*(2:ℝ)^δ
  have hθ0 : 0 < θ := mul_pos hr0 (Real.rpow_pos_of_pos (by norm_num) _)
  let E (n : ℕ) := 18*rate*(n:ℝ)^2*θ^n
  have hE : Tendsto E atTop (𝓝 0) := by
    have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (show |θ| < 1 by rwa [abs_of_pos hθ0])
    simpa only [E, mul_assoc, mul_zero] using ht.const_mul (18*rate)
  filter_upwards [hcomp, sqrt_sublinear hδ, hE.eventually_lt_const (show 0 < ε/2 by positivity),
    eventually_ge_atTop (4:ℕ)] with n hcmp hs hsmall hn
  have hb := normalized_lower hn
  have hb0 : 0 < normalized n := lt_of_lt_of_le (by positivity) hb
  have hm : (2:ℝ)^(n.sqrt+2) ≤ ((2:ℝ)^δ)^n := by
    rw [← Real.rpow_natCast (2:ℝ), ← Real.rpow_natCast ((2:ℝ)^δ), ← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa only [mul_comm δ] using hs)
  have hpow : (2:ℝ)^(n.sqrt+2)*(1/2:ℝ)^(n.sqrt+2) = 1 := by rw [← mul_pow]; norm_num
  have hden : 1 ≤ (((2:ℝ)^δ)^n*((n:ℝ)+1))*normalized n := by
    have hprod := mul_le_mul_of_nonneg_right hm
      (pow_nonneg (by norm_num : (0:ℝ)≤1/2) (n.sqrt+2))
    rw [hpow] at hprod
    calc
      _ ≤ ((2:ℝ)^δ)^n*(1/2:ℝ)^(n.sqrt+2) := hprod
      _ ≤ ((2:ℝ)^δ)^n*(normalized n*((n:ℝ)+1)) := by
        have h := (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp hb
        exact mul_le_mul_of_nonneg_left h
          (pow_nonneg (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) δ).le n)
      _ = _ := by ring
  have herror : 2*rate^(n+1)*((n:ℝ)+2) ≤ E n*normalized n := by
    have hnc : (4:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hsize : ((n:ℝ)+2)*((n:ℝ)+1) ≤ 9*(n:ℝ)^2 := by nlinarith [mul_nonneg (show 0≤(n:ℝ)-1 by linarith) (show 0≤(n:ℝ) by positivity)]
    have hbuf : 2*rate^(n+1)*((n:ℝ)+2) ≤ 2*rate^(n+1)*((n:ℝ)+2)*
        ((((2:ℝ)^δ)^n*((n:ℝ)+1))*normalized n) := by
      exact le_mul_of_one_le_right (by positivity) hden
    refine hbuf.trans ?_
    unfold E θ
    rw [mul_pow, pow_succ rate n]
    have hfac : 0 ≤ 2*rate^n*rate*((2:ℝ)^δ)^n*normalized n := by positivity
    linear_combination (norm := ring_nf) mul_le_mul_of_nonneg_left hsize hfac
    exact le_rfl
  have hupper := sum_comparison hcmp
  have he := mul_lt_mul_of_pos_right hsmall hb0
  rw [Real.dist_eq, show normalized (n+1)/normalized n-1 =
    (normalized (n+1)-normalized n)/normalized n by field_simp [hb0.ne'],
    abs_div, abs_of_pos hb0, div_lt_iff₀ hb0]
  linarith

theorem ratio : Tendsto (fun n : ℕ => (count (n+1):ℝ)/count n) atTop (𝓝 2) := by
  have h := normalized_ratio.const_mul (2:ℝ)
  rw [mul_one] at h
  convert h using 1
  ext n
  simp only [normalized_eq]
  by_cases hz : (count n:ℝ) = 0
  · simp [hz]
  · rw [pow_succ (1/2:ℝ) n]
    field_simp [hz, pow_ne_zero n (by norm_num : (1/2:ℝ)≠0)]


end
end TriangularCompositions

theorem OMA.solution : type_of% @OMA.S_oeis_a280352.main := by
  exact TriangularCompositions.ratio
