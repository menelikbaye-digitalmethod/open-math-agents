import OMAReductions.R_oeis_a089367_R1

/-!
# A Möbius-divisor reduction for the even indices of OEIS A089367

The merged parent handles small even indices separately. For a fixed larger even n,
consider prime p in (X,2X] with X = 64^t. Expand Λ(np+1) by Möbius inversion.
Divisors up to 4^t = X^(1/3) give reduced arithmetic progressions. Separate their
local factor from the discrepancy of the prime counts. The remaining large-divisor
sum only needs to satisfy its bound on one scale for this n.

Proper prime powers can also contribute to Λ. An injective image of p ↦ np+1
and the explicit Chebyshev bound for ψ − θ put their entire weight below V/4,
where V = X/log(2X). The three estimates therefore force an actual prime pair.
-/

open Finset

namespace OMA.R_oeis_a089367_R1_H2_R1

/-- Lower bound for the truncated local factor at a cube-root divisor cutoff. -/
def H1 : Prop := ∀ n : ℕ, 1001 < n → Even n → ∀ t : ℕ, n ≤ t →
  (∑ d ∈ Icc 1 (4^t) with d.Coprime n,
    (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) ≤ -1

/-- A one-sided estimate for the weighted discrepancy of the prime counts
in the reduced classes np ≡ -1 mod d for d ≤ X^(1/3). -/
def H2 : Prop := ∀ n : ℕ, 1001 < n → Even n → ∀ t : ℕ, n ≤ t →
  let X : ℕ := 64^t
  let V : ℝ := (X:ℝ) / Real.log (2*(X:ℝ))
  let P := (Ioc X (2*X)).filter Nat.Prime
  (∑ d ∈ Icc 1 (4^t) with d.Coprime n, (ArithmeticFunction.moebius d : ℝ)*Real.log d *
    (((P.filter fun p ↦ d ∣ n*p+1).card : ℝ) - V/d.totient)) ≤ V/2

/-- One window with enough cancellation in the complementary large-divisor sum. -/
def H3 : Prop := ∀ n : ℕ, 1001 < n → Even n → ∃ t : ℕ, n ≤ t ∧
  let X : ℕ := 64^t
  let V : ℝ := (X:ℝ) / Real.log (2*(X:ℝ))
  let P := (Ioc X (2*X)).filter Nat.Prime
  (∑ p ∈ P, ∑ d ∈ (n*p+1).divisors with 4^t < d,
    (ArithmeticFunction.moebius d : ℝ)*Real.log d) ≤ V/4

/-- Reorder the divisors below D as congruence counts for the primes in the window. -/
lemma split_vonMangoldt (P : Finset ℕ) (n D : ℕ) :
    (∑ p ∈ P, ArithmeticFunction.vonMangoldt (n*p+1)) =
      -(∑ d ∈ Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * Real.log d *
          ((P.filter fun p ↦ d ∣ n*p+1).card : ℝ)) -
       ∑ p ∈ P, ∑ d ∈ (n*p+1).divisors with D < d,
         (ArithmeticFunction.moebius d : ℝ) * Real.log d := by
  let w := fun d : ℕ ↦ (ArithmeticFunction.moebius d : ℝ) * Real.log d
  have expand (p : ℕ) :
      (∑ d ∈ (n*p+1).divisors with d ≤ D, w d) =
        ∑ d ∈ Icc 1 D, if d ∣ n*p+1 then w d else 0 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ fun _ _ ↦ rfl
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨hd,_⟩,hD⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.succ_pos _), hD⟩,hd⟩
    · rintro ⟨⟨_,hD⟩,hd⟩
      exact ⟨⟨hd,Nat.succ_ne_zero _⟩,hD⟩
  have small : (∑ p ∈ P, ∑ d ∈ (n*p+1).divisors with d ≤ D, w d) =
      ∑ d ∈ Icc 1 D, w d * ((P.filter fun p ↦ d ∣ n*p+1).card : ℝ) := by
    simp_rw [expand]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_filter]
    simp [mul_comm]
  have allparts (p : ℕ) : (∑ d ∈ (n*p+1).divisors with d ≤ D, w d) +
      (∑ d ∈ (n*p+1).divisors with D < d, w d) = -ArithmeticFunction.vonMangoldt (n*p+1) := by
    rw [← ArithmeticFunction.sum_moebius_mul_log_eq]
    simpa only [not_le, w, ArithmeticFunction.log_apply] using
      (Finset.sum_filter_add_sum_filter_not (n*p+1).divisors (· ≤ D) w)
  have h := Finset.sum_congr (s₁ := P) rfl (fun p _ ↦ allparts p)
  rw [Finset.sum_add_distrib, small, Finset.sum_neg_distrib] at h
  change _ = -(∑ d ∈ Icc 1 D, w d * _) - _
  linarith only [h]

/-- If all shifted prime candidates are composite, their Mangoldt mass is bounded by
the mass of proper prime powers up to the largest possible shifted value. -/
lemma composite_mass (P : Finset ℕ) {n V : ℕ} (hn : 0 < n)
    (hv : ∀ p ∈ P, n*p+1 ≤ V) (hbad : ∀ p ∈ P, ¬(n*p+1).Prime) :
    (∑ p ∈ P, ArithmeticFunction.vonMangoldt (n*p+1)) ≤
      Chebyshev.psi V - Chebyshev.theta V := by
  let f := fun p : ℕ ↦ n*p+1
  have inj : Function.Injective f := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left hn (Nat.add_right_cancel h)
  have sub : P.image f ⊆ ((Ioc 0 V).filter fun k : ℕ ↦ ¬k.Prime) := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.succ_pos _,hv p hp⟩,hbad p hp⟩
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  calc
    _ = ∑ k ∈ P.image f, ArithmeticFunction.vonMangoldt k :=
      (Finset.sum_image fun _ _ _ _ h ↦ inj h).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)

/-- For each divisor coprime to n, subtract the expected count V / φ(d).
Every divisor of np+1 is coprime to n. -/
lemma local_mean_and_error (P : Finset ℕ) (n D : ℕ) (V : ℝ) :
    (∑ d ∈ Icc 1 D, (ArithmeticFunction.moebius d : ℝ)*Real.log d *
        ((P.filter fun p ↦ d ∣ n*p+1).card : ℝ)) =
      V * (∑ d ∈ Icc 1 D with d.Coprime n,
          (ArithmeticFunction.moebius d : ℝ)*Real.log d / d.totient) +
      ∑ d ∈ Icc 1 D with d.Coprime n, (ArithmeticFunction.moebius d : ℝ)*Real.log d *
        (((P.filter fun p ↦ d ∣ n*p+1).card : ℝ) - V/d.totient) := by
  let w := fun d : ℕ ↦ (ArithmeticFunction.moebius d : ℝ)*Real.log d
  let C := fun d : ℕ ↦ ((P.filter fun p ↦ d ∣ n*p+1).card : ℝ)
  have trim : (∑ d ∈ Icc 1 D, w d * C d) =
      ∑ d ∈ Icc 1 D with d.Coprime n, w d * C d := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hdc
    have hc : ¬ d.Coprime n := fun h ↦ hdc (Finset.mem_filter.mpr ⟨hd,h⟩)
    have empty : (P.filter fun p ↦ d ∣ n*p+1) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p _ h
      exact hc (Nat.Coprime.of_dvd_left h (by simp [Nat.coprime_comm]))
    simp [C,empty]
  change (∑ d ∈ Icc 1 D, w d * C d) = _
  rw [trim, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  change w d * C d = V * (w d / _) + w d * (C d - V / _)
  ring

lemma exponential_margin (t : ℕ) (ht : 10 ≤ t) : 1536*(t+1)^3 < 8^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have h : t+1+1 ≤ 2*(t+1) := by omega
    calc
      1536*(t+1+1)^3 ≤ 1536*(2*(t+1))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
      _ = (1536*(t+1)^3)*8 := by ring
      _ < _ := by rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)

lemma prime_power_budget (n t : ℕ) (h10 : 10 ≤ t) (hn : n ≤ t) :
    32*((t:ℝ)+1) * (Chebyshev.psi (n*(2*64^t)+1:ℕ) -
      Chebyshev.theta (n*(2*64^t)+1:ℕ)) < (64:ℝ)^t := by
  let V : ℝ := ((n*(2*64^t)+1:ℕ):ℝ)
  have hV : V = (n:ℝ)*(2*64^t)+1 := by simp [V]
  have hV1 : 1 ≤ V := by
    rw [hV]
    exact le_add_of_nonneg_left (by positivity)
  have htn : (n:ℝ) ≤ t := by exact_mod_cast hn
  have h64 : (1:ℝ) ≤ 64^t := one_le_pow₀ (by norm_num)
  have hv_le : V ≤ (2*n+1:ℝ)*64^t := by rw [hV]; linarith only [h64]
  have hpows : ((8:ℝ)^t)^2 = (64:ℝ)^t := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hs : Real.sqrt V ≤ (3*((t:ℝ)+1))*(8:ℝ)^t := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [mul_pow, hpows]
    apply hv_le.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith only [htn, sq_nonneg (t:ℝ), (show (0:ℝ) ≤ t by positivity)]
  have hl64 : Real.log 64 ≤ 6 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hl : Real.log V ≤ 8*((t:ℝ)+1) := calc
    Real.log V ≤ Real.log ((2*n+1:ℝ)*64^t) := Real.log_le_log (by linarith) hv_le
    _ = Real.log (2*n+1:ℝ) + (t:ℝ)*Real.log 64 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    _ ≤ _ := by linarith only [Real.log_le_self (show 0 ≤ (2*n+1:ℝ) by positivity),
                                 mul_le_mul_of_nonneg_left hl64 (Nat.cast_nonneg t), htn]
  have herr := Chebyshev.psi_sub_theta_le hV1
  have hnum : (1536:ℝ)*((t:ℝ)+1)^3 < 8^t := by exact_mod_cast exponential_margin t h10
  change 32*((t:ℝ)+1) * (Chebyshev.psi V - Chebyshev.theta V) < _
  calc
    _ ≤ 32*((t:ℝ)+1) * (2 * Real.sqrt V * Real.log V) :=
      mul_le_mul_of_nonneg_left herr (by positivity)
    _ ≤ 32*((t:ℝ)+1) * (2 * ((3*((t:ℝ)+1))*(8:ℝ)^t) * (8*((t:ℝ)+1))) := by
      gcongr
    _ = (1536*((t:ℝ)+1)^3) * (8:ℝ)^t := by ring
    _ < (8:ℝ)^t * 8^t := mul_lt_mul_of_pos_right hnum (by positivity)
    _ = _ := by rw [← sq, hpows]

lemma prime_power_lt_mean {n t : ℕ} (h10 : 10 ≤ t) (hn : n ≤ t) :
    let X : ℕ := 64^t
    Chebyshev.psi (n*(2*X)+1:ℕ) - Chebyshev.theta (n*(2*X)+1:ℕ) <
      (X:ℝ) / Real.log (2*(X:ℝ)) / 4 := by
  let X : ℕ := 64^t
  have castX : (X:ℝ) = (64:ℝ)^t := by simp [X]
  have hx : 1 ≤ (X:ℝ) := by rw [castX]; exact one_le_pow₀ (by norm_num)
  have hlpos : 0 < Real.log (2*(X:ℝ)) := Real.log_pos (by linarith)
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hl64 : Real.log 64 ≤ 6 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]; norm_num; linarith
  have hl : Real.log (2*(X:ℝ)) ≤ 8*((t:ℝ)+1) := by
    rw [Real.log_mul (by norm_num) (by positivity), castX, Real.log_pow]
    linarith only [hl2, mul_le_mul_of_nonneg_left hl64 (Nat.cast_nonneg t),
      (show (0:ℝ) ≤ t by positivity)]
  have bound := prime_power_budget n t h10 hn
  calc
    Chebyshev.psi (n*(2*X)+1:ℕ) - Chebyshev.theta (n*(2*X)+1:ℕ) <
        (X:ℝ)/(32*((t:ℝ)+1)) := by
          apply (lt_div_iff₀ (by positivity)).2
          rw [mul_comm,castX]; exact bound
    _ ≤ _ := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hl])

theorem main : H1 → H2 → H3 → OMA.R_oeis_a089367_R1.H2 := by
  intro localBound discrepancy large n _ hn hlarge
  obtain ⟨t,ht,h₃⟩ := large n hlarge hn
  let X : ℕ := 64^t
  let V : ℝ := (X:ℝ) / Real.log (2*(X:ℝ))
  let P := (Ioc X (2*X)).filter Nat.Prime
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (Nat.one_le_pow t 64 (by decide))
  have hV : 0 ≤ V := div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
  have h₁ := mul_le_mul_of_nonneg_left (localBound n hlarge hn t ht) hV
  have h₂ := discrepancy n hlarge hn t ht
  have split := split_vonMangoldt P n (4^t)
  rw [local_mean_and_error P n (4^t) V] at split
  have mass : V/4 ≤ ∑ p ∈ P, ArithmeticFunction.vonMangoldt (n*p+1) := by
    linarith only [h₁,h₂,h₃,split]
  by_contra! no
  have comp := composite_mass P (by omega : 0 < n) (V := n*(2*X)+1) (by
    intro p hp
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (mem_Ioc.mp (mem_filter.mp hp).1).2) _)
    (fun p hp ↦ no p (mem_filter.mp hp).2)
  exact (not_lt_of_ge (mass.trans comp)) (prime_power_lt_mean (by omega : 10 ≤ t) ht)

end OMA.R_oeis_a089367_R1_H2_R1
