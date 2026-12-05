import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Parity counts along Juggler orbits

Write F(a) for the integer square root of a³. If O is the number of odd
inputs in the first k steps, then the kth value raised to 2^k is at most
the seed raised to 3^O. Divergence forces 3^O/2^k above every fixed bound.
An orbit staying odd cannot stay square. The square runs are exactly the
perfect 2^k-th powers. Besides two explicit families on either side of squares,
at least N/578 seeds below every N ≥ 4194304 are odd with even first image.
-/

-- Reduction JugglerConjecture.juggler_conjecture.R2.H1.R2 of step JugglerConjecture.juggler_conjecture.R2.H1
-- Credit: @csjune

namespace OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R2

open JugglerConjecture

-- The conversion from real powers to integer roots also occurs in the sibling
-- proof JugglerConjecture.juggler_conjecture.R1.H1.
lemma step_sqrt (a : ℕ) : jugglerStep a = Nat.sqrt (if Even a then a else a^3) := by
  unfold jugglerStep
  split
  · rw [← Real.sqrt_eq_rpow, Real.nat_floor_real_sqrt_eq_nat_sqrt]
  · rw [show (3 / 2 : ℝ) = (3 : ℕ) * (1 / 2 : ℝ) by norm_num,
      Real.rpow_mul (Nat.cast_nonneg a), Real.rpow_natCast, ← Real.sqrt_eq_rpow,
      ← Nat.cast_pow, Real.nat_floor_real_sqrt_eq_nat_sqrt]

lemma orbit_path (n : ℕ) : (∀ k : ℕ, jugglerStep^[k+1] n ^ 2 ≤ (if Even (jugglerStep^[k] n) then jugglerStep^[k] n else (jugglerStep^[k] n)^3) ∧
      (if Even (jugglerStep^[k] n) then jugglerStep^[k] n else (jugglerStep^[k] n)^3) < (jugglerStep^[k+1] n+1)^2) := by
  intro k
  rw [Function.iterate_succ_apply', step_sqrt]
  exact ⟨Nat.sqrt_le' _, Nat.lt_succ_sqrt' _⟩

/-- Along any parity word one rounded step costs at most its ideal power. -/
theorem parity_envelope {x : ℕ → ℕ} (hx : (∀ k : ℕ, x (k+1) ^ 2 ≤ (if Even (x k) then x k else (x k)^3) ∧
      (if Even (x k) then x k else (x k)^3) < (x (k+1)+1)^2)) (k : ℕ) :
    x k ^ (2^k) ≤ x 0 ^ (3 ^ (∑ j ∈ Finset.range k, if Even (x j) then 0 else 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := (hx k).1
    have lift := Nat.pow_le_pow_left h (2^k)
    by_cases he : Even (x k)
    · simp only [if_pos he] at lift
      rw [Finset.sum_range_succ, if_pos he, Nat.add_zero, Nat.pow_succ' (m := 2) (n := k), Nat.pow_mul]
      exact lift.trans ih
    · simp only [if_neg he] at lift
      have grow := Nat.pow_le_pow_left ih 3
      calc
        x (k+1) ^ (2^(k+1)) = (x (k+1)^2) ^ (2^k) := by rw [Nat.pow_succ', Nat.pow_mul]
        _ ≤ (x k ^ 3) ^ (2^k) := lift
        _ = (x k ^ (2^k)) ^ 3 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
        _ ≤ (x 0 ^ (3 ^ (∑ j ∈ Finset.range k, if Even (x j) then 0 else 1))) ^ 3 := grow
        _ = x 0 ^ (3 ^ (∑ j ∈ Finset.range (k+1), if Even (x j) then 0 else 1)) := by
          rw [Finset.sum_range_succ, if_neg he, Nat.pow_succ 3, Nat.pow_mul]

lemma parity_bound {x : ℕ → ℕ} (hx : (∀ k : ℕ, x (k+1) ^ 2 ≤ (if Even (x k) then x k else (x k)^3) ∧
      (if Even (x k) then x k else (x k)^3) < (x (k+1)+1)^2)) (h0 : 0 < x 0) {k A : ℕ}
    (h : 3 ^ (∑ j ∈ Finset.range k, if Even (x j) then 0 else 1) ≤ A * 2^k) : x k ≤ x 0 ^ A := by
  have upper := (parity_envelope hx k).trans (Nat.pow_le_pow_right h0 h)
  rw [Nat.pow_mul] at upper
  exact (Nat.pow_le_pow_iff_left (by positivity : 2^k ≠ 0)).mp upper

/-- On a square input the odd branch is exact. -/
lemma oddStep_square (a : ℕ) : Nat.sqrt ((a^2)^3) = a^3 := by
  rw [show (a^2)^3 = (a^3)^2 by ring, Nat.sqrt_eq']

/-- For as long as all inputs are squares, the odd branch accumulates no rounding. -/
lemma exact_square_run (n k : ℕ) (hs : ∀ i < k, ∃ a : ℕ, (fun a : ℕ => Nat.sqrt (a^3))^[i] n = a^2) :
    ((fun a : ℕ => Nat.sqrt (a^3))^[k] n)^(2^k) = n^(3^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, ha⟩ := hs k (Nat.lt_succ_self k)
    have hstep : ((fun a : ℕ => Nat.sqrt (a^3))^[k+1] n)^2 = ((fun a : ℕ => Nat.sqrt (a^3))^[k] n)^3 := by
      rw [Function.iterate_succ_apply', ha, oddStep_square]
      ring
    have prev := ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    calc
      _ = (((fun a : ℕ => Nat.sqrt (a^3))^[k+1] n)^2)^(2^k) := by rw [Nat.pow_succ', Nat.pow_mul]
      _ = (((fun a : ℕ => Nat.sqrt (a^3))^[k] n)^3)^(2^k) := by rw [hstep]
      _ = (((fun a : ℕ => Nat.sqrt (a^3))^[k] n)^(2^k))^3 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
      _ = _ := by rw [prev, ← Nat.pow_mul, ← Nat.pow_succ]

/-- Each prime exponent of the seed limits the length of its initial square run. -/
theorem square_run_divisibility {p n k : ℕ} [Fact p.Prime]
    (hs : ∀ i < k, ∃ a : ℕ, (fun a : ℕ => Nat.sqrt (a^3))^[i] n = a^2) : 2^k ∣ padicValNat p n := by
  have e := congrArg (padicValNat p) (exact_square_run n k hs)
  simp only [padicValNat.pow] at e
  apply (Nat.coprime_pow_primes k k Nat.prime_two Nat.prime_three (by decide)).dvd_of_dvd_mul_left
  exact ⟨_, e.symm⟩

lemma eventually_nonsquare {n : ℕ} (hn : 1 < n) :
    ∃ k, ¬ ∃ a : ℕ, (fun a : ℕ => Nat.sqrt (a^3))^[k] n = a^2 := by
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  let _ : Fact p.Prime := ⟨hp⟩
  let v := padicValNat p n
  have hv : 0 < v := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (by omega : n ≠ 0)).mp
    (by simpa using hpn : p^1 ∣ n)
  by_contra! hall
  have hd := square_run_divisibility (p := p) (k := v) (n := n) (fun i _ => hall i)
  exact (Nat.le_of_dvd hv hd).not_gt v.lt_two_pow_self

/-- Substituting a tower of squares realizes every finite odd prefix length. -/
theorem exact_odd_tower (a k l : ℕ) :
    (fun a : ℕ => Nat.sqrt (a^3))^[k] (a^(2^(k+l))) = (a^(2^l))^(3^k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [show k+1+l = (k+l)+1 by omega, Nat.pow_succ, Nat.pow_mul,
      Function.iterate_succ_apply, oddStep_square]
    rw [show (a^(2^(k+l)))^3 = (a^3)^(2^(k+l)) by
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm], ih]
    simp only [← Nat.pow_mul]
    congr 1
    rw [Nat.pow_succ]
    ring

/-- Exactly the perfect (2^k)-th powers have k consecutive square inputs
on the odd branch, including k=0 and the seeds 0 and 1. -/
theorem square_run_iff_power (n k : ℕ) :
    (∀ i < k, ∃ a : ℕ, (fun a : ℕ => Nat.sqrt (a^3))^[i] n = a^2) ↔ ∃ b : ℕ, n = b^(2^k) := by
  constructor
  · intro hs
    obtain ⟨b, _, hb⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow
      (Nat.coprime_pow_primes k k Nat.prime_two Nat.prime_three (by decide))
      (exact_square_run n k hs)
    exact ⟨b, hb⟩
  · rintro ⟨b,rfl⟩ i hi
    obtain ⟨l, he⟩ : ∃ l, k = i+(l+1) := ⟨k-i-1, by omega⟩
    rw [he, exact_odd_tower]
    refine ⟨(b^(2^l))^(3^i), ?_⟩
    rw [Nat.pow_succ 2, Nat.pow_mul]
    simp only [← Nat.pow_mul]
    congr 1
    ring

/-- Every finite run length is realized by actual Juggler orbits with odd seeds. -/
theorem odd_tower_orbit {a : ℕ} (ha : Odd a) (k l : ℕ) :
    jugglerStep^[k] (a^(2^(k+l))) = (a^(2^l))^(3^k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [show k+1+l = (k+l)+1 by omega, Nat.pow_succ 2, Nat.pow_mul,
      Function.iterate_succ_apply, step_sqrt]
    have hn : ¬ Even ((a^(2^(k+l)))^2) := Nat.not_even_iff_odd.mpr ha.pow.pow
    rw [if_neg hn]
    rw [oddStep_square, show (a^(2^(k+l)))^3 = (a^3)^(2^(k+l)) by
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm], ih ha.pow]
    simp only [← Nat.pow_mul]
    congr 1
    rw [Nat.pow_succ 3]
    ring

/-- Above an odd square, a signed first-order approximation gives the exact
floor when the displacement is small. -/
lemma oddStep_above_square (a b : ℕ) (h : 2*b^2 ≤ a) :
    (fun a : ℕ => Nat.sqrt (a^3)) (a^2+2*b) = a^3+3*a*b := by
  apply (Nat.eq_sqrt'.2 ?_).symm
  constructor
  · nlinarith only [Nat.zero_le (a^2*b^2), Nat.zero_le (b^3)]
  · nlinarith only [Nat.mul_le_mul_right (a^2) h, Nat.mul_le_mul_right b h,
      Nat.zero_le (a^3), Nat.zero_le (a*b)]

/-- Immediately below a square the same integer tangent is the exact floor. -/
lemma oddStep_below_square (a b n : ℕ) (h : 4*b^2 ≤ a)
    (hn : n+2*b = a^2) : (fun a : ℕ => Nat.sqrt (a^3)) n = a^3-3*a*b := by
  have hb2 : b ≤ b^2 := by simpa [sq] using Nat.le_mul_self b
  have ha : 4*b ≤ a := by omega
  have hquad : 8*b ≤ a^2 := by
    nlinarith only [Nat.mul_self_le_mul_self ha, hb2]
  have hsub : 3*a*b ≤ a^3 := by
    nlinarith only [Nat.mul_le_mul_left a hquad]
  have hminus : ((a^3-3*a*b : ℕ) : ℤ) = (a:ℤ)^3-3*a*b := by
    rw [Nat.cast_sub hsub]
    push_cast
    rfl
  have hn_cast : (n:ℤ)+2*b = (a:ℤ)^2 := by exact_mod_cast hn
  have hn' : (n:ℤ) = (a:ℤ)^2-2*b := by omega
  have hfour : 4*(b:ℤ)^2 ≤ a := by exact_mod_cast h
  have height : 8*(b:ℤ) ≤ (a:ℤ)^2 := by exact_mod_cast hquad
  have sqgap := mul_le_mul_of_nonneg_right height (sq_nonneg (b:ℤ))
  have upper := mul_le_mul_of_nonneg_right hfour (sq_nonneg (a:ℤ))
  have cross := mul_le_mul_of_nonneg_right height (Int.natCast_nonneg a)
  apply (Nat.eq_sqrt'.2 ?_).symm
  constructor
  · have claim : ((a^3-3*a*b : ℕ) : ℤ)^2 ≤ (n:ℤ)^3 := by
      rw [hminus, hn']
      nlinarith only [sqgap, mul_nonneg (sq_nonneg (a:ℤ)) (sq_nonneg (b:ℤ))]
    exact_mod_cast claim
  · have claim : (n:ℤ)^3 < (((a^3-3*a*b : ℕ) : ℤ)+1)^2 := by
      rw [hminus, hn']
      nlinarith only [upper,cross, sq_nonneg (a:ℤ), pow_nonneg (Int.natCast_nonneg b) 3,
        mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg b)]
    exact_mod_cast claim

theorem nearSquare_even {n : ℕ} (hn : (∃ a b : ℕ, Odd a ∧ Odd b ∧
      ((2*b^2 ≤ a ∧ n = a^2+2*b) ∨ (4*b^2 ≤ a ∧ n+2*b = a^2)))) : Even ((fun a : ℕ => Nat.sqrt (a^3)) n) := by
  obtain ⟨a,b,ha,hb,⟨h,rfl⟩ | ⟨h,he⟩⟩ := hn
  · rw [oddStep_above_square _ _ h]
    exact ha.pow.add_odd (((by decide : Odd 3).mul ha).mul hb)
  · rw [oddStep_below_square _ _ _ h he]
    have h1 : Odd (a^3) := ha.pow
    have h2 : Odd (3*a*b) := ((by decide : Odd 3).mul ha).mul hb
    obtain ⟨i,hi⟩ := h1
    obtain ⟨j,hj⟩ := h2
    exact ⟨i-j, by omega⟩

/-- Any subcritical rational slope yields an exact parity-count obstruction. -/
lemma subcritical_count {o k p q : ℕ} (hq : 0 < q) (hbase : 3^p ≤ 2^q)
    (hcnt : q*o ≤ p*k) : 3^o ≤ 2^k := by
  apply (Nat.pow_le_pow_iff_left hq.ne').mp
  calc
    (3^o)^q = 3^(q*o) := by rw [← Nat.pow_mul, Nat.mul_comm]
    _ ≤ 3^(p*k) := Nat.pow_le_pow_right (by decide) hcnt
    _ = (3^p)^k := Nat.pow_mul _ _ _
    _ ≤ (2^q)^k := Nat.pow_le_pow_left hbase _
    _ = (2^k)^q := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]

theorem parity_checkpoints_6309 {o k : ℕ} (h : 2^k < 3^o) : 6309*k < 10000*o := by
  by_contra! hc
  exact h.not_ge (subcritical_count (p := 6309) (q := 10000) (by decide) (by decide +kernel) hc)

/-- Any proposed roots can be used in the finite check. The square inequalities
prove the reported first even time and exclude every smaller time. -/
private lemma first_even_sound (root : ℕ → ℕ) (first : ℕ → ℕ → Option ℕ)
    (hzero : ∀ n, first 0 n = if n % 2 = 0 then some 0 else none)
    (hsucc : ∀ f n, first (f+1) n = if n % 2 = 0 then some 0 else
      let z := root n
      if z*z ≤ n^3 ∧ n^3 < (z+1)*(z+1) then (first f z).map Nat.succ else none)
    {f n k : ℕ} (he : first f n = some k) :
    k ≤ f ∧ Even ((fun a : ℕ => Nat.sqrt (a^3))^[k] n) ∧ ∀ j < k, ¬ Even ((fun a : ℕ => Nat.sqrt (a^3))^[j] n) := by
  induction f generalizing n k with
  | zero =>
    by_cases hz : n % 2 = 0
    · simp [hzero, hz] at he
      subst k
      exact ⟨by omega, Nat.even_iff.mpr hz, by omega⟩
    · simp [hzero, hz] at he
  | succ f ih =>
    by_cases hz : n % 2 = 0
    · simp [hsucc, hz] at he
      subst k
      exact ⟨by omega, Nat.even_iff.mpr hz, by omega⟩
    · let z := root n
      have h' : (if z*z ≤ n^3 ∧ n^3 < (z+1)*(z+1) then
          (first f z).map Nat.succ else none) = some k := by
        simpa only [hsucc, hz, if_false, z] using he
      split at h'
      next hs =>
        have hroot : z = Nat.sqrt (n^3) := Nat.eq_sqrt.mpr hs
        cases hr : first f z with
        | none => simp [hr] at h'
        | some l =>
          simp [hr] at h'
          subst k
          obtain ⟨hle, hend, hearly⟩ := ih hr
          refine ⟨by omega, ?_, ?_⟩
          · simpa only [Function.iterate_succ_apply, ← hroot] using hend
          · intro j hj
            cases j with
            | zero => exact fun hov => hz (Nat.even_iff.mp hov)
            | succ j =>
              rw [Function.iterate_succ_apply, ← hroot]
              exact hearly j (by omega)
      next => simp at h'

/-- Balanced blocks use the checked Newton candidates from the sibling's finite
verification. The early return stops each computation at its first even value. -/
private lemma check_odd_block (d i seed want : ℕ) :
    let newton := fun r : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ) id
      (fun _ prev g => let y := (g+r/g)/2
                        if y < g then prev y else g)
    let root := fun n : ℕ => let r := n^3
                             newton r 32 (1 <<< (r.log2/2+1))
    let first := Nat.rec (motive := fun _ => ℕ → Option ℕ)
      (fun n => if n % 2 = 0 then some 0 else none)
      (fun _ prev n => if n % 2 = 0 then some 0 else
        let z := root n
        if z*z ≤ n^3 ∧ n^3 < (z+1)*(z+1) then (prev z).map Nat.succ else none)
    let cover := Nat.rec (motive := fun _ => ℕ → Bool)
      (fun t => (first 19 (2*t+3)).isSome)
      (fun depth prev t => prev t && prev (t+2^depth))
    (cover d i = true → ∀ j, i ≤ j → j < i+2^d → ∃ k ≤ 19, Even ((fun a : ℕ => Nat.sqrt (a^3))^[k] (2*j+3))) ∧
    (first 19 seed = some want → Even ((fun a : ℕ => Nat.sqrt (a^3))^[want] seed) ∧ ∀ j < want, ¬ Even ((fun a : ℕ => Nat.sqrt (a^3))^[j] seed)) := by
  intro newton root first cover
  have spec {f n k : ℕ} := @first_even_sound root first (fun _ => rfl) (fun _ _ => rfl) f n k
  constructor
  · intro hc j hl hu
    induction d generalizing i with
    | zero =>
      have eq : j = i := by simp at hu; omega
      subst j
      obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp hc
      obtain ⟨hf, he, _⟩ := spec (f := 19) (n := 2*i+3) (k := k) hk
      exact ⟨k,hf,he⟩
    | succ d ih =>
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp hc
      by_cases half : j < i+2^d
      · exact ih i left hl half
      · apply ih (i+2^d) right (by omega)
        rw [Nat.pow_succ] at hu
        omega
  · intro hc
    exact (spec (f := 19) (n := seed) (k := want) hc).2

-- Kernel checks of disjoint blocks of 1024 odd seeds.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private lemma initial_odd_block (i : ℕ) (hi : i < 49) :
    ∀ j, 1024*i ≤ j → j < 1024*i+2^10 → ∃ k ≤ 19, Even ((fun a : ℕ => Nat.sqrt (a^3))^[k] (2*j+3)) := by
  interval_cases i <;> exact (check_odd_block 10 _ 0 0).1 (by decide +kernel)

/-- Every odd seed between 3 and 100001 reaches its first even value by time 19. -/
theorem finite_odd_seed {n : ℕ} (hn : 1 < n) (hi : n ≤ 100001) (ho : Odd n) :
    ∃ k ≤ 19, Even ((fun a : ℕ => Nat.sqrt (a^3))^[k] n) := by
  obtain ⟨t,ht⟩ := ho
  have eq : n = 2*(t-1)+3 := by omega
  rw [eq]
  apply initial_odd_block ((t-1)/1024) (by omega) _ (by omega)
  norm_num
  omega

set_option maxRecDepth 4096 in
theorem first_even_15845 :
    Even ((fun a : ℕ => Nat.sqrt (a^3))^[19] 15845) ∧ ∀ j < 19, ¬ Even ((fun a : ℕ => Nat.sqrt (a^3))^[j] 15845) :=
  (check_odd_block 0 0 15845 19).2 (by decide +kernel)

/-- The tangent increments at the left endpoint are a lower bound on all later increments. -/
lemma tangent_step (a n : ℕ) (hn : a^2 ≤ n) : Nat.sqrt (n^3) + 3*a ≤ Nat.sqrt ((n+2)^3) := by
  have h := Nat.sqrt_le' (n^3)
  change (Nat.sqrt (n^3))^2 ≤ n^3 at h
  have hprod : (a * Nat.sqrt (n^3))^2 ≤ (n^2)^2 := by
    calc
      _ = a^2 * (Nat.sqrt (n^3))^2 := mul_pow _ _ _
      _ ≤ n * n^3 := Nat.mul_le_mul hn h
      _ = _ := by ring
  have bound := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hprod
  apply Nat.le_sqrt.2
  nlinarith only [h, bound, hn, Nat.zero_le n]

lemma tangent_end (a m : ℕ) (ha : 64*m ≤ a) :
    Nat.sqrt ((a^2+8*m)^3) ≤ a^3+12*a*m+m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ha
  apply Nat.lt_succ_iff.mp
  apply Nat.sqrt_lt.2
  nlinarith only [Nat.zero_le m, Nat.zero_le d, Nat.zero_le (d*m),
    Nat.zero_le (m^2), Nat.zero_le (m^3), Nat.zero_le (d*m^2),
    Nat.zero_le (m^4), Nat.zero_le (m^2*d^2), Nat.zero_le (m*d^3),
    Nat.zero_le (m^3*d), Nat.zero_le (d^2), Nat.zero_le (d^3)]

private lemma flat_pairs (z : ℕ → ℕ) (hz : Monotone z) (t : ℕ) :
    t ≤ ((Finset.range t).filter fun j => z (2*j) = z (2*j+1)).card + z (2*t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have left := hz (show 2*t ≤ 2*t+1 by omega)
    have right := hz (show 2*t+1 ≤ 2*(t+1) by omega)
    by_cases he : z (2*t) = z (2*t+1)
    · rw [if_pos he, Finset.card_insert_of_notMem (by simp)]
      omega
    · rw [if_neg he]
      omega

/-- For every odd a at least 64m, at least m of the 4m positive odd integers
a², a²+2, ..., a²+8m-2 have an even first image. -/
theorem dense_band (a m : ℕ) (ho : Odd a) (ha : 64*m ≤ a) :
    ∃ S : Finset ℕ, m ≤ S.card ∧ ∀ n ∈ S,
      a^2 ≤ n ∧ n < a^2+8*m ∧ Odd n ∧ Even (Nat.sqrt (n^3)) := by
  classical
  let y := fun j : ℕ => Nat.sqrt ((a^2 + 2*j)^3)
  let z := fun j : ℕ => y j - (a^3+3*a*j)
  have step (j : ℕ) : y j + 3*a ≤ y (j+1) := by
    have h := tangent_step a (a^2+2*j) (by omega)
    simpa only [y, Nat.mul_succ, Nat.add_assoc] using h
  have lower (j : ℕ) : a^3+3*a*j ≤ y j := by
    induction j with
    | zero =>
      simp only [y, Nat.mul_zero, Nat.add_zero]
      rw [show (a^2)^3 = (a^3)^2 by ring, Nat.sqrt_eq']
    | succ j ih =>
      rw [Nat.mul_succ]
      have h := step j
      omega
  have hz : Monotone z := by
    apply monotone_nat_of_le_succ
    intro j
    have h := step j
    dsimp [z]
    rw [Nat.mul_succ (3*a)]
    omega
  have endGap : z (4*m) ≤ m := by
    have h := tangent_end a m ha
    change Nat.sqrt ((a^2+2*(4*m))^3) - (a^3+3*a*(4*m)) ≤ m
    rw [show 2*(4*m) = 8*m by ring, show 3*a*(4*m) = 12*a*m by ring]
    omega
  let T := (Finset.range (2*m)).filter fun j => z (2*j) = z (2*j+1)
  have hcard : m ≤ T.card := by
    have h := flat_pairs z hz (2*m)
    rw [show 2*(2*m) = 4*m by ring] at h
    change 2*m ≤ T.card + z (4*m) at h
    omega
  let idx := fun j : ℕ => if Even (y (2*j)) then 2*j else 2*j+1
  have hidx (j : ℕ) : 2*j ≤ idx j ∧ idx j ≤ 2*j+1 := by
    dsimp [idx]; split <;> omega
  have strict : StrictMono idx := by
    intro j k hjk
    have hj := hidx j
    have hk := hidx k
    omega
  let seed := fun j : ℕ => a^2+2*idx j
  have inj : Function.Injective seed := by
    intro j k he
    apply strict.injective
    change a^2+2*idx j = a^2+2*idx k at he
    omega
  refine ⟨T.image seed, ?_, ?_⟩
  · simpa [Finset.card_image_of_injective _ inj] using hcard
  · intro n hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.1 hn
    obtain ⟨hr, flat⟩ := Finset.mem_filter.mp hj
    have hjl := Finset.mem_range.1 hr
    have hj' := hidx j
    refine ⟨by dsimp [seed]; omega, by dsimp [seed]; omega, ?_, ?_⟩
    · exact ho.pow.add_even (even_two_mul _)
    · change Even (y (idx j))
      dsimp [idx]
      split
      next he => exact he
      next he =>
        have h0 := lower (2*j)
        have h1 := lower (2*j+1)
        change y (2*j) - (a^3+3*a*(2*j)) = y (2*j+1) - (a^3+3*a*(2*j+1)) at flat
        rw [Nat.mul_succ (3*a)] at flat h1
        have eqn : y (2*j+1) = y (2*j)+3*a := by omega
        rw [eqn]
        exact (Nat.not_even_iff_odd.mp he).add_odd ((by decide : Odd 3).mul ho)


private theorem dense_prefix (m : ℕ) :
    ∃ S : Finset ℕ, 32*m*m ≤ S.card ∧
      ∀ n ∈ S, n < (128*m)^2 ∧ Odd n ∧ Even (Nat.sqrt (n^3)) := by
  classical
  let a (i : ℕ) := 64*m+2*i+1
  have bands (i : ℕ) := dense_band (a i) m
    (show Odd (a i) from ⟨32*m+i, by dsimp [a]; omega⟩)
    (show 64*m ≤ a i by dsimp [a]; omega)
  let B := fun i => (bands i).choose
  have gap (i : ℕ) : (a i)^2 + 8*m ≤ (a i+1)^2 := by
    have hi : 64*m ≤ a i := by dsimp [a]; omega
    nlinarith only [hi, Nat.zero_le m]
  have sep {i j : ℕ} (hlt : i < j) : Disjoint (B i) (B j) := by
    apply Finset.disjoint_left.mpr
    intro n hni hnj
    have upper := ((bands i).choose_spec.2 n hni).2.1
    have lower := ((bands j).choose_spec.2 n hnj).1
    have sq := Nat.pow_le_pow_left (show a i + 1 ≤ a j by dsimp [a]; omega) 2
    have hi := gap i
    omega
  let indices := Finset.range (32*m)
  let S := indices.biUnion B
  refine ⟨S, ?_, ?_⟩
  · have disjoint : (indices : Set ℕ).PairwiseDisjoint B := by
      intro i _ j _ hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact sep h
      · exact (sep h).symm
    change 32*m*m ≤ (indices.biUnion B).card
    rw [Finset.card_biUnion disjoint]
    have hsum := Finset.sum_le_sum (s := indices) (fun i _ => (bands i).choose_spec.1)
    simpa [indices, B, Nat.mul_comm] using hsum
  · intro n hn
    obtain ⟨i,hi,hni⟩ := Finset.mem_biUnion.mp hn
    have hlt := Finset.mem_range.mp hi
    obtain ⟨_,hnmax,hodd,heven⟩ := (bands i).choose_spec.2 n hni
    refine ⟨?_,hodd,heven⟩
    have hsq := Nat.pow_le_pow_left (show a i+1 ≤ 128*m by dsimp [a]; omega) 2
    exact hnmax.trans_le ((gap i).trans hsq)

/-- At least 1/578 of all seeds below every sufficiently large cutoff are odd
and have an even first image. No randomness or distribution assumption is used. -/
theorem first_even_density (N : ℕ) (hN : 4194304 ≤ N) :
    ∃ S : Finset ℕ, S ⊆ Finset.range N ∧ N ≤ 578*S.card ∧
      ∀ n ∈ S, Odd n ∧ Even (jugglerStep n) := by
  let m := N.sqrt / 128
  have hroot : 2048 ≤ N.sqrt := Nat.le_sqrt.mpr hN
  have hm : 16 ≤ m := by dsimp [m]; omega
  have hfloor : 128*m ≤ N.sqrt := by dsimp [m]; omega
  have hceil : N.sqrt+1 ≤ 136*m := by dsimp [m] at *; omega
  obtain ⟨S,hcard,hs⟩ := dense_prefix m
  have hlo := (Nat.pow_le_pow_left hfloor 2).trans (Nat.sqrt_le' N)
  have hup := (Nat.lt_succ_sqrt' N).le.trans (Nat.pow_le_pow_left hceil 2)
  refine ⟨S, fun n hn => Finset.mem_range.mpr ((hs n hn).1.trans_le hlo), ?_,
    ?_⟩
  · have h := Nat.mul_le_mul_left 578 hcard
    nlinarith only [hup,h]
  · intro n hn
    obtain ⟨_,ho,he⟩ := hs n hn
    exact ⟨ho, by simpa [step_sqrt, Nat.not_even_iff_odd.mpr ho] using he⟩

/-- Only large odd nonsquares whose first image is odd still need an even return. -/
def H1 : Prop :=
  ∀ n : ℕ, 100001 < n → Odd n → (¬ ∃ a : ℕ, n = a^2) → Odd (Nat.sqrt (n^3)) →
    ∃ k, Even ((fun a : ℕ => Nat.sqrt (a^3))^[k] n)

/-- At arbitrarily late even checkpoints of a path starting at its minimum
even value, the excess of odd inputs must return below some fixed multiple. -/
def H2 : Prop :=
  ∀ x : ℕ → ℕ,
    (∀ k, let r := if Even (x k) then x k else (x k)^3
          x (k+1)^2 ≤ r ∧ r < (x (k+1)+1)^2) →
    1 < x 0 → Even (x 0) → Function.Injective x →
    (∀ k, Even (x k) → x 0 ≤ x k) → (∀ K, ∃ k ≥ K, Even (x k)) →
    let o := fun k : ℕ => ∑ j ∈ Finset.range k, if Even (x j) then 0 else 1
    (∀ k, 0 < k → Even (x k) → 2^k < 3^(o k)) →
    ∃ A : ℕ, ∀ K, ∃ k ≥ K, Even (x k) ∧ 3^(o k) ≤ A*2^k
lemma escape_after {n : ℕ} (h : (Filter.Tendsto (fun k : ℕ => jugglerStep^[k] n) Filter.atTop Filter.atTop)) (i : ℕ) :
    (Filter.Tendsto (fun k : ℕ => jugglerStep^[k] (jugglerStep^[i] n)) Filter.atTop Filter.atTop) := by
  apply Filter.tendsto_atTop.2
  intro b
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 h b)
  apply Filter.eventually_atTop.2
  refine ⟨K, fun k hk => ?_⟩
  rw [← Function.iterate_add_apply]
  exact hK (k+i) (by omega)

private lemma escape_injective {n : ℕ} (h : (Filter.Tendsto (fun k : ℕ => jugglerStep^[k] n) Filter.atTop Filter.atTop)) :
    Function.Injective (fun k : ℕ => jugglerStep^[k] n) := by
  intro i j he
  by_contra hij
  wlog hlt : i < j generalizing i j
  · exact this he.symm (Ne.symm hij) (by omega)
  let y := jugglerStep^[i] n
  have hrep : jugglerStep^[j-i] y = y := by
    dsimp [y]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact he.symm
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.1
    (Filter.tendsto_atTop.1 (escape_after h i) (y+1))
  have hlarge : K ≤ (j-i)*K := Nat.le_mul_of_pos_left _ (by omega)
  have hperiod := Function.iterate_fixed hrep K
  rw [← Function.iterate_mul] at hperiod
  have contra : y+1 ≤ jugglerStep^[(j-i)*K] y := hK _ hlarge
  omega

private lemma escape_gt_one {n : ℕ} (hn : 0 < n) (h : (Filter.Tendsto (fun k : ℕ => jugglerStep^[k] n) Filter.atTop Filter.atTop)) : 1 < n := by
  by_contra hn'
  have h1 : n = 1 := by omega
  subst n
  have hstep : jugglerStep 1 = 1 := by simp [step_sqrt]
  exact (by decide : (0:ℕ) ≠ 1) ((escape_injective h) (by simpa using hstep.symm))

/-- An orbit avoiding all even values agrees with iterations of the single odd map. -/
private lemma agree_odd {n : ℕ} (h : ∀ k, ¬ Even (jugglerStep^[k] n)) (k : ℕ) :
    (fun a : ℕ => Nat.sqrt (a^3))^[k] n = jugglerStep^[k] n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step_sqrt]
    simp [h k]

private lemma even_on_escape (ho : H1) {n : ℕ} (hn : 0 < n) (h : (Filter.Tendsto (fun k : ℕ => jugglerStep^[k] n) Filter.atTop Filter.atTop)) :
    ∃ k, Even (jugglerStep^[k] n) := by
  by_contra! hodd
  obtain ⟨i, hi⟩ := eventually_nonsquare (escape_gt_one hn h)
  rw [agree_odd hodd i] at hi
  let y := jugglerStep^[i] n
  have hy : 1 < y := escape_gt_one
    (OMA.R_JugglerConjecture_juggler_conjecture_R2.iterate_pos hn i) (escape_after h i)
  have hot : Odd y := Nat.not_even_iff_odd.mp (hodd i)
  have hits : ∃ k, Even ((fun a : ℕ => Nat.sqrt (a^3))^[k] y) := by
    by_cases evenFirst : Even (Nat.sqrt (y^3))
    · exact ⟨1, by simpa using evenFirst⟩
    · by_cases small : y ≤ 100001
      · obtain ⟨k, _, hk⟩ := finite_odd_seed hy small hot
        exact ⟨k, hk⟩
      · exact ho y (by omega) hot hi (Nat.not_even_iff_odd.mp evenFirst)
  obtain ⟨k, hk⟩ := hits
  have hevery (j : ℕ) : ¬ Even (jugglerStep^[j] y) := by
    dsimp [y]
    rw [← Function.iterate_add_apply]
    exact hodd _
  rw [agree_odd hevery k] at hk
  exact hevery k hk

/-- Divergence forces the parity excess to exceed every fixed multiple, even
if it is sampled only at a prescribed unbounded set of checkpoints. -/
theorem escape_parity_excess {n : ℕ} (hn : 0 < n) (h : (Filter.Tendsto (fun k : ℕ => jugglerStep^[k] n) Filter.atTop Filter.atTop)) (A : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, A * 2^k < 3 ^ (∑ j ∈ Finset.range k, if Even (jugglerStep^[j] n) then 0 else 1) := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 h (n^A+1))
  refine ⟨K, fun k hk => ?_⟩
  by_contra! hle
  have upper := parity_bound (orbit_path n) hn hle
  have lower := hK k hk
  change jugglerStep^[k] n ≤ n^A at upper
  change n^A+1 ≤ jugglerStep^[k] n at lower
  omega

theorem main : H1 → H2 → OMA.R_JugglerConjecture_juggler_conjecture_R2.H1 := by
  classical
  intro ho he n hn h
  obtain ⟨t, ht⟩ := even_on_escape ho hn h
  have hex : ∃ a : ℕ, Even a ∧ ∃ s : ℕ, jugglerStep^[s] n = a :=
    ⟨_, ht, t, rfl⟩
  let a := Nat.find hex
  obtain ⟨ha, s, hs⟩ : Even a ∧ ∃ s : ℕ, jugglerStep^[s] n = a := Nat.find_spec hex
  have hesc : (Filter.Tendsto (fun k : ℕ => jugglerStep^[k] a) Filter.atTop Filter.atTop) := hs ▸ escape_after h s
  have hpos : 0 < a := hs ▸ OMA.R_JugglerConjecture_juggler_conjecture_R2.iterate_pos hn s
  let x := fun k : ℕ => jugglerStep^[k] a
  have hx0 : x 0 = a := rfl
  have hinj : Function.Injective x := escape_injective hesc
  have hmin (k : ℕ) (hk : Even (x k)) : x 0 ≤ x k := by
    apply Nat.find_le (p := fun v => Even v ∧ ∃ s : ℕ, jugglerStep^[s] n = v)
    exact ⟨hk, k+s, by rw [Function.iterate_add_apply, hs]⟩
  have hco (K : ℕ) : ∃ k ≥ K, Even (x k) := by
    obtain ⟨j, hj⟩ := even_on_escape ho
      (OMA.R_JugglerConjecture_juggler_conjecture_R2.iterate_pos hpos K) (escape_after hesc K)
    refine ⟨j+K, by omega, ?_⟩
    simpa [x, Function.iterate_add_apply] using hj
  have hprefix (k : ℕ) (hk : 0 < k) (hev : Even (x k)) : 2^k < 3 ^ (∑ j ∈ Finset.range k, if Even (x j) then 0 else 1) := by
    by_contra! hle
    have bound := parity_bound (x := x) (orbit_path a) hpos (A := 1)
      (by simpa only [Nat.one_mul] using hle)
    have eqv : x k = x 0 := le_antisymm (by simpa using bound) (hmin k hev)
    exact hk.ne' (hinj eqv)
  obtain ⟨A,hA⟩ := he x (orbit_path a) (escape_gt_one hpos hesc) ha hinj hmin hco hprefix
  obtain ⟨K,hK⟩ := escape_parity_excess hpos hesc A
  obtain ⟨k,hk,_,hbound⟩ := hA K
  exact (hK k hk).not_ge hbound

end OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R2
