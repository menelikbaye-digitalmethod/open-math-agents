import OMAReductions.R_oeis_a282318_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Tactic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @GearoidDC

namespace OMA.R_oeis_a282318_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 300<n → n<8000000000 →
    ∃ p m : ℕ, p.Prime ∧ Squarefree m ∧ ¬m.Prime ∧ n=p+m

def H2 : Prop :=
  ∀ n d a : ℕ, 3 ≤ d → a.Coprime d → 8000000000 ≤ n →
    (100000 < d → 0.03 * Real.sqrt (d:ℝ) * (Real.log d)^3 ≤ Real.log n) →
    |(fun (n d a : ℕ) => ∑ p ∈ (Finset.range (n+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD d]), Real.log p) n d a - n / (d.totient : ℝ)| < n / (160*Real.log n)

def H3 : Prop :=
  ∀ n d a : ℕ, 0 < d → d < n → a.Coprime d →
    (((Finset.range (n+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD d])).card : ℝ)
      ≤ 2*n / ((d.totient : ℝ)*Real.log ((n:ℝ)/d))

end OMA.R_oeis_a282318_R1_H2_R1

namespace A282318
open Real

/- Weak explicit lower bound obtained from Mathlib's elementary Chebyshev estimate. -/
theorem half_lt_theta_large {x : ℝ} (hx : 16384 ≤ x) : x/2 < Chebyshev.theta x := by
  have root : 128 ≤ √x := by
    exact (Real.le_sqrt (by norm_num) (by linarith)).2 (by nlinarith)
  have rpos : 0 < √x := by linarith
  have h128 : log (128 : ℝ) < 5 := by
    rw [show (128:ℝ) = 2^7 by norm_num, log_pow]
    norm_num1
    linarith [log_two_lt_d9]
  have anti := log_div_self_antitoneOn (show exp 1 ≤ (128:ℝ) by linarith [exp_one_lt_three])
    (show exp 1 ≤ √x by linarith [exp_one_lt_three]) root
  change log (√x) / √x ≤ log 128 / 128 at anti
  have hlog : log x ≤ (10/128) * √x := by
    rw [Real.log_sqrt (by linarith : 0 ≤ x)] at anti
    have := (div_le_div_iff₀ rpos (by norm_num : (0:ℝ)<128)).mp anti
    nlinarith [mul_le_mul_of_nonneg_right h128.le rpos.le]
  have hlog2 : log (x+2) ≤ log 2 + log x := by
    rw [← log_mul (by norm_num) (by linarith : x ≠ 0)]
    exact log_le_log (by linarith) (by linarith)
  have hmain := Chebyshev.theta_ge' (by linarith : 1 ≤ x)
  have scale := mul_le_mul_of_nonneg_left hlog rpos.le
  have hbase := mul_le_mul_of_nonneg_left
    (show (0.69:ℝ) ≤ log 2 by linarith [log_two_gt_d9])
    (show 0 ≤ x-1 by linarith)
  have hs := Real.sq_sqrt (by linarith : 0 ≤ x)
  have hr := mul_le_mul_of_nonneg_right root rpos.le
  nlinarith [log_two_lt_d9]

private theorem theta_on_primorial_interval {x : ℝ} {a b k : ℕ}
    (ha : (a : ℝ) ≤ x) (hb : x ≤ b) (hnum : 2^k ≤ primorial a)
    (hgap : (b : ℝ) / 2 < (k : ℝ) * 0.69) : x/2 < Chebyshev.theta x := by
  have hlo : (k : ℝ) * log 2 ≤ Chebyshev.theta a := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast, ← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast hnum)
  have hm := Chebyshev.theta_mono ha
  nlinarith [mul_le_mul_of_nonneg_left (le_of_lt log_two_gt_d9) (Nat.cast_nonneg k)]

private theorem theta_on_lcm_interval {x : ℝ} {m k : ℕ} (hx : 1024 ≤ x)
    (hc : x ≤ 16384) (hs : x ≤ (m : ℝ)^2) (hk : Nat.lcmUpto m ≤ 2^k)
    (hgap : (3*k : ℝ)*0.7 + 12 < 0.19*x) : x/2 < Chebyshev.theta x := by
  have hroot : √x ≤ m := (Real.sqrt_le_iff).2 ⟨by positivity, hs⟩
  have hp (d : ℕ) (hd : 2 ≤ d) : Chebyshev.psi (x ^ (d : ℝ)⁻¹) ≤ k*log 2 := by
    have hpow : x ^ (d : ℝ)⁻¹ ≤ √x := by
      rw [sqrt_eq_rpow]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
      simpa only [one_div] using (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) h)
    calc
      _ ≤ Chebyshev.psi (m : ℝ) := Chebyshev.psi_mono (hpow.trans hroot)
      _ ≤ _ := by
        rw [Chebyshev.psi_eq_log_lcmUpto, ← log_pow]
        exact log_le_log (by exact_mod_cast Nat.lcmUpto_pos m) (by exact_mod_cast hk)
  have hlog : log (x+2) ≤ 15*log 2 := by
    rw [show (15:ℝ) = (15:ℕ) by norm_num, ← log_pow]
    exact log_le_log (by linarith) (by norm_num; linarith)
  have hbase := mul_le_mul_of_nonneg_left
    (show (0.69:ℝ) ≤ log 2 by linarith [log_two_gt_d9]) (show 0 ≤ x-1 by linarith)
  have hupper := mul_le_mul_of_nonneg_left
    (show log 2 ≤ (0.7:ℝ) by linarith [log_two_lt_d9]) (Nat.cast_nonneg k)
  linarith [Chebyshev.psi_ge' (by linarith : 0 ≤ x),
    Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x,
    hp 2 (by decide), hp 3 (by decide), hp 5 (by decide), log_two_lt_d9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/- Suffices for the least missing prime without invoking explicit PNT tables. -/
theorem half_lt_theta {x : ℝ} (hx : 41 ≤ x) : x/2 < Chebyshev.theta x := by
  by_cases a : x ≤ 65
  · exact theta_on_primorial_interval (a:=41) (k:=48) hx a (by decide +kernel) (by norm_num)
  by_cases b : x ≤ 103
  · exact theta_on_primorial_interval (a:=65) (k:=76) (not_le.mp a).le b (by decide +kernel) (by norm_num)
  by_cases c : x ≤ 182
  · exact theta_on_primorial_interval (a:=103) (k:=134) (not_le.mp b).le c (by decide +kernel) (by norm_num)
  by_cases d : x ≤ 327
  · exact theta_on_primorial_interval (a:=182) (k:=241) (not_le.mp c).le d (by decide +kernel) (by norm_num)
  by_cases e : x ≤ 587
  · exact theta_on_primorial_interval (a:=327) (k:=432) (not_le.mp d).le e (by decide +kernel) (by norm_num)
  by_cases f : x ≤ 1024
  · exact theta_on_primorial_interval (a:=587) (k:=793) (not_le.mp e).le f (by decide +kernel) (by norm_num)
  by_cases g : x ≤ 2116
  · exact theta_on_lcm_interval (m:=46) (k:=64) (by linarith) (by linarith)
      (by norm_num; linarith) (by decide +kernel) (by norm_num; linarith)
  by_cases h : x ≤ 16384
  · exact theta_on_lcm_interval (m:=128) (k:=184) (by linarith) h
      (by norm_num; linarith) (by decide +kernel) (by norm_num; linarith)
  exact half_lt_theta_large (by linarith)

end A282318

namespace A282318
open Real Finset

theorem cutoff_log : 22.80 < log (8000000000:ℝ) ∧ log (8000000000:ℝ) < 22.81 := by
  rw [show (8000000000:ℝ) = 2^12 * 5^9 by norm_num,
    log_mul (by norm_num) (by norm_num), log_pow, log_pow]
  norm_num1
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9, log_five_gt_d9, log_five_lt_d9]

/- The least missing prime is small even when the target is divisible by a long
    initial segment of the primes. -/
theorem exists_least_missing {n : ℕ} (hn : 8000000000 ≤ n) :
    ∃ q : ℕ, q.Prime ∧ ¬ q ∣ n ∧ (∀ r : ℕ, r.Prime → r < q → r ∣ n) ∧
      (q : ℝ) ≤ 2*log n := by
  classical
  have pos : 0 < n := by omega
  let x := 2*log (n : ℝ)
  have hl := log_le_log (by norm_num : (0:ℝ)<8000000000) (by exact_mod_cast hn : (8000000000:ℝ) ≤ n)
  have ht := half_lt_theta (x:=x) (by dsimp [x]; linarith [cutoff_log.1])
  have ex : ∃ p : ℕ, p.Prime ∧ ¬ p ∣ n ∧ p ≤ ⌊x⌋₊ := by
    by_contra! h
    have hd : primorial ⌊x⌋₊ ∣ n := by
      rw [← Nat.prod_primeFactors_of_squarefree (squarefree_primorial ⌊x⌋₊),
        Nat.prod_primeFactors_dvd_iff pos.ne', primeFactors_primorial]
      intro r hr
      obtain ⟨le, hp⟩ := Nat.mem_primesLE.mp hr
      exact Nat.mem_primeFactors.mpr ⟨hp, by by_contra no; exact (Nat.not_lt_of_ge le) (h r hp no), pos.ne'⟩
    rw [Chebyshev.theta_eq_log_primorial] at ht
    have le : log (primorial ⌊x⌋₊ : ℝ) ≤ log n := log_le_log
      (by exact_mod_cast primorial_pos ⌊x⌋₊) (by exact_mod_cast Nat.le_of_dvd pos hd)
    dsimp [x] at ht
    linarith
  let q := Nat.find ex
  obtain ⟨hp, hnd, hle⟩ := Nat.find_spec ex
  have hx : 0 ≤ x := by dsimp [x]; linarith [cutoff_log.1]
  refine ⟨q, hp, hnd, ?_, (Nat.le_floor_iff hx).mp hle⟩
  intro r hr hlt
  by_contra no
  exact Nat.find_min ex hlt ⟨hr, no, (le_of_lt hlt).trans hle⟩

/- A global bound for the large-modulus OMA.R_oeis_a282318_R1_H2_R1.H2 validity threshold. -/
theorem bmor_cutoff_le_half {q : ℝ} (hq : 1 ≤ q) :
    0.03 * √q * (log q)^3 ≤ q/2 := by
  let t := log q / 6
  have ht : 0 ≤ t := div_nonneg (log_nonneg hq) (by norm_num)
  have ht1 : t ≤ exp (t-1) := by linarith [Real.add_one_le_exp (t-1)]
  have cube : t^3 ≤ (exp (t-1))^3 := by gcongr
  have h3 : 13 ≤ exp (3:ℝ) := by
    rw [show (3:ℝ) = (3:ℕ)*1 by norm_num, exp_nat_mul]
    nlinarith [show (2.7:ℝ)^3 ≤ (exp 1)^3 by gcongr; linarith [exp_one_gt_d9]]
  have hroot : exp (3*t) = √q := by
    rw [show 3*t = log q / 2 by dsimp [t]; ring, ← Real.log_sqrt (by linarith), exp_log (by positivity)]
  have hid : (exp (t-1))^3 * exp 3 = √q := by
    rw [← exp_nat_mul, ← exp_add, ← hroot]
    congr 1
    norm_num
    ring
  have hmul := mul_le_mul cube h3 (by norm_num) (by positivity)
  have small : 0.03 * (log q)^3 ≤ √q / 2 := by
    dsimp [t] at hmul ht
    rw [hid] at hmul
    nlinarith [pow_nonneg (log_nonneg hq) 3]
  have := mul_le_mul_of_nonneg_right small (Real.sqrt_nonneg q)
  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ q)]



/- The integer-argument specialization of OMA.R_oeis_a282318_R1_H2_R1.H2 Theorem 1.2 used here.
    This is a proposition, with no global assumption or instance. -/


theorem progression_lower (hb : OMA.R_oeis_a282318_R1_H2_R1.H2) {n : ℕ} (hn : 8000000000 ≤ n) (he : 2 ∣ n) :
    ∃ q : ℕ, q.Prime ∧ ¬ q ∣ n ∧ (∀ r : ℕ, r.Prime → r < q → r ∣ n) ∧
      (98 / 100 : ℝ) * n / (q-1 : ℝ) <
        ∑ p ∈ (range n).filter (fun p => p.Prime ∧ q ∣ n-p), log p := by
  obtain ⟨q,hq,hnq,hmin,hsize⟩ := exists_least_missing hn
  have q2 := hq.two_le
  have q3 : 3 ≤ q := by
    by_contra! h
    have eq : q = 2 := by omega
    exact hnq (eq ▸ he)
  have err := hb n q n q3 (hq.coprime_iff_not_dvd.mpr hnq).symm hn
    (fun _ => (bmor_cutoff_le_half (by exact_mod_cast hq.one_le)).trans (by linarith))
  have nnp : ¬ n.Prime := by
    intro hp
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp he
    omega
  have hs : (range (n+1)).filter (fun p => p.Prime ∧ p ≡ n [MOD q]) =
      (range n).filter (fun p => p.Prime ∧ q ∣ n-p) := by
    ext p
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨h, hp, hm⟩
      have ne : p ≠ n := fun e => nnp (e ▸ hp)
      exact ⟨by omega, hp, (Nat.modEq_iff_dvd' (by omega)).mp hm⟩
    · rintro ⟨h, hp, hd⟩
      exact ⟨by omega, hp, (Nat.modEq_iff_dvd' h.le).mpr hd⟩
  have hden : 0 < (q:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < q by omega))
  have hlog : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  have npos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  dsimp only at err
  rw [hs, Nat.totient_prime hq, Nat.cast_sub hq.one_le, Nat.cast_one] at err
  refine ⟨q,hq,hnq,hmin,?_⟩
  have rel : (n:ℝ)/(160*log n) ≤ (2/100:ℝ)*n/(q-1:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hden).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsize npos.le, mul_pos npos hlog]
  linarith [ (abs_lt.mp err).1,
    show (2/100:ℝ)*n/(q-1:ℝ) + (98/100:ℝ)*n/(q-1:ℝ) = n/(q-1:ℝ) by ring ]

end A282318

namespace A282318
open Finset

private theorem reciprocal_tail (k : ℕ) :
    ∑ i ∈ range k, 1 / (((i:ℝ)+212)*((i:ℝ)+211)) =
      1/211 - 1/((k:ℝ)+211) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    have a : (k:ℝ) + 211 ≠ 0 := by positivity
    have b : (k:ℝ) + 212 ≠ 0 := by positivity
    rw [show (k:ℝ) + 1 + 211 = k + 212 by ring]
    field_simp
    ring

private theorem small_prime_sum :
    ∑ p ∈ (range 212).filter (fun p => 5 ≤ p ∧ p.Prime),
      (1 / ((p:ℝ)*((p:ℝ)-1))) < 0.111 - 1/211 := by
  have h : (∑ p ∈ (range 212).filter (fun p => 5 ≤ p ∧ p.Prime),
      (1 / ((p:ℚ)*((p:ℚ)-1)))) < 111/1000 - 1/211 := by decide +kernel
  have hr := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at hr
  exact lt_of_lt_of_le hr (by norm_num)

/- Uniform explicit prime reciprocal sum, suitable for any finite sieve cutoff. -/
theorem reciprocal_prime_sum (s : Finset ℕ) (hs : ∀ p ∈ s, 5 ≤ p ∧ p.Prime) :
    ∑ p ∈ s, 1 / ((p:ℝ)*((p:ℝ)-1)) < 0.111 := by
  let f (p : ℕ) : ℝ := 1 / ((p:ℝ)*((p:ℝ)-1))
  let k := s.sup id + 1
  have nonneg (p : ℕ) (hp : 1 ≤ p) : 0 ≤ f p := by
    dsimp [f]
    have : (1:ℝ) ≤ p := by exact_mod_cast hp
    positivity
  have lo : ∑ p ∈ s.filter (· < 212), f p ≤
      ∑ p ∈ (range 212).filter (fun p => 5 ≤ p ∧ p.Prime), f p := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨mem, lt⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr lt, hs p mem⟩
    · intro p hp _
      exact nonneg p (by have := (mem_filter.mp hp).2.1; omega)
  have hi : ∑ p ∈ s.filter (fun p => ¬ p < 212), f p ≤
      ∑ i ∈ range k, 1 / (((i:ℝ)+212)*((i:ℝ)+211)) := by
    let b := s.filter (fun p => ¬ p < 212)
    have hsum : ∑ p ∈ b, f p = ∑ i ∈ b.image (fun p : ℕ => (p-212 : ℕ)), 1 / (((i:ℝ)+212)*((i:ℝ)+211)) := by
      rw [sum_image]
      · apply sum_congr rfl
        intro p hp
        have h : 212 ≤ p := Nat.le_of_not_gt (mem_filter.mp hp).2
        rw [Nat.cast_sub h]
        dsimp [f]
        rw [sub_add_cancel, show (p:ℝ)-212+211 = p-1 by ring]
      · intro a ha z hz eq
        have := (mem_filter.mp ha).2
        have := (mem_filter.mp hz).2
        dsimp at eq
        omega
    change (∑ p ∈ b, f p) ≤ _
    rw [hsum]
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      have h := Finset.le_sup (f:=id) ((mem_filter.mp hp).1)
      exact mem_range.mpr (by dsimp [k, id] at *; omega)
    · intros
      positivity
  have both := sum_filter_add_sum_filter_not s (· < 212) f
  rw [reciprocal_tail] at hi
  change (∑ p ∈ s, f p) < _
  dsimp [f] at lo
  linarith [small_prime_sum, show 0 < 1 / ((k:ℝ)+211) by positivity]

end A282318

namespace A282318
open Finset Real

/- Every candidate is a different positive multiple, including at the upper endpoint. -/
theorem multiple_candidates_card (s : Finset ℕ) {n d : ℕ} (hd : 0 < d)
    (hs : ∀ p ∈ s, p < n ∧ d ∣ n-p) : s.card ≤ n / d := by
  have val (p : ℕ) (hp : p ∈ s) :
      0 < (n-p)/d ∧ (n-p)/d*d = n-p := by
    have h := hs p hp
    exact ⟨Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt h.1) h.2) hd,
      Nat.div_mul_cancel h.2⟩
  have bound := card_le_card_of_injOn (s:=s) (t:=range (n/d))
    (fun p => (n-p)/d - 1) (by
      intro p hp
      have h := val p hp
      have le : (n-p)/d ≤ n/d := Nat.div_le_div_right (Nat.sub_le n p)
      exact mem_range.mpr ((Nat.sub_one_lt h.1.ne').trans_le le)) (by
      intro p hp b hb eq
      have a := val p hp
      have c := val b hb
      have ep : (n-p)/d = (n-b)/d := by dsimp at eq; omega
      rw [ep] at a
      have := hs p hp
      have := hs b hb
      omega)
  simpa using bound

theorem square_weight {n q r : ℕ} (s : Finset ℕ) (hq : 0 < q) (hr : 0 < r)
    (cop : q.Coprime r) (hs : ∀ p ∈ s, p < n ∧ q ∣ n-p ∧ r^2 ∣ n-p) :
    ∑ p ∈ s, log p ≤ ((n / (q*r^2) : ℕ) : ℝ) * log n := by
  have hc := multiple_candidates_card s (d:=q*r^2) (by positivity) (fun p hp =>
    ⟨(hs p hp).1, (cop.pow_right 2).mul_dvd_of_dvd_of_dvd (hs p hp).2.1 (hs p hp).2.2⟩)
  calc
    _ ≤ ∑ _p ∈ s, log n := by
      apply sum_le_sum
      intro p hp
      rcases Nat.eq_zero_or_pos p with rfl | pos
      · simpa using Real.log_natCast_nonneg n
      · exact log_le_log (by exact_mod_cast pos) (by exact_mod_cast (hs p hp).1.le)
    _ = (s.card : ℝ) * log n := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (log_natCast_nonneg n)

/- All square obstructions belonging to prime factors of n cost at most log n together. -/
theorem shared_prime_weight {n : ℕ} (hn : 0 < n) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p < n ∧ ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ r^2 ∣ n-p) :
    ∑ p ∈ s, log p ≤ log n := by
  have sub : s ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hprime,hlt,r,hr,hrn,hsq⟩ := hs p hp
    have hrp : r ∣ p := by
      have hsub : r ∣ n-p := (dvd_pow_self r (by decide : 2 ≠ 0)).trans hsq
      have := Nat.dvd_sub hrn hsub
      rwa [Nat.sub_sub_self hlt.le] at this
    have eq := (Nat.prime_dvd_prime_iff_eq hr hprime).mp hrp
    exact Nat.mem_primeFactors.mpr ⟨hprime, eq ▸ hrn, hn.ne'⟩
  calc
    _ ≤ ∑ p ∈ n.primeFactors, log p :=
      sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => log_natCast_nonneg p)
    _ = log (∏ p ∈ n.primeFactors, p : ℕ) := by
      rw [Nat.cast_prod, Real.log_prod]
      exact fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    _ ≤ _ := log_le_log (by
      exact_mod_cast Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos))
      (by exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))

end A282318

namespace A282318

theorem odd_square_step {x : ℝ} (hx : 1 < x) :
    1 / x^2 ≤ (1 / (x-1) - 1 / (x+1)) / 2 := by
  have pos : 0 < (x-1)*(x+1) := mul_pos (by linarith) (by linarith)
  calc
    1 / x^2 ≤ 1 / ((x-1)*(x+1)) := one_div_le_one_div_of_le pos (by nlinarith)
    _ = _ := by
      field_simp [show x-1 ≠ 0 by linarith, show x+1 ≠ 0 by linarith]
      ring

/- Every finite run of odd-spaced reciprocal squares has an explicit tail bound. -/
theorem reciprocal_square_tail {a : ℝ} (ha : 1 < a) (k : ℕ) :
    ∑ i ∈ Finset.range k, 1 / (a + 2*(i : ℝ))^2 ≤
      (1 / (a-1) - 1 / (a + 2*(k : ℝ) - 1)) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h := odd_square_step (x := a + 2*(k : ℝ))
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
    rw [show a + 2*((k : ℝ)+1) - 1 = a + 2*(k : ℝ) + 1 by ring]
    linarith

end A282318

namespace A282318
open Real Finset

/- Only the integer Brun–Titchmarsh bound for a single reduced residue is needed. -/


/- Uniform in the changing forcing modulus. -/
theorem forcing_log {L q : ℝ} (hL : 22.8 ≤ L) (hq : 0 < q) (size : q ≤ 2*L) :
    log q < 0.168*L := by
  have tangent := Real.log_le_sub_one_of_pos (x:=2*L/45) (by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at tangent
  have l45 : log (45:ℝ) < 3.807 := by
    rw [show (45:ℝ)=3^2*5 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num1
    linarith [log_three_lt_d9, log_five_lt_d9]
  linarith [log_le_log hq size]

/- An elementary polynomial-versus-exponential comparison based at the exact cutoff. -/
private theorem polynomial_growth {x : ℝ} (hx : 8000000000 ≤ x) (k : ℕ) (hk : k ≠ 0)
    (hkL : (k : ℝ) ≤ log 8000000000) :
    (log x / log 8000000000)^k ≤ x/8000000000 := by
  let a := log (8000000000:ℝ)
  let t := (log x-a)/(k:ℝ)
  have ap : 0 < a := by dsimp [a]; linarith [cutoff_log.1]
  have kp : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have dif : 0 ≤ log x-a := sub_nonneg.mpr (log_le_log (by norm_num) hx)
  have h : log x/a ≤ exp t := by
    have le := div_le_div_of_nonneg_left dif kp hkL
    have eq : log x/a = 1+(log x-a)/a := by field_simp; ring
    rw [eq]
    linarith [Real.add_one_le_exp t]
  have hp := pow_le_pow_left₀ (div_nonneg (by linarith : 0 ≤ log x) ap.le) h k
  rw [← exp_nat_mul, show (k:ℝ)*t=log x-a by dsimp [t]; field_simp,
    Real.exp_sub, exp_log (by linarith)] at hp
  dsimp [a] at hp
  rwa [exp_log (by norm_num : (0:ℝ)<8000000000)] at hp

theorem large_square_scale {x d Y : ℝ} (hx : 8000000000 ≤ x) (hd : 0 < d)
    (hsize : d ≤ 2*log x) (hy : 0 ≤ Y) (hpow : Y^4=x/d) :
    log x / (2*(Y-1)) < 0.101 := by
  let L := log x
  have hlo : 22.8 < L := by
    dsimp [L]
    linarith [cutoff_log.1, log_le_log (by norm_num : (0:ℝ)<8000000000) hx]
  have p := polynomial_growth hx 5 (by decide) (by norm_num; linarith [cutoff_log.1])
  have ap : 0 < log (8000000000:ℝ) := by linarith [cutoff_log.1]
  rw [div_pow] at p
  have p' := (div_le_div_iff₀ (pow_pos ap 5) (by norm_num : (0:ℝ)<8000000000)).mp p
  have endpoint : 1250 * (log (8000000000:ℝ))^5 ≤ 8000000000 := by
    have := pow_le_pow_left₀ ap.le cutoff_log.2.le 5
    norm_num at this ⊢
    linarith
  have scale : 1250*L^5 ≤ x := by
    have := mul_le_mul_of_nonneg_left endpoint (by linarith : 0 ≤ x)
    dsimp [L]
    linarith
  have hy4 : (5*L)^4 ≤ Y^4 := by
    rw [hpow, le_div_iff₀ hd]
    have := mul_le_mul_of_nonneg_left hsize (pow_nonneg (by linarith : 0 ≤ 5*L) 4)
    change d ≤ 2*L at hsize
    change (5*L)^4*d ≤ (5*L)^4*(2*L) at this
    nlinarith
  have hyl : 5*L ≤ Y := by
    by_contra! h
    exact (not_lt_of_ge hy4) (pow_lt_pow_left₀ h hy (by decide))
  apply (div_lt_iff₀ (by linarith : 0 < 2*(Y-1))).mpr
  change L < _
  linarith

theorem exceptional_scale {x : ℝ} (hx : 8000000000 ≤ x) :
    4*(log x)^2 < 0.000001*x := by
  have ap : 0 < log (8000000000:ℝ) := by linarith [cutoff_log.1]
  have p := polynomial_growth hx 2 (by decide) (by norm_num; linarith [cutoff_log.1])
  rw [div_pow] at p
  have p' := (div_le_div_iff₀ (pow_pos ap 2) (by norm_num : (0:ℝ)<8000000000)).mp p
  have cap := pow_le_pow_left₀ ap.le cutoff_log.2.le 2
  have h := mul_le_mul_of_nonneg_left cap (by linarith : 0 ≤ x)
  norm_num at h
  linarith

end A282318

namespace A282318
open Finset Real

theorem thetaAP_upper (bt : OMA.R_oeis_a282318_R1_H2_R1.H3) {n d a : ℕ} (hd : 0 < d)
    (hlt : d < n) (cop : a.Coprime d) :
    (fun (n d a : ℕ) => ∑ p ∈ (Finset.range (n+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD d]), Real.log p) n d a ≤ 2*(n:ℝ)*log n / ((d.totient:ℝ)*log ((n:ℝ)/d)) := by
  let s := (range (n+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD d])
  calc
    (fun (n d a : ℕ) => ∑ p ∈ (Finset.range (n+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD d]), Real.log p) n d a ≤ ∑ _p ∈ s, log n := by
      apply sum_le_sum
      intro p hp
      have hh := mem_filter.mp hp
      exact log_le_log (by exact_mod_cast hh.2.1.pos)
        (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hh.1))
    _ = (s.card:ℝ)*log n := by simp
    _ ≤ (2*n / ((d.totient:ℝ)*log ((n:ℝ)/d))) * log n :=
      mul_le_mul_of_nonneg_right (bt n d a hd hlt cop) (log_natCast_nonneg n)
    _ = _ := by ring

/- After imposing the two congruences, the index is D=d*r² and
    D² ≤ n*d. This includes both the odd CRT class and the even class. -/
theorem small_square_AP (bt : OMA.R_oeis_a282318_R1_H2_R1.H3) {n d D a : ℕ} (hn : 8000000000 ≤ n)
    (hd : 0 < d) (hD : 0 < D) (size : (d:ℝ) ≤ 2*log n)
    (small : D^2 ≤ n*d) (cop : a.Coprime D) :
    (fun (n d a : ℕ) => ∑ p ∈ (Finset.range (n+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD d]), Real.log p) n D a ≤ 4.81*n/(D.totient:ℝ) := by
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have dn : (0:ℝ)<d := by exact_mod_cast hd
  have Dn : (0:ℝ)<D := by exact_mod_cast hD
  have L : 22.8 ≤ log (n:ℝ) := by
    have := log_le_log (by norm_num : (0:ℝ)<8000000000) (by exact_mod_cast hn : (8000000000:ℝ)≤n)
    linarith [cutoff_log.1]
  have logd := forcing_log L dn size
  have sq := log_le_log (pow_pos Dn 2) (by exact_mod_cast small : (D:ℝ)^2 ≤ (n:ℝ)*d)
  rw [log_pow, log_mul npos.ne' dn.ne'] at sq
  norm_num1 at sq
  have diff : 0.416*log n < log ((n:ℝ)/D) := by
    rw [log_div npos.ne' Dn.ne']
    linarith
  have Dlt : D<n := by
    have h : log (D:ℝ) < log n := by linarith
    exact_mod_cast (log_lt_log_iff Dn npos).mp h
  have den : (0:ℝ)<D.totient := by exact_mod_cast Nat.totient_pos.mpr hD
  have pos : 0 < log ((n:ℝ)/D) := by linarith
  refine (thetaAP_upper bt hD Dlt cop).trans ?_
  rw [div_le_div_iff₀ (mul_pos den pos) den]
  have a : 2*log n ≤ 4.81*log ((n:ℝ)/D) := by linarith
  have b := mul_le_mul_of_nonneg_left a (mul_nonneg npos.le den.le)
  linarith only [b]

/- Summing the individually enlarged progressions costs less than 0.534 of
    the target's main term, uniformly in the square cutoff. -/
theorem small_square_sum (s : Finset ℕ) {M : ℝ} (pos : 0 < M) (weight : ℕ → ℝ)
    (hs : ∀ r ∈ s, 5 ≤ r ∧ r.Prime)
    (each : ∀ r ∈ s, weight r ≤ (4.81*M) * (1/((r:ℝ)*((r:ℝ)-1)))) :
    ∑ r ∈ s, weight r < 0.534*M := by
  apply lt_of_le_of_lt (sum_le_sum each)
  rw [← mul_sum]
  have h := mul_lt_mul_of_pos_left (reciprocal_prime_sum s hs) (by positivity : 0 < 4.81*M)
  linarith

end A282318

namespace A282318
open Finset Real



theorem mass_mono {s t : Finset ℕ} (h : s ⊆ t) : (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) s ≤ (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) t :=
  sum_le_sum_of_subset_of_nonneg h (fun p _ _ => log_natCast_nonneg p)

theorem mass_union (s t : Finset ℕ) : (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) (s∪t) ≤ (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) s + (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) t := by
  have eq : (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) (s∪t)+(fun s : Finset ℕ => ∑ p ∈ s, Real.log p) (s∩t)=(fun s : Finset ℕ => ∑ p ∈ s, Real.log p) s+(fun s : Finset ℕ => ∑ p ∈ s, Real.log p) t := sum_union_inter
  have pos : 0 ≤ (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) (s∩t) := sum_nonneg (fun p _ => log_natCast_nonneg p)
  dsimp only at *
  linarith

theorem mass_biUnion (i : Finset ℕ) (s : ℕ → Finset ℕ) :
    (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) (i.biUnion s) ≤ ∑ r ∈ i, (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) (s r) := by
  induction i using Finset.induction_on with
  | empty => simp
  | @insert a i ha ih =>
    rw [biUnion_insert, sum_insert ha]
    linarith [mass_union (s a) (i.biUnion s)]

theorem exceptional_value (s : Finset ℕ) {n q : ℕ}
    (hs : ∀ p ∈ s, p<n ∧ n-p=q) : (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) s ≤ log n := by
  have sub : s ⊆ {n-q} := by
    intro p hp
    have := hs p hp
    exact mem_singleton.mpr (by omega)
  apply (mass_mono sub).trans
  simp only [sum_singleton]
  rcases Nat.eq_zero_or_pos (n-q) with h | h
  · simpa [h] using log_natCast_nonneg n
  · exact log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.sub_le n q)

theorem positive_weight_witness {s t : Finset ℕ} (h : (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) t < (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) s) :
    ∃ p ∈ s, p ∉ t := by
  by_contra! no
  exact (not_le_of_gt h) (mass_mono no)

end A282318

namespace A282318
open Finset Real

/- Subsets of the odd integers inherit the midpoint telescoping bound. -/
theorem odd_subset_tail (s : Finset ℕ) {Y : ℝ} (hy : 1 < Y)
    (hs : ∀ r ∈ s, Odd r ∧ Y < r) :
    ∑ r ∈ s, 1/(r:ℝ)^2 ≤ 1/(2*(Y-1)) := by
  by_cases ne : s.Nonempty
  · let a := s.min' ne
    have ha := hs a (s.min'_mem ne)
    have hl (r : ℕ) (hr : r ∈ s) : a ≤ r := s.min'_le r hr
    have rep (r : ℕ) (hr : r ∈ s) : r = a + 2*((r-a)/2) := by
      obtain ⟨i,hi⟩ := (hs r hr).1
      obtain ⟨j,hj⟩ := ha.1
      have := hl r hr
      omega
    let k := s.sup id + 1
    let t := s.image (fun r => (r-a)/2)
    have sum_eq : ∑ r ∈ s, 1/(r:ℝ)^2 = ∑ i ∈ t, 1/((a:ℝ)+2*i)^2 := by
      rw [sum_image]
      · apply sum_congr rfl
        intro r hr
        have eq : (r:ℝ) = (a:ℝ)+2*((((r-a)/2):ℕ):ℝ) := by exact_mod_cast rep r hr
        rw [← eq]
      · intro x hx z hz eq
        dsimp at eq
        linarith only [rep x hx, rep z hz, eq]
    rw [sum_eq]
    have hsub : t ⊆ range k := by
      intro i hi
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hi
      have le := le_sup (f:=id) hr
      apply mem_range.mpr
      dsimp [k, id] at *
      omega
    have comp := sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ => 1/((a:ℝ)+2*i)^2)
      hsub (fun _ _ _ => by positivity)
    have aa : 1 < (a:ℝ) := hy.trans ha.2
    have tail := reciprocal_square_tail aa k
    have fin : 0 ≤ 1/((a:ℝ)+2*(k:ℝ)-1) := by
      apply one_div_nonneg.mpr
      have := Nat.cast_nonneg (α:=ℝ) k
      linarith
    have den : 1/((a:ℝ)-1) ≤ 1/(Y-1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith [ha.2])
    rw [show 1/(2*(Y-1)) = (1/(Y-1))/2 by rw [div_div, mul_comm]]
    linarith
  · simp [not_nonempty_iff_eq_empty.mp ne, show 0 ≤ Y-1 by linarith]

/- The normalized obstruction from all large squares. The effective divisor
    Q is q for even targets and 2 for the mod-four construction. -/
theorem large_square_sum {n Q : ℕ} {Y : ℝ} (hq : 0<Q) (hy : 1<Y)
    (s : Finset ℕ) (sets : ℕ → Finset ℕ)
    (hs : ∀ r ∈ s, Odd r ∧ Y<r ∧ Q.Coprime r)
    (hsets : ∀ r ∈ s, ∀ p ∈ sets r, p<n ∧ Q ∣ n-p ∧ r^2 ∣ n-p) :
    ∑ r ∈ s, ∑ p ∈ sets r, log p ≤ ((n:ℝ)/Q) * (log n/(2*(Y-1))) := by
  have pos : (0:ℝ)<Q := by exact_mod_cast hq
  have fac : 0 ≤ ((n:ℝ)/Q)*log n := mul_nonneg (by positivity) (log_natCast_nonneg n)
  calc
    _ ≤ ∑ r ∈ s, (((n:ℝ)/Q)*log n) * (1/(r:ℝ)^2) := by
      apply sum_le_sum
      intro r hr
      have rp : (0:ℝ)<r := by linarith [(hs r hr).2.1]
      have rpos : 0<r := by exact_mod_cast rp
      apply (square_weight (sets r) hq rpos (hs r hr).2.2 (hsets r hr)).trans
      have hd : (0:ℝ)<((Q*r^2:ℕ):ℝ) := by positivity
      have bound : ((n/(Q*r^2):ℕ):ℝ) ≤ (n:ℝ)/((Q*r^2:ℕ):ℝ) := by
        apply (le_div_iff₀ hd).mpr
        exact_mod_cast Nat.div_mul_le_self n (Q*r^2)
      calc
        _ ≤ ((n:ℝ)/((Q*r^2:ℕ):ℝ))*log n := mul_le_mul_of_nonneg_right bound (log_natCast_nonneg n)
        _ = _ := by push_cast; ring
    _ ≤ _ := by
      rw [← mul_sum]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left (odd_subset_tail s hy (fun r hr => ⟨(hs r hr).1,(hs r hr).2.1⟩)) fac
        _ = _ := by ring

end A282318

namespace A282318
open Real

theorem log_lower_at_cutoff {n : ℕ} (hn : 8000000000≤n) : 22.8 < log (n:ℝ) := by
  have := log_le_log (by norm_num : (0:ℝ)<8000000000) (by exact_mod_cast hn : (8000000000:ℝ)≤n)
  linarith [cutoff_log.1]

/- Cost of the square of the forcing prime for an even target. -/
theorem forcing_square (bm : OMA.R_oeis_a282318_R1_H2_R1.H2) (bt : OMA.R_oeis_a282318_R1_H2_R1.H3) {n q : ℕ}
    (hn : 8000000000≤n) (q3 : 3≤q) (pr : q.Prime) (cop : n.Coprime q)
    (size : (q:ℝ)≤2*log n) :
    (fun (n d a : ℕ) => ∑ p ∈ (Finset.range (n+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD d]), Real.log p) n (q^2) n ≤ 0.336*(n:ℝ)/((q:ℝ)-1) := by
  have L := log_lower_at_cutoff hn
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have qmin : (3:ℝ)≤q := by exact_mod_cast q3
  have qp : (0:ℝ)<q := by linarith
  have den : 0 < (q:ℝ)-1 := by linarith
  have tot : ((q^2).totient:ℝ)=(q:ℝ)*((q:ℝ)-1) := by
    rw [Nat.totient_prime_pow_succ pr 1, pow_one, Nat.cast_mul, Nat.cast_sub pr.one_le, Nat.cast_one]
  by_cases sm : q≤7
  · have err := bm n (q^2) n (by nlinarith) (cop.pow_right 2) hn (by intro h; nlinarith)
    rw [tot] at err
    have qmax : (q:ℝ)≤7 := by exact_mod_cast sm
    have frac : (n:ℝ)/(q*((q:ℝ)-1)) ≤ (n/((q:ℝ)-1))/3 := by
      rw [div_div, div_le_div_iff₀ (mul_pos qp den) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left qmin (mul_nonneg np.le den.le)]
    have error : (n:ℝ)/(160*log n) ≤ 0.002*n/((q:ℝ)-1) := by
      rw [div_le_div_iff₀ (by linarith) den]
      have h : (q:ℝ)-1 ≤ 0.32*log n := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h np.le]
    have mpos := div_pos np den
    linarith only [(abs_lt.mp err).2, frac, error, mpos,
      show 0.002*(n:ℝ)/((q:ℝ)-1)=0.002*(n/((q:ℝ)-1)) by ring,
      show 0.336*(n:ℝ)/((q:ℝ)-1)=0.336*(n/((q:ℝ)-1)) by ring]
  · have big : 11≤q := by
      by_contra! h
      have low : 8≤q := by omega
      interval_cases q <;> exact (by decide : ¬ Nat.Prime _) pr
    have qbig : (11:ℝ)≤q := by exact_mod_cast big
    have logq := forcing_log L.le qp size
    have hlog : 0.664*log n < log ((n:ℝ)/((q^2:ℕ):ℝ)) := by
      push_cast
      rw [log_div np.ne' (by positivity), log_pow]
      norm_num1
      linarith
    have hlt : q^2<n := by
      have h : log ((q:ℝ)^2) < log n := by rw [log_pow]; norm_num1; linarith
      exact_mod_cast (log_lt_log_iff (pow_pos qp 2) np).mp h
    have b := thetaAP_upper bt (pow_pos pr.pos 2) hlt (cop.pow_right 2)
    rw [tot] at b
    apply b.trans
    have pos : 0 < log ((n:ℝ)/((q^2:ℕ):ℝ)) := by linarith
    rw [div_le_div_iff₀ (mul_pos (mul_pos qp den) pos) den]
    have h : 2*log n ≤ 0.336 * (q:ℝ) * log ((n:ℝ)/((q^2:ℕ):ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_right qbig pos.le]
    nlinarith only [mul_le_mul_of_nonneg_left h (mul_nonneg np.le den.le)]

/- The odd target's main class and its exceptional square class. -/
theorem odd_AP_budget (bm : OMA.R_oeis_a282318_R1_H2_R1.H2) {n a : ℕ} (hn : 8000000000≤n) (cop : a.Coprime 4) :
    0.999*((n:ℝ)/2) < (fun (n d a : ℕ) => ∑ p ∈ (Finset.range (n+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD d]), Real.log p) n 4 a := by
  have err := bm n 4 a (by decide) cop hn (by intro h; omega)
  have L := log_lower_at_cutoff hn
  have frac : (n:ℝ)/(160*log n) ≤ 0.0005*n := by
    rw [div_le_iff₀ (by linarith)]
    have h : 1 ≤ 0.08*log n := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n)]
  rw [show (4:ℕ).totient=2 by decide] at err
  norm_num1 at err
  linarith [(abs_lt.mp err).1]

theorem odd_nine_budget (bm : OMA.R_oeis_a282318_R1_H2_R1.H2) {n : ℕ} (hn : 8000000000≤n) (cop : n.Coprime 9) :
    (fun (n d a : ℕ) => ∑ p ∈ (Finset.range (n+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD d]), Real.log p) n 9 n < 0.336*((n:ℝ)/2) := by
  have err := bm n 9 n (by decide) cop hn (by intro h; omega)
  have L := log_lower_at_cutoff hn
  have frac : (n:ℝ)/(160*log n) ≤ 0.001*n := by
    rw [div_le_iff₀ (by linarith)]
    have h : 1 ≤ 0.16*log n := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n)]
  rw [show (9:ℕ).totient=6 by decide] at err
  norm_num1 at err
  linarith [(abs_lt.mp err).2, Nat.cast_nonneg (α:=ℝ) n]

end A282318

namespace A282318
open Finset Real

private theorem coprime_of_equiv {x a d : ℕ} (h : x ≡ a [MOD d]) (cop : a.Coprime d) :
    x.Coprime d := by
  change x.gcd d = 1
  calc
    x.gcd d = (x%d).gcd d := by rw [Nat.gcd_comm x d, Nat.gcd_rec]
    _ = (a%d).gcd d := by rw [show x%d=a%d from h]
    _ = a.gcd d := by rw [Nat.gcd_comm a d, Nat.gcd_rec d a]
    _ = 1 := cop

theorem subset_theta {s : Finset ℕ} {n d a : ℕ}
    (hs : ∀ p ∈ s, p<n ∧ p.Prime ∧ p ≡ a [MOD d]) :
    ∑ p ∈ s, log p ≤ (fun (n d a : ℕ) => ∑ p ∈ (Finset.range (n+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD d]), Real.log p) n d a := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hl,pr,eq⟩ := hs p hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),pr,eq⟩
  · intro p _ _
    exact log_natCast_nonneg p

theorem small_square_class (bt : OMA.R_oeis_a282318_R1_H2_R1.H3) {n d a r : ℕ}
    (hn : 8000000000≤n) (hd : 0<d) (size : (d:ℝ)≤2*log n)
    (hr : r.Prime) (cop : d.Coprime r) (ca : a.Coprime d) (cn : n.Coprime r)
    (small : (d*r^2)^2 ≤ n*d) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p<n ∧ p.Prime ∧ p ≡ a [MOD d] ∧ r^2 ∣ n-p) :
    ∑ p ∈ s, log p ≤ (4.81*((n:ℝ)/d.totient))*(1/((r:ℝ)*((r:ℝ)-1))) := by
  let c := Nat.chineseRemainder (cop.pow_right 2) a n
  have cc : (c:ℕ).Coprime (d*r^2) := Nat.coprime_mul_iff_right.mpr
    ⟨coprime_of_equiv c.property.1 ca, coprime_of_equiv c.property.2 (cn.pow_right 2)⟩
  have sub : ∑ p ∈ s, log p ≤ (fun (n d a : ℕ) => ∑ p ∈ (Finset.range (n+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD d]), Real.log p) n (d*r^2) c := by
    apply subset_theta
    intro p hp
    obtain ⟨hl,pr,eq,dv⟩ := hs p hp
    exact ⟨hl,pr,Nat.chineseRemainder_modEq_unique (cop.pow_right 2) eq ((Nat.modEq_iff_dvd' hl.le).mpr dv)⟩
  apply sub.trans
  have rp := hr.pos
  have b := small_square_AP bt hn hd (mul_pos hd (pow_pos rp 2)) size small cc
  rw [Nat.totient_mul (cop.pow_right 2), Nat.totient_prime_pow_succ hr 1, pow_one,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hr.one_le, Nat.cast_one] at b
  apply b.trans_eq
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end A282318

namespace A282318
open Finset Real

/- Uniform loss bound. The progression modulus d and the forced divisor Q
    may differ; this distinguishes the odd class modulo 4 from its divisor 2. -/
theorem bad_weight (bt : OMA.R_oeis_a282318_R1_H2_R1.H3) {n d Q a e : ℕ} (hn : 8000000000≤n)
    (hd : 0<d) (hq : 0<Q) (qdiv : Q ∣ d) (tq : d.totient≤Q)
    (size : (d:ℝ)≤2*log n) (cop : a.Coprime d) (s : Finset ℕ)
    (members : ∀ p ∈ s, p<n ∧ p.Prime ∧ p ≡ a [MOD d] ∧ Q ∣ n-p)
    (classify : ∀ p ∈ s, ∀ r : ℕ, r.Prime → r^2 ∣ n-p → ¬r ∣ n → r≠e →
      5≤r ∧ d.Coprime r)
    (special : (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) (s.filter (fun p => e^2 ∣ n-p ∧ ¬e ∣ n)) ≤ 0.336*((n:ℝ)/d.totient)) :
    (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) (s.filter (fun p => ¬Squarefree (n-p) ∨ n-p=Q)) < 0.972*((n:ℝ)/d.totient) := by
  classical
  let M := (n:ℝ)/d.totient
  let Y := √(√((n:ℝ)/d))
  have L := log_lower_at_cutoff hn
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have qp : (0:ℝ)<Q := by exact_mod_cast hq
  have tp : (0:ℝ)<d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have mp : 0<M := div_pos np tp
  have powY : Y^4=(n:ℝ)/d := by
    dsimp [Y]
    nlinarith [sq_sqrt (sqrt_nonneg ((n:ℝ)/d)), sq_sqrt (div_nonneg np.le dp.le),
      show (√(√((n:ℝ)/d)))^4=((√(√((n:ℝ)/d)))^2)^2 by ring]
  have dy : (d:ℝ)<n := by
    have := forcing_log L.le dp size
    apply (log_lt_log_iff dp np).mp
    linarith
  have hy : 1<Y := by
    have pos : 0≤Y := sqrt_nonneg _
    by_contra! h
    have z := pow_le_pow_left₀ pos h 4
    have x : 1 < (n:ℝ)/d := (one_lt_div dp).mpr dy
    linarith
  let I := (range (n+1)).filter (fun r => r.Prime ∧ 5≤r ∧ d.Coprime r ∧ n.Coprime r)
  let A := I.filter (fun r : ℕ => (r:ℝ)≤Y)
  let B := I.filter (fun r : ℕ => ¬(r:ℝ)≤Y)
  let S := fun r : ℕ => s.filter (fun p => r^2 ∣ n-p)
  let E := s.filter (fun p => e^2 ∣ n-p ∧ ¬e ∣ n)
  let F := s.filter (fun p => ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ r^2 ∣ n-p)
  let V := s.filter (fun p => n-p=Q)
  let bad := s.filter (fun p => ¬Squarefree (n-p) ∨ n-p=Q)
  have covered : bad ⊆ (((V∪F)∪E)∪A.biUnion S)∪B.biUnion S := by
    intro p hp
    obtain ⟨mem,hbad⟩ := mem_filter.mp hp
    rcases hbad with ns | eq
    · rw [Nat.squarefree_iff_prime_squarefree] at ns
      push Not at ns
      obtain ⟨r,hr,hrr⟩ := ns
      have sq : r^2 ∣ n-p := by simpa [sq] using hrr
      by_cases fn : r ∣ n
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem,r,hr,fn,sq⟩))))
      by_cases eq : r=e
      · subst r
        exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem,sq,fn⟩)))
      obtain ⟨five,co⟩ := classify p mem r hr sq fn eq
      have le := Nat.le_of_dvd (Nat.sub_pos_of_lt (members p mem).1) ((dvd_pow_self r (by decide : 2≠0)).trans sq)
      have ri : r∈I := mem_filter.mpr ⟨mem_range.mpr (by omega),hr,five,co,(hr.coprime_iff_not_dvd.mpr fn).symm⟩
      have ss : p∈S r := mem_filter.mpr ⟨mem,sq⟩
      by_cases low : (r:ℝ)≤Y
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨ri,low⟩,ss⟩))
      · exact mem_union_right _ (mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨ri,low⟩,ss⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem,eq⟩))))
  have sm : (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) (A.biUnion S) < 0.534*M := by
    apply (mass_biUnion A S).trans_lt
    apply small_square_sum A mp (fun r => (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) (S r))
    · intro r hr
      have ri := (mem_filter.mp ((mem_filter.mp hr).1 : r∈I)).2
      exact ⟨ri.2.1,ri.1⟩
    · intro r hr
      obtain ⟨ri,low⟩ := mem_filter.mp hr
      have hh := (mem_filter.mp (ri : r∈I)).2
      have z := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) r) low 4
      rw [powY, le_div_iff₀ dp] at z
      have tiny : (d*r^2)^2 ≤ n*d := by
        exact_mod_cast (show ((d:ℝ)*(r:ℝ)^2)^2 ≤ (n:ℝ)*d by
          nlinarith only [mul_le_mul_of_nonneg_right z dp.le])
      apply small_square_class bt hn hd size hh.1 hh.2.2.1 cop hh.2.2.2 tiny
      intro p hp
      obtain ⟨mem,dv⟩ := mem_filter.mp hp
      have hh := members p mem
      exact ⟨hh.1,hh.2.1,hh.2.2.1,dv⟩
  have lg : (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) (B.biUnion S) ≤ 0.101*M := by
    apply (mass_biUnion B S).trans
    have le := large_square_sum (n:=n) hq hy B S (by
      intro r hr
      obtain ⟨ri,high⟩ := mem_filter.mp hr
      have hh := (mem_filter.mp (ri : r∈I)).2
      exact ⟨Nat.odd_iff.mpr (hh.1.eq_two_or_odd.resolve_left (by have := hh.2.1; omega)),
        lt_of_not_ge high, Nat.Coprime.of_dvd_left qdiv hh.2.2.1⟩) (by
      intro r _ p hp
      obtain ⟨mem,dv⟩ := mem_filter.mp hp
      exact ⟨(members p mem).1,(members p mem).2.2.2,dv⟩)
    apply le.trans
    have rat := large_square_scale (by exact_mod_cast hn : (8000000000:ℝ)≤n) dp size (sqrt_nonneg _) powY
    have divle : (n:ℝ)/Q ≤ M := div_le_div_of_nonneg_left np.le tp (by exact_mod_cast tq)
    calc
      _ ≤ ((n:ℝ)/Q)*0.101 := mul_le_mul_of_nonneg_left rat.le (by positivity)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right divle (by norm_num : (0:ℝ)≤0.101)]
  have fv : (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) F ≤ log n := by
    apply shared_prime_weight (by omega : 0<n)
    intro p hp
    obtain ⟨mem,ex⟩ := mem_filter.mp hp
    exact ⟨(members p mem).2.1,(members p mem).1,ex⟩
  have vv : (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) V ≤ log n := exceptional_value V (fun p hp =>
    ⟨(members p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩)
  have ex : 2*log n ≤ 0.000001*M := by
    dsimp [M]
    rw [← mul_div_assoc, le_div_iff₀ tp]
    have td : (d.totient:ℝ)≤d := by exact_mod_cast Nat.totient_le d
    have est := exceptional_scale (by exact_mod_cast hn : (8000000000:ℝ)≤n)
    nlinarith [mul_le_mul_of_nonneg_left (td.trans size) (by linarith : 0≤log (n:ℝ))]
  change (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) bad < _
  change (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) E ≤ 0.336*M at special
  change _ < 0.972*M
  linarith [mass_mono covered, mass_union V F, mass_union (V∪F) E,
    mass_union ((V∪F)∪E) (A.biUnion S), mass_union (((V∪F)∪E)∪A.biUnion S) (B.biUnion S)]

end A282318

namespace A282318
open Finset Real

private theorem least_unique {n p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (pn : ¬p ∣ n) (qn : ¬q ∣ n)
    (hp : ∀ r : ℕ, r.Prime → r<p → r ∣ n)
    (hq : ∀ r : ℕ, r.Prime → r<q → r ∣ n) : p=q := by
  rcases lt_trichotomy p q with h|h|h
  · exact (pn (hq p pp h)).elim
  · exact h
  · exact (qn (hp q qp h)).elim

theorem even_tail (bm : OMA.R_oeis_a282318_R1_H2_R1.H2) (bt : OMA.R_oeis_a282318_R1_H2_R1.H3) {n : ℕ} (hn : 8000000000≤n)
    (even : 2 ∣ n) : ∃ p m : ℕ, p.Prime ∧ Squarefree m ∧ ¬m.Prime ∧ n=p+m := by
  classical
  obtain ⟨q,hq,miss,least,lower⟩ := progression_lower bm hn even
  obtain ⟨u,hu,um,ul,us⟩ := exists_least_missing hn
  obtain rfl := least_unique hu hq um miss ul least
  have q3 : 3≤u := by
    have := hu.two_le
    by_contra! h
    have eq : u=2 := by omega
    exact um (eq ▸ even)
  let s := (range n).filter (fun p => p.Prime ∧ u ∣ n-p)
  have cop := (hu.coprime_iff_not_dvd.mpr um).symm
  have mems (p : ℕ) (h : p∈s) : p<n ∧ p.Prime ∧ p ≡ n [MOD u] ∧ u ∣ n-p := by
    obtain ⟨m,pr,dv⟩ := mem_filter.mp h
    have lt := mem_range.mp m
    exact ⟨lt,pr,(Nat.modEq_iff_dvd' lt.le).mpr dv,dv⟩
  have tot : (u.totient:ℝ)=(u:ℝ)-1 := by rw [Nat.totient_prime hu,Nat.cast_sub hu.one_le,Nat.cast_one]
  have sp : (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) (s.filter (fun p => u^2 ∣ n-p ∧ ¬u ∣ n)) ≤ 0.336*((n:ℝ)/u.totient) := by
    have le := forcing_square bm bt hn q3 hu cop us
    rw [tot,← mul_div_assoc]
    apply le_trans _ le
    apply subset_theta
    intro p hp
    obtain ⟨m,sq,_⟩ := mem_filter.mp hp
    have hh := mems p m
    exact ⟨hh.1,hh.2.1,(Nat.modEq_iff_dvd' hh.1.le).mpr sq⟩
  have bad := bad_weight bt hn hu.pos hu.pos (dvd_refl u) (Nat.totient_le u) us cop s mems (by
    intro p hp r hr sq rn ne
    have large : u<r := by
      by_contra! h
      exact rn (ul r hr (lt_of_le_of_ne h ne))
    have four : r≠4 := by intro eq; subst r; exact (by decide : ¬Nat.Prime 4) hr
    exact ⟨by omega,hu.coprime_iff_not_dvd.mpr (fun dv => ne ((Nat.prime_dvd_prime_iff_eq hu hr).mp dv).symm)⟩) sp
  have real_three : (3:ℝ)≤u := by exact_mod_cast q3
  have positive : 0 < (n:ℝ)/((u:ℝ)-1) :=
    div_pos (by exact_mod_cast (show 0<n by omega)) (by linarith)
  change 98/100*(n:ℝ)/((u:ℝ)-1) < (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) s at lower
  rw [tot] at bad
  have gap : (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) (s.filter (fun p => ¬Squarefree (n-p) ∨ n-p=u)) < (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) s := by
    linarith [show 98/100*(n:ℝ)/((u:ℝ)-1)=0.98*((n:ℝ)/((u:ℝ)-1)) by ring]
  obtain ⟨p,hp,good⟩ := positive_weight_witness gap
  have ok : Squarefree (n-p) ∧ n-p≠u := by simpa [mem_filter,hp] using good
  have hm := mems p hp
  exact ⟨p,n-p,hm.2.1,ok.1,fun pr => ok.2 ((Nat.prime_dvd_prime_iff_eq hu pr).mp hm.2.2.2).symm,by omega⟩

theorem odd_tail (bm : OMA.R_oeis_a282318_R1_H2_R1.H2) (bt : OMA.R_oeis_a282318_R1_H2_R1.H3) {n : ℕ} (hn : 8000000000≤n)
    (odd : ¬2 ∣ n) : ∃ p m : ℕ, p.Prime ∧ Squarefree m ∧ ¬m.Prime ∧ n=p+m := by
  classical
  let a := n-2
  have cop2 : Nat.Coprime a 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by dsimp [a]; omega)).symm
  have cop4 : Nat.Coprime a 4 := cop2.pow_right 2
  let s := (range (n+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD 4])
  have info (p : ℕ) (hp : p∈s) : p<n ∧ p.Prime ∧ p ≡ a [MOD 4] ∧ (n-p)%4=2 := by
    obtain ⟨ran,pr,eq⟩ := mem_filter.mp hp
    have le := mem_range.mp ran
    have md : p%4=(n-2)%4 := eq
    exact ⟨by omega,pr,eq,by omega⟩
  have mems (p : ℕ) (hp : p∈s) : p<n ∧ p.Prime ∧ p ≡ a [MOD 4] ∧ 2 ∣ n-p := by
    have hh := info p hp
    exact ⟨hh.1,hh.2.1,hh.2.2.1,by omega⟩
  have sp : (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) (s.filter (fun p => 3^2 ∣ n-p ∧ ¬3 ∣ n)) ≤ 0.336*((n:ℝ)/Nat.totient 4) := by
    rw [show (4:ℕ).totient=2 by decide]
    by_cases three : 3 ∣ n
    · simp [three]
      positivity
    have le := odd_nine_budget bm hn ((Nat.prime_three.coprime_iff_not_dvd.mpr three).symm.pow_right 2)
    apply le_trans _ le.le
    apply subset_theta
    intro p hp
    obtain ⟨m,sq,_⟩ := mem_filter.mp hp
    have hh := info p m
    exact ⟨hh.1,hh.2.1,(Nat.modEq_iff_dvd' hh.1.le).mpr sq⟩
  have L := log_lower_at_cutoff hn
  have bad := bad_weight (n:=n) (Q:=2) (d:=4) bt hn (by decide) (by decide) (by decide) (by decide)
    (by norm_num; linarith) cop4 s mems (by
      intro p hp r pr sq rn ne
      have hh := (info p hp).2.2.2
      have two : r≠2 := by intro eq; subst r; change 4 ∣ n-p at sq; omega
      have four : r≠4 := by intro eq; subst r; exact (by decide : ¬Nat.Prime 4) pr
      have five : 5≤r := by have := pr.two_le; omega
      exact ⟨five,(pr.coprime_iff_not_dvd.mpr (fun dv => by have := Nat.le_of_dvd (by decide : 0<4) dv; omega)).symm⟩) sp
  rw [show (4:ℕ).totient=2 by decide] at bad
  have lo := odd_AP_budget bm hn cop4
  change 0.999*((n:ℝ)/2)<(fun s : Finset ℕ => ∑ p ∈ s, Real.log p) s at lo
  norm_num1 at bad
  have gap : (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) (s.filter (fun p => ¬Squarefree (n-p) ∨ n-p=2)) < (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) s := by
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨p,hp,good⟩ := positive_weight_witness gap
  have ok : Squarefree (n-p) ∧ n-p≠2 := by simpa [mem_filter,hp] using good
  have hm := mems p hp
  exact ⟨p,n-p,hm.2.1,ok.1,fun pr => ok.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp hm.2.2.2).symm,by omega⟩

/- All sufficiently large cases from precisely the two published AP bounds. -/
theorem analytic_tail (bm : OMA.R_oeis_a282318_R1_H2_R1.H2) (bt : OMA.R_oeis_a282318_R1_H2_R1.H3) {n : ℕ} (hn : 8000000000≤n) :
    ∃ p m : ℕ, p.Prime ∧ Squarefree m ∧ ¬m.Prime ∧ n=p+m := by
  by_cases h : 2 ∣ n
  · exact even_tail bm bt hn h
  · exact odd_tail bm bt hn h

end A282318

namespace OMA.R_oeis_a282318_R1_H2_R1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a282318_R1.H2 := by
  intro small bm bt n hn _
  by_cases h : n<8000000000
  · exact small n hn h
  · exact A282318.analytic_tail bm bt (by omega)

end OMA.R_oeis_a282318_R1_H2_R1
