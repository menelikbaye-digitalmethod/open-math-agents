import OMAReductions.R_oeis_a342070_R1
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Finite prime-count comparisons

The certificate generator proposes a running tally for each block of indices.
Lean checks every update by evaluating `runTally` and uses `runTally_spec` to
identify the result with Mathlib's prime counts and the number of reversals.
-/

namespace AdjacentPrimeIntervals

open scoped Nat.Prime

abbrev Reversal (a k : ℕ) : Prop :=
  2 * π ((a + 1) * k) < π (a * k) + π ((a + 2) * k)

/-- Above `bound`, numbers below `(bound + 1)^2` are prime iff coprime to `bound!`. -/
def fastPrime (bound product n : ℕ) : Bool :=
  if n ≤ bound then decide (2 ≤ n ∧ n.minFac = n) else n.gcd product == 1

theorem fastPrime_spec {bound product n : ℕ} (hprod : product = bound.factorial)
    (hb : 1 ≤ bound) (hn : n < (bound + 1)^2) :
    fastPrime bound product n = true ↔ n.Prime := by
  by_cases h : n ≤ bound
  · simpa [fastPrime, h] using (Nat.prime_def_minFac (p := n)).symm
  · rw [fastPrime, if_neg h, beq_iff_eq, hprod]
    change n.Coprime bound.factorial ↔ n.Prime
    constructor
    · intro hcop
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
      intro d hd hds hdiv
      have hroot : n.sqrt < bound + 1 := Nat.sqrt_lt.mpr (by simpa [pow_two] using hn)
      have hg : d ∣ n.gcd bound.factorial :=
        Nat.dvd_gcd hdiv (Nat.dvd_factorial (by omega) (by omega))
      rw [show n.gcd bound.factorial = 1 from hcop] at hg
      have := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hg
      omega
    · intro hp
      exact hp.coprime_factorial_of_lt (by omega)

def blockCount (bound product start : ℕ) : ℕ → ℕ
  | 0 => 0
  | length + 1 => blockCount bound product start length +
      (if fastPrime bound product (start + length + 1) then 1 else 0)

theorem primeCounting_succ (n : ℕ) :
    π (n + 1) = π n + (if (n + 1).Prime then 1 else 0) :=
  Nat.count_succ Nat.Prime (n + 1)

theorem primeCounting_add {bound product start length : ℕ}
    (hprod : product = bound.factorial) (hb : 1 ≤ bound)
    (h : start + length < (bound + 1)^2) :
    π (start + length) = π start + blockCount bound product start length := by
  induction length with
  | zero => simp [blockCount]
  | succ l ih =>
    have hstep := fastPrime_spec hprod hb (show start + (l + 1) < (bound + 1)^2 from h)
    change π (start + l + 1) = π start + blockCount bound product start (l+1)
    rw [primeCounting_succ, ih (by omega)]
    simp only [blockCount, hstep, Nat.add_assoc]

/-- Three prime counts at one index, plus the number of reversals through that index. -/
structure Tally where
  lo : ℕ
  mid : ℕ
  hi : ℕ
  reversals : ℕ
  deriving DecidableEq

def exactTally (a k : ℕ) : Tally :=
  ⟨π (a * k), π ((a + 1) * k), π ((a + 2) * k), Nat.count (Reversal a) (k + 1)⟩

theorem exactTally_zero (a : ℕ) : exactTally a 0 = ⟨0, 0, 0, 0⟩ := by
  simp [exactTally, Nat.count_succ, Nat.count_zero]

def nextTally (a bound product k : ℕ) (s : Tally) : Tally :=
  let lo := s.lo + blockCount bound product (a*k) a
  let mid := s.mid + blockCount bound product ((a+1)*k) (a+1)
  let hi := s.hi + blockCount bound product ((a+2)*k) (a+2)
  ⟨lo, mid, hi, s.reversals + if 2 * mid < lo + hi then 1 else 0⟩

theorem nextTally_spec {a bound product k : ℕ}
    (hprod : product = bound.factorial) (hb : 1 ≤ bound)
    (h : (a+2)*(k+1) < (bound+1)^2) :
    nextTally a bound product k (exactTally a k) = exactTally a (k+1) := by
  have count (v : ℕ) (hv : v ≤ a+2) :
      π (v * (k + 1)) = π (v*k) + blockCount bound product (v*k) v := by
    have hm := Nat.mul_le_mul_right (k+1) hv
    rw [Nat.mul_add, Nat.mul_one] at hm ⊢
    exact primeCounting_add hprod hb (lt_of_le_of_lt hm h)
  simp only [nextTally, exactTally, ← count a (by omega : a ≤ a+2),
    ← count (a+1) (by omega : a+1 ≤ a+2), ← count (a+2) le_rfl,
    Nat.count_succ (Reversal a) (k+1)]

def runTally (a bound product : ℕ) : ℕ → ℕ → Tally → Tally
  | 0, _, tally => tally
  | length+1, k, tally =>
      runTally a bound product length (k+1) (nextTally a bound product k tally)

theorem runTally_spec {a bound product length k : ℕ}
    (hprod : product = bound.factorial) (hb : 1 ≤ bound)
    (h : (a+2)*(k+length) < (bound+1)^2) :
    runTally a bound product length k (exactTally a k) = exactTally a (k+length) := by
  induction length generalizing k with
  | zero => rfl
  | succ l ih =>
    have hk : k+1 ≤ k+(l+1) := by omega
    have hm := (Nat.mul_le_mul_left (a+2) hk).trans_lt h
    have ht : (a+2)*(k+1+l) < (bound+1)^2 := by
      rwa [show k+1+l = k+(l+1) by omega]
    simp only [runTally, nextTally_spec hprod hb hm, ih ht]
    congr 1
    omega

theorem verifyBlock {a bound product length k stop : ℕ} {input output : Tally}
    (hprod : product = bound.factorial) (hb : 1 ≤ bound)
    (hstop : k + length = stop) (h : (a+2)*stop < (bound+1)^2)
    (prev : exactTally a k = input)
    (step : runTally a bound product length k input = output) :
    exactTally a stop = output := by
  have h' : (a+2)*(k+length) < (bound+1)^2 := hstop.symm ▸ h
  rw [← prev, runTally_spec hprod hb h', hstop] at step
  exact step

theorem verifiedReversals {a last cutoff total : ℕ}
    (beforeLast : Nat.count (Reversal a) last = total - 1) (hpositive : 0 < total)
    (atLast : Nat.count (Reversal a) (last + 1) = total)
    (atCutoff : Nat.count (Reversal a) cutoff = total) :
    Reversal a last ∧ (∀ k, last < k → k < cutoff → ¬ Reversal a k) ∧
      Nat.count (Reversal a) cutoff = total := by
  have hex : Reversal a last := by
    apply (Nat.count_succ_eq_succ_count_iff (p := Reversal a) (n := last)).mp
    omega
  refine ⟨hex, ?_, atCutoff⟩
  intro k hkl hkc hr
  have hleft := Nat.count_monotone (Reversal a) (show last+1 ≤ k by omega)
  have hright := Nat.count_monotone (Reversal a) (show k+1 ≤ cutoff by omega)
  have hstep := (Nat.count_succ_eq_succ_count_iff (p := Reversal a) (n := k)).mpr hr
  omega

theorem verifyCutoff {a before last stop cutoff total : ℕ} {pre atLast atStop : Tally}
    (hLast : before + 1 = last) (hCutoff : stop + 1 = cutoff)
    (hPre : exactTally a before = pre) (hLastTally : exactTally a last = atLast)
    (hStop : exactTally a stop = atStop)
    (hCounts : pre.reversals = total - 1 ∧ 0 < total ∧
      atLast.reversals = total ∧ atStop.reversals = total) :
    Reversal a last ∧ (∀ k, last < k → k < cutoff → ¬ Reversal a k) ∧
      Nat.count (Reversal a) cutoff = total := by
  have hBefore := congrArg Tally.reversals hPre
  have hReached := congrArg Tally.reversals hLastTally
  have hEnd := congrArg Tally.reversals hStop
  dsimp only [exactTally] at hBefore hReached hEnd
  rw [hLast] at hBefore
  rw [hCutoff] at hEnd
  rw [hCounts.1] at hBefore
  rw [hCounts.2.2.1] at hReached
  rw [hCounts.2.2.2] at hEnd
  exact verifiedReversals hBefore hCounts.2.1 hReached hEnd

end AdjacentPrimeIntervals

namespace AdjacentPrimeIntervals.A342070


private def product : ℕ := 0x26c0b990cfb4d9c7179ea44ef948c9d552a7c24118c0490aea3a8bde9a103c1cabe545ad47fde2ba90091aa78cfe4a3027b7e3097adf364ecc3b6cd5c7a14c4e05e6903ec0b484cd6c1a6d4253f7f0ee118ece60ca8a1310f3d83c6f4c7b9d4b338496857f8fb173c4c4ef9f88f6e7512d4aeb3dc8fe392d661099b9541610b604026aec8d449624770f40d9362eb6976ad8e1395a1b40a7b3da66e83eb312f0fd942146635c5f432ac69b1fecd044849a608e5adc0a490dac7206f46f8478204b4b67d742be426d7b9d3031222636ee5a84cb99112484855d5c9834ed8b75585392606bdebe538f565b75ed6db8970eea716dfc64c26a6bd552dad60723b6460e16ea643431f40b3167114a1f45cad4168a44958a1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem product_eq : product = (364 : ℕ).factorial := by decide +kernel

private theorem tally_0 : exactTally 1 0 = ⟨0, 0, 0, 0⟩ := exactTally_zero 1

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_1024 : exactTally 1 1024 = ⟨172, 309, 439, 31⟩ :=
  verifyBlock (a := 1) (k := 0) (stop := 1024) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_0 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_1322 : exactTally 1 1322 = ⟨216, 382, 548, 31⟩ :=
  verifyBlock (a := 1) (k := 1024) (stop := 1322) (length := 298)
    product_eq (by decide) (by decide) (by decide)
    tally_1024 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_1323 : exactTally 1 1323 = ⟨216, 382, 549, 32⟩ :=
  verifyBlock (a := 1) (k := 1322) (stop := 1323) (length := 1)
    product_eq (by decide) (by decide) (by decide)
    tally_1322 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_2560 : exactTally 1 2560 = ⟨375, 685, 973, 32⟩ :=
  verifyBlock (a := 1) (k := 1323) (stop := 2560) (length := 1237)
    product_eq (by decide) (by decide) (by decide)
    tally_1323 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_3584 : exactTally 1 3584 = ⟨502, 916, 1310, 32⟩ :=
  verifyBlock (a := 1) (k := 2560) (stop := 3584) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_2560 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_4608 : exactTally 1 4608 = ⟨623, 1142, 1633, 32⟩ :=
  verifyBlock (a := 1) (k := 3584) (stop := 4608) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_3584 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_5632 : exactTally 1 5632 = ⟨739, 1362, 1948, 32⟩ :=
  verifyBlock (a := 1) (k := 4608) (stop := 5632) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_4608 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_6656 : exactTally 1 6656 = ⟨857, 1580, 2257, 32⟩ :=
  verifyBlock (a := 1) (k := 5632) (stop := 6656) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_5632 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_7680 : exactTally 1 7680 = ⟨973, 1794, 2571, 32⟩ :=
  verifyBlock (a := 1) (k := 6656) (stop := 7680) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_6656 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_8704 : exactTally 1 8704 = ⟨1084, 2002, 2870, 32⟩ :=
  verifyBlock (a := 1) (k := 7680) (stop := 8704) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_7680 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_9728 : exactTally 1 9728 = ⟨1199, 2205, 3172, 32⟩ :=
  verifyBlock (a := 1) (k := 8704) (stop := 9728) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_8704 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_10752 : exactTally 1 10752 = ⟨1310, 2413, 3459, 32⟩ :=
  verifyBlock (a := 1) (k := 9728) (stop := 10752) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_9728 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_11776 : exactTally 1 11776 = ⟨1409, 2618, 3764, 32⟩ :=
  verifyBlock (a := 1) (k := 10752) (stop := 11776) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_10752 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_12800 : exactTally 1 12800 = ⟨1526, 2818, 4052, 32⟩ :=
  verifyBlock (a := 1) (k := 11776) (stop := 12800) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_11776 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_13824 : exactTally 1 13824 = ⟨1633, 3016, 4337, 32⟩ :=
  verifyBlock (a := 1) (k := 12800) (stop := 13824) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_12800 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_14848 : exactTally 1 14848 = ⟨1739, 3221, 4631, 32⟩ :=
  verifyBlock (a := 1) (k := 13824) (stop := 14848) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_13824 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_15872 : exactTally 1 15872 = ⟨1848, 3414, 4908, 32⟩ :=
  verifyBlock (a := 1) (k := 14848) (stop := 15872) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_14848 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_16896 : exactTally 1 16896 = ⟨1948, 3619, 5196, 32⟩ :=
  verifyBlock (a := 1) (k := 15872) (stop := 16896) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_15872 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_17920 : exactTally 1 17920 = ⟨2053, 3808, 5477, 32⟩ :=
  verifyBlock (a := 1) (k := 16896) (stop := 17920) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_16896 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_18944 : exactTally 1 18944 = ⟨2154, 4006, 5763, 32⟩ :=
  verifyBlock (a := 1) (k := 17920) (stop := 18944) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_17920 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_19968 : exactTally 1 19968 = ⟨2257, 4197, 6050, 32⟩ :=
  verifyBlock (a := 1) (k := 18944) (stop := 19968) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_18944 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_20992 : exactTally 1 20992 = ⟨2360, 4391, 6316, 32⟩ :=
  verifyBlock (a := 1) (k := 19968) (stop := 20992) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_19968 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_22016 : exactTally 1 22016 = ⟨2466, 4583, 6595, 32⟩ :=
  verifyBlock (a := 1) (k := 20992) (stop := 22016) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_20992 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_23040 : exactTally 1 23040 = ⟨2571, 4767, 6864, 32⟩ :=
  verifyBlock (a := 1) (k := 22016) (stop := 23040) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_22016 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_24064 : exactTally 1 24064 = ⟨2676, 4956, 7145, 32⟩ :=
  verifyBlock (a := 1) (k := 23040) (stop := 24064) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_23040 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_25088 : exactTally 1 25088 = ⟨2769, 5152, 7416, 32⟩ :=
  verifyBlock (a := 1) (k := 24064) (stop := 25088) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_24064 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_26112 : exactTally 1 26112 = ⟨2870, 5339, 7691, 32⟩ :=
  verifyBlock (a := 1) (k := 25088) (stop := 26112) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_25088 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_27136 : exactTally 1 27136 = ⟨2975, 5520, 7965, 32⟩ :=
  verifyBlock (a := 1) (k := 26112) (stop := 27136) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_26112 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_28160 : exactTally 1 28160 = ⟨3070, 5711, 8235, 32⟩ :=
  verifyBlock (a := 1) (k := 27136) (stop := 28160) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_27136 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_29184 : exactTally 1 29184 = ⟨3172, 5908, 8499, 32⟩ :=
  verifyBlock (a := 1) (k := 28160) (stop := 29184) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_28160 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_30208 : exactTally 1 30208 = ⟨3267, 6094, 8771, 32⟩ :=
  verifyBlock (a := 1) (k := 29184) (stop := 30208) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_29184 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_31232 : exactTally 1 31232 = ⟨3365, 6270, 9043, 32⟩ :=
  verifyBlock (a := 1) (k := 30208) (stop := 31232) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_30208 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_32256 : exactTally 1 32256 = ⟨3459, 6453, 9315, 32⟩ :=
  verifyBlock (a := 1) (k := 31232) (stop := 32256) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_31232 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_33280 : exactTally 1 33280 = ⟨3562, 6636, 9580, 32⟩ :=
  verifyBlock (a := 1) (k := 32256) (stop := 33280) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_32256 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_34304 : exactTally 1 34304 = ⟨3666, 6820, 9847, 32⟩ :=
  verifyBlock (a := 1) (k := 33280) (stop := 34304) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_33280 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_35328 : exactTally 1 35328 = ⟨3764, 6999, 10105, 32⟩ :=
  verifyBlock (a := 1) (k := 34304) (stop := 35328) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_34304 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_36352 : exactTally 1 36352 = ⟨3857, 7190, 10369, 32⟩ :=
  verifyBlock (a := 1) (k := 35328) (stop := 36352) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_35328 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_37376 : exactTally 1 37376 = ⟨3958, 7371, 10630, 32⟩ :=
  verifyBlock (a := 1) (k := 36352) (stop := 37376) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_36352 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_38400 : exactTally 1 38400 = ⟨4052, 7550, 10888, 32⟩ :=
  verifyBlock (a := 1) (k := 37376) (stop := 38400) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_37376 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_39424 : exactTally 1 39424 = ⟨4150, 7733, 11156, 32⟩ :=
  verifyBlock (a := 1) (k := 38400) (stop := 39424) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_38400 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_40448 : exactTally 1 40448 = ⟨4240, 7915, 11419, 32⟩ :=
  verifyBlock (a := 1) (k := 39424) (stop := 40448) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_39424 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_41472 : exactTally 1 41472 = ⟨4337, 8103, 11684, 32⟩ :=
  verifyBlock (a := 1) (k := 40448) (stop := 41472) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_40448 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_42496 : exactTally 1 42496 = ⟨4446, 8277, 11939, 32⟩ :=
  verifyBlock (a := 1) (k := 41472) (stop := 42496) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_41472 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_43520 : exactTally 1 43520 = ⟨4535, 8453, 12211, 32⟩ :=
  verifyBlock (a := 1) (k := 42496) (stop := 43520) (length := 1024)
    product_eq (by decide) (by decide) (by decide)
    tally_42496 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_44032 : exactTally 1 44032 = ⟨4583, 8548, 12333, 32⟩ :=
  verifyBlock (a := 1) (k := 43520) (stop := 44032) (length := 512)
    product_eq (by decide) (by decide) (by decide)
    tally_43520 (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tally_44391 : exactTally 1 44391 = ⟨4618, 8596, 12429, 32⟩ :=
  verifyBlock (a := 1) (k := 44032) (stop := 44391) (length := 359)
    product_eq (by decide) (by decide) (by decide)
    tally_44032 (by decide +kernel)

theorem finite :
    Reversal 1 1323 ∧
    (∀ k, 1323 < k → k < 44392 → ¬ Reversal 1 k) ∧
    Nat.count (Reversal 1) 44392 = 32 :=
  verifyCutoff (a := 1) (before := 1322) (last := 1323)
    (stop := 44391) (cutoff := 44392) (total := 32)
    (by decide) (by decide) tally_1322 tally_1323 tally_44391 (by decide)

end AdjacentPrimeIntervals.A342070

open scoped Nat.Prime

private theorem reversal_iff (k : ℕ) :
    AdjacentPrimeIntervals.Reversal 1 k ↔ 2 * π (2 * k) < π k + π (3 * k) := by
  change (2 * π (2 * k) < π (1 * k) + π (3 * k)) ↔ _
  rw [one_mul]

/-- The finite comparison needed by A342070. -/
theorem OMA.solution : OMA.R_oeis_a342070_R1.H3 := by
  have finite := AdjacentPrimeIntervals.A342070.finite
  exact ⟨(reversal_iff 1323).mp finite.1, fun k hk hcut hrev =>
    finite.2.1 k hk hcut ((reversal_iff k).mpr hrev)⟩
