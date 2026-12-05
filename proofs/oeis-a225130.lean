import OMAStatements.S_oeis_a225130
/-! A full proof of the registered reciprocal coefficient limit for the primes congruent to 5 modulo 6. The arithmetic estimate uses finite real character sums and the ordinary Chebyshev bound. The analytic estimate certifies a finite multiplier, divides out the negative real zero and controls the inverse by absolute sums of coefficients. -/
/-!
Clark Kimberling proposed the limits in 2013. Robert Leshner already excluded
the quoted decimals for the reduced integer numerators (#55273). This file
proves the registered limit for the rational inverse coefficients.
Flajolet's Backhouse calculation and Sarvesh Kapre's inverse-nonprime and
Thue–Morse proofs (#75158, #48306) are related dominant-root calculations.
The explicit prime estimates of Bennett, Martin, O'Bryant and Rechnitzer
already imply the needed arithmetic bound. Here it is derived inside Lean.
The factorial bounds also appear in Steven Enamakel and Medulla's Erdős 238
proof (#2570). The original statements and their authors are in the registration.
-/

namespace PrimeReciprocal.Transfer
open PowerSeries Filter
noncomputable section

def H1 : Prop :=
  let P : PowerSeries ℚ := PowerSeries.mk fun n => (OMA.S_oeis_a225130.q n : ℚ)
  ∃ L : ℝ, -1.24067 < L ∧ L ≤ -1.24066 ∧ ∃ D : PowerSeries ℝ,
    (1 - X) * D = rescale L⁻¹ (PowerSeries.map (Rat.castHom ℝ) P) ∧
    Summable (fun n => ‖coeff n D‖)

def H2 : Prop :=
  let P : PowerSeries ℚ := PowerSeries.mk fun n => (OMA.S_oeis_a225130.q n : ℚ)
  ∀ L : ℝ, -1.24067 < L → L ≤ -1.24066 → ∀ D : PowerSeries ℝ,
    (1 - X) * D = rescale L⁻¹ (PowerSeries.map (Rat.castHom ℝ) P) →
    Summable (fun n => ‖coeff n D‖) →
    ∃ U : PowerSeries ℝ, D * U = 1 ∧ Summable (fun n => ‖coeff n U‖)

theorem coefficient_transfer (P : PowerSeries ℚ) (L : ℝ) (hL : L ≠ 0)
    (D U : PowerSeries ℝ)
    (factor : (1 - X) * D = rescale L⁻¹ (PowerSeries.map (Rat.castHom ℝ) P))
    (unit_eq : D * U = 1) (hD : Summable (fun n => ‖coeff n D‖))
    (hU : Summable (fun n => ‖coeff n U‖)) :
    Tendsto (fun n : ℕ => ((coeff (n+1) P⁻¹ / coeff n P⁻¹ : ℚ) : ℝ)) atTop (nhds L) := by
  let T := (rescale L⁻¹).comp (PowerSeries.map (Rat.castHom ℝ))
  let B := T P⁻¹
  have dc : constantCoeff D ≠ 0 := by
    have h := congrArg (constantCoeff (R:=ℝ)) unit_eq
    simp only [map_mul, map_one] at h
    intro e
    simp [e] at h
  have pc : constantCoeff P ≠ 0 := by
    have h := congrArg (coeff 0) factor
    simp only [sub_mul, one_mul, map_sub, coeff_zero_X_mul, sub_zero,
      coeff_rescale, pow_zero, one_mul, coeff_map, coeff_zero_eq_constantCoeff] at h
    intro e
    exact dc (by simpa [e] using h)
  have inverse : T P * B = 1 := by
    change T P * T P⁻¹ = 1
    rw [← map_mul, PowerSeries.mul_inv_cancel P pc, map_one]
  have diff : U = (1-X)*B := calc
    U = U * (T P * B) := by rw [inverse, mul_one]
    _ = (D*U) * ((1-X)*B) := by change U * (rescale L⁻¹ (PowerSeries.map (Rat.castHom ℝ) P) * B) = _; rw [← factor]; ring
    _ = (1-X)*B := by rw [unit_eq,one_mul]
  have partial_sums (n : ℕ) : coeff n B = ∑ j ∈ Finset.range (n+1), coeff j U := by
    induction n with
    | zero => simp [diff,sub_mul]
    | succ n ih =>
      rw [Finset.sum_range_succ,← ih]
      have h := congrArg (coeff (n+1)) diff
      simp only [sub_mul, one_mul, map_sub, coeff_succ_X_mul] at h
      linarith
  let S := ∑' n, coeff n U
  have product : (∑' n, coeff n D) * S = 1 := by
    rw [show S = ∑' n, coeff n U from rfl,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hD hU]
    simp_rw [← coeff_mul,unit_eq,coeff_one]
    simp
  have hS : S ≠ 0 := by intro e; simp [e] at product
  have conv : Tendsto (fun n => coeff n B) atTop (nhds S) := by
    simpa only [partial_sums, Function.comp_def] using
      (hU.of_norm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  have ratios := ((conv.comp (tendsto_add_atTop_nat 1)).div conv hS).const_mul L
  have scaled (n : ℕ) : coeff n B = L⁻¹ ^ n * ((coeff n P⁻¹ : ℚ) : ℝ) := by
    simp [B,T,coeff_map]
  simp only [Function.comp_def,div_self hS,mul_one] at ratios
  convert ratios using 1
  funext n
  simp only [Pi.div_apply,Rat.cast_div,scaled,pow_succ]
  by_cases e : coeff n P⁻¹ = 0
  · simp [e]
  · have ne : ((coeff n P⁻¹ : ℚ) : ℝ) ≠ 0 := by exact_mod_cast e
    field_simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225130.main := by
  intro h1 h2
  obtain ⟨L,lo,hi,D,hD,sd⟩ := h1
  obtain ⟨U,unit_eq,su⟩ := h2 L lo hi D hD sd
  refine ⟨L,lo,hi,coefficient_transfer _ L (by linarith) D U hD unit_eq sd su⟩

end
end PrimeReciprocal.Transfer
/-! Enumerating the zero-based prime prefix -/

namespace PrimeReciprocal
theorem enumeration_prefix (p : ℕ → Prop) [DecidablePred p] (N : ℕ) :
    (List.range (Nat.count p N)).map (Nat.nth p) = (List.range N).filter (fun n => decide (p n)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ,List.range_succ (n:=n), List.filter_append]
    by_cases h : p n
    · simp [h,List.range_succ,ih,Nat.nth_count h]
    · simp [h,ih]

def primeTest (q n : ℕ) : Bool := decide (n%q=q-1) && decide n.Prime

theorem prefix_get (q N : ℕ) (seq : ℕ → ℕ) (seq_eq : seq = Nat.nth (fun n => n.Prime ∧ n%q=q-1))
    (xs : List ℕ) (data_eq : (List.range N).filter (primeTest q) = xs)
    {i : ℕ} (hi : i < xs.length) : seq i = xs[i] := by
  let p := fun n : ℕ => n.Prime ∧ n%q=q-1
  have alg : (fun n => decide (p n)) = primeTest q := by
    funext n
    simp [primeTest,p,Bool.and_comm]
  have e := enumeration_prefix p N
  rw [alg,data_eq] at e
  obtain h : i < (List.range (Nat.count p N)).length := by simpa [←e] using hi
  have v := List.getElem_of_eq e (i:=i) (by simpa using h)
  simpa [seq_eq,p] using v
end PrimeReciprocal
/-! Correctness of finite trial division -/
namespace PrimeReciprocal

def trial (n : ℕ) : Bool := decide (1<n) && (List.range 99).all
  (fun i => decide (n=i+2) || decide (n%(i+2)≠0))

theorem trial_iff {n : ℕ} (hn : n < 10000) : trial n = true ↔ n.Prime := by
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.or_eq_true]
  constructor
  · rintro ⟨h,hall⟩
    by_contra hnot
    have sq := Nat.minFac_sq_le_self (by omega : 0<n) hnot
    have hmin := Nat.minFac_prime (by omega : n≠1)
    have low := hmin.two_le
    have hi : n.minFac < 101 := by nlinarith [sq_nonneg ((n.minFac : ℤ)-100)]
    have s := hall (n.minFac-2) (by omega)
    rw [show n.minFac-2+2=n.minFac by omega] at s
    rcases s with e|bad
    · exact hnot (e ▸ hmin)
    · exact bad (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro h
    refine ⟨h.one_lt,?_⟩
    intro i _
    by_contra! bad
    rcases (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero bad.2) with e|e <;> omega

def sieve (q n : ℕ) : Bool := decide (n%q=q-1) && trial n
theorem filter_sieve (q N : ℕ) (hN : N ≤ 10000) :
    (List.range N).filter (primeTest q) = (List.range N).filter (sieve q) := by
  apply List.filter_congr
  intro n hn
  have h : n<10000 := (List.mem_range.mp hn).trans_le hN
  have eqb : trial n = decide n.Prime := Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using trial_iff h)
  simp only [sieve,primeTest,eqb]
end PrimeReciprocal
/-! Exact finite prime table and its match with Nat.nth -/

namespace PrimeReciprocal

namespace Mod6

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_150 : List ℕ := [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_150_eq : (List.range' 0 150).filter (sieve 6) = p0_150 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p150_300 : List ℕ := [167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p150_300_eq : (List.range' 150 150).filter (sieve 6) = p150_300 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_300 := p0_150 ++ p150_300

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_300_eq : (List.range' 0 300).filter (sieve 6) = p0_300 := by
  have join := List.range'_append_1 (s:=0) (m:=150) (n:=150)
  change (List.range' 0 (150+150)).filter _ = _
  rw [← join,List.filter_append,p0_150_eq,p150_300_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p300_450 : List ℕ := [311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p300_450_eq : (List.range' 300 150).filter (sieve 6) = p300_450 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p450_601 : List ℕ := [461, 467, 479, 491, 503, 509, 521, 557, 563, 569, 587, 593, 599]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p450_601_eq : (List.range' 450 151).filter (sieve 6) = p450_601 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p300_601 := p300_450 ++ p450_601

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p300_601_eq : (List.range' 300 301).filter (sieve 6) = p300_601 := by
  have join := List.range'_append_1 (s:=300) (m:=150) (n:=151)
  change (List.range' 300 (150+151)).filter _ = _
  rw [← join,List.filter_append,p300_450_eq,p450_601_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_601 := p0_300 ++ p300_601

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_601_eq : (List.range' 0 601).filter (sieve 6) = p0_601 := by
  have join := List.range'_append_1 (s:=0) (m:=300) (n:=301)
  change (List.range' 0 (300+301)).filter _ = _
  rw [← join,List.filter_append,p0_300_eq,p300_601_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p601_751 : List ℕ := [617, 641, 647, 653, 659, 677, 683, 701, 719, 743]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p601_751_eq : (List.range' 601 150).filter (sieve 6) = p601_751 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p751_902 : List ℕ := [761, 773, 797, 809, 821, 827, 839, 857, 863, 881, 887]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p751_902_eq : (List.range' 751 151).filter (sieve 6) = p751_902 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p601_902 := p601_751 ++ p751_902

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p601_902_eq : (List.range' 601 301).filter (sieve 6) = p601_902 := by
  have join := List.range'_append_1 (s:=601) (m:=150) (n:=151)
  change (List.range' 601 (150+151)).filter _ = _
  rw [← join,List.filter_append,p601_751_eq,p751_902_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p902_1052 : List ℕ := [911, 929, 941, 947, 953, 971, 977, 983, 1013, 1019, 1031, 1049]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p902_1052_eq : (List.range' 902 150).filter (sieve 6) = p902_1052 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1052_1203 : List ℕ := [1061, 1091, 1097, 1103, 1109, 1151, 1163, 1181, 1187, 1193]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1052_1203_eq : (List.range' 1052 151).filter (sieve 6) = p1052_1203 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p902_1203 := p902_1052 ++ p1052_1203

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p902_1203_eq : (List.range' 902 301).filter (sieve 6) = p902_1203 := by
  have join := List.range'_append_1 (s:=902) (m:=150) (n:=151)
  change (List.range' 902 (150+151)).filter _ = _
  rw [← join,List.filter_append,p902_1052_eq,p1052_1203_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p601_1203 := p601_902 ++ p902_1203

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p601_1203_eq : (List.range' 601 602).filter (sieve 6) = p601_1203 := by
  have join := List.range'_append_1 (s:=601) (m:=301) (n:=301)
  change (List.range' 601 (301+301)).filter _ = _
  rw [← join,List.filter_append,p601_902_eq,p902_1203_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_1203 := p0_601 ++ p601_1203

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_1203_eq : (List.range' 0 1203).filter (sieve 6) = p0_1203 := by
  have join := List.range'_append_1 (s:=0) (m:=601) (n:=602)
  change (List.range' 0 (601+602)).filter _ = _
  rw [← join,List.filter_append,p0_601_eq,p601_1203_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1203_1353 : List ℕ := [1217, 1223, 1229, 1259, 1277, 1283, 1289, 1301, 1307, 1319]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1203_1353_eq : (List.range' 1203 150).filter (sieve 6) = p1203_1353 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1353_1504 : List ℕ := [1361, 1367, 1373, 1409, 1427, 1433, 1439, 1451, 1481, 1487, 1493, 1499]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1353_1504_eq : (List.range' 1353 151).filter (sieve 6) = p1353_1504 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1203_1504 := p1203_1353 ++ p1353_1504

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1203_1504_eq : (List.range' 1203 301).filter (sieve 6) = p1203_1504 := by
  have join := List.range'_append_1 (s:=1203) (m:=150) (n:=151)
  change (List.range' 1203 (150+151)).filter _ = _
  rw [← join,List.filter_append,p1203_1353_eq,p1353_1504_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1504_1654 : List ℕ := [1511, 1523, 1553, 1559, 1571, 1583, 1601, 1607, 1613, 1619, 1637]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1504_1654_eq : (List.range' 1504 150).filter (sieve 6) = p1504_1654 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1654_1805 : List ℕ := [1667, 1697, 1709, 1721, 1733, 1787]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1654_1805_eq : (List.range' 1654 151).filter (sieve 6) = p1654_1805 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1504_1805 := p1504_1654 ++ p1654_1805

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1504_1805_eq : (List.range' 1504 301).filter (sieve 6) = p1504_1805 := by
  have join := List.range'_append_1 (s:=1504) (m:=150) (n:=151)
  change (List.range' 1504 (150+151)).filter _ = _
  rw [← join,List.filter_append,p1504_1654_eq,p1654_1805_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1203_1805 := p1203_1504 ++ p1504_1805

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1203_1805_eq : (List.range' 1203 602).filter (sieve 6) = p1203_1805 := by
  have join := List.range'_append_1 (s:=1203) (m:=301) (n:=301)
  change (List.range' 1203 (301+301)).filter _ = _
  rw [← join,List.filter_append,p1203_1504_eq,p1504_1805_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1805_1955 : List ℕ := [1811, 1823, 1847, 1871, 1877, 1889, 1901, 1907, 1913, 1931, 1949]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1805_1955_eq : (List.range' 1805 150).filter (sieve 6) = p1805_1955 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1955_2106 : List ℕ := [1973, 1979, 1997, 2003, 2027, 2039, 2063, 2069, 2081, 2087, 2099]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1955_2106_eq : (List.range' 1955 151).filter (sieve 6) = p1955_2106 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1805_2106 := p1805_1955 ++ p1955_2106

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1805_2106_eq : (List.range' 1805 301).filter (sieve 6) = p1805_2106 := by
  have join := List.range'_append_1 (s:=1805) (m:=150) (n:=151)
  change (List.range' 1805 (150+151)).filter _ = _
  rw [← join,List.filter_append,p1805_1955_eq,p1955_2106_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2106_2256 : List ℕ := [2111, 2129, 2141, 2153, 2207, 2213, 2237, 2243]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2106_2256_eq : (List.range' 2106 150).filter (sieve 6) = p2106_2256 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2256_2407 : List ℕ := [2267, 2273, 2297, 2309, 2333, 2339, 2351, 2357, 2381, 2393, 2399]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2256_2407_eq : (List.range' 2256 151).filter (sieve 6) = p2256_2407 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2106_2407 := p2106_2256 ++ p2256_2407

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2106_2407_eq : (List.range' 2106 301).filter (sieve 6) = p2106_2407 := by
  have join := List.range'_append_1 (s:=2106) (m:=150) (n:=151)
  change (List.range' 2106 (150+151)).filter _ = _
  rw [← join,List.filter_append,p2106_2256_eq,p2256_2407_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1805_2407 := p1805_2106 ++ p2106_2407

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1805_2407_eq : (List.range' 1805 602).filter (sieve 6) = p1805_2407 := by
  have join := List.range'_append_1 (s:=1805) (m:=301) (n:=301)
  change (List.range' 1805 (301+301)).filter _ = _
  rw [← join,List.filter_append,p1805_2106_eq,p2106_2407_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1203_2407 := p1203_1805 ++ p1805_2407

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1203_2407_eq : (List.range' 1203 1204).filter (sieve 6) = p1203_2407 := by
  have join := List.range'_append_1 (s:=1203) (m:=602) (n:=602)
  change (List.range' 1203 (602+602)).filter _ = _
  rw [← join,List.filter_append,p1203_1805_eq,p1805_2407_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_2407 := p0_1203 ++ p1203_2407

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_2407_eq : (List.range' 0 2407).filter (sieve 6) = p0_2407 := by
  have join := List.range'_append_1 (s:=0) (m:=1203) (n:=1204)
  change (List.range' 0 (1203+1204)).filter _ = _
  rw [← join,List.filter_append,p0_1203_eq,p1203_2407_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2407_2557 : List ℕ := [2411, 2417, 2423, 2441, 2447, 2459, 2477, 2531, 2543, 2549]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2407_2557_eq : (List.range' 2407 150).filter (sieve 6) = p2407_2557 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2557_2708 : List ℕ := [2579, 2591, 2609, 2621, 2633, 2657, 2663, 2687, 2693, 2699]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2557_2708_eq : (List.range' 2557 151).filter (sieve 6) = p2557_2708 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2407_2708 := p2407_2557 ++ p2557_2708

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2407_2708_eq : (List.range' 2407 301).filter (sieve 6) = p2407_2708 := by
  have join := List.range'_append_1 (s:=2407) (m:=150) (n:=151)
  change (List.range' 2407 (150+151)).filter _ = _
  rw [← join,List.filter_append,p2407_2557_eq,p2557_2708_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2708_2858 : List ℕ := [2711, 2729, 2741, 2753, 2777, 2789, 2801, 2819, 2837, 2843]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2708_2858_eq : (List.range' 2708 150).filter (sieve 6) = p2708_2858 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2858_3009 : List ℕ := [2861, 2879, 2897, 2903, 2909, 2927, 2939, 2957, 2963, 2969, 2999]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2858_3009_eq : (List.range' 2858 151).filter (sieve 6) = p2858_3009 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2708_3009 := p2708_2858 ++ p2858_3009

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2708_3009_eq : (List.range' 2708 301).filter (sieve 6) = p2708_3009 := by
  have join := List.range'_append_1 (s:=2708) (m:=150) (n:=151)
  change (List.range' 2708 (150+151)).filter _ = _
  rw [← join,List.filter_append,p2708_2858_eq,p2858_3009_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2407_3009 := p2407_2708 ++ p2708_3009

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2407_3009_eq : (List.range' 2407 602).filter (sieve 6) = p2407_3009 := by
  have join := List.range'_append_1 (s:=2407) (m:=301) (n:=301)
  change (List.range' 2407 (301+301)).filter _ = _
  rw [← join,List.filter_append,p2407_2708_eq,p2708_3009_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3009_3159 : List ℕ := [3011, 3023, 3041, 3083, 3089, 3119, 3137]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3009_3159_eq : (List.range' 3009 150).filter (sieve 6) = p3009_3159 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3159_3310 : List ℕ := [3167, 3191, 3203, 3209, 3221, 3251, 3257, 3299]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3159_3310_eq : (List.range' 3159 151).filter (sieve 6) = p3159_3310 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3009_3310 := p3009_3159 ++ p3159_3310

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3009_3310_eq : (List.range' 3009 301).filter (sieve 6) = p3009_3310 := by
  have join := List.range'_append_1 (s:=3009) (m:=150) (n:=151)
  change (List.range' 3009 (150+151)).filter _ = _
  rw [← join,List.filter_append,p3009_3159_eq,p3159_3310_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3310_3460 : List ℕ := [3323, 3329, 3347, 3359, 3371, 3389, 3407, 3413, 3449]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3310_3460_eq : (List.range' 3310 150).filter (sieve 6) = p3310_3460 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3460_3611 : List ℕ := [3461, 3467, 3491, 3527, 3533, 3539, 3557, 3581, 3593]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3460_3611_eq : (List.range' 3460 151).filter (sieve 6) = p3460_3611 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3310_3611 := p3310_3460 ++ p3460_3611

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3310_3611_eq : (List.range' 3310 301).filter (sieve 6) = p3310_3611 := by
  have join := List.range'_append_1 (s:=3310) (m:=150) (n:=151)
  change (List.range' 3310 (150+151)).filter _ = _
  rw [← join,List.filter_append,p3310_3460_eq,p3460_3611_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3009_3611 := p3009_3310 ++ p3310_3611

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3009_3611_eq : (List.range' 3009 602).filter (sieve 6) = p3009_3611 := by
  have join := List.range'_append_1 (s:=3009) (m:=301) (n:=301)
  change (List.range' 3009 (301+301)).filter _ = _
  rw [← join,List.filter_append,p3009_3310_eq,p3310_3611_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2407_3611 := p2407_3009 ++ p3009_3611

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2407_3611_eq : (List.range' 2407 1204).filter (sieve 6) = p2407_3611 := by
  have join := List.range'_append_1 (s:=2407) (m:=602) (n:=602)
  change (List.range' 2407 (602+602)).filter _ = _
  rw [← join,List.filter_append,p2407_3009_eq,p3009_3611_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3611_3761 : List ℕ := [3617, 3623, 3659, 3671, 3677, 3701, 3719]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3611_3761_eq : (List.range' 3611 150).filter (sieve 6) = p3611_3761 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3761_3912 : List ℕ := [3761, 3767, 3779, 3797, 3803, 3821, 3833, 3851, 3863, 3881, 3911]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3761_3912_eq : (List.range' 3761 151).filter (sieve 6) = p3761_3912 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3611_3912 := p3611_3761 ++ p3761_3912

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3611_3912_eq : (List.range' 3611 301).filter (sieve 6) = p3611_3912 := by
  have join := List.range'_append_1 (s:=3611) (m:=150) (n:=151)
  change (List.range' 3611 (150+151)).filter _ = _
  rw [← join,List.filter_append,p3611_3761_eq,p3761_3912_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3912_4062 : List ℕ := [3917, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4049]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3912_4062_eq : (List.range' 3912 150).filter (sieve 6) = p3912_4062 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4062_4213 : List ℕ := [4073, 4079, 4091, 4127, 4133, 4139, 4157, 4211]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4062_4213_eq : (List.range' 4062 151).filter (sieve 6) = p4062_4213 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3912_4213 := p3912_4062 ++ p4062_4213

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3912_4213_eq : (List.range' 3912 301).filter (sieve 6) = p3912_4213 := by
  have join := List.range'_append_1 (s:=3912) (m:=150) (n:=151)
  change (List.range' 3912 (150+151)).filter _ = _
  rw [← join,List.filter_append,p3912_4062_eq,p4062_4213_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3611_4213 := p3611_3912 ++ p3912_4213

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3611_4213_eq : (List.range' 3611 602).filter (sieve 6) = p3611_4213 := by
  have join := List.range'_append_1 (s:=3611) (m:=301) (n:=301)
  change (List.range' 3611 (301+301)).filter _ = _
  rw [← join,List.filter_append,p3611_3912_eq,p3912_4213_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4213_4363 : List ℕ := [4217, 4229, 4241, 4253, 4259, 4271, 4283, 4289, 4337, 4349]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4213_4363_eq : (List.range' 4213 150).filter (sieve 6) = p4213_4363 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4363_4514 : List ℕ := [4373, 4391, 4397, 4409, 4421, 4451, 4457, 4463, 4481, 4493]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4363_4514_eq : (List.range' 4363 151).filter (sieve 6) = p4363_4514 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4213_4514 := p4213_4363 ++ p4363_4514

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4213_4514_eq : (List.range' 4213 301).filter (sieve 6) = p4213_4514 := by
  have join := List.range'_append_1 (s:=4213) (m:=150) (n:=151)
  change (List.range' 4213 (150+151)).filter _ = _
  rw [← join,List.filter_append,p4213_4363_eq,p4363_4514_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4514_4664 : List ℕ := [4517, 4523, 4547, 4583, 4637, 4643, 4649]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4514_4664_eq : (List.range' 4514 150).filter (sieve 6) = p4514_4664 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4664_4815 : List ℕ := [4673, 4679, 4691, 4703, 4721, 4733, 4751, 4787, 4793, 4799]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4664_4815_eq : (List.range' 4664 151).filter (sieve 6) = p4664_4815 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4514_4815 := p4514_4664 ++ p4664_4815

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4514_4815_eq : (List.range' 4514 301).filter (sieve 6) = p4514_4815 := by
  have join := List.range'_append_1 (s:=4514) (m:=150) (n:=151)
  change (List.range' 4514 (150+151)).filter _ = _
  rw [← join,List.filter_append,p4514_4664_eq,p4664_4815_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4213_4815 := p4213_4514 ++ p4514_4815

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4213_4815_eq : (List.range' 4213 602).filter (sieve 6) = p4213_4815 := by
  have join := List.range'_append_1 (s:=4213) (m:=301) (n:=301)
  change (List.range' 4213 (301+301)).filter _ = _
  rw [← join,List.filter_append,p4213_4514_eq,p4514_4815_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3611_4815 := p3611_4213 ++ p4213_4815

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3611_4815_eq : (List.range' 3611 1204).filter (sieve 6) = p3611_4815 := by
  have join := List.range'_append_1 (s:=3611) (m:=602) (n:=602)
  change (List.range' 3611 (602+602)).filter _ = _
  rw [← join,List.filter_append,p3611_4213_eq,p4213_4815_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2407_4815 := p2407_3611 ++ p3611_4815

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2407_4815_eq : (List.range' 2407 2408).filter (sieve 6) = p2407_4815 := by
  have join := List.range'_append_1 (s:=2407) (m:=1204) (n:=1204)
  change (List.range' 2407 (1204+1204)).filter _ = _
  rw [← join,List.filter_append,p2407_3611_eq,p3611_4815_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_4815 := p0_2407 ++ p2407_4815

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_4815_eq : (List.range' 0 4815).filter (sieve 6) = p0_4815 := by
  have join := List.range'_append_1 (s:=0) (m:=2407) (n:=2408)
  change (List.range' 0 (2407+2408)).filter _ = _
  rw [← join,List.filter_append,p0_2407_eq,p2407_4815_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4815_4965 : List ℕ := [4817, 4871, 4877, 4889, 4919, 4931, 4937, 4943]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4815_4965_eq : (List.range' 4815 150).filter (sieve 6) = p4815_4965 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4965_5115 : List ℕ := [4967, 4973, 5003, 5009, 5021, 5039, 5051, 5081, 5087, 5099]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4965_5115_eq : (List.range' 4965 150).filter (sieve 6) = p4965_5115 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4815_5115 := p4815_4965 ++ p4965_5115

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4815_5115_eq : (List.range' 4815 300).filter (sieve 6) = p4815_5115 := by
  have join := List.range'_append_1 (s:=4815) (m:=150) (n:=150)
  change (List.range' 4815 (150+150)).filter _ = _
  rw [← join,List.filter_append,p4815_4965_eq,p4965_5115_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5115_5265 : List ℕ := [5147, 5153, 5171, 5189, 5231, 5237, 5261]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5115_5265_eq : (List.range' 5115 150).filter (sieve 6) = p5115_5265 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5265_5416 : List ℕ := [5273, 5279, 5297, 5303, 5309, 5333, 5351, 5381, 5387, 5393, 5399]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5265_5416_eq : (List.range' 5265 151).filter (sieve 6) = p5265_5416 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5115_5416 := p5115_5265 ++ p5265_5416

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5115_5416_eq : (List.range' 5115 301).filter (sieve 6) = p5115_5416 := by
  have join := List.range'_append_1 (s:=5115) (m:=150) (n:=151)
  change (List.range' 5115 (150+151)).filter _ = _
  rw [← join,List.filter_append,p5115_5265_eq,p5265_5416_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4815_5416 := p4815_5115 ++ p5115_5416

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4815_5416_eq : (List.range' 4815 601).filter (sieve 6) = p4815_5416 := by
  have join := List.range'_append_1 (s:=4815) (m:=300) (n:=301)
  change (List.range' 4815 (300+301)).filter _ = _
  rw [← join,List.filter_append,p4815_5115_eq,p5115_5416_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5416_5566 : List ℕ := [5417, 5441, 5471, 5477, 5483, 5501, 5507, 5519, 5531]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5416_5566_eq : (List.range' 5416 150).filter (sieve 6) = p5416_5566 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5566_5717 : List ℕ := [5573, 5591, 5639, 5651, 5657, 5669, 5693, 5711]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5566_5717_eq : (List.range' 5566 151).filter (sieve 6) = p5566_5717 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5416_5717 := p5416_5566 ++ p5566_5717

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5416_5717_eq : (List.range' 5416 301).filter (sieve 6) = p5416_5717 := by
  have join := List.range'_append_1 (s:=5416) (m:=150) (n:=151)
  change (List.range' 5416 (150+151)).filter _ = _
  rw [← join,List.filter_append,p5416_5566_eq,p5566_5717_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5717_5867 : List ℕ := [5717, 5741, 5783, 5801, 5807, 5813, 5843, 5849, 5861]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5717_5867_eq : (List.range' 5717 150).filter (sieve 6) = p5717_5867 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5867_6018 : List ℕ := [5867, 5879, 5897, 5903, 5927, 5939, 5981, 5987, 6011]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5867_6018_eq : (List.range' 5867 151).filter (sieve 6) = p5867_6018 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5717_6018 := p5717_5867 ++ p5867_6018

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5717_6018_eq : (List.range' 5717 301).filter (sieve 6) = p5717_6018 := by
  have join := List.range'_append_1 (s:=5717) (m:=150) (n:=151)
  change (List.range' 5717 (150+151)).filter _ = _
  rw [← join,List.filter_append,p5717_5867_eq,p5867_6018_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5416_6018 := p5416_5717 ++ p5717_6018

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5416_6018_eq : (List.range' 5416 602).filter (sieve 6) = p5416_6018 := by
  have join := List.range'_append_1 (s:=5416) (m:=301) (n:=301)
  change (List.range' 5416 (301+301)).filter _ = _
  rw [← join,List.filter_append,p5416_5717_eq,p5717_6018_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4815_6018 := p4815_5416 ++ p5416_6018

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4815_6018_eq : (List.range' 4815 1203).filter (sieve 6) = p4815_6018 := by
  have join := List.range'_append_1 (s:=4815) (m:=601) (n:=602)
  change (List.range' 4815 (601+602)).filter _ = _
  rw [← join,List.filter_append,p4815_5416_eq,p5416_6018_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6018_6168 : List ℕ := [6029, 6047, 6053, 6089, 6101, 6113, 6131, 6143]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6018_6168_eq : (List.range' 6018 150).filter (sieve 6) = p6018_6168 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6168_6319 : List ℕ := [6173, 6197, 6203, 6221, 6257, 6263, 6269, 6287, 6299, 6311, 6317]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6168_6319_eq : (List.range' 6168 151).filter (sieve 6) = p6168_6319 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6018_6319 := p6018_6168 ++ p6168_6319

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6018_6319_eq : (List.range' 6018 301).filter (sieve 6) = p6018_6319 := by
  have join := List.range'_append_1 (s:=6018) (m:=150) (n:=151)
  change (List.range' 6018 (150+151)).filter _ = _
  rw [← join,List.filter_append,p6018_6168_eq,p6168_6319_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6319_6469 : List ℕ := [6323, 6329, 6353, 6359, 6389, 6449]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6319_6469_eq : (List.range' 6319 150).filter (sieve 6) = p6319_6469 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6469_6620 : List ℕ := [6473, 6491, 6521, 6551, 6563, 6569, 6581, 6599]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6469_6620_eq : (List.range' 6469 151).filter (sieve 6) = p6469_6620 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6319_6620 := p6319_6469 ++ p6469_6620

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6319_6620_eq : (List.range' 6319 301).filter (sieve 6) = p6319_6620 := by
  have join := List.range'_append_1 (s:=6319) (m:=150) (n:=151)
  change (List.range' 6319 (150+151)).filter _ = _
  rw [← join,List.filter_append,p6319_6469_eq,p6469_6620_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6018_6620 := p6018_6319 ++ p6319_6620

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6018_6620_eq : (List.range' 6018 602).filter (sieve 6) = p6018_6620 := by
  have join := List.range'_append_1 (s:=6018) (m:=301) (n:=301)
  change (List.range' 6018 (301+301)).filter _ = _
  rw [← join,List.filter_append,p6018_6319_eq,p6319_6620_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6620_6770 : List ℕ := [6653, 6659, 6689, 6701, 6719, 6737, 6761]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6620_6770_eq : (List.range' 6620 150).filter (sieve 6) = p6620_6770 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6770_6921 : List ℕ := [6779, 6791, 6803, 6827, 6833, 6857, 6863, 6869, 6899, 6911, 6917]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6770_6921_eq : (List.range' 6770 151).filter (sieve 6) = p6770_6921 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6620_6921 := p6620_6770 ++ p6770_6921

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6620_6921_eq : (List.range' 6620 301).filter (sieve 6) = p6620_6921 := by
  have join := List.range'_append_1 (s:=6620) (m:=150) (n:=151)
  change (List.range' 6620 (150+151)).filter _ = _
  rw [← join,List.filter_append,p6620_6770_eq,p6770_6921_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6921_7071 : List ℕ := [6947, 6959, 6971, 6977, 6983, 7001, 7013, 7019, 7043]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6921_7071_eq : (List.range' 6921 150).filter (sieve 6) = p6921_7071 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7071_7222 : List ℕ := [7079, 7103, 7109, 7121, 7127, 7151, 7187, 7193, 7211]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7071_7222_eq : (List.range' 7071 151).filter (sieve 6) = p7071_7222 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6921_7222 := p6921_7071 ++ p7071_7222

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6921_7222_eq : (List.range' 6921 301).filter (sieve 6) = p6921_7222 := by
  have join := List.range'_append_1 (s:=6921) (m:=150) (n:=151)
  change (List.range' 6921 (150+151)).filter _ = _
  rw [← join,List.filter_append,p6921_7071_eq,p7071_7222_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6620_7222 := p6620_6921 ++ p6921_7222

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6620_7222_eq : (List.range' 6620 602).filter (sieve 6) = p6620_7222 := by
  have join := List.range'_append_1 (s:=6620) (m:=301) (n:=301)
  change (List.range' 6620 (301+301)).filter _ = _
  rw [← join,List.filter_append,p6620_6921_eq,p6921_7222_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6018_7222 := p6018_6620 ++ p6620_7222

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6018_7222_eq : (List.range' 6018 1204).filter (sieve 6) = p6018_7222 := by
  have join := List.range'_append_1 (s:=6018) (m:=602) (n:=602)
  change (List.range' 6018 (602+602)).filter _ = _
  rw [← join,List.filter_append,p6018_6620_eq,p6620_7222_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4815_7222 := p4815_6018 ++ p6018_7222

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4815_7222_eq : (List.range' 4815 2407).filter (sieve 6) = p4815_7222 := by
  have join := List.range'_append_1 (s:=4815) (m:=1203) (n:=1204)
  change (List.range' 4815 (1203+1204)).filter _ = _
  rw [← join,List.filter_append,p4815_6018_eq,p6018_7222_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7222_7372 : List ℕ := [7229, 7247, 7253, 7283, 7307, 7331, 7349]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7222_7372_eq : (List.range' 7222 150).filter (sieve 6) = p7222_7372 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7372_7523 : List ℕ := [7433, 7451, 7457, 7481, 7487, 7499, 7517]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7372_7523_eq : (List.range' 7372 151).filter (sieve 6) = p7372_7523 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7222_7523 := p7222_7372 ++ p7372_7523

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7222_7523_eq : (List.range' 7222 301).filter (sieve 6) = p7222_7523 := by
  have join := List.range'_append_1 (s:=7222) (m:=150) (n:=151)
  change (List.range' 7222 (150+151)).filter _ = _
  rw [← join,List.filter_append,p7222_7372_eq,p7372_7523_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7523_7673 : List ℕ := [7523, 7529, 7541, 7547, 7559, 7577, 7583, 7589, 7607, 7643, 7649]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7523_7673_eq : (List.range' 7523 150).filter (sieve 6) = p7523_7673 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7673_7824 : List ℕ := [7673, 7691, 7703, 7727, 7757, 7793, 7817, 7823]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7673_7824_eq : (List.range' 7673 151).filter (sieve 6) = p7673_7824 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7523_7824 := p7523_7673 ++ p7673_7824

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7523_7824_eq : (List.range' 7523 301).filter (sieve 6) = p7523_7824 := by
  have join := List.range'_append_1 (s:=7523) (m:=150) (n:=151)
  change (List.range' 7523 (150+151)).filter _ = _
  rw [← join,List.filter_append,p7523_7673_eq,p7673_7824_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7222_7824 := p7222_7523 ++ p7523_7824

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7222_7824_eq : (List.range' 7222 602).filter (sieve 6) = p7222_7824 := by
  have join := List.range'_append_1 (s:=7222) (m:=301) (n:=301)
  change (List.range' 7222 (301+301)).filter _ = _
  rw [← join,List.filter_append,p7222_7523_eq,p7523_7824_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7824_7974 : List ℕ := [7829, 7841, 7853, 7877, 7883, 7901, 7907, 7919, 7937, 7949]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7824_7974_eq : (List.range' 7824 150).filter (sieve 6) = p7824_7974 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7974_8125 : List ℕ := [8009, 8039, 8069, 8081, 8087, 8093, 8111, 8117, 8123]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7974_8125_eq : (List.range' 7974 151).filter (sieve 6) = p7974_8125 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7824_8125 := p7824_7974 ++ p7974_8125

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7824_8125_eq : (List.range' 7824 301).filter (sieve 6) = p7824_8125 := by
  have join := List.range'_append_1 (s:=7824) (m:=150) (n:=151)
  change (List.range' 7824 (150+151)).filter _ = _
  rw [← join,List.filter_append,p7824_7974_eq,p7974_8125_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8125_8275 : List ℕ := [8147, 8171, 8219, 8231, 8237, 8243, 8273]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8125_8275_eq : (List.range' 8125 150).filter (sieve 6) = p8125_8275 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8275_8426 : List ℕ := [8291, 8297, 8363, 8369, 8387, 8423]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8275_8426_eq : (List.range' 8275 151).filter (sieve 6) = p8275_8426 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8125_8426 := p8125_8275 ++ p8275_8426

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8125_8426_eq : (List.range' 8125 301).filter (sieve 6) = p8125_8426 := by
  have join := List.range'_append_1 (s:=8125) (m:=150) (n:=151)
  change (List.range' 8125 (150+151)).filter _ = _
  rw [← join,List.filter_append,p8125_8275_eq,p8275_8426_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7824_8426 := p7824_8125 ++ p8125_8426

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7824_8426_eq : (List.range' 7824 602).filter (sieve 6) = p7824_8426 := by
  have join := List.range'_append_1 (s:=7824) (m:=301) (n:=301)
  change (List.range' 7824 (301+301)).filter _ = _
  rw [← join,List.filter_append,p7824_8125_eq,p8125_8426_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7222_8426 := p7222_7824 ++ p7824_8426

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7222_8426_eq : (List.range' 7222 1204).filter (sieve 6) = p7222_8426 := by
  have join := List.range'_append_1 (s:=7222) (m:=602) (n:=602)
  change (List.range' 7222 (602+602)).filter _ = _
  rw [← join,List.filter_append,p7222_7824_eq,p7824_8426_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8426_8576 : List ℕ := [8429, 8447, 8501, 8513, 8537, 8543, 8573]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8426_8576_eq : (List.range' 8426 150).filter (sieve 6) = p8426_8576 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8576_8727 : List ℕ := [8597, 8609, 8627, 8663, 8669, 8681, 8693, 8699]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8576_8727_eq : (List.range' 8576 151).filter (sieve 6) = p8576_8727 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8426_8727 := p8426_8576 ++ p8576_8727

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8426_8727_eq : (List.range' 8426 301).filter (sieve 6) = p8426_8727 := by
  have join := List.range'_append_1 (s:=8426) (m:=150) (n:=151)
  change (List.range' 8426 (150+151)).filter _ = _
  rw [← join,List.filter_append,p8426_8576_eq,p8576_8727_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8727_8877 : List ℕ := [8741, 8747, 8753, 8783, 8807, 8819, 8831, 8837, 8849, 8861, 8867]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8727_8877_eq : (List.range' 8727 150).filter (sieve 6) = p8727_8877 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8877_9028 : List ℕ := [8933, 8951, 8963, 8969, 8999, 9011]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8877_9028_eq : (List.range' 8877 151).filter (sieve 6) = p8877_9028 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8727_9028 := p8727_8877 ++ p8877_9028

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8727_9028_eq : (List.range' 8727 301).filter (sieve 6) = p8727_9028 := by
  have join := List.range'_append_1 (s:=8727) (m:=150) (n:=151)
  change (List.range' 8727 (150+151)).filter _ = _
  rw [← join,List.filter_append,p8727_8877_eq,p8877_9028_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8426_9028 := p8426_8727 ++ p8727_9028

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8426_9028_eq : (List.range' 8426 602).filter (sieve 6) = p8426_9028 := by
  have join := List.range'_append_1 (s:=8426) (m:=301) (n:=301)
  change (List.range' 8426 (301+301)).filter _ = _
  rw [← join,List.filter_append,p8426_8727_eq,p8727_9028_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9028_9178 : List ℕ := [9029, 9041, 9059, 9137, 9161, 9173]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9028_9178_eq : (List.range' 9028 150).filter (sieve 6) = p9028_9178 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9178_9329 : List ℕ := [9203, 9209, 9221, 9227, 9239, 9257, 9281, 9293, 9311, 9323]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9178_9329_eq : (List.range' 9178 151).filter (sieve 6) = p9178_9329 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9028_9329 := p9028_9178 ++ p9178_9329

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9028_9329_eq : (List.range' 9028 301).filter (sieve 6) = p9028_9329 := by
  have join := List.range'_append_1 (s:=9028) (m:=150) (n:=151)
  change (List.range' 9028 (150+151)).filter _ = _
  rw [← join,List.filter_append,p9028_9178_eq,p9178_9329_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9329_9479 : List ℕ := [9341, 9371, 9377, 9413, 9419, 9431, 9437, 9461, 9467, 9473]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9329_9479_eq : (List.range' 9329 150).filter (sieve 6) = p9329_9479 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9479_9630 : List ℕ := [9479, 9491, 9497, 9521, 9533, 9539, 9551, 9587, 9623, 9629]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9479_9630_eq : (List.range' 9479 151).filter (sieve 6) = p9479_9630 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9329_9630 := p9329_9479 ++ p9479_9630

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9329_9630_eq : (List.range' 9329 301).filter (sieve 6) = p9329_9630 := by
  have join := List.range'_append_1 (s:=9329) (m:=150) (n:=151)
  change (List.range' 9329 (150+151)).filter _ = _
  rw [← join,List.filter_append,p9329_9479_eq,p9479_9630_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9028_9630 := p9028_9329 ++ p9329_9630

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9028_9630_eq : (List.range' 9028 602).filter (sieve 6) = p9028_9630 := by
  have join := List.range'_append_1 (s:=9028) (m:=301) (n:=301)
  change (List.range' 9028 (301+301)).filter _ = _
  rw [← join,List.filter_append,p9028_9329_eq,p9329_9630_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8426_9630 := p8426_9028 ++ p9028_9630

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8426_9630_eq : (List.range' 8426 1204).filter (sieve 6) = p8426_9630 := by
  have join := List.range'_append_1 (s:=8426) (m:=602) (n:=602)
  change (List.range' 8426 (602+602)).filter _ = _
  rw [← join,List.filter_append,p8426_9028_eq,p9028_9630_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7222_9630 := p7222_8426 ++ p8426_9630

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7222_9630_eq : (List.range' 7222 2408).filter (sieve 6) = p7222_9630 := by
  have join := List.range'_append_1 (s:=7222) (m:=1204) (n:=1204)
  change (List.range' 7222 (1204+1204)).filter _ = _
  rw [← join,List.filter_append,p7222_8426_eq,p8426_9630_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4815_9630 := p4815_7222 ++ p7222_9630

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4815_9630_eq : (List.range' 4815 4815).filter (sieve 6) = p4815_9630 := by
  have join := List.range'_append_1 (s:=4815) (m:=2407) (n:=2408)
  change (List.range' 4815 (2407+2408)).filter _ = _
  rw [← join,List.filter_append,p4815_7222_eq,p7222_9630_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_9630 := p0_4815 ++ p4815_9630

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_9630_eq : (List.range' 0 9630).filter (sieve 6) = p0_9630 := by
  have join := List.range'_append_1 (s:=0) (m:=4815) (n:=4815)
  change (List.range' 0 (4815+4815)).filter _ = _
  rw [← join,List.filter_append,p0_4815_eq,p4815_9630_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def primes := p0_9630

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem length_primes : primes.length = 600 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem exact_prime (i : ℕ) (hi : i<600) :
    OMA.S_oeis_a225130.q i = primes[i]'(length_primes ▸ hi) := by
  apply prefix_get 6 9630 _ rfl
  rw [filter_sieve _ _ (by decide)]
  simpa only [primes,List.range_eq_range'] using p0_9630_eq
end Mod6
end PrimeReciprocal
/-! Integer verification of the endpoint signs -/

namespace PrimeReciprocal
namespace Certificate

def eval (x : ℚ) : List ℕ → ℚ
  | [] => 0
  | a::as => a + x*eval x as

def scaledEval (z : ℤ) (d : ℕ) : List ℕ → ℤ × ℕ
  | [] => (0,1)
  | a::as =>
    let (s,b) := scaledEval z d as
    (a*(b*d : ℕ) + z*s,b*d)

theorem scaledEval_correct (z : ℤ) (d : ℕ) (hd : 0 < d) (xs : List ℕ) :
    0 < (scaledEval z d xs).2 ∧
    ((scaledEval z d xs).1 : ℚ) = (scaledEval z d xs).2 * eval ((z:ℚ)/d) xs := by
  induction xs with
  | nil => simp [scaledEval,eval]
  | cons a as ih =>
    simp only [scaledEval,eval]
    refine ⟨Nat.mul_pos ih.1 hd,?_⟩
    push_cast
    rw [ih.2]
    field_simp

theorem sign_guard (z : ℤ) (d : ℕ) (hd : 0 < d) (xs : List ℕ) (s : ℤ)
    (margin : ((scaledEval z d xs).2 : ℤ) < 10^12*s*(scaledEval z d xs).1) :
    (1:ℚ)/10^12 < s*eval ((z:ℚ)/d) xs := by
  obtain ⟨hb,hv⟩ := scaledEval_correct z d hd xs
  have hm : ((scaledEval z d xs).2 : ℚ) < (10:ℚ)^12*s*(scaledEval z d xs).1 := by exact_mod_cast margin
  rw [hv] at hm
  have pos : 0 < ((scaledEval z d xs).2 : ℚ) := by exact_mod_cast hb
  apply (mul_lt_mul_iff_left₀ pos).mp
  linarith only [hm]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem endpoint_6_0 : (1:ℚ)/10^12 < (1:ℤ)*eval ((-625000000:ℚ)/775415121) Mod6.primes := by
  apply sign_guard (-625000000) 775415121 (by decide) _ (1)
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem endpoint_6_1 : (1:ℚ)/10^12 < (-1:ℤ)*eval ((-100000000000:ℚ)/124066419359) Mod6.primes := by
  apply sign_guard (-100000000000) 124066419359 (by decide) _ (-1)
  decide +kernel

end Certificate
end PrimeReciprocal
/-! Analytic bound on all coefficients beyond the prime table -/

namespace PrimeReciprocal
open Finset
theorem polynomial_tail (q : ℕ → ℕ) {R x : ℝ} (hR : 0<R) (hx : |x|≤R)
    (ratio : R*(602/601)^2 < 1)
    (bound : ∀ n, 600 ≤ n → (q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2) :
    Summable (fun i : ℕ => (q (i+600) : ℝ) * x^(i+600)) ∧
    ‖∑' i : ℕ, (q (i+600) : ℝ) * x^(i+600)‖ ≤
      10^10*601^2*R^600/(1-R*(602/601)^2) := by
  let r := R*(602/601)^2
  let C := 10^10*601^2*R^600
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hs := summable_geometric_of_lt_one hr ratio
  have maj (i : ℕ) : (10:ℝ)^10*((i:ℝ)+601)^2*R^(i+600) ≤ C*r^i := by
    induction i with
    | zero => simp [C]
    | succ i ih =>
      have hl : (i:ℝ)+602 ≤ ((i:ℝ)+601)*(602/601) := by linarith [Nat.cast_nonneg (α:=ℝ) i]
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (i:ℝ)+602) hl 2
      have step := mul_le_mul_of_nonneg_right ih hr
      simp only [Nat.cast_succ,pow_succ r]
      rw [show i+1+600=i+600+1 by omega,pow_succ R]
      dsimp only [r] at step
      calc
        _ ≤ (10:ℝ)^10 * (((i:ℝ)+601)*(602/601))^2 * (R^(i+600)*R) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          convert hsq using 1 <;> ring
        _ = (10:ℝ)^10 *((i:ℝ)+601)^2*R^(i+600)*(R*(602/601)^2) := by ring
        _ ≤ _ := by simpa [mul_assoc] using step
  have hb (i : ℕ) : ‖(q (i+600):ℝ)*x^(i+600)‖ ≤ C*r^i := by
    rw [norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),norm_pow,Real.norm_eq_abs]
    refine le_trans (mul_le_mul (bound (i+600) (by omega))
      (pow_le_pow_left₀ (abs_nonneg x) hx _) (by positivity) (by positivity)) ?_
    simpa only [Nat.cast_add,Nat.cast_ofNat,add_assoc,show (600:ℝ)+1=601 by norm_num] using maj i
  have hsn := (hs.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine ⟨hsn.of_norm,(norm_tsum_le_tsum_norm hsn).trans ?_⟩
  apply (hsn.tsum_mono (hs.mul_left C) hb).trans_eq
  rw [tsum_mul_left,tsum_geometric_of_lt_one hr ratio,div_eq_mul_inv]

end PrimeReciprocal
/-! Absolute convergence of a divided series at a zero -/

namespace PrimeReciprocal
open PowerSeries Finset

theorem summable_linear_factor (F : PowerSeries ℝ) (at_one : HasSum (fun n => coeff n F) 0)
    {A r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (bound : ∀ n, ‖coeff n F‖ ≤ A * r^n) :
    ∃ D : PowerSeries ℝ, (1-X)*D = F ∧ Summable (fun n => ‖coeff n D‖) := by
  let D : PowerSeries ℝ := mk (fun n => ∑ i ∈ range (n+1), coeff i F)
  have eq_coeff (n : ℕ) : coeff n D = ∑ i ∈ range (n+1), coeff i F := coeff_mk _ _
  refine ⟨D, ?_, ?_⟩
  · ext n
    cases n with
    | zero => simp only [sub_mul,one_mul,map_sub,coeff_zero_X_mul,sub_zero,eq_coeff,Nat.zero_add,Finset.sum_range_one]
    | succ n => simp [sub_mul,coeff_succ_X_mul,eq_coeff,Finset.sum_range_succ]
  have hs := summable_geometric_of_lt_one hr hr'
  have tail_bound (n : ℕ) :
      ‖coeff n D‖ ≤ (A / (1-r)) * r^(n+1) := by
    have split := at_one.summable.sum_add_tsum_nat_add (n+1)
    rw [at_one.tsum_eq,←eq_coeff] at split
    have neg : coeff n D = -(∑' i, coeff (i+(n+1)) F) := eq_neg_of_add_eq_zero_left split
    have s : Summable (fun i : ℕ => (A * r^(n+1)) * r^i) := hs.mul_left _
    have h (i : ℕ) : ‖coeff (i+(n+1)) F‖ ≤ (A * r^(n+1)) * r^i := by
      simpa [pow_add,mul_comm,mul_assoc,mul_left_comm] using bound (i+(n+1))
    rw [neg,norm_neg]
    calc
      _ ≤ ∑' i, ‖coeff (i+(n+1)) F‖ := norm_tsum_le_tsum_norm (s.of_nonneg_of_le (fun _ => norm_nonneg _) h)
      _ ≤ ∑' i : ℕ, (A*r^(n+1))*r^i := (s.of_nonneg_of_le (fun _ => norm_nonneg _) h).tsum_mono s h
      _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hr hr'];ring
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) tail_bound
  simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using hs.mul_left ((A/(1-r))*r)

end PrimeReciprocal
/-! Endpoint signs for the complete infinite series -/
namespace PrimeReciprocal
open Finset Certificate

set_option maxHeartbeats 3000000 in
private theorem eval_range (x : ℚ) (q : ℕ → ℕ) (l n : ℕ) :
    eval x ((List.range' l n).map q) = ∑ i ∈ range n, (q (l+i) : ℚ)*x^i := by
  induction n generalizing l with
  | zero => simp [eval]
  | succ n ih =>
    simp only [List.range'_succ, List.map_cons, eval]
    rw [ih, sum_range_succ',mul_sum]
    simp only [Nat.add_zero,pow_zero,mul_one]
    rw [add_comm]
    apply congrArg₂ (·+·) _ rfl
    apply sum_congr rfl
    intro i _
    rw [show l+(i+1)=l+1+i by omega,pow_succ]
    ring

set_option maxHeartbeats 3000000 in
theorem eval_prefix (x : ℚ) (q : ℕ → ℕ) (xs : List ℕ) (N : ℕ)
    (hl : xs.length=N) (h : ∀ (i : ℕ) (hi : i<N), q i=xs[i]'(hl ▸ hi)) :
    eval x xs = ∑ i ∈ range N, (q i:ℚ)*x^i := by
  have e : (List.range' 0 N).map q = xs := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simpa using h i (hl ▸ hj)
  rw [← e,eval_range]
  simp

set_option maxHeartbeats 3000000 in
theorem full_sign (q : ℕ → ℕ) (xs : List ℕ) (hl : xs.length=600)
    (data : ∀ i (hi : i<600), q i=xs[i]'(hl ▸ hi))
    (growth : ∀ n, 600 ≤ n → (q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2)
    (R : ℝ) (x : ℚ) (s : ℤ) (sg : s=1 ∨ s= -1) (hr : 0<R) (hx : |(x:ℝ)|≤R)
    (hratio : R*(602/601)^2 < 1)
    (tail_size : 10^10*601^2*R^600/(1-R*(602/601)^2) ≤ (1:ℝ)/10^12)
    (margin : (1:ℚ)/10^12 < s*eval x xs) :
    0 < (s:ℝ) * ∑' n, (q n:ℝ)*(x:ℝ)^n := by
  obtain ⟨hs,bd⟩ := polynomial_tail q hr hx hratio growth
  have sum : Summable (fun n : ℕ => (q n:ℝ)*(x:ℝ)^n) := (summable_nat_add_iff 600).1 hs
  have split := sum.sum_add_tsum_nat_add 600
  rw [eval_prefix x q xs 600 hl data] at margin
  have finite : (1:ℝ)/10^12 < (s:ℝ)*∑ i ∈ range 600,(q i:ℝ)*(x:ℝ)^i := by
    have hcast := (Rat.cast_lt (K:=ℝ)).2 margin
    push_cast at hcast
    exact hcast
  have lim := bd.trans tail_size
  rw [Real.norm_eq_abs,abs_le] at lim
  rw [←split]
  rcases sg with rfl|rfl <;> push_cast at * <;> linarith

set_option maxHeartbeats 3000000 in
private theorem six_size : 10^10*601^2*(0.81:ℝ)^600/(1-0.81*(602/601)^2) ≤ 1/10^12 := by
  have h := (Rat.cast_le (K:=ℝ)).2 (by decide +kernel :
    10^10*601^2*(81/100:ℚ)^600/(1-(81/100)*(602/601)^2) ≤ 1/10^12)
  push_cast at h
  norm_num at h ⊢
  exact h

set_option maxHeartbeats 3000000 in
theorem full_sign_6_0
    (growth : ∀ n, 600 ≤ n → (OMA.S_oeis_a225130.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2) :
    0 < ((1:ℤ):ℝ) * ∑' n, (OMA.S_oeis_a225130.q n : ℝ) * (((-625000000/775415121 : ℚ)):ℝ)^n := by
  apply full_sign _ _ Mod6.length_primes Mod6.exact_prime growth 0.81 ((-625000000:ℚ)/775415121) (1)
  all_goals first | exact six_size | exact Certificate.endpoint_6_0 | norm_num

set_option maxHeartbeats 3000000 in
theorem full_sign_6_1
    (growth : ∀ n, 600 ≤ n → (OMA.S_oeis_a225130.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2) :
    0 < ((-1:ℤ):ℝ) * ∑' n, (OMA.S_oeis_a225130.q n : ℝ) * (((-100000000000/124066419359 : ℚ)):ℝ)^n := by
  apply full_sign _ _ Mod6.length_primes Mod6.exact_prime growth 0.81 ((-100000000000:ℚ)/124066419359) (-1)
  all_goals first | exact six_size | exact Certificate.endpoint_6_1 | norm_num
end PrimeReciprocal
/-! Intermediate-value construction of a negative root -/
namespace PrimeReciprocal
open PowerSeries Set

set_option maxHeartbeats 1500000 in
theorem root_factor (q : ℕ → ℕ) (a b R : ℝ) (hab : a≤b)
    (inside : ∀ t ∈ Icc a b, |t|<R) (hR : 0<R)
    (growth : ∀ n, 600 ≤ n → (q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2)
    (ratio : R*(602/601)^2<1)
    (sa : (∑' n, (q n : ℝ)*a^n) ≤ 0) (sb : 0 ≤ ∑' n, (q n : ℝ)*b^n) :
    ∃ t ∈ Icc a b, ∃ D : PowerSeries ℝ,
      (1-X)*D = rescale t (PowerSeries.map (Rat.castHom ℝ) (PowerSeries.mk fun n => (q n : ℚ))) ∧
      Summable (fun n => ‖coeff n D‖) := by
  let u (n : ℕ) := (q n:ℝ)*R^n
  have su : Summable u := (summable_nat_add_iff 600).1
    (polynomial_tail q hR (abs_le.mpr ⟨by linarith,le_rfl⟩ : |R|≤R) ratio growth).1
  have un (n : ℕ) : 0≤u n := by dsimp [u]; positivity
  let f (t : ℝ) := ∑' n, (q n:ℝ)*t^n
  have cont : ContinuousOn f (Icc a b) := by
    apply continuousOn_tsum (u:=u) (fun i => (continuous_const.mul (continuous_id.pow i)).continuousOn) su
    intro n x hx
    change ‖(q n:ℝ)*x^n‖ ≤ (q n:ℝ)*R^n
    simp only [norm_mul,norm_pow,Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) (inside x hx).le n) (Nat.cast_nonneg _)
  obtain ⟨t,ht,zero⟩ := intermediate_value_Icc hab cont (show 0∈Icc (f a) (f b) from ⟨sa,sb⟩)
  let F := rescale t (PowerSeries.map (Rat.castHom ℝ) (PowerSeries.mk fun n => (q n:ℚ)))
  have fc (n : ℕ) : coeff n F = (q n:ℝ)*t^n := by simp [F,coeff_map,mul_comm]
  have sumt : Summable (fun n : ℕ => (q n:ℝ)*t^n) := (summable_nat_add_iff 600).1 (polynomial_tail q hR (inside t ht).le ratio growth).1
  have zer : HasSum (fun n => coeff n F) 0 := by
    simpa only [fc] using (show HasSum (fun n => (q n:ℝ)*t^n) 0 from zero ▸ sumt.hasSum)
  have bd (n : ℕ) : ‖coeff n F‖ ≤ (∑' i, u i) * (|t|/R)^n := by
    rw [fc,norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),norm_pow,Real.norm_eq_abs]
    have h : u n ≤ ∑' i, u i := su.le_tsum n (fun j _ => un j)
    calc
      _ = u n * (|t|/R)^n := by dsimp [u];rw [div_pow];field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  exact ⟨t,ht,summable_linear_factor F zer (by positivity) ((div_lt_one hR).2 (inside t ht)) bd⟩
end PrimeReciprocal
/-! Location of the root in the registered interval -/
namespace PrimeReciprocal
open Set

theorem factor_6_of_growth (growth : ∀ n, 600 ≤ n → (OMA.S_oeis_a225130.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2) :
    PrimeReciprocal.Transfer.H1 := by
  let a : ℝ := (((-100000000000/124066419359:ℚ)):ℝ)
  let b : ℝ := (((-625000000/775415121:ℚ)):ℝ)
  have minus := full_sign_6_1 growth
  have plus := full_sign_6_0 growth
  simp only [Int.cast_neg,Int.cast_one,neg_one_mul,one_mul,Left.neg_pos_iff] at minus plus
  have inside : ∀ t ∈ Icc a b, |t| < 0.81 := by
    intro t ht
    rcases ht with ⟨l,h⟩
    norm_num [a,b] at l h
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨t,⟨l,h⟩,D,fac,sd⟩ := root_factor OMA.S_oeis_a225130.q a b 0.81 (by norm_num [a,b])
    inside (by norm_num) growth (by norm_num) minus.le plus.le
  norm_num [a,b] at l h
  have neg : t < 0 := by linarith
  refine ⟨t⁻¹,?_,?_,D,?_,sd⟩
  · rw [inv_eq_one_div,lt_div_iff_of_neg neg];linarith
  · rw [inv_eq_one_div,div_le_iff_of_neg neg];linarith
  · simpa only [inv_inv] using fac

end PrimeReciprocal
/-! Absolute summability of an approximate inverse -/

namespace PrimeReciprocal
open PowerSeries Finset

private theorem convolution_bound (F B : PowerSeries ℝ) (N : ℕ)
    (hf : Summable (fun n => ‖coeff n F‖)) :
    ∑ n ∈ range N, ‖coeff n (F*B)‖ ≤ (∑' n, ‖coeff n F‖) * ∑ n ∈ range N, ‖coeff n B‖ := by
  let b (n : ℕ) := if n ∈ range N then ‖coeff n B‖ else 0
  have hb : Summable b := summable_of_ne_finset_zero (s:=range N) (by intro n hn; exact if_neg hn)
  have bnn (n : ℕ) : 0 ≤ b n := by simp [b]; positivity
  let g (k : ℕ) := ∑ ij ∈ antidiagonal k, ‖coeff ij.1 F‖ * b ij.2
  have hnF : Summable (fun n => ‖‖coeff n F‖‖) := by simpa only [norm_norm] using hf
  have hnB : Summable (fun n => ‖b n‖) := by simpa only [Real.norm_eq_abs,abs_of_nonneg (bnn _)] using hb
  have hg : Summable g :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hnF hnB).of_norm
  have gn (n : ℕ) : 0 ≤ g n := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (bnn _)
  calc
    _ ≤ ∑ n ∈ range N, g n := by
      apply sum_le_sum
      intro n hn
      rw [coeff_mul]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro ij hij
      have h : ij.1 + ij.2 = n := by simpa using hij
      have m : ij.2 ∈ range N := by have := mem_range.mp hn; apply mem_range.mpr; omega
      simp only [b,if_pos m,norm_mul,le_refl]
    _ ≤ ∑' n, g n := hg.sum_le_tsum _ (fun n _ => gn n)
    _ = _ := by
      rw [show (∑' n, g n) = (∑' n, ‖coeff n F‖) * ∑' n, b n from
        (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnF hnB).symm]
      congr 1
      rw [tsum_eq_sum (s:=range N) (by intro n hn; exact if_neg hn)]
      exact sum_congr rfl fun n hn => if_pos hn

theorem summable_inverse_of_approximation (D H : PowerSeries ℝ)
    (dc : constantCoeff D ≠ 0) (hh : Summable (fun n => ‖coeff n H‖))
    (he : Summable (fun n => ‖coeff n (1-H*D)‖))
    (small : (∑' n, ‖coeff n (1-H*D)‖) < 1) :
    ∃ U : PowerSeries ℝ, D*U = 1 ∧ Summable (fun n => ‖coeff n U‖) := by
  let U := D⁻¹
  let E := 1-H*D
  have prod : D*U = 1 := PowerSeries.mul_inv_cancel _ dc
  have fixed : U = H + E*U := by dsimp [E]; rw [sub_mul,one_mul,mul_assoc,prod,mul_one]; ring
  refine ⟨U,prod,?_⟩
  apply summable_of_sum_range_le (c := (∑' n, ‖coeff n H‖)/(1-∑' n, ‖coeff n E‖)) (fun _ => norm_nonneg _)
  intro N
  have hsum : (∑ n ∈ range N, ‖coeff n U‖) ≤
      (∑' n, ‖coeff n H‖) + (∑' n, ‖coeff n E‖) * ∑ n ∈ range N, ‖coeff n U‖ := calc
    _ ≤ ∑ n ∈ range N, (‖coeff n H‖+‖coeff n (E*U)‖) := by
      apply sum_le_sum
      intro n _
      nth_rw 1 [fixed]
      rw [map_add]
      exact norm_add_le _ _
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add (hh.sum_le_tsum _ (fun _ _ => norm_nonneg _)) (convolution_bound E U N he)
  apply (le_div_iff₀ (by exact sub_pos.mpr small)).2
  linarith

end PrimeReciprocal
/-! Summable geometric tails -/

namespace PrimeReciprocal
open PowerSeries Finset

theorem weighted_tails (a : ℕ → ℝ) {u : ℝ} (hu : 0 ≤ u) (h1 : u < 1)
    (hs : Summable (fun i => ‖a i‖)) :
    let tail := fun n : ℕ => ∑' i, a (i+(n+1)) * u^(i+(n+1))
    Summable (fun n => ‖tail n‖) ∧
      (∑' n, ‖tail n‖) ≤ (∑' i, ‖a i‖) * (1-u)⁻¹ := by
  intro tail
  let A := ∑' i, ‖a i‖
  have geom := summable_geometric_of_lt_one hu h1
  have bound (n : ℕ) : ‖tail n‖ ≤ A*u^n := by
    have sh : Summable (fun i : ℕ => ‖a (i+(n+1))‖) := (summable_nat_add_iff (n+1)).2 hs
    have p (i : ℕ) : ‖a (i+(n+1))*u^(i+(n+1))‖ ≤ ‖a (i+(n+1))‖ * u^n := by
      rw [norm_mul,show ‖u^(i+(n+1))‖ = u^(i+(n+1)) from Real.norm_of_nonneg (pow_nonneg hu _)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact pow_le_pow_of_le_one hu h1.le (by omega)
    have ss := (sh.mul_right (u^n)).of_nonneg_of_le (fun _ => norm_nonneg _) p
    have sa : (∑' i : ℕ, ‖a (i+(n+1))‖) ≤ A := by
      have split := hs.sum_add_tsum_nat_add (n+1)
      have pos : 0 ≤ ∑ i ∈ range (n+1), ‖a i‖ := sum_nonneg fun _ _ => norm_nonneg _
      exact (le_add_of_nonneg_left pos).trans_eq split
    calc
      _ ≤ _ := norm_tsum_le_tsum_norm ss
      _ ≤ _ := ss.tsum_mono (sh.mul_right (u^n)) p
      _ ≤ _ := by rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right sa (pow_nonneg hu _)
  have s := (geom.mul_left A).of_nonneg_of_le (fun _ => norm_nonneg _) bound
  refine ⟨s,?_⟩
  simpa [tsum_mul_left,tsum_geometric_of_lt_one hu h1,A] using s.tsum_mono (geom.mul_left A) bound

end PrimeReciprocal
/-! Inverting the quotient by the linear factor -/

namespace PrimeReciprocal
open PowerSeries Finset

theorem inverse_after_deflation (D H G : PowerSeries ℝ) {v u : ℝ}
    (hv : v ≠ 0) (hu : 0 ≤ u) (hu1 : u < 1) (dc : constantCoeff D ≠ 0)
    (multiplier : Summable (fun n => ‖coeff n H‖))
    (identity : ((1-X)*D)*H = 1 - C v * X + G)
    (root_value : HasSum (fun n => coeff n G) (v-1))
    (a : ℕ → ℝ) (ha : Summable (fun n => ‖a n‖))
    (weight : ∀ n, coeff n G = a n * u^n)
    (margin : (∑' n, ‖a n‖)*(1-u)⁻¹ < ‖v‖) :
    ∃ U : PowerSeries ℝ, D*U=1 ∧ Summable (fun n => ‖coeff n U‖) := by
  let E := D*H - C v
  have diff : (1-X)*E = G - C (v-1) := by
    dsimp [E]
    simp only [map_sub,map_one]
    linear_combination identity
  have partial_sum (n : ℕ) : coeff n E = (∑ i ∈ range (n+1), coeff i G) - (v-1) := by
    induction n with
    | zero =>
      have h := congrArg (coeff 0) diff
      simpa only [sub_mul,one_mul,map_sub,coeff_zero_X_mul,sub_zero,coeff_zero_C,
        Nat.zero_add,sum_range_one] using h
    | succ n ih =>
      have h := congrArg (coeff (n+1)) diff
      simp only [sub_mul,one_mul,map_sub,coeff_succ_X_mul,coeff_C,
        Nat.succ_ne_zero,if_false,sub_zero] at h
      rw [sum_range_succ]
      linarith
  let tail (n : ℕ) := ∑' i, a (i+(n+1))*u^(i+(n+1))
  have coeffs (n : ℕ) : coeff n E = -tail n := by
    have split := root_value.summable.sum_add_tsum_nat_add (n+1)
    rw [root_value.tsum_eq] at split
    have ht : (∑' i, coeff (i+(n+1)) G) = tail n := by simp only [tail,weight]
    rw [ht] at split
    rw [partial_sum]
    linarith
  obtain ⟨st,bt⟩ := weighted_tails a hu hu1 ha
  have norm_eq (n : ℕ) : ‖coeff n E‖ = ‖tail n‖ := by rw [coeffs,norm_neg]
  have hn : Summable (fun n => ‖coeff n E‖) := by simpa only [norm_eq] using st
  have size : (∑' n, ‖coeff n E‖) < ‖v‖ := by simpa only [norm_eq] using bt.trans_lt margin
  let K := C v⁻¹ * H
  have hK (n : ℕ) : ‖coeff n K‖ = ‖v‖⁻¹ * ‖coeff n H‖ := by simp [K,coeff_C_mul,norm_mul]
  have sK : Summable (fun n => ‖coeff n K‖) := by simp_rw [hK];exact multiplier.mul_left _
  have residual : 1-K*D = -(C v⁻¹ * E) := by
    have one : (C v⁻¹ : PowerSeries ℝ)*C v = 1 := by rw [←map_mul,inv_mul_cancel₀ hv,map_one]
    dsimp [K,E]
    linear_combination -one
  have norm_res (n : ℕ) : ‖coeff n (1-K*D)‖ = ‖v‖⁻¹ * ‖coeff n E‖ := by
    simp only [residual,map_neg,norm_neg,coeff_C_mul,norm_mul,norm_inv]
  apply summable_inverse_of_approximation D K dc sK
  · simp_rw [norm_res];exact hn.mul_left _
  · simp_rw [norm_res,tsum_mul_left]
    have nv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    calc
      _ < ‖v‖⁻¹ * ‖v‖ := mul_lt_mul_of_pos_left size (inv_pos.mpr nv)
      _ = 1 := inv_mul_cancel₀ nv.ne'

end PrimeReciprocal

namespace PrimeReciprocal
private theorem radius_margin {L c lo hi R vmin vmax ε : ℝ}
    (large : lo < -L) (small : -L ≤ hi) (hvmin : 0 < vmin) (hvmax : 0 < vmax)
    (lower : vmin * hi < 1) (upper : 1 ≤ vmax * lo)
    (hR : 0 < R) (radius : vmax < R) (hc : 0 < -c)
    (gap : ε < ((-c)*vmin) * (1-vmax/R)) :
    0 < |L⁻¹|/R ∧ |L⁻¹|/R < 1 ∧ ε * (1-|L⁻¹|/R)⁻¹ < ‖c*L⁻¹‖ := by
  have hLo : 0 < lo := by by_contra! h; have := mul_nonpos_of_nonneg_of_nonpos hvmax.le h; linarith
  have ln : L < 0 := by linarith
  have ip : 0 < -L := by linarith
  have aa : |L⁻¹| = 1/(-L) := by rw [abs_inv,abs_of_neg ln,one_div]
  have li : vmin < |L⁻¹| := by rw [aa,lt_div_iff₀ ip]; exact (mul_le_mul_of_nonneg_left small hvmin.le).trans_lt lower
  have up : |L⁻¹| < vmax := by rw [aa,div_lt_iff₀ ip];exact upper.trans_lt (mul_lt_mul_of_pos_left large hvmax)
  have lt1 : |L⁻¹|/R < 1 := (div_lt_one hR).2 (up.trans radius)
  refine ⟨div_pos (hvmin.trans li) hR,lt1,?_⟩
  rw [norm_mul,Real.norm_eq_abs,abs_of_neg (by linarith : c<0), Real.norm_eq_abs,
    ← div_eq_mul_inv]
  apply (div_lt_iff₀ (sub_pos.mpr lt1)).2
  apply gap.trans_le
  apply mul_le_mul (mul_le_mul_of_nonneg_left li.le hc.le) _ (sub_nonneg.mpr ((div_lt_one hR).2 radius).le) (mul_nonneg hc.le (abs_nonneg _))
  linarith [div_le_div_of_nonneg_right up.le hR.le]

theorem mod_six_margin (L : ℝ) (lo : -1.24067 < L) (hi : L ≤ -1.24066) :
    let c : ℝ := -1.24066419359798525565542786230683028084161371
    0 < |L⁻¹| / 0.81 ∧ |L⁻¹| / 0.81 < 1 ∧
      0.001 * (1-|L⁻¹|/0.81)⁻¹ < ‖c*L⁻¹‖ := by
  apply radius_margin (lo:=1.24065) (hi:=1.24067) (vmin:=0.805) (vmax:=0.807)
  all_goals linarith

end PrimeReciprocal
/-! Kronecker substitution for polynomial identities -/

namespace PrimeReciprocal.Packed

def value {A : Type*} [CommRing A] (x : A) : List ℤ → A
  | [] => 0
  | a::as => (a:A)+x*value x as

def mass : List ℤ → ℤ
  | [] => 0
  | a::as => |a| + mass as

theorem mass_nonneg (a : List ℤ) : 0 ≤ mass a := by
  induction a with
  | nil => rfl
  | cons v vs ih => exact add_nonneg (abs_nonneg v) ih

def plus : List ℤ → List ℤ → List ℤ
  | [],bs => bs
  | a::as,[] => a::as
  | a::as,b::bs => (a+b)::plus as bs

theorem value_plus {A : Type*} [CommRing A] (x : A) (p q : List ℤ) :
    value x (plus p q) = value x p + value x q := by
  induction p generalizing q with
  | nil => simp [plus,value]
  | cons a as ih => cases q <;> simp [plus,value,ih] <;> ring

theorem mass_plus (p q : List ℤ) : mass (plus p q) ≤ mass p + mass q := by
  induction p generalizing q with
  | nil => simp [mass,plus]
  | cons a as ih =>
    cases q with
    | nil => simp [mass,plus]
    | cons b bs =>
      simp only [mass,plus]
      linarith [abs_add_le a b, ih bs]

theorem scale_val {A : Type*} [CommRing A] (x : A) (c : ℤ) (p : List ℤ) :
    value x (p.map (c*·)) = c*value x p := by
  induction p <;> simp_all [value] <;> ring

theorem scale_mass (c : ℤ) (p : List ℤ) : mass (p.map (c*·)) = |c| * mass p := by
  induction p <;> simp_all [mass,abs_mul,mul_add]

def times : List ℤ → List ℤ → List ℤ
  | [],_ => []
  | a::as,bs => plus (bs.map (a*·)) (0::times as bs)

theorem val_times {A : Type*} [CommRing A] (x : A) (p q : List ℤ) :
    value x (times p q) = value x p * value x q := by
  induction p <;> simp_all [times,value,value_plus,scale_val] <;> ring

theorem mass_times (p q : List ℤ) : mass (times p q) ≤ mass p * mass q := by
  induction p with
  | nil => simp [times,mass]
  | cons a as ih =>
    have h := mass_plus (q.map (a*·)) (0::times as q)
    simp only [scale_mass,mass,abs_zero,zero_add] at h
    simpa only [times,mass,add_mul] using h.trans (add_le_add_right ih _)

private theorem coefficient_zero {B a t : ℤ} (large : |a| < B) (eqn : a+B*t = 0) : a=0 := by
  have dvd : B ∣ a := ⟨-t,by linarith⟩
  by_contra h
  have pos : 0<B := (abs_nonneg a).trans_lt large
  have le := Int.le_of_dvd (abs_pos.mpr h) ((dvd_abs B a).mpr dvd)
  omega

private theorem zero_from_pack {A : Type*} [CommRing A] (x : A) (B : ℤ) (p : List ℤ)
    (bound : mass p < B) (packed : value B p = 0) : value x p = 0 := by
  induction p with
  | nil => rfl
  | cons v vs ih =>
    simp only [value,Int.cast_id] at packed
    simp only [mass] at bound
    have h := coefficient_zero (by linarith [mass_nonneg vs] : |v| < B) packed
    have pos : 0<B := by linarith [abs_nonneg v,mass_nonneg vs]
    have t : value B vs = 0 := by simpa [h,pos.ne'] using packed
    simp [value,h,ih (by linarith [abs_nonneg v]) t]

private theorem expansion {A : Type*} [CommRing A] (y : A) (p q target err : List ℤ) :
    value y (plus (times p q) ((plus target err).map ((-1:ℤ)*·))) =
      value y p * value y q - (value y target + value y err) := by
  rw [value_plus,val_times,scale_val,value_plus]
  push_cast
  ring

theorem product_certificate {A : Type*} [CommRing A] (x : A) (B : ℤ) (p q target err : List ℤ)
    (large : mass p*mass q + mass target + mass err < B)
    (packed : value B p * value B q = value B target + value B err) :
    value x p * value x q = value x target + value x err := by
  let delta := plus (times p q) ((plus target err).map ((-1:ℤ)*·))
  have bound : mass delta < B := by
    have h := mass_plus (times p q) ((plus target err).map ((-1:ℤ)*·))
    simp only [scale_mass,abs_neg,abs_one,one_mul] at h
    exact h.trans_lt (by linarith [mass_times p q,mass_plus target err])
  have zero : value B delta = 0 := by rw [show value B delta = _ from expansion B p q target err,packed,sub_self]
  have z := zero_from_pack x B delta bound zero
  rw [show value x delta = _ from expansion x p q target err] at z
  exact sub_eq_zero.mp z

end PrimeReciprocal.Packed
/-! Exact weighted absolute coefficient bounds -/
namespace PrimeReciprocal.Packed

theorem abs_value_bridge (x : ℚ) (v : List ℤ) :
    (Certificate.eval x (v.map Int.natAbs) : ℝ) = value (x:ℝ) (v.map abs) := by
  induction v with
  | nil => simp [Certificate.eval,value]
  | cons a as ih =>
    simp only [List.map_cons,Certificate.eval,value,Rat.cast_add,Rat.cast_natCast,Rat.cast_mul,ih]
    rw [←Int.natCast_natAbs a,Int.cast_natCast]

theorem mass_guard (v : List ℤ) (r d : ℕ) (hd : 0<d) (a b : ℕ) (hb : 0<b)
    (check : (Certificate.scaledEval r d (v.map Int.natAbs)).1*b <
      a*((Certificate.scaledEval r d (v.map Int.natAbs)).2 : ℤ)) :
    value ((r:ℝ)/d) (v.map abs) < (a:ℝ)/b := by
  obtain ⟨pos,id⟩ := Certificate.scaledEval_correct r d hd (v.map Int.natAbs)
  have hc : ((Certificate.scaledEval r d (v.map Int.natAbs)).1:ℚ)*b <
      a*((Certificate.scaledEval r d (v.map Int.natAbs)).2:ℚ) := by exact_mod_cast check
  rw [id] at hc
  push_cast at hc
  have hq : Certificate.eval ((r:ℚ)/d) (v.map Int.natAbs) < (a:ℚ)/b := by
    apply (lt_div_iff₀ (by exact_mod_cast hb)).2
    apply (mul_lt_mul_iff_right₀ (by exact_mod_cast pos : 0 < ((Certificate.scaledEval r d (v.map Int.natAbs)).2:ℚ))).mp
    linarith only [hc]
  have h := (Rat.cast_lt (K:=ℝ)).2 hq
  rw [abs_value_bridge] at h
  push_cast at h
  exact h
end PrimeReciprocal.Packed
/-! Explicit multiplier, residual and coefficient identities -/

namespace PrimeReciprocal.Data6

open Packed

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h0 : List ℤ := [20000000000000000000000000000000000000000000000000000000000000000, -19186716128040294886891442753863394383167725800000000000000000000, -25789224518311351248838825941500532357031003240000000000000000000, 29971128775621975362876322434436712088238474848000000000000000000, -5994225755124395072575264486887342417647694969600000000000000000, -22801154848975120985484947102622531516470461006080000000000000000, 51584290323443378061366720725160579563095363161216000000000000000, -2393847996363407977936484319867550343983139704243200000000000000, -66433654353447310338470881187151183265526745764751360000000000000, 32445156307585106590236080543019102060168752934070272000000000000, 36703343004752203641714134334914479766354839616961945600000000000, -41656133385879018085958237130521990420312753036147589120000000000, -9884421223450777435365824745821973793130686731819442176000000000, 102094712711014844772467898749004999597019765654493680435200000000, -67823764917600086016571550556369684415951895616588694487040000000, -175551714300081818953247914744582716075447968358731469422592000000, 241859490449832126505879640282995341958771864994393575548518400000, 67137915976659918362083638165746385105832863246864340557496320000, -413672671840122776663692899853358674678653852130879981644939264000, 415934056325704463158487877610290758903898347342209919515675852800, 201126269263667104861987298829756048333168882896952571363527229440, -897059446154374215603321383561705465279690865054779261306837925888, 494523696353405141500507302810096542780746453302869482464354081177, 658319191154861018735864750983157785278657566598190218587299884565, -1062018888766203415414797919539980434279702612742400798413647717072, 235204372298440762825729364098113432292568085889926361649197811445, 1135078925767227565018180818580893187925113178858149313733180640105, -1169279274074434139754608717465171965642994832903213434502854939698, -913715715210194577923819584976068665343363919552611974404991895487, 1929682240890023801240390653348504160264173246599723432469778204934, 417479472086154826442342038574066483401710317334860486706853760018, -3232111363830955065297558029258054086724099995858255407166737468639]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h32 : List ℤ := [2296474372293688107956251121820014429904608663487903423004694556979, 3372568979193046821675649838977997033992084248479956309092703501443, -7817240165967476547333973371621606863729716805868456591472327485847, 2107204069461029452226644726482982818206281504012096607648266227255, 10137495858915391741398076599992427116540021346746890750273142686500, -12748057960002087483053705068932779585547208822925987095298293788796, -1134616521655864365434135718404240515485453551660474701692290093221, 18524254209900145164415282098344750894470507075836202249499396101587, -16858192385880099244439371001279165174447948660352304372196577726427, -9406897941360781524072299788908997045986362385130835168992229326386, 28556030697457810484119882889829413107810856316390759804741047952423, -9129627271047705398219372864805226538540947481213196187285288588685, -27256846195909377998216571618891029212374336077918291085122335269471, 28961095725147920328946348742874066585061439796211283800264676861504, 18629998855948303828628133399760891646456429945563807600684309051372, -57938930801522167755242158851442124152034416089181156534514697337636, 10909490178716136100683413069270091905946984812269135316271960359979, 90370246571987569171692032204915714574931945613278691905220706720635, -96697265304101940195103582190378412246737691287654482712529862854719, -54697938758371033739476449227147248787859186486262934513461585763869, 207502824806196660753036960058490080091601924750266133365978210057598, -128897362827586268979279032542149599494896118726398620184862944394130, -183648547365244132764408926717937515015007309434618576959559100495917, 368145878270861234424741558463797640726033458265726329399690567616044, -91292080041008169778942545930537183552052037430097721075925599397892, -403502212937001836779883877006598095416732213886793068125307873680893, 471560813146848038773771602978756008896040860746097410848491399481458, 108836271202862101281029116224397154204739437622989272118015473437259, -680641861225033124179815093202357437801120426375977389312134030178671, 356203061561830970163918557120879408323102472934557237308083383968350, 658434428824213241737214333514791545821546362233930096019391700007559, -915278129025262179576007302337122500667545302472058236721023020080271]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h64 : List ℤ := [-356253018456947020289662587141325910256551496008430998024362495574090, 1693440646325081191368817640288616550387472129177651566082883761539406, -828716178859638306815028490649260947448464655336250863906710719604062, -2045208612385286507684926455897602342206570419867569532985644790690450, 3279227645609172932215741048638033851627864952824789231477264343277068, 106379313495557854945695062890602256452687326738058346144866022446444, -5137785450876118380099010659196793757481026948073731553793336470007464, 4827728072235095588749610067055935180027026087744952766045548042378776, 2703126923436015797816378250193913455778783687487012267049932028192023, -9301648995526772084342123999392175943327642185233729561809434024448899, 4880713885250007185596191575201660740154797063038684901152284175608104, 8040149449799697544954151761809994547066111583859016177177356797630960, -13002834196490067134766111375802362766818001525033035167434697988110654, -89450103548004429687433543693085701843772794288136514026673516972260, 16800840885716032564075739642225079099901234049243418563490240718107070, -11866917033500068129446977373666706934494724313845712902090663756417680, -15067869913741587780546133670397302608369170270964218142507629284192330, 28327629613463322003357876797473784360671906519511816518407286550162866, 1788073221248086839533510306968839181723681710717461116283469073933224, -46429693152453995566024148055592757783760805891838078943012430034060985, 37462000744337003606164367760259296085996986182919340715145489682448319, 39403217063574990524943145504180252689876071453747743623966157044310841, -95646495242719612145523740852612813444747599405831424342105239445732990, 31486450236858528286304816112435992403729583492279879620938486859328129, 112200265096567825895267782585497298158459565895677050480102790773831168, -151769061188814493476686001845195554296311480933355713263343715982404053, -16742057140426818324423820575305882391272353898089138971811237935645575, 222503238456906205712876207734959380022515400244683435821952416149637092, -172199461143117022636577344589452154798176981373348471503821970094134781, -148379408567073901717317757154923046381989018868258964848306392680782891, 344834097974648748460200289213372446570966249335598261337041197302074034, -67844908213821327066957786791374233186503159859729738829322577949476973]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h96 : List ℤ := [-415642057589145889551655978360211150358120057893329160664245553817209466, 396852434335232386913205873089315198880775340621350541608426135288277847, 311640314236440924978856693330198316849822436624673127334884623567167375, -841297571416032407853445341367600950310927927391875375545214777513706819, 205323246446827061973988233556765236037871850990800237991727548062414512, 1143641944122018353903423743443931063098718824864368701833596891060759221, -1349430024481888767185816407078434494100487901086184319949111821285116269, -521990532152092754907702776535271132358886690727504634056647698999997798, 2532578976873564954730547650579867233342005775246125985560152350010929829, -1604825536469396075525643837840537040740746467682413464171021913177253583, -2163068356389545121994816363844985105444441711735230308952130294050594984, 4254656091153348307594205256986075889992437328228830383111667591506705479, -832600545965575950852573983598467387082086319076273001255672900546899533, -5045690630447378877641607999292349573836926570137838109529350576797214394, 5357147992264383976926368766810015446771538380164324149054565056893001470, 2383451138490096394030957359857657731825139670295084980979112234551702676, -9038641525099045669468042439016175492872151779612356899480395839705617948, 3620384492481770370234948106609434778766376366097543018635156301509771978, 9961472430531556840836074788598578165422566320285659260863885122143220270, -12836966344656457710440451449200264324561320146631819790633572309664445544, -4808880898315644876144945836361345470925527118764196587973537924909325894, 23547022951542846187883792851448618047198339556279554689990024996779106529, -12714086355868590345060953132482022906225356420678995446184192385216501389, -25041456319280362027646467341948944253693295605064945521704906783862056020, 42178394438572294826513417918974062236759414433048353165355198680604146974, -1158623564965699965555329074373608627751904501510992424847105247980409859, -61256019386316343697320580354509797391437307621763268723924143100564466309, 58025975539210255967674815589882556215050999337482354210448094018812471256, 34177039014283587639410480840846307894415532588972888680568335830341356742, -111194984323910685393600783131056502618099773390900758454433207519861500189, 49804042842780342634550075125636025223429764670962921014819350569922970311, 108716021665192272789615976746086794168124953236798019545133626931206891304]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h128 : List ℤ := [-156221769649898469130535065402636626600662986977467413118562611649029501889, -23526140207372617665566974206768964882239066126178597576042448244423658155, 233455906765859582906449949314993564306598180826672374025429860162943413536, -146815605255930828644210089102492386356548744277973141072248387712578554148, -223107157610072840094682231924591292339201903527169972054002373209883912783, 394911912934069621338554077297036620481403099150332426460375913964455339974, 11572656060731790779147493960653751995313800716398182536863707362166262945, -611170315102837208695727408380939780630701531319743655092556867984745497805, 518137807562829485486678925229421533839377939127021015830901398396329030778, 461192052924638225969987715744270974159087007792322112993589385318555470837, -1193807021314199992309529032145029341974969314479324353212921468173285836709, 409214234933570681836021079381580867329531827949384177257394639748208230214, 1356903812155665782834460240657541067297173024424696619580222086478525256701, -1803435284519760615092694174655138941856327157444031124990195871313444794113, -304378255861221452540969818494845851439403681347091919316939441915077073313, 2757176735328864788768578933533408773154966613844800294556292272801552731661, -1914717255962690118005012567443198764145687271339078109559993388221258080050, -2188416652429500659499426538026827209614862938444938968379956362932294197342, 4388418258904815259758643321337188027752451202732114092196760976511718109517, -436534745220676899972719153825992123555323881285112601783564494205545989520, -5852889974683829286195957989809469498690205256033874400844890408854311013753, 5255921231463822776499305995291368580254594862210078207257823958386798987267, 4374616266133420622234637451247315164765251714061245242619670636594705684463, -11455124816228853728604554795264322089848841965811545062381557766294942348063, 3128006984362516166244740625482034266318728413465343658855647128345893970058, 14561715762572227233462115873854983531132153947688624710942100060565075251914, -17603642110864056549107580655483518097447138692983443053072368612221940871594, -5877776377699213913401079651921034480771652242719456414334295902199919440056, 31164632690655434342051486131583594477709684410904245669580109883689852358161, -19515204103776791914771367388466208349855006849973329820457258455662465948111, -27079460237368593977817311461252441807373441748408490382523043197429717274824, 51319258040461491379465658036968801154200105467689347557852746226908354685304]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h160 : List ℤ := [-6669778959297068241981209122127367899896714220271704556138314050467912818968, -65291940286662917219521824655546139441019526254848311510967329784114982723230, 63367997705689319729626646642125561988114443423076500958172315020678850983028, 38750071384526717454716973628394745270766375587035395003219425840542089948522, -119555533647897796279360820524679883915408866083479003624211925044359487038755, 40541892878790468646498239607412164864380472043360089403145421353716149686687, 139530425767004180616051659607068981901191480327332198546697057544991634861994, -172551170231710668358341875976139623980939057056051764190974593547112284283244, -63758886574186645070479721179350219263961860249622769088658742832868673207724, 311539666785647590509261194931920054192159928468804473278639294456799270163383, -173818856482758434237794609725053161349029845543534038036952622660859829729421, -311990199530811249282333636974733634011803346443376608170641589657913518249258, 534425347572923619792116009637565040591969151576403915778562104386164342463307, -19558872092427710552502712929274279313913327911036317860012061974594631686675, -756637292845903552468095936849392798642522223649496085150488640617091352579707, 698049128151436870147651193439316057106102639929564631111878139819648178426951, 458901686801195655681101214564529416241569266790958977945986409642062410589915, -1374247044167893840736078291139248423927689164740778912495367519501737876927007, 527212604351627140746363717833909830164590707866511610494116507939212451745913, 1469712751181499026070550188692386882971150399391088871275798373047304465272965, -1940889314200774152271918616566366413386335910797856095896480952998438529264813, -486733133675180634164868869253595601212397574067041148793624437860077623268737, 3146151072738347392033173883763736503879332226117664977093602193924395992154867, -1848069664625946002868403610499240983136514629545724634755802140714291899735721, -3069354298566235862772947064219124710629870649609763970746710527632243107075613, 5269693229810491564425579445866319159846761822516052691943879446556068201483814, 93097669924069631052151929751925120060351528271646383929861510985928778572134, -7908847971144228627909593828037142432095452887361531493950974456540937276399731, 6760277413327687826032887831392466375010880512289234477104671437502033740376570, 5707815569461191034479512205139533589107848182764661061681002024356311517912113, -14935651619246619665972962106109605598147716891665160876415661232536364417935704, 4943584468788479475721351712614686762812299759556231205065451947378358796777814]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h192 : List ℤ := [17056978175430328507505576173918801556263285368997010955289847957957514913842498, -21892532051269706374072055740500813255037858231312485712210164698112088205454497, -5159909168401185962024144600053161422521068059821904585972132699399068395586794, 35051432103057064625236855540884908325586743557023601314881941074666909423016742, -22138786552892587081672249243304623520139684505382336546984765769138023797539564, -30797259638827010072278262809711263274660878290240002518022487405532618525450610, 56406323347350463868826033550778144277174670024356496067701561372375876896953091, -2221304525771075592763816002441280240222909773028104632583296273108745553896361, -79200981236294409395486036460860166446861193379268759776192129366624697899930603, 68417618832061867383197169183243169628955258618069855780362476831684504444316311, 59001213480971294029048069708239817125942828912290835690341357147558500652882834, -150676281789043786823134894413292221989727083428230933679284365812131607910769530, 41989624806815879373415067752223300624100943555967891348080006692883085017661435, 185878177324399886024727289801867797377703620168355922894757037703152791553782688, -224260727478108839372416194054685847431887717568439207892716184652107419578140853, -74240941207627561355588976907631325420563209528499642608307023944592495629113765, 389847252957702874679332923564114706216328244158172515018667547943398166143503048, -234627309537647731011105110992372804027371278912999493778883433282238647926404090, -351173823011422507886590846782214547574415911249556690966566339286735897805818278, 633863803374542123830634500624745035910792738507748116187701737017854404181033202, -44582280609100678873244817925369634961695138730510073946622413640981629463436100, -853299420263289024812153397649027163300742127503802097544735841802525594250834859, 772059629306750150393503029265774865012587015237442582666344724840302507462211074, 569480191284315947075520605445634290422493054618212114755533673309709777027863385, -1567020212427602128993384583498209656732461772901943731799232568482270024002166861, 471429921306326802663241853825462242050571729605423252982053415763543138802228906, 1879333726165184278259890652526979734397663577280839344592629660352194980141605551, -2257781226864831590787365542326299286999333799238386611428214640772234642555944621, -848514515699306231860433132315754103065572633193810305115867777630273835853746828, 4044374556950208790534065576737544482625712184716265758004461695802975551691938355, -2245452300434813701233521913551038427091354046520221549570749087105543617083328651, -3969055894495567088999732274333192475281086816453179354004228256040533520058378230]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h224 : List ℤ := [6736460556715900393331342777373345175046246689898847808257201671153113843140606924, -142447039239144164423518784192654615144361454908824915974580375581937277449892371, -9553882896894425815941169230041965832919091248955134181790047921949596365697915080, 8476429241753520909575611643277606478076179058695866380788896326669828038323999786, 6275838272207579037009729973185481422649869940715515601886243810161647175051902245, -17319828859100049570483191104162109958479788251187318510757306686352591534801352678, 5733552506518202531560467907199995829302393733303561176955133434634775400890361195, 19679689364834073889559435397021797304354011438828461449200999894103404377568240131, -24453058746878744448298000723439990568346943149228403367444048880934045154691113826, -7838246292130424550354690638315435393792347448566822639485111695545008705281190393, 41587820512431479551649573624309194817508231482745406306280121512169751076126877027, -23231464530913797201774909778179902583480433375822388792966063272264184777741284083, -41044432586307731913735116079648670732827291484828367615529857387000801124644346325, 68631227110339972574410163626929129313216654136800386304873249853430782478460999670, 1548467183772030512944861463781533307223923437476124394953204225387288066350790708, -101801265292585039411411949380589110412968789535207553810214611033292030676672394424, 85879539808030256746999207180563131487529728581117691653232756312696790205474725783, 73399036476729361349337246220573206625348309421272002711804959470534866268585714655, -188020637339420142020976250685940934760407725456193447312922980756737309955507914851, 57599528826037697041747055153829763874774638695054297021194520001802441889988606597, 219059767896789282842630002814613415611887768196941334051149992643005986961347391522, -269851450385374436763368989422351326636027786779475824953756758066588694494794106489, -81004706348329667180963063508864520037116208433083678502231885320110460659129308965, 450523919256495848286168630050071113049165038531275704628199917535551636420016463450, -262733161157255728171727107073477217175404121435632350110114946001805347182718640163, -421283515442461781207208675842659994551814893617540722013802538536057398297677920485, 725155693074563333113379094733351065280970380922487073747539544741024068352675749855, 1913674831333384145924574608711578437643147691682238100835228244869081400060329209, -1048562622602194085942257235312943505930473930693294296872439784303800234134272762769, 877046261042492688023792212972023274918880054061986063550146374441519507509797830543, 786084316419130704904923049910936097476684660564030746656776356084823481714077337444, -1949820437568962286770536906859300501023406153936836014882368459291224387623917564456]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h256 : List ℤ := [525504029955151309243425502060616664506485421650006174576403592675058652085219860048, 2387227943125960184448003149778453872758347935576032183338042778655174952567823491096, -2828863484975790382313115860336056328426863108241360265776963514889371945070497320030, -1000721137983638074875097472763539055170121538752619488467033257010069690521648922993, 4934579096593791359171373164266536304960326712560812031954656269680630862379153352450, -2817905941669699897959416284839618348302644936609377169112246074454324037960623991016, -4622501016389695504764142619746185140122225639714628650294840243835737052008848609767, 7941633513578893193532339686080488270277323018571929722444862790186659087064550858152, -149870259182903979534390676286682594256939676314705484795779689200709839594744333932, -11158072990948430110172420742981290107488961395330970817126607054460122287616370438616, 9547329037207733129520660736543036361367002399928709601636579981845962804006214802335, 7979143775703018286529644080760350587308777568097679616029241749476078893700145270753, -20364378328673886805029291134047621874531499072910545550644337231337126315457706627414, 5529957584613975798011493310061877468511231916440518921816167226455634938169553950985, 24849656369246017437766294309646342034065661018327723140646119505663999489896518087980, -29049791157551466143521437710668550331871140206797223950438397829619970512106693176343, -11452146001189973332598320867794694294104417099311105148618234682402965130562896616014, 52098726199844547623651085943072522305259995470235339194405978364978310386568265463684, -28155344309776671980157450499118358403321424083469861918270175535952147915814617153194, -51259519204921897051973725218383922642010722002036162439459034000724187879514920042039, 84926357329614343250072943636467975794420518308179381805736166135415643667468464105198, 541863904707533829944975650573555697551234150245478263126409644509396914171105331951, -122198444513328976742600038715934383145443988884196101154853105643976120584119171261126, 103803650554617294140221143871016707602390607951280020517873170959267622181357058854606, 85784629032372252093828732722800854949119886249020064502595159951259234935253527400198, -220390066977033693050575931395789842419512365519373523396066010585346430142408410987793, 63482126766436326515039221570830857269617541916190692807190620364149250958590074384795, 261096846859749605104458389510278805174007381293496958521993401504687253865394072676484, -309417536999933755536894474568033228548177468008968011402920340006540193171156197472742, -115817062289728565315777038450500221942720884450639669490009141440086649719959105584890, 543103767447928804569855145975746327703470997707767344837480662107936284010922864364080, -289733000595345421126180677772849930508707254950722998103897251865612775669686550433463]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h288 : List ℤ := [-542571827249984936368396543278615760232240514781296658082993883931671911461886750862070, 882271879971213036256099855114431305014337616319750504431525062470259247562255710316815, 34371843229750300427935563491692880708207526465337441729823790366624018635534400596314, -1310056053171780731853142068618641900949462034715178341845183349620616740806849709526511, 1076972452462992600678214826395987063805149104565089645531588392109787813822270336562501, 964835603997750690236250669318383299798163223841866202215969814103584711197411294483568, -2380041216091701756673922137887315406493786687274148249818266420671358061861992980221819, 657962291266722863985973419428441399506539005692495769607115562694349746405370052250065, 2842456103989049990185193229870243132643856159406650371682893533485253507436787157550645, -3359094458900482386149457970224265141520835210453666675255717342535020740625960387625740, -1207685130073016756080452833463681018868477352531691988495550074030396388979086618012947, 5810946350383880853593386280345556907268998229799122732314340394373116125684633841257046, -3162562143925222858371575437647132357782826180853502051793102838653609746481757884151055, -5664400551317641389293357633735327030611167592699822766270337796345678160426626487584878, 9295771474819456057983679068920326839859762565270832457494630423066312620662913642365988, 345187585838209943341379076093953905364816236561484949500465208138394387856751568772110, -13720665431448211774293182601891476583927395639114586403228967840548477805549102266765776, 11112424557428599308480453736442219782035482341025780078082300449782828936854921586998806, 10450401457123169677047770369115159114284692581214362408408168262761309510517128188967598, -25036746467301880174451665444034889526627111771863364448500193636283394144581764776227268, 6291127142037681851380803847521026862048168343117753031822323151946785147610255114333336, 30827845945235070715653806323215901990658849034506624179906798867978183923007499337595303, -35557459292432818886886758731330645012119641449701704234486437542820077263358207576096145, -13860141883655539440032972974794217514347465215914900635791602944489442694209145659684900, 62925667872755136272622024719692605975028764813403054774521863355994309381632457634646849, -33902787701920321643344537530860123839759851813195748272517277257390757597603731809416425, -61114443577056727794856528116199467005007173003744716805696054212523257689204463847640888, 100258912764525583351893352103312768761923455322320213963039201807070442601309657845273775, 2585049259775214823370035233057206908408405359810522228834564414185473658508838405587970, -145561076626379171063084965648927955737911862498907905550941028521487164200879536013812753, 118773764674708719058894187514854455097689751516747908009635009105038145752576040965265150, 109136962789580205751667093337256310821623922745036534026414329202847937859808317799302913]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h320 : List ℤ := [-262926448669980452159543811655296704190050222626046048850806398997276789590426614868001981, 64395393232172839754727927648468472850167575638368179178227238386901332015252878481546939, 325721067044652855018687813861344126793103006638931752217887147228661796606187480629336274, -369986588496853240409884333353468776095840267650503527396751667206184964552424425967635958, -156365724301444787594800022185116245230489851017322246028182980663377260354638091945477553, 669277068550198254818119920974425939926629449114999241621335201572991730731635871895239823, -347189457314569506098829769810886060821182152919018514436096294985539134479917725630715234, -668129970114411394035654883167561696425746915086666350195301618626899912174205462621057973, 1072373437017508623443003378694617741385856512779418834851129433138981077550271702209775686, 42244723991313958035818616833873312510291437750624261658340796046891643277044530596747537, -1573505885631953191805271796678979643435272562355109754977043080554852378192223844467005248, 1278810411491415766401600086260058981693582804201519626919646623580345584882938305225574631, 1165706119589387003659595890024958545684177427375448179958481238255014099173531843809082531, -2815507513571932996177050121240304374389080174035582347240565923877022424628684372763475186, 707847951561117238458192421056552383251934736124248235513743637055870699904058055802921420, 3439762449585778945555006363047538116288262774244841127121167304502642772549313332276709630, -3915398613407892796614566904802984556841262319508660401490133775263238213613053606231950118, -1649229647400273589336368460191596564860493856172845215799249885311637452630707335037209878, 7040828250671329038588279769734835446565162116806763494196938746324782681419000507812152988, -3581026511265792284192653090537201111007722910345834150744720807007453926624717970540633138, -7140843905228816565938451694697803199769284186997733373707500733295582107784646992910887824, 11263332409130096078668655388826760546436487063102999806048984793810678270874404861407219229, 710018121235832587230895171559031133574978412914282933930660831255328080939607623333283563, -16878832042805543013715852217262104788565993929613152539727584149073712493996651401582306614, 13421409562427094331879080736651759069866760703264266735437603736211585086611877937866243066, 12818662074487872458304983494547434374516988082010511267820397151600041012376124997117439365, -30244416692939328119622494793552893298159280164418410062188285578469080452234890481278115161, 7408702276712216398242141166575545505006820526328926352122244673560454141377303728118063706, 37034071060489482908059581034007176841010182967787987593785042629515845890676377660862782142, -42046379663009138713352462413141406967597980249212931363716942558368485892785649867421965732, -17422520351617994310468287105589080097653696410001921976517883038115253021940707987166018486]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h : List ℤ := h0 ++ h32 ++ h64 ++ h96 ++ h128 ++ h160 ++ h192 ++ h224 ++ h256 ++ h288 ++ h320

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res0 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, -4, 0, -3, -4, 0, -1, -1, -3, 0]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res32 : List ℤ := [-1, -4, -3, 0, 0, -2, -1, -4, -3, -3, 0, -1, -4, 0, -4, 0, -3, -2, -3, -2, -2, 0, -1, -1, -3, -2, 0, -1, -4, -4, -1, 0]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res64 : List ℤ := [-4, 0, -4, 0, 0, 0, -2, -4, -1, -2, 0, 0, -4, -2, 0, -2, 0, -4, -4, -1, -4, -3, -1, -2, -2, -3, -4, -2, -3, -4, -2, -1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res96 : List ℤ := [-3, 0, -3, -4, -2, -3, -2, -2, -3, 0, -4, -3, 0, -4, 0, -2, -4, -4, -4, -4, 0, -1, -4, 0, -4, -1, 0, -2, -4, -3, 0, -4]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res128 : List ℤ := [-1, -4, -2, 0, -1, -3, 0, -1, -3, 0, -3, -1, -2, -1, -4, -3, -1, -3, -2, -2, -3, -4, -3, 0, -4, -2, -2, -2, -3, 0, 0, -4]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res160 : List ℤ := [0, -4, -4, -2, -3, 0, 0, -4, -2, -1, 0, -2, -1, -4, -1, -4, -3, -2, -1, -2, -1, 0, -1, -4, -3, -3, -3, -2, -2, -1, -1, -3]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res192 : List ℤ := [-3, -4, -4, -4, -4, 0, -3, -2, -1, -2, -4, -2, -1, -1, 0, -1, -1, -3, -3, -3, -1, 0, -4, -3, 0, 0, -1, 0, -2, -3, -4, 0]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res224 : List ℤ := [0, -1, -1, -1, -4, -4, -3, -4, 0, -3, 0, -3, -2, -4, 0, -2, -3, -2, -3, -4, -2, -3, -4, -2, -3, 0, -3, -2, -1, -2, -2, 0]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res256 : List ℤ := [-2, -2, 0, -1, -1, -3, -4, -2, -4, -2, -3, -4, 0, -1, -1, -2, -4, -4, 0, -3, -3, -2, -4, 0, -4, -1, 0, -4, -2, -2, -2, -1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res288 : List ℤ := [-3, 0, -4, -1, 0, -4, -1, 0, -1, -1, 0, 0, -1, -1, -3, -1, -1, -3, -1, -3, -3, -4, -3, -1, -4, -3, -3, -2, 0, -1, -1, 0]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res320 : List ℤ := [-1, -4, -4, -2, -1, 0, -4, -1, -1, -2, -2, -1, -4, -4, -4, 0, -4, -2, 0, 0, -2, -3, -2, -2, 0, -3, -2, 0, -2, -2, -4, -374839511859009933515123116759358342603367106960376707789243249757536566237358329270414190186]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res352 : List ℤ := [-633168191096365855503501487735052367876967097469304484590940683738423096377747563131398278788, -476278228676110566889400437881271388386416278855076134854243589164214371418268037099721063032, -837852622377573670315259968167257822030276953557500335713532409624725977390924407549727162520, -1359378675102670394354253935276971243501393753405375292882953247675385580688422761912421024456, -1446812874588353781184523982619051370151178959719425656971778211410554158837896562857492294640, -1374426133513815267418938133751543741827035114950024037755877138506877770206418092572046806502, -1914227393503818718096052118771253790881592497683292477222772507621767631616346077621886203052, -2156271224973823911276851902434849392995845190868853762386318160890730569970619223951805898024, -2229135892157519310539639296020461017920167475269803778810133075817427652328261933396230617050, -3023177149800427816402086094818184624214862469229083733416998205789061688527823329084207205730, -2990655595581807742319508629305413092775541338033541642452543944617870668077169894633844104724, -2933902022261730699808909556086383746280439449786368935988153061596607009581623124995578043540, -3778664396182498001091581398895430794884576857785948922759479009997886699195180225266427697998, -3740424671265140513074554970702300161182344227419992928738369350674580400142581793725726631496, -4067062819368312932166432101668873242240160579834911807738399670712042511737111959317741331882, -4742200955448503519726839336471792468607303973447095682757676318203748247473128964673735388246, -4750644603670858917299514955988356686662136696733718555319777393846983961770753393367593055892, -5430655664968048699106335561820103934221223234612720363286703236777048765332430557392195313516, -5737288781173281330152665221290796929907317797037145810297505766739150445249119728589320157130, -5104324879099888291370484061657297737568644949703396224098257612676196162997726831363119910488, -6252911043394189065129247425589381099820383896351651487570812016647175163491745236567265348548, -6933936964851697346745795623449046240445866420657566003530727432267278447059741529733723928062, -7114036519263918861023933617061073014860852795803620448069946493571296558619665876565806039098, -7183140479123618713368542607178997135913722210245235961538139658970525485814346594960504936440, -7464544855387592765294590427593502177235637525532106721690253969714582868876347780129993391814, -8182149517363514242106514871816110152865398063051972856616287994076093656319440759794446508010, -7916673908320307604315595705025216370358754290580417150635801267874635986407803774838603654974, -7711334102659808018261618095124551016801793169281378099253271935754913152566506766522436591740, -8872664058943388258206555958667205127769206136742519166725614894705252501583197077884104522940, -9226876371801320828031192331785870879524382218603860906503954397885736399611826471520929073712, -8462823201742779622380166123718534222400509155795333811958242010505488576459610368765146707162, -10256797478181146039533458181784523049841442031457929719395328960506317137835288299987554915314]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res384 : List ℤ := [-10727407619592736683915005218807357050534042352046400845189986112075049552410051350240578945946, -10159059083093721428111369168318546230329359068310609415556183932135502286028899244299981754256, -11166158168754913726347287287310959993872410132409297458770378820671572382284132939349611454630, -11726616524397666562602915795837836664308359027941145453611138992825214104585007726041782319968, -11759486506802750695785310854626094674383000770405638202989343393967068868027075948243118611000, -11976544724882114432204044435568305728808909934660634615485813221272144832991993726614737296710, -12796239429322273231679439295386128181875875891768249230970396480185720726203183424857543090086, -13442393219583890991310124847451555273522070890965077370092104025290943755741412564645733086230, -13067089249192503623663439334942166896327010344212448575935174096348868922139232757102534239772, -13658940600914012911784604326888143850571662036122890620053467330754375710727739879812133255608, -14449545708218183940621762698541252471013564773928754989301250995789212942603817571163425586864, -13976231344563125567928474271579767425891124901931077400987999537886349199741484406579464610432, -13994288449805615327322536009187920908626843397205875913041590582666359982667612452360238414732, -15713136453002829909060623990346298199018388970410711071327835679870880764011639637471982887162, -15425033622083620323254342556369866101793280985508145106481672903331683167000608274251814116118, -14405706614681328778813541964826483766750550551980189461323455201504160381581061789798551399714, -16435905390420753432338347498207957112952385982248544262901539572244959033424865524899392563040, -17224775338662187948013904486119815154183748243078866602867756424742328766609263305841721453248, -16645855858760883827786231210836028333403421420082786803591888302091496458335616460330866276432, -17356230746240326409097111368529154112778520355603356232463284706645942842203076463201603048778, -18184640977461638596325913932929503449841886002063648202911611240747268486456893546283159868198, -17963431346277284435848606831710301814131254859812695493176378764615388928363403315420470527320, -17863156767052731087490197036351007713570841627951451105654703444367525064554287267896246308906, -18866077120603435863132174485174231519660600305782304844154045593509461559401128447554735620052, -19660322482500476938170558168510476703759274901125704667219242699099810368249552630466562234078, -19799237419000195480279645514561629372346484763311664174132022264804026042606351572417980588392, -19593069297425412824330933131535032018480293734358655705771035898022589728428952719628596050388, -20167835797990557602335534214353937147232289340851058180119832635360858146192519184197041988946, -20577813102027206418426088178968505416551635555444682408088845387021266581980870883307737209106, -20905859373520441234609524182899117280180882832190589014349905845284008474304345843777581525318, -20939390354547393433487413931497042673178821842315161717847532288187871952453079168017830851040, -21942407074276078564348460575906734161048383007448588884705769606592202260492504154063025822046]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res416 : List ℤ := [-22844004387759745142948748792394750511603776928616669119911914994899388027656240725460701673670, -22892280228124948132587576726684846194148561970951070433672353906994946701911287505230450480204, -23508362503649675800443030698092879492937658350591532232572861141577896383319465039916526062696, -24268394317166142170434174655734732112061964437168461940438549817628491169597868988888419776608, -24840716274281748554719985652661165255487782459933285715739508450380693650490132467625602223436, -24765690456245545452855589313545198460098353662696327191114424600525293965155761655535717437530, -25209695230136280830490897020503197674572439752827617801971769901068805338141126111519368828774, -25690390730248819565609036606610163560245502274711355473374819435157700452662951376665350599000, -25697123018447476456641280508495255137737456244385571422076049040814199456090034273966002046002, -26651388437593692209744509437508761734400130491766145330678454921618200604909558597840184859764, -26735748178309813498724206796540538572341414243302646933404104817374684572877818300303153237810, -26793352778957578414008918243396961928899529315923739020884366124416030659251316181700355717050, -27523560457519323626724462564362493846011596327923783301552418641532046741619330224171356313562, -28777632860295886011115569778913863543281662894566715432063920075345865437163417344475976141100, -28611792635750697436007772167897748260045399050425350878467592880757544230293212001088033052792, -28306634527411369832275444901926898414337269627766832776355916790136447884122236469394677486344, -29556704752772268038164622282670444613322905702475057915939285201680783477914287650666538784400, -29528496918702116017536310985293132080090804766143132908845988570504589407959815935186743779718, -29264802760493590941808353741251686013335055986587009098814190897129005385481778837198976389544, -30429149645274805659454721961765272104973568205144121279668948874993292154528047624898159330120, -30416327226072127894482903001958557706012667745782154530573130746854133218214582632913415177030, -31163058281600415069559520243110609210137896490994658222884276865301903985609170086261278889440, -31747608592536731644449655194590386976208208999659098462634512519365606802443347013020910553044, -31228212359491219307331914000577725691994011532468479467496749206624885067514458604200127949150, -32484653050376660371688853441338122309012798329561116819475052501214219857645051105242681400312, -33515091374854338189507557951315682440534366952158925411726122533628216786065638396801413079178, -33386001707522449388097147011233879369977028354807917435855302486305321973868511454956834587358, -33223828074393031286854036190950200940793664993405362055228818206285969483854860561073885963718, -34143327070309551945040385067602142663342268926772682670390103048874511306135536365714058787574, -34194607542348778213383236041341822265646264864120074526624212467122887478932247649795415348612, -36139508883290913558984371638399252598374884205615949502056536151743893895736814684413273292928, -36364271263300873324380159496311439906975121823081875888250395120799371924983847707650771229162]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res448 : List ℤ := [-35033675645600078067921602200366459947808718115375101545579870110779044924781849056895229107740, -36741953985968739426055696730104505879799873149260629743034545695893731541473728487226199456546, -37803498875321751609346269877279401231905221862171990328377576187908970453843378226137997122034, -36400752265957612908207166869490287394059168187585197753425864700107381449290002927764037129392, -37118011553601662301323270607453847672611984325383692805236161196304632921299583618134434471292, -39127639889836403102105644628958775913315606961632172948006199612045066715260587817618808760898, -38789730627488279877882941514496159899568753726609855374416587874317547226848244880980286985692, -38295465620768580108149179412226355358509218160815994131473190037328012858428691066534431821100, -40105874183783902152042494490919775896449408883426184239996442956769879637780532603467744431212, -39872160682484181368777931389162708796920239615908573601441563623187989727509509912863717148342, -38527074269929061806537242009919488658519217659933294406077786791703473388103229189934393648510, -40755543500892423538813686882660710344494372864216843430029900873382185802516565610923432206588, -41841403140802835864470885193047129904446136654156259813393454005886548068088820750422456821578, -41180206804809124177898112808908240371999439673882932353097363303297444023539535235076263193276, -41681413827221495331270046965554578946616010791398659283306738373638271030417860006562890440240, -42804371456484119051537284617641548888845584079044648331123878982077535050728380470115765407806, -43988781585805522943830600289975651371469412120168502666705487116857175769677708280773048052140, -43620742840190057921005415365662010632754630423060568088364313408634008697885441353001728393188, -43135049167991443611254096197836345369191262714756847282221382659085930857524164040448832679896, -44677324209685957996366774802550817162803375445933656056255223483239240915625432827713242803788, -45114185691189598675555157461977224563911289661411612255447002073920225777324322781862629617956, -45083377033090104581058516453678833815690881634484212951641378032563864290578943635000729817034, -45685470347206014991178914761224815229422086314085910247878460531858137925129345209190353881418, -45816827362234912271928962924240909693285034307183405198032710040910062925536781735626213313144, -45442793069867585676743724455595667554533179499272854700365445054746897741015451658010330386722, -46622877733726911604592645080994847500102547239383455834543379953131547513179268181656105133756, -47358459772402470179120269978149787150422459664351503387237386463508813033182932595927645599038, -47593825329404240646698522162344793544787367520642124721631740669052428532651377907310407646774, -47540050562020363670923994754479622406310948057643482341564862403069935552179398063691235820784, -48296951142517015486964102611575459777066301956822045983224638842784558076075632014513663361250, -48934861436527971456655723378413975414399683739082508766289733694144000841150067374677945481306, -48958831585780224284145488141938799626945433037185655652792967995802967884359135707888973286068]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res480 : List ℤ := [-48921172008927046339507512605390031270486835562409780287760359203703118228814729082310410935660, -49523337537125399068063768650378564254863992175624783134994551885445205697998942080717223070238, -49664568399023703504811740851441756715764863563667299868471702994118281130802045495714522554106, -50178995981383074455895270918641165333599158133415555737015797151001602832543727591705412788670, -52248319679569451231121235543714065455403546979848138256183665738115520836698025687062285385366, -52753233656466530167874301044540162091642618590618776754641984412614855575519919652548429893370, -51005884544679056871513468375119672945256169661018473732314451431124289009606580792686527118176, -52967635544400637940375825214105109270297601487838450743040322002278056793820605349578847607386, -55009556999462524574370178033156582095982268162486188751668987533814307145272409271437995548432, -54815589280666997525216556097034092504942188537925497618549123052592165360684282434242144515968, -55204166506445363565791527203515796714139705637509810343641067306461175778747760173917713572064, -56653184060362475160773479287583228693006242103481415538170005784260331299126837283070382868166, -56967623652779604787578519304802787568172450131202547547566243541250514590382349738357230479170, -57024330658339185527881821172467378578132053091164449372416990878048874742357449707825009440508, -57575320927044569976763262692331806592348115355032391443167580754718460332645666308607663978170, -58077480946550857703575837892882437600767589449945135019653752590266989459699368694725304446330, -58062091445333699197637543110564298441243060072296465562216052066632219757151295710061794967842, -58104503937266354170567818759083948638574260411500648462727429769621030138080680237308607221866, -58691381010594735021211721843097105269382071776410969268667842951361198237044272860411169400744, -59633741336493340340661800996241974789550333215737929220956987053264748266919249500017662763870, -59793852513600949024563638528023323774983159369136298424801597248848149974227879476297364093904, -60556494307219426660305743007049341168242464439774942834556518797536891210421376977817644559794, -60733042889933580335489624913665956147271176312024830989835635121716784693497077934075314983220, -60987535789023825521642692330349370224057829661744989645089486535154243843621298723996756985694, -61419094888487894488624652145230715141900356801293450094885967838731217660294233204039600729940, -62642297240056396423717555049679171745417383538957496180320602804804244616517821006965081292170, -62482869220075503423256244912389521189046858432853809819893121353341932054432629983923370169064, -62965315451910945384887792310263169866139236133715985602586874838058624366009819853920641041790, -63839470324657588281615698768898400194980484760772788894293376798899690850522199789541586818238, -63451013510454420895467895441760826457665830013298457236724535551015178623359662547262451648286, -63278702186499188272654983247639375266524012546021666627004175425331601062177291672947673823782, -65036331544976382916234691933910153119854960073964740370267688512636375153731809264224625419484]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res512 : List ℤ := [-64987820568244036673689715783946208367278159421990796086569752768782430194427969773901503827930, -64162321435956711934721992468837887214903953585034728541257128521760763199511951918563862594398, -66281876395810387828170698286999385162127136692312214144474180873523665020792883040638733389958, -66868662413718635939867977492342525944793053912438226336491434105875777139437968759158314687438, -67683470021536616209839117114763979272436113085013759122860467446960453749830141601123184682262, -67952527030653016763304681957174961925364028499376292967153960460889047375572507241470987793604, -68505419855335946584792636760403639486241625055789338422756255701380883341166024677729102504068, -68701010169477319800123614063573034650966391345951562568937452213832046286301778739552781531946, -69694589717961772405982923267017622340438068451969600398487198998854693007844323813557127848178, -69620801831727594713300819169636324919164403175550390379126464280639026714847447435746248985538, -70208239876993667373978743885999872049711291342176481400485910549502703475767487930468867441244, -71319322824032962264129106757330967629400351267312215988349690745316009784377489619845821657436, -71634353507907408670852884117703151717623089637828724094475974811251866926790333530702176714658, -70822451109492179035987001905261696416073481627076839545076061011704158563434241369786861526460, -72111558208823649440145036224487004374696222974270392862318515443510429058616294118477255109702, -72933673012308270321092380113764915226523698086080373618168975287565481806879800102698373613014, -72336336124240984221351568122604123454023920085938097539135539077604790031339319816383444170070, -73164941736686048277161731724619367606556978356921064555170583436075965409688412944878499065670, -74072997567497526822393389909147567219465590472142691323725938330777617269487177139488555005764, -73159956769952010407448764484041700254108905850303560089035293113477314768099887252065396071344, -73382706025092461853590807468027340446560109141295658731965979662892019021805072001598147162780, -75109395026020287636508292574819304351498215809030820356361257280126425500466642458412513648842, -74819217506653407924784357140919547529517142049936852249983359465994788466820546418067716477408, -73492199525509600416132358338525287815718789408239805450518978630513098229544128892020000639000, -76085500510295757754897744152652676216650234536363278912801624979205816062014479062550848196408, -77437441586334867232502424475128428112926794275901689461979364145918185729159157021695539705334, -77077803280597628974844778108108376328152141113375845706055132248382013351954867794674933985138, -77690752871556506420021561951430352066100463932722487586862370019701971237866018870759514670722, -78439034564092599812399275652674737108112263467608669714637955747214844155382997019827621088672, -79327818345409036784417719713562424673042482363685733598665217196814582690202566055921833729192, -79147911751937396588669352719495753769913265784944239621318779431751250828447066128459560831380, -79679940598160377653562948957161887122164157996880217644154469059759207596477375065571962730296]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res544 : List ℤ := [-80836590433829928309969958179670524311915530755505189118338340987982788573564692378706504097478, -80291920856424569373460558378387343690810234375960775083261484604703446521663690388018769039596, -81196575465871952677542727732159514655678270788586595773466165714792124916991593389712804349840, -82262625826653683147966934724671543893811716481142571878971432400609735151314474008365213429380, -82010303991938078292104111464222876547604432802212969118897067569080777764032979212920559350460, -81745032051515247515196206016284033252250455110275626246087861036071858476265271396951000817418, -82934836606869491876235349557169936424083873159166336123043458332649084295671605754218832241148, -83354722429300535589898602246813994938115397887679835779076765482841757386157427270221436864128, -82942912879533180513722044947430850123852550253139451823914982286599100548195574203267133939200, -84041851656640064927769688411191683800226592651266281781628381924675754167679574670881435385292, -84900454101323515213611989303520162819371254451408776003058677906261312470452317488109983735292, -84697155169514951603613463104164569193372721963526121690295523448048558751404710287719565948052, -85138604332452944539365603352814794435474314325354725975092895882353490679906239006914606513452, -86256825816755931828373630681113324944963439874235264867614003040601505972834189542179555912788, -86326855175360762496005310906606416472744755461065156364859679028790748959849698740218706586048, -86462184556692305625977243229568905937274743293614990595060137649227920675668340302950152029238, -87149820209924373824370552105085526591328610461092540414197992189500992352847502598151175372774, -87873025824870688790261746877747802832966239394450811641035442185436193463880241659210558546618, -88071613670530623315676938795605606447517069439405051603642364915798371169329751260316872260724, -88671224439111045762680282877589703060115503357693017818836132000154430433917176517037657349514, -88775858149680912434997866377659615882085363049134376609240814147431176642647475094155675044934, -88425149476820631343963142284031911208491022133095928634222467791678073578979239226294147430510, -90077759250013768622579042170260575578405384431499512039980416482776638964560611133368095968084, -90528394122519248423793630467039335620906583896471852934543705722495646304379881996630506343074, -89423932720467357239773657161838714384887002599928393013956901394256648052379148329776791516074, -90617991513699483822305421509353532958256024769147149680466812342197173533985905532692756088426, -91790002728456417533441718638524273802625294448677680456385276374092196684344119894260839735246, -91480670794685622992919397883324343768741032453398651152948303858582069991598485178571253504246, -91717517433284305712011730417738340261440182223457399238561653664686722990044273807593381698884, -93158916284978434935388322496408320496058846506773069524317156830829427775261532764039171665378, -93245636877035142960370294040823654837319285621233794725551843093290750415442922668029155445502, -94710483169381012429752103196170254874337928289159998374781574308809159433471601137525516424960]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res576 : List ℤ := [-94843488337643673777040666878203231704469547152293317078717862963587869587558270665125735092972, -95026701676178412098574049947513713118175288177145311808216536106232444196708265379232509105580, -96787234023787981047433961390328765678664352735127079736008995784839368747583364130611414864996, -97732186226400066587647788570942108688968802565381081458351567309640653441551506784957142397266, -96950769140495091367580452507515135148617095622293756372909747070933347845484914873984446330376, -97767276533169897783879514340360353052230607301701041936016729323310298512671874131677233898178, -98941714605673331852263946424281203799772340183221957021967652116855680184132537045280631197458, -97822016041796260186693737173091443545983362033317177248876214049619182584449766761241001583418, -99645037460547508341708443277030415415346491495395616946160648892310671651256113322372794016796, -100902006228723220386770355510150253359022070373256140998741128509451261967184508948656994620664, -100520903790034084232584269740502859329089859943582382290876361162150443746960827798756420168626, -101897677415180844345151308543470516755392721309167732055381822828170196741183782123779752319812, -102325115513198295912650547263258170688942447707376192515646697208909463621160046976981669064874, -101484881223337740256003634343965059825381431919766051745999948041598533892313793233550906853502, -102940575603034768801717506109345022738123040529897500655434261732959695390945532162748547895452, -104110407044794788793383154622126635343518638168314804609173910889315711515651948711706634418344, -102677792550316965301810994902296486850838515248944175409389773916176852094204576044151129662050, -104019034729730351240010089012390452336854035745641825164066788116573019350723505421443642366604, -105837888825694137788253541204546056204287788651604630876959093318805361649723514807832280464382, -105219341188580486533203939173347564284036682093551747948395282493048160559872432202448870339664, -104938438437173490919244455448122121271519073693418387322409644649522569122346496549243964557876, -106814632613592127839896354371765265091087983718297908483036841293759003375903914600099895149480, -107574886275816166192284646733470244612816195648127401500627662589025600915048295320602151296690, -107544184181911041014434352159787734364787526273984865041856599443717858543038829179516961433344, -107828433756104220876731028817286524924685482775974706364553483695149315803566246558545820512432, -108230390270454572401165550654033146089125530187983760745371484207849996775861062941357355092610, -108986287573265965909884306984992345927633949511680153886003824444950837051106028734202104188470, -110015838980571779676466764471077499662342623557259880703286593540869812877067564318827551196338, -109562374201223309425091681692828493413304184003608548382808971685546096324404128441142250628444, -110569911636934735577117459815907990466961359261574269246768430284864622191611081682131750034346, -111414936583197203486618183008511729000492743331970601132722886137251937122029058455771918454014, -112109271797160321965743464777837941938628734510531226940262161473229920790761136352124281472398]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res608 : List ℤ := [-112104140750488836344486227492843047291102951177872080092029670658182507015632870120131171936012, -111865250585176160974248325686611626966328747038702440372654985088079895082336923864611341021134, -114026660746636142827813067093289089606575758307236615731028157417975988293993915860199291861654, -114486297528881806641598896454578422105009214478393115531336418009807833057832774242134756773832, -114598964603793239808931499350907317364650784490470468930569650105434938039916333686544656038160, -115344157937063103688018139771207308728667067434545483003606752246422593182583834664184364365068, -115602625100171230668476044395519648946829444370791120754797390058608810603931533005694942538226, -115962569378279083435325330034976495943751130672664524557832021498900713225206013809508726373252, -116189858266318604367905757937379728000428631841404388223343740087837821010574596441345102502756, -116980680466578393577116141195072574715642152055829967829696856333012991092612231790858820154790, -117332597037349421154076001939068927214416151994545163742983852140639576641351390657410102595720, -117555532484405971499102861250507490802786952757513504151251034451867212850954686790166931319886, -118207033407177858029647349159668851623752096147315155723066109890436727016097177568706768491968, -118987579745109448546552240483329807736606473836616304881726962178473147449437033570440349309034, -120096580223077388629875631628322899615197473767353838425025775140953082116311298198167211707697, -119230243796264999971543167041295194125129594099435208937864751530192690542278434237388817830782, -118978305430036085622345057934106831097195147618179378885571187511893049018945624860536581311444, -121036109643669584028045581288241792363022772549800559538950964568495082829109122831224781438181, -121149130851079057610921072749084255681268757247362457069909652137912469657924310819698591468142, -121706590323169399945997111211112224794670858801345339662917488222889950191614185633083054593666, -123023550150201687044993647005682463617845857484544759205824839142565515635802731988714073794413, -121855308711727078453464585048855677498008863706711090460844546430694932244667218275467805841049, -121556354406442547758104561517050468671625330812189902026554130283414566040749691624716927654091, -124088230368097672524320509099796068612373070812376171011466181675184915682191971065644808131362, -124772212122176428170054836099548606330773490280657126863985036503513993434929796646841539179087, -123107947147206488266998870187029921161398868526144300379668897511510396290349895802975539355102, -124589861306800089131485407854508427254016256561980890203850415770028391536556113875489624915379, -126775650063120550516538736622309480692804453050201939441340390146255032113585914919555646472242, -125791582492294773686004866691526936654749520943207545826148754378314419989004573923698754525066, -124843222553842274390389666041153463800837787793320160289516537305303802021850855445996634546320, -127662900226648515607420955756988260673803647029216141667368016220705674920108465377087186731035, -128128258766385300166646884899294222997928927323244559317591946085821419120049469425977416949760]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res640 : List ℤ := [-128192471719289912886423506678315365429408032337947544995098269710082779447020550866341571435353, -129275591835823677742650467970551438650668309491636946663827842100671035565207379669719699106467, -129310155197411142647814064529648601411734426338514066698654565747183843231124038859981766611274, -128928730723452065806310661190921088983667356233045751128736333872235436287272199697171461814727, -130407627111826590134155584010834672966123311397601779217413931198035722770284919982530895017442, -130445259001151435640962167674303419552318902857154002923967110238166120304239415648177023921888, -129345595392549975209124124998836978957720207529107549578198237666048869129192856249629117163380, -131424268032495566604816053949129837928652559359959874317547163318655349868454415537596628272864, -131989347604841917275939543614338909724636977588122615392985471601101202246512224811318881524309, -132280233828185919957409386111719722247954093631221112920680880770355356475025614286139974043262, -133323363397158324891069441070012822792100810650996156910345202901039845495266984298506671130371, -134126053089196475664602174318060983183552002413512993275558387989103775980051565595381940886166, -133895370824995920839869500923202677498847534487354816916117256591470142811553834352069799357052, -133842339146839555171664746812308086996801638256651142890215741343947663232879001256342710072698, -135270405408506784675198502144777647548299302650973518514702406486825746773877981795789075506043, -135332049902722758882108980082899970239470065710973971477132559385611307549373979870265627825725, -135785653282398013830811284020302679845456731248491315208333567713661742038609005035492584053399, -136514202094279799709184527319701568905956917394221060752063927806721610932024010526998442895458, -135842252761681170251874463686346412654674912966465565242825676292786472731925048428294194217190, -136869206129526597009430710726878213932971710235689686989471425296015579475189929692488161993785, -138316724792567539587279819014920134276279566686094459709616616428016297364561668681129997109572, -137711660524822701258321695976342317513741168026165849364843367690367428116596337167930563242280, -137200890621723296515214055521132926780295166320961002692566071479934578629228979055924712708327, -140454746562772737503505506674611053225020870030534769570487400279648939235177145962649040811782, -141727806460841453946811855926823535359310659069841783795855507629234387649959615789289563973022, -140935236125700646955372381518786986018734527713875857500890538943151672258643890431726051558360, -141580084243329815564480720331861037425516724699854095180775313050236476227001487740796147195682, -142772245934562753198975385710225894981543572160110819200935224993300767615888404368338979036386, -142787280888340366957365790598545379943203716262906944568156546792524739287316201629322997678250, -142112451128154392611438537971572214655388054737268093125626769823559631401181547978504263389934, -143715886730533650909852512302764037418636031469318341849027220648178543649686803524982776254894, -144526504997628745905707389226269134916665147054687105675970815828769526943877782051928662902094]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res672 : List ℤ := [-143185736003498193474671210732542857812721844574300858991150891906153867682647399569456047179447, -144511159927173472762359646145349567064734593316462363026238944663590390088761143284357868266552, -146967256879629128821337637817572655106071492337882815054413476199357431299060717734495958573606, -146128140958857426995377377649469699498497975123865713271029943413307840770796481353834689475062, -144668384690082882539597826928361631408162335350090604679697061480313884464259532658576426255674, -147714250310802474282296212885835631665512329260763731733119777916605207104740088753823802817538, -148721877947223267997816949301632980038725511727554585825162525272937552863006010458067264552616, -148001744056589910512679514200955907858030871170063890744204689029880112298064965735484632050742, -148970060312122359181009788107665867673889736851574954465279509867239344276039373468599853329534, -150229660166291872014439533371639659539207804347685734707265146233259210060465729084364282706300, -150325067703487618975211704272862463313263514977352045650196382679958714547103048154211181000286, -150090044677576657177957185688307887329933164228681424538567415825254796436496012663519962519855, -150897758193967036660726028267444310750421252948069901712491551534610219636120276427045979148820, -151156417250315348904900224800734943647229114895436400142274931404755986146875668031187517794955, -151726063296470511474267225942126829209137149827288014424252271563181185478724402000740561239249, -151919815687989960615804911104574541811401395344930494258225187756885030277686662337128427922246, -153347933255976401393433293669904474697814399232083583903075635324240114933307427964195112710156, -153052092079060241878415994668135780918020822486358680768073230687768220202537020167267570915951, -152305275792629951708014371981721226781176833970457248640508479228420197775327526518418197857040, -155019747422039555512857791644246059320114078058559046112966079294008245094106160144963616386150, -155134702556608967899681871362341079180886318628671072253708908900008068574062556086907528280275, -153694482357785602796324337135795775399172881300073397791027288863611540399222013135709462731776, -155954879432615542811859362218109985317680650140487349782166985642887863400600286221283837005250, -157153547458644533502284759988302321570428606963754694200763791736891283568670890097048847447041, -156793369800745869625463131849308209330762461332065977394477709428143734160294996704569057037019, -157035686423859569064067938030400097196553531044346710960781757251463740687790728071594542427136, -158843894405055564362616359738656790496817573684804576901396732759898876426726487859919196128589, -158763537357994750119643598326824367688120443899222588115152609731017059777612794994595130353992, -159843697378562942366087092822168838957144847699985654527204401351720499102738882331848684997502, -160539267287189439928545827118771446188423652235607074946217111042750197872903181578121885368235, -160353997820502171406403463674475458584540308866069369912056475644435570822345932417300966028922, -161013381553961638321259752985942638922784065136250350270665180672436467726884551059583642474026]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res704 : List ℤ := [-161468709318139151334799083207429895890236535886761004516905491341847684204136126128784005882281, -161640979680527344630480185235345846890711844606847334368846243205008713107432382756095109711186, -161738836077346420990832667523600985111120945217556347621422780157899622632181280192075435548204, -162009771543056145985217790639378761652268176425829721784321908001176844816772406969350069789283, -163592819516930485600885813134672723913198098532050976457003707719049761773498400639837623415682, -163810397331756281516531283680522002303972422398667629252137005633313089388195098087091664510634, -164056905624698387337487006762064225445226437693075985419539670787036402445924491829018740315810, -164738664798683655849343068645025717477262074151465594380638539219340312322229522303239942311236, -164404728564211423190259080281953770515874609673357525965398067943269089160935391641022742819456, -164309485980864190786638517995485669465022810579705905928907170786071735243661228138699699375570, -166373027526015331097108614629320211859535180433835058475266660065165699952281371011003684900238, -167009929856718888054526459396595744734093439553353156520244669992688905881285282100645310964370, -166359305029577438177297936432493845557315117735128784719672851534440722444973466970091889002402, -167200799247550793895382301868876405482773904850720303573743785179333374476482802566038169660459, -168020516275050512400448171470406622042134953718064063776559391800661315077311314861234927896508, -167616026651658918915503887198944699512075634743103519674987897179460028922256472672580257604354, -167687799990228847892153705899016375449380343371450604168512696327879706467017959640455995625056, -169254842844685058105376357230106267751829855558010365955268730164491470581421028776382133549803, -169024554642769301530503838795417651001738570108375735170335830056449393367268542620439801205446, -170423917416938173264483919062316005887888168787874426114826082208532123004271038596604880800226, -171968366931395224204671306498235539549605256123799424316654940970742621140182104833963810363802, -172705818483496276279187787239497547441214824714388411218334623070426062937565079007458102704747, -171963313129028635126490468416405453207694473075636404750834810351389856247574027777249332065634, -172285895399251718670707454013025645414197244787321064030123091473708777375078202356009458910524, -174129580627322758134464509826062810669415697526844815857224442500773085504706354718270222983297, -174203742567919761615933024317231496137411046930677359635932938926032944521186832639911457153782, -173445992147916175626417792654700011885831182352547210760523984954215442197780965938291794219696, -174883637273070493522671294606395158378370376823244852029495449745152902207871271120975495663102, -176703485450484552361811878205228323226096934176839622209760105595093179471571245961834798594999, -176848297350375201793182837572239363493331111998463182879846520087923545967404423031869123330945, -176517576371634460617915960829509794104621553855688428745203308308666168296297070481152520055254, -177490361331579028368681254503901271118251571840578092322014447034753670733538990604045974909861]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res736 : List ℤ := [-177739780804311235920799250496358523354306611702599069918301731561857062965099236320143399176953, -178533902670738535429773365934219541784224050709874412077113691993199160540734683901797574536404, -178705171354410906609128587675582439918931528584192032086180430203716388720674199169083664231249, -178469537665061454075347683987288973292970513756219542729770020939715218418419615439046349536225, -179172571546618080900943606305451239923065699791128585084088611829565514993891900442005807450444, -179970603125688392348217744823772449584962925662917466360292477117967051557668475668994303335793, -179930027047995265493547760779652551016263703885423832395133200838562640404734229760975456439346, -179721964500640388501338911038349818295980712809470299692787930750498708638706646719732006554347, -181911510678587831379291363475199706300148369443612774702344899405811267279869876450912000721037, -181848511841772518963533139692005885924182869908802055628725732939661865656911142496354349450917, -182214887762161338458256729881590129852947231341474196528225425899107212263381528151652385085612, -183499245357904020025233768810056555303984812859478346709449284235607785082260178759694673062752, -183829102736629830641411975870771673159547992049859940533400643615927067736374245954561748757793, -183661605263871327927315603393787402035278804189917240249823444229772808854941579825675612901854, -185133768624139472402314466022406739366994372651031650653382267205800622429450405594026626708767, -185019743098461150690906226664225408632579366903701044162295969152969322160365215206485843688624, -185861059857786581372784666351366380007580273537786089355893411594155035527537072012582753393708, -187113306172461758267803588398856923756258981479779715308419743309754664931732154723884108037308, -186039830261020134759614580736998777140307294308446730485502814255841226990708726449385893339808, -186807742783795508233750167622696234076913069881312165373554973423498348121040016403658610295928, -189049769917935456667798901573710175581122239845057082691413396750830798973535130540951153178287, -188593340570803213434502928684958443243803152822961689634753377022862236878989101045521847583236, -188317784301616504268034158556854978033499321952583617301980380441772248815446596470619391062034, -190259223040704364677372216951053904289120647301028937862811006412044766446449547727677109396018, -190504751710506097256164561751055125148390663133839827545808150115102634112714581638477275540554, -190664798733813758005181746896475988791583095129019967589010708859222550275853016193871304091564, -191530917765830379723195152110861666862343989939058702723222262296721858826997473471031131059986, -191162015409175755290771620348133991928449179193173477649410754658606701352065097181967256327916, -191734160171085378026019952765237499407440375431425682238206084534826615386923670923285464186901, -193134536961313959973155731650320229068118281292963137065306867662119896364863117468427485243188, -192319526485269589378752671232053715936342995214576503425914014506134837248975321652360318201844, -191754265192685549553073537917394521232353630111114185409174948739278039156290558650547427199320]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res768 : List ℤ := [-194007987136828913535321070430000696258538817062438265424939800039352239659331983396373190041172, -193501366139251939463050619439927983730719789491478775899184899139733704001468610377786444974375, -192651133166666942812308378825415222463171876165341841173344900575796380116127932615680795553246, -195152431545125350972535155930507605332501630851582950126365725804149588737208821320435503608234, -196648144989935098251294806407225319164920190318486836123399041925781153349345183969862906492393, -197046345758187724036835347792891898514824111542679535582996884527297458123555567431869471658088, -197867545252496473046886970346396109463145576656314326756477917718303844227827929759910182110379, -198545737410720246179620098179252389510910765479871878271173477622899932571511538592031063328234, -199497230734694403857606660842646867025984539096940298799539568816575458445841777139959809400173, -200721270307848964210339619331128621667675243915119710391274680703923601841863732641092751254682, -199963833147369395349027805070306421167967180015974685806342797125316258500236777243398089500943, -199604814021852625115958009050990230418099425913329960835712522931778734841231523436685102995772, -202044708676848673706517398858302044264030046751492847173964778194063177608340431223218682105513, -202141950031326595087851490747283342206087122038869056875441243531143053381233404567470650450998, -203061383941134445933311881331478762449816282857228328935877179560530034050814005687500433889977, -203944350118991408735939326262733618022883058750189650835857760965461456352892989698804353438144, -204278537719882253450190856283065258139521075890906651061077096321130520577184716192088090932661, -204375311905142105976542268283401437439164920637695540717295089071587886022614272964544705119415, -205470242703810111077457983292760852633945977772623028418420672585136345903028417643815368548203, -206201381496777089618278556012416117460912447348328315169913141380953703686749027864945531919140, -206258667234596233062821417587928197494900608571418961211450010214617008022933671613065520253708, -207119919906790613224092438863631465750860179954547485839653850157425039940750410695919688741665, -207651745413400048201003189797356456812131046035862982690422027073768479156489937515892970380973, -207165918719226523919589829759936072523718261728116187740746940927140338174494532676240800502607, -208922322499109342033832807386976370259738742969508175426376744675773940700602184757255572559581, -209173396086495645177159797018923505093286722446181340851323571640226566925910468630875570400586, -208394642243228290114549422296103135425658742120955406560711481829481579250058736760346437389406, -209748029299342611995347064663134649305215098544229019700021178692418299769461719614737992751552, -210312620363732550982065702041019369203849870763770363040854058904521362799521863005017263923360, -210297595189377942641168372730829169656282069947289839221225942450658652543554625504378474878490, -211151343959939287374561461148997868260242208859764741160360303820535952616140615149958385249169, -211195957084386954887917622631324685616132476109717470571471214820044112383551062384741903031408]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res800 : List ℤ := [-212337915352549506334060463111631011636363622309061563184898647681563261815050375906471120245399, -212957086025396600565466638705103569158251026005614590787532172349690728995877681611156750919806, -211990902820722383140347656195864257410846511681691835024508543275155566067340749580000248834292, -212674345482204866364996503959135175304213645635975566699264499291449910972194232897208693052910, -214083647475299773947051467214564801965579368688463088366943083813013320441383871498651119439623, -213404278847754130800312218582339703768032385459248033696039872269068494985611599098938153945593, -213311468635146988857114132869848688163959058408792012534158356807287588634025980648940124198670, -215117734314529974299112634187978868045109858029840310696843736657090799121022266966108233693207, -215665320817181833796388011448378570468739118733917611863571693396852272736432114782407617303311, -215914872203998793389199713260120446040133469716268512726284172415975467892348476440693985879633, -217620122709080062591968964389385316458019673296796904979108753848637961176073991940292122146993, -216864338854420572649851656781847475577503146864698404775010987947222425103508569207709111783597, -216110188128770578683276947467613167749032364212297115125741249249001769924573370917084123566249, -218583312743310776449772103104744486662754680402500975239603766617560256867286962524828589451292, -219523235889848930094140821015624565195754141190031422401577560411615203938354594783637191335456, -218475338223003831560198153040945939832368983364826379247989796677163816333995894978803701662881, -219365925443380391468873994143915854457009444661479544264961552438625287374278907927624005585884, -221622894250774725308797073145691600555273934974573140099587246886931587032779266682256260901668, -220223216415472365727912502505408193072284818625288498314092476094935029899550354735877411494403, -219973613620770274216764766320488532922049965802838248222603416472979693843548391185188883016838, -223104244473056174726024234586465040967187643770307536572582031918547914517096638262693780478936, -223196509807960469236011993588220638164735208539543353205243331350278923117851258849841929122381, -221182770198967326437801732230368057785042686624000751668758134798307885987506142907806239850312, -225164553262136025223467179326485252851590385597499255502676485311934987335480532391565687946666, -226619772628360022903251485568449178864366231535258263524169432014769951622646558556334891492770, -226432369226707827277397534608447210390699826481117675553112232793604071541829801389467592330649, -227956624913171192102952328452064837191389175553723872916120201471267895301494281658274684737403, -227830017998902743727053164080780741547802315999816937978920474830870625072210639498997021041663, -227702806430244639007432022313426042281681578226570117061499425956890886010900396439612601287338, -229044530511543801961395315846029325854998747267367392588266637039196591794061016378702348250236, -229138518660824826575553651466197570026424708514099520838852518761873072924710310026718170409087, -228783705852848751558075533189787980836005826994483609385221248714750574989316597328238612644672]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res832 : List ℤ := [-229852823915933589419403233010541589704719421459095550333284367642529947254011078041141470228262, -230055192755576668745433270357543905669474205275842641976770862500960040149504234761311527847795, -229397202643635482470568261240616618139489104889154312849591815398747936532614157077407075710648, -230418968344796647121563550316356212816717414789855129925351042624194223077596242367826741777507, -231546933533864104139291544800834881296165932180136621616913286371714974804177222558496670098666, -230771943181493843959818983498332925334829278005110105473849671302653302705315517175732128965190, -230715791422307240056864787594424398358313302192357083083313836124543625125622782474953991467552, -232473005301923568880912848820871924142339823412464874367664033382982591784571968280145287464856, -232564344170281726978648436787931026502350723812008098712478118816605959350989573048490970670953, -233119542354596178964217034503975349463172071672686226363470303030565050442879152607165830855590, -233866252540414445560924967104704803337206815662044168489000569478109377283672306896548696546213, -234389715234180169349069283603170316289655983003671157153152505087740199525187222527262251166520, -234824552569968955576789576182001131110356257195844568274534967700495063580041440783493544525860, -235055348758706690774026462870635687408128124123999481123632498421935483746818431669002897328769, -236337837501329585789667187100981960546550888045083513614297986239127357621156434549332723562838, -237770082381052443988940108875896840782924506790617163666039895344574157397544327935129463409010, -238168866719668986432087572106131692309092630042188349816652650395927498289185731741079638290667, -238476348959889435580278250345916631535439711769943968283121295189746580001097377229581990913344, -238694853764773142884995027232217455791597975702849653769905120656962971432574529369713441533227, -238669337688178480358691101070450853231593786333366960388739178284966748131554125553234512086078, -239424802855545363795825633335179517312131462451212543085813399887539104382267113169861026111523, -240026497069012790785922709079628289400198852376563348001345181002570647484970309377204471129876, -240530381875874114963576697296282218996941056620556192382514686450364881875001245259877231630580, -240289257621407468242558721642006399537292690201774382162686218369315987267465085927053991817528, -241277241920588962949675719630725028657649417390536682324012172793588461126801242424244078857944, -241679619960207572539691363622934623897369490539414254251287053894831653935422202445650375578918, -240974745131434370170769810524718231569051773245897570469491047529253116758023452284694413049626, -242646869455136889026094112003340848012187633667816693189585083645737605233439199881811546615749, -243587711969018351882606236476408352025505503464992653136888428529249918919648516034561825988891, -245196546931911780912160760561475318873601097624738838566221324038660409438894419353996933893891, -246235335827348986470789877026618197583171791001288210275445968781602620134642891161325169332636, -246045619160397798021020037013699337815445170888601439732995630102219620104554706683596702406582]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res864 : List ℤ := [-246368402038602158016903006010541270487558715369590591039374294635861175755992120271883301421308, -247119163358879758961984570573145234180196130572079086674345620496284503976974215169045712939120, -246616017043406156958150074810488012688399010836702182340497149299492911800327389096931988083847, -247467594387533344186317579650962016885990861332866162604568986866901093880302287568707865788756, -248372201789779698116299584961358196716807799723916339694607091011254350678269918179373428027902, -246977700087323884110485861607763057808517700148948776712864704623598846816884824530487104170315, -248812255258668886903705826521907001916600816297156981828664633859687607385719835972822673694353, -251670149920231319966442053186149591527240499026406725813326104682807741484917397334006173202466, -250804674585334017612547244240983244588769572882014247438849758486939724273211070780874254877874, -249541408454170965461776873094376094842324642720827365047625253768330180822583287608228970749224, -252617186518113924897408976261257520231715102280356274362265650813137749173571244722107054058640, -252404168392011100005367949681761070381388472348752084498940651558072371563891924645926183518865, -250582482088998132126823965990891629873594892119202614115110336709364442661531129100816779798751, -254538555964581316440711939285679580571469667694198892581079982228292644869691100644917674680900, -254686026995678289100373185563131945297553511226822582956669267068322294955681851287469344545574, -253998163066723412905964519766495751549639052195330946506778132563782162119035124784848632055616, -256468723879419784267739656404146131419262644708011940323636420517221675849980258846350595729494, -256857584416028656056549229231527366725160848749906745398435211472436839433629563147911639100559, -256142325574072748156902602464490191632144863592426937423397168819582219050327581987232584161478, -257534056258150813197998466950592481039326881455635530560101001852709323442551010082863895230124, -258885380300857547472462222113213787103600455091377406480786532168040448947694374314713206110528, -260247737711328401971802065019769204243120031526798307155569320254485581431258316792152956106072, -259397412949738608528780078114974620504275079603347608882216527341732994404107693888472623381036, -260272825930081830582642355447289876278922237601937762246394234272044267037374977484521878395225, -261799268956224683720183884906530563367757516827116650246493462421263401833442572313801437875143, -261644473340082247422722284764652118527207234132227943409276025446953211697495895473131174448100, -262146737828585194260457421198050969658631134129696930441338135398064966416964128537078917718768, -263437822389252266962148416149039145044401892166742344384673464338414506349460212734073193283211, -263271208297213869701324394039772680719846293588565024598550650519241114470948507345775585570234, -264721020748723250481053571725161734855947414520840047615354153729371642161511282636959985036068, -265072577734342716696587245694015936100587640772809331574243166452749527776386595446696503957351, -263748088305900466878204610392414429932859719999880663147822929444722515744845960704254375446656]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res896 : List ℤ := [-265570721497310601571486386534500168840365165059262965933677990918516881999383824127382343643411, -266669431812892465015203533313538845757524648073049139729056363400265345154300772444598200172305, -266430713933257374626314599459997191796311944958266097799838290558563298177415904742099799262202, -266555996535019856390627731694165919731592866351454855849447745518928185531296138540735498900716, -267388252669257433501756833890080294829501705418256254523801358768840780152705669736693272561365, -268912104800953712701725885091207856971317307385307103782041498794529511120879125901944999979483, -268972323125505909177058258996189581932595347561536995700437573874785116528902576029331307587783, -268233449493407766609020161569116605890792379351948912651984430435268429230839867298579328842955, -269982863062577944502696832211349937309426613421138221707724066485468148475555818929956374955583, -270302340355263872182173158331701417543486482881771576045901204175939149876421797993221353764501, -268572899393485774581432311606870376053792103576307077765072112404114412277654642979280187565369, -270786517065809235344396841934390242989095339378528313197889874678737275093225836177267459574837, -272136070530891256991780260534227664127189108126333826504695485795549170366578555139960295866031, -272919233054555450043697204316917386953847343307683949265473633623188062161591038392042750441196, -273326657242632785732658712231108358348617634059450382963363926811898471178034489601757269487933, -273201180374985191229639747732942983695954370851132634620906431191998171580682542260058676970167, -273474788891290186275348198143038868241501120503113688845519437955744788289294068217250448572784, -275830469052711321495474462156671956004446619397709688386955049520137892562581651522965173916277, -275083193811671046490974367605868244207959603029411929762604480195712201580020424772100343449981, -273991451435212638665412491962402305011252555327187479111227118479087442109128986313901097961006, -277342084126650059047751703792296284409763977153281767494232746508259587609017727988224266170840, -277715878589278029283197825957162958120184950577397936281097216824849878083820637951459941814367, -278892591607740920083495530616161975471529501644507211876348675698457836851419992155290087402473, -281118137611583907857092777068481308414315979083761953562081498171468048940307854676323656560132, -279042936264996495152616798376268720763940091467799951788513481487811956872393883413161222560927, -280144912011720720640292233874142681301743935415880848888558900504521572395692453119334810322648, -283415226302303994763457122814343376227255286229598356872175489888372285933755357777365506312454, -280099834748860079357799527700028320711561452568031566762732972224586019532557396545127215809006, -278944144218684994762659254250622463717360779935598155769442498494564206079373037733819469590515, -285783739509026234169122243417265122668102462686269599517413623933194032664222047649627349237250, -283258444303029395634744829349552442062678876557276513425381506189057340328001154689546256639330, -277815594938389476053696714767275475085093898310783258640050675279505372568896239064236683092181]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res928 : List ℤ := [-287625779511001630810331981259958020842973341455716480775636317299840316282100524463110432453057, -288703873888985224438182213885906126776290351710714159440135164781090733419683675193960805940778, -275071756672423535711929014979150814689669104451439215286725988402527411440883000367647292846534, -286785121242291113223263311414855670327607199259220261412555155382526406988386916193677914438225, -299040703444306231376360997372512978966905670473079756297106138291024639717212021260532839224936, -273119182063842206664077071420172522640237459666451615117159921354406520964428038939316100776810, -280298494744403131395591925966139810277658761395025639655931664311137282320998605808753920039704, -312755828379478494230606580668869187624963789729805773894048529617735311121453700183852090144310, -276148585222108101106356609961742548793497389551441644696084566859906846290081013090719854470836, -261042690524421105965321174573804784482795561456050719781701368963299144167006830277872517814646, -328563121339889566437821641146342751136333544689739739468068485323960312591896419853209998918672, -294255233423826861061155183920557118414132940905086614299296580884601958032473804160986571509126, -226344587277281322456735240538729225707378842560761712153363603934561452758281423304526441473146, -334430691090050184831909935427772308028115356841926397635743627084308080637823419443344993914467, -341411806160708963407124464774358644050306426934828528309779457068374469734040251227388661517238, -180043919320135537599654884955975008206885114870038507522940022969649075416861158050753672576416, -310040785412754874677647435446136527485823850343051135065199260175550942317895432950718954905640, -432662300866082791002780033756265343797577370081379216329586042327796918256469689407179196491363, -141783873670019850781261741717060982202300625514087693322098070018572857933390887435865640054930, -215040943866645422371344508506487164343314299624033931961368907445982790386299035650714466219000, -572521503118734955920507187393222325470722472373119811281262028370313230491768455533904703924206, -167761448465729667215499136539717252260307442731908506711890695774011771348267077208421592001694]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res : List ℤ := res0 ++ res32 ++ res64 ++ res96 ++ res128 ++ res160 ++ res192 ++ res224 ++ res256 ++ res288 ++ res320 ++ res352 ++ res384 ++ res416 ++ res448 ++ res480 ++ res512 ++ res544 ++ res576 ++ res608 ++ res640 ++ res672 ++ res704 ++ res736 ++ res768 ++ res800 ++ res832 ++ res864 ++ res896 ++ res928

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def target : List ℤ := [100000000000000000000000000000000000000000000000000000000000000000, 124066419359798525565542786230683028084161371000000000000000000000]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def primesZ := Mod6.primes.map Int.ofNat

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem identity {A : Type*} [CommRing A] (x : A) :
    value x h * value x primesZ = value x target + value x res := by
  apply product_certificate x (2^350)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem h_bound : value ((81:ℝ)/100) (h.map abs) < (400000000000000000000000000000000000000000000000000000000000000000:ℝ)/1 := by
  have hh := mass_guard h 81 100 (by decide) 400000000000000000000000000000000000000000000000000000000000000000 1 (by decide) (by decide +kernel)
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at hh
  simpa only [div_one] using hh

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem res_bound : value ((81:ℝ)/100) (res.map abs) < (600000000000000000000000000000000000000000000000000000000000000000:ℝ)/10000 := by
  apply mass_guard res 81 100 (by decide) 600000000000000000000000000000000000000000000000000000000000000000 10000 (by decide)
  decide +kernel

end PrimeReciprocal.Data6

namespace PrimeReciprocal
namespace Absolute
open PowerSeries Finset
abbrev PS := PowerSeries ℝ
abbrev Good (F : PS) := Summable (fun n => ‖coeff n F‖)
noncomputable def mass (F : PS) := ∑' n, ‖coeff n F‖
noncomputable def atOne (F : PS) := ∑' n, coeff n F

theorem mul_good {F G : PS} (hf : Good F) (hg : Good G) : Good (F*G) := by
  simpa only [Good,coeff_mul] using summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg

theorem mul_mass {F G : PS} (hf : Good F) (hg : Good G) : mass (F*G) ≤ mass F*mass G := by
  unfold mass
  have ff : Summable (fun n => ‖‖coeff n F‖‖) := by simpa only [norm_norm] using hf
  have gg : Summable (fun n => ‖‖coeff n G‖‖) := by simpa only [norm_norm] using hg
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ff gg]
  apply (mul_good hf hg).tsum_mono (summable_norm_sum_mul_antidiagonal_of_summable_norm ff gg).of_norm
  intro n
  dsimp only
  rw [coeff_mul]
  simpa only [norm_mul] using norm_sum_le (antidiagonal n)
    (fun ij : ℕ × ℕ => coeff ij.1 F * coeff ij.2 G)

theorem mul_value {F G : PS} (hf : Good F) (hg : Good G) : atOne (F*G) = atOne F*atOne G := by
  simp only [atOne, coeff_mul,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]

theorem add_good {F G : PS} (hf : Good F) (hg : Good G) : Good (F+G) := by
  apply (hf.add hg).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  simpa only [map_add] using norm_add_le (coeff n F) (coeff n G)

theorem add_mass {F G : PS} (hf : Good F) (hg : Good G) : mass (F+G) ≤ mass F+mass G := by
  unfold mass
  rw [← hf.tsum_add hg]
  exact (add_good hf hg).tsum_mono (hf.add hg) (fun n => by simp only [map_add];exact norm_add_le _ _)

theorem c_mul_mass (a : ℝ) (F : PS) : mass (C a*F) = ‖a‖*mass F := by
  simp only [mass,coeff_C_mul,norm_mul,tsum_mul_left]

theorem c_mul_good (a : ℝ) {F : PS} (hf : Good F) : Good (C a*F) := by
  simpa only [Good,coeff_C_mul,norm_mul] using hf.mul_left ‖a‖

theorem shift_good {F : PS} (hf : Good F) : Good (X*F) := by
  apply (summable_nat_add_iff 1).mp
  simpa only [coeff_succ_X_mul] using hf

theorem reweight_good {F : PS} (hf : Good F) {t : ℝ} (ht : |t|≤1) : Good (rescale t F) := by
  apply hf.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  rw [coeff_rescale,norm_mul,norm_pow,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)

theorem val_coeff (xs : List ℤ) (r : ℝ) (n : ℕ) :
    coeff n (Packed.value (C r*X : PS) xs) = r^n * (xs[n]?.getD 0 : ℤ) := by
  induction xs generalizing n with
  | nil => simp [Packed.value]
  | cons a as ih =>
    rw [Packed.value, mul_assoc,map_add]
    have cst : (a : PS) = C (a:ℝ) := (map_intCast (C (R:=ℝ)) a).symm
    rw [cst,coeff_C,coeff_C_mul]
    cases n with
    | zero => simp only [if_pos rfl,coeff_zero_X_mul,mul_zero,add_zero,pow_zero,one_mul,
                         List.getElem?_cons_zero,Option.getD_some,ite_true]
    | succ n =>
      simp only [Nat.succ_ne_zero,if_false,zero_add,coeff_succ_X_mul,ih,List.getElem?_cons_succ,pow_succ]
      ring

theorem value_mass (xs : List ℤ) {r : ℝ} (hr : 0≤r) :
    HasSum (fun n => ‖coeff n (Packed.value (C r*X : PS) xs)‖) (Packed.value r (xs.map abs)) := by
  induction xs with
  | nil => simp [Packed.value]
  | cons a as ih =>
    apply (hasSum_nat_add_iff' 1).1
    have zer : coeff 0 (Packed.value (C r*X : PS) (a::as)) = a := by simp [val_coeff]
    have succ (n : ℕ) : coeff (n+1) (Packed.value (C r*X : PS) (a::as)) =
        r * coeff n (Packed.value (C r*X : PS) as) := by
      simp only [val_coeff,pow_succ,List.getElem?_cons_succ]
      ring
    simp only [Finset.sum_range_one,zer,succ]
    change HasSum _ ((↑(abs a):ℝ) + r * Packed.value r (as.map abs) - ‖(a:ℝ)‖)
    simp only [Int.cast_abs,
      Real.norm_eq_abs,add_sub_cancel_left, succ,abs_mul,abs_of_nonneg hr]
    simpa only [Real.norm_eq_abs] using ih.mul_left r

end Absolute
end PrimeReciprocal
/-! The omitted prime tail at the fixed radius -/
namespace PrimeReciprocal
open PowerSeries Absolute Finset
noncomputable section
def primeSeries (q : ℕ → ℕ) : PS :=
  PowerSeries.map (Rat.castHom ℝ) (PowerSeries.mk fun n => (q n : ℚ))

theorem prefix_error (q : ℕ → ℕ) (xs : List ℕ) (hl : xs.length=600)
    (exact_prefix : ∀ i (hi : i<600), q i=xs[i]'(hl ▸ hi))
    {R : ℝ} (hR : 0<R) (ratio : R*(602/601)^2<1)
    (growth : ∀ n, 600≤n → (q n:ℝ)≤10^10*((n:ℝ)+1)^2) :
    let T := rescale R (primeSeries q) - Packed.value (C R*X : PS) (xs.map Int.ofNat)
    Good T ∧ mass T ≤ 10^10*601^2*R^600/(1-R*(602/601)^2) := by
  let T := rescale R (primeSeries q) - Packed.value (C R*X : PS) (xs.map Int.ofNat)
  change Good T ∧ mass T ≤ _
  have cf (n) : coeff n T = R^n * ((q n : ℝ) - (((xs.map Int.ofNat)[n]?.getD 0:ℤ):ℝ)) := by
    simp [T,primeSeries,coeff_map,val_coeff,mul_sub]
  have early (n) (hn : n<600) : ‖coeff n T‖=0 := by
    have hn' : n<xs.length := hl ▸ hn
    simp [cf, List.getElem?_eq_getElem hn',exact_prefix n hn]
  have late (i : ℕ) : ‖coeff (i+600) T‖ = (q (i+600):ℝ)*R^(i+600) := by
    have hn : (xs.map Int.ofNat).length ≤ i+600 := by simp [hl]
    rw [cf,List.getElem?_eq_none hn]
    simp [norm_mul,Real.norm_of_nonneg hR.le,mul_comm]
  obtain ⟨summ,bdd⟩ := polynomial_tail q hR (by rw [abs_of_pos hR]) ratio growth
  have good : Good T := (summable_nat_add_iff 600).1 (by simpa only [late] using summ)
  refine ⟨good,?_⟩
  unfold mass
  rw [←good.sum_add_tsum_nat_add 600, Finset.sum_eq_zero (fun i hi => early i (Finset.mem_range.mp hi)),zero_add]
  simp only [late]
  exact (le_abs_self _).trans bdd

theorem radial_certificate {Q P H E : PS} {c R eps eta delta : ℝ}
    (id : H*P=1-C (c*R)*X+E) (hg : Good H) (eg : Good E) (tg : Good (Q-P))
    (hm : mass H≤4) (em : mass E≤eta) (tm : mass (Q-P)≤delta)
    (bound : eta+4*delta≤eps) :
    ∃ G : PS, Q*H = 1-C (c*R)*X+G ∧ Good G ∧ mass G≤eps := by
  refine ⟨E+H*(Q-P),by linear_combination id,add_good eg (mul_good hg tg),?_⟩
  apply (add_mass eg (mul_good hg tg)).trans
  apply le_trans _ bound
  exact add_le_add em ((mul_mass hg tg).trans (mul_le_mul hm tm (tsum_nonneg fun _ => norm_nonneg _) (by norm_num)))

end
end PrimeReciprocal
namespace PrimeReciprocal
open PowerSeries Absolute
noncomputable section

theorem prime_certificate (q : ℕ → ℕ) (xs : List ℕ) (h e : List ℤ) (W c R eta eps : ℝ)
    (hW : 0<W) (hR : 0<R) (hl : xs.length=600) (hp : ∀ i (hi : i<600), q i=xs[i]'(hl ▸ hi))
    (ratio : R*(602/601)^2<1) (growth : ∀ n, 600≤n → (q n:ℝ)≤10^10*((n:ℝ)+1)^2)
    (id : ∀ x : PS, Packed.value x h * Packed.value x (xs.map Int.ofNat) =
      C W - C (W*c)*x + Packed.value x e)
    (hm : Packed.value R (h.map abs) ≤ 4*W) (em : Packed.value R (e.map abs) ≤ eta*W)
    (numeric : eta+4*(10^10*601^2*R^600/(1-R*(602/601)^2))≤eps) :
    ∃ H E : PS, Good H ∧ Good E ∧ rescale R (primeSeries q)*H = 1-C (c*R)*X+E ∧ mass E≤eps := by
  let Xr : PS := C R*X
  let H : PS := C W⁻¹ * Packed.value Xr h
  let E : PS := C W⁻¹ * Packed.value Xr e
  let P : PS := Packed.value Xr (xs.map Int.ofNat)
  have normW : ‖W⁻¹‖ = W⁻¹ := Real.norm_of_nonneg (inv_nonneg.mpr hW.le)
  have wh := value_mass h hR.le
  have we := value_mass e hR.le
  have hg : Good H := c_mul_good _ wh.summable
  have eg : Good E := c_mul_good _ we.summable
  have mh : mass H≤4 := by
    rw [show mass H=‖W⁻¹‖*mass (Packed.value Xr h) from c_mul_mass _ _,normW,show mass (Packed.value Xr h)=_ from wh.tsum_eq]
    calc
      _ ≤ W⁻¹*(4*W) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 4 := by field_simp
  have me : mass E≤eta := by
    rw [show mass E=‖W⁻¹‖*mass (Packed.value Xr e) from c_mul_mass _ _,normW,show mass (Packed.value Xr e)=_ from we.tsum_eq]
    calc
      _ ≤ W⁻¹*(eta*W) := mul_le_mul_of_nonneg_left em (by positivity)
      _ = eta := by field_simp
  have normalized : H*P=1-C (c*R)*X+E := by
    have inv : (C W⁻¹ : PS)*C W=1 := by rw [←map_mul, inv_mul_cancel₀ hW.ne', map_one]
    change C W⁻¹*Packed.value Xr h*Packed.value Xr (xs.map Int.ofNat)=_
    rw [mul_assoc,id,mul_add,mul_sub,inv]
    simp only [map_mul, Xr, E]
    linear_combination - (C c * C R * X) * inv
  obtain ⟨tg,tm⟩ := prefix_error q xs hl hp hR ratio growth
  obtain ⟨G,eq,gg,gm⟩ := radial_certificate normalized hg eg tg mh me tm numeric
  exact ⟨H,G,hg,gg,eq,gm⟩
end
end PrimeReciprocal
/-! Transfer from the fixed radius to the negative reciprocal root -/
namespace PrimeReciprocal
open PowerSeries Absolute
noncomputable section
private theorem linear_sum (v : ℝ) :
    HasSum (fun n => coeff n (1-C v*X : PS)) (1-v) := by
  have one := hasSum_ite_eq (β:=ℕ) 0 (1:ℝ)
  have mon := hasSum_ite_eq (β:=ℕ) 1 (1:ℝ)
  simpa only [map_sub,coeff_one,coeff_C_mul,coeff_X,mul_one] using one.sub (mon.mul_left v)
private theorem linear_good (v : ℝ) : Good (1-C v*X : PS) := (linear_sum v).summable.norm

private theorem shrunk_C (b a : ℝ) : rescale b (C a : PS) = C a := by
  ext n
  rw [coeff_rescale,coeff_C]
  split_ifs with h
  · simp [h]
  · simp

theorem inverse_from_radius {Q D H E : PS} {R c t eps : ℝ} (hR : 0<R) (ht : t<0)
    (hU : |t|/R<1) (hg : Good H) (eg : Good E)
    (identity : rescale R Q*H = 1-C (c*R)*X+E) (em : mass E ≤ eps)
    (margin : eps*(1-|t|/R)⁻¹ < ‖c*t‖)
    (hct : c*t≠0) (dc : constantCoeff D≠0)
    (fac : (1-X)*D=rescale t Q) (dg : Good D) :
    ∃ U : PS, D*U=1 ∧ Good U := by
  let b := t/R
  let u := |t|/R
  have hu : 0≤u := div_nonneg (abs_nonneg t) hR.le
  have ab : |b|=u := by simp [b,u,abs_div,abs_of_pos hR]
  have bu : b = -u := by simp [b,u,abs_of_neg ht,neg_div]
  have rb : R*b=t := by dsimp [b]; field_simp
  have heq := congrArg (rescale b) identity
  simp only [map_mul,map_add,map_sub,map_one,rescale_rescale,rb,shrunk_C,rescale_X] at heq
  have cc : (C (c*R) : PS) * (C b*X) = C (c*t)*X := by
    rw [←mul_assoc,←map_mul,mul_assoc,rb]
  rw [←map_mul,cc,←fac] at heq
  have hgood := reweight_good hg (ab.trans_le hU.le)
  have lg : Good (1-X : PS) := by simpa using linear_good 1
  have lv : atOne (1-X : PS)=0 := by simpa [atOne] using (linear_sum 1).tsum_eq
  have s := (mul_good (mul_good lg dg) hgood).of_norm.hasSum
  have z : atOne (((1-X)*D)*(rescale b H))=0 := by
    rw [mul_value (mul_good lg dg) hgood,mul_value lg dg,lv,zero_mul,zero_mul]
  change HasSum _ (atOne (((1-X)*D)*(rescale b H))) at s
  rw [z] at s
  have hs := s.sub (linear_sum (c*t))
  rw [heq] at hs
  simp only [map_add,add_sub_cancel_left] at hs
  have hv : HasSum (fun n => coeff n (rescale b E)) (c*t-1) := by
    rw [show c*t-1=0-(1-c*t) by ring]
    exact hs
  let a (n : ℕ) := (-1:ℝ)^n * coeff n E
  have norm_a (n) : ‖a n‖ = ‖coeff n E‖ := by simp [a,norm_mul,norm_pow]
  apply inverse_after_deflation D (rescale b H) (rescale b E) hct hu hU dc hgood heq hv a
  · simpa only [norm_a] using eg
  · intro n
    rw [coeff_rescale,bu]
    rw [show -u = (-1:ℝ)*u by ring,mul_pow]
    dsimp only [a]
    ring
  · simp only [norm_a]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right em (inv_nonneg.mpr (sub_nonneg.mpr hU.le))) margin
end
end PrimeReciprocal

namespace PrimeReciprocal
open PowerSeries Absolute
noncomputable section

private theorem product6 (x : PS) :
    Packed.value x Data6.h * Packed.value x (Mod6.primes.map Int.ofNat) =
      C (10^65:ℝ) - C ((10^65:ℝ)*(-1.24066419359798525565542786230683028084161371))*x + Packed.value x Data6.res := by
  change Packed.value x Data6.h * Packed.value x Data6.primesZ = _
  rw [Data6.identity]
  congr 1
  norm_num [Data6.target, Packed.value, map_ofNat, map_neg]
  ring

private theorem multiplier6 :
    Packed.value (0.81:ℝ) (Data6.h.map abs) ≤ 4*10^65 := by
  rw [show (0.81:ℝ) = 81/100 by norm_num]
  exact Data6.h_bound.le.trans (by norm_num)

private theorem residual6 :
    Packed.value (0.81:ℝ) (Data6.res.map abs) ≤ 0.0006*10^65 := by
  rw [show (0.81:ℝ) = 81/100 by norm_num]
  exact Data6.res_bound.le.trans (by norm_num)

private theorem error6 :
    (0.0006:ℝ) + 4*(10^10*601^2*0.81^600/(1-0.81*(602/601)^2)) ≤ 0.001 := by
  have h := (Rat.cast_le (K:=ℝ)).2 (by decide +kernel :
    (0.0006:ℚ) + 4*(10^10*601^2*0.81^600/(1-0.81*(602/601)^2)) ≤ 0.001)
  push_cast at h
  norm_num at h ⊢
  exact h

private theorem constant_ne {q : ℕ → ℕ} {D : PS} {t : ℝ}
    (q0 : q 0 ≠ 0) (fac : (1-X)*D=rescale t (primeSeries q)) : constantCoeff D ≠ 0 := by
  have e := congrArg (constantCoeff (R:=ℝ)) fac
  have z : constantCoeff D = (q 0 : ℝ) := by
    calc
      _ = constantCoeff ((1-X)*D) := by simp
      _ = coeff 0 (rescale t (primeSeries q)) := e.trans (coeff_zero_eq_constantCoeff_apply _).symm
      _ = _ := by simp [coeff_rescale,primeSeries,coeff_map]
  rw [z]
  exact_mod_cast q0

theorem inverse_6_of_growth (growth : ∀ n, 600≤n → (OMA.S_oeis_a225130.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2) :
    PrimeReciprocal.Transfer.H2 := by
  obtain ⟨H,E,hH,hE,equ,bd⟩ := prime_certificate OMA.S_oeis_a225130.q Mod6.primes
    Data6.h Data6.res (10^65) (-1.24066419359798525565542786230683028084161371) 0.81 0.0006 0.001
    (by norm_num) (by norm_num) Mod6.length_primes Mod6.exact_prime (by norm_num)
    growth product6 multiplier6 residual6 error6
  intro L lo hi D fac good
  have lim := mod_six_margin L lo hi
  have hL : L < 0 := by linarith
  have ht : L⁻¹ < 0 := inv_lt_zero.mpr hL
  have q0 : OMA.S_oeis_a225130.q 0 ≠ 0 := by
    rw [Mod6.exact_prime 0 (by decide)]
    decide
  exact inverse_from_radius (by norm_num) ht lim.2.1 hH hE equ bd lim.2.2
    (mul_ne_zero (by norm_num) ht.ne) (constant_ne q0 fac) fac good

theorem full_6_of_growth (growth : ∀ n, 600≤n → (OMA.S_oeis_a225130.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2) :
    type_of% @OMA.S_oeis_a225130.main :=
  PrimeReciprocal.Transfer.main (factor_6_of_growth growth) (inverse_6_of_growth growth)
end
end PrimeReciprocal

namespace KimberlingGrowth
open Finset

def primes (m x : ℕ) := (range (x+1)).filter (fun p => Nat.Prime p ∧ p % m = m-1)

end KimberlingGrowth

namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction

def char (m d : ℕ) : ℝ :=
  let c := if m = 6 then 3 else 4
  if d%c = 1 then 1 else if d%c = c-1 then -1 else 0

noncomputable def H (m t : ℕ) : ℝ := ∑ j ∈ Ioc 0 t, char m j / j
noncomputable def S (m t : ℕ) : ℝ := ∑ j ∈ Ioc 0 t, char m j * (Real.log j / j)
noncomputable def D (m t : ℕ) : ℝ := ∑ j ∈ Ioc 0 t, char m j * (Λ j / j)
noncomputable def A (t : ℕ) : ℝ := ∑ j ∈ Ioc 0 t, Λ j / j

end KimberlingGrowth

namespace KimberlingGrowth
open Finset

private def state (m i : ℕ) : ℝ :=
  if m=6 then (if i%3=1 then 1 else 0)
  else if i%4=1 ∨ i%4=2 then 1 else 0

private theorem state_range (m i : ℕ) : state m i=0 ∨ state m i=1 := by
  unfold state
  split_ifs <;> simp

private theorem transit (m i : ℕ) : char m (i+1) = state m (i+1) - state m i := by
  by_cases h : m=6
  · simp only [char,state,if_pos h]
    split_ifs <;> norm_num <;> omega
  · simp only [char,state,if_neg h]
    split_ifs <;> norm_num <;> omega

theorem char_mul (m a b : ℕ) : char m (a*b) = char m a * char m b := by
  by_cases h : m=6
  · simp only [char, if_pos h, Nat.mul_mod a b 3]
    have := Nat.mod_lt a (by decide : 0<3)
    have := Nat.mod_lt b (by decide : 0<3)
    interval_cases a%3 <;> interval_cases b%3 <;> norm_num
  · simp only [char, if_neg h, Nat.mul_mod a b 4]
    have := Nat.mod_lt a (by decide : 0<4)
    have := Nat.mod_lt b (by decide : 0<4)
    interval_cases a%4 <;> interval_cases b%4 <;> norm_num

theorem char_abs (m j : ℕ) : |char m j| ≤ 1 := by
  by_cases h : m=6 <;> simp only [char,h,if_false,if_true] <;> split_ifs <;> norm_num

private theorem weight_bounds (m s t : ℕ) (w : ℕ → ℝ)
    (hw : ∀ j, s < j → 0 ≤ w j) (down : ∀ j, s < j → w (j+1) ≤ w j) :
    -state m s * w (s+1) ≤ ∑ j ∈ Ioc s t, char m j*w j ∧
    ∑ j ∈ Ioc s t, char m j*w j ≤ (1-state m s)*w (s+1) := by
  by_cases hst : s < t
  · rw [← insert_Ioc_add_one_left_eq_Ioc hst, sum_insert (by simp),transit]
    obtain ⟨L,U⟩ := weight_bounds m (s+1) t w (fun j h => hw j (by omega))
      (fun j h => down j (by omega))
    have hw' := down (s+1) (by omega)
    rcases state_range m (s+1) with z|o
    · rw [z] at L U ⊢
      constructor <;> nlinarith
    · rw [o] at L U ⊢
      constructor <;> nlinarith
  · rw [Ioc_eq_empty_of_le (by omega),sum_empty]
    rcases state_range m s with eqs|eqs <;> rw [eqs] <;> have := hw (s+1) (by omega) <;> constructor <;> linarith
termination_by t-s

private theorem difference_sum (f : ℕ → ℝ) {s t : ℕ} (h : s≤t) :
    (∑ j ∈ Ioc 0 t, f j) - ∑ j ∈ Ioc 0 s, f j = ∑ j ∈ Ioc s t, f j := by
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le s) h,sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  ring

theorem H_error (m : ℕ) {s t : ℕ} (hst : s ≤ t) :
    |H m t - H m s| ≤ 1/((s:ℝ)+1) := by
  let w : ℕ → ℝ := fun j => 1/j
  have ⟨lo,hi⟩ := weight_bounds m s t w (fun j _ => by dsimp [w]; positivity)
    (fun j hj => by dsimp [w]; apply one_div_le_one_div_of_le (by exact_mod_cast (show 0<j by omega)); exact_mod_cast Nat.le_succ j)
  have interval : H m t - H m s = ∑ j ∈ Ioc s t, char m j*w j := by
    rw [H,H,difference_sum _ hst]
    simp only [w,div_eq_mul_inv, one_mul]
  rw [interval,abs_le]
  have : (0:ℝ) ≤ 1/((s:ℝ)+1) := by positivity
  rcases state_range m s with eqs|eqs <;> rw [eqs] at lo hi <;> dsimp [w] at lo hi ⊢ <;> push_cast at lo hi <;> constructor <;> linarith

theorem H_lower (m t : ℕ) (ht : 3≤t) : 1/2 ≤ H m t := by
  let w : ℕ → ℝ := fun j => 1/j
  have ⟨lo,_⟩ := weight_bounds m 3 t w (fun j _ => by dsimp [w]; positivity)
    (fun j hj => by dsimp [w]; apply one_div_le_one_div_of_le (by exact_mod_cast (show 0<j by omega)); exact_mod_cast Nat.le_succ j)
  have first : (1/2:ℝ) ≤ H m 3 := by
    rw [H,show Ioc 0 3 = ({1,2,3} : Finset ℕ) by decide]
    by_cases h : m=6 <;> norm_num [char,h]
  have z : state m 3=0 := by simp [state]
  rw [z,neg_zero, zero_mul] at lo
  have eq := difference_sum (fun j => char m j / j) ht
  change H m t - H m 3 = _ at eq
  simp only [w,one_div,←div_eq_mul_inv] at lo
  linarith

theorem S_abs (m t : ℕ) (ht : 2≤t) : |S m t| ≤ 1 := by
  let w : ℕ → ℝ := fun j => Real.log j / j
  have hlog : Real.log (3:ℝ) ≤ 3/2 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ) ≤2^2)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_lt_d9]
  have bounds := weight_bounds m 2 t w (fun j hj => div_nonneg
    (Real.log_nonneg (by exact_mod_cast (by omega : 1≤j))) (Nat.cast_nonneg _))
    (fun j hj => by
      apply Real.log_div_self_antitoneOn
      · exact Real.exp_one_lt_d9.le.trans (le_trans (by norm_num : (2.7182818286:ℝ) ≤ 3) (by exact_mod_cast (show 3≤j by omega)))
      · exact Real.exp_one_lt_d9.le.trans (le_trans (by norm_num : (2.7182818286:ℝ) ≤ 3) (by exact_mod_cast (show 3≤j+1 by omega)))
      · exact_mod_cast Nat.le_succ j)
  have small : |S m 2| ≤ 1/2 := by
    rw [S,show Ioc 0 2 = ({1,2} : Finset ℕ) by decide]
    by_cases h : m=6 <;> norm_num [char,h,abs_of_nonneg (by positivity : 0≤Real.log 2 / 2)] <;> linarith [Real.log_two_lt_d9]
  have eq := difference_sum (fun j => char m j*w j) ht
  change S m t - S m 2 = _ at eq
  rcases bounds with ⟨L,U⟩
  rcases state_range m 2 with eqs|eqs <;> rw [eqs] at L U <;>
    norm_num only [w,Nat.cast_ofNat] at L U <;> rw [abs_le] at small ⊢ <;>
    constructor <;> linarith

end KimberlingGrowth

namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction
open Real

theorem psi_bound (t : ℕ) (ht : 16^4≤t) : Chebyshev.psi t ≤ 2*t := by
  have h1 : (1:ℝ)≤t := by exact_mod_cast (by omega : 1≤t)
  have hpos : (0:ℝ)<t := by linarith
  let u := Real.sqrt (Real.sqrt t)
  have hu : 0<u := Real.sqrt_pos.2 (Real.sqrt_pos.2 hpos)
  have hu4 : u^4=(t:ℝ) := by
    dsimp [u]
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hpos.le]
  have u16 : (16:ℝ)≤u := by
    by_contra! h
    have := pow_lt_pow_left₀ h hu.le (by decide : (4:ℕ)≠0)
    rw [hu4] at this
    exact (not_lt_of_ge (by exact_mod_cast ht)) this
  have hlog : Real.log t ≤ 4*u := by
    rw [←hu4,Real.log_pow]
    have := Real.log_le_sub_one_of_pos hu
    norm_num; linarith
  have log4 : Real.log (4:ℝ) ≤ 3/2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  refine (Chebyshev.psi_le h1).trans ?_
  have su : Real.sqrt t = u^2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  rw [su,←hu4] at *
  have z1 := mul_le_mul_of_nonneg_right log4 (pow_nonneg hu.le 4)
  have z2 := mul_le_mul_of_nonneg_left hlog (show 0≤ 2*u^2 by positivity)
  have z3 := mul_nonneg (sub_nonneg.mpr u16) (pow_nonneg hu.le 3)
  nlinarith only [z1,z2,z3]

private theorem log_fact (t : ℕ) : (∑ j ∈ Ioc 0 t, Real.log j) = Real.log t.factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_Ioc_succ_top (by omega : 0≤t),ih,Nat.factorial_succ,Nat.cast_mul,Real.log_mul] <;>
      first | positivity | ring

private theorem factorial_sum (t : ℕ) :
    Real.log t.factorial = ∑ d ∈ Ioc 0 t, Λ d * (t / d : ℕ) := by
  rw [← log_fact]
  simpa only [ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log_apply] using
    ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum (ArithmeticFunction.vonMangoldt) t

theorem ordinary_bounds (t : ℕ) (ht : 16^4 ≤ t) :
    Real.log t - 1 ≤ A t ∧ A t ≤ Real.log t + 2 := by
  have htpos : 0 < t := by omega
  have htr : (0:ℝ)<t := by positivity
  have p := psi_bound t ht
  rw [Chebyshev.psi,Nat.floor_natCast] at p
  have blo : Real.log t.factorial ≤ A t * t := by
    rw [factorial_sum,A,sum_mul]
    apply sum_le_sum
    intro d hd
    have hd0 : (0:ℝ)<d := by exact_mod_cast (mem_Ioc.mp hd).1
    have fl : ((t/d:ℕ):ℝ) ≤ t/d := (le_div_iff₀ hd0).mpr (by exact_mod_cast Nat.div_mul_le_self t d)
    calc _ ≤ Λ d * ((t:ℝ)/d) := mul_le_mul_of_nonneg_left fl ArithmeticFunction.vonMangoldt_nonneg
         _ = _ := by ring
  have bup : A t * t ≤ Real.log t.factorial + ∑ d ∈ Ioc 0 t, Λ d := by
    rw [factorial_sum,A,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    have hd0 : 0<d := (mem_Ioc.mp hd).1
    have hdr : (0:ℝ)<d := by positivity
    have hfloor : (t:ℝ)/d ≤ ((t/d:ℕ):ℝ)+1 := by
      apply (div_le_iff₀ hdr).mpr
      rw [add_mul,one_mul]
      exact_mod_cast (Nat.lt_div_mul_add (a:=t) hd0).le
    have zz := mul_le_mul_of_nonneg_left hfloor (ArithmeticFunction.vonMangoldt_nonneg (n:=d))
    linarith only [show Λ d / d * (t:ℝ) = Λ d * ((t:ℝ)/d) by ring,zz]
  have fup : Real.log t.factorial ≤ t * Real.log t := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow t)
  have flo : t * Real.log t - t ≤ Real.log t.factorial := by
    have z := Real.pow_div_factorial_le_exp (t:ℝ) htr.le t
    have hh := Real.log_le_log (by positivity) z
    rw [Real.log_exp, Real.log_div (by positivity) (by positivity),Real.log_pow] at hh
    linarith
  constructor
  · exact le_of_mul_le_mul_right (by linarith) htr
  · exact le_of_mul_le_mul_right (by linarith) htr

end KimberlingGrowth
/-! Finite twisted divisor convolution -/

namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction

private theorem convolution (m t : ℕ) :
    S m t = ∑ d ∈ Ioc 0 t, (char m d * (Λ d / d)) * H m (t/d) := by
  let F : ArithmeticFunction ℝ := ⟨fun d => char m d*(Λ d/d),by simp⟩
  let G : ArithmeticFunction ℝ := ⟨fun j => char m j/j,by simp⟩
  change _ = ∑ d ∈ Ioc 0 t, F d * ∑ j ∈ Ioc 0 (t/d), G j
  rw [←ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  apply sum_congr rfl
  intro j _
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => F a * G b)]
  rw [show char m j*(Real.log j/j) = (char m j/j) * (∑ d ∈ j.divisors, Λ d) by
    rw [ArithmeticFunction.vonMangoldt_sum]; ring, mul_sum]
  apply sum_congr rfl
  intro d hd
  have fac : d*(j/d)=j := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  change char m j / j * Λ d = (char m d*(Λ d/d)) * (char m (j/d)/(j/d:ℕ))
  rw [←fac, char_mul, Nat.cast_mul]
  simp only [fac]
  field_simp

theorem twisted_bounds (m t X : ℕ) (ht : 16^4≤t) (hX : t≤X) : |D m t| ≤ 6 := by
  have htpos : 0<t := by omega
  have htr : (0:ℝ)<t := by positivity
  have heq : D m t * H m X - S m t =
      ∑ d ∈ Ioc 0 t, char m d * (Λ d / d) * (H m X - H m (t/d)) := by
    rw [D,convolution,sum_mul,←sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have err : |D m t * H m X - S m t| ≤ 2 := by
    rw [heq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ d ∈ Ioc 0 t, Λ d / t := by
             apply sum_le_sum
             intro d hd
             have hd0 := (mem_Ioc.mp hd).1
             have hdr : (0:ℝ)<d := by positivity
             have err := H_error m (s:=t/d) (t:=X) ((Nat.div_le_self t d).trans hX)
             have rat : (1:ℝ)/((t/d:ℕ)+1:ℝ) ≤ (d:ℝ)/t := by
               apply (div_le_div_iff₀ (by positivity) htr).mpr
               have hh : (t:ℝ) ≤ ((t/d:ℕ):ℝ)*d + d := by exact_mod_cast (Nat.lt_div_mul_add (a:=t) hd0).le
               linarith
             rw [abs_mul,abs_mul,abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hdr.le)]
             calc _ ≤ (1*(Λ d / d))*((d:ℝ)/t) := by
                       gcongr
                       · exact char_abs m d
                       · exact err.trans rat
                  _ = _ := by field_simp
         _ ≤ 2 := by
             rw [←sum_div,div_le_iff₀ htr]
             simpa only [Chebyshev.psi,Nat.floor_natCast] using psi_bound t ht
  have mulbound : |D m t*H m X| ≤ 3 := by
    simpa only [sub_add_cancel] using (abs_add_le (D m t*H m X - S m t) (S m t)).trans
      (show |D m t*H m X - S m t| + |S m t| ≤ 3 by linarith [S_abs m t (by omega)])
  have hs := H_lower m X (by omega)
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ H m X)] at mulbound
  nlinarith [mul_nonneg (abs_nonneg (D m t)) (sub_nonneg.mpr hs)]

end KimberlingGrowth
/-! Grouping prime powers by their actual prime base -/

namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction

theorem reciprocal_doubling (s : Finset ℕ) (Y : ℕ) (hY : 0 < Y)
    (lo : ∀ d∈s, Y≤d) (sep : ∀ a∈s, ∀ b∈s, a<b → 2*a≤b) :
    (∑ d∈s, (1:ℝ)/d) ≤ 2/Y := by
  induction s using Finset.strongInductionOn generalizing Y with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|ns
    · simp [le_of_lt (show (0:ℝ)<2/Y by positivity)]
    let a := s.min' ns
    have ha : a∈s := s.min'_mem ns
    have pos : 0 < a := hY.trans_le (lo _ ha)
    have er : ∀ b∈s.erase a, 2*a≤b := by
      intro b hb
      obtain ⟨ne,bs⟩ := mem_erase.mp hb
      exact sep a ha b bs (lt_of_le_of_ne (s.min'_le _ bs) ne.symm)
    have tail := ih (s.erase a) (erase_ssubset ha) (2*a) (by omega) er
      (fun _ hx _ hy => sep _ (mem_of_mem_erase hx) _ (mem_of_mem_erase hy))
    rw [←s.add_sum_erase (fun d : ℕ => (1:ℝ)/d) ha]
    have positive : (0:ℝ)<a := by exact_mod_cast pos
    calc
      _ ≤ 1/(a:ℝ) + 2/(2*a:ℕ) := add_le_add_right tail _
      _ = 2/(a:ℝ) := by push_cast; field_simp; ring
      _ ≤ 2/(Y:ℝ) := by gcongr; exact_mod_cast lo a ha

private theorem pow_separated {p i j : ℕ} (hp : 2≤p) (hlt : p^i<p^j) : 2*p^i≤p^j := by
  have hij : i<j := by
    by_contra! h
    exact hlt.not_ge (Nat.pow_le_pow_right (by omega) h)
  calc 2*p^i ≤ p*p^i := Nat.mul_le_mul_right _ hp
       _ = p^(i+1) := by rw [pow_succ']; 
       _ ≤ p^j := Nat.pow_le_pow_right (by omega) hij

private theorem base_support {m Y X d : ℕ} (hm : m=4 ∨ m=6) (hy : 0<Y)
    (h : d∈Ioc Y X) (hd : IsPrimePow d) (hc : char m d≠1) :
    d.minFac∈insert 2 (insert 3 (primes m X)) := by
  obtain ⟨lo,hi⟩ := mem_Ioc.mp h
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have small : p≤X := (Nat.minFac_le (by omega : 0<d)).trans hi
  have eqn : p^(d.factorization p)=d := hd.minFac_pow_factorization_eq
  by_cases two : p=2
  · exact mem_insert.mpr (.inl two)
  by_cases three : p=3
  · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl three)))
  refine mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_range.mpr (by omega : p<X+1), hp, ?_⟩))))
  have odd := hp.eq_two_or_odd.resolve_left two
  rcases hm with rfl|rfl
  · change p%4=3
    have one : p%4≠1 := by
      intro a
      apply hc
      have e : d%4=1 := by rw [←eqn,Nat.pow_mod,a,one_pow]; decide
      simp [char,e]
    omega
  · change p%6=5
    have nz : p%3≠0 := by
      intro h
      have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
      omega
    have one : p%3≠1 := by
      intro a
      apply hc
      have e : d%3=1 := by rw [←eqn,Nat.pow_mod,a,one_pow]; decide
      simp [char,e]
    omega

theorem mass_upper (m Y X : ℕ) (hm : m=4 ∨ m=6) (hy : 0<Y) (hxy : Y≤X) :
    (∑ d ∈ Ioc Y X, (1-char m d)*(Λ d / d)) ≤
      4*(((primes m X).card:ℝ)+2)*Real.log X/Y := by
  classical
  let S := (Ioc Y X).filter (fun d=> IsPrimePow d ∧ char m d≠1)
  let B := insert 2 (insert 3 (primes m X))
  let w (d : ℕ) := (1-char m d)*(Λ d / d)
  have hx : 0<X := hy.trans_le hxy
  have lx : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hx)
  have selected : ∑ d∈S, w d = ∑ d∈Ioc Y X, w d := by
    refine sum_subset_zero_on_sdiff (filter_subset _ _) ?_ (fun _ _ => rfl)
    intro d hd
    obtain ⟨mem,neg⟩ := mem_sdiff.mp hd
    by_cases pp : IsPrimePow d
    · have e : char m d=1 := by
        by_contra n
        exact neg (mem_filter.mpr ⟨mem,pp,n⟩)
      simp [w,e]
    · simp [w,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr pp]
  have maps (d) (h : d∈S) : d.minFac∈B := by
    obtain ⟨hi,pp,c⟩ := mem_filter.mp h
    exact base_support hm hy hi pp c
  have fiber (p : ℕ) : (∑ d∈S.filter (fun d=>d.minFac=p), w d) ≤ 4*Real.log X/Y := by
    let F := S.filter (fun d=>d.minFac=p)
    have desc {d} (h : d∈F) : Y<d ∧ d≤X ∧ IsPrimePow d ∧ d.minFac=p := by
      obtain ⟨hs,base⟩ := mem_filter.mp h
      obtain ⟨hi,pp,-⟩ := mem_filter.mp hs
      exact ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2,pp,base⟩
    have sep : ∀ a∈F, ∀ b∈F, a<b → 2*a≤b := by
      intro a ha b hb h
      obtain ⟨aY,_,pa,ea⟩ := desc ha
      obtain ⟨_,_,pb,eb⟩ := desc hb
      have hp : 2≤p := ea ▸ (Nat.minFac_prime (by omega : a≠1)).two_le
      have ai := pa.minFac_pow_factorization_eq
      have bj := pb.minFac_pow_factorization_eq
      rw [ea] at ai
      rw [eb] at bj
      exact ai ▸ bj ▸ pow_separated hp (show p^(a.factorization p)<p^(b.factorization p) by simpa only [ai,bj])
    have mass := reciprocal_doubling F Y hy (fun d h => (desc h).1.le) sep
    have single (d) (h : d∈F) : w d ≤ (2*Real.log X) * (1/d) := by
      obtain ⟨l,u,pp,_⟩ := desc h
      have dpos : 0<d := by omega
      have lp : Real.log (d.minFac:ℝ) ≤ Real.log X := Real.log_le_log
        (by exact_mod_cast Nat.minFac_pos d) (by exact_mod_cast (Nat.minFac_le dpos).trans u)
      have char_bound : 1-char m d ≤ 2 := by
        unfold char
        by_cases e : m=6 <;> simp only [e,if_true,if_false] <;> split_ifs <;> norm_num
      have den : (0:ℝ) ≤ d := by positivity
      calc
        w d ≤ 2*(Λ d / d) := mul_le_mul_of_nonneg_right char_bound (div_nonneg ArithmeticFunction.vonMangoldt_nonneg den)
        _ ≤ 2*(Real.log X / d) := by rw [ArithmeticFunction.vonMangoldt_apply,if_pos pp]; gcongr
        _ = _ := by ring
    calc
      _ ≤ ∑ d∈F,(2*Real.log X)*(1/d) := sum_le_sum single
      _ = (2*Real.log X)*∑ d∈F,(1/(d:ℝ)) := (mul_sum ..).symm
      _ ≤ (2*Real.log X)*(2/Y) := mul_le_mul_of_nonneg_left mass (by positivity)
      _ = _ := by ring
  have bd : B.card≤(primes m X).card+2 := by
    have h₁ := card_insert_le 2 (insert 3 (primes m X))
    have h₂ := card_insert_le 3 (primes m X)
    dsimp [B];omega
  change (∑ d∈Ioc Y X,w d) ≤ _
  rw [←selected,←sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ _p∈B, (4*Real.log X/(Y:ℝ)) := sum_le_sum (fun p _ => fiber p)
    _ = (B.card:ℝ)*(4*Real.log X/Y) := by simp
    _ ≤ (((primes m X).card:ℝ)+2)*(4*Real.log X/Y) := by gcongr; exact_mod_cast bd
    _ = _ := by ring

end KimberlingGrowth
/-! Unconditional quadratic growth of the registered prime stream -/

namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction

private theorem mass_lower (m Y X : ℕ) (hy : 16^4≤Y) (hxy : Y≤X) :
    Real.log X - Real.log Y - 15 ≤ ∑ d ∈ Ioc Y X, (1-char m d)*(Λ d / d) := by
  have z1 := (ordinary_bounds X (hy.trans hxy)).1
  have z2 := (ordinary_bounds Y hy).2
  have z3 := (abs_le.mp (twisted_bounds m X X (hy.trans hxy) le_rfl)).2
  have z4 := (abs_le.mp (twisted_bounds m Y X hy hxy)).1
  have e1 := sum_Ioc_consecutive (fun d : ℕ => Λ d / (d:ℝ)) (Nat.zero_le Y) hxy
  have e2 := sum_Ioc_consecutive (fun d : ℕ => char m d*(Λ d / (d:ℝ))) (Nat.zero_le Y) hxy
  change A Y + _ = A X at e1
  change D m Y + _ = D m X at e2
  simp only [sub_mul,one_mul,sum_sub_distrib]
  linarith only [z1,z2,z3,z4,e1,e2]

private theorem numeric_impossible (y n c L : ℝ) (hn : 0≤n)
    (hy : y=100000*(n+1)) (hc : c≤n) (hl : 16<L)
    (bad : L-15 ≤ 4*(c+2)*(2*L)/y) : False := by
  have hy0 : 0<y := by linarith
  have z := (le_div_iff₀ hy0).mp bad
  have a := mul_le_mul_of_nonneg_right hc (by linarith : 0≤8*L)
  have g1 := mul_nonneg hn (by linarith : 0 ≤ L - 16)
  rw [hy] at z
  nlinarith only [z,a,g1,hn,hl]

theorem elementary_growth (m : ℕ) (hm : m=4 ∨ m=6) (n : ℕ) (hn : 600≤n) :
    (Nat.nth (fun p => Nat.Prime p ∧ p%m=m-1) n : ℝ) ≤ 10^10*((n:ℝ)+1)^2 := by
  let Y : ℕ := 100000*(n+1)
  let X : ℕ := Y^2
  have hy : 16^4≤Y := by dsimp [Y]; omega
  have yp : 0<Y := by omega
  have hxy : Y≤X := by dsimp [X]; nlinarith
  have ep : (X:ℝ) = (Y:ℝ)^2 := by simp [X]
  have logX : Real.log X = 2*Real.log Y := by rw [ep,Real.log_pow];norm_num
  have hl3 : 1 < Real.log (3:ℝ) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (Real.exp_one_lt_d9.trans (by norm_num))
  have ly : 16 < Real.log (Y:ℝ) := by
    have z := Real.log_le_log (by positivity : (0:ℝ)<3^16)
      (show (3:ℝ)^16 ≤ Y by exact_mod_cast (by dsimp [Y]; omega : 3^16 ≤ Y))
    rw [Real.log_pow] at z
    norm_num at z
    linarith
  have enough : n < (primes m X).card := by
    by_contra! hc
    have bad := (mass_lower m Y X hy hxy).trans (mass_upper m Y X hm yp hxy)
    rw [logX] at bad
    apply numeric_impossible (Y:ℝ) (n:ℝ) ((primes m X).card:ℝ) (Real.log Y) (Nat.cast_nonneg _)
      (by norm_num [Y]) (by exact_mod_cast hc) ly
    linarith only [bad]
  have low := Nat.nth_lt_of_lt_count (p := fun p => Nat.Prime p ∧ p%m=m-1)
    (by simpa only [Nat.count_eq_card_filter_range,primes] using enough : n < Nat.count (fun p => Nat.Prime p ∧ p%m=m-1) (X+1))
  have e : (X:ℝ)=10^10*((n:ℝ)+1)^2 := by rw [ep]; push_cast [Y]; ring
  rw [←e]
  exact_mod_cast Nat.le_of_lt_succ low

theorem growth6_unconditional (n : ℕ) (hn : 600≤n) :
    (OMA.S_oeis_a225130.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2 := elementary_growth 6 (Or.inr rfl) n hn

end KimberlingGrowth
theorem OMA.solution : type_of% @OMA.S_oeis_a225130.main :=
  PrimeReciprocal.full_6_of_growth KimberlingGrowth.growth6_unconditional
