import OMAStatements.S_oeis_a225128
/-! A full proof of the registered reciprocal coefficient limit for the primes congruent to 3 modulo 4. The arithmetic estimate uses finite real character sums and the ordinary Chebyshev bound. The analytic estimate certifies a finite multiplier, divides out the negative real zero and controls the inverse by absolute sums of coefficients. -/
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
  let P : PowerSeries ℚ := PowerSeries.mk fun n => (OMA.S_oeis_a225128.q n : ℚ)
  ∃ L : ℝ, -1.370819406 < L ∧ L ≤ -1.370819405 ∧ ∃ D : PowerSeries ℝ,
    (1 - X) * D = rescale L⁻¹ (PowerSeries.map (Rat.castHom ℝ) P) ∧
    Summable (fun n => ‖coeff n D‖)

def H2 : Prop :=
  let P : PowerSeries ℚ := PowerSeries.mk fun n => (OMA.S_oeis_a225128.q n : ℚ)
  ∀ L : ℝ, -1.370819406 < L → L ≤ -1.370819405 → ∀ D : PowerSeries ℝ,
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

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225128.main := by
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

namespace Mod4

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_150 : List ℕ := [3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 139]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_150_eq : (List.range' 0 150).filter (sieve 4) = p0_150 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p150_301 : List ℕ := [151, 163, 167, 179, 191, 199, 211, 223, 227, 239, 251, 263, 271, 283]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p150_301_eq : (List.range' 150 151).filter (sieve 4) = p150_301 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_301 := p0_150 ++ p150_301

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_301_eq : (List.range' 0 301).filter (sieve 4) = p0_301 := by
  have join := List.range'_append_1 (s:=0) (m:=150) (n:=151)
  change (List.range' 0 (150+151)).filter _ = _
  rw [← join,List.filter_append,p0_150_eq,p150_301_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p301_451 : List ℕ := [307, 311, 331, 347, 359, 367, 379, 383, 419, 431, 439, 443]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p301_451_eq : (List.range' 301 150).filter (sieve 4) = p301_451 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p451_602 : List ℕ := [463, 467, 479, 487, 491, 499, 503, 523, 547, 563, 571, 587, 599]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p451_602_eq : (List.range' 451 151).filter (sieve 4) = p451_602 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p301_602 := p301_451 ++ p451_602

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p301_602_eq : (List.range' 301 301).filter (sieve 4) = p301_602 := by
  have join := List.range'_append_1 (s:=301) (m:=150) (n:=151)
  change (List.range' 301 (150+151)).filter _ = _
  rw [← join,List.filter_append,p301_451_eq,p451_602_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_602 := p0_301 ++ p301_602

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_602_eq : (List.range' 0 602).filter (sieve 4) = p0_602 := by
  have join := List.range'_append_1 (s:=0) (m:=301) (n:=301)
  change (List.range' 0 (301+301)).filter _ = _
  rw [← join,List.filter_append,p0_301_eq,p301_602_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p602_752 : List ℕ := [607, 619, 631, 643, 647, 659, 683, 691, 719, 727, 739, 743, 751]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p602_752_eq : (List.range' 602 150).filter (sieve 4) = p602_752 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p752_903 : List ℕ := [787, 811, 823, 827, 839, 859, 863, 883, 887]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p752_903_eq : (List.range' 752 151).filter (sieve 4) = p752_903 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p602_903 := p602_752 ++ p752_903

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p602_903_eq : (List.range' 602 301).filter (sieve 4) = p602_903 := by
  have join := List.range'_append_1 (s:=602) (m:=150) (n:=151)
  change (List.range' 602 (150+151)).filter _ = _
  rw [← join,List.filter_append,p602_752_eq,p752_903_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p903_1054 : List ℕ := [907, 911, 919, 947, 967, 971, 983, 991, 1019, 1031, 1039, 1051]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p903_1054_eq : (List.range' 903 151).filter (sieve 4) = p903_1054 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1054_1205 : List ℕ := [1063, 1087, 1091, 1103, 1123, 1151, 1163, 1171, 1187]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1054_1205_eq : (List.range' 1054 151).filter (sieve 4) = p1054_1205 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p903_1205 := p903_1054 ++ p1054_1205

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p903_1205_eq : (List.range' 903 302).filter (sieve 4) = p903_1205 := by
  have join := List.range'_append_1 (s:=903) (m:=151) (n:=151)
  change (List.range' 903 (151+151)).filter _ = _
  rw [← join,List.filter_append,p903_1054_eq,p1054_1205_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p602_1205 := p602_903 ++ p903_1205

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p602_1205_eq : (List.range' 602 603).filter (sieve 4) = p602_1205 := by
  have join := List.range'_append_1 (s:=602) (m:=301) (n:=302)
  change (List.range' 602 (301+302)).filter _ = _
  rw [← join,List.filter_append,p602_903_eq,p903_1205_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_1205 := p0_602 ++ p602_1205

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_1205_eq : (List.range' 0 1205).filter (sieve 4) = p0_1205 := by
  have join := List.range'_append_1 (s:=0) (m:=602) (n:=603)
  change (List.range' 0 (602+603)).filter _ = _
  rw [← join,List.filter_append,p0_602_eq,p602_1205_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1205_1355 : List ℕ := [1223, 1231, 1259, 1279, 1283, 1291, 1303, 1307, 1319, 1327]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1205_1355_eq : (List.range' 1205 150).filter (sieve 4) = p1205_1355 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1355_1506 : List ℕ := [1367, 1399, 1423, 1427, 1439, 1447, 1451, 1459, 1471, 1483, 1487, 1499]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1355_1506_eq : (List.range' 1355 151).filter (sieve 4) = p1355_1506 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1205_1506 := p1205_1355 ++ p1355_1506

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1205_1506_eq : (List.range' 1205 301).filter (sieve 4) = p1205_1506 := by
  have join := List.range'_append_1 (s:=1205) (m:=150) (n:=151)
  change (List.range' 1205 (150+151)).filter _ = _
  rw [← join,List.filter_append,p1205_1355_eq,p1355_1506_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1506_1657 : List ℕ := [1511, 1523, 1531, 1543, 1559, 1567, 1571, 1579, 1583, 1607, 1619, 1627]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1506_1657_eq : (List.range' 1506 151).filter (sieve 4) = p1506_1657 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1657_1808 : List ℕ := [1663, 1667, 1699, 1723, 1747, 1759, 1783, 1787]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1657_1808_eq : (List.range' 1657 151).filter (sieve 4) = p1657_1808 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1506_1808 := p1506_1657 ++ p1657_1808

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1506_1808_eq : (List.range' 1506 302).filter (sieve 4) = p1506_1808 := by
  have join := List.range'_append_1 (s:=1506) (m:=151) (n:=151)
  change (List.range' 1506 (151+151)).filter _ = _
  rw [← join,List.filter_append,p1506_1657_eq,p1657_1808_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1205_1808 := p1205_1506 ++ p1506_1808

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1205_1808_eq : (List.range' 1205 603).filter (sieve 4) = p1205_1808 := by
  have join := List.range'_append_1 (s:=1205) (m:=301) (n:=302)
  change (List.range' 1205 (301+302)).filter _ = _
  rw [← join,List.filter_append,p1205_1506_eq,p1506_1808_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1808_1958 : List ℕ := [1811, 1823, 1831, 1847, 1867, 1871, 1879, 1907, 1931, 1951]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1808_1958_eq : (List.range' 1808 150).filter (sieve 4) = p1808_1958 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1958_2109 : List ℕ := [1979, 1987, 1999, 2003, 2011, 2027, 2039, 2063, 2083, 2087, 2099]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1958_2109_eq : (List.range' 1958 151).filter (sieve 4) = p1958_2109 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1808_2109 := p1808_1958 ++ p1958_2109

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1808_2109_eq : (List.range' 1808 301).filter (sieve 4) = p1808_2109 := by
  have join := List.range'_append_1 (s:=1808) (m:=150) (n:=151)
  change (List.range' 1808 (150+151)).filter _ = _
  rw [← join,List.filter_append,p1808_1958_eq,p1958_2109_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2109_2260 : List ℕ := [2111, 2131, 2143, 2179, 2203, 2207, 2239, 2243, 2251]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2109_2260_eq : (List.range' 2109 151).filter (sieve 4) = p2109_2260 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2260_2411 : List ℕ := [2267, 2287, 2311, 2339, 2347, 2351, 2371, 2383, 2399]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2260_2411_eq : (List.range' 2260 151).filter (sieve 4) = p2260_2411 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2109_2411 := p2109_2260 ++ p2260_2411

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2109_2411_eq : (List.range' 2109 302).filter (sieve 4) = p2109_2411 := by
  have join := List.range'_append_1 (s:=2109) (m:=151) (n:=151)
  change (List.range' 2109 (151+151)).filter _ = _
  rw [← join,List.filter_append,p2109_2260_eq,p2260_2411_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1808_2411 := p1808_2109 ++ p2109_2411

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1808_2411_eq : (List.range' 1808 603).filter (sieve 4) = p1808_2411 := by
  have join := List.range'_append_1 (s:=1808) (m:=301) (n:=302)
  change (List.range' 1808 (301+302)).filter _ = _
  rw [← join,List.filter_append,p1808_2109_eq,p2109_2411_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1205_2411 := p1205_1808 ++ p1808_2411

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1205_2411_eq : (List.range' 1205 1206).filter (sieve 4) = p1205_2411 := by
  have join := List.range'_append_1 (s:=1205) (m:=603) (n:=603)
  change (List.range' 1205 (603+603)).filter _ = _
  rw [← join,List.filter_append,p1205_1808_eq,p1808_2411_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_2411 := p0_1205 ++ p1205_2411

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_2411_eq : (List.range' 0 2411).filter (sieve 4) = p0_2411 := by
  have join := List.range'_append_1 (s:=0) (m:=1205) (n:=1206)
  change (List.range' 0 (1205+1206)).filter _ = _
  rw [← join,List.filter_append,p0_1205_eq,p1205_2411_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2411_2561 : List ℕ := [2411, 2423, 2447, 2459, 2467, 2503, 2531, 2539, 2543, 2551]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2411_2561_eq : (List.range' 2411 150).filter (sieve 4) = p2411_2561 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2561_2712 : List ℕ := [2579, 2591, 2647, 2659, 2663, 2671, 2683, 2687, 2699, 2707, 2711]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2561_2712_eq : (List.range' 2561 151).filter (sieve 4) = p2561_2712 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2411_2712 := p2411_2561 ++ p2561_2712

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2411_2712_eq : (List.range' 2411 301).filter (sieve 4) = p2411_2712 := by
  have join := List.range'_append_1 (s:=2411) (m:=150) (n:=151)
  change (List.range' 2411 (150+151)).filter _ = _
  rw [← join,List.filter_append,p2411_2561_eq,p2561_2712_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2712_2862 : List ℕ := [2719, 2731, 2767, 2791, 2803, 2819, 2843, 2851]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2712_2862_eq : (List.range' 2712 150).filter (sieve 4) = p2712_2862 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2862_3013 : List ℕ := [2879, 2887, 2903, 2927, 2939, 2963, 2971, 2999, 3011]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2862_3013_eq : (List.range' 2862 151).filter (sieve 4) = p2862_3013 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2712_3013 := p2712_2862 ++ p2862_3013

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2712_3013_eq : (List.range' 2712 301).filter (sieve 4) = p2712_3013 := by
  have join := List.range'_append_1 (s:=2712) (m:=150) (n:=151)
  change (List.range' 2712 (150+151)).filter _ = _
  rw [← join,List.filter_append,p2712_2862_eq,p2862_3013_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2411_3013 := p2411_2712 ++ p2712_3013

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2411_3013_eq : (List.range' 2411 602).filter (sieve 4) = p2411_3013 := by
  have join := List.range'_append_1 (s:=2411) (m:=301) (n:=301)
  change (List.range' 2411 (301+301)).filter _ = _
  rw [← join,List.filter_append,p2411_2712_eq,p2712_3013_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3013_3163 : List ℕ := [3019, 3023, 3067, 3079, 3083, 3119]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3013_3163_eq : (List.range' 3013 150).filter (sieve 4) = p3013_3163 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3163_3314 : List ℕ := [3163, 3167, 3187, 3191, 3203, 3251, 3259, 3271, 3299, 3307]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3163_3314_eq : (List.range' 3163 151).filter (sieve 4) = p3163_3314 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3013_3314 := p3013_3163 ++ p3163_3314

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3013_3314_eq : (List.range' 3013 301).filter (sieve 4) = p3013_3314 := by
  have join := List.range'_append_1 (s:=3013) (m:=150) (n:=151)
  change (List.range' 3013 (150+151)).filter _ = _
  rw [← join,List.filter_append,p3013_3163_eq,p3163_3314_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3314_3465 : List ℕ := [3319, 3323, 3331, 3343, 3347, 3359, 3371, 3391, 3407, 3463]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3314_3465_eq : (List.range' 3314 151).filter (sieve 4) = p3314_3465 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3465_3616 : List ℕ := [3467, 3491, 3499, 3511, 3527, 3539, 3547, 3559, 3571, 3583, 3607]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3465_3616_eq : (List.range' 3465 151).filter (sieve 4) = p3465_3616 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3314_3616 := p3314_3465 ++ p3465_3616

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3314_3616_eq : (List.range' 3314 302).filter (sieve 4) = p3314_3616 := by
  have join := List.range'_append_1 (s:=3314) (m:=151) (n:=151)
  change (List.range' 3314 (151+151)).filter _ = _
  rw [← join,List.filter_append,p3314_3465_eq,p3465_3616_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3013_3616 := p3013_3314 ++ p3314_3616

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3013_3616_eq : (List.range' 3013 603).filter (sieve 4) = p3013_3616 := by
  have join := List.range'_append_1 (s:=3013) (m:=301) (n:=302)
  change (List.range' 3013 (301+302)).filter _ = _
  rw [← join,List.filter_append,p3013_3314_eq,p3314_3616_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2411_3616 := p2411_3013 ++ p3013_3616

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2411_3616_eq : (List.range' 2411 1205).filter (sieve 4) = p2411_3616 := by
  have join := List.range'_append_1 (s:=2411) (m:=602) (n:=603)
  change (List.range' 2411 (602+603)).filter _ = _
  rw [← join,List.filter_append,p2411_3013_eq,p3013_3616_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3616_3766 : List ℕ := [3623, 3631, 3643, 3659, 3671, 3691, 3719, 3727, 3739]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3616_3766_eq : (List.range' 3616 150).filter (sieve 4) = p3616_3766 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3766_3917 : List ℕ := [3767, 3779, 3803, 3823, 3847, 3851, 3863, 3907, 3911]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3766_3917_eq : (List.range' 3766 151).filter (sieve 4) = p3766_3917 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3616_3917 := p3616_3766 ++ p3766_3917

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3616_3917_eq : (List.range' 3616 301).filter (sieve 4) = p3616_3917 := by
  have join := List.range'_append_1 (s:=3616) (m:=150) (n:=151)
  change (List.range' 3616 (150+151)).filter _ = _
  rw [← join,List.filter_append,p3616_3766_eq,p3766_3917_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3917_4068 : List ℕ := [3919, 3923, 3931, 3943, 3947, 3967, 4003, 4007, 4019, 4027, 4051]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3917_4068_eq : (List.range' 3917 151).filter (sieve 4) = p3917_4068 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4068_4219 : List ℕ := [4079, 4091, 4099, 4111, 4127, 4139, 4159, 4211]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4068_4219_eq : (List.range' 4068 151).filter (sieve 4) = p4068_4219 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3917_4219 := p3917_4068 ++ p4068_4219

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3917_4219_eq : (List.range' 3917 302).filter (sieve 4) = p3917_4219 := by
  have join := List.range'_append_1 (s:=3917) (m:=151) (n:=151)
  change (List.range' 3917 (151+151)).filter _ = _
  rw [← join,List.filter_append,p3917_4068_eq,p4068_4219_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3616_4219 := p3616_3917 ++ p3917_4219

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3616_4219_eq : (List.range' 3616 603).filter (sieve 4) = p3616_4219 := by
  have join := List.range'_append_1 (s:=3616) (m:=301) (n:=302)
  change (List.range' 3616 (301+302)).filter _ = _
  rw [← join,List.filter_append,p3616_3917_eq,p3917_4219_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4219_4369 : List ℕ := [4219, 4231, 4243, 4259, 4271, 4283, 4327, 4339, 4363]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4219_4369_eq : (List.range' 4219 150).filter (sieve 4) = p4219_4369 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4369_4520 : List ℕ := [4391, 4423, 4447, 4451, 4463, 4483, 4507, 4519]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4369_4520_eq : (List.range' 4369 151).filter (sieve 4) = p4369_4520 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4219_4520 := p4219_4369 ++ p4369_4520

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4219_4520_eq : (List.range' 4219 301).filter (sieve 4) = p4219_4520 := by
  have join := List.range'_append_1 (s:=4219) (m:=150) (n:=151)
  change (List.range' 4219 (150+151)).filter _ = _
  rw [← join,List.filter_append,p4219_4369_eq,p4369_4520_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4520_4671 : List ℕ := [4523, 4547, 4567, 4583, 4591, 4603, 4639, 4643, 4651, 4663]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4520_4671_eq : (List.range' 4520 151).filter (sieve 4) = p4520_4671 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4671_4822 : List ℕ := [4679, 4691, 4703, 4723, 4751, 4759, 4783, 4787, 4799]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4671_4822_eq : (List.range' 4671 151).filter (sieve 4) = p4671_4822 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4520_4822 := p4520_4671 ++ p4671_4822

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4520_4822_eq : (List.range' 4520 302).filter (sieve 4) = p4520_4822 := by
  have join := List.range'_append_1 (s:=4520) (m:=151) (n:=151)
  change (List.range' 4520 (151+151)).filter _ = _
  rw [← join,List.filter_append,p4520_4671_eq,p4671_4822_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4219_4822 := p4219_4520 ++ p4520_4822

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4219_4822_eq : (List.range' 4219 603).filter (sieve 4) = p4219_4822 := by
  have join := List.range'_append_1 (s:=4219) (m:=301) (n:=302)
  change (List.range' 4219 (301+302)).filter _ = _
  rw [← join,List.filter_append,p4219_4520_eq,p4520_4822_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3616_4822 := p3616_4219 ++ p4219_4822

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3616_4822_eq : (List.range' 3616 1206).filter (sieve 4) = p3616_4822 := by
  have join := List.range'_append_1 (s:=3616) (m:=603) (n:=603)
  change (List.range' 3616 (603+603)).filter _ = _
  rw [← join,List.filter_append,p3616_4219_eq,p4219_4822_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2411_4822 := p2411_3616 ++ p3616_4822

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2411_4822_eq : (List.range' 2411 2411).filter (sieve 4) = p2411_4822 := by
  have join := List.range'_append_1 (s:=2411) (m:=1205) (n:=1206)
  change (List.range' 2411 (1205+1206)).filter _ = _
  rw [← join,List.filter_append,p2411_3616_eq,p3616_4822_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_4822 := p0_2411 ++ p2411_4822

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_4822_eq : (List.range' 0 4822).filter (sieve 4) = p0_4822 := by
  have join := List.range'_append_1 (s:=0) (m:=2411) (n:=2411)
  change (List.range' 0 (2411+2411)).filter _ = _
  rw [← join,List.filter_append,p0_2411_eq,p2411_4822_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4822_4972 : List ℕ := [4831, 4871, 4903, 4919, 4931, 4943, 4951, 4967]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4822_4972_eq : (List.range' 4822 150).filter (sieve 4) = p4822_4972 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4972_5123 : List ℕ := [4987, 4999, 5003, 5011, 5023, 5039, 5051, 5059, 5087, 5099, 5107, 5119]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4972_5123_eq : (List.range' 4972 151).filter (sieve 4) = p4972_5123 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4822_5123 := p4822_4972 ++ p4972_5123

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4822_5123_eq : (List.range' 4822 301).filter (sieve 4) = p4822_5123 := by
  have join := List.range'_append_1 (s:=4822) (m:=150) (n:=151)
  change (List.range' 4822 (150+151)).filter _ = _
  rw [← join,List.filter_append,p4822_4972_eq,p4972_5123_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5123_5273 : List ℕ := [5147, 5167, 5171, 5179, 5227, 5231]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5123_5273_eq : (List.range' 5123 150).filter (sieve 4) = p5123_5273 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5273_5424 : List ℕ := [5279, 5303, 5323, 5347, 5351, 5387, 5399, 5407, 5419]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5273_5424_eq : (List.range' 5273 151).filter (sieve 4) = p5273_5424 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5123_5424 := p5123_5273 ++ p5273_5424

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5123_5424_eq : (List.range' 5123 301).filter (sieve 4) = p5123_5424 := by
  have join := List.range'_append_1 (s:=5123) (m:=150) (n:=151)
  change (List.range' 5123 (150+151)).filter _ = _
  rw [← join,List.filter_append,p5123_5273_eq,p5273_5424_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4822_5424 := p4822_5123 ++ p5123_5424

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4822_5424_eq : (List.range' 4822 602).filter (sieve 4) = p4822_5424 := by
  have join := List.range'_append_1 (s:=4822) (m:=301) (n:=301)
  change (List.range' 4822 (301+301)).filter _ = _
  rw [← join,List.filter_append,p4822_5123_eq,p5123_5424_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5424_5574 : List ℕ := [5431, 5443, 5471, 5479, 5483, 5503, 5507, 5519, 5527, 5531, 5563]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5424_5574_eq : (List.range' 5424 150).filter (sieve 4) = p5424_5574 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5574_5725 : List ℕ := [5591, 5623, 5639, 5647, 5651, 5659, 5683, 5711]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5574_5725_eq : (List.range' 5574 151).filter (sieve 4) = p5574_5725 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5424_5725 := p5424_5574 ++ p5574_5725

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5424_5725_eq : (List.range' 5424 301).filter (sieve 4) = p5424_5725 := by
  have join := List.range'_append_1 (s:=5424) (m:=150) (n:=151)
  change (List.range' 5424 (150+151)).filter _ = _
  rw [← join,List.filter_append,p5424_5574_eq,p5574_5725_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5725_5876 : List ℕ := [5743, 5779, 5783, 5791, 5807, 5827, 5839, 5843, 5851, 5867]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5725_5876_eq : (List.range' 5725 151).filter (sieve 4) = p5725_5876 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5876_6027 : List ℕ := [5879, 5903, 5923, 5927, 5939, 5987, 6007, 6011]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5876_6027_eq : (List.range' 5876 151).filter (sieve 4) = p5876_6027 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5725_6027 := p5725_5876 ++ p5876_6027

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5725_6027_eq : (List.range' 5725 302).filter (sieve 4) = p5725_6027 := by
  have join := List.range'_append_1 (s:=5725) (m:=151) (n:=151)
  change (List.range' 5725 (151+151)).filter _ = _
  rw [← join,List.filter_append,p5725_5876_eq,p5876_6027_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5424_6027 := p5424_5725 ++ p5725_6027

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5424_6027_eq : (List.range' 5424 603).filter (sieve 4) = p5424_6027 := by
  have join := List.range'_append_1 (s:=5424) (m:=301) (n:=302)
  change (List.range' 5424 (301+302)).filter _ = _
  rw [← join,List.filter_append,p5424_5725_eq,p5725_6027_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4822_6027 := p4822_5424 ++ p5424_6027

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4822_6027_eq : (List.range' 4822 1205).filter (sieve 4) = p4822_6027 := by
  have join := List.range'_append_1 (s:=4822) (m:=602) (n:=603)
  change (List.range' 4822 (602+603)).filter _ = _
  rw [← join,List.filter_append,p4822_5424_eq,p5424_6027_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6027_6177 : List ℕ := [6043, 6047, 6067, 6079, 6091, 6131, 6143, 6151, 6163]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6027_6177_eq : (List.range' 6027 150).filter (sieve 4) = p6027_6177 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6177_6328 : List ℕ := [6199, 6203, 6211, 6247, 6263, 6271, 6287, 6299, 6311, 6323]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6177_6328_eq : (List.range' 6177 151).filter (sieve 4) = p6177_6328 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6027_6328 := p6027_6177 ++ p6177_6328

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6027_6328_eq : (List.range' 6027 301).filter (sieve 4) = p6027_6328 := by
  have join := List.range'_append_1 (s:=6027) (m:=150) (n:=151)
  change (List.range' 6027 (150+151)).filter _ = _
  rw [← join,List.filter_append,p6027_6177_eq,p6177_6328_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6328_6479 : List ℕ := [6343, 6359, 6367, 6379, 6427, 6451]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6328_6479_eq : (List.range' 6328 151).filter (sieve 4) = p6328_6479 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6479_6630 : List ℕ := [6491, 6547, 6551, 6563, 6571, 6599, 6607, 6619]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6479_6630_eq : (List.range' 6479 151).filter (sieve 4) = p6479_6630 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6328_6630 := p6328_6479 ++ p6479_6630

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6328_6630_eq : (List.range' 6328 302).filter (sieve 4) = p6328_6630 := by
  have join := List.range'_append_1 (s:=6328) (m:=151) (n:=151)
  change (List.range' 6328 (151+151)).filter _ = _
  rw [← join,List.filter_append,p6328_6479_eq,p6479_6630_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6027_6630 := p6027_6328 ++ p6328_6630

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6027_6630_eq : (List.range' 6027 603).filter (sieve 4) = p6027_6630 := by
  have join := List.range'_append_1 (s:=6027) (m:=301) (n:=302)
  change (List.range' 6027 (301+302)).filter _ = _
  rw [← join,List.filter_append,p6027_6328_eq,p6328_6630_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6630_6780 : List ℕ := [6659, 6679, 6691, 6703, 6719, 6763, 6779]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6630_6780_eq : (List.range' 6630 150).filter (sieve 4) = p6630_6780 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6780_6931 : List ℕ := [6791, 6803, 6823, 6827, 6863, 6871, 6883, 6899, 6907, 6911]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6780_6931_eq : (List.range' 6780 151).filter (sieve 4) = p6780_6931 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6630_6931 := p6630_6780 ++ p6780_6931

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6630_6931_eq : (List.range' 6630 301).filter (sieve 4) = p6630_6931 := by
  have join := List.range'_append_1 (s:=6630) (m:=150) (n:=151)
  change (List.range' 6630 (150+151)).filter _ = _
  rw [← join,List.filter_append,p6630_6780_eq,p6780_6931_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6931_7082 : List ℕ := [6947, 6959, 6967, 6971, 6983, 6991, 7019, 7027, 7039, 7043, 7079]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6931_7082_eq : (List.range' 6931 151).filter (sieve 4) = p6931_7082 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7082_7233 : List ℕ := [7103, 7127, 7151, 7159, 7187, 7207, 7211, 7219]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7082_7233_eq : (List.range' 7082 151).filter (sieve 4) = p7082_7233 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6931_7233 := p6931_7082 ++ p7082_7233

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6931_7233_eq : (List.range' 6931 302).filter (sieve 4) = p6931_7233 := by
  have join := List.range'_append_1 (s:=6931) (m:=151) (n:=151)
  change (List.range' 6931 (151+151)).filter _ = _
  rw [← join,List.filter_append,p6931_7082_eq,p7082_7233_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6630_7233 := p6630_6931 ++ p6931_7233

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6630_7233_eq : (List.range' 6630 603).filter (sieve 4) = p6630_7233 := by
  have join := List.range'_append_1 (s:=6630) (m:=301) (n:=302)
  change (List.range' 6630 (301+302)).filter _ = _
  rw [← join,List.filter_append,p6630_6931_eq,p6931_7233_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6027_7233 := p6027_6630 ++ p6630_7233

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6027_7233_eq : (List.range' 6027 1206).filter (sieve 4) = p6027_7233 := by
  have join := List.range'_append_1 (s:=6027) (m:=603) (n:=603)
  change (List.range' 6027 (603+603)).filter _ = _
  rw [← join,List.filter_append,p6027_6630_eq,p6630_7233_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4822_7233 := p4822_6027 ++ p6027_7233

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4822_7233_eq : (List.range' 4822 2411).filter (sieve 4) = p4822_7233 := by
  have join := List.range'_append_1 (s:=4822) (m:=1205) (n:=1206)
  change (List.range' 4822 (1205+1206)).filter _ = _
  rw [← join,List.filter_append,p4822_6027_eq,p6027_7233_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7233_7383 : List ℕ := [7243, 7247, 7283, 7307, 7331, 7351]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7233_7383_eq : (List.range' 7233 150).filter (sieve 4) = p7233_7383 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7383_7534 : List ℕ := [7411, 7451, 7459, 7487, 7499, 7507, 7523]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7383_7534_eq : (List.range' 7383 151).filter (sieve 4) = p7383_7534 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7233_7534 := p7233_7383 ++ p7383_7534

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7233_7534_eq : (List.range' 7233 301).filter (sieve 4) = p7233_7534 := by
  have join := List.range'_append_1 (s:=7233) (m:=150) (n:=151)
  change (List.range' 7233 (150+151)).filter _ = _
  rw [← join,List.filter_append,p7233_7383_eq,p7383_7534_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7534_7684 : List ℕ := [7547, 7559, 7583, 7591, 7603, 7607, 7639, 7643]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7534_7684_eq : (List.range' 7534 150).filter (sieve 4) = p7534_7684 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7684_7835 : List ℕ := [7687, 7691, 7699, 7703, 7723, 7727, 7759, 7823]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7684_7835_eq : (List.range' 7684 151).filter (sieve 4) = p7684_7835 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7534_7835 := p7534_7684 ++ p7684_7835

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7534_7835_eq : (List.range' 7534 301).filter (sieve 4) = p7534_7835 := by
  have join := List.range'_append_1 (s:=7534) (m:=150) (n:=151)
  change (List.range' 7534 (150+151)).filter _ = _
  rw [← join,List.filter_append,p7534_7684_eq,p7684_7835_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7233_7835 := p7233_7534 ++ p7534_7835

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7233_7835_eq : (List.range' 7233 602).filter (sieve 4) = p7233_7835 := by
  have join := List.range'_append_1 (s:=7233) (m:=301) (n:=301)
  change (List.range' 7233 (301+301)).filter _ = _
  rw [← join,List.filter_append,p7233_7534_eq,p7534_7835_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7835_7985 : List ℕ := [7867, 7879, 7883, 7907, 7919, 7927, 7951, 7963]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7835_7985_eq : (List.range' 7835 150).filter (sieve 4) = p7835_7985 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7985_8136 : List ℕ := [8011, 8039, 8059, 8087, 8111, 8123]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7985_8136_eq : (List.range' 7985 151).filter (sieve 4) = p7985_8136 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7835_8136 := p7835_7985 ++ p7985_8136

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7835_8136_eq : (List.range' 7835 301).filter (sieve 4) = p7835_8136 := by
  have join := List.range'_append_1 (s:=7835) (m:=150) (n:=151)
  change (List.range' 7835 (150+151)).filter _ = _
  rw [← join,List.filter_append,p7835_7985_eq,p7985_8136_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8136_8287 : List ℕ := [8147, 8167, 8171, 8179, 8191, 8219, 8231, 8243, 8263]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8136_8287_eq : (List.range' 8136 151).filter (sieve 4) = p8136_8287 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8287_8438 : List ℕ := [8287, 8291, 8311, 8363, 8387, 8419, 8423, 8431]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8287_8438_eq : (List.range' 8287 151).filter (sieve 4) = p8287_8438 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8136_8438 := p8136_8287 ++ p8287_8438

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8136_8438_eq : (List.range' 8136 302).filter (sieve 4) = p8136_8438 := by
  have join := List.range'_append_1 (s:=8136) (m:=151) (n:=151)
  change (List.range' 8136 (151+151)).filter _ = _
  rw [← join,List.filter_append,p8136_8287_eq,p8287_8438_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7835_8438 := p7835_8136 ++ p8136_8438

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7835_8438_eq : (List.range' 7835 603).filter (sieve 4) = p7835_8438 := by
  have join := List.range'_append_1 (s:=7835) (m:=301) (n:=302)
  change (List.range' 7835 (301+302)).filter _ = _
  rw [← join,List.filter_append,p7835_8136_eq,p8136_8438_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7233_8438 := p7233_7835 ++ p7835_8438

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7233_8438_eq : (List.range' 7233 1205).filter (sieve 4) = p7233_8438 := by
  have join := List.range'_append_1 (s:=7233) (m:=602) (n:=603)
  change (List.range' 7233 (602+603)).filter _ = _
  rw [← join,List.filter_append,p7233_7835_eq,p7835_8438_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8438_8588 : List ℕ := [8443, 8447, 8467, 8527, 8539, 8543, 8563]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8438_8588_eq : (List.range' 8438 150).filter (sieve 4) = p8438_8588 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8588_8739 : List ℕ := [8599, 8623, 8627, 8647, 8663, 8699, 8707, 8719, 8731]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8588_8739_eq : (List.range' 8588 151).filter (sieve 4) = p8588_8739 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8438_8739 := p8438_8588 ++ p8588_8739

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8438_8739_eq : (List.range' 8438 301).filter (sieve 4) = p8438_8739 := by
  have join := List.range'_append_1 (s:=8438) (m:=150) (n:=151)
  change (List.range' 8438 (150+151)).filter _ = _
  rw [← join,List.filter_append,p8438_8588_eq,p8588_8739_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8739_8890 : List ℕ := [8747, 8779, 8783, 8803, 8807, 8819, 8831, 8839, 8863, 8867, 8887]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8739_8890_eq : (List.range' 8739 151).filter (sieve 4) = p8739_8890 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8890_9041 : List ℕ := [8923, 8951, 8963, 8971, 8999, 9007, 9011]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8890_9041_eq : (List.range' 8890 151).filter (sieve 4) = p8890_9041 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8739_9041 := p8739_8890 ++ p8890_9041

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8739_9041_eq : (List.range' 8739 302).filter (sieve 4) = p8739_9041 := by
  have join := List.range'_append_1 (s:=8739) (m:=151) (n:=151)
  change (List.range' 8739 (151+151)).filter _ = _
  rw [← join,List.filter_append,p8739_8890_eq,p8890_9041_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8438_9041 := p8438_8739 ++ p8739_9041

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8438_9041_eq : (List.range' 8438 603).filter (sieve 4) = p8438_9041 := by
  have join := List.range'_append_1 (s:=8438) (m:=301) (n:=302)
  change (List.range' 8438 (301+302)).filter _ = _
  rw [← join,List.filter_append,p8438_8739_eq,p8739_9041_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9041_9191 : List ℕ := [9043, 9059, 9067, 9091, 9103, 9127, 9151, 9187]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9041_9191_eq : (List.range' 9041 150).filter (sieve 4) = p9041_9191 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9191_9342 : List ℕ := [9199, 9203, 9227, 9239, 9283, 9311, 9319, 9323]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9191_9342_eq : (List.range' 9191 151).filter (sieve 4) = p9191_9342 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9041_9342 := p9041_9191 ++ p9191_9342

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9041_9342_eq : (List.range' 9041 301).filter (sieve 4) = p9041_9342 := by
  have join := List.range'_append_1 (s:=9041) (m:=150) (n:=151)
  change (List.range' 9041 (150+151)).filter _ = _
  rw [← join,List.filter_append,p9041_9191_eq,p9191_9342_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9342_9493 : List ℕ := [9343, 9371, 9391, 9403, 9419, 9431, 9439, 9463, 9467, 9479, 9491]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9342_9493_eq : (List.range' 9342 151).filter (sieve 4) = p9342_9493 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9493_9644 : List ℕ := [9511, 9539, 9547, 9551, 9587, 9619, 9623, 9631, 9643]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9493_9644_eq : (List.range' 9493 151).filter (sieve 4) = p9493_9644 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9342_9644 := p9342_9493 ++ p9493_9644

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9342_9644_eq : (List.range' 9342 302).filter (sieve 4) = p9342_9644 := by
  have join := List.range'_append_1 (s:=9342) (m:=151) (n:=151)
  change (List.range' 9342 (151+151)).filter _ = _
  rw [← join,List.filter_append,p9342_9493_eq,p9493_9644_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9041_9644 := p9041_9342 ++ p9342_9644

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9041_9644_eq : (List.range' 9041 603).filter (sieve 4) = p9041_9644 := by
  have join := List.range'_append_1 (s:=9041) (m:=301) (n:=302)
  change (List.range' 9041 (301+302)).filter _ = _
  rw [← join,List.filter_append,p9041_9342_eq,p9342_9644_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8438_9644 := p8438_9041 ++ p9041_9644

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8438_9644_eq : (List.range' 8438 1206).filter (sieve 4) = p8438_9644 := by
  have join := List.range'_append_1 (s:=8438) (m:=603) (n:=603)
  change (List.range' 8438 (603+603)).filter _ = _
  rw [← join,List.filter_append,p8438_9041_eq,p9041_9644_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7233_9644 := p7233_8438 ++ p8438_9644

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7233_9644_eq : (List.range' 7233 2411).filter (sieve 4) = p7233_9644 := by
  have join := List.range'_append_1 (s:=7233) (m:=1205) (n:=1206)
  change (List.range' 7233 (1205+1206)).filter _ = _
  rw [← join,List.filter_append,p7233_8438_eq,p8438_9644_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4822_9644 := p4822_7233 ++ p7233_9644

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4822_9644_eq : (List.range' 4822 4822).filter (sieve 4) = p4822_9644 := by
  have join := List.range'_append_1 (s:=4822) (m:=2411) (n:=2411)
  change (List.range' 4822 (2411+2411)).filter _ = _
  rw [← join,List.filter_append,p4822_7233_eq,p7233_9644_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_9644 := p0_4822 ++ p4822_9644

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_9644_eq : (List.range' 0 9644).filter (sieve 4) = p0_9644 := by
  have join := List.range'_append_1 (s:=0) (m:=4822) (n:=4822)
  change (List.range' 0 (4822+4822)).filter _ = _
  rw [← join,List.filter_append,p0_4822_eq,p4822_9644_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def primes := p0_9644

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem length_primes : primes.length = 600 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem exact_prime (i : ℕ) (hi : i<600) :
    OMA.S_oeis_a225128.q i = primes[i]'(length_primes ▸ hi) := by
  apply prefix_get 4 9644 _ rfl
  rw [filter_sieve _ _ (by decide)]
  simpa only [primes,List.range_eq_range'] using p0_9644_eq
end Mod4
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
theorem endpoint_4_0 : (1:ℚ)/10^12 < (1:ℤ)*eval ((-50000000000:ℚ)/68540970293) Mod4.primes := by
  apply sign_guard (-50000000000) 68540970293 (by decide) _ (1)
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem endpoint_4_1 : (1:ℚ)/10^12 < (-1:ℤ)*eval ((-20000000000:ℚ)/27416388117) Mod4.primes := by
  apply sign_guard (-20000000000) 27416388117 (by decide) _ (-1)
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
private theorem four_size : 10^10*601^2*(0.74:ℝ)^600/(1-0.74*(602/601)^2) ≤ 1/10^12 := by
  have h := (Rat.cast_le (K:=ℝ)).2 (by decide +kernel :
    10^10*601^2*(74/100:ℚ)^600/(1-(74/100)*(602/601)^2) ≤ 1/10^12)
  push_cast at h
  norm_num at h ⊢
  exact h
set_option maxHeartbeats 3000000 in
theorem full_sign_4_0
    (growth : ∀ n, 600 ≤ n → (OMA.S_oeis_a225128.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2) :
    0 < ((1:ℤ):ℝ) * ∑' n, (OMA.S_oeis_a225128.q n : ℝ) * (((-50000000000/68540970293 : ℚ)):ℝ)^n := by
  apply full_sign _ _ Mod4.length_primes Mod4.exact_prime growth 0.74 ((-50000000000:ℚ)/68540970293) (1)
  all_goals first | exact four_size | exact Certificate.endpoint_4_0 | norm_num

set_option maxHeartbeats 3000000 in
theorem full_sign_4_1
    (growth : ∀ n, 600 ≤ n → (OMA.S_oeis_a225128.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2) :
    0 < ((-1:ℤ):ℝ) * ∑' n, (OMA.S_oeis_a225128.q n : ℝ) * (((-20000000000/27416388117 : ℚ)):ℝ)^n := by
  apply full_sign _ _ Mod4.length_primes Mod4.exact_prime growth 0.74 ((-20000000000:ℚ)/27416388117) (-1)
  all_goals first | exact four_size | exact Certificate.endpoint_4_1 | norm_num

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

theorem factor_4_of_growth (growth : ∀ n, 600 ≤ n → (OMA.S_oeis_a225128.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2) :
    PrimeReciprocal.Transfer.H1 := by
  let a : ℝ := (((-20000000000/27416388117:ℚ)):ℝ)
  let b : ℝ := (((-50000000000/68540970293:ℚ)):ℝ)
  have minus := full_sign_4_1 growth
  have plus := full_sign_4_0 growth
  simp only [Int.cast_neg,Int.cast_one,neg_one_mul,one_mul,Left.neg_pos_iff] at minus plus
  have inside : ∀ t ∈ Icc a b, |t| < 0.74 := by
    intro t ht
    rcases ht with ⟨l,h⟩
    norm_num [a,b] at l h
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨t,⟨l,h⟩,D,fac,sd⟩ := root_factor OMA.S_oeis_a225128.q a b 0.74 (by norm_num [a,b])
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

theorem mod_four_margin (L : ℝ) (lo : -1.370819406 < L) (hi : L ≤ -1.370819405) :
    let c : ℝ := -1.37081940585384451394472258560818825744769147
    0 < |L⁻¹| / 0.74 ∧ |L⁻¹| / 0.74 < 1 ∧
      0.013 * (1-|L⁻¹|/0.74)⁻¹ < ‖c*L⁻¹‖ := by
  apply radius_margin (lo:=1.37081940) (hi:=1.370819406) (vmin:=0.729) (vmax:=0.730)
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

namespace PrimeReciprocal.Data4

open Packed

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h0 : List ℤ := [33333333333333333333333333333333333333333333333333333333333333333, -32083797582649627312953691590838169196188062111111111111111111111, -47360027862706425158663608510266494097783410629629629629629629629, 17036211704919181073267511245917328836406408098765432098765432099, 81544103986337553837293529483589560427226391226337448559670781892, -51257505399814565262595731713069864718059443495198902606310013718, -70441865291140894582215771427215361189093638769090077732053040693, 132284088204519426693082521849203918222788754629477213839353757048, -1039811118875219707412429132847192277436189725143524869176446680, -101806840329322484029565858983563881590795893764839370692137038732, -103358436151890360477816993394913592957100612012644865563627947405, 396135339781960074783816140682628268267984453070854525714049160670, -387491910216706410831406600633900597079678402157196502841645011701, -120886947804762916061159684345627969892402429539631137061519738057, 355447202852917153292195252518848862444100164492062844926097855406, 499796335912507699252314255423485882745545902029543760139128831650, -916183480997432791553935806456924601667944586421908852631694448130, -451821661307360513353453867063306018019036061902410989936053691780, 1923696040981312133644337812829838220070251407551654670833202457016, -1387267506204940093972279943363675113445252065255787922747449506008, -304988690471249382710464554890775355489051533206285529286061144836, -719202131396123044311811426321392132672865301646962424595036242141, 4894560130955265081719069050312145190493303496845968634077595506877, -6357650924234838351615622658038599967977836580224724467400985749550, 1855212395707599590695200774849715551766643633225501999068067979321, 2935462135172765054055210227572356784619331017579120432720365198287, 719201144058743851481648983340855680448489138113970996948245246146, -7656195421572081073854434523990249204469139020505725615140032239502, -1101420548887040495400969130461712995809471156132834335353148492386, 23749091438490336789446075313689452555377894273914916332575154736719, -32179591044218584407147392073579428343382138049187333692999340640335, 18421595918855146655790821659838638804461614725657045946620970284248]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h32 : List ℤ := [-16930396894737853539886223065181648995270772269644034747108153178490, 56293067348954919237953991177617990978532225902160418695233174469954, -94217292276176352823693820896799473100095449878198171078849516940134, 62235495464745775069474616713336099497954198566229369266130110318564, 13643070125022270015509610486332922019613957717025262722009092350840, -31134085353204037700788337678033341705763150421530844965353608857443, -15155376728690718472243901063033043624399173709551495750862486947360, -42060077072554163246838583529373933689782155557210386399503957441747, 306728350798531443902556801319639413563148337388940466546198572263203, -563440919778018235018270434365167413964888683137770378240005126130613, 560694488699105967195104423195069853269300494810425565680692569324642, -493676721770292210945526177019189517749080357690013012821606672924653, 780272602378228024846014592156247468033326118086421055148702113511939, -1270475377328877610182156566313749498068836963722851978700639915738346, 1158335689318575397388727643121501634851028715680860899185720701110499, -158364528308563603187452904021826693844399622598203204391819811684895, -803304212671626841814687059945023259290782334165983250230132418138524, 1058990399242436968114795243487359798005057520425144259103494775339496, -1849786909922326489411669704574276442073005955394588196935127337207725, 4938700003736826293306513482320126349130609881348386110175806227583433, -9328516854623440546179544439454640007383159022458965940486444264938216, 11675133234247523956474354088387768282478710457770760335915826128018332, -11565244791854400003397133369650225258191587077725692706055309408927932, 13062629132836674157280622921473296026433931176955750775534772186537926, -17351975822907694338758970129344778349054715293870716388496149856515184, 17051444208936235797474662275711955250080172997629619430656362328094912, -4407856597147263871691177219763857333613211042583743597441097187465214, -15969695035372592309383854374168847897417811144229728358233872690667045, 33304964858454293597719330486322509421478082114769511842992830314827009, -52457569266407507354586749019487446450249026085631329638159411075795792, 93778508645010511705783225591111250954203121776423911078704949608342154, -159319322311937330515341003719875321697390705161223225220953507917578671]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h64 : List ℤ := [215282732957948699624563997204831808520515019384892993508121084706867872, -233205546801274487754334397672096008364520565667664232756243751568945112, 234848528801696962658144779875870694664104202276302199804790863510700621, -248230992077351719378781229932933376317965861324483849546395589089146368, 218407491992301636738445352704265083366385850568604952719733066454566246, -33003287556777109890693092551200760866938666111004188824299014295863854, -329245414507907186647875103496198754448388428977417952969059900073269478, 760535798715692352229266761700088400384209758064188970419925994360773084, -1221649094561769847896203835402737439339636982588312590348353906935790456, 1877569654252502653844941333810537613082920381853335802615777394625462145, -2840057062755159111240880485353515126413374179669847191540784982684436977, 3816428007924722066138328523089471762602542262127296761136780714543653257, -4302244158152053840159015107738549308957585689996484593846933828393245923, 4174679300030988674385951529065115723424435710521248107543769940927949778, -3657566436896561686014168539659680825686005297198259336282618514471579840, 2391498960829982494988488126938953856678630162018258822243653561955026321, 929526178828754100861787852177810072805177744953812523307371879188061499, -7258609948531519306494004635872255297648770622000516631245957069661149275, 15917618296158099396941094083123858413117072669565766002120074542776815789, -25760437400726381065914365896487717761743399727996730716567522352600942396, 37370564560038672924025488720716315053890748806466251105620606682804724148, -51946582762715316553241115505345518887731038384134370056525880651436751745, 66974449941961927269402903213094321009140809102237012728308782081552717761, -75371366476450564922099871067136368550440040586762181263792353655884828721, 71145372126582804253729228644349141531043437554063329213701223628874087521, -53025367416668016118864400063458722986957521019223010419635744440954150229, 17583316338888732823302489290172767316043209544854541176241558567111324860, 48984981271898563070500484612052725754634748161391016979579888127931749280, -162919194424423170274725688982711412029310923105954524896362547883949788880, 324212963865026405811540685987179118202133327614970578620540639807185981265, -515972943527443393148260571883831103520311524425872829375788760417649568368, 726914101060205439748168356254151777104317857763092527595980642272664412831]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h96 : List ℤ := [-955881116089355948327111287261768064148858891110735691451956645586419634437, 1171602824433731955889439204745667486448172008745868712489624613514733790497, -1278238590681335206650218292614691172423557499624905210508383249098980326072, 1152677761247283737061465709879239731176110375652342484945293240538249621304, -710260871904824117684033451234097464622393574512018296385094321073924736233]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h : List ℤ := h0 ++ h32 ++ h64 ++ h96

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res0 : List ℤ := [-1, -2, -1, 0, 0, -2, -1, -1, -1, -1, 0, -2, -1, 0, -2, 0, -2, -2, -2, -2, -2, -1, -2, 0, -1, 0, -2, 0, -2, -1, -2, -2]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res32 : List ℤ := [0, -2, 0, 0, 0, -1, -1, -2, -1, 0, -2, -1, 0, -2, -1, -2, -2, -2, -1, -2, -2, -2, -2, 0, 0, 0, -2, -1, -2, -2, 0, -1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res64 : List ℤ := [-1, -1, -2, -2, 0, -2, 0, 0, 0, -1, 0, -1, -2, 0, 0, -1, 0, -1, -2, -2, -2, -1, -2, -1, -2, -1, -1, -1, -1, -2, -2, -1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res96 : List ℤ := [0, -1, -1, -1, 0, 354030023708367517460511765611493847100577168989201435667584520903485602040, -3620159190941649119179351937627267846208547134399340333013828389769089421292, 1706487098053863691230079406183770005712402157096885077501651433804513694424, -8472381035532097411618540234573011758724670873944983052884077750463286578556, -1415852338504132545635286488297585651426237036110756646882087353116051158584, -4984531100876054731155780935536986011448657860939226930777540231662729192616, -15896207922524219763739183728898951347229277890075014760214778048700407932968, 3339692815428912952840510995603171491071231060293298509171884078348626829508, -28792991615882728222886801048540489989149360832909349081232364443041179077436, 5496080722298140339966263236996452212190299162718760844352246296852905881392, -34424001933267710500927705175093590787349958858429705174470788054796893605340, 3238663414944253965857713447053448581758505926276592018318506777908368971212, -31822945492550799913567776242835582769716684214394900960333384232309605873248, -10441055543427203667966947323799276841136201123139668072907002556158010143868, -27519110092298658499146777679210496609762756636290833591205093474412318709596, -22340912426136851176595785832508508512047077490362969274106831103849458169248, -30221785299406671395044684437779586239837652012605601764866350692615802015260, -23020796373384693647125135514104123278783376283142618601848769004592660979060, -34867475957384990460449808832870264035458668009932538508534235867264715315836, -30346434062062500361054010785258073714245480889428962253554567868270818157500, -35574517036750950670967262426062841598363781149644930151162738939252385501612, -32681165684540067628684435037492719624576480250490652494254661896254580079916, -43755696661808683751678971126402295850047936926129849980479255863198546412120, -34675803156063192308787045491431147410499816532541674653253238469051180050896, -45766821262818336868786026254625069087664979935454610254901598840396163117328, -45860958302251215072050708032594945235098162037308906525801607354320657931252, -41096083119304556996374137677978274340293478286743672589112275217073593290376]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res128 : List ℤ := [-55881037366845441937287651740430742241879521683451383970099268419551864395988, -39204419589123714395301924245293723191191114974038152469963201363239649106712, -68224305548077522695388553522767541785527695867444005071470238417146891598644, -37928592332245876017127689816397408185335386852781660254117322706917387423412, -71664982214378128332949765810276027481466402763430391518331582180595276285324, -49641901573084659917701454243516914128436773183780012489895589483728612401216, -75576275148182012835877896518449540602242645752537319793957987416889045900940, -49808614909320085764001624875419207376702007334990175087320063261069868332700, -92128101846146719882648886584261291301552966600759021387117380563869873447728, -47381291866724688505341840802946408826479430538469675603029153008639631128704, -99274312475896086648807663649416870758143565936854658675427722756016908304028, -54694492958032212844156134808597936160072861963668765562323841354130654755184, -92341627160233762727369907769027454941541810251736857367989110000736515030368, -72329432090972606403233417217663843703423689577045816267369673970442913964020, -99316474143111047994330880397076608433305131254797456111940459022601062030584, -79721915807395370311431037588618608819843167426167286133069783192404661281760, -91882466649816949607848047993509659629605478722309520648738834207317967157436, -96189669745184863046840274642602515329135936640550488364695088168146759086528, -88185209054053767381330180600688632266135631036090962077354227669888731200324, -103900425451573745247416229741943576645014504754871774584364444277057983416768, -91747359689946384050097361232585609292869020579479451771859557576982010315352, -103666013015625452566932888749797856060159698962015247756953657753703510888304, -98126188477737614785380870621822669291168889926571798415691007725721685318176, -101761803738492857263935037907207265757734539274176767801594343728198146085016, -103776652101522373435190273326798273687744751412110618371533737564132839435148, -112086479589585872883738217834307025034642975229026826745583344292390363718228, -114483374157237975366442793585202739957196639376423700102549433919924577598444, -112864351155092927238983104328080417022013630092120493825322165385555340177824, -119511292433953769698022354123231469072093490410392515378593024613114633304788, -122759687607519165614528654198801382351762985460948594795816261834245440708428, -116996936862797380084322082036861184743493360945531275059968723162418702142684, -133873745671590942550769439134948869196875937204122412644160413710175335126308]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res160 : List ℤ := [-113509874623436843445714675643024856136085795121656915471080749567969187748356, -148045095209335431426531028589505085302374557843385852686402708776407582194096, -111041689731395798784598017990718002838134536108479928281263924864084627053888, -147428934103451354022763797325052676380353154188501029832283087711646853459496, -130097950309979649783409151719834639638255422659959467447198206262928372574928, -139198836654907814561734488187172224466973054026118244511459248937506843965208, -151482473330098917965307343589931742606171279065646606067209028901780783852444, -137664045999287382026036130991548809677352835075662058805119671831850254397360, -157899610095736628056317324793404921442313006406016753953567432266322580624840, -145458625347717095978100634253582229383286165426138467568430098237928116901408, -146783874735986719507861555500945981766245341157961601258672074056324697982424, -168292924536476458396886893596434782467031141152290367290047284704573913447720, -151035938540754207251326527566337654874756068203170572605294160455546647508668, -184362791907736794331396453053053197043731178885899618711161827015580202226144, -145143498313738059088436845733059271230879140580604574006970261744324662151676, -189202548109047721444205579095400773632673157950234562814398023605602808389004, -156848166113186124589738633079076212271176689666959708143421295928215808396684, -186031060600286603816247792922521836676773540463257817014447210574507802922060, -170564470007851570368815812306737898527702022689809770567628879649330405494844, -182890477444091500683034491185589689746497030557061436671036731561825129091628, -179085332526729397795427120206443419083197244928262375460918172323220060429544, -191809552362364052330306241809773217985218841138252343908694479972756554389204, -170740662035504380035735319383028780739876669858818603149937563242671042175352, -206520336237321762688700280608391741613203547594709511459813878232419641745728, -183349056995084930524090282652991465047543049358717578826076978746980807636652, -203446912980972677207515287624755487049296561605635603143590306749356406561072, -195989553693628010634789974851702618044488888869660300940356041758334158003408, -194189435546092389296546688829639253515011083223910337599809490862648234997224, -216387451155502078402209675536315181326679977621793106491804080107810553837808, -195336782365883828873813224196947286756607868600499345487578494966605632396784, -222985819533918211577845095887046523629993047392612244708738444358327716058288, -198646285098740072782636103240221794986376537905361806696550044740982187122876]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res192 : List ℤ := [-225065806618085162352857555676394203683025449823566998830789999080851757298868, -209955503360911946621795024429778470902229948630715755993605446077169730660716, -231081435391854073805570259921206542053610039438212687616762779090063063042192, -208337703560214908970076594047152896167992579181929573242161323665160593186672, -240460286754356012816034922065754547986349164011799667568320810058868374515816, -217266285173377652394594750792339248058729814765211440769152476598927645127320, -252677432141042365504694602801825638198411202305942464922374466169660838379828, -218124092017743203177227229961423947914333938443584818955854634129672738337284, -250416664893379922767279633718581950832847704791299136994658158622244511382856, -241997735595888952116866376753112257726129651751384170770966561062252911705832, -251202981954910085678959744794043142290039390984896409760643457838692219173836, -247212157807551857147140031539712251751690647793705145195096420504883312462132, -271477285336187604717502371441146646830112448490238299243672085489876408271088, -241302103110355932829859443156161202635391816012926587397053561941735272018936, -279318135163979517904381748313822163626143020177191921388915045166285948560432, -243560974878588930987327757249908293925022176469962228503454162678828570056608, -281099628551412875633653741613266095942395395407130851003901018591965415627200, -251523729472056185183433433835661413977047005456514216097427959072814159538496, -275998527865789809022874908264568258164407024459200612654347666836076968670540, -268503528253209424340003510663695611679387662963266569542871186643283895684980, -287760156396626454332064821953549455642618089193699435920924141841039563193912, -287019969636199089960084517531469197022217155360876450009272677580066398947444, -284905766235775159549958442891262559522162668541364369980873869402107030298912, -294007172175941699986858309019157889112283607875543483398921054803826434838732, -287764501123984353570496792196265826870000063062753295949378034911822915716592, -297216232840005917989758174627571136819519101871770542177869937861007550564684, -288161887063341932871630474258474856295072890132675318681379899219142031151948, -302076588064621445695929619526450588485944933786319472919647067742797448978772, -295106454800518613769302284289270052227316612092790479227858367824722344384688, -302960374311479956976089736796582483571506995697883531104812054171101413998152, -298334736394476436689111267259173990432264876488966498213041155370432565052528, -308908013437334836723478460745590299267198312551368721068526000597908903383016]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res224 : List ℤ := [-302730573204559348619372149668620249954449474476948779289948507687767014929824, -313583271291917014476698624771381495542007121871827156240858086180673436514928, -305005946138285839262883047385218763007541759271747937541640083234999134855244, -319773593034285945823265347066508317060975519793468139526658824414697438093296, -315048224428493490523924098748884167687323833992980401177528301174940926879560, -310630038267991815362682143393676755156482483325925188892551287780519456599316, -334069968239110588283544347760552678718221384518356471512153259926648209248076, -291899725764057923031993804557704143301930133798789889939522814626330608153040, -357755512387664752405427709942095447157907920670054454187206448851451236986180, -293125498238669174634161249210777877238160172959512335287197484593325941970600, -355200059292018494971242612077401186941624135138088152564100561974005783370896, -313982174568109394040821005280724808407976696789480016360599364735257051398376, -354556624073812294090505150099832834198884534614988695779019077196991908336444, -322969049943157568284820942309489200648265640293141947067000375951557095892744, -367779630801712861264235950321353914750678141068999298105830610620349427658732, -334635695395753691489476282489314382129509703089885562718506446019926405048980, -367455217213192896337148749803288384682831374005627990384998444697241912676688, -353241164371860637080422566335803664826335946104860479108416192178124448493372, -361681266731966202490139038297567195146617997422418858904878048051792875140552, -364580880412752883990166813703458141701296103748766520351529837369986470885928, -370277362496425965497447374956834877104674694700440800581957638019749963301032, -365377438703318892926162321821818486395135221222068274211829445909006228938772, -374361385989339639842672477008905863969669586073829293620107025989970974897052, -375644526117870348135311898116547794084634407603138577541332759751513519487972, -381504587861359904975922283833293777051396938812917757424046222191078762202092, -368496639374638975201398684635992554070411858126155569226719051715985890518872, -395809077490715103777184566432559875347742140723365204137106234702317823973420, -380218259752231159555437499319001185638422865330711953117828805681056447929508, -398412047592925697386936603376979201237692006787570725960718132147376910550400, -398692827303166180323263830853074477141766063269339270747674470722628571324072, -399363015354389562193156753607394924965915647048454656351128213101839381844488, -405152525249070363149480995492055666954691291226636359483111652855459743221880]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res256 : List ℤ := [-403495681490867470464686431696126060216160582072622243356648596216872139043992, -400821978415235618087598655076644654704799020156885727325674335065566662629216, -418042780066571091672857571125181617269262281043023455591149010313713690528736, -397662424979067012758069170624461222705288123872041405167156305249951141343032, -428943379970212021881151317049776343530193110995598945761418275694577323013880, -411145927847846806868917306640173774090310009455958642295481197875234997003932, -426504719773896540805349131839452230686095452793455581769465020083020911034004, -421021438981394716609368986666376830386507773127671169867730733213114295413648, -420676791489415666378219109670745964321540790485965887689464338294434197634064, -443223967131725729430562021642758791921529686250641560227353538009063780628448, -409993028250949139206211263046147939662451376663445383614131466807796187449596, -462230287740708391321138566818354457759212196006101351148693108840746738243252, -428733276432826699434826240320757532930718864465986666797481992822694546268692, -451713848300266137394938611671384676426443374735074074756403236521103293930024, -450407810771865044800210003853342868685135088304975178456946512410545231600904, -453032739015086671470593418368645282691532104351426790973354624293334191732172, -451999045878626743869838689122085459790717545154785535685978093853730136637036, -457173716103252183738187011237622517513161773166459393364475236254749967592204, -463045935408676730021702902949353855772609770372991328517977974671739681486128, -459864674068314423759243950699650300500959341005311764147524624175064402729240, -481291584231075620570958886324189421647482838633997316698082334581065751304148, -465632729715746596277558751318203536649556912620897001537267122943973589698404, -477882183161409834705478182455203794006654655245144198823036195319695348893288, -476029045363598466115603773877485169179208753549353874951509009296875048491448, -481259972310007711795302700166614054148905062222199241885293556132610481534620, -482803011209788200068309303554951120233952244523441382690305866474611645598220, -488884842693160615310001150861192006030875131146943224056897037166436516630384, -483549433948450901940753808442439263189488999289472399063895657992183239109752, -495558117397306697997947427951530429096637048882665619347697009905444902946136, -502646828586183470463647619346906419382473357477220327251598494739466935119680, -479069306750974192418257907930590305975967847433256494339787082846222226796712, -528746347535670467569641426174216036657900921399522951225687395027286437220788]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res288 : List ℤ := [-483190911325904273128328717522249249851009899698234070842222198751359088173356, -545524952690404037564782172975567409206287388868043567841968856592695068071660, -476262839566106305040900381329934619847177183579205419323166692414702373649680, -545771752750810252181977790012995551480472982437991156510068074850498599270804, -497091882264214130769967051069268783908927869735334565757265013454642410274096, -532808311948917062224369318316264042442851090496560446362324039779287237800272, -530229657321633409201391641554960878878739545729417017635993286269952544094596, -541567368806201481569961614264030573053981301048688986458357981507473965139668, -532033329412205944613040290651455062226732751433250120896688528522809861685460, -539784615129825120076331708688463960605027828615597469769713673563059208221000, -544100155448737022545216956481493645827653996985191729636096265459687053016052, -534426518406805934200724238158674483783080771336356767331804185970785851563904, -554384031331690821674560381529878468062764204766146735281680459413733549466188, -533659071586980814423932609963170228016825788661570745444865068591035724583832, -559999333630298029726798439366229216164506364919612225965242413527614774204864, -534190398228015671941628037379252134686893887125782332172944144622832547423840, -562013250003809776610028881915354591151431860493565614507335366608703150719936, -544478020083600809925498309956840329081764438937209856459863495090057373222996, -580641871439787024390097575695812632782953066337475419805723975139097104434768, -547342897567597986662396678517333613833341245490393719740722227755342325504988, -580338295440102789627885896286354990480919848523453113939520151117791531714996, -570810737049523698677949493876244563710702925530067591248503262760252595247664, -566268857312903125069361559032707868846490998711388223740726891359674895554776, -598066081021459963779579542072443067001627075826207463192347624734893850566328, -559265884531483291295926108701095951304775183011413424495207731654068544915332, -609834080409806480423423969559626685274915853298749965380589819481345566012444, -565049530537846070214442465668812005769281562138533749964643913042366326758556, -616579767348642141996713315997715884155046541668732660002535119480677055267588, -575550098415511415978384605011747582928183605719010299556072135215902475965340, -619387098746847988450469595995096164423264921057249877413149596356977377449084, -583381653168848361990279790811402803208637195237758169826985836334910866608820, -629337263804765843334107307853718105434110096497322742255245870347219053093016]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res320 : List ℤ := [-591255362914892662228303813404676507594960292234418744124736019049342810849668, -617634611834891788274571013612365643550575197311963637017134384749056991563016, -612428243871995800088584314184848615739655184173195102756015940189105987861232, -632244906722928711025323101129491930993382336668224565082848585878387408856756, -606521455690649154242729915764946907902479169419501683651509931165056084103564, -635891378017324835484691992577909448946586945082954643820223771477083269992932, -643021581676242743563902377112452315753206438396916771558520983159555531204024, -626552003958184793275909650329431277822251293445660968173567596753631630571540, -656361167443268088417244468208980797125165967338924267116773271456940678490888, -635750383906252021147995217722893291283912558541474125544542110927248848100540, -639170204743928824202152236977716187358695432912467069588982397264170237421948, -671067033882698736751743600348354818843209888068130821644381481489123691084572, -643165853997036011984167201202482978652253889610002631249355967675326377909616, -666519106856541965960927124400279291878654708967187321177026579033098319599696, -665229867492986369232215788135014787691661257335156319296076133947499468582616, -660931454315328517700147470746361881670254349330628534028949051066478635680096, -681796246134168427047493551283819818767800900736562882662062796535454544677144, -651140098652047258027327252864536508802991799802359248811484834170551147264472, -695092513409307072815939586637231358167982645414783111762504270545122880969812, -645567367366844293577171401534167877718903034969252492891774397310463383920940, -708842290578292318564551416352929921839590885020961088505281648859649485692880, -637431016744195135124155873396864653033409275930651260602544183276458031014808, -720286777925974163868878231976763466022828243402622849431338742571548498433244, -647794934300008014655577096421468749087585195255245308380648557314907571289188, -709201162347230522170318998343628536963294208052057418286806734322343117993784, -688959147362476739767067719961108138265983038175133492295574095600066373929808, -702012777526070021765206316374010137499125693806867487531693353546535536163616, -704525059868463574608087728553001892458945362678955503646767048331593869691064, -704103413236024885895987446415454460796734442744689839518311191317382194045272, -708448392906872513950502632248685383305991335834403688308048933929890819103132, -710155862803118142528079894691910587667191824576412204004290026960901744875240, -716210822042795168412753803129351532618665649317428167235560782090882941829320]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res352 : List ℤ := [-711074768794660487982623452320349298441127487370865616513408386456324428756424, -721028312809320149197085373634933542291332900906995631719416890024605934688608, -718318702691205828528810069090617552104329920574803609963956786934182155330916, -720788194477129605240555471264357175909417125873238944504298404380812528206984, -729114691992020245597934807772144422471740028564286541815780061026380799969660, -730983926630705781861869915608562806259610578946039100172933083567608898080592, -730482944144899891879531630699049252983563832601762541873048383059129985588636, -735354514375244816485085585307140531023135279534289666790180380060286974668652, -736333203768290826183539049190192927870425173031835914392655665408778499652800, -744258375442200493975973432286531696312450458344941931795569369422790498493328, -733151267297548749701257640584426163998852619680329717675408172141482456483540, -766280808080459825106760531333216748190079632956234069242695745508287241248628, -736345864947648471166130289030637592436190663820871516839293202501083058156912, -762307193852996380553090356065810739234963044451251683479189714198793022521996, -757394096440541477508759158779950506126817503578630094694240253599929320503212, -758060438608836218174261390570783405671766868458510712641304308804557235510504, -776517010683841771853759859606305626978007522589957893845584564741560346760344, -753914094003526706370473385821840303822098466495219630628772772060525834679348, -798094918880940766871964553028880656743349866945052440006537342557206765541624, -756325136739709110080257307997131963785730302809004457433923729466128999949664, -788726914044196216811986928095739649931859072731760051881688880150778858983636, -785330863829003559407277920969238375840719224340915898277976077220319901840784, -790692741236208538498730732624225851208138563218350735163171214264505256982956, -786920262015452697674684736908430978031682752935650954409249872795186428098576, -796877667727318105770138235164628235347325631910511186417826805789382632086376, -781269111924359383967861907923740323893140379485199028494424359797719476644172, -810723048820691010909854753529517239151331616509928291236764688720577499480092, -778704680825904682066646047150903186560233583310180462347688617271607469229576, -810398704014941138064415523462650109256459557463008089688338979656624202891752, -803763072536614745367374839134844691449556754676266527180576677834766684572476, -808329553046113322117337724805710699388528507536633645936995368952004800747768, -811156838466573178940505311216873034642721266946911058340637515741327592250984]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res384 : List ℤ := [-811110452873522124684261140456464497999120526276302227128153434793205128032280, -811960459987141103376925508250335415072820672913098435090342640062683072839096, -833018905080182426402347243428079938230664503954965332880540648439159046531384, -811479627803916319545882215095048970255375490319694820281110498178369863807788, -843628919333820933155294566460348872671768093052133474617575392907928594867888, -806478225651062358422728408201577409184840272610452581466951409589990674031360, -855837153290715619065028191085465128242806733913952870808360157936005786710620, -815528685239684498670919418502166443190819093616161349475193231648476760068840, -843422239009217126093886413676108194270505691528763213556796153558623169508540, -856485038602050790774464841477628046298932033947623826539395339717544431211724, -838281065695708606728188067302275219484215657307299316568497782307759795315392, -869989323920120450676565521883424359600418809646811616221089647964733260652364, -833763492220029705847188758048599709142449632185898610425131375619206325488736, -881453612579443137415825928232600799686735423567923888091280325745063463734752, -842780408674939911673437730755868492901692994542715716526405605882066149725736, -870994706354884431401026086262381934746157893604499046204492179018342079547644, -873075418167914150762714072024760027057277834898028375843551000313244975144696, -871049023635611263357009417959095771432335553940974271029395321820338137363512, -883514052012350115801231846923911978396413487977487797441063977438971526256532, -881000997850759559985667469375139763124811839045397259606619923028428292953400, -894330125546030586786318045434384847058046784216121556793880046860613138998320, -899204358893870903322928607403010626060040808002698257066765559648913993643936, -892626120066996286084647624105109436368052724684536756705884219321819123346064, -904631933862954344297511604006820464374041245244914169826750156384446797955468, -897514757540376780158302497488788816162553374742595274136104806296435720006608, -914014058845154796423114200371736136664689021312299977582061074209948383211456, -911663982594386113537551510723938280402985536867968310777349092228937582584672, -904374540581119138638894009418370290777829703973042232751780681773564320530156, -928093169813752396219298099363315806507711134612690268252515049537754394321344, -905905258407017500191425061043930315478084847254423252315264043758963142284080, -941893755730482821975593627751236087687410860037623045711608421575451823450980, -909467239798312054778250890451863198392690106803365366040640244955720078639868]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res416 : List ℤ := [-936928227073222070808666189392809431476492747002787480626713537788880331000660, -931057237831503362968790921795123618949359967693772691602921654245199692410176, -942027495935393346240833793125918528574904398697112362781660310728067661260216, -928778072845847098459895599795097390856920408999861482489569531904519610029168, -950701495297702661382476869234649808280219246041727035588794396446481118950928, -930010783619247143234142870264585224444290063507167736453850686647827878899076, -962283485411910261261774749337561225760422824910519820159580032439757499449468, -929789271872937350712050990776126690626848708621562765863088777789313234380908, -966662741720690332531785017411689121794093115526220632428105922120254950220556, -950149208923624978566941198869775434030197227690636202362539358954355174273608, -961301919708732959112464029373943918595690365432197173570415289717164743878932, -966310701131012312486207410009373925012914429744128032168324327966433482514464, -963326507383640177193453757391052493720706372525807115513227689246557909853052, -966203041246643184494454474114668081494978090170749391883621879161470933466916, -973957810601431128267569330302048447451938352756112979989658498369655738632868, -981317522078918868801439101277241862668579511506443958831229062089231255007184, -992488952754672288899081016398436920734418994456565010403384042235101665365892, -988344241638740121297855612757485673211078292586781302454234754584310160137996, -996863407834266709444859590592950622329503033482969568588176231605757199994868, -994923589552303272906499781429866843238919962625686080017219298440317517847476, -998795785806198794631150360294463471129484016349423813325844790574238650133972, -1000014514687396905283270832663805295444690199935861916673894095046212435298444, -1006314210662945040545173945292183531512843365275889486084012545853952034501840, -1009939524520987881771777904166567844991092735933311355788209791946153375265160, -1004029307088155494947772669608216666569153972461528912389273645923626054035924, -1017231495396290362680909761395053956521478427755359161652143912899665223131272, -1001920793009351473891861499741729771100241022281080647214477065005125886240896, -1028380652578758086095118429872198842509981107650017037282925093097423043131752, -1006617366559640853346467654714596785581264224538726000830138763041725820700308, -1030242982449955645025576414352672472115553300457942809454829054209442884632344, -1012406038827867330647976846945875393386470408566696633591167382242869572561348, -1047599487494158346700204334474294949283987529976899979699152975881530859813568]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res448 : List ℤ := [-1004604982627808894955110474884784720645339782231814723676420889741118055511472, -1060717736319090590260770460433664519536853133179127826400968524978297729353884, -1002321611482880848170269652894994503635315874560917914842422121672397860099548, -1082791309976338372466858043323996107390948021270234070635967788585509894992324, -1006332196629951618137588282726466915728893907156156302498840897390356418304976, -1063197903253070762707483975386689619253566880405874271083733519586959839495828, -1053229780355684069060995138784280434281444828740345111916444389411757606310740, -1039462774222657079177933392552394511859664341499383841979105293929281242748524, -1087695314929074346947965625735340307192946791112858711427238867226854567647888, -1044707028366892438850970921941921249781445635010971816154415708924291799367480, -1094915756635107538660385833580110240829176767722533231732528466165785074019276, -1063735747155506511050687100174212192424004011446852749597779097380549873676752, -1084690196962773890327629185017698919047565446221402187293002482079750697043132, -1083900343278995807798109648574615190896972709225333756959846904526332616889016, -1092087927603882021600061576292691685389514026831200310097854577575725416030904, -1085790283872161228879256759719627717745781202175528557104523051934704240941072, -1095069769941327027235742926571074860403889033257231887962199822165292338685476, -1096125165621637691599852446281763184868511414208096352680150063994381824014112, -1090212854554271895255625903856180605733805075359493949908239947956620657300896, -1112477226885920567060788945784859419949401671779139505939678420047583479084108, -1099772046486257506068720025392421202677447214475038540621110116871902399441188, -1102544476946642997277615946558802141804597192342197094192233313549741709541752, -1119031982204572341258044308861623295668792239181539482324631426292694329414872, -1096732041445704180312781659971090136950473839928987103526962354999572880670948, -1126619345793523652253520937490713104682949250934709810557713708990634038059980, -1103593937039959183442779658616596878367921019405327939597078133203840780702804, -1119633100308378266299577057490274704492220661899289483937497809016467569759440, -1118693411902501038160287667402388472490092180474502081042946103806989651741600, -1128216656235608624612867043071454750925498356185067346478932718962226608489612, -1134266247754206314166777992379806348655254791703371026261131209516693963235984, -1138323141177620448348743262918646176660112427469300292869619095327386010850468, -1136007683292836117614702022036660738917851231268674377646551163673962761606608]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res480 : List ℤ := [-1144495609705287585645626233729671197961864410026198764885582208691834641334272, -1130448655547130473970194363932439029424246080643210002473944069969593726287888, -1156994859898953941729278659385365457088626585169359259494520397742840546496976, -1140473462606489058153290828580169880159379510212723821066258492265728804338352, -1164758047083369642879090907773242751779738220231736149292377926142780950982692, -1163699767863035449649952814439242137075519875014538428309115833806994707901884, -1168085674423153204254505586198855208778289400173718111228221520157466015537156, -1163404440818789185929516475702648168369953876077691308413350593255702449136256, -1174491809934106189567476097094047004826079811756590075643855579707244871535464, -1170136871264858655140757181341004208841965073218307835026923193338432665942564, -1184915117842521373017002177549177958397820420716336684596615277646032856106476, -1169541506334011901366673184617897561022476639104153791861322316338288856281876, -1185219778337307759907603763247349098375656820286330064785977729276747162265860, -1180008331882366458078691271322792438396713978576645155301201967421563877237516, -1185255474577363396089417162286831467518455703693214697989025275363360999174772, -1190297334932266672941233765473944036149085874243404466813002098123356378968604, -1193269623791103842478090464111581009759982406114776602937471118026375462863092, -1202641534932594390987116005349560705402472966653027830563298996492855659376960, -1177882463542624590335966819544919212168073861786833476435947595873570569650124, -1229217043490326048223915055378400797585198059563827158231733162681404396638456, -1197780047763003689609951900893246074465572292826196753470650519918787475615096, -1212627683616018734249992982242870241887006430689895271978109385985832928378076, -1229532739363473609852256659044330985963960420916929425172822841358958219428320, -1199422425958154210406749110301706327994164263324728904951343712705319990239560, -1246051028263714823910090061639216014575225716449342092272882629479793800819604, -1205184037617922776766878100166615127887039624960338512081665506734873172451896, -1241188943168829297088130469669624000141398857345482639219337244219624744676248, -1226692317518036130102941534061060431528799627744484141910878293941612094273848, -1247883385097616191619517440686386711435283392502847398058604936637098505073540, -1234993457079560912790652125866336501355555276669584327485871513906408595131828, -1238059269081395796203695397887781411100727147705147795847231711419498859939720, -1259408380635344079193815601334932051518460573285714074994353083661921269981472]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res512 : List ℤ := [-1245392906878083863205100067726424979505771746235475536811766979087368803691996, -1248143996425230887608206027942880058962181562278048352638501051136332514363176, -1267653100783095051655084807478462045982336044687818494148462422823881373571332, -1255354432423679262496696859372014913899131858452988551688536276526148143139412, -1271697859562203291936182736919523281197180845925256658452098903482272024039488, -1258355762817477551402397036722991946674123245781653529836328781777709132629664, -1280482627321287003694741794019864197217594925090285670321971755014559925553688, -1261605359856916020903274673386871317705398113991864003709855148768271005960244, -1284299508827900455246374926572247592214747843066685469846486498743974257382416, -1269481285707767525677599303745965876428620985439810863482525544077273151494084, -1289360816288302777279375778976312747892010874814485470974239951774272992125652, -1284944718045685858781947711352235699552148360600975970087622896124623197500660, -1268937309683120107318403843079049734636775591694427829974737476917905808441132, -1322391422737367799487692704418837195782124164574024054033425855614856215690164, -1272685531633687269002504953032169374895713159385868182402864313105026353242296, -1328130803482109503886609275830354836973084597360114686249644414356738849118800, -1311632587866757942074766456214030908101372278238628044266275980883176720453832, -1325259572985232021554114467382944508328047324661846207461018141740465153247404, -1323566124394423891274446408884970780121708341697288972027223161376744596423964, -1317726855510732435042657669737417179495773914144934080042258643200622565936876, -1339043405405087800204504385964552190394618446876211198283435659131914175330960, -1329084174947139571077658094883091098246830224674556930558694336395357113864300, -1326357424621934401775856942068972540918939477066565131239746112746373751184696, -1357948130097981168909368058239436019218781456970072910775668516273613126948540, -1327881067109032489360285238043644182843972859855701043441879107385969126082336, -1371028925939555710480518828670556099923471985806320783492331835221412978740260, -1328427889106721296079405015683669714781124213419825820400710198436622520887748, -1373362340162070936210826142265247631058621183813753059165915412820043777883688, -1345242918467807438843152521382582509025461794572045136643268802863921216090228, -1389734515998171622346457664690035070874120669685440211096534717889017333109116, -1343623130113699720606943759394878840650769474330048122533325264608887538593560, -1395292827089705404293245920177455481789830156343165413709697815333916203860540]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res544 : List ℤ := [-1357061132395191758572559980801011056005671024127746450807489079061871147760776, -1387704209436295941545717699070718726787495279821180006716109616824050715197176, -1374719814843956995464952684933280398776027573619596361121320211069957751553812, -1398225321748842301107922498648569805939647859303792181123886205965968624220332, -1368826403281746956464941908824198957594812131110224230557044573735504201071364, -1413185189466820236274232732484491557340045812893568538063927038820464755556428, -1371694838696471320188243422700062169570666690069829033989967419405135722658120, -1409171399944516022192806503479120047993579011819532354642823836716939266886500, -1384572912303866665930535549085955538327303076998707012039068518055141791122620, -1423852960330477295605827207626913659516716718316248002118739608162546536619728, -1380755553323383837978931270670473793254005157563046492739557217117060838086020, -1430097902318871731816425468975973908928057280402775787165247560111464928574760, -1383769222510991166421423255317859184164251376313921966733164518034347898220336, -1429152365479284623405634390443457502448833570920653233564081841665468546157368, -1399460106383784377013186015581369848374285287267283732861058284319486262861412, -1428324431386181427882969749015570488999960484780435633988929017007107297658268, -1414786460725386110679587179576061464412184897881546155701976810353749621543916, -1413902602575282527052487168589534006645249204862232997115670754308435917337824, -1438574623882067289949342043129976038171537743962509151922015971364568759067724, -1417934789107004596392120203642970636710095664541899029253550179250790926114364, -1451616504801029362496234713769293117201131741273281596736212246551501183117728, -1428625153028261678612368159290444450112769307724353896255444732075574236535724, -1456854719472039879664407849584655522202942818495915073360046502849724620446532, -1429446451618235417080300458342224941047831938255619530151560530621988827093096, -1480848499012708705816630034826164402532952030323135509049293473058590617254320, -1423408563058736414964429021112918244289670971845983356234949090796441984720412, -1481390111860571267618417868036873824679645722925862332640889173714576739582544, -1440742611622038293184476191512533402027502301598944746887367918706549221705840, -1473678315110517445733755003566182114654835021952987042654316021021132255936632, -1458591825382958574820805214011258393951374331463379084623964849919060982608344, -1478499005335471545842735127858550067742619786255597755565384347989002435995012, -1481421391912308436676716402719793962047889234905738283697845185201252434247084]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res576 : List ℤ := [-1467085474690933965689714042379613601393896418089576665968758609387847129515204, -1510742528948931624776774239968973714590296689865126802341460371063908564207644, -1492313718308439446187224031689538407461262202388862171041510329895877317180244, -1511373177191494758138881275380126815391790692280109966884633251923710962261536, -1499612029462761425519022711123916993332224196491690460625588907085462854805888, -1528490913712084547729293441401400131330527387125739945127214411053958600159644, -1489872587864545702754508439593280582716036351499126375887953175185140224381496, -1544192169432633860625986973535334097522337453886239635504233098100952207243004, -1490170807944628366574587443689099939413854079145028574974249157211786760044096, -1559313605404627757921028848937437362875866413305306533451913399312175480082044, -1488949070803524724847180429205892186620652201553531731795367100586388014006856, -1575105343350208588736184193435892956677289594343927868488313567544321918488064, -1487391988349358785817126451820947561682819299239672304501806637321595165759196, -1572725126932497584443169823433557182474424456539989852203262818573858416010764, -1510193869404453002177469069507433679621495562143171449696140039063568739587048, -1559631681017054784160047822836696711025494967789910582603780154501268716337388, -1538403057755735019388078911041643712771165210228344332853403319836514706058212, -1559898022631065379391608817129269873793876595501095206425290194704396152312660, -1547390771091275072407291904329264567960631973513400361466094191442919448777272, -1550209288882841771642042980286044049067963413637014568877911409696802787721372, -1564756299422086765650921654846628696097319934112074439952646000887312566581888, -1549084455097038864039343282672956189448510452402264722765310912341257828439176, -1564752506638775164485157705073925648644870531612131174064740055449030792564564, -1579601939388520925997178144414353767837280664339860355747142391155275640656600, -1584718834044576260879275907888511820957841251427151077296381250873628013517159, -1598050222397089384548730523171000701403528174775806948505008916163392751795194, -1570361053482665196236399745053925025988593020717317519151187685383949641120207, -1617873172072459308150591200047382571509865311527312928298239003831581001063896, -1573124080693339815834622351174414449029451671218284007487276135100197421591676, -1616485864042019470397013261937534927536309609668025930910749073369847471229770, -1591609293037967242230157886503007449137624626622210512874638688576687863267167, -1607546071986673969989820590251372890203302367323394183536145532824371812339907]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res608 : List ℤ := [-1615541209131693587186041045003526675229908698537379617265670187556434573498059, -1622434959986467935600451604723727827027351974263919012551027142812894042837247, -1622884257992067409233625161138109419860900708609927472813849171791996240486552, -1628713612703076698631655545606329019825469525390689038007728297919845151902854, -1643048232102481446810634851329408910022294947808181400815918761809895045363615, -1625407542787391062657598940129694229771482866660959039626558994223573246044496, -1655728046518912431220609405982922709513768484463742045295242197722390273344722, -1634702009648872540365474069276634775751909793096204226304677180421482834540280, -1658739808084706198671634320851229191528764833661662622842110720927018932466186, -1639503043347739666767671889165832569477641764783986194486698426109432901832758, -1654581161282360395587578543118472689109480268912354429125170421712476318065242, -1658257229602646138637523104939304411848589676773516609413046729033266494475762, -1655654451405085553533126177517844804838797512680788960394478269744731200594566, -1669798326034757164312547346870662899146333885520542621271360914325082503513731, -1649453799971361030174381393990043620711557199042070406463199163413584174510434, -1695314144945089168601902532866645376497603910975110512028378095775589377243368, -1644863749590195805470754577922652518879439701142455491547913238287453878741927, -1695460679570607684800765190744839451323881865183274206880229274385280389773420, -1670812363498241083012372453497153152351661726242109581603752625366622400636918, -1703718012749560994407632949441365690489426369066127493185367596865129564547712, -1687300392525132974908946824907431552817404729532166986644991518708146892935094, -1711773540899122846453309580398530344388905893123077002775634770433523973221939, -1680627027527545597747696262326458699793107885815657447521637789615044336295230, -1723306275453584590473785787452011630431878321262050516125432279754477031026630, -1686374108675890126136373220257522764478339820175305131998078491966838526060568, -1708347239962785613756084887874681327275797556469038687037475301873312401244938, -1728740664476069643999979164855305010199177817116997847765352845882844755269028, -1710477529269907218517049167915197749882633885757794812666266228727224094650428, -1736334143573339458291906398257158172624543381558523867168939661450422157434188, -1705173442553680906073095023782217471572541848164833527085188554155951439313463, -1756665101406010147666158079919688479488713378670744196530530487927829486612731, -1720285466968911935810533160126662602647494642616428093980644464314023687805886]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res640 : List ℤ := [-1751719401431554684094068116955290232837984646111552943142511143327230824870107, -1737495330810352604997810649399303120856634686286574532359785119990095132546744, -1741443818117953710872493867923312968086747258944902236271991832143116862129594, -1768787770718279915431711920489601721858371200471583064416588848591296144332743, -1735457413950401459363586100443849273781665935400644779527920544178149160654984, -1779944359250185628081850314936994229214430097199552013343607528478526591661914, -1739231499868742068358088688124586727515517316541267348995838427581230443523603, -1776615097707743173526998906050099424631007497898055806838361649125326138466682, -1766291492758562755051201193775074553387427514244233401254315841414983736017014, -1766886843691878023845391384761004802152019224680038548141864858045959903465842, -1784628696397338209303413888478700181421456582705428749134564127951254305152423, -1762223213211073017045839554912092070236764171064007348999776285673786278218338, -1790752159648542121918169757762533925190641648965224170636848557564892808299410, -1771611340559434786744524125977060905509480854652192264037100496024539868232598, -1783400742574099486754952501248227255842471161819623297083580081064073722445358, -1791109289020061697584700808277408339437907829802504841672331988989995942555864, -1781577286888983783301703867050291021027700904726378795661627050432844458864572, -1794930791236473180197464564923967712415009727063531169368866105334417086063804, -1794937291660832114776939415308344020978958660082300423592293303306773056131518, -1810525528264591936328056526162127553356632033581411982385560715702097915189235, -1804741761506216520990764136864970239242989762043593150227749808448595981441154, -1805475832649035378908847351115774459984466923989692659865332589837636908823622, -1817665835458037548791530528755512827481847754830635891168875429233238779328312, -1819596862775207687111910528280827526780589552771881560357512769850478085267179, -1803049107000874824300815332597648944353079916576964519201575276221834041922431, -1840184065644672552845949868855159559646431115475494661068785348629078453913707, -1812557655107091684416284196481675782655384848387464834410037006753944726767018, -1835832630697858945545065848889353742669210397549198899409269572501423928741726, -1829951818521951687954229316656582565663251094663624690398247298659205769697364, -1833364770963249728848999863603835741391514101353160913980970925252642359501394, -1845825554021992710641836803840121163248011117172220736242814433731243017911096, -1832508269490605514125539715393065019229865060739097299218058391065475704092332]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res672 : List ℤ := [-1868499002847244932466972055782354205527946427360801409268382206105171680349316, -1844414989765489554120688335369793135266776502380378789218532301139670396424883, -1853959990784572082093334293089773941056219214626912668371518047012040165330008, -1871829777767427744875586967474642907865730077376288600755615260801328133555523, -1843355310134036418041761012971386292936052824355380657446960892910348235481586, -1890192518756250657425158508810659412946490715903381206672277955865113692708020, -1863662624925905770985821011962366182084722574876553367689256266940140992142668, -1886269025775059319889318892698867367055577961311064577514578023186777488612731, -1891579416124619173931243951243041053268743012604585089238950839300910599708028, -1833102744129864993491514111337437933373526151622539431444628109029231224597607, -1983147205090924519351362450675671411675255742149915797103960639993344685541758, -1754628361919313981747603405351961078065676933252552928501093338907232077741602, -2093561003529806746438089041418656423597205363405463405535213629243619277436654, -1623608151306560523589348131918682259522119172214118848274700454002236565531775, -2246173089570876416572471987612256694364126038585915065131210706896748528750118, -1538474837706059585747743717353038113394746441443765538052033257757330596031007, -2222300073766622841680367569654077187160466316903576903453700733718672776448646, -1711415746604302838559376605374676224009836869135219618207425776725060209304971, -1886443532185467347509776554949031152834522586639930328815267670056692617402935, -2358851131482846363181448390741774905394414675279837153729193013685685242003763, -789340241947059326898433328747208775887430723882402297472834818911716563746835, -3929522414288612161976394597635820187425788305869127828818191046083117348988082, 1049518732743747215116870630222947613524725914606257854038256499024830906812714, -5956008351968802185584785825643764451988876985086662588160938862107224415332835, 3247268938792646089133376633937521311113346753120337651831545655339792489346304, -8059455581707648210562532645062229026784539308504402538537983123131962918303631, 4274749194392195999068787671529916045952959836290290369842619312247371963574449, -6849045587778218966827134570250401851353741239019392432041464538115856231494819]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def res : List ℤ := res0 ++ res32 ++ res64 ++ res96 ++ res128 ++ res160 ++ res192 ++ res224 ++ res256 ++ res288 ++ res320 ++ res352 ++ res384 ++ res416 ++ res448 ++ res480 ++ res512 ++ res544 ++ res576 ++ res608 ++ res640 ++ res672

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def target : List ℤ := [100000000000000000000000000000000000000000000000000000000000000000, 137081940585384451394472258560818825744769147000000000000000000000]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def primesZ := Mod4.primes.map Int.ofNat

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem identity {A : Type*} [CommRing A] (x : A) :
    value x h * value x primesZ = value x target + value x res := by
  apply product_certificate x (2^350)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem h_bound : value ((37:ℝ)/50) (h.map abs) < (400000000000000000000000000000000000000000000000000000000000000000:ℝ)/1 := by
  have hh := mass_guard h 37 50 (by decide) 400000000000000000000000000000000000000000000000000000000000000000 1 (by decide) (by decide +kernel)
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at hh
  simpa only [div_one] using hh

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem res_bound : value ((37:ℝ)/50) (res.map abs) < (12500000000000000000000000000000000000000000000000000000000000000000:ℝ)/10000 := by
  apply mass_guard res 37 50 (by decide) 12500000000000000000000000000000000000000000000000000000000000000000 10000 (by decide)
  decide +kernel

end PrimeReciprocal.Data4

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

private theorem product4 (x : PS) :
    Packed.value x Data4.h * Packed.value x (Mod4.primes.map Int.ofNat) =
      C (10^65:ℝ) - C ((10^65:ℝ)*(-1.37081940585384451394472258560818825744769147))*x + Packed.value x Data4.res := by
  change Packed.value x Data4.h * Packed.value x Data4.primesZ = _
  rw [Data4.identity]
  congr 1
  norm_num [Data4.target, Packed.value, map_ofNat, map_neg]
  ring

private theorem multiplier4 :
    Packed.value (0.74:ℝ) (Data4.h.map abs) ≤ 4*10^65 := by
  rw [show (0.74:ℝ) = 37/50 by norm_num]
  exact Data4.h_bound.le.trans (by norm_num)

private theorem residual4 :
    Packed.value (0.74:ℝ) (Data4.res.map abs) ≤ 0.0125*10^65 := by
  rw [show (0.74:ℝ) = 37/50 by norm_num]
  exact Data4.res_bound.le.trans (by norm_num)

private theorem error4 :
    (0.0125:ℝ) + 4*(10^10*601^2*0.74^600/(1-0.74*(602/601)^2)) ≤ 0.013 := by
  have h := (Rat.cast_le (K:=ℝ)).2 (by decide +kernel :
    (0.0125:ℚ) + 4*(10^10*601^2*0.74^600/(1-0.74*(602/601)^2)) ≤ 0.013)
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

theorem inverse_4_of_growth (growth : ∀ n, 600≤n → (OMA.S_oeis_a225128.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2) :
    PrimeReciprocal.Transfer.H2 := by
  obtain ⟨H,E,hH,hE,equ,bd⟩ := prime_certificate OMA.S_oeis_a225128.q Mod4.primes
    Data4.h Data4.res (10^65) (-1.37081940585384451394472258560818825744769147) 0.74 0.0125 0.013
    (by norm_num) (by norm_num) Mod4.length_primes Mod4.exact_prime (by norm_num)
    growth product4 multiplier4 residual4 error4
  intro L lo hi D fac good
  have lim := mod_four_margin L lo hi
  have hL : L < 0 := by linarith
  have ht : L⁻¹ < 0 := inv_lt_zero.mpr hL
  have q0 : OMA.S_oeis_a225128.q 0 ≠ 0 := by
    rw [Mod4.exact_prime 0 (by decide)]
    decide
  exact inverse_from_radius (by norm_num) ht lim.2.1 hH hE equ bd lim.2.2
    (mul_ne_zero (by norm_num) ht.ne) (constant_ne q0 fac) fac good

theorem full_4_of_growth (growth : ∀ n, 600≤n → (OMA.S_oeis_a225128.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2) :
    type_of% @OMA.S_oeis_a225128.main :=
  PrimeReciprocal.Transfer.main (factor_4_of_growth growth) (inverse_4_of_growth growth)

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

theorem growth4_unconditional (n : ℕ) (hn : 600≤n) :
    (OMA.S_oeis_a225128.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2 := elementary_growth 4 (Or.inl rfl) n hn

end KimberlingGrowth
theorem OMA.solution : type_of% @OMA.S_oeis_a225128.main :=
  PrimeReciprocal.full_4_of_growth KimberlingGrowth.growth4_unconditional
