import OMAStatements.S_oeis_a237496
import Mathlib

/-! On OEIS A237496. H1 and H2 are Dusart (2018), Corollary 5.3, Eq. (5.5). The finite range is proved here by certified rank and interval tables. -/
namespace OMA.R_oeis_a237496_R1

open Real

def H1 : Prop := ∀ x : ℝ, 5393 < x →
  x / (log x - 1) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ)
def H2 : Prop := ∀ x : ℝ, 5393 < x →
  (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x / (log x - 139/125)

section
private theorem log1000 : log 1000 < 10 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<1000)
    (by norm_num : (1000:ℝ) ≤ 2^10)
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_lt_d9]

private theorem log100k : log 100000 < 12 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<100000)
    (by norm_num : (100000:ℝ) ≤ 2^17)
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_lt_d9]

private theorem logN_low {x : ℝ} (hx : 12012 ≤ x) : 9 < log x := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<2^13)
    (show (2:ℝ)^13 ≤ x by norm_num; linarith)
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]

set_option maxHeartbeats 1500000 in
private theorem short_prime (p : ℕ) (ha : 1000 < p) (hb : p ≤ 5393) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ 36*q ≤ 37*p := by
  by_cases hp2238 : p ≤ 2238
  · by_cases hp1446 : p ≤ 1446
    · by_cases hp1212 : p ≤ 1212
      · by_cases hp1096 : p ≤ 1096
        · by_cases hp1048 : p ≤ 1048
          · by_cases hp1020 : p ≤ 1020
            · exact ⟨1021,by norm_num,by omega,by omega⟩
            · exact ⟨1049,by norm_num,by omega,by omega⟩
          · by_cases hp1068 : p ≤ 1068
            · exact ⟨1069,by norm_num,by omega,by omega⟩
            · exact ⟨1097,by norm_num,by omega,by omega⟩
        · by_cases hp1152 : p ≤ 1152
          · by_cases hp1122 : p ≤ 1122
            · exact ⟨1123,by norm_num,by omega,by omega⟩
            · exact ⟨1153,by norm_num,by omega,by omega⟩
          · by_cases hp1180 : p ≤ 1180
            · exact ⟨1181,by norm_num,by omega,by omega⟩
            · exact ⟨1213,by norm_num,by omega,by omega⟩
      · by_cases hp1320 : p ≤ 1320
        · by_cases hp1258 : p ≤ 1258
          · by_cases hp1236 : p ≤ 1236
            · exact ⟨1237,by norm_num,by omega,by omega⟩
            · exact ⟨1259,by norm_num,by omega,by omega⟩
          · by_cases hp1290 : p ≤ 1290
            · exact ⟨1291,by norm_num,by omega,by omega⟩
            · exact ⟨1321,by norm_num,by omega,by omega⟩
        · by_cases hp1360 : p ≤ 1360
          · by_cases hp1326 : p ≤ 1326
            · exact ⟨1327,by norm_num,by omega,by omega⟩
            · exact ⟨1361,by norm_num,by omega,by omega⟩
          · by_cases hp1380 : p ≤ 1380
            · exact ⟨1381,by norm_num,by omega,by omega⟩
            · by_cases hp1408 : p ≤ 1408
              · exact ⟨1409,by norm_num,by omega,by omega⟩
              · exact ⟨1447,by norm_num,by omega,by omega⟩
    · by_cases hp1800 : p ≤ 1800
      · by_cases hp1600 : p ≤ 1600
        · by_cases hp1522 : p ≤ 1522
          · by_cases hp1486 : p ≤ 1486
            · exact ⟨1487,by norm_num,by omega,by omega⟩
            · exact ⟨1523,by norm_num,by omega,by omega⟩
          · by_cases hp1558 : p ≤ 1558
            · exact ⟨1559,by norm_num,by omega,by omega⟩
            · exact ⟨1601,by norm_num,by omega,by omega⟩
        · by_cases hp1668 : p ≤ 1668
          · by_cases hp1636 : p ≤ 1636
            · exact ⟨1637,by norm_num,by omega,by omega⟩
            · exact ⟨1669,by norm_num,by omega,by omega⟩
          · by_cases hp1708 : p ≤ 1708
            · exact ⟨1709,by norm_num,by omega,by omega⟩
            · by_cases hp1752 : p ≤ 1752
              · exact ⟨1753,by norm_num,by omega,by omega⟩
              · exact ⟨1801,by norm_num,by omega,by omega⟩
      · by_cases hp1978 : p ≤ 1978
        · by_cases hp1888 : p ≤ 1888
          · by_cases hp1846 : p ≤ 1846
            · exact ⟨1847,by norm_num,by omega,by omega⟩
            · exact ⟨1889,by norm_num,by omega,by omega⟩
          · by_cases hp1932 : p ≤ 1932
            · exact ⟨1933,by norm_num,by omega,by omega⟩
            · exact ⟨1979,by norm_num,by omega,by omega⟩
        · by_cases hp2082 : p ≤ 2082
          · by_cases hp2028 : p ≤ 2028
            · exact ⟨2029,by norm_num,by omega,by omega⟩
            · exact ⟨2083,by norm_num,by omega,by omega⟩
          · by_cases hp2136 : p ≤ 2136
            · exact ⟨2137,by norm_num,by omega,by omega⟩
            · by_cases hp2178 : p ≤ 2178
              · exact ⟨2179,by norm_num,by omega,by omega⟩
              · exact ⟨2239,by norm_num,by omega,by omega⟩
  · by_cases hp3448 : p ≤ 3448
    · by_cases hp2748 : p ≤ 2748
      · by_cases hp2476 : p ≤ 2476
        · by_cases hp2356 : p ≤ 2356
          · by_cases hp2296 : p ≤ 2296
            · exact ⟨2297,by norm_num,by omega,by omega⟩
            · exact ⟨2357,by norm_num,by omega,by omega⟩
          · by_cases hp2416 : p ≤ 2416
            · exact ⟨2417,by norm_num,by omega,by omega⟩
            · exact ⟨2477,by norm_num,by omega,by omega⟩
        · by_cases hp2608 : p ≤ 2608
          · by_cases hp2542 : p ≤ 2542
            · exact ⟨2543,by norm_num,by omega,by omega⟩
            · exact ⟨2609,by norm_num,by omega,by omega⟩
          · by_cases hp2676 : p ≤ 2676
            · exact ⟨2677,by norm_num,by omega,by omega⟩
            · exact ⟨2749,by norm_num,by omega,by omega⟩
      · by_cases hp3048 : p ≤ 3048
        · by_cases hp2896 : p ≤ 2896
          · by_cases hp2818 : p ≤ 2818
            · exact ⟨2819,by norm_num,by omega,by omega⟩
            · exact ⟨2897,by norm_num,by omega,by omega⟩
          · by_cases hp2970 : p ≤ 2970
            · exact ⟨2971,by norm_num,by omega,by omega⟩
            · exact ⟨3049,by norm_num,by omega,by omega⟩
        · by_cases hp3202 : p ≤ 3202
          · by_cases hp3120 : p ≤ 3120
            · exact ⟨3121,by norm_num,by omega,by omega⟩
            · exact ⟨3203,by norm_num,by omega,by omega⟩
          · by_cases hp3270 : p ≤ 3270
            · exact ⟨3271,by norm_num,by omega,by omega⟩
            · by_cases hp3360 : p ≤ 3360
              · exact ⟨3361,by norm_num,by omega,by omega⟩
              · exact ⟨3449,by norm_num,by omega,by omega⟩
    · by_cases hp4356 : p ≤ 4356
      · by_cases hp3832 : p ≤ 3832
        · by_cases hp3636 : p ≤ 3636
          · by_cases hp3540 : p ≤ 3540
            · exact ⟨3541,by norm_num,by omega,by omega⟩
            · exact ⟨3637,by norm_num,by omega,by omega⟩
          · by_cases hp3732 : p ≤ 3732
            · exact ⟨3733,by norm_num,by omega,by omega⟩
            · exact ⟨3833,by norm_num,by omega,by omega⟩
        · by_cases hp4026 : p ≤ 4026
          · by_cases hp3930 : p ≤ 3930
            · exact ⟨3931,by norm_num,by omega,by omega⟩
            · exact ⟨4027,by norm_num,by omega,by omega⟩
          · by_cases hp4132 : p ≤ 4132
            · exact ⟨4133,by norm_num,by omega,by omega⟩
            · by_cases hp4242 : p ≤ 4242
              · exact ⟨4243,by norm_num,by omega,by omega⟩
              · exact ⟨4357,by norm_num,by omega,by omega⟩
      · by_cases hp4830 : p ≤ 4830
        · by_cases hp4582 : p ≤ 4582
          · by_cases hp4462 : p ≤ 4462
            · exact ⟨4463,by norm_num,by omega,by omega⟩
            · exact ⟨4583,by norm_num,by omega,by omega⟩
          · by_cases hp4702 : p ≤ 4702
            · exact ⟨4703,by norm_num,by omega,by omega⟩
            · exact ⟨4831,by norm_num,by omega,by omega⟩
        · by_cases hp5086 : p ≤ 5086
          · by_cases hp4956 : p ≤ 4956
            · exact ⟨4957,by norm_num,by omega,by omega⟩
            · exact ⟨5087,by norm_num,by omega,by omega⟩
          · by_cases hp5226 : p ≤ 5226
            · exact ⟨5227,by norm_num,by omega,by omega⟩
            · by_cases hp5350 : p ≤ 5350
              · exact ⟨5351,by norm_num,by omega,by omega⟩
              · exact ⟨5483,by norm_num,by omega,by omega⟩

set_option maxHeartbeats 800000 in
theorem analytic_window (hl : H1) (hu : H2) (t : ℕ)
    (ht : 6006 ≤ t) :
    ∃ q : ℕ, q.Prime ∧ (2*t).primeCounting ≤ q ∧ q+2 ≤ 2*t.primeCounting := by
  let N := 2*t
  let L := log (N:ℝ)
  let P := N.primeCounting
  have hN : 12012 ≤ N := by dsimp [N]; omega
  have hNR : (12012:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ)<N := by linarith
  have ht0 : (0:ℝ)<t := by exact_mod_cast (by omega : 0<t)
  have hNt : (N:ℝ) = 2*(t:ℝ) := by simp [N]
  have hL : 9 < L := logN_low hNR
  have hL0 : 0 < L := by linarith
  have hLt : log (t:ℝ) = L-log 2 := by
    dsimp [L]; rw [hNt, Real.log_mul (by norm_num) ht0.ne']; ring
  have hr1 : L-log 2-1>0 := by linarith [Real.log_two_lt_d9]
  have hr2 : L-139/125>0 := by linarith
  have pbase := hl 100000 (by norm_num)
  have hLbase : 9 < log 100000 := logN_low (by norm_num)
  norm_num only [Nat.floor_ofNat] at pbase
  have hbase : (5393:ℝ) < (Nat.primeCounting 100000:ℝ) := by
    apply lt_of_lt_of_le _ pbase
    apply (lt_div_iff₀ (by linarith : 0<log 100000-1)).2
    linarith [log100k]
  have pstart := hl 12012 (by norm_num)
  norm_num only [Nat.floor_ofNat] at pstart
  have hbaseLog : 9 < log 12012 := logN_low le_rfl
  have hbaseLogU : log 12012 < 12 :=
    (Real.log_le_log (by norm_num) (by norm_num : (12012:ℝ) ≤ 100000)).trans_lt log100k
  have hstart : (1000:ℝ) < (Nat.primeCounting 12012:ℝ) := by
    apply lt_of_lt_of_le _ pstart
    apply (lt_div_iff₀ (by linarith : 0 < log 12012 - 1)).2
    linarith only [hbaseLogU]
  have hPP : (1000:ℝ) < P := by
    exact hstart.trans_le (by exact_mod_cast Nat.monotone_primeCounting hN)
  have hP0 : (0:ℝ) < P := by linarith
  have ub := hu (N:ℝ) (by linarith)
  rw [Nat.floor_natCast] at ub
  change (P:ℝ) ≤ N/(L-139/125) at ub
  have pUB := (le_div_iff₀ hr2).1 ub
  have lb := hl (N:ℝ) (by linarith)
  rw [Nat.floor_natCast] at lb
  change (N:ℝ)/(L-1) ≤ P at lb
  have pLB : (N:ℝ)/L ≤ P := (by gcongr <;> linarith only [hL, hN0] : (N:ℝ)/L ≤ N/(L-1)).trans lb
  have hlgP0 := Real.log_le_log (div_pos hN0 hL0) pLB
  rw [Real.log_div hN0.ne' hL0.ne'] at hlgP0
  change L-log L ≤ log (P:ℝ) at hlgP0
  have hlogL := Real.log_le_sub_one_of_pos (show 0<L/4 by positivity)
  rw [Real.log_div hL0.ne' (by norm_num)] at hlogL
  have hlog4 : log 4 = 2*log 2 := by rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num
  have hlP : 2*L/3 < log (P:ℝ) := by linarith [Real.log_two_lt_d9]
  have hlogP := Real.log_le_sub_one_of_pos (div_pos hP0 (by norm_num : (0:ℝ)<1000))
  rw [Real.log_div hP0.ne' (by norm_num)] at hlogP
  have hreserve : 12*L < (P:ℝ) := by linarith only [hlP, hlogP, hPP, log1000]
  have ls := hl (t:ℝ) (by linarith)
  rw [Nat.floor_natCast,hLt] at ls
  have ls' := (div_le_iff₀ hr1).1 ls
  have hratio : (1+1/(2*L))*(L-log 2-1) < L-139/125 := by
    field_simp
    nlinarith [mul_pos (by linarith [Real.log_two_gt_d9] : 0<log 2-5/8) hL0,
      Real.log_two_gt_d9]
  have htop : (P:ℝ)*(1+1/(2*L)) < 2*(t.primeCounting:ℝ) := by
    apply (mul_lt_mul_iff_left₀ hr1).mp
    calc
      (P:ℝ) * (1+1/(2*L)) * (L-log 2-1)
          = P*((1+1/(2*L))*(L-log 2-1)) := by ring
      _ < P*(L-139/125) := mul_lt_mul_of_pos_left hratio hP0
      _ ≤ (N:ℝ) := pUB
      _ ≤ 2*t.primeCounting*(L-log 2-1) := by linarith
  let u : ℝ := 1/(3*L)
  have hu0 : 0<u := by dsimp [u]; positivity
  let y := (P:ℝ)*(1+u)
  have hy : (P:ℝ)<y := by dsimp [y]; nlinarith [mul_pos hP0 hu0]
  have hcredit : (2:ℝ)<P/(6*L) :=
    (lt_div_iff₀ (by positivity)).2 (by linarith)
  have hpbud : (P:ℝ)*(1+1/(2*L)) = y + P/(6*L) := by
    dsimp [y,u]; field_simp; ring
  have hyhi : y+2 < 2*(t.primeCounting:ℝ) := by linarith only [htop,hpbud,hcredit]
  by_cases hwide : (5393:ℝ) < P
  · have hlogy := Real.log_le_sub_one_of_pos (show 0<1+u by linarith)
    have hyd : log y = log (P:ℝ) + log (1+u) :=
      Real.log_mul hP0.ne' (by linarith)
    have hlogypos : 0 < log y-1 := by
      have hinc := Real.log_le_log hP0 hy.le
      linarith
    have hlogppos : 0 < log (P:ℝ)-139/125 := by linarith
    have hz : 14/125 < u*(log (P:ℝ)-264/125) := by
      dsimp [u]
      rw [one_div_mul_eq_div]
      apply (lt_div_iff₀ (by positivity)).2
      linarith
    have hcore : log y-1 < (1+u)*(log (P:ℝ)-139/125) := by nlinarith only [hlogy, hyd, hz]
    have hcomp : (P:ℝ)/(log (P:ℝ)-139/125) < y/(log y-1) := by
      apply (div_lt_div_iff₀ hlogppos hlogypos).2
      dsimp [y]
      nlinarith only [mul_lt_mul_of_pos_left hcore hP0]
    have hly := hl y (by linarith)
    have hup := hu (P:ℝ) hwide
    rw [Nat.floor_natCast] at hup
    have hc : P.primeCounting < (⌊y⌋₊).primeCounting := by exact_mod_cast hup.trans_lt (hcomp.trans_le hly)
    obtain ⟨q,⟨hql,hqh⟩,hpq⟩ := Nat.exists_of_count_lt_count
      (p:=Nat.Prime) (a:=P+1) (b:=⌊y⌋₊+1) hc
    have hy0 : 0≤y := by linarith
    have hfloor := Nat.floor_le hy0
    have hqr : (q:ℝ) ≤ y := (show (q:ℝ) ≤ (⌊y⌋₊:ℝ) by exact_mod_cast (by omega : q ≤ ⌊y⌋₊)).trans hfloor
    exact ⟨q,hpq,by change P ≤ q; omega,by exact_mod_cast (by linarith : (q:ℝ)+2 ≤ 2*t.primeCounting)⟩
  · have hsmall : P ≤ 5393 := by exact_mod_cast le_of_not_gt hwide
    have hcut : N < 100000 := by
      by_contra! he
      have hc : (Nat.primeCounting 100000:ℝ) ≤ P := by exact_mod_cast Nat.monotone_primeCounting he
      linarith only [hc, hbase, hwide]
    have hlen : L < 12 :=
      (Real.log_le_log hN0 (by exact_mod_cast hcut.le : (N:ℝ) ≤ 100000)).trans_lt log100k
    obtain ⟨q,hq,hlo,h36⟩ := short_prime P (by exact_mod_cast hPP) hsmall
    have hden : (1:ℝ)/36 ≤ u := one_div_le_one_div_of_le (by positivity) (by linarith : 3*L ≤ 36)
    have hmul := mul_le_mul_of_nonneg_left (add_le_add_left hden 1) hP0.le
    have hq36 : (36:ℝ)*q ≤ 37*P := by exact_mod_cast h36
    have hqy : (q:ℝ) ≤ y := by
      dsimp [y]
      linarith only [hq36, hmul]
    exact ⟨q,hq,by change P ≤ q; omega,by exact_mod_cast (by linarith only [hqy,hyhi] : (q:ℝ)+2 ≤ 2*t.primeCounting)⟩

private theorem pc_step (k : ℕ) : Nat.primeCounting (k + 1) ≤ Nat.primeCounting k + 1 := by
  change Nat.count Nat.Prime ((k+1)+1) ≤ Nat.count Nat.Prime (k+1) + 1
  rw [Nat.count_succ]
  split <;> omega

/-- The first crossing, not monotonicity, is the key property. -/
private theorem walk (f : ℕ → ℕ) {lo hi y : ℕ} (hlo : lo ≤ hi)
    (hylo : f lo ≤ y) (hyhi : y ≤ f hi)
    (step : ∀ i, f (i+1) ≤ f i + 1) :
    ∃ i, lo ≤ i ∧ i ≤ hi ∧ f i = y := by
  have ex : ∃ d, y ≤ f (lo + d) := ⟨hi-lo, by simpa [Nat.add_sub_of_le hlo] using hyhi⟩
  let d := Nat.find ex
  have hd : y ≤ f (lo+d) := Nat.find_spec ex
  have hdu : d ≤ hi-lo := Nat.find_min' ex (by simpa [Nat.add_sub_of_le hlo] using hyhi)
  refine ⟨lo+d, by omega, by omega, ?_⟩
  by_cases hz : d = 0
  · simp [hz] at hd ⊢
    omega
  · have hlt : d-1 < d := by omega
    have hprev : ¬ y ≤ f (lo+(d-1)) := Nat.find_min ex hlt
    have hs := step (lo+(d-1))
    rw [show lo+(d-1)+1=lo+d by omega] at hs
    omega

theorem split_of_window {n q c : ℕ} (hn : 2 ≤ n)
    (prime : q.Prime) (hlo : Nat.primeCounting (2*(n/2)) ≤ q) (hhi : q+c ≤ 2*Nat.primeCounting (n/2)) :
    ∃ k m : ℕ, k + m = n ∧ 0 < k ∧ k ≤ m ∧ (Nat.primeCounting k + Nat.primeCounting m - c).Prime := by
  let f : ℕ → ℕ := fun i => Nat.primeCounting i + Nat.primeCounting (n-i)
  have hstart : f 1 ≤ q+c := by
    change Nat.primeCounting 1+Nat.primeCounting (n-1) ≤ q+c
    rw [Nat.primeCounting_one, zero_add]
    have h := Nat.monotone_primeCounting (show n-1 ≤ 2*(n/2) by omega)
    omega
  have hend : q+c ≤ f (n/2) := by
    have h := Nat.monotone_primeCounting (show n/2 ≤ n - n/2 by omega)
    change q+c ≤ Nat.primeCounting (n/2)+Nat.primeCounting (n-n/2)
    omega
  have step : ∀ i, f (i+1) ≤ f i+1 := by
    intro i
    have h := pc_step i
    have h' := Nat.monotone_primeCounting (show n-(i+1) ≤ n-i by omega)
    change Nat.primeCounting (i+1) + Nat.primeCounting (n-(i+1)) ≤ Nat.primeCounting i + Nat.primeCounting (n-i) + 1
    omega
  obtain ⟨k,h1,h2,hv⟩ := walk f (by omega : 1 ≤ n/2) hstart hend step
  change Nat.primeCounting k + Nat.primeCounting (n-k) = q+c at hv
  exact ⟨k,n-k,by omega,by omega,by omega,by rwa [hv, Nat.add_sub_cancel]⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem primeTable (p : ℕ) (hp : p.Prime) :
    p ∣ 279734996817854936178276161872067809674997230 ↔ p ≤ 109 := by
  constructor
  · intro h
    exact hp.dvd_factorial.mp (dvd_trans h (by decide +kernel : 279734996817854936178276161872067809674997230 ∣ (109 : ℕ).factorial))
  · intro h
    have ht : ∀ k : Fin 110, k.val.Prime → k.val ∣ 279734996817854936178276161872067809674997230 := by decide +kernel
    exact ht ⟨p,by omega⟩ hp

private theorem gcdPrime {Q m : ℕ} (tab : ∀ p : ℕ, p.Prime → (p ∣ Q ↔ p ≤ 109))
    (hl : 109 < m) (hu : m < 12100) : m.Prime ↔ Nat.gcd m Q = 1 := by
  constructor
  · intro hp
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    exact (not_le.mpr hl) ((tab m hp).mp hd)
  · intro h
    by_contra hn
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hsq : p^2 ≤ m := Nat.minFac_sq_le_self (by omega) hn
    have hple : p ≤ 109 := by
      by_contra! bad
      have hi := Nat.pow_le_pow_left (by omega : 110 ≤ p) 2
      omega
    have hd : p ∣ Nat.gcd m Q := Nat.dvd_gcd (Nat.minFac_dvd m) ((tab p hp).mpr hple)
    rw [h] at hd
    exact hp.not_dvd_one hd

private theorem grow {Q a d A D : ℕ} (tab : ∀ p : ℕ, p.Prime → (p ∣ Q ↔ p ≤ 109))
    (ha : 109 < a) (hu : a+d ≤ 12100) (hx : Nat.count Nat.Prime a = A)
    (hm : Nat.count (fun j : ℕ => Nat.gcd (a+j) Q = 1) d = D) :
    Nat.count Nat.Prime (a+d) = A+D := by
  rw [Nat.count_add,hx,←hm]
  congr 1
  rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  by_cases hi : i<d
  · simpa only [hi,true_and] using (gcdPrime tab (by omega : 109<a+i) (by omega : a+i<12100))
  · simp [hi]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at0 : Nat.count Nat.Prime 0 = 0 :=
  by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at314 : Nat.count Nat.Prime 314 = 65 :=
  by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at317 : Nat.count Nat.Prime 317 = 65 :=
  by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at361 : Nat.count Nat.Prime 361 = 72 :=
  grow (a:=317) (d:=44) (A:=65) (D:=7) primeTable (by decide) (by decide) at317 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at406 : Nat.count Nat.Prime 406 = 79 :=
  grow (a:=361) (d:=45) (A:=72) (D:=7) primeTable (by decide) (by decide) at361 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at442 : Nat.count Nat.Prime 442 = 85 :=
  grow (a:=406) (d:=36) (A:=79) (D:=6) primeTable (by decide) (by decide) at406 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at500 : Nat.count Nat.Prime 500 = 95 :=
  grow (a:=442) (d:=58) (A:=85) (D:=10) primeTable (by decide) (by decide) at442 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at547 : Nat.count Nat.Prime 547 = 100 :=
  grow (a:=500) (d:=47) (A:=95) (D:=5) primeTable (by decide) (by decide) at500 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at608 : Nat.count Nat.Prime 608 = 111 :=
  grow (a:=547) (d:=61) (A:=100) (D:=11) primeTable (by decide) (by decide) at547 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at652 : Nat.count Nat.Prime 652 = 118 :=
  grow (a:=608) (d:=44) (A:=111) (D:=7) primeTable (by decide) (by decide) at608 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at719 : Nat.count Nat.Prime 719 = 127 :=
  grow (a:=652) (d:=67) (A:=118) (D:=9) primeTable (by decide) (by decide) at652 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at742 : Nat.count Nat.Prime 742 = 131 :=
  grow (a:=719) (d:=23) (A:=127) (D:=4) primeTable (by decide) (by decide) at719 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at809 : Nat.count Nat.Prime 809 = 139 :=
  grow (a:=742) (d:=67) (A:=131) (D:=8) primeTable (by decide) (by decide) at742 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at815 : Nat.count Nat.Prime 815 = 141 :=
  grow (a:=809) (d:=6) (A:=139) (D:=2) primeTable (by decide) (by decide) at809 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at881 : Nat.count Nat.Prime 881 = 151 :=
  grow (a:=815) (d:=66) (A:=141) (D:=10) primeTable (by decide) (by decide) at815 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at896 : Nat.count Nat.Prime 896 = 154 :=
  grow (a:=881) (d:=15) (A:=151) (D:=3) primeTable (by decide) (by decide) at881 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at967 : Nat.count Nat.Prime 967 = 162 :=
  grow (a:=896) (d:=71) (A:=154) (D:=8) primeTable (by decide) (by decide) at896 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at997 : Nat.count Nat.Prime 997 = 167 :=
  grow (a:=967) (d:=30) (A:=162) (D:=5) primeTable (by decide) (by decide) at967 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1057 : Nat.count Nat.Prime 1057 = 177 :=
  grow (a:=997) (d:=60) (A:=167) (D:=10) primeTable (by decide) (by decide) at997 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1091 : Nat.count Nat.Prime 1091 = 181 :=
  grow (a:=1057) (d:=34) (A:=177) (D:=4) primeTable (by decide) (by decide) at1057 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1180 : Nat.count Nat.Prime 1180 = 193 :=
  grow (a:=1091) (d:=89) (A:=181) (D:=12) primeTable (by decide) (by decide) at1091 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1213 : Nat.count Nat.Prime 1213 = 197 :=
  grow (a:=1180) (d:=33) (A:=193) (D:=4) primeTable (by decide) (by decide) at1180 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1301 : Nat.count Nat.Prime 1301 = 211 :=
  grow (a:=1213) (d:=88) (A:=197) (D:=14) primeTable (by decide) (by decide) at1213 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1330 : Nat.count Nat.Prime 1330 = 217 :=
  grow (a:=1301) (d:=29) (A:=211) (D:=6) primeTable (by decide) (by decide) at1301 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1481 : Nat.count Nat.Prime 1481 = 233 :=
  grow (a:=1330) (d:=151) (A:=217) (D:=16) primeTable (by decide) (by decide) at1330 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1507 : Nat.count Nat.Prime 1507 = 239 :=
  grow (a:=1481) (d:=26) (A:=233) (D:=6) primeTable (by decide) (by decide) at1481 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1627 : Nat.count Nat.Prime 1627 = 257 :=
  grow (a:=1507) (d:=120) (A:=239) (D:=18) primeTable (by decide) (by decide) at1507 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1663 : Nat.count Nat.Prime 1663 = 260 :=
  grow (a:=1627) (d:=36) (A:=257) (D:=3) primeTable (by decide) (by decide) at1627 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1789 : Nat.count Nat.Prime 1789 = 277 :=
  grow (a:=1663) (d:=126) (A:=260) (D:=17) primeTable (by decide) (by decide) at1663 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1823 : Nat.count Nat.Prime 1823 = 280 :=
  grow (a:=1789) (d:=34) (A:=277) (D:=3) primeTable (by decide) (by decide) at1789 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1931 : Nat.count Nat.Prime 1931 = 293 :=
  grow (a:=1823) (d:=108) (A:=280) (D:=13) primeTable (by decide) (by decide) at1823 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at2026 : Nat.count Nat.Prime 2026 = 306 :=
  grow (a:=1931) (d:=95) (A:=293) (D:=13) primeTable (by decide) (by decide) at1931 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at2111 : Nat.count Nat.Prime 2111 = 317 :=
  grow (a:=2026) (d:=85) (A:=306) (D:=11) primeTable (by decide) (by decide) at2026 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at2242 : Nat.count Nat.Prime 2242 = 333 :=
  grow (a:=2111) (d:=131) (A:=317) (D:=16) primeTable (by decide) (by decide) at2111 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at2357 : Nat.count Nat.Prime 2357 = 349 :=
  grow (a:=2242) (d:=115) (A:=333) (D:=16) primeTable (by decide) (by decide) at2242 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at2477 : Nat.count Nat.Prime 2477 = 366 :=
  grow (a:=2357) (d:=120) (A:=349) (D:=17) primeTable (by decide) (by decide) at2357 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at2657 : Nat.count Nat.Prime 2657 = 383 :=
  grow (a:=2477) (d:=180) (A:=366) (D:=17) primeTable (by decide) (by decide) at2477 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at2755 : Nat.count Nat.Prime 2755 = 402 :=
  grow (a:=2657) (d:=98) (A:=383) (D:=19) primeTable (by decide) (by decide) at2657 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at3011 : Nat.count Nat.Prime 3011 = 431 :=
  grow (a:=2755) (d:=256) (A:=402) (D:=29) primeTable (by decide) (by decide) at2755 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at3062 : Nat.count Nat.Prime 3062 = 438 :=
  grow (a:=3011) (d:=51) (A:=431) (D:=7) primeTable (by decide) (by decide) at3011 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at3323 : Nat.count Nat.Prime 3323 = 467 :=
  grow (a:=3062) (d:=261) (A:=438) (D:=29) primeTable (by decide) (by decide) at3062 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at3352 : Nat.count Nat.Prime 3352 = 472 :=
  grow (a:=3323) (d:=29) (A:=467) (D:=5) primeTable (by decide) (by decide) at3323 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at3643 : Nat.count Nat.Prime 3643 = 509 :=
  grow (a:=3352) (d:=291) (A:=472) (D:=37) primeTable (by decide) (by decide) at3352 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at3718 : Nat.count Nat.Prime 3718 = 518 :=
  grow (a:=3643) (d:=75) (A:=509) (D:=9) primeTable (by decide) (by decide) at3643 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at4049 : Nat.count Nat.Prime 4049 = 557 :=
  grow (a:=3718) (d:=331) (A:=518) (D:=39) primeTable (by decide) (by decide) at3718 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at4120 : Nat.count Nat.Prime 4120 = 566 :=
  grow (a:=4049) (d:=71) (A:=557) (D:=9) primeTable (by decide) (by decide) at4049 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at4481 : Nat.count Nat.Prime 4481 = 607 :=
  grow (a:=4120) (d:=361) (A:=566) (D:=41) primeTable (by decide) (by decide) at4120 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at4556 : Nat.count Nat.Prime 4556 = 617 :=
  grow (a:=4481) (d:=75) (A:=607) (D:=10) primeTable (by decide) (by decide) at4481 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at4951 : Nat.count Nat.Prime 4951 = 661 :=
  grow (a:=4556) (d:=395) (A:=617) (D:=44) primeTable (by decide) (by decide) at4556 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at5020 : Nat.count Nat.Prime 5020 = 672 :=
  grow (a:=4951) (d:=69) (A:=661) (D:=11) primeTable (by decide) (by decide) at4951 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at5470 : Nat.count Nat.Prime 5470 = 721 :=
  grow (a:=5020) (d:=450) (A:=672) (D:=49) primeTable (by decide) (by decide) at5020 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at5507 : Nat.count Nat.Prime 5507 = 727 :=
  grow (a:=5470) (d:=37) (A:=721) (D:=6) primeTable (by decide) (by decide) at5470 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at6007 : Nat.count Nat.Prime 6007 = 783 :=
  grow (a:=5507) (d:=500) (A:=727) (D:=56) primeTable (by decide) (by decide) at5507 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at6121 : Nat.count Nat.Prime 6121 = 797 :=
  grow (a:=6007) (d:=114) (A:=783) (D:=14) primeTable (by decide) (by decide) at6007 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at6556 : Nat.count Nat.Prime 6556 = 847 :=
  grow (a:=6121) (d:=435) (A:=797) (D:=50) primeTable (by decide) (by decide) at6121 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at6701 : Nat.count Nat.Prime 6701 = 863 :=
  grow (a:=6556) (d:=145) (A:=847) (D:=16) primeTable (by decide) (by decide) at6556 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at7100 : Nat.count Nat.Prime 7100 = 909 :=
  grow (a:=6701) (d:=399) (A:=863) (D:=46) primeTable (by decide) (by decide) at6701 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at7433 : Nat.count Nat.Prime 7433 = 941 :=
  grow (a:=7100) (d:=333) (A:=909) (D:=32) primeTable (by decide) (by decide) at7100 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at7765 : Nat.count Nat.Prime 7765 = 985 :=
  grow (a:=7433) (d:=332) (A:=941) (D:=44) primeTable (by decide) (by decide) at7433 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at8237 : Nat.count Nat.Prime 8237 = 1033 :=
  grow (a:=7765) (d:=472) (A:=985) (D:=48) primeTable (by decide) (by decide) at7765 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at8465 : Nat.count Nat.Prime 8465 = 1058 :=
  grow (a:=8237) (d:=228) (A:=1033) (D:=25) primeTable (by decide) (by decide) at8237 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at8977 : Nat.count Nat.Prime 8977 = 1116 :=
  grow (a:=8465) (d:=512) (A:=1058) (D:=58) primeTable (by decide) (by decide) at8465 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at9109 : Nat.count Nat.Prime 9109 = 1129 :=
  grow (a:=8977) (d:=132) (A:=1116) (D:=13) primeTable (by decide) (by decide) at8977 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at9227 : Nat.count Nat.Prime 9227 = 1143 :=
  grow (a:=9109) (d:=118) (A:=1129) (D:=14) primeTable (by decide) (by decide) at9109 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at9739 : Nat.count Nat.Prime 9739 = 1200 :=
  grow (a:=9227) (d:=512) (A:=1143) (D:=57) primeTable (by decide) (by decide) at9227 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at10037 : Nat.count Nat.Prime 10037 = 1231 :=
  grow (a:=9739) (d:=298) (A:=1200) (D:=31) primeTable (by decide) (by decide) at9739 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at10088 : Nat.count Nat.Prime 10088 = 1237 :=
  grow (a:=10037) (d:=51) (A:=1231) (D:=6) primeTable (by decide) (by decide) at10037 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at10600 : Nat.count Nat.Prime 10600 = 1292 :=
  grow (a:=10088) (d:=512) (A:=1237) (D:=55) primeTable (by decide) (by decide) at10088 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at10937 : Nat.count Nat.Prime 10937 = 1327 :=
  grow (a:=10600) (d:=337) (A:=1292) (D:=35) primeTable (by decide) (by decide) at10600 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at11017 : Nat.count Nat.Prime 11017 = 1336 :=
  grow (a:=10937) (d:=80) (A:=1327) (D:=9) primeTable (by decide) (by decide) at10937 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at11529 : Nat.count Nat.Prime 11529 = 1390 :=
  grow (a:=11017) (d:=512) (A:=1336) (D:=54) primeTable (by decide) (by decide) at11017 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at11980 : Nat.count Nat.Prime 11980 = 1436 :=
  grow (a:=11529) (d:=451) (A:=1390) (D:=46) primeTable (by decide) (by decide) at11529 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at12011 : Nat.count Nat.Prime 12011 = 1439 :=
  grow (a:=11980) (d:=31) (A:=1436) (D:=3) primeTable (by decide) (by decide) at11980 (by decide +kernel)
private theorem byBlock {n a b q : ℕ} (hna : a ≤ n) (hnb : n ≤ b) (hn : 2 ≤ n)
    (ho : b % 2 = 1) (hq : q.Prime) (hl : (b-1).primeCounting ≤ q)
    (hh : q+2 ≤ 2*(a/2).primeCounting) :
    ∃ k m : ℕ, k + m = n ∧ 0 < k ∧ k ≤ m ∧ (k.primeCounting + m.primeCounting - 2).Prime := by
  apply split_of_window hn hq
  · exact (Nat.monotone_primeCounting (by omega)).trans hl
  · have hh' := Nat.monotone_primeCounting (show a/2 ≤ n/2 by omega)
    omega


private theorem microGrow {x d A D : ℕ} (hx : x.primeCounting = A)
    (hd : Nat.count (fun j : ℕ => (x+1+j).Prime) d = D) : (x+d).primeCounting = A+D := by
  change Nat.count Nat.Prime ((x+d)+1) = A+D
  rw [show (x+d)+1 = (x+1)+d by omega, Nat.count_add, show Nat.count Nat.Prime (x+1) = A from hx, hd]

private theorem micro {n a b k x y : ℕ} (hlo : a ≤ n) (hhi : n ≤ b)
    (hk : 0 < k ∧ 2*k ≤ a) (hK : k.primeCounting = x) (hL : (a-k).primeCounting = y)
    (hR : (b-k).primeCounting = y) (hp : (x+y-2).Prime) :
    ∃ k m : ℕ, k + m = n ∧ 0 < k ∧ k ≤ m ∧ (k.primeCounting + m.primeCounting - 2).Prime := by
  have hleft := Nat.monotone_primeCounting (show a-k ≤ n-k by omega)
  have hright := Nat.monotone_primeCounting (show n-k ≤ b-k by omega)
  have middle : (n-k).primeCounting = y := by omega
  exact ⟨k,n-k,by omega,hk.1,by omega,by rwa [hK,middle]⟩

private theorem sr0 : Nat.primeCounting 0 = 0 := by decide
private theorem sr1 : Nat.primeCounting 1 = 0 :=
  microGrow (x:=0) (d:=1) (A:=0) (D:=0) sr0 (by decide +kernel)
private theorem sr2 : Nat.primeCounting 2 = 1 :=
  microGrow (x:=1) (d:=1) (A:=0) (D:=1) sr1 (by decide +kernel)
private theorem sr3 : Nat.primeCounting 3 = 2 :=
  microGrow (x:=2) (d:=1) (A:=1) (D:=1) sr2 (by decide +kernel)
private theorem sr4 : Nat.primeCounting 4 = 2 :=
  microGrow (x:=3) (d:=1) (A:=2) (D:=0) sr3 (by decide +kernel)
private theorem sr5 : Nat.primeCounting 5 = 3 :=
  microGrow (x:=4) (d:=1) (A:=2) (D:=1) sr4 (by decide +kernel)
private theorem sr6 : Nat.primeCounting 6 = 3 :=
  microGrow (x:=5) (d:=1) (A:=3) (D:=0) sr5 (by decide +kernel)
private theorem sr7 : Nat.primeCounting 7 = 4 :=
  microGrow (x:=6) (d:=1) (A:=3) (D:=1) sr6 (by decide +kernel)
private theorem sr8 : Nat.primeCounting 8 = 4 :=
  microGrow (x:=7) (d:=1) (A:=4) (D:=0) sr7 (by decide +kernel)
private theorem sr10 : Nat.primeCounting 10 = 4 :=
  microGrow (x:=8) (d:=2) (A:=4) (D:=0) sr8 (by decide +kernel)
private theorem sr12 : Nat.primeCounting 12 = 5 :=
  microGrow (x:=10) (d:=2) (A:=4) (D:=1) sr10 (by decide +kernel)
private theorem sr13 : Nat.primeCounting 13 = 6 :=
  microGrow (x:=12) (d:=1) (A:=5) (D:=1) sr12 (by decide +kernel)
private theorem sr14 : Nat.primeCounting 14 = 6 :=
  microGrow (x:=13) (d:=1) (A:=6) (D:=0) sr13 (by decide +kernel)
private theorem sr16 : Nat.primeCounting 16 = 6 :=
  microGrow (x:=14) (d:=2) (A:=6) (D:=0) sr14 (by decide +kernel)
private theorem sr18 : Nat.primeCounting 18 = 7 :=
  microGrow (x:=16) (d:=2) (A:=6) (D:=1) sr16 (by decide +kernel)
private theorem sr21 : Nat.primeCounting 21 = 8 :=
  microGrow (x:=18) (d:=3) (A:=7) (D:=1) sr18 (by decide +kernel)
private theorem sr22 : Nat.primeCounting 22 = 8 :=
  microGrow (x:=21) (d:=1) (A:=8) (D:=0) sr21 (by decide +kernel)
private theorem sr23 : Nat.primeCounting 23 = 9 :=
  microGrow (x:=22) (d:=1) (A:=8) (D:=1) sr22 (by decide +kernel)
private theorem sr24 : Nat.primeCounting 24 = 9 :=
  microGrow (x:=23) (d:=1) (A:=9) (D:=0) sr23 (by decide +kernel)
private theorem sr26 : Nat.primeCounting 26 = 9 :=
  microGrow (x:=24) (d:=2) (A:=9) (D:=0) sr24 (by decide +kernel)
private theorem sr27 : Nat.primeCounting 27 = 9 :=
  microGrow (x:=26) (d:=1) (A:=9) (D:=0) sr26 (by decide +kernel)
private theorem sr28 : Nat.primeCounting 28 = 9 :=
  microGrow (x:=27) (d:=1) (A:=9) (D:=0) sr27 (by decide +kernel)
private theorem sr29 : Nat.primeCounting 29 = 10 :=
  microGrow (x:=28) (d:=1) (A:=9) (D:=1) sr28 (by decide +kernel)
private theorem sr30 : Nat.primeCounting 30 = 10 :=
  microGrow (x:=29) (d:=1) (A:=10) (D:=0) sr29 (by decide +kernel)
private theorem sr31 : Nat.primeCounting 31 = 11 :=
  microGrow (x:=30) (d:=1) (A:=10) (D:=1) sr30 (by decide +kernel)
private theorem sr32 : Nat.primeCounting 32 = 11 :=
  microGrow (x:=31) (d:=1) (A:=11) (D:=0) sr31 (by decide +kernel)
private theorem sr36 : Nat.primeCounting 36 = 11 :=
  microGrow (x:=32) (d:=4) (A:=11) (D:=0) sr32 (by decide +kernel)
private theorem sr40 : Nat.primeCounting 40 = 12 :=
  microGrow (x:=36) (d:=4) (A:=11) (D:=1) sr36 (by decide +kernel)
private theorem sr42 : Nat.primeCounting 42 = 13 :=
  microGrow (x:=40) (d:=2) (A:=12) (D:=1) sr40 (by decide +kernel)
private theorem sr44 : Nat.primeCounting 44 = 14 :=
  microGrow (x:=42) (d:=2) (A:=13) (D:=1) sr42 (by decide +kernel)
private theorem sr45 : Nat.primeCounting 45 = 14 :=
  microGrow (x:=44) (d:=1) (A:=14) (D:=0) sr44 (by decide +kernel)
private theorem sr46 : Nat.primeCounting 46 = 14 :=
  microGrow (x:=45) (d:=1) (A:=14) (D:=0) sr45 (by decide +kernel)
private theorem sr47 : Nat.primeCounting 47 = 15 :=
  microGrow (x:=46) (d:=1) (A:=14) (D:=1) sr46 (by decide +kernel)
private theorem sr48 : Nat.primeCounting 48 = 15 :=
  microGrow (x:=47) (d:=1) (A:=15) (D:=0) sr47 (by decide +kernel)
private theorem sr49 : Nat.primeCounting 49 = 15 :=
  microGrow (x:=48) (d:=1) (A:=15) (D:=0) sr48 (by decide +kernel)
private theorem sr52 : Nat.primeCounting 52 = 15 :=
  microGrow (x:=49) (d:=3) (A:=15) (D:=0) sr49 (by decide +kernel)
private theorem sr53 : Nat.primeCounting 53 = 16 :=
  microGrow (x:=52) (d:=1) (A:=15) (D:=1) sr52 (by decide +kernel)
private theorem sr56 : Nat.primeCounting 56 = 16 :=
  microGrow (x:=53) (d:=3) (A:=16) (D:=0) sr53 (by decide +kernel)
private theorem sr58 : Nat.primeCounting 58 = 16 :=
  microGrow (x:=56) (d:=2) (A:=16) (D:=0) sr56 (by decide +kernel)
private theorem sr61 : Nat.primeCounting 61 = 18 :=
  microGrow (x:=58) (d:=3) (A:=16) (D:=2) sr58 (by decide +kernel)
private theorem sr62 : Nat.primeCounting 62 = 18 :=
  microGrow (x:=61) (d:=1) (A:=18) (D:=0) sr61 (by decide +kernel)
private theorem sr66 : Nat.primeCounting 66 = 18 :=
  microGrow (x:=62) (d:=4) (A:=18) (D:=0) sr62 (by decide +kernel)
private theorem sr68 : Nat.primeCounting 68 = 19 :=
  microGrow (x:=66) (d:=2) (A:=18) (D:=1) sr66 (by decide +kernel)
private theorem sr70 : Nat.primeCounting 70 = 19 :=
  microGrow (x:=68) (d:=2) (A:=19) (D:=0) sr68 (by decide +kernel)
private theorem sr74 : Nat.primeCounting 74 = 21 :=
  microGrow (x:=70) (d:=4) (A:=19) (D:=2) sr70 (by decide +kernel)
private theorem sr78 : Nat.primeCounting 78 = 21 :=
  microGrow (x:=74) (d:=4) (A:=21) (D:=0) sr74 (by decide +kernel)
private theorem sr83 : Nat.primeCounting 83 = 23 :=
  microGrow (x:=78) (d:=5) (A:=21) (D:=2) sr78 (by decide +kernel)
private theorem sr86 : Nat.primeCounting 86 = 23 :=
  microGrow (x:=83) (d:=3) (A:=23) (D:=0) sr83 (by decide +kernel)
private theorem sr88 : Nat.primeCounting 88 = 23 :=
  microGrow (x:=86) (d:=2) (A:=23) (D:=0) sr86 (by decide +kernel)
private theorem sr90 : Nat.primeCounting 90 = 24 :=
  microGrow (x:=88) (d:=2) (A:=23) (D:=1) sr88 (by decide +kernel)
private theorem sr96 : Nat.primeCounting 96 = 24 :=
  microGrow (x:=90) (d:=6) (A:=24) (D:=0) sr90 (by decide +kernel)
private theorem sr98 : Nat.primeCounting 98 = 25 :=
  microGrow (x:=96) (d:=2) (A:=24) (D:=1) sr96 (by decide +kernel)
private theorem sr100 : Nat.primeCounting 100 = 25 :=
  microGrow (x:=98) (d:=2) (A:=25) (D:=0) sr98 (by decide +kernel)
private theorem sr102 : Nat.primeCounting 102 = 26 :=
  microGrow (x:=100) (d:=2) (A:=25) (D:=1) sr100 (by decide +kernel)
private theorem sr106 : Nat.primeCounting 106 = 27 :=
  microGrow (x:=102) (d:=4) (A:=26) (D:=1) sr102 (by decide +kernel)
private theorem sr108 : Nat.primeCounting 108 = 28 :=
  microGrow (x:=106) (d:=2) (A:=27) (D:=1) sr106 (by decide +kernel)
private theorem sr110 : Nat.primeCounting 110 = 29 :=
  microGrow (x:=108) (d:=2) (A:=28) (D:=1) sr108 (by decide +kernel)
private theorem sr113 : Nat.primeCounting 113 = 30 :=
  microGrow (x:=110) (d:=3) (A:=29) (D:=1) sr110 (by decide +kernel)
private theorem sr115 : Nat.primeCounting 115 = 30 :=
  microGrow (x:=113) (d:=2) (A:=30) (D:=0) sr113 (by decide +kernel)
private theorem sr117 : Nat.primeCounting 117 = 30 :=
  microGrow (x:=115) (d:=2) (A:=30) (D:=0) sr115 (by decide +kernel)
private theorem sr118 : Nat.primeCounting 118 = 30 :=
  microGrow (x:=117) (d:=1) (A:=30) (D:=0) sr117 (by decide +kernel)
private theorem sr123 : Nat.primeCounting 123 = 30 :=
  microGrow (x:=118) (d:=5) (A:=30) (D:=0) sr118 (by decide +kernel)
private theorem sr126 : Nat.primeCounting 126 = 30 :=
  microGrow (x:=123) (d:=3) (A:=30) (D:=0) sr123 (by decide +kernel)
private theorem sr131 : Nat.primeCounting 131 = 32 :=
  microGrow (x:=126) (d:=5) (A:=30) (D:=2) sr126 (by decide +kernel)
private theorem sr136 : Nat.primeCounting 136 = 32 :=
  microGrow (x:=131) (d:=5) (A:=32) (D:=0) sr131 (by decide +kernel)
private theorem sr139 : Nat.primeCounting 139 = 34 :=
  microGrow (x:=136) (d:=3) (A:=32) (D:=2) sr136 (by decide +kernel)
private theorem sr141 : Nat.primeCounting 141 = 34 :=
  microGrow (x:=139) (d:=2) (A:=34) (D:=0) sr139 (by decide +kernel)
private theorem sr146 : Nat.primeCounting 146 = 34 :=
  microGrow (x:=141) (d:=5) (A:=34) (D:=0) sr141 (by decide +kernel)
private theorem sr148 : Nat.primeCounting 148 = 34 :=
  microGrow (x:=146) (d:=2) (A:=34) (D:=0) sr146 (by decide +kernel)
private theorem sr157 : Nat.primeCounting 157 = 37 :=
  microGrow (x:=148) (d:=9) (A:=34) (D:=3) sr148 (by decide +kernel)
private theorem sr160 : Nat.primeCounting 160 = 37 :=
  microGrow (x:=157) (d:=3) (A:=37) (D:=0) sr157 (by decide +kernel)
private theorem sr162 : Nat.primeCounting 162 = 37 :=
  microGrow (x:=160) (d:=2) (A:=37) (D:=0) sr160 (by decide +kernel)
private theorem sr172 : Nat.primeCounting 172 = 39 :=
  microGrow (x:=162) (d:=10) (A:=37) (D:=2) sr162 (by decide +kernel)
private theorem sr184 : Nat.primeCounting 184 = 42 :=
  microGrow (x:=172) (d:=12) (A:=39) (D:=3) sr172 (by decide +kernel)
private theorem sr185 : Nat.primeCounting 185 = 42 :=
  microGrow (x:=184) (d:=1) (A:=42) (D:=0) sr184 (by decide +kernel)
private theorem sr190 : Nat.primeCounting 190 = 42 :=
  microGrow (x:=185) (d:=5) (A:=42) (D:=0) sr185 (by decide +kernel)
private theorem sr199 : Nat.primeCounting 199 = 46 :=
  microGrow (x:=190) (d:=9) (A:=42) (D:=4) sr190 (by decide +kernel)
private theorem sr202 : Nat.primeCounting 202 = 46 :=
  microGrow (x:=199) (d:=3) (A:=46) (D:=0) sr199 (by decide +kernel)
private theorem sr203 : Nat.primeCounting 203 = 46 :=
  microGrow (x:=202) (d:=1) (A:=46) (D:=0) sr202 (by decide +kernel)
private theorem sr210 : Nat.primeCounting 210 = 46 :=
  microGrow (x:=203) (d:=7) (A:=46) (D:=0) sr203 (by decide +kernel)
private theorem sr211 : Nat.primeCounting 211 = 47 :=
  microGrow (x:=210) (d:=1) (A:=46) (D:=1) sr210 (by decide +kernel)
private theorem sr213 : Nat.primeCounting 213 = 47 :=
  microGrow (x:=211) (d:=2) (A:=47) (D:=0) sr211 (by decide +kernel)
private theorem sr217 : Nat.primeCounting 217 = 47 :=
  microGrow (x:=213) (d:=4) (A:=47) (D:=0) sr213 (by decide +kernel)
private theorem sr218 : Nat.primeCounting 218 = 47 :=
  microGrow (x:=217) (d:=1) (A:=47) (D:=0) sr217 (by decide +kernel)
private theorem sr222 : Nat.primeCounting 222 = 47 :=
  microGrow (x:=218) (d:=4) (A:=47) (D:=0) sr218 (by decide +kernel)
private theorem sr241 : Nat.primeCounting 241 = 53 :=
  microGrow (x:=222) (d:=19) (A:=47) (D:=6) sr222 (by decide +kernel)
private theorem sr250 : Nat.primeCounting 250 = 53 :=
  microGrow (x:=241) (d:=9) (A:=53) (D:=0) sr241 (by decide +kernel)
private theorem sr251 : Nat.primeCounting 251 = 54 :=
  microGrow (x:=250) (d:=1) (A:=53) (D:=1) sr250 (by decide +kernel)
private theorem sr256 : Nat.primeCounting 256 = 54 :=
  microGrow (x:=251) (d:=5) (A:=54) (D:=0) sr251 (by decide +kernel)
private theorem sr283 : Nat.primeCounting 283 = 61 :=
  microGrow (x:=256) (d:=27) (A:=54) (D:=7) sr256 (by decide +kernel)
private theorem sr284 : Nat.primeCounting 284 = 61 :=
  microGrow (x:=283) (d:=1) (A:=61) (D:=0) sr283 (by decide +kernel)
private theorem sr292 : Nat.primeCounting 292 = 61 :=
  microGrow (x:=284) (d:=8) (A:=61) (D:=0) sr284 (by decide +kernel)
private theorem sr293 : Nat.primeCounting 293 = 62 :=
  microGrow (x:=292) (d:=1) (A:=61) (D:=1) sr292 (by decide +kernel)
private theorem sr295 : Nat.primeCounting 295 = 62 :=
  microGrow (x:=293) (d:=2) (A:=62) (D:=0) sr293 (by decide +kernel)
private theorem sr306 : Nat.primeCounting 306 = 62 :=
  microGrow (x:=295) (d:=11) (A:=62) (D:=0) sr295 (by decide +kernel)
private theorem sr317 : Nat.primeCounting 317 = 66 :=
  microGrow (x:=306) (d:=11) (A:=62) (D:=4) sr306 (by decide +kernel)
private theorem sr319 : Nat.primeCounting 319 = 66 :=
  microGrow (x:=317) (d:=2) (A:=66) (D:=0) sr317 (by decide +kernel)
private theorem sr321 : Nat.primeCounting 321 = 66 :=
  microGrow (x:=319) (d:=2) (A:=66) (D:=0) sr319 (by decide +kernel)
private theorem sr325 : Nat.primeCounting 325 = 66 :=
  microGrow (x:=321) (d:=4) (A:=66) (D:=0) sr321 (by decide +kernel)
private theorem sr330 : Nat.primeCounting 330 = 66 :=
  microGrow (x:=325) (d:=5) (A:=66) (D:=0) sr325 (by decide +kernel)
private theorem sr337 : Nat.primeCounting 337 = 68 :=
  microGrow (x:=330) (d:=7) (A:=66) (D:=2) sr330 (by decide +kernel)
private theorem sr341 : Nat.primeCounting 341 = 68 :=
  microGrow (x:=337) (d:=4) (A:=68) (D:=0) sr337 (by decide +kernel)
private theorem sr361 : Nat.primeCounting 361 = 72 :=
  microGrow (x:=341) (d:=20) (A:=68) (D:=4) sr341 (by decide +kernel)
private theorem sr366 : Nat.primeCounting 366 = 72 :=
  microGrow (x:=361) (d:=5) (A:=72) (D:=0) sr361 (by decide +kernel)
private theorem sr391 : Nat.primeCounting 391 = 77 :=
  microGrow (x:=366) (d:=25) (A:=72) (D:=5) sr366 (by decide +kernel)
private theorem sr396 : Nat.primeCounting 396 = 77 :=
  microGrow (x:=391) (d:=5) (A:=77) (D:=0) sr391 (by decide +kernel)
private theorem sr401 : Nat.primeCounting 401 = 79 :=
  microGrow (x:=396) (d:=5) (A:=77) (D:=2) sr396 (by decide +kernel)
private theorem sr408 : Nat.primeCounting 408 = 79 :=
  microGrow (x:=401) (d:=7) (A:=79) (D:=0) sr401 (by decide +kernel)
private theorem sr409 : Nat.primeCounting 409 = 80 :=
  microGrow (x:=408) (d:=1) (A:=79) (D:=1) sr408 (by decide +kernel)
private theorem sr418 : Nat.primeCounting 418 = 80 :=
  microGrow (x:=409) (d:=9) (A:=80) (D:=0) sr409 (by decide +kernel)
private theorem sr509 : Nat.primeCounting 509 = 97 :=
  microGrow (x:=418) (d:=91) (A:=80) (D:=17) sr418 (by decide +kernel)
private theorem sr520 : Nat.primeCounting 520 = 97 :=
  microGrow (x:=509) (d:=11) (A:=97) (D:=0) sr509 (by decide +kernel)
private theorem sr524 : Nat.primeCounting 524 = 99 :=
  microGrow (x:=520) (d:=4) (A:=97) (D:=2) sr520 (by decide +kernel)
private theorem sr525 : Nat.primeCounting 525 = 99 :=
  microGrow (x:=524) (d:=1) (A:=99) (D:=0) sr524 (by decide +kernel)
private theorem sr526 : Nat.primeCounting 526 = 99 :=
  microGrow (x:=525) (d:=1) (A:=99) (D:=0) sr525 (by decide +kernel)
private theorem sr527 : Nat.primeCounting 527 = 99 :=
  microGrow (x:=526) (d:=1) (A:=99) (D:=0) sr526 (by decide +kernel)
private theorem sr540 : Nat.primeCounting 540 = 99 :=
  microGrow (x:=527) (d:=13) (A:=99) (D:=0) sr527 (by decide +kernel)
private theorem sr557 : Nat.primeCounting 557 = 102 :=
  microGrow (x:=540) (d:=17) (A:=99) (D:=3) sr540 (by decide +kernel)
private theorem sr562 : Nat.primeCounting 562 = 102 :=
  microGrow (x:=557) (d:=5) (A:=102) (D:=0) sr557 (by decide +kernel)
private theorem sr577 : Nat.primeCounting 577 = 106 :=
  microGrow (x:=562) (d:=15) (A:=102) (D:=4) sr562 (by decide +kernel)
private theorem sr586 : Nat.primeCounting 586 = 106 :=
  microGrow (x:=577) (d:=9) (A:=106) (D:=0) sr577 (by decide +kernel)
private theorem sr607 : Nat.primeCounting 607 = 111 :=
  microGrow (x:=586) (d:=21) (A:=106) (D:=5) sr586 (by decide +kernel)
private theorem sr612 : Nat.primeCounting 612 = 111 :=
  microGrow (x:=607) (d:=5) (A:=111) (D:=0) sr607 (by decide +kernel)

private theorem rankBlock {a b q A B n : ℕ} (hlo : a ≤ n) (hhi : n ≤ b) (ha : 2 ≤ a) (ho : b%2 = 1)
    (hq : q.Prime) (hb : Nat.count Nat.Prime b = B) (hA : Nat.count Nat.Prime (a/2+1) = A)
    (hB : B ≤ q) (hQ : q+2 ≤ 2*A) :
    ∃ k m : ℕ, k + m = n ∧ 0 < k ∧ k ≤ m ∧ (k.primeCounting + m.primeCounting - 2).Prime := by
  apply byBlock hlo hhi (by omega) ho hq
  · have hp : (b-1).primeCounting = B := by
      change Nat.count Nat.Prime (b-1+1) = B
      rw [Nat.sub_add_cancel (show 1 ≤ b by omega)]
      exact hb
    exact hp.trans_le hB
  · change q+2 ≤ 2*Nat.count Nat.Prime (a/2+1)
    simpa only [hA] using hQ
private theorem join {a b c : ℕ} (left : (∀ n : ℕ, a ≤ n → n ≤ b → ∃ k m, OMA.S_oeis_a237496.P n k m)) (right : (∀ n : ℕ, (b+1) ≤ n → n ≤ c → ∃ k m, OMA.S_oeis_a237496.P n k m)) :
    (∀ n : ℕ, a ≤ n → n ≤ c → ∃ k m, OMA.S_oeis_a237496.P n k m) := by
  intro n ha hc
  by_cases h : n ≤ b
  · exact left n ha h
  · exact right n (by omega) hc

private theorem seg6 : (∀ n : ℕ, 6 ≤ n → n ≤ 7 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=6) (b:=7) (k:=3) (x:=2) (y:=2) hlo hhi (by decide) sr3 sr3 sr4 (by decide)
private theorem seg8 : (∀ n : ℕ, 8 ≤ n → n ≤ 11 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=8) (b:=11) (k:=1) (x:=0) (y:=4) hlo hhi (by decide) sr1 sr7 sr10 (by decide)
private theorem seg12 : (∀ n : ℕ, 12 ≤ n → n ≤ 15 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=12) (b:=15) (k:=5) (x:=3) (y:=4) hlo hhi (by decide) sr5 sr7 sr10 (by decide)
private theorem seg16 : (∀ n : ℕ, 16 ≤ n → n ≤ 18 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=16) (b:=18) (k:=2) (x:=1) (y:=6) hlo hhi (by decide) sr2 sr14 sr16 (by decide)
private theorem seg19 : (∀ n : ℕ, 19 ≤ n → n ≤ 22 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=19) (b:=22) (k:=6) (x:=3) (y:=6) hlo hhi (by decide) sr6 sr13 sr16 (by decide)
private theorem seg23 : (∀ n : ℕ, 23 ≤ n → n ≤ 24 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=23) (b:=24) (k:=2) (x:=1) (y:=8) hlo hhi (by decide) sr2 sr21 sr22 (by decide)
private theorem seg25 : (∀ n : ℕ, 25 ≤ n → n ≤ 29 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=25) (b:=29) (k:=1) (x:=0) (y:=9) hlo hhi (by decide) sr1 sr24 sr28 (by decide)
private theorem seg30 : (∀ n : ℕ, 30 ≤ n → n ≤ 35 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=30) (b:=35) (k:=7) (x:=4) (y:=9) hlo hhi (by decide) sr7 sr23 sr28 (by decide)
private theorem seg36 : (∀ n : ℕ, 36 ≤ n → n ≤ 41 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=36) (b:=41) (k:=13) (x:=6) (y:=9) hlo hhi (by decide) sr13 sr23 sr28 (by decide)
private theorem seg42 : (∀ n : ℕ, 42 ≤ n → n ≤ 46 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=42) (b:=46) (k:=10) (x:=4) (y:=11) hlo hhi (by decide) sr10 sr32 sr36 (by decide)
private theorem seg47 : (∀ n : ℕ, 47 ≤ n → n ≤ 48 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=47) (b:=48) (k:=2) (x:=1) (y:=14) hlo hhi (by decide) sr2 sr45 sr46 (by decide)
private theorem seg49 : (∀ n : ℕ, 49 ≤ n → n ≤ 53 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=49) (b:=53) (k:=1) (x:=0) (y:=15) hlo hhi (by decide) sr1 sr48 sr52 (by decide)
private theorem seg54 : (∀ n : ℕ, 54 ≤ n → n ≤ 59 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=54) (b:=59) (k:=7) (x:=4) (y:=15) hlo hhi (by decide) sr7 sr47 sr52 (by decide)
private theorem seg60 : (∀ n : ℕ, 60 ≤ n → n ≤ 65 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=60) (b:=65) (k:=29) (x:=10) (y:=11) hlo hhi (by decide) sr29 sr31 sr36 (by decide)
private theorem seg66 : (∀ n : ℕ, 66 ≤ n → n ≤ 71 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=66) (b:=71) (k:=5) (x:=3) (y:=18) hlo hhi (by decide) sr5 sr61 sr66 (by decide)
private theorem seg72 : (∀ n : ℕ, 72 ≤ n → n ≤ 74 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=72) (b:=74) (k:=4) (x:=2) (y:=19) hlo hhi (by decide) sr4 sr68 sr70 (by decide)
private theorem seg75 : (∀ n : ℕ, 75 ≤ n → n ≤ 79 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=75) (b:=79) (k:=1) (x:=0) (y:=21) hlo hhi (by decide) sr1 sr74 sr78 (by decide)
private theorem seg80 : (∀ n : ℕ, 80 ≤ n → n ≤ 85 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=80) (b:=85) (k:=27) (x:=9) (y:=16) hlo hhi (by decide) sr27 sr53 sr58 (by decide)
private theorem seg86 : (∀ n : ℕ, 86 ≤ n → n ≤ 91 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=86) (b:=91) (k:=3) (x:=2) (y:=23) hlo hhi (by decide) sr3 sr83 sr88 (by decide)
private theorem seg92 : (∀ n : ℕ, 92 ≤ n → n ≤ 98 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=92) (b:=98) (k:=2) (x:=1) (y:=24) hlo hhi (by decide) sr2 sr90 sr96 (by decide)
private theorem seg99 : (∀ n : ℕ, 99 ≤ n → n ≤ 101 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=99) (b:=101) (k:=1) (x:=0) (y:=25) hlo hhi (by decide) sr1 sr98 sr100 (by decide)
private theorem seg102 : (∀ n : ℕ, 102 ≤ n → n ≤ 107 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=102) (b:=107) (k:=49) (x:=15) (y:=16) hlo hhi (by decide) sr49 sr53 sr58 (by decide)
private theorem seg108 : (∀ n : ℕ, 108 ≤ n → n ≤ 114 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=108) (b:=114) (k:=18) (x:=7) (y:=24) hlo hhi (by decide) sr18 sr90 sr96 (by decide)
private theorem seg115 : (∀ n : ℕ, 115 ≤ n → n ≤ 128 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=115) (b:=128) (k:=2) (x:=1) (y:=30) hlo hhi (by decide) sr2 sr113 sr126 (by decide)
private theorem seg129 : (∀ n : ℕ, 129 ≤ n → n ≤ 132 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=129) (b:=132) (k:=6) (x:=3) (y:=30) hlo hhi (by decide) sr6 sr123 sr126 (by decide)
private theorem seg133 : (∀ n : ℕ, 133 ≤ n → n ≤ 138 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=133) (b:=138) (k:=2) (x:=1) (y:=32) hlo hhi (by decide) sr2 sr131 sr136 (by decide)
private theorem seg139 : (∀ n : ℕ, 139 ≤ n → n ≤ 152 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=139) (b:=152) (k:=26) (x:=9) (y:=30) hlo hhi (by decide) sr26 sr113 sr126 (by decide)
private theorem seg153 : (∀ n : ℕ, 153 ≤ n → n ≤ 160 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=153) (b:=160) (k:=12) (x:=5) (y:=34) hlo hhi (by decide) sr12 sr141 sr148 (by decide)
private theorem seg161 : (∀ n : ℕ, 161 ≤ n → n ≤ 174 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=161) (b:=174) (k:=48) (x:=15) (y:=30) hlo hhi (by decide) sr48 sr113 sr126 (by decide)
private theorem seg175 : (∀ n : ℕ, 175 ≤ n → n ≤ 184 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=175) (b:=184) (k:=36) (x:=11) (y:=34) hlo hhi (by decide) sr36 sr139 sr148 (by decide)
private theorem seg185 : (∀ n : ℕ, 185 ≤ n → n ≤ 196 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=185) (b:=196) (k:=70) (x:=19) (y:=30) hlo hhi (by decide) sr70 sr115 sr126 (by decide)
private theorem seg197 : (∀ n : ℕ, 197 ≤ n → n ≤ 202 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=197) (b:=202) (k:=40) (x:=12) (y:=37) hlo hhi (by decide) sr40 sr157 sr162 (by decide)
private theorem seg203 : (∀ n : ℕ, 203 ≤ n → n ≤ 208 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=203) (b:=208) (k:=18) (x:=7) (y:=42) hlo hhi (by decide) sr18 sr185 sr190 (by decide)
private theorem seg209 : (∀ n : ℕ, 209 ≤ n → n ≤ 216 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=209) (b:=216) (k:=6) (x:=3) (y:=46) hlo hhi (by decide) sr6 sr203 sr210 (by decide)
private theorem seg217 : (∀ n : ℕ, 217 ≤ n → n ≤ 226 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=217) (b:=226) (k:=100) (x:=25) (y:=30) hlo hhi (by decide) sr100 sr117 sr126 (by decide)
private theorem seg227 : (∀ n : ℕ, 227 ≤ n → n ≤ 238 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=227) (b:=238) (k:=28) (x:=9) (y:=46) hlo hhi (by decide) sr28 sr199 sr210 (by decide)
private theorem seg239 : (∀ n : ℕ, 239 ≤ n → n ≤ 244 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=239) (b:=244) (k:=22) (x:=8) (y:=47) hlo hhi (by decide) sr22 sr217 sr222 (by decide)
private theorem seg245 : (∀ n : ℕ, 245 ≤ n → n ≤ 254 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=245) (b:=254) (k:=106) (x:=27) (y:=34) hlo hhi (by decide) sr106 sr139 sr148 (by decide)
private theorem seg255 : (∀ n : ℕ, 255 ≤ n → n ≤ 266 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=255) (b:=266) (k:=44) (x:=14) (y:=47) hlo hhi (by decide) sr44 sr211 sr222 (by decide)
private theorem seg267 : (∀ n : ℕ, 267 ≤ n → n ≤ 278 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=267) (b:=278) (k:=56) (x:=16) (y:=47) hlo hhi (by decide) sr56 sr211 sr222 (by decide)
private theorem seg279 : (∀ n : ℕ, 279 ≤ n → n ≤ 284 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=279) (b:=284) (k:=28) (x:=9) (y:=54) hlo hhi (by decide) sr28 sr251 sr256 (by decide)
private theorem seg285 : (∀ n : ℕ, 285 ≤ n → n ≤ 296 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=285) (b:=296) (k:=86) (x:=23) (y:=46) hlo hhi (by decide) sr86 sr199 sr210 (by decide)
private theorem seg297 : (∀ n : ℕ, 297 ≤ n → n ≤ 308 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=297) (b:=308) (k:=2) (x:=1) (y:=62) hlo hhi (by decide) sr2 sr295 sr306 (by decide)
private theorem seg309 : (∀ n : ℕ, 309 ≤ n → n ≤ 320 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=309) (b:=320) (k:=110) (x:=29) (y:=46) hlo hhi (by decide) sr110 sr199 sr210 (by decide)
private theorem seg321 : (∀ n : ℕ, 321 ≤ n → n ≤ 330 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=321) (b:=330) (k:=108) (x:=28) (y:=47) hlo hhi (by decide) sr108 sr213 sr222 (by decide)
private theorem seg331 : (∀ n : ℕ, 331 ≤ n → n ≤ 342 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=331) (b:=342) (k:=36) (x:=11) (y:=62) hlo hhi (by decide) sr36 sr295 sr306 (by decide)
private theorem seg343 : (∀ n : ℕ, 343 ≤ n → n ≤ 356 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=343) (b:=356) (k:=26) (x:=9) (y:=66) hlo hhi (by decide) sr26 sr317 sr330 (by decide)
private theorem seg357 : (∀ n : ℕ, 357 ≤ n → n ≤ 368 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=357) (b:=368) (k:=146) (x:=34) (y:=47) hlo hhi (by decide) sr146 sr211 sr222 (by decide)
private theorem seg369 : (∀ n : ℕ, 369 ≤ n → n ≤ 382 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=369) (b:=382) (k:=52) (x:=15) (y:=66) hlo hhi (by decide) sr52 sr317 sr330 (by decide)
private theorem seg383 : (∀ n : ℕ, 383 ≤ n → n ≤ 394 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=383) (b:=394) (k:=88) (x:=23) (y:=62) hlo hhi (by decide) sr88 sr295 sr306 (by decide)
private theorem seg395 : (∀ n : ℕ, 395 ≤ n → n ≤ 400 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=395) (b:=400) (k:=70) (x:=19) (y:=66) hlo hhi (by decide) sr70 sr325 sr330 (by decide)
private theorem seg401 : (∀ n : ℕ, 401 ≤ n → n ≤ 410 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=401) (b:=410) (k:=118) (x:=30) (y:=61) hlo hhi (by decide) sr118 sr283 sr292 (by decide)
private theorem seg411 : (∀ n : ℕ, 411 ≤ n → n ≤ 420 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=411) (b:=420) (k:=2) (x:=1) (y:=80) hlo hhi (by decide) sr2 sr409 sr418 (by decide)
private theorem seg421 : (∀ n : ℕ, 421 ≤ n → n ≤ 430 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=421) (b:=430) (k:=100) (x:=25) (y:=66) hlo hhi (by decide) sr100 sr321 sr330 (by decide)
private theorem seg431 : (∀ n : ℕ, 431 ≤ n → n ≤ 436 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=431) (b:=436) (k:=70) (x:=19) (y:=72) hlo hhi (by decide) sr70 sr361 sr366 (by decide)
private theorem seg437 : (∀ n : ℕ, 437 ≤ n → n ≤ 442 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=437) (b:=442) (k:=46) (x:=14) (y:=77) hlo hhi (by decide) sr46 sr391 sr396 (by decide)
private theorem seg443 : (∀ n : ℕ, 443 ≤ n → n ≤ 452 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=443) (b:=452) (k:=202) (x:=46) (y:=53) hlo hhi (by decide) sr202 sr241 sr250 (by decide)
private theorem seg453 : (∀ n : ℕ, 453 ≤ n → n ≤ 466 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=453) (b:=466) (k:=160) (x:=37) (y:=62) hlo hhi (by decide) sr160 sr293 sr306 (by decide)
private theorem seg467 : (∀ n : ℕ, 467 ≤ n → n ≤ 476 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=467) (b:=476) (k:=184) (x:=42) (y:=61) hlo hhi (by decide) sr184 sr283 sr292 (by decide)
private theorem seg477 : (∀ n : ℕ, 477 ≤ n → n ≤ 490 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=477) (b:=490) (k:=160) (x:=37) (y:=66) hlo hhi (by decide) sr160 sr317 sr330 (by decide)
private theorem seg491 : (∀ n : ℕ, 491 ≤ n → n ≤ 502 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=491) (b:=502) (k:=172) (x:=39) (y:=66) hlo hhi (by decide) sr172 sr319 sr330 (by decide)
private theorem seg503 : (∀ n : ℕ, 503 ≤ n → n ≤ 510 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=503) (b:=510) (k:=102) (x:=26) (y:=79) hlo hhi (by decide) sr102 sr401 sr408 (by decide)
private theorem seg511 : (∀ n : ℕ, 511 ≤ n → n ≤ 524 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=511) (b:=524) (k:=218) (x:=47) (y:=62) hlo hhi (by decide) sr218 sr293 sr306 (by decide)
private theorem seg525 : (∀ n : ℕ, 525 ≤ n → n ≤ 541 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=525) (b:=541) (k:=1) (x:=0) (y:=99) hlo hhi (by decide) sr1 sr524 sr540 (by decide)
private theorem seg542 : (∀ n : ℕ, 542 ≤ n → n ≤ 556 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=542) (b:=556) (k:=16) (x:=6) (y:=99) hlo hhi (by decide) sr16 sr526 sr540 (by decide)
private theorem seg557 : (∀ n : ℕ, 557 ≤ n → n ≤ 570 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=557) (b:=570) (k:=30) (x:=10) (y:=99) hlo hhi (by decide) sr30 sr527 sr540 (by decide)
private theorem seg571 : (∀ n : ℕ, 571 ≤ n → n ≤ 582 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=571) (b:=582) (k:=62) (x:=18) (y:=97) hlo hhi (by decide) sr62 sr509 sr520 (by decide)
private theorem seg583 : (∀ n : ℕ, 583 ≤ n → n ≤ 598 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=583) (b:=598) (k:=58) (x:=16) (y:=99) hlo hhi (by decide) sr58 sr525 sr540 (by decide)
private theorem seg599 : (∀ n : ℕ, 599 ≤ n → n ≤ 604 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=599) (b:=604) (k:=42) (x:=13) (y:=102) hlo hhi (by decide) sr42 sr557 sr562 (by decide)
private theorem seg605 : (∀ n : ℕ, 605 ≤ n → n ≤ 614 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=605) (b:=614) (k:=28) (x:=9) (y:=106) hlo hhi (by decide) sr28 sr577 sr586 (by decide)
private theorem seg615 : (∀ n : ℕ, 615 ≤ n → n ≤ 620 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=615) (b:=620) (k:=8) (x:=4) (y:=111) hlo hhi (by decide) sr8 sr607 sr612 (by decide)
private theorem seg621 : (∀ n : ℕ, 621 ≤ n → n ≤ 625 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  micro (n:=n) (a:=621) (b:=625) (k:=284) (x:=61) (y:=68) hlo hhi (by decide) sr284 sr337 sr341 (by decide)
private theorem seg626 : (∀ n : ℕ, 626 ≤ n → n ≤ 719 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=626) (b:=719) (q:=127) (A:=65) (B:=127) hlo hhi (by decide) (by decide) (by norm_num) at719 at314 (by decide) (by decide)
private theorem seg720 : (∀ n : ℕ, 720 ≤ n → n ≤ 809 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=720) (b:=809) (q:=139) (A:=72) (B:=139) hlo hhi (by decide) (by decide) (by norm_num) at809 at361 (by decide) (by decide)
private theorem seg810 : (∀ n : ℕ, 810 ≤ n → n ≤ 881 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=810) (b:=881) (q:=151) (A:=79) (B:=151) hlo hhi (by decide) (by decide) (by norm_num) at881 at406 (by decide) (by decide)
private theorem seg882 : (∀ n : ℕ, 882 ≤ n → n ≤ 997 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=882) (b:=997) (q:=167) (A:=85) (B:=167) hlo hhi (by decide) (by decide) (by norm_num) at997 at442 (by decide) (by decide)
private theorem seg998 : (∀ n : ℕ, 998 ≤ n → n ≤ 1091 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=998) (b:=1091) (q:=181) (A:=95) (B:=181) hlo hhi (by decide) (by decide) (by norm_num) at1091 at500 (by decide) (by decide)
private theorem seg1092 : (∀ n : ℕ, 1092 ≤ n → n ≤ 1213 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=1092) (b:=1213) (q:=197) (A:=100) (B:=197) hlo hhi (by decide) (by decide) (by norm_num) at1213 at547 (by decide) (by decide)
private theorem seg1214 : (∀ n : ℕ, 1214 ≤ n → n ≤ 1301 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=1214) (b:=1301) (q:=211) (A:=111) (B:=211) hlo hhi (by decide) (by decide) (by norm_num) at1301 at608 (by decide) (by decide)
private theorem seg1302 : (∀ n : ℕ, 1302 ≤ n → n ≤ 1481 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=1302) (b:=1481) (q:=233) (A:=118) (B:=233) hlo hhi (by decide) (by decide) (by norm_num) at1481 at652 (by decide) (by decide)
private theorem seg1482 : (∀ n : ℕ, 1482 ≤ n → n ≤ 1627 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=1482) (b:=1627) (q:=257) (A:=131) (B:=257) hlo hhi (by decide) (by decide) (by norm_num) at1627 at742 (by decide) (by decide)
private theorem seg1628 : (∀ n : ℕ, 1628 ≤ n → n ≤ 1789 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=1628) (b:=1789) (q:=277) (A:=141) (B:=277) hlo hhi (by decide) (by decide) (by norm_num) at1789 at815 (by decide) (by decide)
private theorem seg1790 : (∀ n : ℕ, 1790 ≤ n → n ≤ 1931 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=1790) (b:=1931) (q:=293) (A:=154) (B:=293) hlo hhi (by decide) (by decide) (by norm_num) at1931 at896 (by decide) (by decide)
private theorem seg1932 : (∀ n : ℕ, 1932 ≤ n → n ≤ 2111 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=1932) (b:=2111) (q:=317) (A:=162) (B:=317) hlo hhi (by decide) (by decide) (by norm_num) at2111 at967 (by decide) (by decide)
private theorem seg2112 : (∀ n : ℕ, 2112 ≤ n → n ≤ 2357 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=2112) (b:=2357) (q:=349) (A:=177) (B:=349) hlo hhi (by decide) (by decide) (by norm_num) at2357 at1057 (by decide) (by decide)
private theorem seg2358 : (∀ n : ℕ, 2358 ≤ n → n ≤ 2657 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=2358) (b:=2657) (q:=383) (A:=193) (B:=383) hlo hhi (by decide) (by decide) (by norm_num) at2657 at1180 (by decide) (by decide)
private theorem seg2658 : (∀ n : ℕ, 2658 ≤ n → n ≤ 3011 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=2658) (b:=3011) (q:=431) (A:=217) (B:=431) hlo hhi (by decide) (by decide) (by norm_num) at3011 at1330 (by decide) (by decide)
private theorem seg3012 : (∀ n : ℕ, 3012 ≤ n → n ≤ 3323 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=3012) (b:=3323) (q:=467) (A:=239) (B:=467) hlo hhi (by decide) (by decide) (by norm_num) at3323 at1507 (by decide) (by decide)
private theorem seg3324 : (∀ n : ℕ, 3324 ≤ n → n ≤ 3643 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=3324) (b:=3643) (q:=509) (A:=260) (B:=509) hlo hhi (by decide) (by decide) (by norm_num) at3643 at1663 (by decide) (by decide)
private theorem seg3644 : (∀ n : ℕ, 3644 ≤ n → n ≤ 4049 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=3644) (b:=4049) (q:=557) (A:=280) (B:=557) hlo hhi (by decide) (by decide) (by norm_num) at4049 at1823 (by decide) (by decide)
private theorem seg4050 : (∀ n : ℕ, 4050 ≤ n → n ≤ 4481 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=4050) (b:=4481) (q:=607) (A:=306) (B:=607) hlo hhi (by decide) (by decide) (by norm_num) at4481 at2026 (by decide) (by decide)
private theorem seg4482 : (∀ n : ℕ, 4482 ≤ n → n ≤ 4951 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=4482) (b:=4951) (q:=661) (A:=333) (B:=661) hlo hhi (by decide) (by decide) (by norm_num) at4951 at2242 (by decide) (by decide)
private theorem seg4952 : (∀ n : ℕ, 4952 ≤ n → n ≤ 5507 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=4952) (b:=5507) (q:=727) (A:=366) (B:=727) hlo hhi (by decide) (by decide) (by norm_num) at5507 at2477 (by decide) (by decide)
private theorem seg5508 : (∀ n : ℕ, 5508 ≤ n → n ≤ 6121 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=5508) (b:=6121) (q:=797) (A:=402) (B:=797) hlo hhi (by decide) (by decide) (by norm_num) at6121 at2755 (by decide) (by decide)
private theorem seg6122 : (∀ n : ℕ, 6122 ≤ n → n ≤ 6701 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=6122) (b:=6701) (q:=863) (A:=438) (B:=863) hlo hhi (by decide) (by decide) (by norm_num) at6701 at3062 (by decide) (by decide)
private theorem seg6702 : (∀ n : ℕ, 6702 ≤ n → n ≤ 7433 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=6702) (b:=7433) (q:=941) (A:=472) (B:=941) hlo hhi (by decide) (by decide) (by norm_num) at7433 at3352 (by decide) (by decide)
private theorem seg7434 : (∀ n : ℕ, 7434 ≤ n → n ≤ 8237 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=7434) (b:=8237) (q:=1033) (A:=518) (B:=1033) hlo hhi (by decide) (by decide) (by norm_num) at8237 at3718 (by decide) (by decide)
private theorem seg8238 : (∀ n : ℕ, 8238 ≤ n → n ≤ 9109 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=8238) (b:=9109) (q:=1129) (A:=566) (B:=1129) hlo hhi (by decide) (by decide) (by norm_num) at9109 at4120 (by decide) (by decide)
private theorem seg9110 : (∀ n : ℕ, 9110 ≤ n → n ≤ 10037 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=9110) (b:=10037) (q:=1231) (A:=617) (B:=1231) hlo hhi (by decide) (by decide) (by norm_num) at10037 at4556 (by decide) (by decide)
private theorem seg10038 : (∀ n : ℕ, 10038 ≤ n → n ≤ 10937 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=10038) (b:=10937) (q:=1327) (A:=672) (B:=1327) hlo hhi (by decide) (by decide) (by norm_num) at10937 at5020 (by decide) (by decide)
private theorem seg10938 : (∀ n : ℕ, 10938 ≤ n → n ≤ 12011 → ∃ k m, OMA.S_oeis_a237496.P n k m) := fun n hlo hhi =>
  rankBlock (n:=n) (a:=10938) (b:=12011) (q:=1439) (A:=721) (B:=1439) hlo hhi (by decide) (by decide) (by norm_num) at12011 at5470 (by decide) (by decide)
private theorem cover6_11 : (∀ n : ℕ, 6 ≤ n → n ≤ 11 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=6) (b:=7) (c:=11) seg6 seg8
private theorem cover12_18 : (∀ n : ℕ, 12 ≤ n → n ≤ 18 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=12) (b:=15) (c:=18) seg12 seg16
private theorem cover19_24 : (∀ n : ℕ, 19 ≤ n → n ≤ 24 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=19) (b:=22) (c:=24) seg19 seg23
private theorem cover25_35 : (∀ n : ℕ, 25 ≤ n → n ≤ 35 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=25) (b:=29) (c:=35) seg25 seg30
private theorem cover36_46 : (∀ n : ℕ, 36 ≤ n → n ≤ 46 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=36) (b:=41) (c:=46) seg36 seg42
private theorem cover47_53 : (∀ n : ℕ, 47 ≤ n → n ≤ 53 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=47) (b:=48) (c:=53) seg47 seg49
private theorem cover54_65 : (∀ n : ℕ, 54 ≤ n → n ≤ 65 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=54) (b:=59) (c:=65) seg54 seg60
private theorem cover66_74 : (∀ n : ℕ, 66 ≤ n → n ≤ 74 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=66) (b:=71) (c:=74) seg66 seg72
private theorem cover75_85 : (∀ n : ℕ, 75 ≤ n → n ≤ 85 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=75) (b:=79) (c:=85) seg75 seg80
private theorem cover86_98 : (∀ n : ℕ, 86 ≤ n → n ≤ 98 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=86) (b:=91) (c:=98) seg86 seg92
private theorem cover99_107 : (∀ n : ℕ, 99 ≤ n → n ≤ 107 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=99) (b:=101) (c:=107) seg99 seg102
private theorem cover108_128 : (∀ n : ℕ, 108 ≤ n → n ≤ 128 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=108) (b:=114) (c:=128) seg108 seg115
private theorem cover129_138 : (∀ n : ℕ, 129 ≤ n → n ≤ 138 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=129) (b:=132) (c:=138) seg129 seg133
private theorem cover139_160 : (∀ n : ℕ, 139 ≤ n → n ≤ 160 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=139) (b:=152) (c:=160) seg139 seg153
private theorem cover161_184 : (∀ n : ℕ, 161 ≤ n → n ≤ 184 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=161) (b:=174) (c:=184) seg161 seg175
private theorem cover185_202 : (∀ n : ℕ, 185 ≤ n → n ≤ 202 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=185) (b:=196) (c:=202) seg185 seg197
private theorem cover203_216 : (∀ n : ℕ, 203 ≤ n → n ≤ 216 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=203) (b:=208) (c:=216) seg203 seg209
private theorem cover217_238 : (∀ n : ℕ, 217 ≤ n → n ≤ 238 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=217) (b:=226) (c:=238) seg217 seg227
private theorem cover239_254 : (∀ n : ℕ, 239 ≤ n → n ≤ 254 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=239) (b:=244) (c:=254) seg239 seg245
private theorem cover255_278 : (∀ n : ℕ, 255 ≤ n → n ≤ 278 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=255) (b:=266) (c:=278) seg255 seg267
private theorem cover279_296 : (∀ n : ℕ, 279 ≤ n → n ≤ 296 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=279) (b:=284) (c:=296) seg279 seg285
private theorem cover297_320 : (∀ n : ℕ, 297 ≤ n → n ≤ 320 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=297) (b:=308) (c:=320) seg297 seg309
private theorem cover321_342 : (∀ n : ℕ, 321 ≤ n → n ≤ 342 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=321) (b:=330) (c:=342) seg321 seg331
private theorem cover343_368 : (∀ n : ℕ, 343 ≤ n → n ≤ 368 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=343) (b:=356) (c:=368) seg343 seg357
private theorem cover369_394 : (∀ n : ℕ, 369 ≤ n → n ≤ 394 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=369) (b:=382) (c:=394) seg369 seg383
private theorem cover395_410 : (∀ n : ℕ, 395 ≤ n → n ≤ 410 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=395) (b:=400) (c:=410) seg395 seg401
private theorem cover411_430 : (∀ n : ℕ, 411 ≤ n → n ≤ 430 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=411) (b:=420) (c:=430) seg411 seg421
private theorem cover431_442 : (∀ n : ℕ, 431 ≤ n → n ≤ 442 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=431) (b:=436) (c:=442) seg431 seg437
private theorem cover443_466 : (∀ n : ℕ, 443 ≤ n → n ≤ 466 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=443) (b:=452) (c:=466) seg443 seg453
private theorem cover467_490 : (∀ n : ℕ, 467 ≤ n → n ≤ 490 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=467) (b:=476) (c:=490) seg467 seg477
private theorem cover491_510 : (∀ n : ℕ, 491 ≤ n → n ≤ 510 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=491) (b:=502) (c:=510) seg491 seg503
private theorem cover511_541 : (∀ n : ℕ, 511 ≤ n → n ≤ 541 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=511) (b:=524) (c:=541) seg511 seg525
private theorem cover542_570 : (∀ n : ℕ, 542 ≤ n → n ≤ 570 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=542) (b:=556) (c:=570) seg542 seg557
private theorem cover571_598 : (∀ n : ℕ, 571 ≤ n → n ≤ 598 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=571) (b:=582) (c:=598) seg571 seg583
private theorem cover599_614 : (∀ n : ℕ, 599 ≤ n → n ≤ 614 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=599) (b:=604) (c:=614) seg599 seg605
private theorem cover615_625 : (∀ n : ℕ, 615 ≤ n → n ≤ 625 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=615) (b:=620) (c:=625) seg615 seg621
private theorem cover626_809 : (∀ n : ℕ, 626 ≤ n → n ≤ 809 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=626) (b:=719) (c:=809) seg626 seg720
private theorem cover810_997 : (∀ n : ℕ, 810 ≤ n → n ≤ 997 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=810) (b:=881) (c:=997) seg810 seg882
private theorem cover998_1213 : (∀ n : ℕ, 998 ≤ n → n ≤ 1213 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=998) (b:=1091) (c:=1213) seg998 seg1092
private theorem cover1214_1481 : (∀ n : ℕ, 1214 ≤ n → n ≤ 1481 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=1214) (b:=1301) (c:=1481) seg1214 seg1302
private theorem cover1482_1789 : (∀ n : ℕ, 1482 ≤ n → n ≤ 1789 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=1482) (b:=1627) (c:=1789) seg1482 seg1628
private theorem cover1790_2111 : (∀ n : ℕ, 1790 ≤ n → n ≤ 2111 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=1790) (b:=1931) (c:=2111) seg1790 seg1932
private theorem cover2112_2657 : (∀ n : ℕ, 2112 ≤ n → n ≤ 2657 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=2112) (b:=2357) (c:=2657) seg2112 seg2358
private theorem cover2658_3323 : (∀ n : ℕ, 2658 ≤ n → n ≤ 3323 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=2658) (b:=3011) (c:=3323) seg2658 seg3012
private theorem cover3324_4049 : (∀ n : ℕ, 3324 ≤ n → n ≤ 4049 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=3324) (b:=3643) (c:=4049) seg3324 seg3644
private theorem cover4050_4951 : (∀ n : ℕ, 4050 ≤ n → n ≤ 4951 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=4050) (b:=4481) (c:=4951) seg4050 seg4482
private theorem cover4952_6121 : (∀ n : ℕ, 4952 ≤ n → n ≤ 6121 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=4952) (b:=5507) (c:=6121) seg4952 seg5508
private theorem cover6122_7433 : (∀ n : ℕ, 6122 ≤ n → n ≤ 7433 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=6122) (b:=6701) (c:=7433) seg6122 seg6702
private theorem cover7434_9109 : (∀ n : ℕ, 7434 ≤ n → n ≤ 9109 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=7434) (b:=8237) (c:=9109) seg7434 seg8238
private theorem cover9110_10937 : (∀ n : ℕ, 9110 ≤ n → n ≤ 10937 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=9110) (b:=10037) (c:=10937) seg9110 seg10038
private theorem cover6_18 : (∀ n : ℕ, 6 ≤ n → n ≤ 18 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=6) (b:=11) (c:=18) cover6_11 cover12_18
private theorem cover19_35 : (∀ n : ℕ, 19 ≤ n → n ≤ 35 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=19) (b:=24) (c:=35) cover19_24 cover25_35
private theorem cover36_53 : (∀ n : ℕ, 36 ≤ n → n ≤ 53 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=36) (b:=46) (c:=53) cover36_46 cover47_53
private theorem cover54_74 : (∀ n : ℕ, 54 ≤ n → n ≤ 74 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=54) (b:=65) (c:=74) cover54_65 cover66_74
private theorem cover75_98 : (∀ n : ℕ, 75 ≤ n → n ≤ 98 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=75) (b:=85) (c:=98) cover75_85 cover86_98
private theorem cover99_128 : (∀ n : ℕ, 99 ≤ n → n ≤ 128 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=99) (b:=107) (c:=128) cover99_107 cover108_128
private theorem cover129_160 : (∀ n : ℕ, 129 ≤ n → n ≤ 160 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=129) (b:=138) (c:=160) cover129_138 cover139_160
private theorem cover161_202 : (∀ n : ℕ, 161 ≤ n → n ≤ 202 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=161) (b:=184) (c:=202) cover161_184 cover185_202
private theorem cover203_238 : (∀ n : ℕ, 203 ≤ n → n ≤ 238 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=203) (b:=216) (c:=238) cover203_216 cover217_238
private theorem cover239_278 : (∀ n : ℕ, 239 ≤ n → n ≤ 278 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=239) (b:=254) (c:=278) cover239_254 cover255_278
private theorem cover279_320 : (∀ n : ℕ, 279 ≤ n → n ≤ 320 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=279) (b:=296) (c:=320) cover279_296 cover297_320
private theorem cover321_368 : (∀ n : ℕ, 321 ≤ n → n ≤ 368 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=321) (b:=342) (c:=368) cover321_342 cover343_368
private theorem cover369_410 : (∀ n : ℕ, 369 ≤ n → n ≤ 410 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=369) (b:=394) (c:=410) cover369_394 cover395_410
private theorem cover411_442 : (∀ n : ℕ, 411 ≤ n → n ≤ 442 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=411) (b:=430) (c:=442) cover411_430 cover431_442
private theorem cover443_490 : (∀ n : ℕ, 443 ≤ n → n ≤ 490 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=443) (b:=466) (c:=490) cover443_466 cover467_490
private theorem cover491_541 : (∀ n : ℕ, 491 ≤ n → n ≤ 541 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=491) (b:=510) (c:=541) cover491_510 cover511_541
private theorem cover542_598 : (∀ n : ℕ, 542 ≤ n → n ≤ 598 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=542) (b:=570) (c:=598) cover542_570 cover571_598
private theorem cover599_625 : (∀ n : ℕ, 599 ≤ n → n ≤ 625 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=599) (b:=614) (c:=625) cover599_614 cover615_625
private theorem cover626_997 : (∀ n : ℕ, 626 ≤ n → n ≤ 997 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=626) (b:=809) (c:=997) cover626_809 cover810_997
private theorem cover998_1481 : (∀ n : ℕ, 998 ≤ n → n ≤ 1481 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=998) (b:=1213) (c:=1481) cover998_1213 cover1214_1481
private theorem cover1482_2111 : (∀ n : ℕ, 1482 ≤ n → n ≤ 2111 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=1482) (b:=1789) (c:=2111) cover1482_1789 cover1790_2111
private theorem cover2112_3323 : (∀ n : ℕ, 2112 ≤ n → n ≤ 3323 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=2112) (b:=2657) (c:=3323) cover2112_2657 cover2658_3323
private theorem cover3324_4951 : (∀ n : ℕ, 3324 ≤ n → n ≤ 4951 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=3324) (b:=4049) (c:=4951) cover3324_4049 cover4050_4951
private theorem cover4952_7433 : (∀ n : ℕ, 4952 ≤ n → n ≤ 7433 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=4952) (b:=6121) (c:=7433) cover4952_6121 cover6122_7433
private theorem cover7434_10937 : (∀ n : ℕ, 7434 ≤ n → n ≤ 10937 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=7434) (b:=9109) (c:=10937) cover7434_9109 cover9110_10937
private theorem cover6_35 : (∀ n : ℕ, 6 ≤ n → n ≤ 35 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=6) (b:=18) (c:=35) cover6_18 cover19_35
private theorem cover36_74 : (∀ n : ℕ, 36 ≤ n → n ≤ 74 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=36) (b:=53) (c:=74) cover36_53 cover54_74
private theorem cover75_128 : (∀ n : ℕ, 75 ≤ n → n ≤ 128 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=75) (b:=98) (c:=128) cover75_98 cover99_128
private theorem cover129_202 : (∀ n : ℕ, 129 ≤ n → n ≤ 202 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=129) (b:=160) (c:=202) cover129_160 cover161_202
private theorem cover203_278 : (∀ n : ℕ, 203 ≤ n → n ≤ 278 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=203) (b:=238) (c:=278) cover203_238 cover239_278
private theorem cover279_368 : (∀ n : ℕ, 279 ≤ n → n ≤ 368 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=279) (b:=320) (c:=368) cover279_320 cover321_368
private theorem cover369_442 : (∀ n : ℕ, 369 ≤ n → n ≤ 442 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=369) (b:=410) (c:=442) cover369_410 cover411_442
private theorem cover443_541 : (∀ n : ℕ, 443 ≤ n → n ≤ 541 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=443) (b:=490) (c:=541) cover443_490 cover491_541
private theorem cover542_625 : (∀ n : ℕ, 542 ≤ n → n ≤ 625 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=542) (b:=598) (c:=625) cover542_598 cover599_625
private theorem cover626_1481 : (∀ n : ℕ, 626 ≤ n → n ≤ 1481 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=626) (b:=997) (c:=1481) cover626_997 cover998_1481
private theorem cover1482_3323 : (∀ n : ℕ, 1482 ≤ n → n ≤ 3323 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=1482) (b:=2111) (c:=3323) cover1482_2111 cover2112_3323
private theorem cover3324_7433 : (∀ n : ℕ, 3324 ≤ n → n ≤ 7433 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=3324) (b:=4951) (c:=7433) cover3324_4951 cover4952_7433
private theorem cover7434_12011 : (∀ n : ℕ, 7434 ≤ n → n ≤ 12011 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=7434) (b:=10937) (c:=12011) cover7434_10937 seg10938
private theorem cover6_74 : (∀ n : ℕ, 6 ≤ n → n ≤ 74 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=6) (b:=35) (c:=74) cover6_35 cover36_74
private theorem cover75_202 : (∀ n : ℕ, 75 ≤ n → n ≤ 202 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=75) (b:=128) (c:=202) cover75_128 cover129_202
private theorem cover203_368 : (∀ n : ℕ, 203 ≤ n → n ≤ 368 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=203) (b:=278) (c:=368) cover203_278 cover279_368
private theorem cover369_541 : (∀ n : ℕ, 369 ≤ n → n ≤ 541 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=369) (b:=442) (c:=541) cover369_442 cover443_541
private theorem cover542_1481 : (∀ n : ℕ, 542 ≤ n → n ≤ 1481 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=542) (b:=625) (c:=1481) cover542_625 cover626_1481
private theorem cover1482_7433 : (∀ n : ℕ, 1482 ≤ n → n ≤ 7433 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=1482) (b:=3323) (c:=7433) cover1482_3323 cover3324_7433
private theorem cover6_202 : (∀ n : ℕ, 6 ≤ n → n ≤ 202 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=6) (b:=74) (c:=202) cover6_74 cover75_202
private theorem cover203_541 : (∀ n : ℕ, 203 ≤ n → n ≤ 541 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=203) (b:=368) (c:=541) cover203_368 cover369_541
private theorem cover542_7433 : (∀ n : ℕ, 542 ≤ n → n ≤ 7433 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=542) (b:=1481) (c:=7433) cover542_1481 cover1482_7433
private theorem cover6_541 : (∀ n : ℕ, 6 ≤ n → n ≤ 541 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=6) (b:=202) (c:=541) cover6_202 cover203_541
private theorem cover542_12011 : (∀ n : ℕ, 542 ≤ n → n ≤ 12011 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=542) (b:=7433) (c:=12011) cover542_7433 cover7434_12011
private theorem cover6_12011 : (∀ n : ℕ, 6 ≤ n → n ≤ 12011 → ∃ k m, OMA.S_oeis_a237496.P n k m) := join (a:=6) (b:=541) (c:=12011) cover6_541 cover542_12011
private theorem finite_target (n : ℕ) (hlo : 5 < n) (hhi : n < 12012) :
    ∃ k m : ℕ, k + m = n ∧ 0 < k ∧ k ≤ m ∧ (k.primeCounting + m.primeCounting - 2).Prime :=
  cover6_12011 n (by omega) (by omega)

private theorem pos_of_witness {n : ℕ}
    (h : ∃ k m : ℕ, k + m = n ∧ 0 < k ∧ k ≤ m ∧ (k.primeCounting + m.primeCounting - 2).Prime) :
    0 < OMA.S_oeis_a237496.a n := by
  obtain ⟨k,m,hs,hk,hm,hp⟩ := h
  unfold OMA.S_oeis_a237496.a
  apply (Set.ncard_pos ?_).mpr
  · exact ⟨(k,m),hs,hk,hm,hp⟩
  · apply ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset
    rintro ⟨a,b⟩ h
    change OMA.S_oeis_a237496.P n a b at h
    have h' := h.1
    exact ⟨by change a ≤ n; omega, by change b ≤ n; omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237496.main := by
  intro lower upper n hn
  apply pos_of_witness
  by_cases hs : n < 12012
  · exact finite_target n hn hs
  · obtain ⟨q,hq,hl,hh⟩ := analytic_window lower upper (n/2) (by omega)
    exact split_of_window (by omega : 2 ≤ n) hq hl hh

end
end OMA.R_oeis_a237496_R1
