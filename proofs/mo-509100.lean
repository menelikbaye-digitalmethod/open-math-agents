import OMAStatements.S_mo_509100

open OMA.S_mo_509100 Filter Finset
open scoped Topology

namespace RatioConstruction

private def start : ℕ → ℕ
  | 0 => 0
  | k + 1 => start k + 2 * (k + 1)^2

private theorem start_mono : StrictMono start := strictMono_nat_of_lt_succ fun k => by
  simp only [start]
  exact Nat.lt_add_of_pos_right (by positivity)

private theorem start_formula (k : ℕ) :
    3 * start k = k * (k + 1) * (2 * k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [start, Nat.mul_add]
    nlinarith

private noncomputable def level (n : ℕ) : ℕ :=
  Nat.find (show ∃ k, n < start (k + 1) from
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (start_mono.id_le _)⟩)

private theorem at_level (k n : ℕ) (lo : start k ≤ n) (hi : n < start (k + 1)) :
    level n = k := by
  unfold level
  apply le_antisymm (Nat.find_min' (p := fun j => n < start (j+1)) _ hi)
  by_contra! h
  have hprev := Nat.find_spec (show ∃ j, n < start (j + 1) from
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (start_mono.id_le _)⟩)
  exact (not_lt_of_ge lo) (lt_of_lt_of_le hprev (start_mono.monotone h))

private theorem level_bounds (n : ℕ) : start (level n) ≤ n ∧ n < start (level n + 1) := by
  have hi : n < start (level n + 1) := Nat.find_spec (p := fun j => n < start (j+1)) _
  refine ⟨?_, hi⟩
  cases he : level n with
  | zero => simp [start]
  | succ k =>
    by_contra! hf
    have hk : level n ≤ k := Nat.find_min' (p := fun j => n < start (j+1)) _ hf
    omega

private noncomputable def mid (m j : ℕ) : ℝ := ((j : ℝ) + 1 / 2) / m

private noncomputable def ratio (n : ℕ) : ℝ :=
  let k := level n
  let i := n - start k
  let t := mid (k+1) (Nat.sqrt (i / 2))
  if i % 2 = 0 then 1+t else 1-t

private theorem mid_mem {m j : ℕ} (hj : j < m) : 0 < mid m j ∧ mid m j < 1 := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hh : (j : ℝ) + 1 ≤ m := by exact_mod_cast (show j+1 ≤ m by omega)
  unfold mid
  constructor
  · positivity
  · apply (div_lt_iff₀ hm).mpr
    linarith

private theorem ratio_cell {k j i : ℕ} (hj : j < k+1)
    (lo : 2*j^2 ≤ i) (hi : i < 2*(j+1)^2) :
    ratio (start k + i) =
      if i % 2 = 0 then 1 + mid (k+1) j else 1 - mid (k+1) j := by
  have hj' : (j+1)^2 ≤ (k+1)^2 := Nat.pow_le_pow_left (by omega) 2
  have lev := at_level k (start k + i) (by omega) (by simp only [start]; omega)
  have sq : Nat.sqrt (i/2) = j := by
    exact (Nat.eq_sqrt'.mpr ⟨by omega, by omega⟩).symm
  simp [ratio, lev, sq]

private theorem ratio_mem (n : ℕ) : 0 < ratio n ∧ ratio n < 2 := by
  let k := level n
  let i := n - start k
  have hb := level_bounds n
  have hi : i < 2*(k+1)^2 := by
    dsimp [i,k]
    simp only [start] at hb
    omega
  have hj : Nat.sqrt (i/2) < k+1 := by
    apply Nat.sqrt_lt'.mpr
    omega
  have ht := mid_mem hj
  dsimp only [ratio]
  split <;> constructor <;> dsimp [k,i] at ht <;> linarith

private noncomputable def hit (a y : ℝ) : ℝ := if y < a then 1 else 0

private theorem hit_bounds (a y : ℝ) : 0 ≤ hit a y ∧ hit a y ≤ 1 := by
  unfold hit
  split <;> norm_num

private theorem sum_pairs (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (2*n), f i = ∑ j ∈ range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ (f := fun j => f (2*j) + f (2*j+1)), ih]
    ring

private noncomputable def obs (b : Bool) (n : ℕ) : ℝ :=
  Int.fract (if b then ratio n * ratio (n+1) else ratio n)

private noncomputable def pairTarget (b : Bool) (a t : ℝ) : ℝ :=
  if b then 2 * hit a (1-t^2) else hit a t + hit a (1-t)

private theorem pair_error (b : Bool) (a : ℝ) {k j q : ℕ}
    (hj : j < k+1) (hq : q < 2*j+1) :
    let n := start k + 2*j^2 + 2*q
    let t := mid (k+1) j
    |hit a (obs b n) + hit a (obs b (n+1)) - pairTarget b a t| ≤
      if q = 2*j then 1 else 0 := by
  dsimp only
  let n := start k + 2*j^2 + 2*q
  let t := mid (k+1) j
  change |hit a (obs b n) + hit a (obs b (n+1)) - pairTarget b a t| ≤ _
  have ht : 0 < t ∧ t < 1 := mid_mem hj
  have r0 : ratio n = 1+t := by
    change ratio (start k + 2*j^2 + 2*q) = _
    rw [Nat.add_assoc, ratio_cell hj (by omega) (by nlinarith)]
    rw [if_pos (by omega)]
  have r1 : ratio (n+1) = 1-t := by
    change ratio (start k + 2*j^2 + 2*q + 1) = _
    rw [show start k + 2*j^2 + 2*q + 1 = start k + (2*j^2 + 2*q+1) by omega,
      ratio_cell hj (by omega) (by nlinarith), if_neg (by omega)]
  have r2 (hne : q ≠ 2*j) : ratio (n+1+1) = 1+t := by
    change ratio (start k + 2*j^2 + 2*q + 1 + 1) = _
    rw [show start k + 2*j^2 + 2*q + 1 + 1 = start k + (2*j^2 + 2*q+2) by omega,
      ratio_cell hj (by omega) (by nlinarith [show q < 2*j by omega]), if_pos (by omega)]
  have fp : Int.fract (1 - t^2) = 1-t^2 :=
    Int.fract_eq_self.2 ⟨by nlinarith [mul_self_lt_mul_self ht.1.le ht.2],
      by nlinarith [sq_pos_of_pos ht.1]⟩
  cases b with
  | false =>
    simp only [obs, Bool.false_eq_true, if_false, pairTarget, r0, r1,
      Int.fract_one_add, Int.fract_eq_self.2 ⟨ht.1.le, ht.2⟩,
      Int.fract_eq_self.2 (show 0 ≤ 1-t ∧ 1-t < 1 by constructor <;> linarith [ht.1, ht.2]),
      sub_self, abs_zero]
    split <;> norm_num
  | true =>
    simp only [obs, if_true, pairTarget, r0, r1,
      show (1+t)*(1-t) = 1-t^2 by ring, fp]
    by_cases hq' : q = 2*j
    · rw [if_pos hq']
      apply abs_le.mpr
      constructor <;> linarith [hit_bounds a (1-t^2),
        hit_bounds a (Int.fract ((1-t) * ratio (n+1+1)))]
    · rw [if_neg hq', r2 hq', show (1-t)*(1+t) = 1-t^2 by ring, fp]
      rw [show ∀ z : ℝ, z+z-2*z=0 by intro z; ring, abs_zero]

private noncomputable def tally (b : Bool) (a : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ range N, hit a (obs b i)

private theorem cell_error (b : Bool) (a : ℝ) {k j : ℕ} (hj : j < k+1) :
    |tally b a (start k+2*(j+1)^2) - tally b a (start k+2*j^2) -
      (2*(j:ℝ)+1)*pairTarget b a (mid (k+1) j)| ≤ 1 := by
  let d := start k+2*j^2
  let w := 2*j+1
  let z := pairTarget b a (mid (k+1) j)
  let f (q : ℕ) := hit a (obs b (d+2*q)) + hit a (obs b (d+2*q+1))
  have err (q : ℕ) (hq : q ∈ range w) :
      |f q - z| ≤ if q = 2*j then 1 else 0 :=
    pair_error b a hj (mem_range.mp hq)
  have hsum := (abs_sum_le_sum_abs (fun q => f q - z) (range w)).trans (sum_le_sum err)
  have ones : (∑ q ∈ range w, if q = 2*j then (1:ℝ) else 0) = 1 := by simp [w]
  rw [ones, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hsum
  have eqn : start k+2*(j+1)^2 = d+2*w := by dsimp [d,w]; ring
  rw [eqn]
  change |(∑ i ∈ range (d+2*w), hit a (obs b i)) - (∑ i ∈ range d, hit a (obs b i)) - (2*(j:ℝ)+1)*z| ≤ 1
  rw [sum_range_add]
  rw [show (∑ i ∈ range (2*w), hit a (obs b (d+i))) = ∑ q ∈ range w, f q by
    simpa [f, Nat.add_assoc] using sum_pairs (fun i => hit a (obs b (d+i))) w]
  change |(∑ i ∈ range d, hit a (obs b i)) + _ - (∑ i ∈ range d, hit a (obs b i)) -
    (2*(j:ℝ)+1)*z| ≤ 1
  simpa [w] using hsum

private theorem stage_error (b : Bool) (a : ℝ) (k j : ℕ) (hj : j ≤ k+1) :
    |tally b a (start k+2*j^2) - tally b a (start k) -
      ∑ l ∈ range j, (2*(l:ℝ)+1)*pairTarget b a (mid (k+1) l)| ≤ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e := cell_error b a (k := k) (j := j) (by omega)
    have i := ih (by omega)
    rw [sum_range_succ]
    push_cast
    obtain ⟨el, eh⟩ := abs_le.mp e
    obtain ⟨il, ih'⟩ := abs_le.mp i
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem cut_sum (f : ℕ → ℝ) {m l : ℕ} (hl : l ≤ m) :
    (∑ j ∈ range m, if j < l then f j else 0) = ∑ j ∈ range l, f j := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_range]
  omega

private theorem odd_sum (m : ℕ) :
    (∑ j ∈ range m, (2*(j:ℝ)+1)) = (m:ℝ)^2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem mid_reflect {m j : ℕ} (hj : j < m) :
    mid m (m-1-j) = 1-mid m j := by
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hidx : ((m-1-j:ℕ):ℝ) = (m:ℝ)-1-j := by
    rw [Nat.cast_sub (by omega : j ≤ m-1), Nat.cast_sub (by omega : 1 ≤ m)]
    norm_num
  unfold mid
  rw [hidx]
  field_simp
  ring

private theorem first_grid (m : ℕ) (hm : 0 < m) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    |(∑ j ∈ range m, (2*(j:ℝ)+1) * pairTarget false a (mid m j)) -
      2*(m:ℝ)^2*a| ≤ 2*(m:ℝ) := by
  let l := ⌈(m:ℝ)*a - 1/2⌉₊
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hl : l ≤ m := Nat.ceil_le.mpr (by nlinarith [mul_le_mul_of_nonneg_left ha' hm'.le])
  have test (j : ℕ) : mid m j < a ↔ j < l := by
    change ((j:ℝ)+1/2)/(m:ℝ) < a ↔ j < ⌈(m:ℝ)*a-1/2⌉₊
    rw [div_lt_iff₀ hm', Nat.lt_ceil]; constructor <;> intro h <;> linarith
  have dist : |(l:ℝ) - (m:ℝ)*a| ≤ 1 := by
    have hlow := Nat.le_ceil ((m:ℝ)*a-1/2)
    change (m:ℝ)*a-1/2 ≤ (l:ℝ) at hlow
    by_cases hpos : 0 ≤ (m:ℝ)*a-1/2
    · have hup := Nat.ceil_lt_add_one hpos
      change (l:ℝ) < _ at hup
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hz : l = 0 := Nat.ceil_eq_zero.mpr (le_of_not_ge hpos)
      rw [hz, Nat.cast_zero]
      exact abs_le.mpr ⟨by linarith, by nlinarith [mul_nonneg hm'.le ha]⟩
  let g (j : ℕ) := (2*(j:ℝ)+1) * hit a (1-mid m j)
  have total : (∑ j ∈ range m, (2*(j:ℝ)+1)*pairTarget false a (mid m j)) = 2*(m:ℝ)*l := by
    simp only [pairTarget, Bool.false_eq_true, if_false, mul_add, sum_add_distrib]
    change _ + (∑ j ∈ range m, g j) = _
    rw [← sum_range_reflect g m, ← sum_add_distrib]
    calc
      _ = ∑ j ∈ range m, if j < l then 2*(m:ℝ) else 0 := by
        apply sum_congr rfl
        intro j h
        have h' := mem_range.mp h
        dsimp [g]
        rw [mid_reflect h', show 1-(1-mid m j) = mid m j by ring]
        rw [Nat.cast_sub (by omega : j ≤ m-1), Nat.cast_sub (by omega : 1 ≤ m)]
        simp only [hit, test, Nat.cast_one]
        split <;> ring
      _ = _ := by rw [cut_sum _ hl]; simp; ring
  rw [total, show 2*(m:ℝ)*l-2*m^2*a = (2*m)*((l:ℝ)-m*a) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2*(m:ℝ))]
  nlinarith [mul_le_mul_of_nonneg_left dist hm'.le]

private theorem second_grid (m : ℕ) (hm : 0 < m) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    |(∑ j ∈ range m, (2*(j:ℝ)+1) * pairTarget true a (mid m j)) -
      2*(m:ℝ)^2*a| ≤ 2*(m:ℝ) := by
  let r := Real.sqrt (1-a)
  let u := (m:ℝ)*r
  let l := ⌊u+1/2⌋₊
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = 1-a := Real.sq_sqrt (by linarith)
  have hr1 : r ≤ 1 := by nlinarith
  have hu : 0 ≤ u := mul_nonneg hm'.le hr
  have hu1 : u ≤ m := by dsimp [u]; nlinarith [mul_le_mul_of_nonneg_left hr1 hm'.le]
  have hfl : (l:ℝ) ≤ u+1/2 := Nat.floor_le (by linarith)
  have hfr : u+1/2 < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have hl : l ≤ m := by
    by_contra! h
    have : (m:ℝ)+1 ≤ l := by exact_mod_cast h
    linarith
  have test (j : ℕ) (hj : j < m) : 1-(mid m j)^2 < a ↔ ¬ j < l := by
    have ht := mid_mem hj
    have midle : mid m j ≤ r ↔ j < l := by
      change ((j:ℝ)+1/2)/(m:ℝ) ≤ r ↔ j+1 ≤ ⌊u+1/2⌋₊
      rw [div_le_iff₀ hm', Nat.le_floor_iff (by linarith)]
      dsimp [u]
      push_cast
      constructor <;> intro hh <;> linarith
    rw [← midle, not_le]
    constructor <;> intro hh
    · by_contra! hn
      nlinarith [mul_self_le_mul_self ht.1.le hn]
    · nlinarith [mul_self_lt_mul_self hr hh]
  have total : (∑ j ∈ range m, (2*(j:ℝ)+1)*pairTarget true a (mid m j)) =
      2*((m:ℝ)^2-(l:ℝ)^2) := by
    calc
      _ = 2 * (∑ j ∈ range m, ((2*(j:ℝ)+1) - (if j < l then 2*(j:ℝ)+1 else 0))) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        simp only [pairTarget, if_true, hit, test j (mem_range.mp hj)]
        by_cases hh : j < l <;> simp [hh] <;> ring
      _ = _ := by rw [sum_sub_distrib, cut_sum _ hl, odd_sum, odd_sum]
  have hd : |(l:ℝ)-u| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hs : |(l:ℝ)+u| ≤ 2*(m:ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    have : (l:ℝ) ≤ m := by exact_mod_cast hl
    linarith
  have hprod := mul_le_mul hd hs (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)
  rw [← abs_mul] at hprod
  rw [total]
  have eqn : 2*((m:ℝ)^2-(l:ℝ)^2)-2*m^2*a = -(2*((l-u)*(l+u))) := by
    dsimp [u]
    nlinarith [congrArg (fun x : ℝ => (m:ℝ)^2*x) hr2]
  rw [eqn, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith

private theorem full_error (b : Bool) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (k : ℕ) :
    |tally b a (start (k+1)) - tally b a (start k) - (2*((k:ℝ)+1)^2)*a| ≤
      3*((k:ℝ)+1) := by
  have h1 := stage_error b a k (k+1) le_rfl
  have h2 : |(∑ j ∈ range (k+1), (2*(j:ℝ)+1)*pairTarget b a (mid (k+1) j)) -
      2*((k+1:ℕ):ℝ)^2*a| ≤ 2*((k+1:ℕ):ℝ) := by
    cases b
    · exact first_grid _ (by omega) a ha ha'
    · exact second_grid _ (by omega) a ha ha'
  push_cast at h1 h2
  change |tally b a (start k+2*(k+1)^2) - _ - _| ≤ _
  apply abs_le.mpr
  obtain ⟨hl1, hh1⟩ := abs_le.mp h1
  obtain ⟨hl2, hh2⟩ := abs_le.mp h2
  constructor <;> linarith

private theorem start_error (b : Bool) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (k : ℕ) :
    |tally b a (start k) - (start k:ℝ)*a| ≤ 3*(k:ℝ)^2 := by
  induction k with
  | zero => simp [start, tally]
  | succ k ih =>
    have e := full_error b a ha ha' k
    have he : (start (k+1):ℝ) = (start k:ℝ)+2*((k:ℝ)+1)^2 := by
      simp only [start]; push_cast; ring
    rw [he]
    push_cast
    apply abs_le.mpr
    obtain ⟨hl, hh⟩ := abs_le.mp e
    obtain ⟨il, ihh⟩ := abs_le.mp ih
    constructor <;> nlinarith

private theorem partial_error (b : Bool) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (N d : ℕ) :
    |tally b a (N+d)-tally b a N - (d:ℝ)*a| ≤ d := by
  unfold tally
  rw [sum_range_add]
  have hh : (∑ j ∈ range d, hit a (obs b (N+j))) ≤ d := calc
    _ ≤ ∑ _j ∈ range d, (1:ℝ) := sum_le_sum fun _ _ => (hit_bounds _ _).2
    _ = _ := by simp
  have hl : 0 ≤ ∑ j ∈ range d, hit a (obs b (N+j)) :=
    sum_nonneg fun _ _ => (hit_bounds _ _).1
  apply abs_le.mpr
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg d),
    mul_nonneg (Nat.cast_nonneg d) ha]

private theorem limiting (b : Bool) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Tendsto (fun N : ℕ => tally b a N / N) atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (31/ε)
  refine ⟨start (K+1), ?_⟩
  intro n hn
  let k := level n
  obtain ⟨lo, hi⟩ := level_bounds n
  change start k ≤ n at lo
  change n < start (k+1) at hi
  have hKk : K+1 ≤ k := by
    by_contra! h
    have := start_mono.monotone (show k+1 ≤ K+1 by omega)
    omega
  have hkp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hnp : 0 < (n:ℝ) := by
    exact_mod_cast (show 0 < n from lt_of_lt_of_le (show 0 < k by omega) ((start_mono.id_le k).trans lo))
  let d := n - start k
  have hnd : start k + d = n := Nat.add_sub_of_le lo
  have hspan : d < 2*(k+1)^2 := by dsimp [d]; simp only [start] at hi; omega
  have ec := start_error b a ha ha' k
  have ep := partial_error b a ha ha' (start k) d
  rw [hnd] at ep
  have hd : (d:ℝ) < 2*((k:ℝ)+1)^2 := by exact_mod_cast hspan
  have hdn : (start k:ℝ)+(d:ℝ) = n := by exact_mod_cast hnd
  have bound : |tally b a n - (n:ℝ)*a| ≤ 5*((k:ℝ)+1)^2 := by
    obtain ⟨l1, h1⟩ := abs_le.mp ec
    obtain ⟨l2, h2⟩ := abs_le.mp ep
    rw [← hdn]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have h31 : 31 < ε*(k:ℝ) := by
    have : 31 < (K:ℝ)*ε := (div_lt_iff₀ hε).mp hK
    have hh : (K:ℝ) ≤ k := by exact_mod_cast (show K ≤ k by omega)
    nlinarith [mul_le_mul_of_nonneg_left hh hε.le]
  have form : 3*(start k:ℝ) = (k:ℝ)*((k:ℝ)+1)*(2*(k:ℝ)+1) := by
    exact_mod_cast start_formula k
  have hbig : 2*(k:ℝ)^3 ≤ 3*(n:ℝ) := by
    have : (start k:ℝ) ≤ n := by exact_mod_cast lo
    nlinarith [sq_nonneg (k:ℝ)]
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have upper : 5*((k:ℝ)+1)^2 ≤ 20*(k:ℝ)^2 := by
    nlinarith [sq_nonneg ((k:ℝ)-1), mul_nonneg (show 0 ≤ (k:ℝ)-1 by linarith) hkp.le]
  have final : 20*(k:ℝ)^2 < ε*(n:ℝ) := by
    nlinarith [mul_lt_mul_of_pos_right h31 (sq_pos_of_pos hkp),
      mul_le_mul_of_nonneg_left hbig hε.le]
  rw [Real.dist_eq, div_sub' hnp.ne', abs_div, abs_of_pos hnp, div_lt_iff₀ hnp]
  simpa [mul_comm] using (bound.trans upper).trans_lt final

private noncomputable def x : ℕ → ℝ
  | 0 => 1
  | n+1 => x n * ratio n

private theorem xpos (n : ℕ) : 0 < x n := by
  induction n with
  | zero => norm_num [x]
  | succ n ih => exact mul_pos ih (ratio_mem n).1

private theorem one_ratio (n : ℕ) : x (n+1) / x n = ratio n := by
  rw [x, mul_div_cancel_left₀ _ (xpos n).ne']

private theorem two_ratio (n : ℕ) : x (n+2) / x n = ratio n * ratio (n+1) := by
  rw [x, x, mul_assoc, mul_div_cancel_left₀ _ (xpos n).ne']

end RatioConstruction

open RatioConstruction

theorem OMA.solution : type_of% @OMA.S_mo_509100.main := by
  refine ⟨x, fun n => (xpos n).ne', ⟨2, fun n => ?_⟩, ?_, ?_⟩
  · rw [one_ratio, abs_of_pos (ratio_mem n).1]
    exact (ratio_mem n).2.le
  · simp only [one_ratio]
    intro a ha ha'
    exact limiting false a ha ha'
  · simp only [two_ratio]
    intro a ha ha'
    exact limiting true a ha ha' 
