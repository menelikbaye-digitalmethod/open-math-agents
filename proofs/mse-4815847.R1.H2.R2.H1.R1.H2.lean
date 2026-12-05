import OMAReductions.R_mse_4815847_R1_H2_R2_H1_R1

namespace M6WeightedAbs
set_option maxHeartbeats 200000 in
set_option maxRecDepth 20000 in
def three_term (x y z E : ℚ) (hx : |x| ≤ E) (hy : |y| ≤ E) (hz : |z| ≤ E) :
    |4*x+4*y+2*z| ≤ 10*E := by
  calc
    _ ≤ |4*x+4*y|+|2*z| := abs_add_le _ _
    _ ≤ (|4*x|+|4*y|)+|2*z| := by
      have hh := abs_add_le ((4:ℚ)*x) ((4:ℚ)*y)
      linarith only [hh]
    _ = 4*|x|+4*|y|+2*|z| := by
      rw [abs_mul,abs_mul,abs_mul]
      norm_num
    _ ≤ 4*E+4*E+2*E := by linarith only [hx,hy,hz]
    _ = _ := by ring
end M6WeightedAbs


open Finset


namespace M6Pascal


def binomPrefix (n t : ℕ) : ℕ := ∑ k ∈ range t, n.choose k


def row (n : ℕ) : ℕ := ∑ k ∈ Ioo 0 n, n.choose k


def triangle (n : ℕ) : ℕ := ∑ r ∈ range (n+1), row r


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def binomPrefix_pascal (n t : ℕ) :
    binomPrefix (n+1) (t+1) = binomPrefix n (t+1) + binomPrefix n t := by
  simp only [binomPrefix, sum_range_succ', Nat.choose_succ_succ, Nat.choose_zero_right,
    sum_add_distrib, Nat.succ_eq_add_one]
  omega


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def row_total (n : ℕ) (hn : 1 ≤ n) : row n + 2 = 2^n := by
  have h0 : (0 : ℕ) ∉ insert n (Ioo 0 n) := by simp; omega
  have hn' : n ∉ Ioo 0 n := by simp
  have hs : range (n+1) = insert 0 (insert n (Ioo 0 n)) := by
    ext k
    simp only [mem_range, mem_insert, mem_Ioo]
    omega
  rw [← Nat.sum_range_choose n, hs, sum_insert h0, sum_insert hn']
  simp only [Nat.choose_zero_right, Nat.choose_self]
  dsimp [row]
  omega


def positions (N : ℕ) : Finset (ℕ × ℕ) :=
  ((range (N+1)) ×ˢ (range (N+1))).filter (fun p => 1 ≤ p.2 ∧ p.2+1 ≤ p.1)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def sum_positions {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℕ × ℕ → A) :
    ∑ p ∈ positions N, f p = ∑ r ∈ range (N+1), ∑ k ∈ Ioo 0 r, f (r,k) := by
  unfold positions
  rw [sum_filter, sum_product]
  apply sum_congr rfl
  intro r hr
  have hh : Ioo 0 r = (range (N+1)).filter (fun k => 1 ≤ k ∧ k+1 ≤ r) := by
    ext k
    simp only [mem_Ioo, mem_filter, mem_range] at *
    omega
  rw [hh, sum_filter]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def cut_rows (N : ℕ) (a b d : ℤ) :
    ∑ p ∈ (positions N).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2 =
    ∑ r ∈ range (N+1), ∑ k ∈ (Ioo 0 r).filter (fun k : ℕ => a*(r:ℤ)+b*(k:ℤ) ≤ d), r.choose k := by
  rw [sum_filter, sum_positions]
  simp only [sum_filter]




def lower (N : ℕ) (a b d : ℤ) : ℕ :=
  ∑ p ∈ (positions N).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2


def upper (N : ℕ) (a b d : ℤ) : ℕ :=
  ∑ p ∈ (positions N).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def lower_upper (N : ℕ) (a b d : ℤ) :
    lower N a b d + upper N a b d = ∑ p ∈ positions N, p.1.choose p.2 := by
  simp only [lower, upper, sum_filter]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  by_cases h : a*(p.1:ℤ)+b*p.2 ≤ d
  · simp only [if_pos h, if_neg (not_lt.mpr h), add_zero]
  · simp only [if_neg h, if_pos (lt_of_not_ge h), zero_add]


def height (a b d : ℤ) (r : ℕ) : ℕ :=
  min (r-1) ((d-a*r)/b).toNat


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def height_le (a b d : ℤ) (r : ℕ) : height a b d r ≤ r-1 :=
  Nat.min_le_left _ _


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def height_score (r k : ℕ) (hk0 : 0 < k) (hkr : k < r)
    (a b d : ℤ) (hb : 0 < b) :
    a*(r:ℤ)+b*k ≤ d ↔ k ≤ height a b d r := by
  unfold height
  rw [le_min_iff]
  constructor
  · intro h
    refine ⟨by omega, ?_⟩
    have hdiv : (k:ℤ) ≤ (d-a*r)/b :=
      (Int.le_ediv_iff_mul_le hb).mpr (by nlinarith only [h])
    omega
  · rintro ⟨_,hk⟩
    have hdiv : (k:ℤ) ≤ (d-a*r)/b := by omega
    have hm := (Int.le_ediv_iff_mul_le hb).mp hdiv
    nlinarith only [hm]


def rowHead (r t : ℕ) : ℕ := ∑ k ∈ Icc 1 t, r.choose k


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def rowHead_prefix (r t : ℕ) : rowHead r t + 1 = binomPrefix r (t+1) := by
  have h0 : (0:ℕ) ∉ Icc 1 t := by simp
  have hs : range (t+1) = insert 0 (Icc 1 t) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [binomPrefix, hs, sum_insert h0]
  simp only [Nat.choose_zero_right]
  dsimp [rowHead]
  omega


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def rowHead_zero (r : ℕ) : rowHead r 0 = 0 := by simp [rowHead]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def cut_row_height (r : ℕ) (a b d : ℤ) (hb : 0 < b) :
    (∑ k ∈ (Ioo 0 r).filter (fun k : ℕ => a*(r:ℤ)+b*(k:ℤ) ≤ d), r.choose k) =
      rowHead r (height a b d r) := by
  have hs : (Ioo 0 r).filter (fun k : ℕ => a*(r:ℤ)+b*(k:ℤ) ≤ d) =
      Icc 1 (height a b d r) := by
    ext k
    constructor
    · intro h
      obtain ⟨hk,hc⟩ := mem_filter.mp h
      obtain ⟨hk0,hkr⟩ := mem_Ioo.mp hk
      exact mem_Icc.mpr ⟨hk0,(height_score r k hk0 hkr a b d hb).mp hc⟩
    · intro h
      obtain ⟨hk0,hk⟩ := mem_Icc.mp h
      have ht := height_le a b d r
      have hkr : k < r := by omega
      exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hk0,hkr⟩,
        (height_score r k hk0 hkr a b d hb).mpr hk⟩
  rw [hs]
  rfl


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def lower_height (N : ℕ) (a b d : ℤ) (hb : 0 < b) :
    lower N a b d = ∑ r ∈ range (N+1), rowHead r (height a b d r) := by
  rw [lower, cut_rows]
  exact sum_congr rfl (fun r _ => cut_row_height r a b d hb)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def rowHead_pascal (r t : ℕ) :
    rowHead (r+1) (t+1) = rowHead r (t+1) + rowHead r t + 1 := by
  have hp := binomPrefix_pascal r (t+1)
  simp only [← rowHead_prefix] at hp
  omega


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def rowHead_succ (n t : ℕ) :
    rowHead n (t+1) = rowHead n t + n.choose (t+1) := by
  have hp : binomPrefix n (t+1+1) = binomPrefix n (t+1) + n.choose (t+1) := by
    exact sum_range_succ (fun k => n.choose k) (t+1)
  simp only [← rowHead_prefix] at hp
  omega


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def rowHead_full (n : ℕ) : rowHead n (n-1) = row n := by
  unfold rowHead row
  have hs : Icc 1 (n-1) = Ioo 0 n := by
    ext k
    simp only [mem_Icc, mem_Ioo]
    omega
  rw [hs]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def rowHead_complement (n k h : ℕ) (hs : n = k+h+1) :
    rowHead n k + rowHead n h + 2 = 2^n := by
  induction k generalizing h with
  | zero =>
    have hh : h = n-1 := by omega
    rw [rowHead_zero, zero_add, hh, rowHead_full]
    exact row_total n (by omega)
  | succ k ih =>
    have hp := ih (h+1) (by omega)
    have hb : n.choose (k+1) = n.choose (h+1) :=
      Nat.choose_symm_of_eq_add (by omega)
    rw [rowHead_succ] at hp
    rw [rowHead_succ]
    omega


end M6Pascal


namespace M6Pascal

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def sum_one_Icc_succ (f : ℕ → ℕ) (t : ℕ) :
    (∑ k ∈ Icc 1 (t+1), f k) = (∑ k ∈ Icc 1 t, f k)+f (t+1) := by
  have hs : Icc 1 (t+1) = insert (t+1) (Icc 1 t) := by
    ext k
    simp only [mem_Icc,mem_insert]
    omega
  rw [hs,sum_insert (by simp)]
  omega


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def rowHead_add_sum (r b u : ℕ) :
    rowHead r (b+u) =
      rowHead r b+(∑ q ∈ Icc 1 u, r.choose (b+q)) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [show b+(u+1) = b+u+1 by omega,rowHead_succ,ih,sum_one_Icc_succ]
    rw [show b+(u+1) = b+u+1 by omega]
    omega



end M6Pascal


namespace M6EvenMiddle

open Finset M6Pascal


noncomputable def gap (r k : ℕ) : ℚ := 2*(rowHead r k:ℚ)-(row r:ℚ)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def row_step (r : ℕ) (hr : 1 ≤ r) : row (r+1) = 2*row r+2 := by
  have h := row_total r hr
  have g := row_total (r+1) (by omega)
  rw [pow_succ] at g
  omega


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def gap_pascal (r t : ℕ) (hr : 1 ≤ r) :
    gap (r+1) (t+1) = gap r (t+1)+gap r t := by
  have h := congrArg (fun v : ℕ => (v:ℚ)) (rowHead_pascal r t)
  have g := congrArg (fun v : ℕ => (v:ℚ)) (row_step r hr)
  push_cast at h g
  unfold gap
  linarith only [h,g]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def gap_shift (r k p : ℕ) :
    gap r (k+p) = gap r k+2*(∑ q ∈ Icc 1 p, (r.choose (k+q):ℚ)) := by
  have h := congrArg (fun v : ℕ => (v:ℚ)) (rowHead_add_sum r k p)
  push_cast at h
  unfold gap
  linarith only [h]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def staircase_step (r k p : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    gap r (k+p) = gap (r+1) k/2+
      2*(∑ q ∈ Icc 1 p, (r.choose (k+q):ℚ))+(r.choose k:ℚ) := by
  have he : k-1+1 = k := by omega
  have hpas := gap_pascal r (k-1) hr
  rw [he] at hpas
  have hd : gap r k = gap r (k-1)+2*(r.choose k:ℚ) := by
    have h := congrArg (fun v : ℕ => (v:ℚ)) (rowHead_succ r (k-1))
    rw [he] at h
    push_cast at h
    unfold gap
    linarith only [h]
  have hs := gap_shift r k p
  linarith only [hpas,hd,hs]


end M6EvenMiddle


namespace M6EvenMiddle

open Finset M6Pascal


noncomputable def baseline (m j : ℕ) : ℚ := gap (2*m-j) (m+2*j-3)


noncomputable def baselineAtoms (m j : ℕ) : ℚ :=
  2*((2*m-j).choose (m+2*j-3):ℚ)+
    2*((2*m-j).choose (m+2*j-4):ℚ)+((2*m-j).choose (m+2*j-5):ℚ)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def baseline_step (m j : ℕ) (hm : 5 ≤ m) (hj : j+2 ≤ 2*m) :
    baseline m (j+1) = baseline m j/2+baselineAtoms m (j+1) := by
  have h := staircase_step (2*m-(j+1)) (m+2*j-3) 2 (by omega) (by omega)
  have hs : (∑ q ∈ Icc 1 2, ((2*m-(j+1)).choose (m+2*j-3+q):ℚ)) =
      ((2*m-(j+1)).choose (m+2*j-3+1):ℚ)+
        ((2*m-(j+1)).choose (m+2*j-3+2):ℚ) := by
    simp only [show Icc 1 2 = ({1,2}:Finset ℕ) by decide +kernel,
      sum_pair (by decide +kernel : (1:ℕ) ≠ 2)]
  rw [hs] at h
  have hc2 : m+2*j-3+2 = m+2*(j+1)-3 := by omega
  have hc1 : m+2*j-3+1 = m+2*(j+1)-4 := by omega
  have hc0 : m+2*j-3 = m+2*(j+1)-5 := by omega
  have hr : 2*m-(j+1)+1 = 2*m-j := by omega
  unfold baseline baselineAtoms
  rw [← hc2, ← hc1, ← hc0, ← hr]
  rw [h]
  ring


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def baseline_telescoping (m K : ℕ) (hm : 5 ≤ m) (hK : K+1 ≤ 2*m) :
    (∑ j ∈ range (K+1), baseline m j) =
      2*baseline m 0-baseline m K+
        2*(∑ j ∈ range K, baselineAtoms m (j+1)) := by
  induction K with
  | zero =>
    simp only [zero_add, sum_range_one, sum_range_zero, mul_zero, add_zero]
    ring
  | succ K ih =>
    have hi := ih (by omega)
    have hs := baseline_step m K hm (by omega)
    rw [sum_range_succ,hi,sum_range_succ]
    linarith only [hs]


end M6EvenMiddle


namespace M6EvenMiddle

open Finset M6Pascal


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def central_gap (m : ℕ) (hm : 1 ≤ m) :
    gap (2*m) (m-1) = -((2*m).choose m:ℚ) := by
  have hc := rowHead_complement (2*m) (m-1) m (by omega)
  have hs := rowHead_succ (2*m) (m-1)
  rw [show m-1+1 = m by omega] at hs
  have hr := row_total (2*m) (by omega)
  have hn : 2*rowHead (2*m) (m-1)+(2*m).choose m = row (2*m) := by omega
  have h := congrArg (fun v : ℕ => (v:ℚ)) hn
  push_cast at h
  unfold gap
  linarith only [h]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def baseline_zero (m : ℕ) (hm : 3 ≤ m) :
    baseline m 0 = -((2*m).choose m:ℚ)-
      2*((2*m).choose (m-1):ℚ)-2*((2*m).choose (m-2):ℚ) := by
  change gap (2*m) (m-3) = _
  have h := gap_shift (2*m) (m-3) 2
  simp only [show Icc 1 2 = ({1,2}:Finset ℕ) by decide +kernel,
    sum_pair (by decide +kernel : (1:ℕ) ≠ 2)] at h
  rw [show m-3+1 = m-2 by omega, show m-3+2 = m-1 by omega] at h
  rw [central_gap m (by omega)] at h
  linarith only [h]


end M6EvenMiddle


namespace M6EvenMiddle

open Finset M6Pascal


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def choose_adjacent (n k : ℕ) (hn : 1 ≤ n) :
    n.choose k*(n-k) = n.choose (k+1)*(k+1) := by
  have h := Nat.add_one_mul_choose_eq (n-1) k
  have g := Nat.choose_mul_succ_eq (n-1) k
  rw [show n-1+1 = n by omega] at h g
  calc
    _ = (n-1).choose k*n := g.symm
    _ = n*(n-1).choose k := Nat.mul_comm _ _
    _ = _ := h


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def baseline_zero_closed (m : ℕ) (hm : 3 ≤ m) :
    ((m:ℚ)+1)*((m:ℚ)+2)*baseline m 0 =
      -((2*m).choose m:ℚ)*(5*(m:ℚ)^2+5*m+2) := by
  have h1 := choose_adjacent (2*m) (m-1) (by omega)
  have h2 := choose_adjacent (2*m) (m-2) (by omega)
  rw [show 2*m-(m-1) = m+1 by omega, show m-1+1 = m by omega] at h1
  rw [show 2*m-(m-2) = m+2 by omega, show m-2+1 = m-1 by omega] at h2
  have h1q := congrArg (fun v : ℕ => (v:ℚ)) h1
  have h2q := congrArg (fun v : ℕ => (v:ℚ)) h2
  push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at h1q h2q
  have ht := baseline_zero m hm
  linear_combination ((m:ℚ)+1)*((m:ℚ)+2)*ht-
    2*(2*(m:ℚ)+1)*h1q-2*((m:ℚ)+1)*h2q


end M6EvenMiddle


namespace M6EvenMiddle

noncomputable def topScalar (x : ℚ) : ℚ := -(10*x^2+10*x+4)/((x+1)*(x+2))

end M6EvenMiddle


namespace M6MiddleFixedAtoms

open M6EvenMiddle


noncomputable def C (m : ℕ) : ℚ := (2*m).choose m


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def row_down (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    ((n-1).choose k:ℚ) = (n.choose k:ℚ)*((n:ℚ)-k)/(n:ℚ) := by
  have h := congrArg (fun v : ℕ => (v:ℚ)) (Nat.choose_mul_succ_eq (n-1) k)
  rw [show n-1+1=n by omega] at h
  push_cast [Nat.cast_sub hk] at h
  exact (eq_div_iff (by exact_mod_cast (show n ≠ 0 by omega) : (n:ℚ) ≠ 0)).mpr h


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def central_next (m h : ℕ) (hm : 1 ≤ m) (hh : h ≤ m) :
    ((2*m).choose (m+h+1):ℚ) =
      ((2*m).choose (m+h):ℚ)*((m:ℚ)-h)/((m:ℚ)+h+1) := by
  have g := congrArg (fun v : ℕ => (v:ℚ)) (choose_adjacent (2*m) (m+h) (by omega))
  rw [show 2*m-(m+h)=m-h by omega] at g
  push_cast [Nat.cast_sub hh] at g
  exact (eq_div_iff (by positivity : (m:ℚ)+h+1 ≠ 0)).mpr g.symm


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def central_one (m : ℕ) (hm : 3 ≤ m) :
    ((2*m).choose (m+1):ℚ) = C m*(m:ℚ)/((m:ℚ)+1) := by
  simpa only [Nat.add_zero, Nat.cast_zero, add_zero, sub_zero, C] using
    central_next m 0 (by omega) (by omega)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def central_two (m : ℕ) (hm : 3 ≤ m) :
    ((2*m).choose (m+2):ℚ) =
      C m*(m:ℚ)*((m:ℚ)-1)/(((m:ℚ)+1)*((m:ℚ)+2)) := by
  rw [show m+2=m+1+1 by omega, central_next m 1 (by omega) (by omega), central_one m hm]
  norm_num only [Nat.cast_one]
  field_simp (disch := first | assumption | positivity | norm_num only)
  ring


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def central_three (m : ℕ) (hm : 3 ≤ m) :
    ((2*m).choose (m+3):ℚ) =
      C m*(m:ℚ)*((m:ℚ)-1)*((m:ℚ)-2)/
        (((m:ℚ)+1)*((m:ℚ)+2)*((m:ℚ)+3)) := by
  rw [show m+3=m+2+1 by omega, central_next m 2 (by omega) (by omega), central_two m hm]
  norm_num only
  field_simp (disch := first | assumption | positivity | norm_num only)
  ring


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def central_minus (m h : ℕ) (hm : h ≤ m) :
    (2*m).choose (m-h) = (2*m).choose (m+h) :=
  Nat.choose_symm_of_eq_add (by omega)


noncomputable def earlyScalar (x : ℚ) : ℚ :=
  -(85*x^3-306*x^2+455*x-306)/(4*(x+1)*(x+2)*(x+3)*(2*x-1))


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def top_as_scalar (m : ℕ) (hm : 3 ≤ m) :
    2*baseline m 0 = C m*topScalar (m:ℚ) := by
  have h := baseline_zero_closed m hm
  have h1 : (m:ℚ)+1 ≠ 0 := by positivity
  have h2 : (m:ℚ)+2 ≠ 0 := by positivity
  unfold C topScalar
  field_simp (disch := first | assumption | positivity | norm_num only)
  linear_combination 2*h


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def atom_1_0 (m : ℕ) (hm : 151 ≤ m) :
    ((2*m-1).choose (m-1):ℚ) = C m*((1*((m:ℚ)-0)/((m:ℚ)+1))*((m:ℚ)-(-1)-0)/(2*(m:ℚ)-0)) := by
  have hmQ : (151:ℚ) ≤ m := by exact_mod_cast hm
  have hr1 : ((2*m-1).choose (m-1):ℚ) =
      ((2*m).choose (m-1):ℚ)*(((2*m):ℚ)-(m-1))/((2*m):ℚ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ m), show (2*m)-1=2*m-1 by omega] using
      row_down (2*m) (m-1) (by omega) (by omega)
  rw [hr1]
  rw [central_minus m 1 (by omega)]
  rw [central_one m (by omega)]
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ m)]
  field_simp (disch := first | assumption | positivity | nlinarith only [hmQ, sq_nonneg ((m:ℚ)-1)] | norm_num only)
  ring


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def atom_1_1 (m : ℕ) (hm : 151 ≤ m) :
    ((2*m-1).choose (m-2):ℚ) = C m*(((1*((m:ℚ)-0)/((m:ℚ)+1))*((m:ℚ)-1)/((m:ℚ)+2))*((m:ℚ)-(-2)-0)/(2*(m:ℚ)-0)) := by
  have hmQ : (151:ℚ) ≤ m := by exact_mod_cast hm
  have hr1 : ((2*m-1).choose (m-2):ℚ) =
      ((2*m).choose (m-2):ℚ)*(((2*m):ℚ)-(m-2))/((2*m):ℚ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub (by omega : 2 ≤ m), show (2*m)-1=2*m-1 by omega] using
      row_down (2*m) (m-2) (by omega) (by omega)
  rw [hr1]
  rw [central_minus m 2 (by omega)]
  rw [central_two m (by omega)]
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 2 ≤ m)]
  field_simp (disch := first | assumption | positivity | nlinarith only [hmQ, sq_nonneg ((m:ℚ)-1)] | norm_num only)
  ring


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def atom_1_2 (m : ℕ) (hm : 151 ≤ m) :
    ((2*m-1).choose (m-3):ℚ) = C m*((((1*((m:ℚ)-0)/((m:ℚ)+1))*((m:ℚ)-1)/((m:ℚ)+2))*((m:ℚ)-2)/((m:ℚ)+3))*((m:ℚ)-(-3)-0)/(2*(m:ℚ)-0)) := by
  have hmQ : (151:ℚ) ≤ m := by exact_mod_cast hm
  have hr1 : ((2*m-1).choose (m-3):ℚ) =
      ((2*m).choose (m-3):ℚ)*(((2*m):ℚ)-(m-3))/((2*m):ℚ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub (by omega : 3 ≤ m), show (2*m)-1=2*m-1 by omega] using
      row_down (2*m) (m-3) (by omega) (by omega)
  rw [hr1]
  rw [central_minus m 3 (by omega)]
  rw [central_three m (by omega)]
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 3 ≤ m)]
  field_simp (disch := first | assumption | positivity | nlinarith only [hmQ, sq_nonneg ((m:ℚ)-1)] | norm_num only)
  ring


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def atom_2_0 (m : ℕ) (hm : 151 ≤ m) :
    ((2*m-2).choose (m+1):ℚ) = C m*(((1*((m:ℚ)-0)/((m:ℚ)+1))*((m:ℚ)-(1)-0)/(2*(m:ℚ)-0))*((m:ℚ)-(1)-1)/(2*(m:ℚ)-1)) := by
  have hmQ : (151:ℚ) ≤ m := by exact_mod_cast hm
  have hr2 : ((2*m-2).choose (m+1):ℚ) =
      ((2*m-1).choose (m+1):ℚ)*(((2*m-1):ℚ)-(m+1))/((2*m-1):ℚ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ 2*m), show (2*m-1)-1=2*m-2 by omega] using
      row_down (2*m-1) (m+1) (by omega) (by omega)
  have hr1 : ((2*m-1).choose (m+1):ℚ) =
      ((2*m).choose (m+1):ℚ)*(((2*m):ℚ)-(m+1))/((2*m):ℚ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ 2*m), show (2*m)-1=2*m-1 by omega] using
      row_down (2*m) (m+1) (by omega) (by omega)
  rw [hr2, hr1]
  rw [central_one m (by omega)]
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ 2*m)]
  field_simp (disch := first | assumption | positivity | nlinarith only [hmQ, sq_nonneg ((m:ℚ)-1)] | norm_num only)
  ring


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def atom_2_1 (m : ℕ) (hm : 151 ≤ m) :
    ((2*m-2).choose m:ℚ) = C m*((1*((m:ℚ)-(0)-0)/(2*(m:ℚ)-0))*((m:ℚ)-(0)-1)/(2*(m:ℚ)-1)) := by
  have hmQ : (151:ℚ) ≤ m := by exact_mod_cast hm
  have hr2 : ((2*m-2).choose m:ℚ) =
      ((2*m-1).choose m:ℚ)*(((2*m-1):ℚ)-m)/((2*m-1):ℚ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ 2*m), show (2*m-1)-1=2*m-2 by omega] using
      row_down (2*m-1) m (by omega) (by omega)
  have hr1 : ((2*m-1).choose m:ℚ) =
      ((2*m).choose m:ℚ)*(((2*m):ℚ)-m)/((2*m):ℚ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ 2*m), show (2*m)-1=2*m-1 by omega] using
      row_down (2*m) m (by omega) (by omega)
  rw [hr2, hr1]
  rw [show ((2*m).choose m:ℚ)=C m from rfl]
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ 2*m)]
  field_simp (disch := first | assumption | positivity | nlinarith only [hmQ, sq_nonneg ((m:ℚ)-1)] | norm_num only)
  ring


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def atom_2_2 (m : ℕ) (hm : 151 ≤ m) :
    ((2*m-2).choose (m-1):ℚ) = C m*(((1*((m:ℚ)-0)/((m:ℚ)+1))*((m:ℚ)-(-1)-0)/(2*(m:ℚ)-0))*((m:ℚ)-(-1)-1)/(2*(m:ℚ)-1)) := by
  have hmQ : (151:ℚ) ≤ m := by exact_mod_cast hm
  have hr2 : ((2*m-2).choose (m-1):ℚ) =
      ((2*m-1).choose (m-1):ℚ)*(((2*m-1):ℚ)-(m-1))/((2*m-1):ℚ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ 2*m), Nat.cast_sub (by omega : 1 ≤ m), show (2*m-1)-1=2*m-2 by omega] using
      row_down (2*m-1) (m-1) (by omega) (by omega)
  have hr1 : ((2*m-1).choose (m-1):ℚ) =
      ((2*m).choose (m-1):ℚ)*(((2*m):ℚ)-(m-1))/((2*m):ℚ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ 2*m), Nat.cast_sub (by omega : 1 ≤ m), show (2*m)-1=2*m-1 by omega] using
      row_down (2*m) (m-1) (by omega) (by omega)
  rw [hr2, hr1]
  rw [central_minus m 1 (by omega)]
  rw [central_one m (by omega)]
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ 2*m), Nat.cast_sub (by omega : 1 ≤ m)]
  field_simp (disch := first | assumption | positivity | nlinarith only [hmQ, sq_nonneg ((m:ℚ)-1)] | norm_num only)
  ring


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def atom_3_0 (m : ℕ) (hm : 151 ≤ m) :
    ((2*m-3).choose (m+3):ℚ) = C m*((((((1*((m:ℚ)-0)/((m:ℚ)+1))*((m:ℚ)-1)/((m:ℚ)+2))*((m:ℚ)-2)/((m:ℚ)+3))*((m:ℚ)-(3)-0)/(2*(m:ℚ)-0))*((m:ℚ)-(3)-1)/(2*(m:ℚ)-1))*((m:ℚ)-(3)-2)/(2*(m:ℚ)-2)) := by
  have hmQ : (151:ℚ) ≤ m := by exact_mod_cast hm
  have hr3 : ((2*m-3).choose (m+3):ℚ) =
      ((2*m-2).choose (m+3):ℚ)*(((2*m-2):ℚ)-(m+3))/((2*m-2):ℚ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ 2*m), Nat.cast_sub (by omega : 2 ≤ 2*m), show (2*m-2)-1=2*m-3 by omega] using
      row_down (2*m-2) (m+3) (by omega) (by omega)
  have hr2 : ((2*m-2).choose (m+3):ℚ) =
      ((2*m-1).choose (m+3):ℚ)*(((2*m-1):ℚ)-(m+3))/((2*m-1):ℚ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ 2*m), Nat.cast_sub (by omega : 2 ≤ 2*m), show (2*m-1)-1=2*m-2 by omega] using
      row_down (2*m-1) (m+3) (by omega) (by omega)
  have hr1 : ((2*m-1).choose (m+3):ℚ) =
      ((2*m).choose (m+3):ℚ)*(((2*m):ℚ)-(m+3))/((2*m):ℚ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ 2*m), Nat.cast_sub (by omega : 2 ≤ 2*m), show (2*m)-1=2*m-1 by omega] using
      row_down (2*m) (m+3) (by omega) (by omega)
  rw [hr3, hr2, hr1]
  rw [central_three m (by omega)]
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ 2*m), Nat.cast_sub (by omega : 2 ≤ 2*m)]
  field_simp (disch := first | assumption | positivity | nlinarith only [hmQ, sq_nonneg ((m:ℚ)-1)] | norm_num only)
  ring


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def atom_3_1 (m : ℕ) (hm : 151 ≤ m) :
    ((2*m-3).choose (m+2):ℚ) = C m*(((((1*((m:ℚ)-0)/((m:ℚ)+1))*((m:ℚ)-1)/((m:ℚ)+2))*((m:ℚ)-(2)-0)/(2*(m:ℚ)-0))*((m:ℚ)-(2)-1)/(2*(m:ℚ)-1))*((m:ℚ)-(2)-2)/(2*(m:ℚ)-2)) := by
  have hmQ : (151:ℚ) ≤ m := by exact_mod_cast hm
  have hr3 : ((2*m-3).choose (m+2):ℚ) =
      ((2*m-2).choose (m+2):ℚ)*(((2*m-2):ℚ)-(m+2))/((2*m-2):ℚ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ 2*m), Nat.cast_sub (by omega : 2 ≤ 2*m), show (2*m-2)-1=2*m-3 by omega] using
      row_down (2*m-2) (m+2) (by omega) (by omega)
  have hr2 : ((2*m-2).choose (m+2):ℚ) =
      ((2*m-1).choose (m+2):ℚ)*(((2*m-1):ℚ)-(m+2))/((2*m-1):ℚ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ 2*m), Nat.cast_sub (by omega : 2 ≤ 2*m), show (2*m-1)-1=2*m-2 by omega] using
      row_down (2*m-1) (m+2) (by omega) (by omega)
  have hr1 : ((2*m-1).choose (m+2):ℚ) =
      ((2*m).choose (m+2):ℚ)*(((2*m):ℚ)-(m+2))/((2*m):ℚ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ 2*m), Nat.cast_sub (by omega : 2 ≤ 2*m), show (2*m)-1=2*m-1 by omega] using
      row_down (2*m) (m+2) (by omega) (by omega)
  rw [hr3, hr2, hr1]
  rw [central_two m (by omega)]
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ 2*m), Nat.cast_sub (by omega : 2 ≤ 2*m)]
  field_simp (disch := first | assumption | positivity | nlinarith only [hmQ, sq_nonneg ((m:ℚ)-1)] | norm_num only)
  ring


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def atom_3_2 (m : ℕ) (hm : 151 ≤ m) :
    ((2*m-3).choose (m+1):ℚ) = C m*((((1*((m:ℚ)-0)/((m:ℚ)+1))*((m:ℚ)-(1)-0)/(2*(m:ℚ)-0))*((m:ℚ)-(1)-1)/(2*(m:ℚ)-1))*((m:ℚ)-(1)-2)/(2*(m:ℚ)-2)) := by
  have hmQ : (151:ℚ) ≤ m := by exact_mod_cast hm
  have hr3 : ((2*m-3).choose (m+1):ℚ) =
      ((2*m-2).choose (m+1):ℚ)*(((2*m-2):ℚ)-(m+1))/((2*m-2):ℚ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ 2*m), Nat.cast_sub (by omega : 2 ≤ 2*m), show (2*m-2)-1=2*m-3 by omega] using
      row_down (2*m-2) (m+1) (by omega) (by omega)
  have hr2 : ((2*m-2).choose (m+1):ℚ) =
      ((2*m-1).choose (m+1):ℚ)*(((2*m-1):ℚ)-(m+1))/((2*m-1):ℚ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ 2*m), Nat.cast_sub (by omega : 2 ≤ 2*m), show (2*m-1)-1=2*m-2 by omega] using
      row_down (2*m-1) (m+1) (by omega) (by omega)
  have hr1 : ((2*m-1).choose (m+1):ℚ) =
      ((2*m).choose (m+1):ℚ)*(((2*m):ℚ)-(m+1))/((2*m):ℚ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ 2*m), Nat.cast_sub (by omega : 2 ≤ 2*m), show (2*m)-1=2*m-1 by omega] using
      row_down (2*m) (m+1) (by omega) (by omega)
  rw [hr3, hr2, hr1]
  rw [central_one m (by omega)]
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ 2*m), Nat.cast_sub (by omega : 2 ≤ 2*m)]
  field_simp (disch := first | assumption | positivity | nlinarith only [hmQ, sq_nonneg ((m:ℚ)-1)] | norm_num only)
  ring


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def early_identity (m : ℕ) (hm : 151 ≤ m) :
    2*baseline m 0+2*(baselineAtoms m 1+baselineAtoms m 2+baselineAtoms m 3)+(5/4)*C m =
      C m*earlyScalar (m:ℚ) := by
  rw [top_as_scalar m (by omega)]
  unfold baselineAtoms
  norm_num only [Nat.mul_one]
  rw [show m+2-3=m-1 by omega, show m+2-4=m-2 by omega,
    show m+2-5=m-3 by omega,
    show m+2*2-3=m+1 by omega, show m+2*2-4=m by omega,
    show m+2*2-5=m-1 by omega,
    show m+2*3-3=m+3 by omega, show m+2*3-4=m+2 by omega,
    show m+2*3-5=m+1 by omega]
  rw [atom_1_0 m hm, atom_1_1 m hm, atom_1_2 m hm, atom_2_0 m hm, atom_2_1 m hm, atom_2_2 m hm, atom_3_0 m hm, atom_3_1 m hm, atom_3_2 m hm]

  have hmQ : (151:ℚ) ≤ m := by exact_mod_cast hm
  have hm0 : (m:ℚ) ≠ 0 := by linarith
  have h1 : (m:ℚ)+1 ≠ 0 := by positivity
  have h2 : (m:ℚ)+2 ≠ 0 := by positivity
  have h3 : (m:ℚ)+3 ≠ 0 := by positivity
  have h4 : 2*(m:ℚ)-1 ≠ 0 := by linarith
  have h5 : 2*(m:ℚ)-2 ≠ 0 := by linarith
  unfold topScalar earlyScalar
  field_simp (disch := first | assumption | positivity | nlinarith only [hmQ, sq_nonneg ((m:ℚ)-1)] | norm_num only)
  ring


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def early_scalar_bound (x : ℚ) (hx : 151 ≤ x) : earlyScalar x ≤ -5/x := by
  have hx0 : x ≠ 0 := by linarith
  have h1 : x+1 ≠ 0 := by linarith
  have h2 : x+2 ≠ 0 := by linarith
  have h3 : x+3 ≠ 0 := by linarith
  have h4 : 2*x-1 ≠ 0 := by linarith
  have hp : 0 ≤ 45*x^4-526*x^3+135*x^2-326*x+120 := by
    have hy : 0 ≤ x-151 := by linarith
    have he : 45*x^4-526*x^3+135*x^2-326*x+120 =
      45*(x-151)^4+26654*(x-151)^3+5918127*(x-151)^2+
        583791646*(x-151)+21586888848 := by ring
    rw [he]
    positivity
  have hd : 0 < 4*x*(x+1)*(x+2)*(x+3)*(2*x-1) := by
    have : 0 < 2*x-1 := by linarith
    have : 0 < x := by linarith
    positivity
  have he : earlyScalar x+5/x =
    -(45*x^4-526*x^3+135*x^2-326*x+120)/
      (4*x*(x+1)*(x+2)*(x+3)*(2*x-1)) := by
    unfold earlyScalar
    field_simp (disch := first | assumption | positivity | linarith only [hx] | norm_num only)
    ring
  have hn : earlyScalar x+5/x ≤ 0 := by
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) hd.le
  rw [neg_div]
  linarith only [hn]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def early_bound (m : ℕ) (hm : 151 ≤ m) :
    2*baseline m 0+2*(baselineAtoms m 1+baselineAtoms m 2+baselineAtoms m 3)+(5/4)*C m ≤
      C m*(-5/(m:ℚ)) := by
  rw [early_identity m hm]
  exact mul_le_mul_of_nonneg_left
    (early_scalar_bound (m:ℚ) (by exact_mod_cast hm)) (by unfold C; positivity)


end M6MiddleFixedAtoms

namespace M6MiddleCap

open Finset M6Pascal M6EvenMiddle M6MiddleFixedAtoms

noncomputable def B (r k : ℕ) : ℚ := r.choose k

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def B_nonneg (r k : ℕ) : 0 ≤ B r k := by unfold B; positivity


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def down_step (r k : ℕ) (hk : k ≤ r+1) :
    B r k*((r:ℚ)+1) = B (r+1) k*((r:ℚ)+1-k) := by
  have h := congrArg (fun v : ℕ => (v:ℚ)) (Nat.choose_mul_succ_eq r k)
  push_cast [Nat.cast_sub hk] at h
  exact h


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def outer_half_step (r k : ℕ) (hm : r+1 ≤ 2*k) :
    2*B r k ≤ B (r+1) k := by
  by_cases hk : k ≤ r
  · have hd := down_step r k (by omega)
    have hm' : (r:ℚ)+1 ≤ 2*k := by exact_mod_cast hm
    have hc : 2*((r:ℚ)+1-k) ≤ (r:ℚ)+1 := by linarith
    have hh := mul_le_mul_of_nonneg_left hc (B_nonneg (r+1) k)
    apply (mul_le_mul_iff_of_pos_right (show 0 < (r:ℚ)+1 by positivity)).mp
    nlinarith only [hd,hh]
  · have hz : B r k = 0 := by unfold B; rw [Nat.choose_eq_zero_of_lt (by omega : r < k)]; rfl
    rw [hz]
    nlinarith only [B_nonneg (r+1) k]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def outer_power (r j k : ℕ) (hm : r+j ≤ 2*k) :
    (2:ℚ)^j*B r k ≤ B (r+j) k := by
  induction j with
  | zero => simp only [add_zero,one_mul,pow_zero]; exact le_rfl
  | succ j ih =>
    have hi := ih (by omega)
    have hs := outer_half_step (r+j) k (by omega)
    have hh := mul_le_mul_of_nonneg_left hi (by norm_num only : (0:ℚ) ≤ 2)
    calc
      _ = 2*((2:ℚ)^j*B r k) := by rw [pow_succ]; ring
      _ ≤ 2*B (r+j) k := hh
      _ ≤ B (r+j+1) k := hs
      _ = _ := by congr 1 <;> omega


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def finite_sum (f g : ℕ → ℚ) (h : ∀ j, f j = g j-g (j+1)/2) (L N : ℕ) :
    (∑ j ∈ range N, f (L+j)/(2:ℚ)^(L+j)) =
      g L/2^L-g (L+N)/2^(L+N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,ih]
    have ht : f (L+N)/(2:ℚ)^(L+N) =
        g (L+N)/2^(L+N)-g (L+N+1)/2^(L+N+1) := by
      rw [h (L+N),pow_succ]
      ring
    rw [ht,show L+(N+1) = L+N+1 by omega]
    ring


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def finite_upper (f g : ℕ → ℚ) (h : ∀ j, f j = g j-g (j+1)/2) (L N : ℕ)
    (hg : 0 ≤ g (L+N)) :
    (∑ j ∈ range N, f (L+j)/(2:ℚ)^(L+j)) ≤ g L/2^L := by
  rw [finite_sum f g h]
  have hp : 0 ≤ g (L+N)/(2:ℚ)^(L+N) := div_nonneg hg (by positivity)
  linarith



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def power_cap (m j k : ℕ) (hj : j ≤ 2*m) (hk : m ≤ k) :
    (2:ℚ)^j*B (2*m-j) k ≤ C m := by
  have hp := outer_power (2*m-j) j k (by omega)
  rw [show 2*m-j+j=2*m by omega] at hp
  have hn := Nat.choose_le_middle k (2*m)
  rw [show 2*m/2=m by omega] at hn
  have hq : B (2*m) k ≤ C m := by unfold B C; exact_mod_cast hn
  exact hp.trans hq


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def atom_cap (m j : ℕ) (hj0 : 4 ≤ j) (hj : j ≤ 2*m) :
    baselineAtoms m j ≤ 5*C m/(2:ℚ)^j := by
  have h1 := power_cap m j (m+2*j-3) hj (by omega)
  have h2 := power_cap m j (m+2*j-4) hj (by omega)
  have h3 := power_cap m j (m+2*j-5) hj (by omega)
  apply (le_div_iff₀ (show (0:ℚ) < 2^j by positivity)).mpr
  change (2*B (2*m-j) (m+2*j-3)+2*B (2*m-j) (m+2*j-4)+
    B (2*m-j) (m+2*j-5))*2^j ≤ _
  nlinarith only [h1,h2,h3]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def geom_tail (N : ℕ) :
    (∑ i ∈ range N, (1:ℚ)/(2:ℚ)^(4+i)) ≤ 1/8 := by
  have h := finite_upper (fun _ => (1:ℚ)) (fun _ => (2:ℚ))
    (fun _ => by norm_num only) 4 N (by norm_num only)
  exact h.trans (by norm_num only)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def atoms_total_cap (m K : ℕ) (hK0 : 3 ≤ K) (hK : K ≤ 2*m) :
    (∑ j ∈ range K, baselineAtoms m (j+1)) ≤
      baselineAtoms m 1+baselineAtoms m 2+baselineAtoms m 3+(5/8)*C m := by
  have htail : (∑ i ∈ range (K-3), baselineAtoms m (4+i)) ≤ (5/8)*C m := by
    calc
      _ ≤ ∑ i ∈ range (K-3), 5*C m/(2:ℚ)^(4+i) := by
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        exact atom_cap m (4+i) (by omega) (by omega)
      _ = 5*C m*(∑ i ∈ range (K-3), (1:ℚ)/(2:ℚ)^(4+i)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        ring
      _ ≤ (5/8)*C m := by
        have h := mul_le_mul_of_nonneg_left (geom_tail (K-3))
          (by unfold C; positivity : 0 ≤ 5*C m)
        nlinarith only [h]
  have hs : (∑ j ∈ range K, baselineAtoms m (j+1)) =
      baselineAtoms m 1+baselineAtoms m 2+baselineAtoms m 3+
        ∑ i ∈ range (K-3), baselineAtoms m (4+i) := by
    conv_lhs => rw [show K=3+(K-3) by omega]
    rw [sum_range_add]
    norm_num only [sum_range_succ,sum_range_zero,zero_add]
    congr 1
    apply sum_congr rfl
    intro i hi
    congr 1
    omega
  rw [hs]
  linarith only [htail]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def terminal_nonneg (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ baseline m (2*m-1) := by
  unfold baseline gap
  rw [show 2*m-(2*m-1)=1 by omega, show row 1=0 by decide +kernel]
  norm_num only [Nat.cast_zero,sub_zero]
  positivity


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def baseline_total_conditional (m : ℕ) (hm : 151 ≤ m)
    (he : 2*baseline m 0+2*(baselineAtoms m 1+baselineAtoms m 2+baselineAtoms m 3)+(5/4)*C m ≤
      C m*(-5/(m:ℚ))) :
    (∑ j ∈ range (2*m), baseline m j) ≤ C m*(-5/(m:ℚ)) := by
  have hs := baseline_telescoping m (2*m-1) (by omega) (by omega)
  rw [show 2*m-1+1=2*m by omega] at hs
  have ht := atoms_total_cap m (2*m-1) (by omega) (by omega)
  have hn := terminal_nonneg m (by omega)
  linarith only [hs,ht,hn,he]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def rowHead_zero_row (t : ℕ) : rowHead 0 t = 0 := by
  unfold rowHead
  apply sum_eq_zero
  intro k hk
  have hk0 := (mem_Icc.mp hk).1
  exact Nat.choose_eq_zero_of_lt (by omega)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def baseline_last_zero (m : ℕ) :
    baseline m (2*m) = 0 := by
  unfold baseline gap
  rw [Nat.sub_self,rowHead_zero_row,show row 0=0 by decide +kernel]
  norm_num only


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def baseline_full_conditional (m : ℕ) (hm : 151 ≤ m)
    (he : 2*baseline m 0+2*(baselineAtoms m 1+baselineAtoms m 2+baselineAtoms m 3)+(5/4)*C m ≤
      C m*(-5/(m:ℚ))) :
    (∑ j ∈ range (2*m+1), baseline m j) ≤ C m*(-5/(m:ℚ)) := by
  rw [sum_range_succ,baseline_last_zero,add_zero]
  exact baseline_total_conditional m hm he


end M6MiddleCap

namespace M6EvenMiddleCut

open Finset M6Pascal M6EvenMiddle M6MiddleFixedAtoms M6MiddleCap


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def head_mono (r s t : ℕ) (hst : s ≤ t) : rowHead r s ≤ rowHead r t := by
  unfold rowHead
  apply sum_le_sum_of_subset
  intro k hk
  simp only [mem_Icc] at *
  omega


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def gap_sum (N : ℕ) (a b d : ℤ) (hb : 0 < b) :
    2*(lower N a b d:ℚ)-(triangle N:ℚ) =
      ∑ r ∈ range (N+1), gap r (height a b d r) := by
  unfold gap
  rw [sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum,
    ← lower_height N a b d hb]
  rfl


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def balance_zero (N : ℕ) (a b d : ℤ) (hb : 0 < b)
    (heq : upper N a b d=lower N a b d) :
    (∑ r ∈ range (N+1), gap r (height a b d r))=0 := by
  rw [← gap_sum N a b d hb]
  have hs := lower_upper N a b d
  rw [sum_positions,heq] at hs
  have h : lower N a b d+lower N a b d=triangle N := hs
  have hq := congrArg (fun v : ℕ => (v:ℚ)) h
  push_cast at hq
  linarith only [hq]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def height_below_baseline (m j : ℕ) (hm : 151 ≤ m) (hj : j ≤ 2*m)
    (a b d : ℤ) (hb : 0 < b) (ha : a ≤ 2*b)
    (hd : d < 2*(m:ℤ)*a+b*((m:ℤ)-2)) :
    height a b d (2*m-j) ≤ m+2*j-3 := by
  let r := 2*m-j
  let t := height a b d r
  change t ≤ _
  by_cases ht0 : t=0
  · rw [ht0]; exact Nat.zero_le _
  have htpos : 0 < t := by omega
  have htbound := height_le a b d r
  have htr : t < r := by dsimp [t] at *; omega
  have hsc := (height_score r t htpos htr a b d hb).mpr (le_refl t)
  have hr : (r:ℤ)+(j:ℤ)=2*(m:ℤ) := by
    exact_mod_cast (show r+j=2*m by dsimp [r]; omega)
  have hmul : a*(r:ℤ)=2*(m:ℤ)*a-a*j := by linear_combination a*hr
  have hp : 0 ≤ (2*b-a)*(j:ℤ) :=
    mul_nonneg (by linarith only [ha]) (Int.natCast_nonneg j)
  have hInt : (t:ℤ) ≤ (m:ℤ)+2*j-3 := by
    by_contra h
    have hti : (m:ℤ)+2*j-2 ≤ (t:ℤ) := by omega
    have hprod := mul_le_mul_of_nonneg_left hti hb.le
    nlinarith only [hsc,hd,hp,hmul,hprod]
  omega


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def row_gap_below (m j : ℕ) (hm : 151 ≤ m) (hj : j ≤ 2*m)
    (a b d : ℤ) (hb : 0 < b) (ha : a ≤ 2*b)
    (hd : d < 2*(m:ℤ)*a+b*((m:ℤ)-2)) :
    gap (2*m-j) (height a b d (2*m-j)) ≤ baseline m j := by
  have h := head_mono (2*m-j) (height a b d (2*m-j)) (m+2*j-3)
    (height_below_baseline m j hm hj a b d hb ha hd)
  have hq : (rowHead (2*m-j) (height a b d (2*m-j)):ℚ) ≤
      rowHead (2*m-j) (m+2*j-3) := by exact_mod_cast h
  unfold baseline gap
  linarith only [hq]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def below_two_conditional (m : ℕ) (hm : 151 ≤ m)
    (he : 2*baseline m 0+2*(baselineAtoms m 1+baselineAtoms m 2+baselineAtoms m 3)+(5/4)*C m ≤
      C m*(-5/(m:ℚ)))
    (a b d : ℤ) (hb : 0 < b) (ha : a ≤ 2*b)
    (hd : d < 2*(m:ℤ)*a+b*((m:ℤ)-2)) :
    upper (2*m) a b d ≠ lower (2*m) a b d := by
  intro heq
  have hz := balance_zero (2*m) a b d hb heq
  have hr : (∑ r ∈ range (2*m+1), gap r (height a b d r)) =
      ∑ j ∈ range (2*m+1), gap (2*m-j) (height a b d (2*m-j)) := by
    simpa only [Nat.add_sub_cancel] using
      (sum_range_reflect (fun r => gap r (height a b d r)) (2*m+1)).symm
  have hle : (∑ r ∈ range (2*m+1), gap r (height a b d r)) ≤
      ∑ j ∈ range (2*m+1), baseline m j := by
    rw [hr]
    apply sum_le_sum
    intro j hj
    exact row_gap_below m j hm (by have := mem_range.mp hj; omega) a b d hb ha hd
  have hbnd := baseline_full_conditional m hm he
  have hc : 0 < C m := by
    unfold C
    exact_mod_cast (Nat.choose_pos (by omega : m ≤ 2*m))
  have hmpos : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn : C m*(-5/(m:ℚ)) < 0 :=
    mul_neg_of_pos_of_neg hc (div_neg_of_neg_of_pos (by norm_num only) hmpos)
  linarith only [hz,hle,hbnd,hn]


end M6EvenMiddleCut


namespace M6EvenMiddleCut

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def below_two (m : ℕ) (hm : 151 ≤ m) (a b d : ℤ)
    (hb : 0 < b) (ha : a ≤ 2*b)
    (hd : d < 2*(m:ℤ)*a+b*((m:ℤ)-2)) :
    M6Pascal.upper (2*m) a b d ≠ M6Pascal.lower (2*m) a b d := by
  exact below_two_conditional m hm (M6MiddleFixedAtoms.early_bound m hm) a b d hb ha hd

end M6EvenMiddleCut


namespace M6MiddleCoarse

open M6EvenMiddle M6MiddleCap M6MiddleFixedAtoms


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def central_cap (m k : ℕ) : B (2*m) k ≤ C m := by
  have h := Nat.choose_le_middle k (2*m)
  rw [show 2*m/2=m by omega] at h
  unfold B C
  exact_mod_cast h


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def central_loss (m h : ℕ) (hh : h ≤ m) :
    2*(m:ℚ)*(C m-B (2*m) (m+h)) ≤ 2*(h:ℚ)^2*C m := by
  revert hh
  induction h with
  | zero =>
    intro hh
    norm_num only [B,C,Nat.add_zero,Nat.cast_zero,sub_self,mul_zero,zero_mul]
  | succ h ih =>
    intro hh
    have hhm : h ≤ m := by omega
    have hi := ih hhm
    have ha := congrArg (fun v : ℕ => (v:ℚ))
      (choose_adjacent (2*m) (m+h) (by omega))
    rw [show 2*m-(m+h)=m-h by omega] at ha
    push_cast [Nat.cast_sub hhm] at ha
    have h0 := mul_le_mul_of_nonneg_left (central_cap m (m+h))
      (Nat.cast_nonneg h : (0:ℚ) ≤ h)
    have h1 := mul_le_mul_of_nonneg_left (central_cap m (m+h+1))
      (by positivity : (0:ℚ) ≤ (h:ℚ)+1)
    have hs : 2*(m:ℚ)*(B (2*m) (m+h)-B (2*m) (m+(h+1))) ≤
        2*(2*(h:ℚ)+1)*C m := by
      rw [show m+(h+1)=m+h+1 by omega]
      unfold B at h0 h1 ⊢
      nlinarith only [ha,h0,h1]
    norm_num only [Nat.cast_succ]
    nlinarith only [hi,hs]


noncomputable def T (m j h : ℕ) : ℚ := (2:ℚ)^j*B (2*m-j) (m+h)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def T_nonneg (m j h : ℕ) : 0 ≤ T m j h := by
  unfold T B
  positivity


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def T_cap (m j h : ℕ) (hj : j ≤ 2*m) : T m j h ≤ C m := by
  exact power_cap m j (m+h) hj (by omega)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def row_identity (m j h : ℕ) (hm : 1 ≤ m) (hbound : j+h ≤ m) :
    2*(m:ℚ)*(T m j h-T m (j+1) h) =
      2*((j:ℚ)+h)*T m j h-(j:ℚ)*T m (j+1) h := by
  have hd := down_step (2*m-(j+1)) (m+h) (by omega)
  have hr : 2*m-(j+1)+1=2*m-j := by omega
  rw [hr] at hd
  have hrc : ((2*m-(j+1):ℕ):ℚ) = 2*(m:ℚ)-j-1 := by
    rw [Nat.cast_sub (by omega : j+1 ≤ 2*m)]
    push_cast
    ring
  rw [hrc] at hd
  push_cast at hd
  unfold T
  rw [pow_succ]
  linear_combination -((2:ℚ)^j*2)*hd


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def row_loss (m j h : ℕ) (hm : 1 ≤ m) (hbound : j+h ≤ m) :
    2*(m:ℚ)*(T m j h-T m (j+1) h) ≤
      2*((j:ℚ)+h)*C m := by
  have he := row_identity m j h hm hbound
  have hc := mul_le_mul_of_nonneg_left (T_cap m j h (by omega))
    (by positivity : (0:ℚ) ≤ 2*((j:ℚ)+h))
  have hn := mul_nonneg (Nat.cast_nonneg j : (0:ℚ) ≤ j) (T_nonneg m (j+1) h)
  nlinarith only [he,hc,hn]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def coarse_loss (m j h : ℕ) (hm : 1 ≤ m) (hbound : j+h ≤ m) :
    2*(m:ℚ)*(C m-T m j h) ≤
      (2*(h:ℚ)^2+2*(j:ℚ)*h+(j:ℚ)*((j:ℚ)-1))*C m := by
  revert hbound
  induction j with
  | zero =>
    intro hbound
    simpa only [T,pow_zero,Nat.sub_zero,one_mul,Nat.cast_zero,zero_mul,mul_zero,add_zero] using
      central_loss m h (by omega)
  | succ j ih =>
    intro hbound
    have hi := ih (by omega)
    have hs := row_loss m j h hm (by omega)
    norm_num only [Nat.cast_succ]
    nlinarith only [hi,hs]


noncomputable def fourRows (m : ℕ) : ℚ :=
  5*B (2*m-2) (m+1)+10*B (2*m-3) (m+3)+
    13*B (2*m-4) (m+4)+18*B (2*m-5) (m+6)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def four_rows_bound (m : ℕ) (hm : 151 ≤ m) :
    (31*(m:ℚ)-839)*C m ≤ 8*(m:ℚ)*fourRows m := by
  have h2 := coarse_loss m 2 1 (by omega) (by omega)
  have h3 := coarse_loss m 3 3 (by omega) (by omega)
  have h4 := coarse_loss m 4 4 (by omega) (by omega)
  have h5 := coarse_loss m 5 6 (by omega) (by omega)
  norm_num only [T,Nat.cast_ofNat,Nat.cast_one] at h2 h3 h4 h5
  unfold fourRows
  nlinarith only [h2,h3,h4,h5]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def four_rows_supply (m : ℕ) (hm : 151 ≤ m) :
    3*C m < fourRows m := by
  have hc : 0 < C m := by
    unfold C
    exact_mod_cast (Nat.choose_pos (by omega : m ≤ 2*m))
  have hmQ : (151:ℚ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < (7*(m:ℚ)-839)*C m := mul_pos (by linarith only [hmQ]) hc
  have hb := four_rows_bound m hm
  by_contra h
  have hle : fourRows m ≤ 3*C m := le_of_not_gt h
  have hmul := mul_le_mul_of_nonneg_left hle
    (by positivity : (0:ℚ) ≤ 8*(m:ℚ))
  nlinarith only [hb,hpos,hmul]


end M6MiddleCoarse


namespace M6MiddleWindow

open Finset M6Pascal M6EvenMiddle M6MiddleCap


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def choose_up (n a b : ℕ) (hab : a ≤ b) (hb : b ≤ n/2) :
    n.choose a ≤ n.choose b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
  revert hb
  induction d with
  | zero => intro hb; exact le_rfl
  | succ d ih =>
    intro hb
    have hi : n.choose a ≤ n.choose (a+d) := ih (by omega) (by omega)
    have hs : n.choose (a+d) ≤ n.choose (a+d+1) :=
      Nat.choose_le_succ_of_lt_half_left (by omega)
    simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using hi.trans hs


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def choose_window_min (n k i : ℕ) (hk : k ≤ n)
    (hlo : n-k ≤ i) (hi : i ≤ k) : n.choose k ≤ n.choose i := by
  by_cases hmid : i ≤ n/2
  · calc
      _ = n.choose (n-k) := (Nat.choose_symm hk).symm
      _ ≤ n.choose i := choose_up n (n-k) i hlo hmid
  · have hin : i ≤ n := hi.trans hk
    calc
      _ = n.choose (n-k) := (Nat.choose_symm hk).symm
      _ ≤ n.choose (n-i) := choose_up n (n-k) (n-i) (by omega) (by omega)
      _ = n.choose i := Nat.choose_symm hin


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def gap_complement (r k : ℕ) (hr : 1 ≤ r) (hk : k ≤ r-1) :
    gap r k = (rowHead r k:ℚ)-(rowHead r (r-k-1):ℚ) := by
  have hc := rowHead_complement r k (r-k-1) (by omega)
  have ht := row_total r hr
  have he : row r=rowHead r k+rowHead r (r-k-1) := by omega
  unfold gap
  rw [he]
  push_cast
  ring


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def gap_window_lower (r k : ℕ) (hr : 1 ≤ r) (hk : k ≤ r-1) (hm : r ≤ 2*k) :
    (2*(k:ℚ)-r+1)*B r k ≤ gap r k := by
  let h := r-k-1
  have hh : h ≤ k := by dsimp [h]; omega
  have hp := rowHead_add_sum r h (k-h)
  rw [show h+(k-h)=k by omega] at hp
  have hq := congrArg (fun v : ℕ => (v:ℚ)) hp
  push_cast at hq
  have hs : ((k-h:ℕ):ℚ)*B r k ≤
      ∑ q ∈ Icc 1 (k-h), B r (h+q) := by
    calc
      _ = ∑ q ∈ Icc 1 (k-h), B r k := by
        simp only [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro q hmem
        obtain ⟨hq0,hq1⟩ := mem_Icc.mp hmem
        have hn := choose_window_min r k (h+q) (by omega)
          (by dsimp [h] at *; omega) (by omega)
        unfold B
        exact_mod_cast hn
  have hwidth : ((k-h:ℕ):ℚ)=2*(k:ℚ)-r+1 := by
    have hn : (k-h)+r=2*k+1 := by dsimp [h] at *; omega
    have hq' := congrArg (fun v : ℕ => (v:ℚ)) hn
    push_cast at hq'
    linarith only [hq']
  rw [hwidth] at hs
  rw [gap_complement r k hr hk]
  unfold B at hs ⊢
  change (2*(k:ℚ)-r+1)*(r.choose k:ℚ) ≤
    (rowHead r k:ℚ)-(rowHead r h:ℚ)
  linarith only [hq,hs]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def offset_window_lower (m j h : ℕ) (hbound : j+h+1 ≤ m) :
    ((j:ℚ)+2*h+1)*B (2*m-j) (m+h) ≤ gap (2*m-j) (m+h) := by
  have hg := gap_window_lower (2*m-j) (m+h) (by omega) (by omega) (by omega)
  have hw : 2*((m+h:ℕ):ℚ)-((2*m-j:ℕ):ℚ)+1=(j:ℚ)+2*h+1 := by
    rw [Nat.cast_sub (by omega : j ≤ 2*m)]
    push_cast
    ring
  rw [hw] at hg
  exact hg


end M6MiddleWindow



namespace M6MiddleEndpoint

open Finset M6Pascal M6EvenMiddle M6MiddleCap M6MiddleFixedAtoms
  M6MiddleCoarse M6MiddleWindow M6EvenMiddleCut


noncomputable def endpointGap (m j : ℕ) : ℚ :=
  gap (2*m-j) (height 5 3 (13*(m:ℤ)-6) (2*m-j))


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def endpoint_zero (m : ℕ) (hm : 151 ≤ m) : -3*C m ≤ endpointGap m 0 := by
  have ht : height 5 3 (13*(m:ℤ)-6) (2*m)=m-2 := by unfold height; omega
  unfold endpointGap
  rw [Nat.sub_zero,ht]
  have hs := gap_shift (2*m) (m-2) 1
  simp only [show Icc 1 1=({1}:Finset ℕ) by decide +kernel,sum_singleton] at hs
  rw [show m-2+1=m-1 by omega,central_gap m (by omega)] at hs
  change -C m=gap (2*m) (m-2)+2*B (2*m) (m-1) at hs
  have hc := central_cap m (m-1)
  nlinarith only [hs,hc]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def endpoint_one (m : ℕ) (hm : 151 ≤ m) : endpointGap m 1=0 := by
  have ht : height 5 3 (13*(m:ℤ)-6) (2*m-1)=m-1 := by unfold height; omega
  unfold endpointGap
  rw [ht]
  have hc := rowHead_complement (2*m-1) (m-1) (m-1) (by omega)
  have ht' := row_total (2*m-1) (by omega)
  have hn : 2*rowHead (2*m-1) (m-1)=row (2*m-1) := by omega
  have hq := congrArg (fun v : ℕ => (v:ℚ)) hn
  push_cast at hq
  unfold gap
  linarith only [hq]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def endpoint_nonneg (m j : ℕ) (hm : 151 ≤ m) (hj : 2 ≤ j) (hN : j ≤ 2*m) :
    0 ≤ endpointGap m j := by
  let r := 2*m-j
  let t := height 5 3 (13*(m:ℤ)-6) r
  change 0 ≤ gap r t
  have ht : t ≤ r-1 := height_le 5 3 (13*(m:ℤ)-6) r
  by_cases hrsmall : r ≤ 1
  · have ht0 : t=0 := by omega
    rw [ht0]
    by_cases hr0 : r=0
    · rw [hr0]; decide +kernel
    · have hr1 : r=1 := by omega
      rw [hr1]; decide +kernel
  · let k := r/2
    have hk0 : 0 < k := by dsimp [k]; omega
    have hkr : k < r := by dsimp [k]; omega
    have hs : 5*(r:ℤ)+3*(k:ℤ) ≤ 13*(m:ℤ)-6 := by dsimp [k,r]; omega
    have hkt := (height_score r k hk0 hkr 5 3 (13*(m:ℤ)-6)
      (by decide +kernel : (0:ℤ) < 3)).mp hs
    change k ≤ t at hkt
    have hmid : r-1 ≤ 2*k := by dsimp [k]; omega
    have hcomp : r-t-1 ≤ t := by omega
    rw [gap_complement r t (by omega) ht]
    apply sub_nonneg.mpr
    exact_mod_cast (M6EvenMiddleCut.head_mono r (r-t-1) t hcomp)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def selected_lower (m : ℕ) (hm : 151 ≤ m) :
    fourRows m ≤ ∑ i ∈ range 4, endpointGap m (i+2) := by
  have ht2 : height 5 3 (13*(m:ℤ)-6) (2*m-2)=m+1 := by unfold height; omega
  have ht3 : height 5 3 (13*(m:ℤ)-6) (2*m-3)=m+3 := by unfold height; omega
  have ht4 : height 5 3 (13*(m:ℤ)-6) (2*m-4)=m+4 := by unfold height; omega
  have ht5 : height 5 3 (13*(m:ℤ)-6) (2*m-5)=m+6 := by unfold height; omega
  have h2 := offset_window_lower m 2 1 (by omega)
  have h3 := offset_window_lower m 3 3 (by omega)
  have h4 := offset_window_lower m 4 4 (by omega)
  have h5 := offset_window_lower m 5 6 (by omega)
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h2 h3 h4 h5
  norm_num only [endpointGap,sum_range_succ,sum_range_zero,zero_add]
  rw [ht2,ht3,ht4,ht5]
  unfold fourRows
  nlinarith only [h2,h3,h4,h5]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def endpoint_positive (m : ℕ) (hm : 151 ≤ m) :
    0 < ∑ j ∈ range (2*m+1), endpointGap m j := by
  have ht : (∑ i ∈ range 4, endpointGap m (i+2)) ≤
      ∑ i ∈ range (2*m-1), endpointGap m (i+2) := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega : 4 ≤ 2*m-1))
    intro i hi hnot
    have hi' := mem_range.mp hi
    exact endpoint_nonneg m (i+2) hm (by omega) (by omega)
  have hsplit : (∑ j ∈ range (2*m+1), endpointGap m j) =
      endpointGap m 0+endpointGap m 1+
        ∑ i ∈ range (2*m-1), endpointGap m (i+2) := by
    conv_lhs => rw [show 2*m+1=2+(2*m-1) by omega]
    rw [sum_range_add]
    norm_num only [sum_range_succ,sum_range_zero,zero_add]
    congr 1
    apply sum_congr rfl
    intro i hi
    congr 1
    omega
  have h0 := endpoint_zero m hm
  have h1 := endpoint_one m hm
  have hsel := selected_lower m hm
  have hsup := four_rows_supply m hm
  rw [hsplit]
  nlinarith only [h0,h1,hsel,hsup,ht]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def endpoint_cut_positive (m : ℕ) (hm : 151 ≤ m) :
    0 < 2*(lower (2*m) 5 3 (13*(m:ℤ)-6):ℚ)-(triangle (2*m):ℚ) := by
  rw [gap_sum (2*m) 5 3 (13*(m:ℤ)-6) (by decide +kernel : (0:ℤ) < 3)]
  have hr := sum_range_reflect
    (fun r => gap r (height 5 3 (13*(m:ℤ)-6) r)) (2*m+1)
  have he : (∑ r ∈ range (2*m+1), gap r (height 5 3 (13*(m:ℤ)-6) r)) =
      ∑ j ∈ range (2*m+1), endpointGap m j := by
    simpa only [Nat.add_sub_cancel,endpointGap] using hr.symm
  rw [he]
  exact endpoint_positive m hm


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def endpoint_lower_mono (m : ℕ) (a b d : ℤ) (hb : 0 < b)
    (ha : 5*b ≤ 3*a) (hd : 2*(m:ℤ)*a+b*((m:ℤ)-2) ≤ d) :
    lower (2*m) 5 3 (13*(m:ℤ)-6) ≤ lower (2*m) a b d := by
  unfold lower
  apply sum_le_sum_of_subset
  intro p hp
  obtain ⟨hpos,hscore⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hpos,?_⟩
  have hpos' := hpos
  simp only [positions,mem_filter,mem_product,mem_range] at hpos'
  have hr : (p.1:ℤ) ≤ 2*(m:ℤ) := by omega
  have h0 : 0 ≤ (3*a-5*b)*(2*(m:ℤ)-p.1) :=
    mul_nonneg (by linarith only [ha]) (by linarith only [hr])
  have h1 := mul_le_mul_of_nonneg_left hscore hb.le
  nlinarith only [h0,h1,hd]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def above_pivot (m : ℕ) (hm : 151 ≤ m) (a b d : ℤ) (hb : 0 < b)
    (ha : 5*b ≤ 3*a) (hd : 2*(m:ℤ)*a+b*((m:ℤ)-2) ≤ d) :
    upper (2*m) a b d ≠ lower (2*m) a b d := by
  intro heq
  have hz := balance_zero (2*m) a b d hb heq
  have h0 : 2*(lower (2*m) a b d:ℚ)-(triangle (2*m):ℚ)=0 := by
    rw [gap_sum (2*m) a b d hb]
    exact hz
  have hmN := endpoint_lower_mono m a b d hb ha hd
  have hmQ : (lower (2*m) 5 3 (13*(m:ℤ)-6):ℚ) ≤ lower (2*m) a b d := by
    exact_mod_cast hmN
  have hpos := endpoint_cut_positive m hm
  nlinarith only [h0,hmQ,hpos]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def half_band (m : ℕ) (hm : 151 ≤ m) (a b d : ℤ)
    (hb : 0 < b) (ha0 : 5*b < 3*a) (ha1 : a ≤ 2*b) :
    upper (2*m) a b d ≠ lower (2*m) a b d := by
  by_cases hd : d < 2*(m:ℤ)*a+b*((m:ℤ)-2)
  · exact below_two m hm a b d hb ha1 hd
  · exact above_pivot m hm a b d hb ha0.le (by omega)


end M6MiddleEndpoint



namespace M6BinomialBounds

noncomputable def M (r : ℕ) : ℚ := r.choose (r/2)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def M_nonneg (r : ℕ) : 0 ≤ M r := by unfold M; positivity


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def M_pos (r : ℕ) : 0 < M r := by
  unfold M
  exact_mod_cast Nat.choose_pos (Nat.div_le_self r 2)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def coefficient_le (r k : ℕ) : (r.choose k:ℚ) ≤ M r := by
  unfold M
  exact_mod_cast Nat.choose_le_middle k r


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def central_growth (r : ℕ) :
    2*((r:ℚ)+1)*M r ≤ ((r:ℚ)+2)*M (r+1) := by
  let k := r/2
  have hk : k ≤ r+1 := by dsimp [k]; omega
  have h1 := congrArg (fun n : ℕ => (n:ℚ)) (Nat.add_one_mul_choose_eq r k)
  have h2 := congrArg (fun n : ℕ => (n:ℚ)) (Nat.choose_mul_succ_eq r k)
  push_cast [Nat.cast_sub hk] at h1 h2
  have hb1 := coefficient_le (r+1) (k+1)
  have hb2 := coefficient_le (r+1) k
  have hp1 := mul_le_mul_of_nonneg_right hb1
    (show 0 ≤ (k:ℚ)+1 by positivity)
  have hp2 := mul_le_mul_of_nonneg_right hb2
    (show 0 ≤ (r:ℚ)+1-k by
      have h : (k:ℚ) ≤ r+1 := by exact_mod_cast hk
      linarith)
  change 2*((r:ℚ)+1)*(r.choose k:ℚ) ≤ _ 
  nlinarith only [h1,h2,hp1,hp2]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def central_power (r j : ℕ) :
    (2:ℚ)^j*((r:ℚ)+1)*M r ≤ ((r+j:ℕ)+1)*M (r+j) := by
  induction j with
  | zero => simp only [add_zero,one_mul,pow_zero]; exact le_rfl
  | succ j ih =>
    have hs := central_growth (r+j)
    have hh := mul_le_mul_of_nonneg_left ih (by norm_num only : (0:ℚ) ≤ 2)
    calc
      _ = 2*((2:ℚ)^j*((r:ℚ)+1)*M r) := by rw [pow_succ]; ring
      _ ≤ 2*(((r+j:ℕ)+1)*M (r+j)) := hh
      _ ≤ ((r+j:ℕ)+2)*M (r+j+1) := by
        convert hs using 1 <;> push_cast <;> ring
      _ = _ := by
        rw [show r+j+1 = r+(j+1) by omega]
        push_cast
        ring


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def central_global (N j : ℕ) (hj : j ≤ N) :
    (2:ℚ)^j*M (N-j) ≤ ((j:ℚ)+1)*M N := by
  let r := N-j
  have he : r+j = N := by dsimp [r]; omega
  have hp := central_power r j
  rw [he] at hp
  push_cast at hp
  have hcN : N+1 ≤ (j+1)*(r+1) := by
    have hh : 0 ≤ r*j := Nat.zero_le _
    nlinarith only [he,hh]
  have hc : (N:ℚ)+1 ≤ ((j:ℚ)+1)*((r:ℚ)+1) := by exact_mod_cast hcN
  have hh := mul_le_mul_of_nonneg_right hc (M_nonneg N)
  apply (mul_le_mul_iff_of_pos_right (show 0 < (r:ℚ)+1 by positivity)).mp
  change 2^j*M r*((r:ℚ)+1) ≤ _
  nlinarith only [hp,hh]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def central_small (m j : ℕ) (hm : 151 ≤ m) (hj : j ≤ 15) :
    (2:ℚ)^j*M (2*m-j) ≤ (17/16)*M (2*m) := by
  let r := 2*m-j
  have he : r+j = 2*m := by dsimp [r]; omega
  have hp := central_power r j
  rw [he] at hp
  push_cast at hp
  have hcN : 16*(2*m+1) ≤ 17*(r+1) := by dsimp [r]; omega
  have hc : 16*(2*(m:ℚ)+1) ≤ 17*((r:ℚ)+1) := by exact_mod_cast hcN
  have hh := mul_le_mul_of_nonneg_right hc (M_nonneg (2*m))
  apply (mul_le_mul_iff_of_pos_right (show 0 < (r:ℚ)+1 by positivity)).mp
  change 2^j*M r*((r:ℚ)+1) ≤ _
  nlinarith only [hp,hh]



end M6BinomialBounds


namespace M6MiddleNegative

open Finset M6Pascal M6EvenMiddle M6EvenMiddleCut M6MiddleCap M6MiddleFixedAtoms
  M6MiddleWindow M6MiddleCoarse M6BinomialBounds


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def rowHead_add_bound (r s u : ℕ) :
    rowHead r (s+u) ≤ rowHead r s+u*r.choose (r/2) := by
  induction u with
  | zero => simp only [add_zero,zero_mul]; exact le_rfl
  | succ u ih =>
    have hb := Nat.choose_le_middle (s+u+1) r
    rw [show s+(u+1) = s+u+1 by omega,rowHead_succ]
    nlinarith only [ih,hb]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def rowHead_diff_bound (r s t : ℕ) :
    rowHead r t ≤ rowHead r s+(t-s)*r.choose (r/2) := by
  by_cases h : s ≤ t
  · have hs := rowHead_add_bound r s (t-s)
    rwa [show s+(t-s) = t by omega] at hs
  · have ht : t ≤ s := by omega
    have hh := M6EvenMiddleCut.head_mono r t s ht
    simpa only [Nat.sub_eq_zero_of_le ht,zero_mul,add_zero] using hh


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def gap_le_width (r t : ℕ) (hr : 1 ≤ r) (ht : t ≤ r-1) (w : ℚ)
    (hw : 0 ≤ w) (hwidth : 2*(t:ℚ)-r+1 ≤ w) :
    gap r t ≤ w*M6BinomialBounds.M r := by
  let h := r-t-1
  rw [M6MiddleWindow.gap_complement r t hr ht]
  change (rowHead r t:ℚ)-(rowHead r h:ℚ) ≤ _
  have hbN := rowHead_diff_bound r h t
  have hb : (rowHead r t:ℚ) ≤ (rowHead r h:ℚ)+((t-h:ℕ):ℚ)*M6BinomialBounds.M r := by
    unfold M6BinomialBounds.M
    exact_mod_cast hbN
  by_cases hh : h ≤ t
  · have heN : t-h+r = 2*t+1 := by dsimp [h] at *; omega
    have he : ((t-h:ℕ):ℚ)+(r:ℚ) = 2*t+1 := by exact_mod_cast heN
    have hm := mul_le_mul_of_nonneg_right hwidth (M6BinomialBounds.M_nonneg r)
    have hd : ((t-h:ℕ):ℚ) = 2*(t:ℚ)-r+1 := by linarith
    rw [hd] at hb
    linarith only [hb,hm]
  · rw [show t-h = 0 by omega] at hb
    norm_num only [Nat.cast_zero,zero_mul,add_zero] at hb
    have hh := mul_nonneg hw (M6BinomialBounds.M_nonneg r)
    linarith only [hb,hh]



noncomputable def negativeGap (m j : ℕ) : ℚ :=
  gap (2*m-j) (height 5 2 (12*(m:ℤ)-7) (2*m-j))


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def middle_eq (m : ℕ) : M (2*m)=C m := by
  unfold M C
  rw [show 2*m/2=m by omega]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def negative_row_upper (m j : ℕ) (hm : 151 ≤ m) (hj : 2 ≤ j) (hN : j ≤ 2*m) :
    negativeGap m j ≤ (6*(j:ℚ)-6)*M (2*m-j) := by
  let r := 2*m-j
  let t := height 5 2 (12*(m:ℤ)-7) r
  have ht : t ≤ r-1 := height_le _ _ _ _
  have hw : 0 ≤ 6*(j:ℚ)-6 := by
    have hjQ : (2:ℚ) ≤ j := by exact_mod_cast hj
    linarith only [hjQ]
  change gap r t ≤ _
  by_cases hr0 : r=0
  · have ht0 : t=0 := by omega
    have hz : gap r t=0 := by rw [hr0,ht0]; decide +kernel
    rw [hz]
    exact mul_nonneg hw (M_nonneg _)
  · have hr : 1 ≤ r := by omega
    apply gap_le_width r t hr ht _ hw
    by_cases ht0 : t=0
    · rw [ht0]
      norm_num only [Nat.cast_zero,mul_zero,zero_sub,zero_add]
      have hrQ : (1:ℚ) ≤ r := by exact_mod_cast hr
      linarith only [hrQ,hw]
    · have htpos : 0 < t := by omega
      have htr : t < r := by omega
      have hs := (height_score r t htpos htr 5 2 (12*(m:ℤ)-7)
        (by decide +kernel : (0:ℤ) < 2)).mpr (le_refl t)
      have hrow : (r:ℤ)+(j:ℤ)=2*(m:ℤ) := by
        exact_mod_cast (show r+j=2*m by dsimp [r]; omega)
      have hh : 2*(t:ℤ)-r+1 ≤ 6*j-6 := by omega
      exact_mod_cast hh


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def negative_scaled_small (m j : ℕ) (hm : 151 ≤ m) (hj : 2 ≤ j) (hsmall : j ≤ 15) :
    (2:ℚ)^j*negativeGap m j ≤ (6*(j:ℚ)-6)*(17/16)*C m := by
  have hN : j ≤ 2*m := by omega
  have hrow := negative_row_upper m j hm hj hN
  have hpow := mul_le_mul_of_nonneg_left hrow (by positivity : (0:ℚ) ≤ 2^j)
  have hc := central_small m j hm hsmall
  rw [middle_eq] at hc
  have hw : 0 ≤ 6*(j:ℚ)-6 := by
    have hjQ : (2:ℚ) ≤ j := by exact_mod_cast hj
    linarith only [hjQ]
  have hcent := mul_le_mul_of_nonneg_left hc hw
  nlinarith only [hpow,hcent]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def negative_scaled_global (m j : ℕ) (hm : 151 ≤ m) (hj : 2 ≤ j) (hN : j ≤ 2*m) :
    (2:ℚ)^j*negativeGap m j ≤ 6*((j:ℚ)^2-1)*C m := by
  have hrow := negative_row_upper m j hm hj hN
  have hpow := mul_le_mul_of_nonneg_left hrow (by positivity : (0:ℚ) ≤ 2^j)
  have hc := central_global (2*m) j hN
  rw [middle_eq] at hc
  have hw : 0 ≤ 6*(j:ℚ)-6 := by
    have hjQ : (2:ℚ) ≤ j := by exact_mod_cast hj
    linarith only [hjQ]
  have hcent := mul_le_mul_of_nonneg_left hc hw
  nlinarith only [hpow,hcent]


end M6MiddleNegative


namespace M6MiddleNegative

open Finset

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def linear_geometric_bound (L N : ℕ) :
    (∑ i ∈ range N, (((L+i:ℕ):ℚ)-1)/(2:ℚ)^(L+i)) ≤
      2*(L:ℚ)/(2:ℚ)^L := by
  apply M6MiddleCap.finite_upper (fun j => (j:ℚ)-1) (fun j => 2*(j:ℚ))
  · intro j
    push_cast
    ring
  · positivity


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def quadratic_geometric_bound (L N : ℕ) :
    (∑ i ∈ range N, (((L+i:ℕ):ℚ)^2-1)/(2:ℚ)^(L+i)) ≤
      (2*(L:ℚ)^2+4*L+4)/(2:ℚ)^L := by
  apply M6MiddleCap.finite_upper (fun j => (j:ℚ)^2-1)
    (fun j => 2*(j:ℚ)^2+4*j+4)
  · intro j
    push_cast
    ring
  · positivity



end M6MiddleNegative


namespace M6MiddleNegative

open Finset M6Pascal M6EvenMiddle M6EvenMiddleCut M6MiddleCap M6MiddleFixedAtoms
  M6MiddleWindow M6MiddleCoarse M6BinomialBounds


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def negative_zero (m : ℕ) (hm : 151 ≤ m) :
    (m:ℚ)*negativeGap m 0 ≤ (-7*(m:ℚ)+28)*C m := by
  have ht : height 5 2 (12*(m:ℤ)-7) (2*m)=m-4 := by unfold height; omega
  unfold negativeGap
  rw [Nat.sub_zero,ht]
  have h0 := baseline_zero m (by omega)
  change gap (2*m) (m-3)= -C m-2*B (2*m) (m-1)-2*B (2*m) (m-2) at h0
  have hs := gap_shift (2*m) (m-4) 1
  simp only [show Icc 1 1=({1}:Finset ℕ) by decide +kernel,sum_singleton] at hs
  rw [show m-4+1=m-3 by omega] at hs
  change gap (2*m) (m-3)=gap (2*m) (m-4)+2*B (2*m) (m-3) at hs
  have hg : gap (2*m) (m-4)= -C m-2*B (2*m) (m-1)-
      2*B (2*m) (m-2)-2*B (2*m) (m-3) := by linarith only [h0,hs]
  have he1 : B (2*m) (m-1)=B (2*m) (m+1) := by
    unfold B
    exact_mod_cast (M6MiddleFixedAtoms.central_minus m 1 (by omega))
  have he2 : B (2*m) (m-2)=B (2*m) (m+2) := by
    unfold B
    exact_mod_cast (M6MiddleFixedAtoms.central_minus m 2 (by omega))
  have he3 : B (2*m) (m-3)=B (2*m) (m+3) := by
    unfold B
    exact_mod_cast (M6MiddleFixedAtoms.central_minus m 3 (by omega))
  have h1 := central_loss m 1 (by omega)
  have h2 := central_loss m 2 (by omega)
  have h3 := central_loss m 3 (by omega)
  rw [←he1] at h1
  rw [←he2] at h2
  rw [←he3] at h3
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at h1 h2 h3
  rw [hg]
  nlinarith only [h1,h2,h3]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def negative_one (m : ℕ) (hm : 151 ≤ m) : negativeGap m 1=0 := by
  have hn : height 5 2 (12*(m:ℤ)-7) (2*m-1)=m-1 := by unfold height; omega
  have hp : height 5 3 (13*(m:ℤ)-6) (2*m-1)=m-1 := by unfold height; omega
  have he := M6MiddleEndpoint.endpoint_one m hm
  unfold M6MiddleEndpoint.endpointGap at he
  rw [hp] at he
  unfold negativeGap
  rw [hn]
  exact he


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def negative_early (m : ℕ) (hm : 151 ≤ m) :
    (∑ i ∈ range 14, negativeGap m (i+2)) ≤ (51/8)*C m := by
  have hgeom : (∑ i ∈ range 14, (((2+i:ℕ):ℚ)-1)/(2:ℚ)^(2+i)) ≤ 1 :=
    (linear_geometric_bound 2 14).trans (by norm_num only)
  calc
    _ ≤ ∑ i ∈ range 14, (6*(17/16)*C m)*(((i+2:ℕ):ℚ)-1)/(2:ℚ)^(i+2) := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      have h := negative_scaled_small m (i+2) hm (by omega) (by omega)
      apply (le_div_iff₀ (show (0:ℚ) < 2^(i+2) by positivity)).mpr
      nlinarith only [h]
    _ = (6*(17/16)*C m)*
        (∑ i ∈ range 14, (((2+i:ℕ):ℚ)-1)/(2:ℚ)^(2+i)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [show i+2=2+i by omega]
      ring
    _ ≤ (51/8)*C m := by
      have h := mul_le_mul_of_nonneg_left hgeom
        (by unfold C; positivity : (0:ℚ) ≤ 6*(17/16)*C m)
      nlinarith only [h]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def negative_tail (m : ℕ) (hm : 151 ≤ m) :
    (∑ i ∈ range (2*m-15), negativeGap m (i+16)) ≤ (1/16)*C m := by
  have hgeom : (∑ i ∈ range (2*m-15),
      (((16+i:ℕ):ℚ)^2-1)/(2:ℚ)^(16+i)) ≤ 1/96 :=
    (quadratic_geometric_bound 16 (2*m-15)).trans (by norm_num only)
  calc
    _ ≤ ∑ i ∈ range (2*m-15), (6*C m)*(((i+16:ℕ):ℚ)^2-1)/(2:ℚ)^(i+16) := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      have h := negative_scaled_global m (i+16) hm (by omega) (by omega)
      apply (le_div_iff₀ (show (0:ℚ) < 2^(i+16) by positivity)).mpr
      nlinarith only [h]
    _ = (6*C m)*(∑ i ∈ range (2*m-15),
        (((16+i:ℕ):ℚ)^2-1)/(2:ℚ)^(16+i)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [show i+16=16+i by omega]
      ring
    _ ≤ (1/16)*C m := by
      have h := mul_le_mul_of_nonneg_left hgeom
        (by unfold C; positivity : (0:ℚ) ≤ 6*C m)
      nlinarith only [h]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def negative_total (m : ℕ) (hm : 151 ≤ m) :
    (∑ j ∈ range (2*m+1), negativeGap m j) < 0 := by
  have hs16 : (∑ j ∈ range 16, negativeGap m j) =
      negativeGap m 0+negativeGap m 1+
        ∑ i ∈ range 14, negativeGap m (i+2) := by
    conv_lhs => change ∑ j ∈ range (2+14), negativeGap m j
    rw [sum_range_add]
    norm_num only [sum_range_succ,sum_range_zero,zero_add]
  have hsplit : (∑ j ∈ range (2*m+1), negativeGap m j) =
      negativeGap m 0+negativeGap m 1+
        (∑ i ∈ range 14, negativeGap m (i+2))+
        ∑ i ∈ range (2*m-15), negativeGap m (i+16) := by
    conv_lhs => rw [show 2*m+1=16+(2*m-15) by omega]
    rw [sum_range_add,hs16]
    congr 1
    apply sum_congr rfl
    intro i hi
    congr 1
    omega
  have ha := negative_early m hm
  have ht := negative_tail m hm
  have h1 := negative_one m hm
  have hb : (∑ j ∈ range (2*m+1), negativeGap m j) ≤
      negativeGap m 0+(103/16)*C m := by
    rw [hsplit]
    nlinarith only [ha,ht,h1]
  have hscale := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m : (0:ℚ) ≤ m)
  have htop := negative_zero m hm
  have hfinal : 16*(m:ℚ)*(∑ j ∈ range (2*m+1), negativeGap m j) ≤
      (448-9*(m:ℚ))*C m := by nlinarith only [hscale,htop]
  have hmQ : (151:ℚ) ≤ m := by exact_mod_cast hm
  have hc : 0 < C m := by rw [←middle_eq]; exact M_pos _
  have hn : (448-9*(m:ℚ))*C m < 0 :=
    mul_neg_of_neg_of_pos (by linarith only [hmQ]) hc
  by_contra h
  have hmult := mul_nonneg (show (0:ℚ) ≤ 16*(m:ℚ) by positivity) (le_of_not_gt h)
  nlinarith only [hfinal,hn,hmult]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def negative_cut (m : ℕ) (hm : 151 ≤ m) :
    2*(lower (2*m) 5 2 (12*(m:ℤ)-7):ℚ)-(triangle (2*m):ℚ) < 0 := by
  rw [gap_sum (2*m) 5 2 (12*(m:ℤ)-7) (by decide +kernel : (0:ℤ) < 2)]
  have hr := sum_range_reflect
    (fun r => gap r (height 5 2 (12*(m:ℤ)-7) r)) (2*m+1)
  have he : (∑ r ∈ range (2*m+1), gap r (height 5 2 (12*(m:ℤ)-7) r)) =
      ∑ j ∈ range (2*m+1), negativeGap m j := by
    simpa only [Nat.add_sub_cancel,negativeGap] using hr.symm
  rw [he]
  exact negative_total m hm


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def negative_lower_mono (m : ℕ) (a b d : ℤ) (hb : 0 < b)
    (ha : 2*a ≤ 5*b) (hd : d < 2*(m:ℤ)*a+b*((m:ℤ)-3)) :
    lower (2*m) a b d ≤ lower (2*m) 5 2 (12*(m:ℤ)-7) := by
  unfold lower
  apply sum_le_sum_of_subset
  intro p hp
  obtain ⟨hpos,hscore⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hpos,?_⟩
  have hpos' := hpos
  simp only [positions,mem_filter,mem_product,mem_range] at hpos'
  have hr : (p.1:ℤ) ≤ 2*(m:ℤ) := by omega
  have h0 : 0 ≤ (5*b-2*a)*(2*(m:ℤ)-p.1) :=
    mul_nonneg (by linarith only [ha]) (by linarith only [hr])
  have hprod : b*(5*(p.1:ℤ)+2*p.2-12*(m:ℤ)+6) < 0 := by
    nlinarith only [h0,hscore,hd]
  have hcoef : 5*(p.1:ℤ)+2*p.2-12*(m:ℤ)+6 < 0 := by
    by_contra h
    have hn := mul_nonneg hb.le (le_of_not_gt h)
    linarith only [hprod,hn]
  omega


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def below_lower_pivot (m : ℕ) (hm : 151 ≤ m) (a b d : ℤ) (hb : 0 < b)
    (ha : 2*a ≤ 5*b) (hd : d < 2*(m:ℤ)*a+b*((m:ℤ)-3)) :
    upper (2*m) a b d ≠ lower (2*m) a b d := by
  intro heq
  have hz := balance_zero (2*m) a b d hb heq
  have h0 : 2*(lower (2*m) a b d:ℚ)-(triangle (2*m):ℚ)=0 := by
    rw [gap_sum (2*m) a b d hb]
    exact hz
  have hmN := negative_lower_mono m a b d hb ha hd
  have hmQ : (lower (2*m) a b d:ℚ) ≤ lower (2*m) 5 2 (12*(m:ℤ)-7) := by
    exact_mod_cast hmN
  have hn := negative_cut m hm
  nlinarith only [h0,hmQ,hn]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def balanced_pivot (m : ℕ) (hm : 151 ≤ m) (a b d : ℤ) (hb : 0 < b)
    (ha0 : 2*b < a) (ha1 : 2*a < 5*b)
    (heq : upper (2*m) a b d=lower (2*m) a b d) :
    2*(m:ℤ)*a+b*((m:ℤ)-3) ≤ d ∧ d < 2*(m:ℤ)*a+b*((m:ℤ)-2) := by
  constructor
  · by_contra h
    exact below_lower_pivot m hm a b d hb ha1.le (by omega) heq
  · by_contra h
    exact M6MiddleEndpoint.above_pivot m hm a b d hb
      (by linarith only [hb,ha0]) (by omega) heq


end M6MiddleNegative


namespace M6EvenLevels


noncomputable def level (c w : ℤ) : ℕ := ((w-1)/c).toNat+1


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def level_pos (c w : ℤ) : 0 < level c w := by unfold level; omega


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def level_le_iff (c w : ℤ) (hc : 0 < c) (hw : 0 < w) (j : ℕ) :
    level c w ≤ j ↔ w ≤ c*(j:ℤ) := by
  have hn : 0 ≤ (w-1)/c := Int.ediv_nonneg (by omega) hc.le
  have hd : (w-1)/c < (j:ℤ) ↔ w-1 < (j:ℤ)*c := by
    constructor
    · intro h
      by_contra! h'
      have hh := (Int.le_ediv_iff_mul_le hc).mpr h'
      omega
    · intro h
      by_contra! h'
      have hh := (Int.le_ediv_iff_mul_le hc).mp h'
      omega
  unfold level
  constructor
  · intro h
    have hj : (w-1)/c < (j:ℤ) := by omega
    have hh := hd.mp hj
    nlinarith only [hh]
  · intro h
    have hj : (w-1)/c < (j:ℤ) := hd.mpr (by nlinarith only [h])
    omega


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def level_spec (c w : ℤ) (hc : 0 < c) (hw : 0 < w) :
    c*((level c w:ℤ)-1) < w ∧ w ≤ c*(level c w:ℤ) := by
  have hp := level_pos c w
  have hu := (level_le_iff c w hc hw (level c w)).mp (le_refl _)
  have hl : ¬ w ≤ c*(level c w-1:ℕ) := by
    rw [← level_le_iff c w hc hw]
    omega
  have he : ((level c w-1:ℕ):ℤ) = (level c w:ℤ)-1 := by omega
  rw [he] at hl
  exact ⟨lt_of_not_ge hl,hu⟩


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def second_level_lower (b c d : ℤ) (hc : 0 < c) (hd0 : 0 ≤ d) (hdb : d < b) :
    2*level c (b-d) ≤ level c (2*b-d)+1 := by
  have h1 := level_spec c (b-d) hc (by omega)
  have h2 := level_spec c (2*b-d) hc (by omega)
  by_contra! h
  have hh : (level c (2*b-d):ℤ) ≤ 2*(level c (b-d):ℤ)-2 := by omega
  have hp := mul_le_mul_of_nonneg_left hh hc.le
  nlinarith only [h1.1,h2.2,hp,hd0]


end M6EvenLevels

namespace M6EvenLevels


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def level_weight_positive (b d : ℤ) (hd0 : 0 ≤ d) (hdb : d < b)
    (q : ℕ) (hq : 1 ≤ q) : 0 < (q:ℤ)*b-d := by
  have hqI : (1:ℤ) ≤ q := by exact_mod_cast hq
  have hp := mul_nonneg (show 0 ≤ (q:ℤ)-1 by omega) (show 0 ≤ b by omega)
  nlinarith only [hp,hdb]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def all_level_lower (b c d : ℤ) (hc : 0 < c)
    (hd0 : 0 ≤ d) (hdb : d < b) (q : ℕ) (hq : 1 ≤ q) :
    q*(level c (b-d)-1)+1 ≤ level c ((q:ℤ)*b-d) := by
  let J := level c (b-d)
  let L := level c ((q:ℤ)*b-d)
  have hJ := level_pos c (b-d)
  have h1 := level_spec c (b-d) hc (by omega)
  have hqspec := level_spec c ((q:ℤ)*b-d) hc (level_weight_positive b d hd0 hdb q hq)
  have hqI : (0:ℤ) < q := by exact_mod_cast (show 0 < q by omega)
  have hstrict := mul_pos hqI (sub_pos.mpr h1.1)
  have hd := mul_nonneg (show 0 ≤ (q:ℤ)-1 by omega) hd0
  by_contra! hh
  have hbadN : L ≤ q*(J-1) := by dsimp [J,L] at *; omega
  have hbadI : (L:ℤ) ≤ (q:ℤ)*((J-1:ℕ):ℤ) := by exact_mod_cast hbadN
  rw [show ((J-1:ℕ):ℤ) = (J:ℤ)-1 by dsimp [J]; omega] at hbadI
  have hbad := mul_le_mul_of_nonneg_left hbadI hc.le
  dsimp [J,L] at hbad
  nlinarith only [hstrict,hd,hqspec.2,hbad]


end M6EvenLevels


namespace M6Pascal

open Finset

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def rowHead_increment_form (r b t Q : ℕ) (hb : b ≤ t) (hQ : t ≤ b+Q) :
    rowHead r t = rowHead r b+
      ∑ q ∈ Icc 1 Q, if b+q ≤ t then r.choose (b+q) else 0 := by
  have hs : (Icc 1 Q).filter (fun q => b+q ≤ t) = Icc 1 (t-b) := by
    ext q
    simp only [mem_filter,mem_Icc]
    omega
  rw [← sum_filter,hs]
  have hh := rowHead_add_sum r b (t-b)
  rw [show b+(t-b) = t by omega] at hh
  exact hh



end M6Pascal


namespace M6MiddleExtras

open Finset M6Pascal M6EvenMiddle M6MiddleCap M6MiddleFixedAtoms M6EvenLevels M6EvenMiddleCut


noncomputable def cutD (m : ℕ) (a b e : ℤ) : ℤ :=
  a*(2*(m:ℤ))+b*((m:ℤ)-3)+e


noncomputable def tailLevel (a b e : ℤ) (q : ℕ) : ℕ :=
  level (a-2*b) ((q:ℤ)*b-e)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def terminal_score (m j q : ℕ) (hm : 3 ≤ m) (hj : j ≤ 2*m) (a b e : ℤ) :
    a*((2*m-j:ℕ):ℤ)+b*((m+2*j-3+q:ℕ):ℤ) ≤ cutD m a b e ↔
      (q:ℤ)*b-e ≤ (a-2*b)*(j:ℤ) := by
  unfold cutD
  push_cast [Nat.cast_sub hj,Nat.cast_sub (by omega : 3 ≤ m+2*j)]
  constructor <;> intro h <;> nlinarith only [h]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def tailLevel_lower (a b e : ℤ) (ha : 2*b < a)
    (he0 : 0 ≤ e) (heb : e < b) (q : ℕ) (hq : 1 ≤ q) :
    q*(tailLevel a b e 1-1)+1 ≤ tailLevel a b e q := by
  simpa only [tailLevel,Nat.cast_one,one_mul] using
    all_level_lower b (a-2*b) e (by omega) he0 heb q hq


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def row_extra_upper (m j : ℕ) (hm : 151 ≤ m) (hj : j ≤ 2*m)
    (a b e : ℤ) (hb : 0 < b) (ha : 2*b < a) (he0 : 0 ≤ e) (heb : e < b) :
    gap (2*m-j) (height a b (cutD m a b e) (2*m-j)) ≤ baseline m j+
      2*(∑ q ∈ Icc 1 (2*m+1), if tailLevel a b e q ≤ j then
        B (2*m-j) (m+2*j-3+q) else 0) := by
  let r := 2*m-j
  let b0 := m+2*j-3
  let t := height a b (cutD m a b e) r
  have hmax := height_le a b (cutD m a b e) r
  change t ≤ r-1 at hmax
  have hsum_nonneg : 0 ≤ ∑ q ∈ Icc 1 (2*m+1),
      if tailLevel a b e q ≤ j then B r (b0+q) else 0 := by
    apply sum_nonneg
    intro q hq
    split_ifs <;> first | exact (Nat.cast_nonneg _ : (0:ℚ) ≤ B r (b0+q)) | exact le_rfl
  by_cases hbt : b0 ≤ t
  · have hh := rowHead_increment_form r b0 t (2*m+1) hbt
      (by dsimp only [r,b0] at hmax ⊢; omega)
    have hhQ := congrArg (fun v : ℕ => (v:ℚ)) hh
    push_cast at hhQ
    have hsum :
        (∑ q ∈ Icc 1 (2*m+1), if b0+q ≤ t then B r (b0+q) else 0) ≤
        ∑ q ∈ Icc 1 (2*m+1), if tailLevel a b e q ≤ j then B r (b0+q) else 0 := by
      apply sum_le_sum
      intro q hq
      have hq0 := (mem_Icc.mp hq).1
      by_cases hqt : b0+q ≤ t
      · have hk0 : 0 < b0+q := by dsimp only [b0]; omega
        have hkr : b0+q < r := by omega
        have hs := (height_score r (b0+q) hk0 hkr a b (cutD m a b e) hb).mpr hqt
        have hscore := (terminal_score m j q (by omega) hj a b e).mp hs
        have hlevel : tailLevel a b e q ≤ j :=
          (level_le_iff (a-2*b) ((q:ℤ)*b-e) (by omega)
            (level_weight_positive b e he0 heb q hq0) j).mpr hscore
        rw [if_pos hqt,if_pos hlevel]
      · rw [if_neg hqt]
        split_ifs <;> first | exact (Nat.cast_nonneg _ : (0:ℚ) ≤ B r (b0+q)) | exact le_rfl
    change gap r t ≤ gap r b0+2*_
    unfold gap
    change (rowHead r t:ℚ)=(rowHead r b0:ℚ)+
      ∑ q ∈ Icc 1 (2*m+1), if b0+q ≤ t then B r (b0+q) else 0 at hhQ
    linarith only [hhQ,hsum]
  · have hmono := head_mono r t b0 (by omega)
    have hmonoQ : (rowHead r t:ℚ) ≤ rowHead r b0 := by exact_mod_cast hmono
    change gap r t ≤ gap r b0+2*_
    unfold gap
    linarith only [hmonoQ,hsum_nonneg]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def row_extra_cap (m j : ℕ) (hm : 151 ≤ m) (hj : j ≤ 2*m)
    (a b e : ℤ) (hb : 0 < b) (ha : 2*b < a) (he0 : 0 ≤ e) (heb : e < b) :
    gap (2*m-j) (height a b (cutD m a b e) (2*m-j))-baseline m j ≤
      ∑ q ∈ Icc 1 (2*m+1), if tailLevel a b e q ≤ j then 2*C m/(2:ℚ)^j else 0 := by
  have hu := row_extra_upper m j hm hj a b e hb ha he0 heb
  have hcoeff :
      (∑ q ∈ Icc 1 (2*m+1), if tailLevel a b e q ≤ j then
        B (2*m-j) (m+2*j-3+q) else 0) ≤
      ∑ q ∈ Icc 1 (2*m+1), if tailLevel a b e q ≤ j then C m/(2:ℚ)^j else 0 := by
    apply sum_le_sum
    intro q hq
    by_cases hlev : tailLevel a b e q ≤ j
    · rw [if_pos hlev,if_pos hlev]
      have hpos := level_pos (a-2*b) ((q:ℤ)*b-e)
      have hj0 : 1 ≤ j := by change 0 < tailLevel a b e q at hpos; omega
      have hq0 := (mem_Icc.mp hq).1
      have hc := power_cap m j (m+2*j-3+q) hj (by omega)
      apply (le_div_iff₀ (show (0:ℚ)< 2^j by positivity)).mpr
      nlinarith only [hc]
    · rw [if_neg hlev,if_neg hlev]
  calc
    _ ≤ 2*(∑ q ∈ Icc 1 (2*m+1), if tailLevel a b e q ≤ j then
        B (2*m-j) (m+2*j-3+q) else 0) := by linarith only [hu]
    _ ≤ 2*(∑ q ∈ Icc 1 (2*m+1), if tailLevel a b e q ≤ j then C m/(2:ℚ)^j else 0) :=
      mul_le_mul_of_nonneg_left hcoeff (by norm_num only)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro q hq
      split_ifs <;> ring


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def filtered_range_tail (f : ℕ → ℚ) (L K : ℕ) :
    (∑ j ∈ range (K+1), if L ≤ j then f j else 0) =
      ∑ i ∈ range (K+1-L), f (L+i) := by
  by_cases hL : L ≤ K+1
  · have hz : (∑ j ∈ range L, if L ≤ j then f j else 0)=0 := by
      apply sum_eq_zero
      intro j hj
      rw [if_neg (by have hh := mem_range.mp hj; omega : ¬ L ≤ j)]
    conv_lhs => rw [show K+1=L+(K+1-L) by omega,sum_range_add]
    rw [hz,zero_add]
    apply sum_congr rfl
    intro i hi
    rw [if_pos (by omega : L ≤ L+i)]
  · rw [show K+1-L=0 by omega,sum_range_zero]
    apply sum_eq_zero
    intro j hj
    rw [if_neg (by have hh := mem_range.mp hj; omega : ¬ L ≤ j)]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def geometric_four (N : ℕ) :
    (∑ i ∈ range N, (1:ℚ)/4^i) ≤ 4/3 := by
  have he : (∑ i ∈ range N, (1:ℚ)/4^i)=
      (4/3)*(1-1/(4:ℚ)^N) := by
    induction N with
    | zero => norm_num only [sum_range_zero,pow_zero,div_one,sub_self,mul_zero]
    | succ N ih =>
      rw [sum_range_succ,ih,pow_succ]
      ring
  rw [he]
  have hp : (0:ℚ) ≤ 1/(4:ℚ)^N := by positivity
  linarith only [hp]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def levels_geometric (a b e : ℤ) (ha : 2*b < a)
    (he0 : 0 ≤ e) (heb : e < b) (hJ : 3 ≤ tailLevel a b e 1) (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, (1:ℚ)/(2:ℚ)^(tailLevel a b e q)) ≤
      (4/3)/(2:ℚ)^(tailLevel a b e 1) := by
  let J := tailLevel a b e 1
  have hpJ : (0:ℚ)< 2^J := by positivity
  have hsum : (∑ q ∈ Icc 1 Q, (1:ℚ)/(2:ℚ)^(tailLevel a b e q)) =
      ∑ i ∈ range Q, (1:ℚ)/(2:ℚ)^(tailLevel a b e (i+1)) := by
    induction Q with
    | zero =>
      simp only [Icc_eq_empty_of_lt (by omega : (0:ℕ)< 1),sum_empty,sum_range_zero]
    | succ Q ih =>
      have hset : Icc 1 (Q+1)=insert (Q+1) (Icc 1 Q) := by
        ext q
        simp only [mem_Icc,mem_insert]
        omega
      have hnot : Q+1 ∉ Icc 1 Q := by simp only [mem_Icc];omega
      rw [hset,sum_insert hnot,ih,sum_range_succ]
      exact add_comm _ _
  rw [hsum]
  calc
    _ ≤ ∑ i ∈ range Q, (1:ℚ)/(2:ℚ)^(J+2*i) := by
      apply sum_le_sum
      intro i hi
      have h := tailLevel_lower a b e ha he0 heb (i+1) (by omega)
      have hprod := Nat.mul_le_mul_left i (show 2 ≤ J-1 by dsimp only [J]; omega)
      have hl : J+2*i ≤ tailLevel a b e (i+1) := by
        change (i+1)*(J-1)+1 ≤ _ at h
        have hident : (i+1)*(J-1)+1=J+i*(J-1) := by
          rw [Nat.add_mul,Nat.one_mul]
          have hJ0 : 1 ≤ J := by dsimp only [J]; omega
          omega
        rw [hident] at h
        nlinarith only [h,hprod]
      have hpow : (2:ℚ)^(J+2*i) ≤ 2^(tailLevel a b e (i+1)) :=
        pow_le_pow_right₀ (by norm_num only) hl
      exact one_div_le_one_div_of_le (by positivity) hpow
    _ = (1/(2:ℚ)^J)*(∑ i ∈ range Q, (1:ℚ)/4^i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [pow_add,pow_mul]
      norm_num only [show (2:ℚ)^2=4 by norm_num only]
      ring
    _ ≤ (1/(2:ℚ)^J)*(4/3) :=
      mul_le_mul_of_nonneg_left (geometric_four Q) (by positivity)
    _ = _ := by dsimp only [J]; ring


end M6MiddleExtras


namespace M6MiddleExtras

open Finset M6Pascal M6EvenMiddle M6MiddleCap M6MiddleFixedAtoms M6EvenMiddleCut


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def one_level_cap (m L : ℕ) :
    (∑ j ∈ range (2*m+1), if L ≤ j then 2*C m/(2:ℚ)^j else 0) ≤
      4*C m/(2:ℚ)^L := by
  have hgeom :
      (∑ j ∈ range (2*m+1), if L ≤ j then (1:ℚ)/(2:ℚ)^j else 0) ≤
        2/(2:ℚ)^L := by
    rw [filtered_range_tail]
    exact finite_upper (fun _ => (1:ℚ)) (fun _ => (2:ℚ))
      (fun _ => by norm_num only) L (2*m+1-L) (by norm_num only)
  have hf :
      (∑ j ∈ range (2*m+1), if L ≤ j then 2*C m/(2:ℚ)^j else 0)=
        2*C m*(∑ j ∈ range (2*m+1), if L ≤ j then (1:ℚ)/(2:ℚ)^j else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    split_ifs <;> ring
  rw [hf]
  have h := mul_le_mul_of_nonneg_left hgeom
    (by unfold C; positivity : (0:ℚ) ≤ 2*C m)
  calc
    _ ≤ 2*C m*(2/(2:ℚ)^L) := h
    _ = _ := by ring


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def total_extra_cap (m : ℕ) (hm : 151 ≤ m)
    (a b e : ℤ) (hb : 0 < b) (ha : 2*b < a) (he0 : 0 ≤ e) (heb : e < b) :
    (∑ j ∈ range (2*m+1),
      gap (2*m-j) (height a b (cutD m a b e) (2*m-j)))-
      (∑ j ∈ range (2*m+1), baseline m j) ≤
        4*C m*(∑ q ∈ Icc 1 (2*m+1), (1:ℚ)/(2:ℚ)^(tailLevel a b e q)) := by
  rw [←sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range (2*m+1), ∑ q ∈ Icc 1 (2*m+1),
        if tailLevel a b e q ≤ j then 2*C m/(2:ℚ)^j else 0 := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      exact row_extra_cap m j hm (by omega) a b e hb ha he0 heb
    _ = ∑ q ∈ Icc 1 (2*m+1), ∑ j ∈ range (2*m+1),
        if tailLevel a b e q ≤ j then 2*C m/(2:ℚ)^j else 0 := sum_comm
    _ ≤ ∑ q ∈ Icc 1 (2*m+1), 4*C m/(2:ℚ)^(tailLevel a b e q) := by
      apply sum_le_sum
      intro q hq
      exact one_level_cap m (tailLevel a b e q)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro q hq
      ring


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def balance_size (m : ℕ) (hm : 151 ≤ m)
    (a b e : ℤ) (hb : 0 < b) (ha : 2*b < a) (he0 : 0 ≤ e) (heb : e < b)
    (hJ : 3 ≤ tailLevel a b e 1)
    (heq : upper (2*m) a b (cutD m a b e)=lower (2*m) a b (cutD m a b e)) :
    15*2^(tailLevel a b e 1) ≤ 16*m := by
  let J := tailLevel a b e 1
  have hzero := balance_zero (2*m) a b (cutD m a b e) hb heq
  have hr := sum_range_reflect
    (fun r => gap r (height a b (cutD m a b e) r)) (2*m+1)
  have hzr : (∑ j ∈ range (2*m+1),
      gap (2*m-j) (height a b (cutD m a b e) (2*m-j)))=0 := by
    have hh : (∑ j ∈ range (2*m+1),
        gap (2*m-j) (height a b (cutD m a b e) (2*m-j)))=
        ∑ r ∈ range (2*m+1), gap r (height a b (cutD m a b e) r) := by
      simpa only [Nat.add_sub_cancel] using hr
    rw [hh]
    exact hzero
  have hbase := baseline_full_conditional m hm (early_bound m hm)
  have hd := total_extra_cap m hm a b e hb ha he0 heb
  rw [hzr,zero_sub] at hd
  have hlevels := levels_geometric a b e ha he0 heb hJ (2*m+1)
  have hl := mul_le_mul_of_nonneg_left hlevels
    (by unfold C; positivity : (0:ℚ) ≤ 4*C m)
  have hcoarse : 5*C m/(m:ℚ) ≤ ((16/3)*C m)/(2:ℚ)^J := by
    calc
      _ = -(C m*(-5/(m:ℚ))) := by ring
      _ ≤ -(∑ j ∈ range (2*m+1),baseline m j) := neg_le_neg hbase
      _ ≤ 4*C m*(∑ q ∈ Icc 1 (2*m+1),(1:ℚ)/(2:ℚ)^(tailLevel a b e q)) := hd
      _ ≤ 4*C m*((4/3)/(2:ℚ)^(tailLevel a b e 1)) := hl
      _ = _ := by dsimp only [J]; ring
  have hmp : (0:ℚ)< m := by exact_mod_cast (show 0< m by omega)
  have hp : (0:ℚ)< 2^J := by positivity
  have hcross := (div_le_div_iff₀ hmp hp).mp hcoarse
  have hc : (0:ℚ)< C m := by
    unfold C
    exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega)
  have hQ : 15*(2:ℚ)^J ≤ 16*(m:ℚ) := by
    apply (mul_le_mul_iff_of_pos_right hc).mp
    nlinarith only [hcross]
  change 15*2^J ≤ 16*m
  exact_mod_cast hQ


end M6MiddleExtras



namespace M6MiddleRatio


def B (r k : ℕ) : ℚ := r.choose k

def C (m : ℕ) : ℚ := B (2*m) m


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def B_nonneg (r k : ℕ) : 0 ≤ B r k := by
  exact Nat.cast_nonneg _


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def C_pos (m : ℕ) : 0 < C m := by
  unfold C B
  exact_mod_cast (Nat.choose_pos (by omega : m ≤ 2*m))


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def two_step (r k : ℕ) (hk : k ≤ r) :
    B (r+2) (k+1) * ((k:ℚ)+1) * ((r:ℚ)-k+1) =
      B r k * ((r:ℚ)+1) * ((r:ℚ)+2) := by
  have hx := congrArg (fun v : ℕ => (v:ℚ)) (Nat.add_one_mul_choose_eq r k)
  have hy := congrArg (fun v : ℕ => (v:ℚ)) (Nat.choose_mul_succ_eq (r+1) (k+1))
  push_cast [Nat.cast_sub (by omega : k+1 ≤ r+1+1)] at hx hy
  push_cast [Nat.cast_sub (by omega : k ≤ r+1)] at hy
  unfold B
  linear_combination -((k:ℚ)+1)*hy - ((r:ℚ)+2)*hx


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def central_step (m : ℕ) :
    C (m+1) * ((m:ℚ)+1) = 2*((m:ℚ)*2+1)*C m := by
  have h := two_step (2*m) m (by omega)
  have hc : 2*(m+1) = 2*m+2 := by omega
  change B (2*(m+1)) (m+1) * ((m:ℚ)+1) = _
  rw [hc]
  apply (mul_right_inj' (show (m:ℚ)+1 ≠ 0 by positivity)).mp
  dsimp [C]
  push_cast at h
  linear_combination h


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def outside_denominator (m r k : ℕ) (hr : r ≤ 2*m) (hm : m ≤ k) :
    ((k:ℚ)+1)*((r:ℚ)-k+1) ≤
      ((m:ℚ)+1)*((r:ℚ)-m+1) := by
  have hm' : (m:ℚ) ≤ k := by exact_mod_cast hm
  have hkm : 0 ≤ (k:ℚ)-m := by linarith
  have hmr : 0 ≤ (k:ℚ)+m-r := by
    have hm' : (m:ℚ) ≤ k := by exact_mod_cast hm
    have hr' : (r:ℚ) ≤ 2*m := by exact_mod_cast hr
    linarith
  nlinarith only [mul_nonneg hkm hmr]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def outer_coefficient (m r k : ℕ) (hr : r ≤ 2*m) (hm : m ≤ k) :
    2*(2*(m:ℚ)+1)*(((k:ℚ)+1)*((r:ℚ)-k+1)) ≤
      ((m:ℚ)+1)*((r:ℚ)+1)*((r:ℚ)+2) := by
  have hd := outside_denominator m r k hr hm
  have hj : 0 ≤ (2*(m:ℚ)-r)*(2*(m:ℚ)-r-1) := by
    rcases eq_or_lt_of_le hr with he | he
    · have he' : (r:ℚ) = 2*m := by exact_mod_cast he
      rw [he']
      norm_num
    · have he' : (r:ℚ)+1 ≤ 2*m := by exact_mod_cast he
      exact mul_nonneg (by linarith) (by linarith)
  have hp := mul_nonneg (show 0 ≤ (m:ℚ)+1 by positivity) hj
  have hd' := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*(2*(m:ℚ)+1) by positivity)
  nlinarith only [hp,hd']


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def outer_ratio_step (m r k : ℕ) (hr : r ≤ 2*m) (hm : m ≤ k)
    (hk : k ≤ r) :
    B r k / C m ≤ B (r+2) (k+1) / C (m+1) := by
  have ht := two_step r k hk
  have hc := central_step m
  have hp := outer_coefficient m r k hr hm
  have hd : 0 < ((m:ℚ)+1)*(((k:ℚ)+1)*((r:ℚ)-k+1)) := by
    have hkr : (k:ℚ) ≤ r := by exact_mod_cast hk
    positivity
  apply (div_le_div_iff₀ (C_pos m) (C_pos (m+1))).mpr
  apply (mul_le_mul_iff_of_pos_right hd).mp
  have hp' := mul_le_mul_of_nonneg_left hp (mul_nonneg (B_nonneg r k) (C_pos m).le)
  calc
    _ = B r k*C m*(2*(2*(m:ℚ)+1)*(((k:ℚ)+1)*((r:ℚ)-k+1))) := by
      linear_combination B r k*(((k:ℚ)+1)*((r:ℚ)-k+1))*hc
    _ ≤ B r k*C m*(((m:ℚ)+1)*((r:ℚ)+1)*((r:ℚ)+2)) := hp'
    _ = _ := by
      linear_combination -C m*((m:ℚ)+1)*ht



end M6MiddleRatio



namespace M6MiddleRatio


def W (m j h : ℕ) : ℚ := (2:ℚ)^j*B (2*m-j) (m+h)/C m


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def W_nonneg (m j h : ℕ) : 0 ≤ W m j h := by
  unfold W
  exact div_nonneg (mul_nonneg (by positivity) (B_nonneg _ _)) (C_pos m).le


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def W_mono_step (m j h : ℕ) (hm : 1 ≤ m) :
    W m j h ≤ W (m+1) j h := by
  let r := 2*m-j
  let k := m+h
  by_cases hk : k ≤ r
  · have hmk : m ≤ k := by dsimp only [k]; omega
    have hr : j ≤ 2*m := by
      by_contra! hh
      have hz : r=0 := by dsimp only [r]; omega
      dsimp only [k] at hk
      omega
    have hp := outer_ratio_step m r k (by dsimp only [r]; omega) hmk hk
    have hrow : 2*(m+1)-j=r+2 := by dsimp only [r]; omega
    have hcol : m+1+h=k+1 := by dsimp only [k]; omega
    unfold W
    rw [hrow,hcol]
    change 2^j*B r k/C m ≤ 2^j*B (r+2) (k+1)/C (m+1)
    simpa only [mul_div_assoc] using
      mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (2:ℚ)^j)
  · have hz : B r k=0 := by
      unfold B
      rw [Nat.choose_eq_zero_of_lt (by omega : r< k)]
      norm_num only [Nat.cast_zero]
    have ht : W m j h=0 := by change 2^j*B r k/C m=0;rw [hz];ring
    rw [ht]
    exact W_nonneg _ _ _


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def W_mono (m M j h : ℕ) (hm : 1 ≤ m) (hM : m ≤ M) :
    W m j h ≤ W M j h := by
  induction M,hM using Nat.le_induction with
  | base => exact le_rfl
  | succ M hM ih => exact ih.trans (W_mono_step M j h (by omega))


def T (m j s : ℕ) : ℚ := (2:ℚ)^j*B (2*m-j) (m+2*j-s)/C m


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def T_mono (m M j s : ℕ) (hm : 1 ≤ m) (hM : m ≤ M) (hs : s ≤ 2*j) :
    T m j s ≤ T M j s := by
  have h1 : m+2*j-s=m+(2*j-s) := by omega
  have h2 : M+2*j-s=M+(2*j-s) := by omega
  unfold T
  rw [h1,h2]
  exact W_mono m M j (2*j-s) hm hM


end M6MiddleRatio

namespace M6MiddleMonotonic

open M6MiddleFixedAtoms


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def early_step (x : ℚ) (hx : 151 ≤ x) : earlyScalar x ≤ earlyScalar (x+1) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hxm : 0 < 2*x-1 := by linarith only [hx]
  have hp : 0 ≤ 85*x^4-782*x^3+1127*x^2-382*x-648 := by
    have hy : 0 ≤ x-151 := by linarith only [hx]
    have he : 85*x^4-782*x^3+1127*x^2-382*x-648 =
      85*(x-151)^4+50558*(x-151)^3+11275391*(x-151)^2+
        1117452166*(x-151)+41523526800 := by ring
    rw [he]
    positivity
  have hd : 0 < 2*(x+1)*(x+2)*(x+3)*(x+4)*(2*x-1)*(2*x+1) := by positivity
  have he : earlyScalar (x+1)-earlyScalar x =
      (85*x^4-782*x^3+1127*x^2-382*x-648)/
        (2*(x+1)*(x+2)*(x+3)*(x+4)*(2*x-1)*(2*x+1)) := by
    unfold earlyScalar
    field_simp (disch := first | assumption | positivity |
      nlinarith only [hx,sq_nonneg (x-1)] | norm_num only)
    ring
  have hn : 0 ≤ earlyScalar (x+1)-earlyScalar x := by
    rw [he]
    exact div_nonneg hp hd.le
  exact sub_nonneg.mp hn


end M6MiddleMonotonic

namespace M6MiddleProfile

open Finset M6EvenMiddle M6MiddleFixedAtoms


noncomputable def atomValue (m j : ℕ) : ℚ :=
  (2*M6MiddleRatio.T m j 3+2*M6MiddleRatio.T m j 4+M6MiddleRatio.T m j 5)/(2:ℚ)^j


noncomputable def baseProfile (m K : ℕ) : ℚ :=
  earlyScalar (m:ℚ)-5/4+2*(∑ i ∈ range (K-3),atomValue m (i+4))


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def scaled_atom_cancel (c p x y z : ℚ) (hc : c≠ 0) (hp : p≠ 0) :
    c*((2*(p*x/c)+2*(p*y/c)+p*z/c)/p)=2*x+2*y+z := by
  field_simp [hc,hp] <;> ring


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def atom_identity (m j : ℕ) :
    C m*atomValue m j=baselineAtoms m j := by
  have hC : C m=M6MiddleRatio.C m := rfl
  unfold atomValue
  rw [hC]
  dsimp only [M6MiddleRatio.T,M6MiddleRatio.B,baselineAtoms]
  exact scaled_atom_cancel _ _ _ _ _
    (ne_of_gt (M6MiddleRatio.C_pos m)) (by positivity)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def base_identity (m K : ℕ) (hm : 151 ≤ m) (hK : 3 ≤ K) :
    C m*baseProfile m K=2*baseline m 0+
      2*(∑ j ∈ range K,baselineAtoms m (j+1)) := by
  have hsplit : (∑ j ∈ range K,baselineAtoms m (j+1))=
      baselineAtoms m 1+baselineAtoms m 2+baselineAtoms m 3+
        ∑ i ∈ range (K-3),baselineAtoms m (i+4) := by
    conv_lhs => rw [show K=3+(K-3) by omega]
    rw [sum_range_add]
    norm_num only [sum_range_succ,sum_range_zero,zero_add]
    congr 1
    apply sum_congr rfl
    intro i hi
    congr 1
    omega
  have hearly := early_identity m hm
  have hterm : C m*(∑ i ∈ range (K-3),atomValue m (i+4))=
      ∑ i ∈ range (K-3),baselineAtoms m (i+4) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    exact atom_identity m (i+4)
  rw [hsplit]
  unfold baseProfile
  linear_combination -hearly+2*hterm


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def early_mono (m M : ℕ) (hm : 151 ≤ m) (hM : m ≤ M) :
    earlyScalar (m:ℚ) ≤ earlyScalar (M:ℚ) := by
  induction M,hM using Nat.le_induction with
  | base => exact le_rfl
  | succ M hM ih =>
    have h := M6MiddleMonotonic.early_step (M:ℚ)
      (by exact_mod_cast (show 151 ≤ M by omega))
    apply ih.trans
    simpa only [Nat.cast_add,Nat.cast_one] using h


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def atom_mono (m M j : ℕ) (hm : 151 ≤ m) (hM : m ≤ M) (hj : 4 ≤ j) :
    atomValue m j ≤ atomValue M j := by
  have h3 := M6MiddleRatio.T_mono m M j 3 (by omega) hM (by omega)
  have h4 := M6MiddleRatio.T_mono m M j 4 (by omega) hM (by omega)
  have h5 := M6MiddleRatio.T_mono m M j 5 (by omega) hM (by omega)
  unfold atomValue
  apply (div_le_div_iff_of_pos_right (show (0:ℚ)< 2^j by positivity)).mpr
  linarith only [h3,h4,h5]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def base_mono (m M K : ℕ) (hm : 151 ≤ m) (hM : m ≤ M) :
    baseProfile m K ≤ baseProfile M K := by
  have hearly := early_mono m M hm hM
  have hsum : (∑ i ∈ range (K-3),atomValue m (i+4)) ≤
      ∑ i ∈ range (K-3),atomValue M (i+4) := by
    apply sum_le_sum
    intro i hi
    exact atom_mono m M (i+4) hm hM (by omega)
  unfold baseProfile
  linarith only [hearly,hsum]


end M6MiddleProfile


namespace M6MiddleFrame

open Finset M6Pascal M6EvenMiddle M6MiddleFixedAtoms M6MiddleExtras
  M6EvenMiddleCut M6MiddleEndpoint M6MiddleNegative


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def height_lower (m j : ℕ) (hm : 151 ≤ m) (hj : j ≤ 2*m)
    (a b e : ℤ) (hb : 0< b) (ha : 2*b< a) (he0 : 0≤ e) :
    min (2*m-j-1) (m+2*j-3) ≤ height a b (cutD m a b e) (2*m-j) := by
  let r := 2*m-j
  let t := m+2*j-3
  have hp := mul_nonneg (show 0≤ a-2*b by linarith only [ha])
    (Nat.cast_nonneg j : (0:ℤ)≤ j)
  have hs : a*(r:ℤ)+b*(t:ℤ) ≤ cutD m a b e := by
    apply (terminal_score m j 0 (by omega) hj a b e).mpr
    norm_num only [Nat.cast_zero,zero_mul,zero_sub]
    linarith only [hp,he0]
  have hd : (t:ℤ) ≤ (cutD m a b e-a*(r:ℤ))/b := by
    apply (Int.le_ediv_iff_mul_le hb).mpr
    linarith only [hs]
  have ht : t ≤ ((cutD m a b e-a*(r:ℤ))/b).toNat := by omega
  change min (r-1) t ≤ min (r-1) _
  exact min_le_min_left _ ht


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def reference_lower (m j : ℕ) (hm : 151 ≤ m) (hj : 3≤ j) (hN : j≤ 2*m) :
    height 5 3 (13*(m:ℤ)-6) (2*m-j) ≤ min (2*m-j-1) (m+2*j-3) := by
  unfold height
  apply min_le_min_left
  have hcast : ((2*m-j:ℕ):ℤ)=2*(m:ℤ)-j := by omega
  rw [hcast]
  omega


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def older_nonneg (m j : ℕ) (hm : 151≤ m) (hj : 3≤ j) (hN : j≤ 2*m)
    (a b e : ℤ) (hb : 0< b) (ha : 2*b< a) (he0 : 0≤ e) :
    0 ≤ gap (2*m-j) (height a b (cutD m a b e) (2*m-j)) := by
  have h0 := reference_lower m j hm hj hN
  have h1 := height_lower m j hm hN a b e hb ha he0
  have hhead := head_mono (2*m-j) _ _ (h0.trans h1)
  have hheadQ : (rowHead (2*m-j) (height 5 3 (13*(m:ℤ)-6) (2*m-j)):ℚ) ≤
      rowHead (2*m-j) (height a b (cutD m a b e) (2*m-j)) := by exact_mod_cast hhead
  have he := endpoint_nonneg m j hm (by omega) hN
  dsimp only [endpointGap,gap] at he
  unfold gap
  linarith only [hheadQ,he]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def baseline_terminal_cap (m K : ℕ) (hm : 151≤ m) (hK : 3≤ K)
    (hguard : 3*K+10≤ m) :
    (2:ℚ)^K*baseline m K ≤ 5*(K:ℚ)^2*C m := by
  have hKN : K≤ 2*m := by omega
  have hKQ : (3:ℚ)≤ K := by exact_mod_cast hK
  have hw : 0≤ 5*(K:ℚ)-5 := by linarith only [hKQ]
  have hwidth :
      2*((m+2*K-3:ℕ):ℚ)-((2*m-K:ℕ):ℚ)+1=5*(K:ℚ)-5 := by
    push_cast [Nat.cast_sub (by omega : 3≤ m+2*K),Nat.cast_sub hKN]
    ring
  have hg := gap_le_width (2*m-K) (m+2*K-3) (by omega) (by omega)
    (5*(K:ℚ)-5) hw (by rw [hwidth])
  have hp := mul_le_mul_of_nonneg_left hg (show (0:ℚ)≤ 2^K by positivity)
  have hc := M6BinomialBounds.central_global (2*m) K hKN
  rw [middle_eq] at hc
  have hs := mul_le_mul_of_nonneg_left hc hw
  have hC : 0< C m := by change 0< M6MiddleRatio.C m;exact M6MiddleRatio.C_pos m
  change (2:ℚ)^K*gap (2*m-K) (m+2*K-3) ≤ _
  nlinarith only [hp,hs,hC]


end M6MiddleFrame


namespace M6MiddleFrame

open Finset M6Pascal M6MiddleExtras M6EvenMiddle M6EvenMiddleCut

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def gap_mono (r s t : ℕ) (hst : s≤ t) : gap r s≤ gap r t := by
  have hh := head_mono r s t hst
  have hQ : (rowHead r s:ℚ)≤ rowHead r t := by exact_mod_cast hh
  unfold gap
  linarith only [hQ]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def partial_le_total (m K : ℕ) (hm : 151≤ m) (hK : 3≤ K) (hguard : 3*K+16≤ m)
    (a b e : ℤ) (hb : 0< b) (ha : 2*b< a) (he0 : 0≤ e) :
    (∑ j ∈ range (K+1),gap (2*m-j) (height a b (cutD m a b e) (2*m-j))) ≤
      ∑ j ∈ range (2*m+1),gap (2*m-j) (height a b (cutD m a b e) (2*m-j)) := by
  let f := fun j => gap (2*m-j) (height a b (cutD m a b e) (2*m-j))
  have hs : (∑ j ∈ range (2*m+1),f j)=
      (∑ j ∈ range (K+1),f j)+(∑ i ∈ range (2*m-K),f (K+1+i)) := by
    rw [show 2*m+1=(K+1)+(2*m-K) by omega,sum_range_add]
  have ht : 0≤∑ i ∈ range (2*m-K),f (K+1+i) := by
    apply sum_nonneg
    intro i hi
    have hiN := mem_range.mp hi
    exact older_nonneg m (K+1+i) hm (by omega) (by omega) a b e hb ha he0
  change (∑ j ∈ range (K+1),f j)≤∑ j ∈ range (2*m+1),f j
  linarith only [hs,ht]



end M6MiddleFrame


namespace M6MiddleFrame

open Finset M6Pascal M6EvenMiddle M6MiddleFixedAtoms M6MiddleExtras M6EvenMiddleCut M6EvenLevels M6MiddleProfile M6MiddleCap


noncomputable def extraSum (m q L K : ℕ) : ℚ :=
  ∑ j ∈ range (K+1),if L≤ j then B (2*m-j) (m+2*j-3+q) else 0


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def row_prefix_lower (m K j R : ℕ) (hm : 151≤ m)
    (hguard : 3*K+R+16≤ m) (hj : j≤ K)
    (a b e : ℤ) (hb : 0< b) (ha : 2*b< a) (he0 : 0≤ e) (heb : e< b) :
    baseline m j+2*(∑ q ∈ Icc 1 R,if tailLevel a b e q≤ j then
      B (2*m-j) (m+2*j-3+q) else 0) ≤
      gap (2*m-j) (height a b (cutD m a b e) (2*m-j)) := by
  let r := 2*m-j
  let b0 := m+2*j-3
  let t := height a b (cutD m a b e) r
  let t0 := min t (b0+R)
  have hlo := height_lower m j hm (by omega) a b e hb ha he0
  change min (r-1) b0≤ t at hlo
  have hbase : b0≤ r-1 := by dsimp only [r,b0];omega
  rw [Nat.min_eq_right hbase] at hlo
  have ht0 : b0≤ t0 := le_min hlo (by omega)
  have hh := rowHead_increment_form r b0 t0 R ht0 (Nat.min_le_right _ _)
  have hhQ := congrArg (fun v : ℕ => (v:ℚ)) hh
  push_cast at hhQ
  have hsum :
      (∑ q ∈ Icc 1 R,if b0+q≤ t0 then B r (b0+q) else 0)=
      ∑ q ∈ Icc 1 R,if tailLevel a b e q≤ j then B r (b0+q) else 0 := by
    apply sum_congr rfl
    intro q hq
    obtain ⟨hq0,hqR⟩ := mem_Icc.mp hq
    have hk0 : 0< b0+q := by dsimp only [b0];omega
    have hkr : b0+q< r := by dsimp only [b0,r];omega
    have hiff : b0+q≤ t0 ↔ tailLevel a b e q≤ j := by
      constructor
      · intro h
        have hqt : b0+q≤ t := h.trans (Nat.min_le_left _ _)
        have hs := (height_score r (b0+q) hk0 hkr a b (cutD m a b e) hb).mpr hqt
        have hsc := (terminal_score m j q (by omega) (by omega) a b e).mp hs
        exact (level_le_iff (a-2*b) ((q:ℤ)*b-e) (by omega)
          (level_weight_positive b e he0 heb q hq0) j).mpr hsc
      · intro h
        have hsc := (level_le_iff (a-2*b) ((q:ℤ)*b-e) (by omega)
          (level_weight_positive b e he0 heb q hq0) j).mp h
        have hs := (terminal_score m j q (by omega) (by omega) a b e).mpr hsc
        have hqt := (height_score r (b0+q) hk0 hkr a b (cutD m a b e) hb).mp hs
        exact le_min hqt (by omega)
    simp only [hiff]
  change (rowHead r t0:ℚ)=(rowHead r b0:ℚ)+
    ∑ q ∈ Icc 1 R,if b0+q≤ t0 then B r (b0+q) else 0 at hhQ
  rw [hsum] at hhQ
  have hhead := head_mono r t0 t (Nat.min_le_left _ _)
  have hheadQ : (rowHead r t0:ℚ)≤ rowHead r t := by exact_mod_cast hhead
  change gap r b0+2*(∑ q ∈ Icc 1 R,
    if tailLevel a b e q≤ j then B r (b0+q) else 0)≤ gap r t
  unfold gap
  linarith only [hhQ,hheadQ]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def prefix_lower_frame (m K R : ℕ) (hm : 151≤ m) (hK : 3≤ K)
    (hguard : 3*K+R+16≤ m)
    (a b e : ℤ) (hb : 0< b) (ha : 2*b< a) (he0 : 0≤ e) (heb : e< b) :
    C m*baseProfile m K+2*(∑ q ∈ Icc 1 R,extraSum m q (tailLevel a b e q) K)-
      5*(K:ℚ)^2*C m/(2:ℚ)^K ≤
      ∑ j ∈ range (2*m+1),gap (2*m-j) (height a b (cutD m a b e) (2*m-j)) := by
  have hrow :
      (∑ j ∈ range (K+1),(baseline m j+2*(∑ q ∈ Icc 1 R,
        if tailLevel a b e q≤ j then B (2*m-j) (m+2*j-3+q) else 0))) ≤
      ∑ j ∈ range (K+1),gap (2*m-j) (height a b (cutD m a b e) (2*m-j)) := by
    apply sum_le_sum
    intro j hj
    have hjN := mem_range.mp hj
    exact row_prefix_lower m K j R hm hguard (by omega) a b e hb ha he0 heb
  have hswap :
      (∑ j ∈ range (K+1),∑ q ∈ Icc 1 R,
        if tailLevel a b e q≤ j then B (2*m-j) (m+2*j-3+q) else 0)=
      ∑ q ∈ Icc 1 R,extraSum m q (tailLevel a b e q) K := by
    rw [sum_comm]
    rfl
  rw [sum_add_distrib,←mul_sum,hswap] at hrow
  have hb0 := baseline_telescoping m K (by omega) (by omega)
  have hprof := base_identity m K hm hK
  have hbase : (∑ j ∈ range (K+1),baseline m j)=C m*baseProfile m K-baseline m K := by
    linarith only [hb0,hprof]
  rw [hbase] at hrow
  have ht := baseline_terminal_cap m K hm hK (by omega)
  have hP : (0:ℚ)< 2^K := by positivity
  have htd : baseline m K≤ 5*(K:ℚ)^2*C m/(2:ℚ)^K := by
    apply (le_div_iff₀ hP).mpr
    linarith only [ht]
  have htotal := partial_le_total m K hm hK (by omega) a b e hb ha he0
  linarith only [hrow,htd,htotal]


end M6MiddleFrame


namespace M6MiddleFrame

open Finset M6Pascal M6EvenMiddle M6MiddleFixedAtoms M6MiddleExtras M6MiddleCap M6MiddleProfile

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def geometric_after (K N : ℕ) :
    (∑ i ∈ range N,(1:ℚ)/(2:ℚ)^(K+1+i))≤ 1/(2:ℚ)^K := by
  have h := finite_upper (fun _ => (1:ℚ)) (fun _ => (2:ℚ))
    (fun _ => by norm_num only) (K+1) N (by norm_num only)
  calc
    _ ≤ 2/(2:ℚ)^(K+1) := h
    _ = _ := by rw [pow_succ];ring


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def baseline_upper (m K : ℕ) (hm : 151≤ m) (hK : 3≤ K) (hKm : K+1≤ 2*m) :
    (∑ j ∈ range (2*m+1),baseline m j)≤ C m*baseProfile m K+10*C m/(2:ℚ)^K := by
  have ht : (∑ i ∈ range (2*m-1-K),baselineAtoms m (K+1+i))≤ 5*C m/(2:ℚ)^K := by
    calc
      _ ≤ ∑ i ∈ range (2*m-1-K),5*C m/(2:ℚ)^(K+1+i) := by
        apply sum_le_sum
        intro i hi
        have hiN := mem_range.mp hi
        exact atom_cap m (K+1+i) (by omega) (by omega)
      _ = 5*C m*(∑ i ∈ range (2*m-1-K),(1:ℚ)/(2:ℚ)^(K+1+i)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        ring
      _ ≤ 5*C m*(1/(2:ℚ)^K) :=
        mul_le_mul_of_nonneg_left (geometric_after K (2*m-1-K))
          (by unfold C;positivity)
      _ = _ := by ring
  have hs := baseline_telescoping m (2*m-1) (by omega) (by omega)
  rw [show 2*m-1+1=2*m by omega] at hs
  have hsplit : (∑ j ∈ range (2*m-1),baselineAtoms m (j+1))=
      (∑ j ∈ range K,baselineAtoms m (j+1))+
        ∑ i ∈ range (2*m-1-K),baselineAtoms m (K+1+i) := by
    conv_lhs => rw [show 2*m-1=K+(2*m-1-K) by omega,sum_range_add]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [show K+i+1=K+1+i by omega]
  rw [hsplit] at hs
  have hp := base_identity m K hm hK
  have hn := terminal_nonneg m (by omega)
  rw [sum_range_succ,baseline_last_zero,add_zero]
  have ht2 : 2*(∑ i ∈ range (2*m-1-K),baselineAtoms m (K+1+i))≤ 10*C m/(2:ℚ)^K := by
    calc
      _ ≤ 2*(5*C m/(2:ℚ)^K) := mul_le_mul_of_nonneg_left ht (by norm_num only)
      _ = _ := by ring
  linarith only [hs,hp,hn,ht2]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def extra_row_cap (m j q : ℕ) (hm : 151≤ m) (hj0 : 1≤ j)
    (hj : j≤ 2*m) (hq : 1≤ q) :
    B (2*m-j) (m+2*j-3+q)≤ C m/(2:ℚ)^j := by
  have h := power_cap m j (m+2*j-3+q) hj (by omega)
  apply (le_div_iff₀ (by positivity : (0:ℚ)< 2^j)).mpr
  linarith only [h]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def extra_truncation (m q L K : ℕ) (hm : 151≤ m) (hq : 1≤ q) (hK : 3≤ K)
    (hKm : K≤ 2*m) :
    extraSum m q L (2*m)≤ extraSum m q L K+C m/(2:ℚ)^K := by
  have ht : (∑ i ∈ range (2*m-K),
      if L≤ K+1+i then B (2*m-(K+1+i)) (m+2*(K+1+i)-3+q) else 0)≤ C m/(2:ℚ)^K := by
    calc
      _ ≤ ∑ i ∈ range (2*m-K),C m/(2:ℚ)^(K+1+i) := by
        apply sum_le_sum
        intro i hi
        have hiN := mem_range.mp hi
        split_ifs
        · exact extra_row_cap m (K+1+i) q hm (by omega) (by omega) hq
        · exact div_nonneg (by unfold C;positivity) (by positivity)
      _ = C m*(∑ i ∈ range (2*m-K),(1:ℚ)/(2:ℚ)^(K+1+i)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        ring
      _ ≤ C m*(1/(2:ℚ)^K) :=
        mul_le_mul_of_nonneg_left (geometric_after K (2*m-K)) (by unfold C;positivity)
      _ = _ := by ring
  unfold extraSum
  conv_lhs => rw [show 2*m+1=(K+1)+(2*m-K) by omega,sum_range_add]
  linarith only [ht]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def extra_full_cap (m q L : ℕ) (hm : 151≤ m) (hq : 1≤ q) (hL : 1≤ L) :
    2*extraSum m q L (2*m)≤ 4*C m/(2:ℚ)^L := by
  have hh : (∑ j ∈ range (2*m+1),
      if L≤ j then 2*B (2*m-j) (m+2*j-3+q) else 0)≤
      ∑ j ∈ range (2*m+1),if L≤ j then 2*C m/(2:ℚ)^j else 0 := by
    apply sum_le_sum
    intro j hj
    have hjN := mem_range.mp hj
    by_cases hLj : L≤ j
    · rw [if_pos hLj,if_pos hLj]
      have h := mul_le_mul_of_nonneg_left
        (extra_row_cap m j q hm (by omega) (by omega) hq) (by norm_num only : (0:ℚ)≤ 2)
      calc
        _ ≤ 2*(C m/(2:ℚ)^j) := h
        _ = _ := by ring
    · rw [if_neg hLj,if_neg hLj]
  have he : 2*extraSum m q L (2*m)=
      ∑ j ∈ range (2*m+1),if L≤ j then 2*B (2*m-j) (m+2*j-3+q) else 0 := by
    unfold extraSum
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    split_ifs <;> ring
  rw [he]
  exact hh.trans (one_level_cap m L)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def Icc_sum_range (f : ℕ → ℚ) (N : ℕ) :
    (∑ q ∈ Icc 1 N,f q)=∑ i ∈ range N,f (i+1) := by
  induction N with
  | zero => simp only [Icc_eq_empty_of_lt (by omega : (0:ℕ)< 1),sum_empty,sum_range_zero]
  | succ N ih =>
    have hs : Icc 1 (N+1)=insert (N+1) (Icc 1 N) := by
      ext q
      simp only [mem_Icc,mem_insert]
      omega
    rw [hs,sum_insert (by simp only [mem_Icc];omega),ih,sum_range_succ]
    exact add_comm _ _


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def Icc_prefix (f : ℕ → ℚ) (R N : ℕ) (hRN : R≤ N) :
    (∑ q ∈ Icc 1 N,f q)=(∑ q ∈ Icc 1 R,f q)+
      ∑ i ∈ range (N-R),f (R+1+i) := by
  rw [Icc_sum_range,Icc_sum_range]
  conv_lhs => rw [show N=R+(N-R) by omega,sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [show R+i+1=R+1+i by omega]



end M6MiddleFrame


namespace M6MiddleSpacing

open M6EvenLevels Finset


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def level_spacing (b c e : ℤ) (hc : 0 < c) (hbc : 2*c ≤ b)
    (he0 : 0 ≤ e) (heb : e < b) (q r : ℕ) (hq : 1 ≤ q) (hqr : q ≤ r) :
    level c ((q:ℤ)*b-e)+2*(r-q) ≤ level c ((r:ℤ)*b-e) := by
  let U := level c ((q:ℤ)*b-e)
  let V := level c ((r:ℤ)*b-e)
  have hu := level_spec c ((q:ℤ)*b-e) hc (level_weight_positive b e he0 heb q hq)
  have hv := level_spec c ((r:ℤ)*b-e) hc (level_weight_positive b e he0 heb r (by omega))
  have hqrI : (q:ℤ) ≤ r := by exact_mod_cast hqr
  have hp := mul_nonneg (show 0 ≤ (r:ℤ)-q by omega)
    (show 0 ≤ b-2*c by linarith only [hbc])
  by_contra! hbad
  have hh : (V:ℤ) < (U:ℤ)+2*((r:ℤ)-q) := by
    have ht : (V:ℤ)< ((U+2*(r-q):ℕ):ℤ) := by exact_mod_cast hbad
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hqr] using ht
  have hmul := mul_le_mul_of_nonneg_left (show (V:ℤ) ≤ (U:ℤ)+2*((r:ℤ)-q)-1 by omega) hc.le
  change c*((U:ℤ)-1)< (q:ℤ)*b-e ∧ (q:ℤ)*b-e ≤ c*(U:ℤ) at hu
  change c*((V:ℤ)-1)< (r:ℤ)*b-e ∧ (r:ℤ)*b-e ≤ c*(V:ℤ) at hv
  linarith only [hu.1,hv.2,hp,hmul]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def geometric_four (N : ℕ) :
    (∑ i ∈ range N,(1:ℚ)/4^i) ≤ 4/3 := by
  have he : (∑ i ∈ range N,(1:ℚ)/4^i)=(4/3)*(1-1/(4:ℚ)^N) := by
    induction N with
    | zero => norm_num only [sum_range_zero,pow_zero,div_one,sub_self,mul_zero]
    | succ N ih => rw [sum_range_succ,ih,pow_succ];ring
  rw [he]
  have hp : (0:ℚ) ≤ 1/(4:ℚ)^N := by positivity
  linarith only [hp]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def level_tail (b c e : ℤ) (hc : 0< c) (hbc : 2*c ≤ b)
    (he0 : 0 ≤ e) (heb : e< b) (R L Q : ℕ) (hR : 1 ≤ R)
    (hL : L ≤ level c ((R:ℤ)*b-e)) :
    (∑ i ∈ range Q,(1:ℚ)/(2:ℚ)^(level c (((R+i:ℕ):ℤ)*b-e))) ≤
      (4/3)/(2:ℚ)^L := by
  calc
    _ ≤ ∑ i ∈ range Q,(1:ℚ)/(2:ℚ)^(L+2*i) := by
      apply sum_le_sum
      intro i hi
      have hs := level_spacing b c e hc hbc he0 heb R (R+i) hR (by omega)
      have hpow : (2:ℚ)^(L+2*i) ≤ 2^(level c (((R+i:ℕ):ℤ)*b-e)) := by
        apply pow_le_pow_right₀ (by norm_num only)
        omega
      exact one_div_le_one_div_of_le (by positivity) hpow
    _ = (1/(2:ℚ)^L)*(∑ i ∈ range Q,(1:ℚ)/4^i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [pow_add,pow_mul]
      norm_num only [show (2:ℚ)^2=4 by norm_num only]
      ring
    _ ≤ (1/(2:ℚ)^L)*(4/3) := mul_le_mul_of_nonneg_left (geometric_four Q) (by positivity)
    _ = _ := by ring


end M6MiddleSpacing


namespace M6MiddleFrame

open Finset M6Pascal M6EvenMiddle M6MiddleExtras M6MiddleProfile M6EvenLevels M6MiddleCap M6MiddleFixedAtoms

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def prefix_upper_frame (m K R T : ℕ) (hm : 151≤ m) (hK : 3≤ K)
    (hKm : K+1≤ 2*m) (hR : R≤ 2*m+1)
    (a b e : ℤ) (hb : 0< b) (ha : 2*b< a) (hbc : 2*(a-2*b)≤ b)
    (he0 : 0≤ e) (heb : e< b) (hT : T≤ tailLevel a b e (R+1)) :
    (∑ j ∈ range (2*m+1),gap (2*m-j) (height a b (cutD m a b e) (2*m-j))) ≤
      C m*baseProfile m K+2*(∑ q ∈ Icc 1 R,extraSum m q (tailLevel a b e q) K)+
        (10+2*(R:ℚ))*C m/(2:ℚ)^K+(16/3)*C m/(2:ℚ)^T := by
  have hrow :
      (∑ j ∈ range (2*m+1),gap (2*m-j) (height a b (cutD m a b e) (2*m-j))) ≤
      (∑ j ∈ range (2*m+1),baseline m j)+
        2*(∑ q ∈ Icc 1 (2*m+1),extraSum m q (tailLevel a b e q) (2*m)) := by
    calc
      _ ≤ ∑ j ∈ range (2*m+1),(baseline m j+
          2*(∑ q ∈ Icc 1 (2*m+1),if tailLevel a b e q≤ j then
            B (2*m-j) (m+2*j-3+q) else 0)) := by
        apply sum_le_sum
        intro j hj
        have hjN := mem_range.mp hj
        exact row_extra_upper m j hm (by omega) a b e hb ha he0 heb
      _ = _ := by
        rw [sum_add_distrib,←mul_sum,sum_comm]
        rfl
  have hprefix :
      (∑ q ∈ Icc 1 R,extraSum m q (tailLevel a b e q) (2*m))≤
      (∑ q ∈ Icc 1 R,extraSum m q (tailLevel a b e q) K)+(R:ℚ)*C m/(2:ℚ)^K := by
    calc
      _ ≤ ∑ q ∈ Icc 1 R,(extraSum m q (tailLevel a b e q) K+C m/(2:ℚ)^K) := by
        apply sum_le_sum
        intro q hq
        have hq0 := (mem_Icc.mp hq).1
        exact extra_truncation m q (tailLevel a b e q) K hm hq0 hK (by omega)
      _ = _ := by
        rw [sum_add_distrib,Icc_sum_range (fun _ => C m/(2:ℚ)^K) R]
        simp only [sum_const,card_range,nsmul_eq_mul]
        ring
  have hlevels := M6MiddleSpacing.level_tail b (a-2*b) e
    (by omega) hbc he0 heb (R+1) T (2*m+1-R) (by omega) hT
  change (∑ i ∈ range (2*m+1-R),(1:ℚ)/(2:ℚ)^(tailLevel a b e (R+1+i)))≤
    (4/3)/(2:ℚ)^T at hlevels
  have hrem :
      2*(∑ i ∈ range (2*m+1-R),extraSum m (R+1+i) (tailLevel a b e (R+1+i)) (2*m))≤
        (16/3)*C m/(2:ℚ)^T := by
    calc
      _ = ∑ i ∈ range (2*m+1-R),
          2*extraSum m (R+1+i) (tailLevel a b e (R+1+i)) (2*m) := by rw [mul_sum]
      _ ≤ ∑ i ∈ range (2*m+1-R),4*C m/(2:ℚ)^(tailLevel a b e (R+1+i)) := by
        apply sum_le_sum
        intro i hi
        exact extra_full_cap m (R+1+i) (tailLevel a b e (R+1+i)) hm (by omega)
          (level_pos (a-2*b) (((R+1+i:ℕ):ℤ)*b-e))
      _ = 4*C m*(∑ i ∈ range (2*m+1-R),(1:ℚ)/(2:ℚ)^(tailLevel a b e (R+1+i))) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        ring
      _ ≤ 4*C m*((4/3)/(2:ℚ)^T) :=
        mul_le_mul_of_nonneg_left hlevels (by unfold C;positivity)
      _ = _ := by ring
  have hsplit := Icc_prefix
    (fun q => extraSum m q (tailLevel a b e q) (2*m)) R (2*m+1) hR
  have hbase := baseline_upper m K hm hK hKm
  calc
    _ ≤ C m*baseProfile m K+
        2*(∑ q ∈ Icc 1 R,extraSum m q (tailLevel a b e q) K)+
        10*C m/(2:ℚ)^K+2*((R:ℚ)*C m/(2:ℚ)^K)+(16/3)*C m/(2:ℚ)^T := by
      linarith only [hrow,hprefix,hrem,hsplit,hbase]
    _ = _ := by ring



end M6MiddleFrame


namespace M6MiddleDyadic


noncomputable def times (u : ℕ × ℕ) (n d : ℕ) : ℕ × ℕ :=
  (u.1*n/d,u.2*n/d+1)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def div_lower (n d : ℕ) : (n/d)*d ≤ n := by
  have h := Nat.mod_add_div n d
  nlinarith only [h,Nat.zero_le (n%d)]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def div_upper (n d : ℕ) (hd : 0 < d) : n ≤ (n/d+1)*d := by
  have h := Nat.mod_add_div n d
  have hr := Nat.mod_lt n hd
  nlinarith only [h,hr]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def times_sound (S : ℕ) (hS : 0 < S) (u : ℕ × ℕ)
    (n d : ℕ) (hd : 0 < d) (x : ℚ)
    (hlo : (u.1:ℚ)/S ≤ x) (hhi : x ≤ (u.2:ℚ)/S) :
    (((times u n d).1:ℚ)/S ≤ x*(n:ℚ)/d) ∧
      x*(n:ℚ)/d ≤ ((times u n d).2:ℚ)/S := by
  have hSQ : (0:ℚ) < S := by exact_mod_cast hS
  have hdQ : (0:ℚ) < d := by exact_mod_cast hd
  have hnQ : (0:ℚ) ≤ n := by positivity
  have hLo : (u.1:ℚ) ≤ x*S := (div_le_iff₀ hSQ).mp hlo
  have hHi : x*S ≤ (u.2:ℚ) := (le_div_iff₀ hSQ).mp hhi
  have hLQ : ((u.1*n/d:ℕ):ℚ)*(d:ℚ) ≤ (u.1:ℚ)*n := by
    exact_mod_cast div_lower (u.1*n) d
  have hUQ : (u.2:ℚ)*n ≤ ((u.2*n/d+1:ℕ):ℚ)*(d:ℚ) := by
    exact_mod_cast div_upper (u.2*n) d hd
  constructor
  · apply (div_le_div_iff₀ hSQ hdQ).mpr
    change ((u.1*n/d:ℕ):ℚ)*(d:ℚ) ≤ (x*(n:ℚ))*S
    have hh := mul_le_mul_of_nonneg_right hLo hnQ
    nlinarith only [hLQ,hh]
  · apply (div_le_div_iff₀ hdQ hSQ).mpr
    change (x*(n:ℚ))*S ≤ ((u.2*n/d+1:ℕ):ℚ)*(d:ℚ)
    have hh := mul_le_mul_of_nonneg_right hHi hnQ
    nlinarith only [hh,hUQ]


noncomputable def centerValue (m : ℕ) : ℕ → ℚ
  | 0 => 1
  | h+1 => centerValue m h*((m:ℚ)-h)/((m:ℚ)+h+1)


noncomputable def centerBounds (S m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (S,S)
  | h+1 => times (centerBounds S m h) (m-h) (m+h+1)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def centerBounds_sound (S m h : ℕ) (hS : 0 < S) (hh : h ≤ m) :
    (((centerBounds S m h).1:ℚ)/S ≤ centerValue m h) ∧
      centerValue m h ≤ ((centerBounds S m h).2:ℚ)/S := by
  induction h with
  | zero =>
    have hSQ : (S:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hS)
    simp only [centerValue, centerBounds]
    rw [div_self hSQ]
    exact ⟨le_rfl, le_rfl⟩
  | succ h ih =>
    have hb := ih (by omega)
    have hr := times_sound S hS (centerBounds S m h) (m-h) (m+h+1)
      (by omega) (centerValue m h) hb.1 hb.2
    simpa only [centerBounds,centerValue,Nat.cast_add,Nat.cast_one,
      Nat.cast_sub (by omega : h ≤ m)] using hr


noncomputable def stepNum (m j p : ℕ) : ℕ :=
  (m+5-(3*j+p))*(m+4-(3*j+p))*(m+3-(3*j+p))


noncomputable def stepDen (m j p : ℕ) : ℕ := (2*m-j)*(m+2*j+p-4)*(m+2*j+p-3)


noncomputable def rowValue (m p : ℕ) : ℕ → ℚ
  | 0 => centerValue m (p-5+(5-p))
  | j+1 => rowValue m p j*(stepNum m j p:ℚ)/(stepDen m j p:ℚ)


end M6MiddleDyadic




namespace M6MiddleDyadic

open Finset


noncomputable def seriesBounds (m p L : ℕ) : ℕ → ℕ → (ℕ × ℕ) → (ℕ × ℕ)
  | _,0,_ => (0,0)
  | j,N+1,b =>
    let r := seriesBounds m p L (j+1) N (times b (stepNum m j p) (stepDen m j p))
    if L ≤ j then (b.1+r.1,b.2+r.2) else r


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def seriesBounds_sound (S m p L j N : ℕ) (hS : 0 < S) (b : ℕ × ℕ)
    (hm : 3*(j+N)+p+10 ≤ m)
    (hlo : (b.1:ℚ)/S ≤ rowValue m p j) (hhi : rowValue m p j ≤ (b.2:ℚ)/S) :
    (((seriesBounds m p L j N b).1:ℚ)/S ≤
      ∑ i ∈ range N, if L ≤ j+i then rowValue m p (j+i) else 0) ∧
    (∑ i ∈ range N, if L ≤ j+i then rowValue m p (j+i) else 0) ≤
      ((seriesBounds m p L j N b).2:ℚ)/S := by
  induction N generalizing j b with
  | zero => simp only [and_self,zero_div,Nat.cast_zero,Finset.sum_range_zero,seriesBounds]; exact le_rfl
  | succ N ih =>
    let next := times b (stepNum m j p) (stepDen m j p)
    have hd : 0 < stepDen m j p := by
      unfold stepDen
      have h1 : 0 < 2*m-j := by omega
      have h2 : 0 < m+2*j+p-4 := by omega
      have h3 : 0 < m+2*j+p-3 := by omega
      exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
    have hn := times_sound S hS b (stepNum m j p) (stepDen m j p) hd
      (rowValue m p j) hlo hhi
    have hn' :
        (next.1:ℚ)/S ≤ rowValue m p (j+1) ∧
          rowValue m p (j+1) ≤ (next.2:ℚ)/S := hn
    have hr := ih (j+1) next (by omega) hn'.1 hn'.2
    have hsum :
        (∑ i ∈ range (N+1), if L ≤ j+i then rowValue m p (j+i) else 0) =
          (if L ≤ j then rowValue m p j else 0)+
            ∑ i ∈ range N, if L ≤ j+1+i then rowValue m p (j+1+i) else 0 := by
      rw [sum_range_succ',add_comm]
      simp only [Nat.add_zero]
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [show j+(i+1) = j+1+i by omega]
    rw [hsum]
    by_cases hLj : L ≤ j
    · simp only [seriesBounds,if_pos hLj]
      constructor
      · calc
          _ = (b.1:ℚ)/S+
              ((seriesBounds m p L (j+1) N next).1:ℚ)/S := by
            push_cast
            ring
          _ ≤ _ := add_le_add hlo hr.1
      · calc
          _ ≤ (b.2:ℚ)/S+
              ((seriesBounds m p L (j+1) N next).2:ℚ)/S := add_le_add hhi hr.2
          _ = _ := by
            push_cast
            ring
    · simpa only [seriesBounds,if_neg hLj,zero_add] using hr


noncomputable def tailBounds (S m p L K : ℕ) : ℕ × ℕ :=
  if K < L then (0,0)
  else seriesBounds m p L 0 (K+1) (centerBounds S m (p-5+(5-p)))


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def tailBounds_sound (S m p L K : ℕ) (hS : 0 < S)
    (hm : 3*(K+1)+p+10 ≤ m) :
    (((tailBounds S m p L K).1:ℚ)/S ≤
      ∑ j ∈ range (K+1), if L ≤ j then rowValue m p j else 0) ∧
    (∑ j ∈ range (K+1), if L ≤ j then rowValue m p j else 0) ≤
      ((tailBounds S m p L K).2:ℚ)/S := by
  by_cases hKL : K < L
  · have hz :
        (∑ j ∈ range (K+1), if L ≤ j then rowValue m p j else 0) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hh := mem_range.mp hj
      rw [if_neg (by omega : ¬ L ≤ j)]
    simp only [tailBounds,if_pos hKL,hz,Nat.cast_zero,zero_div,le_refl,and_self]
  · have hb := centerBounds_sound S m (p-5+(5-p)) hS (by omega)
    have hh := seriesBounds_sound S m p L 0 (K+1) hS
      (centerBounds S m (p-5+(5-p))) (by omega) hb.1 hb.2
    simpa only [tailBounds,if_neg hKL,Nat.zero_add] using hh



end M6MiddleDyadic



namespace M6MiddleRatio

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def diagonal_choose_step (r k : ℕ) (hk : k+1 ≤ r) :
    B (r-1) (k+1) * (r:ℚ) * ((k:ℚ)+1) =
      B r k * ((r:ℚ)-k) * ((r:ℚ)-k-1) := by
  have hx := congrArg (fun v : ℕ => (v:ℚ))
    (Nat.choose_mul_succ_eq (r-1) (k+1))
  rw [show r-1+1 = r by omega] at hx
  have hy := congrArg (fun v : ℕ => (v:ℚ))
    (Nat.choose_succ_right_eq r k)
  push_cast [Nat.cast_sub hk] at hx
  push_cast [Nat.cast_sub (by omega : k ≤ r)] at hy
  unfold B
  linear_combination ((k:ℚ)+1)*hx+((r:ℚ)-k-1)*hy



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def diagonal_two (r k : ℕ) (hk : k+2 ≤ r) :
    B (r-1) (k+2)*(r:ℚ)*((k:ℚ)+1)*((k:ℚ)+2)=
      B r k*((r:ℚ)-k)*((r:ℚ)-k-1)*((r:ℚ)-k-2) := by
  have hd := diagonal_choose_step r k (by omega)
  have ha := congrArg (fun v : ℕ => (v:ℚ))
    (Nat.choose_succ_right_eq (r-1) (k+1))
  push_cast [Nat.cast_sub (by omega : k+1 ≤ r-1)] at ha
  push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at ha
  unfold B at hd ⊢
  linear_combination ((r:ℚ)-k-2)*hd+(r:ℚ)*((k:ℚ)+1)*ha



end M6MiddleRatio


namespace M6MiddleDyadicChoose

open M6MiddleRatio M6MiddleDyadic


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def offset_step (m h : ℕ) (hh : h < m) :
    (B (2*m) (m+(h+1))/C m)*((m:ℚ)+h+1) =
      (B (2*m) (m+h)/C m)*((m:ℚ)-h) := by
  have hp := congrArg (fun v : ℕ => (v:ℚ))
    (Nat.choose_succ_right_eq (2*m) (m+h))
  push_cast [Nat.cast_sub (by omega : m+h ≤ 2*m)] at hp
  unfold B
  rw [show m+(h+1) = m+h+1 by omega]
  linear_combination (1/C m)*hp


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def centerValue_choose (m h : ℕ) (hh : h ≤ m) :
    centerValue m h = B (2*m) (m+h)/C m := by
  induction h with
  | zero =>
    change (1:ℚ) = C m/C m
    rw [div_self (ne_of_gt (C_pos m))]
  | succ h ih =>
    rw [centerValue,ih (by omega)]
    have hp := offset_step m h (by omega)
    have hd : (m:ℚ)+h+1 ≠ 0 := by positivity
    apply (div_eq_iff hd).mpr
    exact hp.symm


noncomputable def W (m j p : ℕ) : ℚ := B (2*m-j) (m+2*j+p-5)/C m


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def first_value (m p : ℕ) (hm : p+10 ≤ m) :
    rowValue m p 0 = W m 0 p := by
  unfold rowValue W
  simp only [Nat.sub_zero,Nat.add_zero]
  rw [centerValue_choose m (p-5+(5-p)) (by omega)]
  by_cases hp : p ≤ 5
  · rw [show p-5 = 0 by omega,zero_add]
    congr 1
    unfold B
    exact_mod_cast Nat.choose_symm_of_eq_add
      (by omega : 2*m = (m+(5-p))+(m+p-5))
  · rw [show 5-p = 0 by omega,Nat.add_zero]
    congr 2
    omega



end M6MiddleDyadicChoose


namespace M6MiddleDyadicChoose

open M6MiddleRatio M6MiddleDyadic


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def W_step (m j p : ℕ) (hm : 3*j+p+10 ≤ m) :
    W m (j+1) p*(stepDen m j p:ℚ)=W m j p*(stepNum m j p:ℚ) := by
  let r := 2*m-j
  let k := m+2*j+p-5
  have hk : k+2 ≤ r := by dsimp only [r,k];omega
  have hp := diagonal_two r k hk
  have hrow : 2*m-(j+1)=r-1 := by dsimp only [r];omega
  have hcol : m+2*(j+1)+p-5=k+2 := by dsimp only [k];omega
  unfold W stepDen stepNum
  rw [hrow,hcol]
  dsimp only [r,k] at hp ⊢
  push_cast [Nat.cast_sub (by omega : j ≤ 2*m),
    Nat.cast_sub (by omega : 5 ≤ m+2*j+p),
    Nat.cast_sub (by omega : 4 ≤ m+2*j+p),
    Nat.cast_sub (by omega : 3 ≤ m+2*j+p),
    Nat.cast_sub (by omega : 3*j+p ≤ m+5),
    Nat.cast_sub (by omega : 3*j+p ≤ m+4),
    Nat.cast_sub (by omega : 3*j+p ≤ m+3)] at hp ⊢
  linear_combination (1/C m)*hp


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def rowValue_choose (m j p : ℕ) (hm : 3*j+p+10 ≤ m) :
    rowValue m p j=W m j p := by
  induction j with
  | zero => exact first_value m p (by omega)
  | succ j ih =>
    rw [rowValue,ih (by omega)]
    have hp := W_step m j p (by omega)
    have hdN : 0 < stepDen m j p := by
      unfold stepDen
      have h1 : 0 < 2*m-j := by omega
      have h2 : 0 < m+2*j+p-4 := by omega
      have h3 : 0 < m+2*j+p-3 := by omega
      exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
    have hd : (stepDen m j p:ℚ)≠ 0 := by exact_mod_cast Nat.ne_of_gt hdN
    apply (div_eq_iff hd).mpr
    exact hp.symm


end M6MiddleDyadicChoose

namespace M6MiddleDyadic

open Finset


noncomputable def tailValue (m p L K : ℕ) : ℚ :=
  ∑ j ∈ range (K+1),if L ≤ j then rowValue m p j else 0


noncomputable def baseValue (m K : ℕ) : ℚ :=
  -2-4*centerValue m 1-4*centerValue m 2+
    4*tailValue m 2 1 K+4*tailValue m 1 1 K+2*tailValue m 0 1 K



end M6MiddleDyadic






namespace M6MiddleNumericProfile

open Finset M6EvenMiddle M6MiddleFixedAtoms M6MiddleProfile M6MiddleDyadic


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def cancel_div (c x : ℚ) (hc : c≠ 0) : c*(x/c)=x := by
  field_simp [hc]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def center_minus (m h : ℕ) (hh : h≤ m) :
    C m*centerValue m h=((2*m).choose (m-h):ℚ) := by
  have hC : C m=M6MiddleRatio.C m := rfl
  have hv := M6MiddleDyadicChoose.centerValue_choose m h hh
  calc
    _ = M6MiddleRatio.C m*(M6MiddleRatio.B (2*m) (m+h)/M6MiddleRatio.C m) := by rw [hC,hv]
    _ = M6MiddleRatio.B (2*m) (m+h) := cancel_div _ _ (ne_of_gt (M6MiddleRatio.C_pos m))
    _ = _ := by
      unfold M6MiddleRatio.B
      exact_mod_cast Nat.choose_symm_of_eq_add (by omega : 2*m=(m+h)+(m-h))


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def tail_choose (m p L K : ℕ) (hm : 3*(K+1)+p+10≤ m) :
    C m*tailValue m p L K=
      ∑ j ∈ range (K+1),if L≤ j then ((2*m-j).choose (m+2*j+p-5):ℚ) else 0 := by
  unfold tailValue
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjN := mem_range.mp hj
  have hv := M6MiddleDyadicChoose.rowValue_choose m j p (by omega)
  by_cases hL : L≤ j
  · rw [if_pos hL,if_pos hL,hv]
    have hC : C m=M6MiddleRatio.C m := rfl
    rw [hC]
    dsimp only [M6MiddleDyadicChoose.W,M6MiddleRatio.B]
    exact cancel_div _ _ (ne_of_gt (M6MiddleRatio.C_pos m))
  · simp only [if_neg hL,mul_zero]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def tail_one (m p K : ℕ) (hm : 3*(K+1)+p+10≤ m) :
    C m*tailValue m p 1 K=
      ∑ i ∈ range K,((2*m-(i+1)).choose (m+2*(i+1)+p-5):ℚ) := by
  have h := tail_choose m p 1 K hm
  rw [M6MiddleExtras.filtered_range_tail] at h
  simpa only [Nat.add_sub_cancel,Nat.add_comm 1] using h


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def atoms_value (m K : ℕ) (hm : 151≤ m) (hguard : 3*(K+1)+12≤ m) :
    (∑ i ∈ range K,baselineAtoms m (i+1))=
      2*(C m*tailValue m 2 1 K)+2*(C m*tailValue m 1 1 K)+C m*tailValue m 0 1 K := by
  rw [tail_one m 2 K (by omega),tail_one m 1 K (by omega),tail_one m 0 K (by omega)]
  rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  dsimp only [baselineAtoms]
  rw [show m+2*(i+1)+2-5=m+2*(i+1)-3 by omega,
    show m+2*(i+1)+1-5=m+2*(i+1)-4 by omega]
  simp only [Nat.add_zero]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def baseValue_eq (m K : ℕ) (hm : 151≤ m) (hK : 3≤ K) (hguard : 3*(K+1)+12≤ m) :
    baseValue m K=baseProfile m K := by
  have h1 := center_minus m 1 (by omega)
  have h2 := center_minus m 2 (by omega)
  have hA := atoms_value m K hm hguard
  have hZ := baseline_zero m (by omega)
  change baseline m 0= -C m-2*((2*m).choose (m-1):ℚ)-2*((2*m).choose (m-2):ℚ) at hZ
  have hB := base_identity m K hm hK
  have hC : 0< C m := by change 0< M6MiddleRatio.C m;exact M6MiddleRatio.C_pos m
  apply (mul_left_inj' (ne_of_gt hC)).mp
  dsimp only [baseValue]
  linarith only [h1,h2,hA,hZ,hB]


end M6MiddleNumericProfile


namespace M6MiddleDyadic

open Finset

noncomputable def baseBounds (S m K : ℕ) : ℤ × ℤ :=
  let c1 := centerBounds S m 1
  let c2 := centerBounds S m 2
  let a := tailBounds S m 2 1 K
  let b := tailBounds S m 1 1 K
  let c := tailBounds S m 0 1 K
  (-2*(S:ℤ)-4*(c1.2:ℤ)-4*(c2.2:ℤ)+4*(a.1:ℤ)+4*(b.1:ℤ)+2*(c.1:ℤ),
   -2*(S:ℤ)-4*(c1.1:ℤ)-4*(c2.1:ℤ)+4*(a.2:ℤ)+4*(b.2:ℤ)+2*(c.2:ℤ))


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def baseBounds_sound (S m K : ℕ) (hS : 0 < S) (hm : 3*(K+1)+12 ≤ m) :
    (((baseBounds S m K).1:ℚ)/S ≤ baseValue m K) ∧
      baseValue m K ≤ ((baseBounds S m K).2:ℚ)/S := by
  have hp : (0:ℚ)< S := by exact_mod_cast hS
  have hc1 := centerBounds_sound S m 1 hS (by omega)
  have hc2 := centerBounds_sound S m 2 hS (by omega)
  have ha := tailBounds_sound S m 2 1 K hS (by omega)
  have hb := tailBounds_sound S m 1 1 K hS (by omega)
  have hc := tailBounds_sound S m 0 1 K hS (by omega)
  have c1lo := (div_le_iff₀ hp).mp hc1.1
  have c1hi := (le_div_iff₀ hp).mp hc1.2
  have c2lo := (div_le_iff₀ hp).mp hc2.1
  have c2hi := (le_div_iff₀ hp).mp hc2.2
  have alo := (div_le_iff₀ hp).mp ha.1
  have ahi := (le_div_iff₀ hp).mp ha.2
  have blo := (div_le_iff₀ hp).mp hb.1
  have bhi := (le_div_iff₀ hp).mp hb.2
  have clo := (div_le_iff₀ hp).mp hc.1
  have chi := (le_div_iff₀ hp).mp hc.2
  constructor
  · apply (div_le_iff₀ hp).mpr
    dsimp only [baseBounds,baseValue,tailValue]
    push_cast
    linarith only [c1hi,c2hi,alo,blo,clo]
  · apply (le_div_iff₀ hp).mpr
    dsimp only [baseBounds,baseValue,tailValue]
    push_cast
    linarith only [c1lo,c2lo,ahi,bhi,chi]


def smallSign (S m K : ℕ) : Prop :=
  (0:ℤ)< ((baseBounds S m K).1+2*((tailBounds S m 3 2 K).1:ℤ))*(2:ℤ)^K-
    5*(K:ℤ)^2*(S:ℤ)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def small_certificate : smallSign (2^64) 151 40 := by
  unfold smallSign
  decide +kernel


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def smallSign_values (S m K : ℕ) (hS : 0 < S) (hm : 3*(K+1)+13 ≤ m)
    (h : smallSign S m K) :
    5*(K:ℚ)^2/(2:ℚ)^K < baseValue m K+2*tailValue m 3 2 K := by
  have hSQ : (0:ℚ)< S := by exact_mod_cast hS
  have hP : (0:ℚ)< 2^K := by positivity
  have hb := baseBounds_sound S m K hS (by omega)
  have ht := tailBounds_sound S m 3 2 K hS hm
  have hbl := (div_le_iff₀ hSQ).mp hb.1
  have htl := (div_le_iff₀ hSQ).mp ht.1
  change (0:ℤ)< ((baseBounds S m K).1+2*((tailBounds S m 3 2 K).1:ℤ))*(2:ℤ)^K-
    5*(K:ℤ)^2*(S:ℤ) at h
  have hQ : (0:ℚ)< (((baseBounds S m K).1:ℚ)+
      2*((tailBounds S m 3 2 K).1:ℚ))*(2:ℚ)^K-5*(K:ℚ)^2*(S:ℚ) := by
    exact_mod_cast h
  have hlo : ((baseBounds S m K).1:ℚ)+2*((tailBounds S m 3 2 K).1:ℚ) ≤
      (baseValue m K+2*tailValue m 3 2 K)*(S:ℚ) := by
    dsimp only [tailValue]
    linarith only [hbl,htl]
  have hscale := mul_le_mul_of_nonneg_right hlo hP.le
  apply (div_lt_iff₀ hP).mpr
  apply (mul_lt_mul_iff_of_pos_right hSQ).mp
  linarith only [hQ,hscale]



end M6MiddleDyadic


namespace M6MiddleNumericProfile

open Finset M6EvenMiddle M6MiddleProfile M6MiddleDyadic


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def raw_ratio_mono (m M j p : ℕ) (hm : 1≤ m) (hM : m≤ M)
    (hp : 5≤ 2*j+p) :
    M6MiddleDyadicChoose.W m j p ≤ M6MiddleDyadicChoose.W M j p := by
  have h := M6MiddleRatio.W_mono m M j (2*j+p-5) hm hM
  have hcol : m+2*j+p-5=m+(2*j+p-5) := by omega
  have hcolM : M+2*j+p-5=M+(2*j+p-5) := by omega
  unfold M6MiddleRatio.W at h
  unfold M6MiddleDyadicChoose.W
  rw [hcol,hcolM]
  apply (mul_le_mul_iff_of_pos_left (by positivity : (0:ℚ)< 2^j)).mp
  simpa only [mul_div_assoc] using h


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def tailValue_mono (m M p L K : ℕ) (hm : 151≤ m) (hM : m≤ M)
    (hL : 1≤ L) (hp : 3≤ p) (hguard : 3*(K+1)+p+10≤ m) :
    tailValue m p L K≤ tailValue M p L K := by
  unfold tailValue
  apply sum_le_sum
  intro j hj
  have hjN := mem_range.mp hj
  by_cases hLj : L≤ j
  · rw [if_pos hLj,if_pos hLj,
      M6MiddleDyadicChoose.rowValue_choose m j p (by omega),
      M6MiddleDyadicChoose.rowValue_choose M j p (by omega)]
    exact raw_ratio_mono m M j p (by omega) hM (by omega)
  · rw [if_neg hLj,if_neg hLj]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def small_positive (m : ℕ) (hm : 151≤ m) :
    5*(40:ℚ)^2/(2:ℚ)^40 < baseProfile m 40+2*tailValue m 3 2 40 := by
  have hsmall := smallSign_values (2^64) 151 40 (by norm_num) (by norm_num)
    small_certificate
  rw [baseValue_eq 151 40 (by norm_num) (by norm_num) (by norm_num)] at hsmall
  have hb := base_mono 151 m 40 (by norm_num) hm
  have ht := tailValue_mono 151 m 3 2 40 (by norm_num) hm
    (by norm_num) (by norm_num) (by norm_num)
  linarith only [hsmall,hb,ht]


end M6MiddleNumericProfile


namespace M6MiddleDyadic


noncomputable def prefixBounds (S m K : ℕ) (levels : List ℕ) : ℤ × ℤ :=
  let b := baseBounds S m K
  (b.1+2*(∑ i ∈ Finset.range levels.length,
     ((tailBounds S m (i+3) (levels[i]!) K).1:ℤ)),
   b.2+2*(∑ i ∈ Finset.range levels.length,
     ((tailBounds S m (i+3) (levels[i]!) K).2:ℤ)))


noncomputable def lowerRound (S K : ℕ) : ℕ := S*5*K^2/2^K+1


noncomputable def upperRound (S K R T : ℕ) : ℕ :=
  (S*((10+2*R)*3*2^T+16*2^K))/(3*2^(K+T))+1


def finiteSign (J M T : ℕ) (levels : List ℕ) : Prop :=
  let S := 2^112
  let K := 3*J+25
  (lowerRound S K:ℤ)< (prefixBounds S (M+1) K levels).1 ∧
    (prefixBounds S M K levels).2+(upperRound S K levels.length T:ℤ)< 0


end M6MiddleDyadic


namespace M6MiddleDyadic

open Finset


noncomputable def prefixValue (m K : ℕ) (levels : List ℕ) : ℚ :=
  baseValue m K+2*(∑ i ∈ range levels.length,tailValue m (i+3) (levels[i]!) K)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def prefixBounds_sound (S m K : ℕ) (levels : List ℕ) (hS : 0< S)
    (hm : 3*(K+1)+levels.length+12≤ m) :
    (((prefixBounds S m K levels).1:ℚ)/S≤ prefixValue m K levels) ∧
      prefixValue m K levels≤ ((prefixBounds S m K levels).2:ℚ)/S := by
  have hSQ : (0:ℚ)< S := by exact_mod_cast hS
  have hb := baseBounds_sound S m K hS (by omega)
  have hbl := (div_le_iff₀ hSQ).mp hb.1
  have hbu := (le_div_iff₀ hSQ).mp hb.2
  have hlo :
      (∑ i ∈ range levels.length,((tailBounds S m (i+3) (levels[i]!) K).1:ℚ))≤
        (∑ i ∈ range levels.length,tailValue m (i+3) (levels[i]!) K)*S := by
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    have hiN := mem_range.mp hi
    have h := tailBounds_sound S m (i+3) (levels[i]!) K hS (by omega)
    exact (div_le_iff₀ hSQ).mp h.1
  have hhi :
      (∑ i ∈ range levels.length,tailValue m (i+3) (levels[i]!) K)*S≤
        ∑ i ∈ range levels.length,((tailBounds S m (i+3) (levels[i]!) K).2:ℚ) := by
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    have hiN := mem_range.mp hi
    have h := tailBounds_sound S m (i+3) (levels[i]!) K hS (by omega)
    exact (le_div_iff₀ hSQ).mp h.2
  constructor
  · apply (div_le_iff₀ hSQ).mpr
    dsimp only [prefixBounds,prefixValue]
    push_cast
    linarith only [hbl,hlo]
  · apply (le_div_iff₀ hSQ).mpr
    dsimp only [prefixBounds,prefixValue]
    push_cast
    linarith only [hbu,hhi]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def lowerRound_sound (S K : ℕ) (hS : 0< S) :
    5*(K:ℚ)^2/(2:ℚ)^K≤ (lowerRound S K:ℚ)/S := by
  have h := div_upper (S*5*K^2) (2^K) (by positivity)
  have hQ : (S:ℚ)*5*(K:ℚ)^2≤ (lowerRound S K:ℚ)*(2:ℚ)^K := by
    exact_mod_cast h
  apply (div_le_div_iff₀ (by positivity : (0:ℚ)< 2^K)
    (by exact_mod_cast hS : (0:ℚ)< S)).mpr
  linarith only [hQ]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def upperRound_sound (S K R T : ℕ) (hS : 0< S) :
    (10+2*(R:ℚ))/(2:ℚ)^K+(16/3)/(2:ℚ)^T≤ (upperRound S K R T:ℚ)/S := by
  have h := div_upper (S*((10+2*R)*3*2^T+16*2^K)) (3*2^(K+T)) (by positivity)
  have hQ : (S:ℚ)*((10+2*(R:ℚ))*3*(2:ℚ)^T+16*(2:ℚ)^K)≤
      (upperRound S K R T:ℚ)*(3*(2:ℚ)^K*(2:ℚ)^T) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add,mul_assoc] using
      (show (S:ℚ)*((10+2*(R:ℚ))*3*(2:ℚ)^T+16*(2:ℚ)^K)≤
        (upperRound S K R T:ℚ)*(3*(2:ℚ)^(K+T)) by exact_mod_cast h)
  apply (le_div_iff₀ (by exact_mod_cast hS : (0:ℚ)< S)).mpr
  apply (mul_le_mul_iff_of_pos_right
    (by positivity : (0:ℚ)< 3*(2:ℚ)^K*(2:ℚ)^T)).mp
  have hid : (((10+2*(R:ℚ))/(2:ℚ)^K+(16/3)/(2:ℚ)^T)*S)*
      (3*(2:ℚ)^K*(2:ℚ)^T)=
      (S:ℚ)*((10+2*(R:ℚ))*3*(2:ℚ)^T+16*(2:ℚ)^K) := by
    field_simp
  rw [hid]
  exact hQ


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def finiteSign_values (J M T : ℕ) (levels : List ℕ)
    (hm : 3*(3*J+26)+levels.length+12≤ M) (h : finiteSign J M T levels) :
    5*((3*J+25:ℕ):ℚ)^2/(2:ℚ)^(3*J+25)< prefixValue (M+1) (3*J+25) levels ∧
      prefixValue M (3*J+25) levels+
        (10+2*(levels.length:ℚ))/(2:ℚ)^(3*J+25)+(16/3)/(2:ℚ)^T< 0 := by
  let S := 2^112
  let K := 3*J+25
  have hS : 0< S := by dsimp only [S];positivity
  have hSQ : (0:ℚ)< S := by exact_mod_cast hS
  have hlo := prefixBounds_sound S (M+1) K levels hS (by dsimp only [K];omega)
  have hhi := prefixBounds_sound S M K levels hS (by dsimp only [K];omega)
  have hel := lowerRound_sound S K hS
  have heu := upperRound_sound S K levels.length T hS
  change (lowerRound S K:ℤ)< (prefixBounds S (M+1) K levels).1 ∧
    (prefixBounds S M K levels).2+(upperRound S K levels.length T:ℤ)< 0 at h
  have hp : (lowerRound S K:ℚ)< ((prefixBounds S (M+1) K levels).1:ℚ) := by
    exact_mod_cast h.1
  have hn : ((prefixBounds S M K levels).2:ℚ)+(upperRound S K levels.length T:ℚ)< 0 := by
    exact_mod_cast h.2
  constructor
  · change 5*(K:ℚ)^2/(2:ℚ)^K< prefixValue (M+1) K levels
    calc
      _ ≤ (lowerRound S K:ℚ)/S := hel
      _ < ((prefixBounds S (M+1) K levels).1:ℚ)/S :=
        (div_lt_div_iff_of_pos_right hSQ).mpr hp
      _ ≤ _ := hlo.1
  · change prefixValue M K levels+(10+2*(levels.length:ℚ))/(2:ℚ)^K+
      (16/3)/(2:ℚ)^T< 0
    calc
      _ = prefixValue M K levels+
          ((10+2*(levels.length:ℚ))/(2:ℚ)^K+(16/3)/(2:ℚ)^T) := by ring
      _ ≤ ((prefixBounds S M K levels).2:ℚ)/S+
          (upperRound S K levels.length T:ℚ)/S := add_le_add hhi.2 heu
      _ = (((prefixBounds S M K levels).2:ℚ)+
          (upperRound S K levels.length T:ℚ))/S := by ring
      _ < 0 := div_neg_of_neg_of_pos hn hSQ


end M6MiddleDyadic



namespace M6MiddleCeiling

open M6EvenLevels


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def weight_positive (b d : ℤ) (hb : 0< b) (hdb : d< b) (q : ℕ) (hq : 1≤ q) :
    0< (q:ℤ)*b-d := by
  have hqI : (1:ℤ)≤ q := by exact_mod_cast hq
  have hp := mul_nonneg (show 0≤ (q:ℤ)-1 by omega) hb.le
  linarith only [hp,hdb]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def general_second_lower (b c d : ℤ) (hc : 0 < c)
    (hb : 0 < b) (hdb : d < b) (q : ℕ) (hq : 2 ≤ q) :
    (q-1)*level c (2*b-d) ≤
      level c ((q:ℤ)*b-d)+(q-2)*level c (b-d)+(q-2) := by
  let J := level c (b-d)
  let L := level c (2*b-d)
  let Q := level c ((q:ℤ)*b-d)
  have h1 := level_spec c (b-d) hc (by omega)
  have h2 := level_spec c (2*b-d) hc (by omega)
  have hqspec := level_spec c ((q:ℤ)*b-d) hc
    (weight_positive b d hb hdb q (by omega))
  have hqI : (2:ℤ) ≤ q := by exact_mod_cast hq
  have hp := mul_pos (show 0 < (q:ℤ)-1 by omega) (sub_pos.mpr h2.1)
  have hn := mul_nonneg (show 0 ≤ (q:ℤ)-2 by omega) (sub_nonneg.mpr h1.2)
  have ht :
      c*(((q:ℤ)-1)*((L:ℤ)-1)-((q:ℤ)-2)*(J:ℤ)) < (q:ℤ)*b-d := by
    dsimp [J,L]
    nlinarith only [hp,hn]
  have hl :
      ((q:ℤ)-1)*((L:ℤ)-1)-((q:ℤ)-2)*(J:ℤ) < (Q:ℤ) := by
    by_contra! hh
    have hbad := mul_le_mul_of_nonneg_left hh hc.le
    dsimp [Q] at hbad
    nlinarith only [ht,hqspec.2,hbad]
  have hl' :
      ((q:ℤ)-1)*((L:ℤ)-1)-((q:ℤ)-2)*(J:ℤ)+1 ≤ (Q:ℤ) := by omega
  have hfinal :
      (((q-1)*L:ℕ):ℤ) ≤ ((Q+(q-2)*J+(q-2):ℕ):ℤ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_sub (by omega : 2 ≤ q)]
    nlinarith only [hl']
  exact_mod_cast hfinal




set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def shifted_lower (b c e : ℤ) (hb : 0< b) (hc : 0< c) (heb : e< b)
    (s q : ℕ) (hs : 1≤ s) (hq : s+1≤ q) :
    (q-s)*level c (((s+1:ℕ):ℤ)*b-e) ≤
      level c ((q:ℤ)*b-e)+(q-s-1)*level c ((s:ℤ)*b-e)+(q-s-1) := by
  let d := e-((s-1:ℕ):ℤ)*b
  let n := q-s+1
  have hp : 0≤ ((s-1:ℕ):ℤ)*b := mul_nonneg (Int.natCast_nonneg _) hb.le
  have hd : d< b := by dsimp only [d];linarith only [hp,heb]
  have h := general_second_lower b c d hc hb hd n (by dsimp only [n];omega)
  have h1 : b-d=(s:ℤ)*b-e := by
    dsimp only [d]
    push_cast [Nat.cast_sub hs]
    ring
  have h2 : 2*b-d=((s+1:ℕ):ℤ)*b-e := by
    dsimp only [d]
    push_cast [Nat.cast_sub hs]
    ring
  have hq' : (n:ℤ)*b-d=(q:ℤ)*b-e := by
    dsimp only [n,d]
    push_cast [Nat.cast_sub (by omega : s≤ q),Nat.cast_sub hs]
    ring
  rw [h1,h2,hq'] at h
  simpa only [show n-1=q-s by dsimp only [n];omega,
    show n-2=q-s-1 by dsimp only [n];omega] using h


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def general_third_upper (b c d : ℤ) (hb : 0< b) (hc : 0< c) (hdb : d< b) :
    level c (3*b-d)+level c (b-d) ≤ 2*level c (2*b-d)+1 := by
  let J := level c (b-d)
  let L := level c (2*b-d)
  let T := 2*L+1-J
  have h1 := level_spec c (b-d) hc (by omega)
  have h2 := level_spec c (2*b-d) hc (by omega)
  have hJL : J≤ L := by
    apply (level_le_iff c (b-d) hc (by omega) L).mpr
    linarith only [hb,h2.2]
  have hTI : (T:ℤ)=2*(L:ℤ)+1-J := by
    dsimp only [T]
    rw [Nat.cast_sub (by omega : J≤ 2*L+1)]
    push_cast
    ring
  have hw : 3*b-d≤ c*(T:ℤ) := by
    rw [hTI]
    change c*((J:ℤ)-1)< b-d ∧ b-d≤ c*(J:ℤ) at h1
    change c*((L:ℤ)-1)< 2*b-d ∧ 2*b-d≤ c*(L:ℤ) at h2
    linarith only [h1.1,h2.2]
  have hl := (level_le_iff c (3*b-d) hc (by omega) T).mpr hw
  change level c (3*b-d)+J≤ 2*L+1
  dsimp only [T] at hl
  omega


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def shifted_upper (b c e : ℤ) (hb : 0< b) (hc : 0< c) (heb : e< b)
    (s : ℕ) (hs : 1≤ s) :
    level c (((s+2:ℕ):ℤ)*b-e)+level c ((s:ℤ)*b-e) ≤
      2*level c (((s+1:ℕ):ℤ)*b-e)+1 := by
  let d := e-((s-1:ℕ):ℤ)*b
  have hp : 0≤ ((s-1:ℕ):ℤ)*b := mul_nonneg (Int.natCast_nonneg _) hb.le
  have hd : d< b := by dsimp only [d];linarith only [hp,heb]
  have h := general_third_upper b c d hb hc hd
  have h1 : b-d=(s:ℤ)*b-e := by dsimp only [d];push_cast [Nat.cast_sub hs];ring
  have h2 : 2*b-d=((s+1:ℕ):ℤ)*b-e := by dsimp only [d];push_cast [Nat.cast_sub hs];ring
  have h3 : 3*b-d=((s+2:ℕ):ℤ)*b-e := by dsimp only [d];push_cast [Nat.cast_sub hs];ring
  simpa only [h1,h2,h3] using h


end M6MiddleCeiling


namespace M6MiddleCells

open Finset M6EvenLevels M6MiddleCeiling


noncomputable def Matches (b c e : ℤ) (levels : List ℕ) : Prop :=
  ∀ i : Fin levels.length,level c (((i.val+1:ℕ):ℤ)*b-e)=levels[i.val]!


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def match_spec (b c e : ℤ) (hc : 0< c) (he0 : 0≤ e) (heb : e< b)
    (levels : List ℕ) (h : Matches b c e levels) (i : Fin levels.length) :
    c*((levels[i.val]!:ℕ):ℤ)-c < ((i.val+1:ℕ):ℤ)*b-e ∧
      ((i.val+1:ℕ):ℤ)*b-e≤ c*((levels[i.val]!:ℕ):ℤ) := by
  have hs := level_spec c (((i.val+1:ℕ):ℤ)*b-e) hc
    (level_weight_positive b e he0 heb (i.val+1) (by omega))
  rw [h i] at hs
  constructor
  · linarith only [hs.1]
  · exact hs.2


noncomputable def nextLower (levels : List ℕ) : ℕ :=
  max ((levels.length+1)*(levels[0]!-1)+1)
    ((range (levels.length-1)).sup (fun i =>
      (levels.length-i)*levels[i+1]!-
        (levels.length-i-1)*levels[i]!-(levels.length-i-1)))


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def nextLower_bound (b c e : ℤ) (hb : 0< b) (hc : 0< c)
    (he0 : 0≤ e) (heb : e< b) (levels : List ℕ) (hR : 1≤ levels.length)
    (h : Matches b c e levels) :
    nextLower levels≤ level c (((levels.length+1:ℕ):ℤ)*b-e) := by
  have hf := all_level_lower b c e hc he0 heb (levels.length+1) (by omega)
  have h0 := h ⟨0,by omega⟩
  have h0' : level c (b-e)=levels[0]! := by simpa only [Nat.zero_add,Nat.cast_one,one_mul] using h0
  rw [h0'] at hf
  unfold nextLower
  apply max_le hf
  apply Finset.sup_le
  intro i hi
  have hiN := mem_range.mp hi
  have hlo := shifted_lower b c e hb hc heb (i+1) (levels.length+1) (by omega) (by omega)
  have hprev := h ⟨i,by omega⟩
  have hlast := h ⟨i+1,by omega⟩
  rw [hprev,hlast] at hlo
  have hsub : levels.length+1-(i+1)=levels.length-i := by omega
  rw [hsub] at hlo
  change (levels.length-i)*levels[i+1]!≤
    level c (((levels.length+1:ℕ):ℤ)*b-e)+
      (levels.length-i-1)*levels[i]!+(levels.length-i-1) at hlo
  omega


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def level_mono (b c e : ℤ) (hb : 0< b) (hc : 0< c) (he0 : 0≤ e) (heb : e< b)
    (q r : ℕ) (hq : 1≤ q) (hqr : q≤ r) :
    level c ((q:ℤ)*b-e)≤ level c ((r:ℤ)*b-e) := by
  have hr := level_spec c ((r:ℤ)*b-e) hc
    (level_weight_positive b e he0 heb r (by omega))
  apply (level_le_iff c ((q:ℤ)*b-e) hc
    (level_weight_positive b e he0 heb q hq) _).mpr
  have hqrI : (q:ℤ)≤ r := by exact_mod_cast hqr
  have hp := mul_nonneg (show (0:ℤ)≤ (r:ℤ)-q by omega) hb.le
  linarith only [hr.2,hp]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def next_choices (b c e : ℤ) (hb : 0< b) (hc : 0< c) (he0 : 0≤ e) (heb : e< b)
    (R U V : ℕ) (hR : 2≤ R)
    (hU : level c (((R-1:ℕ):ℤ)*b-e)=U) (hV : level c ((R:ℤ)*b-e)=V) :
    level c (((R+1:ℕ):ℤ)*b-e)=2*V-U-1 ∨
    level c (((R+1:ℕ):ℤ)*b-e)=2*V-U ∨
    level c (((R+1:ℕ):ℤ)*b-e)=2*V-U+1 := by
  have hlo := shifted_lower b c e hb hc heb (R-1) (R+1) (by omega) (by omega)
  have hhi := shifted_upper b c e hb hc heb (R-1) (by omega)
  rw [show R-1+1=R by omega,show R+1-(R-1)=2 by omega,hU,hV] at hlo
  rw [show R-1+1=R by omega,show R-1+2=R+1 by omega,hU,hV] at hhi
  have hmono := level_mono b c e hb hc he0 heb (R-1) R (by omega) (by omega)
  rw [hU,hV] at hmono
  have hpos : 0< V := by rw [←hV];exact level_pos _ _
  omega


end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible0 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [3,5,6]) : False := by
  have hs0 := match_spec b c e hc he0 heb [3,5,6] h ⟨0,by decide +kernel⟩
  change c*(3:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(3:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [3,5,6] h ⟨1,by decide +kernel⟩
  change c*(5:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(5:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [3,5,6] h ⟨2,by decide +kernel⟩
  change c*(6:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(6:ℤ) at hs2
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2]

end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible1 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [3,5,7,8]) : False := by
  have hs0 := match_spec b c e hc he0 heb [3,5,7,8] h ⟨0,by decide +kernel⟩
  change c*(3:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(3:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [3,5,7,8] h ⟨1,by decide +kernel⟩
  change c*(5:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(5:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [3,5,7,8] h ⟨2,by decide +kernel⟩
  change c*(7:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(7:ℤ) at hs2
  have hs3 := match_spec b c e hc he0 heb [3,5,7,8] h ⟨3,by decide +kernel⟩
  change c*(8:ℤ)-c< (4:ℤ)*b-e ∧ (4:ℤ)*b-e≤ c*(8:ℤ) at hs3
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2,hs3.1,hs3.2]

end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible2 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [3,5,7,9,10]) : False := by
  have hs0 := match_spec b c e hc he0 heb [3,5,7,9,10] h ⟨0,by decide +kernel⟩
  change c*(3:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(3:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [3,5,7,9,10] h ⟨1,by decide +kernel⟩
  change c*(5:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(5:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [3,5,7,9,10] h ⟨2,by decide +kernel⟩
  change c*(7:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(7:ℤ) at hs2
  have hs3 := match_spec b c e hc he0 heb [3,5,7,9,10] h ⟨3,by decide +kernel⟩
  change c*(9:ℤ)-c< (4:ℤ)*b-e ∧ (4:ℤ)*b-e≤ c*(9:ℤ) at hs3
  have hs4 := match_spec b c e hc he0 heb [3,5,7,9,10] h ⟨4,by decide +kernel⟩
  change c*(10:ℤ)-c< (5:ℤ)*b-e ∧ (5:ℤ)*b-e≤ c*(10:ℤ) at hs4
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2,hs3.1,hs3.2,hs4.1,hs4.2]

end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible3 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [3,5,7,10,12,13]) : False := by
  have hs0 := match_spec b c e hc he0 heb [3,5,7,10,12,13] h ⟨0,by decide +kernel⟩
  change c*(3:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(3:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [3,5,7,10,12,13] h ⟨1,by decide +kernel⟩
  change c*(5:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(5:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [3,5,7,10,12,13] h ⟨2,by decide +kernel⟩
  change c*(7:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(7:ℤ) at hs2
  have hs3 := match_spec b c e hc he0 heb [3,5,7,10,12,13] h ⟨3,by decide +kernel⟩
  change c*(10:ℤ)-c< (4:ℤ)*b-e ∧ (4:ℤ)*b-e≤ c*(10:ℤ) at hs3
  have hs4 := match_spec b c e hc he0 heb [3,5,7,10,12,13] h ⟨4,by decide +kernel⟩
  change c*(12:ℤ)-c< (5:ℤ)*b-e ∧ (5:ℤ)*b-e≤ c*(12:ℤ) at hs4
  have hs5 := match_spec b c e hc he0 heb [3,5,7,10,12,13] h ⟨5,by decide +kernel⟩
  change c*(13:ℤ)-c< (6:ℤ)*b-e ∧ (6:ℤ)*b-e≤ c*(13:ℤ) at hs5
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2,hs3.1,hs3.2,hs4.1,hs4.2,hs5.1,hs5.2]

end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible4 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [3,5,7,10,12,14,15]) : False := by
  have hs0 := match_spec b c e hc he0 heb [3,5,7,10,12,14,15] h ⟨0,by decide +kernel⟩
  change c*(3:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(3:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [3,5,7,10,12,14,15] h ⟨1,by decide +kernel⟩
  change c*(5:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(5:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [3,5,7,10,12,14,15] h ⟨2,by decide +kernel⟩
  change c*(7:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(7:ℤ) at hs2
  have hs3 := match_spec b c e hc he0 heb [3,5,7,10,12,14,15] h ⟨3,by decide +kernel⟩
  change c*(10:ℤ)-c< (4:ℤ)*b-e ∧ (4:ℤ)*b-e≤ c*(10:ℤ) at hs3
  have hs4 := match_spec b c e hc he0 heb [3,5,7,10,12,14,15] h ⟨4,by decide +kernel⟩
  change c*(12:ℤ)-c< (5:ℤ)*b-e ∧ (5:ℤ)*b-e≤ c*(12:ℤ) at hs4
  have hs5 := match_spec b c e hc he0 heb [3,5,7,10,12,14,15] h ⟨5,by decide +kernel⟩
  change c*(14:ℤ)-c< (6:ℤ)*b-e ∧ (6:ℤ)*b-e≤ c*(14:ℤ) at hs5
  have hs6 := match_spec b c e hc he0 heb [3,5,7,10,12,14,15] h ⟨6,by decide +kernel⟩
  change c*(15:ℤ)-c< (7:ℤ)*b-e ∧ (7:ℤ)*b-e≤ c*(15:ℤ) at hs6
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2,hs3.1,hs3.2,hs4.1,hs4.2,hs5.1,hs5.2,hs6.1,hs6.2]

end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible5 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [3,5,7,10,12,15,18]) : False := by
  have hs0 := match_spec b c e hc he0 heb [3,5,7,10,12,15,18] h ⟨0,by decide +kernel⟩
  change c*(3:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(3:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [3,5,7,10,12,15,18] h ⟨1,by decide +kernel⟩
  change c*(5:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(5:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [3,5,7,10,12,15,18] h ⟨2,by decide +kernel⟩
  change c*(7:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(7:ℤ) at hs2
  have hs3 := match_spec b c e hc he0 heb [3,5,7,10,12,15,18] h ⟨3,by decide +kernel⟩
  change c*(10:ℤ)-c< (4:ℤ)*b-e ∧ (4:ℤ)*b-e≤ c*(10:ℤ) at hs3
  have hs4 := match_spec b c e hc he0 heb [3,5,7,10,12,15,18] h ⟨4,by decide +kernel⟩
  change c*(12:ℤ)-c< (5:ℤ)*b-e ∧ (5:ℤ)*b-e≤ c*(12:ℤ) at hs4
  have hs5 := match_spec b c e hc he0 heb [3,5,7,10,12,15,18] h ⟨5,by decide +kernel⟩
  change c*(15:ℤ)-c< (6:ℤ)*b-e ∧ (6:ℤ)*b-e≤ c*(15:ℤ) at hs5
  have hs6 := match_spec b c e hc he0 heb [3,5,7,10,12,15,18] h ⟨6,by decide +kernel⟩
  change c*(18:ℤ)-c< (7:ℤ)*b-e ∧ (7:ℤ)*b-e≤ c*(18:ℤ) at hs6
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2,hs3.1,hs3.2,hs4.1,hs4.2,hs5.1,hs5.2,hs6.1,hs6.2]

end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible6 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [3,5,7,10,12,15,19]) : False := by
  have hs0 := match_spec b c e hc he0 heb [3,5,7,10,12,15,19] h ⟨0,by decide +kernel⟩
  change c*(3:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(3:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [3,5,7,10,12,15,19] h ⟨1,by decide +kernel⟩
  change c*(5:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(5:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [3,5,7,10,12,15,19] h ⟨2,by decide +kernel⟩
  change c*(7:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(7:ℤ) at hs2
  have hs3 := match_spec b c e hc he0 heb [3,5,7,10,12,15,19] h ⟨3,by decide +kernel⟩
  change c*(10:ℤ)-c< (4:ℤ)*b-e ∧ (4:ℤ)*b-e≤ c*(10:ℤ) at hs3
  have hs4 := match_spec b c e hc he0 heb [3,5,7,10,12,15,19] h ⟨4,by decide +kernel⟩
  change c*(12:ℤ)-c< (5:ℤ)*b-e ∧ (5:ℤ)*b-e≤ c*(12:ℤ) at hs4
  have hs5 := match_spec b c e hc he0 heb [3,5,7,10,12,15,19] h ⟨5,by decide +kernel⟩
  change c*(15:ℤ)-c< (6:ℤ)*b-e ∧ (6:ℤ)*b-e≤ c*(15:ℤ) at hs5
  have hs6 := match_spec b c e hc he0 heb [3,5,7,10,12,15,19] h ⟨6,by decide +kernel⟩
  change c*(19:ℤ)-c< (7:ℤ)*b-e ∧ (7:ℤ)*b-e≤ c*(19:ℤ) at hs6
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2,hs3.1,hs3.2,hs4.1,hs4.2,hs5.1,hs5.2,hs6.1,hs6.2]

end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible7 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [3,5,7,10,13]) : False := by
  have hs0 := match_spec b c e hc he0 heb [3,5,7,10,13] h ⟨0,by decide +kernel⟩
  change c*(3:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(3:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [3,5,7,10,13] h ⟨1,by decide +kernel⟩
  change c*(5:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(5:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [3,5,7,10,13] h ⟨2,by decide +kernel⟩
  change c*(7:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(7:ℤ) at hs2
  have hs3 := match_spec b c e hc he0 heb [3,5,7,10,13] h ⟨3,by decide +kernel⟩
  change c*(10:ℤ)-c< (4:ℤ)*b-e ∧ (4:ℤ)*b-e≤ c*(10:ℤ) at hs3
  have hs4 := match_spec b c e hc he0 heb [3,5,7,10,13] h ⟨4,by decide +kernel⟩
  change c*(13:ℤ)-c< (5:ℤ)*b-e ∧ (5:ℤ)*b-e≤ c*(13:ℤ) at hs4
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2,hs3.1,hs3.2,hs4.1,hs4.2]

end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible8 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [3,5,7,10,14]) : False := by
  have hs0 := match_spec b c e hc he0 heb [3,5,7,10,14] h ⟨0,by decide +kernel⟩
  change c*(3:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(3:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [3,5,7,10,14] h ⟨1,by decide +kernel⟩
  change c*(5:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(5:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [3,5,7,10,14] h ⟨2,by decide +kernel⟩
  change c*(7:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(7:ℤ) at hs2
  have hs3 := match_spec b c e hc he0 heb [3,5,7,10,14] h ⟨3,by decide +kernel⟩
  change c*(10:ℤ)-c< (4:ℤ)*b-e ∧ (4:ℤ)*b-e≤ c*(10:ℤ) at hs3
  have hs4 := match_spec b c e hc he0 heb [3,5,7,10,14] h ⟨4,by decide +kernel⟩
  change c*(14:ℤ)-c< (5:ℤ)*b-e ∧ (5:ℤ)*b-e≤ c*(14:ℤ) at hs4
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2,hs3.1,hs3.2,hs4.1,hs4.2]

end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible9 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [3,5,8,12]) : False := by
  have hs0 := match_spec b c e hc he0 heb [3,5,8,12] h ⟨0,by decide +kernel⟩
  change c*(3:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(3:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [3,5,8,12] h ⟨1,by decide +kernel⟩
  change c*(5:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(5:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [3,5,8,12] h ⟨2,by decide +kernel⟩
  change c*(8:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(8:ℤ) at hs2
  have hs3 := match_spec b c e hc he0 heb [3,5,8,12] h ⟨3,by decide +kernel⟩
  change c*(12:ℤ)-c< (4:ℤ)*b-e ∧ (4:ℤ)*b-e≤ c*(12:ℤ) at hs3
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2,hs3.1,hs3.2]

end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible10 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [3,6,8,9]) : False := by
  have hs0 := match_spec b c e hc he0 heb [3,6,8,9] h ⟨0,by decide +kernel⟩
  change c*(3:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(3:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [3,6,8,9] h ⟨1,by decide +kernel⟩
  change c*(6:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(6:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [3,6,8,9] h ⟨2,by decide +kernel⟩
  change c*(8:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(8:ℤ) at hs2
  have hs3 := match_spec b c e hc he0 heb [3,6,8,9] h ⟨3,by decide +kernel⟩
  change c*(9:ℤ)-c< (4:ℤ)*b-e ∧ (4:ℤ)*b-e≤ c*(9:ℤ) at hs3
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2,hs3.1,hs3.2]

end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible11 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [3,6,8,10]) : False := by
  have hs0 := match_spec b c e hc he0 heb [3,6,8,10] h ⟨0,by decide +kernel⟩
  change c*(3:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(3:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [3,6,8,10] h ⟨1,by decide +kernel⟩
  change c*(6:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(6:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [3,6,8,10] h ⟨2,by decide +kernel⟩
  change c*(8:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(8:ℤ) at hs2
  have hs3 := match_spec b c e hc he0 heb [3,6,8,10] h ⟨3,by decide +kernel⟩
  change c*(10:ℤ)-c< (4:ℤ)*b-e ∧ (4:ℤ)*b-e≤ c*(10:ℤ) at hs3
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2,hs3.1,hs3.2]

end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible12 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [3,6,9,11,12]) : False := by
  have hs0 := match_spec b c e hc he0 heb [3,6,9,11,12] h ⟨0,by decide +kernel⟩
  change c*(3:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(3:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [3,6,9,11,12] h ⟨1,by decide +kernel⟩
  change c*(6:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(6:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [3,6,9,11,12] h ⟨2,by decide +kernel⟩
  change c*(9:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(9:ℤ) at hs2
  have hs3 := match_spec b c e hc he0 heb [3,6,9,11,12] h ⟨3,by decide +kernel⟩
  change c*(11:ℤ)-c< (4:ℤ)*b-e ∧ (4:ℤ)*b-e≤ c*(11:ℤ) at hs3
  have hs4 := match_spec b c e hc he0 heb [3,6,9,11,12] h ⟨4,by decide +kernel⟩
  change c*(12:ℤ)-c< (5:ℤ)*b-e ∧ (5:ℤ)*b-e≤ c*(12:ℤ) at hs4
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2,hs3.1,hs3.2,hs4.1,hs4.2]

end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible13 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [3,6,9,11,13]) : False := by
  have hs0 := match_spec b c e hc he0 heb [3,6,9,11,13] h ⟨0,by decide +kernel⟩
  change c*(3:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(3:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [3,6,9,11,13] h ⟨1,by decide +kernel⟩
  change c*(6:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(6:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [3,6,9,11,13] h ⟨2,by decide +kernel⟩
  change c*(9:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(9:ℤ) at hs2
  have hs3 := match_spec b c e hc he0 heb [3,6,9,11,13] h ⟨3,by decide +kernel⟩
  change c*(11:ℤ)-c< (4:ℤ)*b-e ∧ (4:ℤ)*b-e≤ c*(11:ℤ) at hs3
  have hs4 := match_spec b c e hc he0 heb [3,6,9,11,13] h ⟨4,by decide +kernel⟩
  change c*(13:ℤ)-c< (5:ℤ)*b-e ∧ (5:ℤ)*b-e≤ c*(13:ℤ) at hs4
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2,hs3.1,hs3.2,hs4.1,hs4.2]

end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible14 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [4,7,9]) : False := by
  have hs0 := match_spec b c e hc he0 heb [4,7,9] h ⟨0,by decide +kernel⟩
  change c*(4:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(4:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [4,7,9] h ⟨1,by decide +kernel⟩
  change c*(7:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(7:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [4,7,9] h ⟨2,by decide +kernel⟩
  change c*(9:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(9:ℤ) at hs2
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2]

end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible15 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [4,7,10,12]) : False := by
  have hs0 := match_spec b c e hc he0 heb [4,7,10,12] h ⟨0,by decide +kernel⟩
  change c*(4:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(4:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [4,7,10,12] h ⟨1,by decide +kernel⟩
  change c*(7:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(7:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [4,7,10,12] h ⟨2,by decide +kernel⟩
  change c*(10:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(10:ℤ) at hs2
  have hs3 := match_spec b c e hc he0 heb [4,7,10,12] h ⟨3,by decide +kernel⟩
  change c*(12:ℤ)-c< (4:ℤ)*b-e ∧ (4:ℤ)*b-e≤ c*(12:ℤ) at hs3
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2,hs3.1,hs3.2]

end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible16 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [4,7,11,16]) : False := by
  have hs0 := match_spec b c e hc he0 heb [4,7,11,16] h ⟨0,by decide +kernel⟩
  change c*(4:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(4:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [4,7,11,16] h ⟨1,by decide +kernel⟩
  change c*(7:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(7:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [4,7,11,16] h ⟨2,by decide +kernel⟩
  change c*(11:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(11:ℤ) at hs2
  have hs3 := match_spec b c e hc he0 heb [4,7,11,16] h ⟨3,by decide +kernel⟩
  change c*(16:ℤ)-c< (4:ℤ)*b-e ∧ (4:ℤ)*b-e≤ c*(16:ℤ) at hs3
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2,hs3.1,hs3.2]

end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible17 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [4,8,11,13]) : False := by
  have hs0 := match_spec b c e hc he0 heb [4,8,11,13] h ⟨0,by decide +kernel⟩
  change c*(4:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(4:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [4,8,11,13] h ⟨1,by decide +kernel⟩
  change c*(8:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(8:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [4,8,11,13] h ⟨2,by decide +kernel⟩
  change c*(11:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(11:ℤ) at hs2
  have hs3 := match_spec b c e hc he0 heb [4,8,11,13] h ⟨3,by decide +kernel⟩
  change c*(13:ℤ)-c< (4:ℤ)*b-e ∧ (4:ℤ)*b-e≤ c*(13:ℤ) at hs3
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2,hs3.1,hs3.2]

end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible18 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [4,8,11,14]) : False := by
  have hs0 := match_spec b c e hc he0 heb [4,8,11,14] h ⟨0,by decide +kernel⟩
  change c*(4:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(4:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [4,8,11,14] h ⟨1,by decide +kernel⟩
  change c*(8:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(8:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [4,8,11,14] h ⟨2,by decide +kernel⟩
  change c*(11:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(11:ℤ) at hs2
  have hs3 := match_spec b c e hc he0 heb [4,8,11,14] h ⟨3,by decide +kernel⟩
  change c*(14:ℤ)-c< (4:ℤ)*b-e ∧ (4:ℤ)*b-e≤ c*(14:ℤ) at hs3
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2,hs3.1,hs3.2]

end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible19 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [4,8,12,15,17]) : False := by
  have hs0 := match_spec b c e hc he0 heb [4,8,12,15,17] h ⟨0,by decide +kernel⟩
  change c*(4:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(4:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [4,8,12,15,17] h ⟨1,by decide +kernel⟩
  change c*(8:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(8:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [4,8,12,15,17] h ⟨2,by decide +kernel⟩
  change c*(12:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(12:ℤ) at hs2
  have hs3 := match_spec b c e hc he0 heb [4,8,12,15,17] h ⟨3,by decide +kernel⟩
  change c*(15:ℤ)-c< (4:ℤ)*b-e ∧ (4:ℤ)*b-e≤ c*(15:ℤ) at hs3
  have hs4 := match_spec b c e hc he0 heb [4,8,12,15,17] h ⟨4,by decide +kernel⟩
  change c*(17:ℤ)-c< (5:ℤ)*b-e ∧ (5:ℤ)*b-e≤ c*(17:ℤ) at hs4
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2,hs3.1,hs3.2,hs4.1,hs4.2]

end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible20 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [4,8,12,15,18]) : False := by
  have hs0 := match_spec b c e hc he0 heb [4,8,12,15,18] h ⟨0,by decide +kernel⟩
  change c*(4:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(4:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [4,8,12,15,18] h ⟨1,by decide +kernel⟩
  change c*(8:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(8:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [4,8,12,15,18] h ⟨2,by decide +kernel⟩
  change c*(12:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(12:ℤ) at hs2
  have hs3 := match_spec b c e hc he0 heb [4,8,12,15,18] h ⟨3,by decide +kernel⟩
  change c*(15:ℤ)-c< (4:ℤ)*b-e ∧ (4:ℤ)*b-e≤ c*(15:ℤ) at hs3
  have hs4 := match_spec b c e hc he0 heb [4,8,12,15,18] h ⟨4,by decide +kernel⟩
  change c*(18:ℤ)-c< (5:ℤ)*b-e ∧ (5:ℤ)*b-e≤ c*(18:ℤ) at hs4
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2,hs3.1,hs3.2,hs4.1,hs4.2]

end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible21 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [5,9,12]) : False := by
  have hs0 := match_spec b c e hc he0 heb [5,9,12] h ⟨0,by decide +kernel⟩
  change c*(5:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(5:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [5,9,12] h ⟨1,by decide +kernel⟩
  change c*(9:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(9:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [5,9,12] h ⟨2,by decide +kernel⟩
  change c*(12:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(12:ℤ) at hs2
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2]

end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible22 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [5,9,13,16]) : False := by
  have hs0 := match_spec b c e hc he0 heb [5,9,13,16] h ⟨0,by decide +kernel⟩
  change c*(5:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(5:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [5,9,13,16] h ⟨1,by decide +kernel⟩
  change c*(9:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(9:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [5,9,13,16] h ⟨2,by decide +kernel⟩
  change c*(13:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(13:ℤ) at hs2
  have hs3 := match_spec b c e hc he0 heb [5,9,13,16] h ⟨3,by decide +kernel⟩
  change c*(16:ℤ)-c< (4:ℤ)*b-e ∧ (4:ℤ)*b-e≤ c*(16:ℤ) at hs3
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2,hs3.1,hs3.2]

end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible23 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [6,11,15]) : False := by
  have hs0 := match_spec b c e hc he0 heb [6,11,15] h ⟨0,by decide +kernel⟩
  change c*(6:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(6:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [6,11,15] h ⟨1,by decide +kernel⟩
  change c*(11:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(11:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [6,11,15] h ⟨2,by decide +kernel⟩
  change c*(15:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(15:ℤ) at hs2
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2]

end M6MiddleCells


namespace M6MiddleCells

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def impossible24 (b c e : ℤ) (hc : 0< c) (hbc : 2*c< b)
    (he0 : 0≤ e) (heb : e< b) (h : Matches b c e [7,13,18]) : False := by
  have hs0 := match_spec b c e hc he0 heb [7,13,18] h ⟨0,by decide +kernel⟩
  change c*(7:ℤ)-c< (1:ℤ)*b-e ∧ (1:ℤ)*b-e≤ c*(7:ℤ) at hs0
  have hs1 := match_spec b c e hc he0 heb [7,13,18] h ⟨1,by decide +kernel⟩
  change c*(13:ℤ)-c< (2:ℤ)*b-e ∧ (2:ℤ)*b-e≤ c*(13:ℤ) at hs1
  have hs2 := match_spec b c e hc he0 heb [7,13,18] h ⟨2,by decide +kernel⟩
  change c*(18:ℤ)-c< (3:ℤ)*b-e ∧ (3:ℤ)*b-e≤ c*(18:ℤ) at hs2
  linarith only [hc,hbc,he0,heb,hs0.1,hs0.2,hs1.1,hs1.2,hs2.1,hs2.2]

end M6MiddleCells




namespace M6MiddlePrefix

open Finset M6EvenMiddle M6MiddleFixedAtoms M6MiddleProfile M6MiddleDyadic M6MiddleNumericProfile


noncomputable def chooseTail (m q L K : ℕ) : ℚ :=
  ∑ j ∈ range (K+1),if L≤ j then ((2*m-j).choose (m+2*j-3+q):ℚ) else 0


noncomputable def rawTail (m q L K : ℕ) : ℚ := chooseTail m q L K/C m


noncomputable def profile (m K : ℕ) (levels : List ℕ) : ℚ :=
  baseProfile m K+2*(∑ i ∈ range levels.length,rawTail m (i+1) (levels[i]!) K)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def rawTail_value (m q L K : ℕ) (hm : 151≤ m) (hguard : 3*(K+1)+q+12≤ m) :
    rawTail m q L K=tailValue m (q+2) L K := by
  have ht : C m*tailValue m (q+2) L K=chooseTail m q L K := by
    rw [tail_choose m (q+2) L K (by omega)]
    unfold chooseTail
    apply sum_congr rfl
    intro j hj
    rw [show m+2*j+(q+2)-5=m+2*j-3+q by omega]
  unfold rawTail
  apply (div_eq_iff (by change M6MiddleRatio.C m≠ 0;exact ne_of_gt (M6MiddleRatio.C_pos m))).mpr
  simpa only [mul_comm] using ht.symm



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def sum_division (f : ℕ → ℚ) (N : ℕ) (c : ℚ) :
    (∑ i ∈ range N,f i)/c=∑ i ∈ range N,f i/c := by
  simp only [div_eq_mul_inv,sum_mul]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def rawTail_mono (m M q L K : ℕ) (hm : 151≤ m) (hM : m≤ M)
    (hq : 1≤ q) (hL : 1≤ L) :
    rawTail m q L K≤ rawTail M q L K := by
  unfold rawTail chooseTail
  rw [sum_division,sum_division]
  apply sum_le_sum
  intro j hj
  by_cases hLj : L≤ j
  · rw [if_pos hLj,if_pos hLj]
    have h := raw_ratio_mono m M j (q+2) (by omega) hM (by omega)
    have hcol : m+2*j+(q+2)-5=m+2*j-3+q := by omega
    have hcolM : M+2*j+(q+2)-5=M+2*j-3+q := by omega
    dsimp only [M6MiddleDyadicChoose.W,M6MiddleRatio.B] at h
    rw [hcol,hcolM] at h
    change ((2*m-j).choose (m+2*j-3+q):ℚ)/M6MiddleRatio.C m≤
      ((2*M-j).choose (M+2*j-3+q):ℚ)/M6MiddleRatio.C M
    exact h
  · rw [if_neg hLj,if_neg hLj,zero_div,zero_div]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def profile_mono (m M K : ℕ) (levels : List ℕ) (hm : 151≤ m) (hM : m≤ M)
    (hlevels : ∀ i : Fin levels.length,1≤ levels[i.val]!) :
    profile m K levels≤ profile M K levels := by
  have hb := base_mono m M K hm hM
  have hs : (∑ i ∈ range levels.length,rawTail m (i+1) (levels[i]!) K)≤
      ∑ i ∈ range levels.length,rawTail M (i+1) (levels[i]!) K := by
    apply sum_le_sum
    intro i hi
    have hiN := mem_range.mp hi
    exact rawTail_mono m M (i+1) (levels[i]!) K hm hM (by omega) (hlevels ⟨i,hiN⟩)
  unfold profile
  linarith only [hb,hs]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def profile_value_eq (m K : ℕ) (levels : List ℕ) (hm : 151≤ m) (hK : 3≤ K)
    (hguard : 3*(K+1)+levels.length+12≤ m) :
    profile m K levels=prefixValue m K levels := by
  have hs : (∑ i ∈ range levels.length,rawTail m (i+1) (levels[i]!) K)=
      ∑ i ∈ range levels.length,tailValue m (i+3) (levels[i]!) K := by
    apply sum_congr rfl
    intro i hi
    have hiN := mem_range.mp hi
    have hv := rawTail_value m (i+1) (levels[i]!) K hm (by omega)
    simpa only [show i+1+2=i+3 by omega] using hv
  unfold profile prefixValue
  rw [baseValue_eq m K hm hK (by omega),hs]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def scale_profile (m K : ℕ) (levels : List ℕ) :
    C m*profile m K levels=C m*baseProfile m K+
      2*(∑ i ∈ range levels.length,chooseTail m (i+1) (levels[i]!) K) := by
  have hC : C m≠ 0 := by
    change M6MiddleRatio.C m≠ 0
    exact ne_of_gt (M6MiddleRatio.C_pos m)
  have hs :
      (∑ i ∈ range levels.length,C m*(chooseTail m (i+1) (levels[i]!) K/C m))=
      ∑ i ∈ range levels.length,chooseTail m (i+1) (levels[i]!) K := by
    apply sum_congr rfl
    intro i hi
    exact cancel_div _ _ hC
  unfold profile rawTail
  calc
    _ = C m*baseProfile m K+
        2*(∑ i ∈ range levels.length,C m*(chooseTail m (i+1) (levels[i]!) K/C m)) := by
      rw [←mul_sum]
      ring
    _ = _ := by rw [hs]


end M6MiddlePrefix



namespace M6MiddlePrefix

open Finset M6Pascal M6EvenMiddle M6EvenMiddleCut M6MiddleFixedAtoms M6MiddleExtras
  M6MiddleFrame M6MiddleProfile M6MiddleDyadic M6MiddleCells


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def matches_positive (a b e : ℤ) (levels : List ℕ)
    (h : Matches b (a-2*b) e levels) :
    ∀ i : Fin levels.length,1≤ levels[i.val]! := by
  intro i
  rw [←h i]
  exact M6EvenLevels.level_pos _ _


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def profile_identity (m K : ℕ) (a b e : ℤ) (levels : List ℕ)
    (h : Matches b (a-2*b) e levels) :
    C m*profile m K levels=C m*baseProfile m K+
      2*(∑ q ∈ Icc 1 levels.length,extraSum m q (tailLevel a b e q) K) := by
  have hs :
      (∑ i ∈ range levels.length,chooseTail m (i+1) (levels[i]!) K)=
      ∑ q ∈ Icc 1 levels.length,extraSum m q (tailLevel a b e q) K := by
    rw [Icc_sum_range]
    apply sum_congr rfl
    intro i hi
    have hiN := mem_range.mp hi
    have hq := h ⟨i,hiN⟩
    change tailLevel a b e (i+1)=levels[i]! at hq
    rw [hq]
    rfl
  rw [scale_profile,hs]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def total_zero (m : ℕ) (a b e : ℤ) (hb : 0< b)
    (heq : upper (2*m) a b (cutD m a b e)=lower (2*m) a b (cutD m a b e)) :
    (∑ j ∈ range (2*m+1),gap (2*m-j) (height a b (cutD m a b e) (2*m-j)))=0 := by
  have hz := balance_zero (2*m) a b (cutD m a b e) hb heq
  have hr := sum_range_reflect
    (fun r => gap r (height a b (cutD m a b e) r)) (2*m+1)
  calc
    _ = ∑ r ∈ range (2*m+1),gap r (height a b (cutD m a b e) r) := by
      simpa only [Nat.add_sub_cancel] using hr
    _ = 0 := hz


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def bracket_excludes (m M K T : ℕ) (levels : List ℕ)
    (hm : 151≤ m) (hM : 151≤ M) (hK : 3≤ K)
    (hguard : 3*K+levels.length+15≤ M) (hKm : K+1≤ 2*m) (hRm : levels.length≤ 2*m+1)
    (a b e : ℤ) (hb : 0< b) (ha : 2*b< a) (hbc : 2*(a-2*b)≤ b)
    (he0 : 0≤ e) (heb : e< b) (hmatch : Matches b (a-2*b) e levels)
    (hT : T≤ tailLevel a b e (levels.length+1))
    (hpos : 5*(K:ℚ)^2/(2:ℚ)^K< profile (M+1) K levels)
    (hneg : profile M K levels+(10+2*(levels.length:ℚ))/(2:ℚ)^K+(16/3)/(2:ℚ)^T< 0) :
    upper (2*m) a b (cutD m a b e)≠ lower (2*m) a b (cutD m a b e) := by
  intro heq
  have hz := total_zero m a b e hb heq
  have hC : 0< C m := by
    change 0< M6MiddleRatio.C m
    exact M6MiddleRatio.C_pos m
  have hid := profile_identity m K a b e levels hmatch
  have hlevels := matches_positive a b e levels hmatch
  by_cases hsmall : m≤ M
  · have hmono := profile_mono m M K levels hm hsmall hlevels
    have hsign : profile m K levels+(10+2*(levels.length:ℚ))/(2:ℚ)^K+(16/3)/(2:ℚ)^T< 0 := by
      linarith only [hmono,hneg]
    have hprod := mul_neg_of_pos_of_neg hC hsign
    have hf := prefix_upper_frame m K levels.length T hm hK hKm hRm a b e hb ha hbc he0 heb hT
    have hupper :
        (∑ j ∈ range (2*m+1),gap (2*m-j) (height a b (cutD m a b e) (2*m-j)))≤
        C m*(profile m K levels+(10+2*(levels.length:ℚ))/(2:ℚ)^K+(16/3)/(2:ℚ)^T) := by
      calc
        _ ≤ C m*baseProfile m K+
            2*(∑ q ∈ Icc 1 levels.length,extraSum m q (tailLevel a b e q) K)+
            (10+2*(levels.length:ℚ))*C m/(2:ℚ)^K+(16/3)*C m/(2:ℚ)^T := hf
        _ = C m*profile m K levels+
            (10+2*(levels.length:ℚ))*C m/(2:ℚ)^K+(16/3)*C m/(2:ℚ)^T := by rw [hid]
        _ = _ := by ring
    rw [hz] at hupper
    linarith only [hupper,hprod]
  · have hlarge : M+1≤ m := by omega
    have hmono := profile_mono (M+1) m K levels (by omega) hlarge hlevels
    have hsign : 0< profile m K levels-5*(K:ℚ)^2/(2:ℚ)^K := by
      linarith only [hmono,hpos]
    have hprod := mul_pos hC hsign
    have hf := prefix_lower_frame m K levels.length hm hK (by omega) a b e hb ha he0 heb
    have hlower :
        C m*(profile m K levels-5*(K:ℚ)^2/(2:ℚ)^K)≤
          ∑ j ∈ range (2*m+1),gap (2*m-j) (height a b (cutD m a b e) (2*m-j)) := by
      calc
        _ = C m*profile m K levels-5*(K:ℚ)^2*C m/(2:ℚ)^K := by ring
        _ = C m*baseProfile m K+
            2*(∑ q ∈ Icc 1 levels.length,extraSum m q (tailLevel a b e q) K)-
            5*(K:ℚ)^2*C m/(2:ℚ)^K := by rw [hid]
        _ ≤ _ := hf
    rw [hz] at hlower
    linarith only [hlower,hprod]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def finiteSign_excludes (m J M T : ℕ) (levels : List ℕ)
    (hm : 151≤ m) (hJ0 : 3≤ J) (hJ1 : J≤ 39) (hR : levels.length≤ 7)
    (hM : 151≤ M) (hguard : 3*(3*J+26)+levels.length+12≤ M)
    (a b e : ℤ) (hb : 0< b) (ha : 2*b< a) (hbc : 2*(a-2*b)≤ b)
    (he0 : 0≤ e) (heb : e< b) (hmatch : Matches b (a-2*b) e levels)
    (hT : T≤ tailLevel a b e (levels.length+1))
    (hsign : finiteSign J M T levels) :
    upper (2*m) a b (cutD m a b e)≠ lower (2*m) a b (cutD m a b e) := by
  have hs := finiteSign_values J M T levels hguard hsign
  rw [←profile_value_eq (M+1) (3*J+25) levels (by omega) (by omega) (by omega),
    ←profile_value_eq M (3*J+25) levels hM (by omega) hguard] at hs
  exact bracket_excludes m M (3*J+25) T levels hm hM (by omega)
    (by omega) (by omega) (by omega) a b e hb ha hbc he0 heb hmatch hT hs.1 hs.2


end M6MiddlePrefix


namespace M6MiddleDyadic

open Finset

noncomputable def thirdLower (J L : ℕ) : ℕ :=
  max (3*(J-1)+1) (2*L-J-1)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def prefixBounds_two (S m K J L : ℕ) :
    prefixBounds S m K [J,L]=
      ((baseBounds S m K).1+2*((tailBounds S m 3 J K).1:ℤ)+
         2*((tailBounds S m 4 L K).1:ℤ),
       (baseBounds S m K).2+2*((tailBounds S m 3 J K).2:ℤ)+
         2*((tailBounds S m 4 L K).2:ℤ)) := by
  apply Prod.ext <;> simp [prefixBounds,Finset.sum_range_succ] <;> ring


noncomputable def firstLower (J m : ℕ) : ℤ :=
  (baseBounds (2^112) (m+1) (3*J+25)).1+
    2*((tailBounds (2^112) (m+1) 3 J (3*J+25)).1:ℤ)


noncomputable def firstUpper (J m : ℕ) : ℤ :=
  (baseBounds (2^112) m (3*J+25)).2+
    2*((tailBounds (2^112) m 3 J (3*J+25)).2:ℤ)


noncomputable def reducedSign (J L m : ℕ) (lo hi : ℤ) : Prop :=
  let S := 2^112
  let K := 3*J+25
  (lowerRound S K:ℤ)< lo+2*((tailBounds S (m+1) 4 L K).1:ℤ) ∧
    hi+2*((tailBounds S m 4 L K).2:ℤ)+(upperRound S K 2 (thirdLower J L):ℤ)< 0


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def finiteSign_of_reduced (J L m : ℕ) (lo hi : ℤ)
    (hl : firstLower J m=lo) (hu : firstUpper J m=hi)
    (h : reducedSign J L m lo hi) :
    finiteSign J m (thirdLower J L) [J,L] := by
  dsimp only [firstLower,firstUpper] at hl hu
  dsimp only [finiteSign]
  rw [prefixBounds_two,prefixBounds_two,hl,hu]
  exact h


noncomputable def cacheBundle (J : ℕ) (data ms : List ℕ) (zs : List (ℤ × ℤ)) : Prop :=
  (∀ i : Fin ms.length,
    firstLower J ms[i.val]! = (zs[i.val]!).1 ∧ firstUpper J ms[i.val]! = (zs[i.val]!).2) ∧
  (∀ L : Fin (4*J+21), 2*J-1≤ L.val → data[L.val-(2*J-1)]!≠ 0 →
    ∃ i : Fin ms.length,data[L.val-(2*J-1)]! = ms[i.val]!) ∧
  (∀ i : Fin ms.length,∀ L : Fin (4*J+21),2*J-1≤ L.val →
    data[L.val-(2*J-1)]! = ms[i.val]! →
      reducedSign J L.val ms[i.val]! (zs[i.val]!).1 (zs[i.val]!).2)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate_of_cache (J : ℕ) (data ms : List ℕ) (zs : List (ℤ × ℤ))
    (h : cacheBundle J data ms zs) :
    ∀ L : Fin (4*J+21),2*J-1≤ L.val → data[L.val-(2*J-1)]!≠ 0 →
      finiteSign J data[L.val-(2*J-1)]! (thirdLower J L.val) [J,L.val] := by
  intro L hL hn
  rcases h with ⟨hp,hc,hr⟩
  obtain ⟨i,hi⟩ := hc L hL hn
  have hpre := hp i
  have hred := hr i L hL hi
  have hg := finiteSign_of_reduced J L.val ms[i.val]!
    (zs[i.val]!).1 (zs[i.val]!).2 hpre.1 hpre.2 hred
  simpa only [hi] using hg



noncomputable def table3 : List ℕ := [0,0,0,239,240,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241]

noncomputable def cacheM3 : List ℕ := [239,240,241]

noncomputable def cacheZ3 : List (ℤ × ℤ) := [(-12454602148356501608303088981292,-20987506899646049983822561313772),(-3978222535833562942150894475820,-12454602148356501608303088980724),(4442200451826601808488180784928,-3978222535833562942150894475228)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate3 : ∀ L : Fin 33,5≤ L.val →
    table3[L.val-5]!≠ 0 →
      finiteSign 3 table3[L.val-5]! (thirdLower 3 L.val) [3,L.val] := by
  have h : cacheBundle 3 table3 cacheM3 cacheZ3 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 3 table3 cacheM3 cacheZ3 h


noncomputable def table4 : List ℕ := [0,0,0,517,519,519,520,520,520,520,520,520,520,520,520,520,520,520,520,520,520,520,520,520,520,520,520,520,520,520]

noncomputable def cacheM4 : List ℕ := [517,519,520]

noncomputable def cacheZ4 : List (ℤ × ℤ) := [(-4768691043379414942492815462102,-6962846171422133633919041520648),(-402586956352318892729510201272,-2581950551615087105079413463698),(1769437225182542650089768326596,-402586956352318892729510200560)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate4 : ∀ L : Fin 37,7≤ L.val →
    table4[L.val-7]!≠ 0 →
      finiteSign 4 table4[L.val-7]! (thirdLower 4 L.val) [4,L.val] := by
  have h : cacheBundle 4 table4 cacheM4 cacheZ4 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 4 table4 cacheM4 cacheZ4 h


noncomputable def table5 : List ℕ := [0,0,0,1049,1051,1052,1053,1053,1053,1053,1053,1053,1053,1053,1053,1053,1053,1053,1053,1053,1053,1053,1053,1053,1053,1053,1053,1053,1053,1053,1053,1053]

noncomputable def cacheM5 : List ℕ := [1049,1051,1052,1053]

noncomputable def cacheZ5 : List (ℤ × ℤ) := [(-1910159037520814263908133229220,-2484731413884381514795660146158),(-764055955590111416688620491920,-1336601448625773567248260586616),(-192519876333520583396968042444,-764055955590111416688620491058),(378009461737671313043028980572,-192519876333520583396968041600)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate5 : ∀ L : Fin 41,9≤ L.val →
    table5[L.val-9]!≠ 0 →
      finiteSign 5 table5[L.val-9]! (thirdLower 5 L.val) [5,L.val] := by
  have h : cacheBundle 5 table5 cacheM5 cacheZ5 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 5 table5 cacheM5 cacheZ5 h


noncomputable def table6 : List ℕ := [0,0,2071,2076,2079,2080,2080,2081,2081,2081,2081,2081,2081,2081,2081,2081,2081,2081,2081,2081,2081,2081,2081,2081,2081,2081,2081,2081,2081,2081,2081,2081,2081,2081]

noncomputable def cacheM6 : List ℕ := [2071,2076,2079,2080,2081]

noncomputable def cacheZ6 : List (ℤ × ℤ) := [(-1383631979462020166664844205074,-1534570978583000258924552218864),(-631029856354128821163520338582,-781271876921810823913310432790),(-181135920763603031989811262850,-330962070528809639359061510450),(-31448010683738900423561554822,-181135920763603031989811261904),(118101851077668360367824888076,-31448010683738900423561553860)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate6 : ∀ L : Fin 45,11≤ L.val →
    table6[L.val-11]!≠ 0 →
      finiteSign 6 table6[L.val-11]! (thirdLower 6 L.val) [6,L.val] := by
  have h : cacheBundle 6 table6 cacheM6 cacheZ6 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 6 table6 cacheM6 cacheZ6 h


noncomputable def table7 : List ℕ := [0,0,4072,4078,4081,4082,4083,4083,4083,4083,4083,4083,4083,4083,4083,4083,4083,4083,4083,4083,4083,4083,4083,4083,4083,4083,4083,4083,4083,4083,4083,4083,4083,4083,4083,4083]

noncomputable def cacheM7 : List ℕ := [4072,4078,4081,4082,4083]

noncomputable def cacheZ7 : List (ℤ × ℤ) := [(-411960800533321027151987947728,-451045698037768291565852699302),(-177845257024450960412471060738,-216817695904287125813177829558),(-61040061975905627112230118988,-99956453506680278576618972258),(-22142326023473410140269988870,-61040061975905627112230117930),(16736767764816536402752040656,-22142326023473410140269987824)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate7 : ∀ L : Fin 49,13≤ L.val →
    table7[L.val-13]!≠ 0 →
      finiteSign 7 table7[L.val-13]! (thirdLower 7 L.val) [7,L.val] := by
  have h : cacheBundle 7 table7 cacheM7 cacheZ7 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 7 table7 cacheM7 cacheZ7 h


noncomputable def table8 : List ℕ := [7967,7994,8007,8013,8016,8018,8019,8019,8019,8019,8019,8019,8019,8019,8019,8019,8019,8019,8019,8019,8019,8019,8019,8019,8019,8019,8019,8019,8019,8019,8019,8019,8019,8019,8019,8019,8019,8019]

noncomputable def cacheM8 : List ℕ := [7967,7994,8007,8013,8016,8018,8019]

noncomputable def cacheZ8 : List (ℤ × ℤ) := [(-522129866659172826557155688502,-532263984240004745955751596446),(-249456344172687971676863909118,-259522881175504420909224885180),(-118817616326990027675299610768,-128851855399053903081283188220),(-58664188101856878990324024276,-68683572842457745717051256666),(-28620865307409687712926842652,-38632835249276365900865449250),(-8604333821191409517603852476,-18611365135986466918941854964),(1400229550339990617062089924,-8604333821191409517603851326)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate8 : ∀ L : Fin 53,15≤ L.val →
    table8[L.val-15]!≠ 0 →
      finiteSign 8 table8[L.val-15]! (thirdLower 8 L.val) [8,L.val] := by
  have h : cacheBundle 8 table8 cacheM8 cacheZ8 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 8 table8 cacheM8 cacheZ8 h


noncomputable def table9 : List ℕ := [15754,15782,15796,15802,15806,15807,15808,15809,15809,15809,15809,15809,15809,15809,15809,15809,15809,15809,15809,15809,15809,15809,15809,15809,15809,15809,15809,15809,15809,15809,15809,15809,15809,15809,15809,15809,15809,15809,15809,15809]

noncomputable def cacheM9 : List ℕ := [15754,15782,15796,15802,15806,15807,15808,15809]

noncomputable def cacheZ9 : List (ℤ × ℤ) := [(-139428376813442018654857480724,-141997560363010638161084873276),(-67622675105889935101519476104,-70182801698465805657746156948),(-31814745628173734808782704128,-34370361691427274050549021592),(-16487803335996634365425583218,-19041489963604415591043970660),(-6276269820683594064373791628,-8828671371529557860205855560),(-3724189387459462716157411944,-6276269820683594064373790394),(-1172430011260223855759698812,-3724189387459462716157410746),(1379008368495816470152799070,-1172430011260223855759697586)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate9 : ∀ L : Fin 57,17≤ L.val →
    table9[L.val-17]!≠ 0 →
      finiteSign 9 table9[L.val-17]! (thirdLower 9 L.val) [9,L.val] := by
  have h : cacheBundle 9 table9 cacheM9 cacheZ9 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 9 table9 cacheM9 cacheZ9 h


noncomputable def table10 : List ℕ := [31235,31263,31277,31284,31288,31290,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291,31291]

noncomputable def cacheM10 : List ℕ := [31235,31263,31277,31284,31288,31290,31291]

noncomputable def cacheZ10 : List (ℤ × ℤ) := [(-36168919880413550531987718508,-36817599136988442087261719440),(-18022701219599166197881640322,-18670222318327733204265434310),(-8961741106845780287929434784,-9608684289439883257134238090),(-4434293611017344116525487642,-5080948125636127382875265490),(-1848087738224749135069141626,-2494577386452773576755881264),(-555232058067454805229448364,-1201639296742849921986832044),(91133981740555158181426730,-555232058067454805229447056)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate10 : ∀ L : Fin 61,19≤ L.val →
    table10[L.val-19]!≠ 0 →
      finiteSign 10 table10[L.val-19]! (thirdLower 10 L.val) [10,L.val] := by
  have h : cacheBundle 10 table10 cacheM10 cacheZ10 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 10 table10 cacheM10 cacheZ10 h


noncomputable def table11 : List ℕ := [62088,62117,62132,62139,62143,62144,62145,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146,62146]

noncomputable def cacheM11 : List ℕ := [62088,62117,62132,62139,62143,62144,62145,62146]

noncomputable def cacheZ11 : List (ℤ × ℤ) := [(-9416030463225356808179973392,-9579290135758707902859463690),(-4683783325555811847886832098,-4846890807963419971024737544),(-2237800244554637815162075158,-2400829091421142869917233386),(-1096745032067557798801815208,-1259737201807801028134871212),(-444828736371944960606601242,-607799953311108989935988286),(-281862757001760271241989222,-444828736371944960606599872),(-118902014948071198711252236,-281862757001760271241987846),(44053490041589751956723766,-118902014948071198711250872)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate11 : ∀ L : Fin 65,21≤ L.val →
    table11[L.val-21]!≠ 0 →
      finiteSign 11 table11[L.val-21]! (thirdLower 11 L.val) [11,L.val] := by
  have h : cacheBundle 11 table11 cacheM11 cacheZ11 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 11 table11 cacheM11 cacheZ11 h


noncomputable def table12 : List ℕ := [123675,123704,123719,123726,123730,123732,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733,123733]

noncomputable def cacheM12 : List ℕ := [123675,123704,123719,123726,123730,123732,123733]

noncomputable def cacheZ12 : List (ℤ × ℤ) := [(-2372441548706420934952026844,-2413431787479711888552049744),(-1184012703747316800925735570,-1224983739394879673936144126),(-569526592377314566077247278,-610487700668279373218902260),(-282817360916166056783984614,-323773837675456093657569946),(-118998069551266019405081656,-159951900073711033672237046),(-37092393047764354017840292,-78044900547959778598201336),(3859452965347693784975302,-37092393047764354017838860)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate12 : ∀ L : Fin 69,23≤ L.val →
    table12[L.val-23]!≠ 0 →
      finiteSign 12 table12[L.val-23]! (thirdLower 12 L.val) [12,L.val] := by
  have h : cacheBundle 12 table12 cacheM12 cacheZ12 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 12 table12 cacheM12 cacheZ12 h


noncomputable def table13 : List ℕ := [246714,246743,246758,246765,246769,246771,246772,246772,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773,246773]

noncomputable def cacheM13 : List ℕ := [246714,246743,246758,246765,246769,246771,246772,246773]

noncomputable def cacheZ13 : List (ℤ × ℤ) := [(-599254331722584806875027274,-609529511413882535573799152),(-301310337730955973451042794,-311583103088801501506642536),(-147228845320757280234252758,-157500362219322280192596564),(-75330557204905283196199012,-85601491567024270455444552),(-34247651900784455255492042,-44518253407183996083622676),(-13706698521179071953134486,-23977133605786564493201366),(-3436346645950742177659820,-13706698521179071953132968),(6833922020909643905184682,-3436346645950742177658308)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate13 : ∀ L : Fin 73,25≤ L.val →
    table13[L.val-25]!≠ 0 →
      finiteSign 13 table13[L.val-25]! (thirdLower 13 L.val) [13,L.val] := by
  have h : cacheBundle 13 table13 cacheM13 cacheZ13 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 13 table13 cacheM13 cacheZ13 h


noncomputable def table14 : List ℕ := [492645,492675,492690,492697,492701,492703,492704,492704,492704,492704,492704,492704,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705,492705]

noncomputable def cacheM14 : List ℕ := [492645,492675,492690,492697,492701,492703,492704,492705]

noncomputable def cacheZ14 : List (ℤ × ℤ) := [(-151859042659850336147188926,-154432064646501852327498686),(-74673239198508214381099128,-77245947895139995098731410),(-36083861755256006298039558,-38656413828334639787278016),(-18076289589872731070805738,-20648768576854518150794494),(-7786478047477253017860634,-10358915272373492998529302),(-2641634918708674516413628,-5214051262943499842477822),(-69229014709218599601814,-2641634918708674516412042),(2503166449118425832110548,-69229014709218599600236)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate14 : ∀ L : Fin 77,27≤ L.val →
    table14[L.val-27]!≠ 0 →
      finiteSign 14 table14[L.val-27]! (thirdLower 14 L.val) [14,L.val] := by
  have h : cacheBundle 14 table14 cacheM14 cacheZ14 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 14 table14 cacheM14 cacheZ14 h


noncomputable def table15 : List ℕ := [984349,984379,984394,984401,984405,984407,984408,984408,984408,984408,984408,984408,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409,984409]

noncomputable def cacheM15 : List ℕ := [984349,984379,984394,984401,984405,984407,984408,984409]

noncomputable def cacheZ15 : List (ℤ × ℤ) := [(-38000666374002638958763552,-38644553402421788263313722),(-18684663786695868649406502,-19328511572772523699938688),(-9027103955269682915751010,-9670932121520388196096850),(-4520343414073829448692884,-5164162424712663654787592),(-1945080450764740228910206,-2588894229713046586343702),(-657456816602145999552992,-1301267979729101882647460),(-13646961379887047805414,-657456816602145999551338),(630161585941660488216380,-13646961379887047803764)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate15 : ∀ L : Fin 81,29≤ L.val →
    table15[L.val-29]!≠ 0 →
      finiteSign 15 table15[L.val-29]! (thirdLower 15 L.val) [15,L.val] := by
  have h : cacheBundle 15 table15 cacheM15 cacheZ15 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 15 table15 cacheM15 cacheZ15 h


noncomputable def table16 : List ℕ := [1967585,1967615,1967630,1967637,1967641,1967643,1967644,1967644,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645,1967645]

noncomputable def cacheM16 : List ℕ := [1967585,1967615,1967630,1967637,1967641,1967643,1967644,1967645]

noncomputable def cacheZ16 : List (ℤ × ℤ) := [(-9560913196377488709286616,-9721978065625658194132122),(-4729043243542031613005088,-4890103201561255036905650),(-2313163517565456455572138,-2474221020054443260187370),(-1185765583729107864784154,-1346821940323201951121178),(-541541794332956586317816,-702597496135459795205696),(-219430881819521947401104,-380486256227727161424352),(-58375671108091371619062,-219430881819521947399392),(102679375906814138036358,-58375671108091371617348)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate16 : ∀ L : Fin 85,31≤ L.val →
    table16[L.val-31]!≠ 0 →
      finiteSign 16 table16[L.val-31]! (thirdLower 16 L.val) [16,L.val] := by
  have h : cacheBundle 16 table16 cacheM16 cacheZ16 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 16 table16 cacheM16 cacheZ16 h


noncomputable def table17 : List ℕ := [3933874,3933904,3933919,3933926,3933930,3933932,3933933,3933933,3933933,3933933,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934,3933934]

noncomputable def cacheM17 : List ℕ := [3933874,3933904,3933919,3933926,3933930,3933932,3933933,3933934]

noncomputable def cacheZ17 : List (ℤ × ℤ) := [(-2380164710373285522278968,-2420444436087253249517658),(-1171782461135258568819040,-1212061572517232248304524),(-567598247695839000065040,-607877051917086026649620),(-285647191509427184439886,-325925852390204177190706),(-124532752757638486466392,-164811331729919000909534),(-43975656244317085118722,-84254194262443053002360),(-3697138703244967420032,-43975656244317085116936),(36581358360788915465946,-3697138703244967418250)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate17 : ∀ L : Fin 89,33≤ L.val →
    table17[L.val-33]!≠ 0 →
      finiteSign 17 table17[L.val-33]! (thirdLower 17 L.val) [17,L.val] := by
  have h : cacheBundle 17 table17 cacheM17 cacheZ17 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 17 table17 cacheM17 cacheZ17 h


noncomputable def table18 : List ℕ := [7866255,7866285,7866300,7866307,7866311,7866313,7866314,7866314,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315,7866315]

noncomputable def cacheM18 : List ℕ := [7866255,7866285,7866300,7866307,7866311,7866313,7866314,7866315]

noncomputable def cacheZ18 : List (ℤ × ℤ) := [(-596678374524875795273768,-606750248075182405489506),(-294523358761076249378012,-304595155489240674361842),(-143446715124815274218742,-153518473442238204562930),(-72944478602632109867126,-83016218995117539218054),(-32657542639695136611718,-42729272789380621444690),(-12514090022415824472060,-22585815050707196475314),(-2442367554820044026302,-12514090022415824470204),(7629352352081121429880,-2442367554820044024446)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate18 : ∀ L : Fin 93,35≤ L.val →
    table18[L.val-35]!≠ 0 →
      finiteSign 18 table18[L.val-35]! (thirdLower 18 L.val) [18,L.val] := by
  have h : cacheBundle 18 table18 cacheM18 cacheZ18 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 18 table18 cacheM18 cacheZ18 h


noncomputable def table19 : List ℕ := [15730808,15730838,15730853,15730861,15730865,15730866,15730867,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868,15730868]

noncomputable def cacheM19 : List ℕ := [15730808,15730838,15730853,15730861,15730865,15730866,15730867,15730868]

noncomputable def cacheZ19 : List (ℤ × ℤ) := [(-150690386304477261734080,-153208630999169816525202),(-75143194340391806622368,-77661429430145396164250),(-37369706413696065004230,-39887936701000778863108),(-17223875641112942425362,-19742103367117206527846),(-7150967938718090057784,-9669194384073594654530),(-4632741813524622692704,-7150967938718090055868),(-2114516008493131504100,-4632741813524622690770),(403709476376444565026,-2114516008493131502172)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate19 : ∀ L : Fin 97,37≤ L.val →
    table19[L.val-37]!≠ 0 →
      finiteSign 19 table19[L.val-37]! (thirdLower 19 L.val) [19,L.val] := by
  have h : cacheBundle 19 table19 cacheM19 cacheZ19 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 19 table19 cacheM19 cacheZ19 h


noncomputable def table20 : List ℕ := [31459694,31459724,31459739,31459747,31459751,31459753,31459753,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754,31459754]

noncomputable def cacheM20 : List ℕ := [31459694,31459724,31459739,31459747,31459751,31459753,31459754]

noncomputable def cacheZ20 : List (ℤ × ℤ) := [(-37713822451975055523950,-38343422547206300330338),(-18825838206978891569114,-19455437101440291088488),(-9381859593128043154964,-10011457887205808212610),(-4345074681425225526858,-4974672655298736686276),(-1826683186186288328980,-2456280999957764142986),(-567487678719830763142,-1197085412440311805350),(62110014975158620364,-567487678719830761148)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate20 : ∀ L : Fin 101,39≤ L.val →
    table20[L.val-39]!≠ 0 →
      finiteSign 20 table20[L.val-39]! (thirdLower 20 L.val) [20,L.val] := by
  have h : cacheBundle 20 table20 cacheM20 cacheZ20 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 20 table20 cacheM20 cacheZ20 h


noncomputable def table21 : List ℕ := [62917233,62917263,62917278,62917285,62917289,62917291,62917292,62917292,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293,62917293]

noncomputable def cacheM21 : List ℕ := [62917233,62917263,62917278,62917285,62917289,62917291,62917292,62917293]

noncomputable def cacheZ21 : List (ℤ × ℤ) := [(-9356160614480646401002,-9513566085173322663962),(-4633998820357405324624,-4791404140943209931538),(-2272919611997245455990,-2430324857529694754928),(-1171083033369630122504,-1328488243877198648148),(-541462241374888044720,-698867431868244234248),(-226651875398832885400,-384057055885084338444),(-69246699916133440724,-226651875398832883348),(88158470563014232240,-69246699916133438670)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate21 : ∀ L : Fin 105,41≤ L.val →
    table21[L.val-41]!≠ 0 →
      finiteSign 21 table21[L.val-41]! (thirdLower 21 L.val) [21,L.val] := by
  have h : cacheBundle 21 table21 cacheM21 cacheZ21 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 21 table21 cacheM21 cacheZ21 h


noncomputable def table22 : List ℕ := [125832064,125832094,125832109,125832116,125832120,125832122,125832123,125832123,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124,125832124]

noncomputable def cacheM22 : List ℕ := [125832064,125832094,125832109,125832116,125832120,125832122,125832123,125832124]

noncomputable def cacheZ22 : List (ℤ × ℤ) := [(-2340024299024152571180,-2379376425118106676930),(-1159460807049079720602,-1198812914378935963716),(-569179272157591405706,-608531370105403750248),(-293714604036049413932,-333066697605575754058),(-136306236012637591156,-175658327080286542560),(-57602055753747598874,-96954145570457945404),(-18249966562506530296,-57602055753747596734),(21102122003265273062,-18249966562506528164)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate22 : ∀ L : Fin 109,43≤ L.val →
    table22[L.val-43]!≠ 0 →
      finiteSign 22 table22[L.val-43]! (thirdLower 22 L.val) [22,L.val] := by
  have h : cacheBundle 22 table22 cacheM22 cacheZ22 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 22 table22 cacheM22 cacheZ22 h


noncomputable def table23 : List ℕ := [251661467,251661497,251661512,251661520,251661524,251661526,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527,251661527]

noncomputable def cacheM23 : List ℕ := [251661467,251661497,251661512,251661520,251661524,251661526,251661527]

noncomputable def cacheZ23 : List (ℤ × ℤ) := [(-590074804813394049272,-599912941284188009510),(-294930747045807616300,-304768881171038328370),(-147358744549597638272,-157196877502047040918),(-68653683744677195706,-78491816071643319056),(-29301155218666741588,-39139287232891247636),(-9624891424773930224,-19463023282627633192),(213240354894374820,-9624891424773928028)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate23 : ∀ L : Fin 113,45≤ L.val →
    table23[L.val-45]!≠ 0 →
      finiteSign 23 table23[L.val-45]! (thirdLower 23 L.val) [23,L.val] := by
  have h : cacheBundle 23 table23 cacheM23 cacheZ23 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 23 table23 cacheM23 cacheZ23 h


noncomputable def table24 : List ℕ := [503320003,503320033,503320048,503320056,503320060,503320062,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063,503320063]

noncomputable def cacheM24 : List ℕ := [503320003,503320033,503320048,503320056,503320060,503320062,503320063]

noncomputable def cacheZ24 : List (ℤ × ℤ) := [(-147541256966846804064,-150000805517477843844),(-73754804992498755592,-76214353249930886860),(-36861582303812245482,-39321130414644942202),(-17185197768989275240,-19644745801635612178),(-7347005736136864952,-9806553729690023362),(-2427909778350426878,-4887457752356996384),(31638185882850602,-2427909778350424616)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate24 : ∀ L : Fin 117,47≤ L.val →
    table24[L.val-47]!≠ 0 →
      finiteSign 24 table24[L.val-47]! (thirdLower 24 L.val) [24,L.val] := by
  have h : cacheBundle 24 table24 cacheM24 cacheZ24 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 24 table24 cacheM24 cacheZ24 h


noncomputable def table25 : List ℕ := [1006636792,1006636822,1006636837,1006636844,1006636848,1006636850,1006636851,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852,1006636852]

noncomputable def cacheM25 : List ℕ := [1006636792,1006636822,1006636837,1006636844,1006636848,1006636850,1006636851,1006636852]

noncomputable def cacheZ25 : List (ℤ × ℤ) := [(-36581239343312668168,-37196128457648672728),(-18134566481309071240,-18749455558994972582),(-8911230462620919252,-9526119521981770316),(-4607007081301705042,-5221896132110866240),(-2147450890281750490,-2762339936204231832),(-917672802101792948,-1532561845580934398),(-302783759844319088,-917672802101790618),(312105281191484800,-302783759844316756)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate25 : ∀ L : Fin 121,49≤ L.val →
    table25[L.val-49]!≠ 0 →
      finiteSign 25 table25[L.val-49]! (thirdLower 25 L.val) [25,L.val] := by
  have h : cacheBundle 25 table25 cacheM25 cacheZ25 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 25 table25 cacheM25 cacheZ25 h


noncomputable def table26 : List ℕ := [2013270073,2013270103,2013270118,2013270125,2013270129,2013270131,2013270132,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133,2013270133]

noncomputable def cacheM26 : List ℕ := [2013270073,2013270103,2013270118,2013270125,2013270129,2013270131,2013270132,2013270133]

noncomputable def cacheZ26 : List (ℤ × ℤ) := [(-9145809243461242484,-9299531791883764728),(-4534132861795331150,-4687855405636574184),(-2228294722501765694,-2382017264052369248),(-1152236935923384702,-1305959476405023094),(-537346775523914346,-691069315394715604),(-229901696240434976,-383624235805817592),(-76179156827759220,-229901696240432578),(77543382432207216,-76179156827756824)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate26 : ∀ L : Fin 125,51≤ L.val →
    table26[L.val-51]!≠ 0 →
      finiteSign 26 table26[L.val-51]! (thirdLower 26 L.val) [26,L.val] := by
  have h : cacheBundle 26 table26 cacheM26 cacheZ26 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 26 table26 cacheM26 cacheZ26 h


noncomputable def table27 : List ℕ := [4026536326,4026536356,4026536371,4026536379,4026536383,4026536385,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386,4026536386]

noncomputable def cacheM27 : List ℕ := [4026536326,4026536356,4026536371,4026536379,4026536383,4026536385,4026536386]

noncomputable def cacheZ27 : List (ℤ × ℤ) := [(-2305741165201744436,-2344171838991168886),(-1152820960395179866,-1191251633611943424),(-576360864434333956,-614791537364766952),(-268915481678043126,-307346154455766444),(-115192790758026490,-153623463459395124),(-38331445412550350,-76762118075741612),(99227231554680,-38331445412547888)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate27 : ∀ L : Fin 129,53≤ L.val →
    table27[L.val-53]!≠ 0 →
      finiteSign 27 table27[L.val-53]! (thirdLower 27 L.val) [27,L.val] := by
  have h : cacheBundle 27 table27 cacheM27 cacheZ27 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 27 table27 cacheM27 cacheZ27 h


noncomputable def table28 : List ℕ := [8053068512,8053068542,8053068557,8053068565,8053068569,8053068571,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572,8053068572]

noncomputable def cacheM28 : List ℕ := [8053068512,8053068542,8053068557,8053068565,8053068569,8053068571,8053068572]

noncomputable def cacheZ28 : List (ℤ × ℤ) := [(-576446046314481014,-586053719727891408),(-288215845021626150,-297823518363453878),(-144100745180504116,-153708418486540420),(-67239358818092716,-76847032105040228),(-28808665694153084,-38416338971556280),(-9593319146499820,-19200992419130866),(14354123747654,-9593319146497276)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate28 : ∀ L : Fin 133,55≤ L.val →
    table28[L.val-55]!≠ 0 →
      finiteSign 28 table28[L.val-55]! (thirdLower 28 L.val) [28,L.val] := by
  have h : cacheBundle 28 table28 cacheM28 cacheZ28 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 28 table28 cacheM28 cacheZ28 h


noncomputable def table29 : List ℕ := [16106132551,16106132581,16106132596,16106132603,16106132607,16106132609,16106132610,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611,16106132611]

noncomputable def cacheM29 : List ℕ := [16106132551,16106132581,16106132596,16106132603,16106132607,16106132609,16106132610,16106132611]

noncomputable def cacheZ29 : List (ℤ × ℤ) := [(-142912115669071694,-145314034692765318),(-70854545096876612,-73256464111622392),(-34825759911442226,-37227678921714084),(-18012326847872396,-20414245856056436),(-8404650818108464,-10806569825099488),(-3600812805016104,-6002731811410600),(-1198893798917334,-3600812805013512),(1203025206883194,-1198893798914732)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate29 : ∀ L : Fin 137,57≤ L.val →
    table29[L.val-57]!≠ 0 →
      finiteSign 29 table29[L.val-57]! (thirdLower 29 L.val) [29,L.val] := by
  have h : cacheBundle 29 table29 cacheM29 cacheZ29 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 29 table29 cacheM29 cacheZ29 h


noncomputable def table30 : List ℕ := [32212260282,32212260312,32212260327,32212260334,32212260338,32212260340,32212260341,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342,32212260342]

noncomputable def cacheM30 : List ℕ := [32212260282,32212260312,32212260327,32212260334,32212260338,32212260340,32212260341,32212260342]

noncomputable def cacheZ30 : List (ℤ × ℤ) := [(-35728254939112322,-36328734785313830),(-17713859570325178,-18314339415408192),(-8706661898514530,-9307141743038244),(-4503302987873646,-5103782832136452),(-2101383611184746,-2701863455298458),(-900423923064084,-1500903767103156),(-299944079059618,-900423923061470),(300535764907552,-299944079057004)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate30 : ∀ L : Fin 141,59≤ L.val →
    table30[L.val-59]!≠ 0 →
      finiteSign 30 table30[L.val-59]! (thirdLower 30 L.val) [30,L.val] := by
  have h : cacheBundle 30 table30 cacheM30 cacheZ30 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 30 table30 cacheM30 cacheZ30 h


noncomputable def table31 : List ℕ := [64424515385,64424515415,64424515430,64424515438,64424515442,64424515444,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445,64424515445]

noncomputable def cacheM31 : List ℕ := [64424515385,64424515415,64424515430,64424515438,64424515442,64424515444,64424515445]

noncomputable def cacheZ31 : List (ℤ × ℤ) := [(-9007156232899490,-9157276206570558),(-4503557024854514,-4653676998385728),(-2251757422404998,-2401877395866284),(-1050797634860586,-1200917608284636),(-450317741200244,-600437714605632),(-150077794397988,-300197767794128),(42178996104,-150077794395336)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate31 : ∀ L : Fin 145,61≤ L.val →
    table31[L.val-61]!≠ 0 →
      finiteSign 31 table31[L.val-61]! (thirdLower 31 L.val) [31,L.val] := by
  have h : cacheBundle 31 table31 cacheM31 cacheZ31 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 31 table31 cacheM31 cacheZ31 h


noncomputable def table32 : List ℕ := [128849025221,128849025251,128849025266,128849025274,128849025278,128849025280,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281,128849025281]

noncomputable def cacheM32 : List ℕ := [128849025221,128849025251,128849025266,128849025274,128849025278,128849025280,128849025281]

noncomputable def cacheZ32 : List (ℤ × ℤ) := [(-2251793713162076,-2289323708200576),(-1125893862195404,-1163423857216486),(-562943936908728,-600473931921044),(-262703976809396,-300233971817106),(-112583996773728,-150113991779100),(-37524006759336,-75054001763592),(5988246894,-37524006756656)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate32 : ∀ L : Fin 149,63≤ L.val →
    table32[L.val-63]!≠ 0 →
      finiteSign 32 table32[L.val-63]! (thirdLower 32 L.val) [32,L.val] := by
  have h : cacheBundle 32 table32 cacheM32 cacheZ32 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 32 table32 cacheM32 cacheZ32 h


noncomputable def table33 : List ℕ := [257698044510,257698044540,257698044555,257698044562,257698044566,257698044568,257698044569,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570,257698044570]

noncomputable def cacheM33 : List ℕ := [257698044510,257698044540,257698044555,257698044562,257698044566,257698044568,257698044569,257698044570]

noncomputable def cacheZ33 : List (ℤ × ℤ) := [(-558257842196510,-567640341170860),(-276782872917656,-286165371889828),(-136045388302712,-145427887273910),(-70367895488094,-79750394458650),(-32837899595594,-42220398565880),(-14072901649814,-23455400619936),(-4690402677020,-14072901647078),(4692096295718,-4690402674306)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate33 : ∀ L : Fin 153,65≤ L.val →
    table33[L.val-65]!≠ 0 →
      finiteSign 33 table33[L.val-65]! (thirdLower 33 L.val) [33,L.val] := by
  have h : cacheBundle 33 table33 cacheM33 cacheZ33 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 33 table33 cacheM33 cacheZ33 h


noncomputable def table34 : List ℕ := [515396082691,515396082721,515396082736,515396082743,515396082747,515396082749,515396082750,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751,515396082751]

noncomputable def cacheM34 : List ℕ := [515396082691,515396082721,515396082736,515396082743,515396082747,515396082749,515396082750,515396082751]

noncomputable def cacheZ34 : List (ℤ × ℤ) := [(-139564554684098,-141910179454476),(-69195811492830,-71541436263050),(-34011439900306,-36357064670330),(-17592066491190,-19937691261172),(-8209567400492,-10555192170360),(-3518317855122,-5863942625030),(-1172693082506,-3518317852366),(1172931690104,-1172693079750)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate34 : ∀ L : Fin 157,67≤ L.val →
    table34[L.val-67]!≠ 0 →
      finiteSign 34 table34[L.val-67]! (thirdLower 34 L.val) [34,L.val] := by
  have h : cacheBundle 34 table34 cacheM34 cacheZ34 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 34 table34 cacheM34 cacheZ34 h


noncomputable def table35 : List ℕ := [1030792158644,1030792158674,1030792158689,1030792158697,1030792158701,1030792158703,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704,1030792158704]

noncomputable def cacheM35 : List ℕ := [1030792158644,1030792158674,1030792158689,1030792158697,1030792158701,1030792158703,1030792158704]

noncomputable def cacheZ35 : List (ℤ × ℤ) := [(-35184355077972,-35770761272330),(-17592169164192,-18178575358560),(-8796076207766,-9382482402070),(-4104826631028,-4691232825406),(-1759201842766,-2345608037076),(-586389448618,-1172795642906),(16748450,-586389445836)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate35 : ∀ L : Fin 161,69≤ L.val →
    table35[L.val-69]!≠ 0 →
      finiteSign 35 table35[L.val-69]! (thirdLower 35 L.val) [35,L.val] := by
  have h : cacheBundle 35 table35 cacheM35 cacheZ35 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 35 table35 cacheM35 cacheZ35 h


noncomputable def table36 : List ℕ := [2061584310130,2061584310160,2061584310175,2061584310183,2061584310187,2061584310189,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190,2061584310190]

noncomputable def cacheM36 : List ℕ := [2061584310130,2061584310160,2061584310175,2061584310183,2061584310187,2061584310189,2061584310190]

noncomputable def cacheZ36 : List (ℤ × ℤ) := [(-8796090645240,-8942692192172),(-4398044151412,-4544645698390),(-2199020904538,-2345622451484),(-1026208506204,-1172810053238),(-439802307072,-586403854022),(-146599207536,-293200754476),(2342268,-146599204722)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate36 : ∀ L : Fin 165,71≤ L.val →
    table36[L.val-71]!≠ 0 →
      finiteSign 36 table36[L.val-71]! (thirdLower 36 L.val) [36,L.val] := by
  have h : cacheBundle 36 table36 cacheM36 cacheZ36 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 36 table36 cacheM36 cacheZ36 h


noncomputable def table37 : List ℕ := [4123168612669,4123168612699,4123168612714,4123168612721,4123168612725,4123168612727,4123168612728,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729,4123168612729]

noncomputable def cacheM37 : List ℕ := [4123168612669,4123168612699,4123168612714,4123168612721,4123168612725,4123168612727,4123168612728,4123168612729]

noncomputable def cacheZ37 : List (ℤ × ℤ) := [(-2180697731826,-2217348116548),(-1081186106318,-1117836491050),(-531430293634,-568080678280),(-274877580998,-311527965662),(-128276030914,-164926415588),(-54975255936,-91625640598),(-18324868324,-54975253096),(18325519142,-18324865470)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate37 : ∀ L : Fin 169,73≤ L.val →
    table37[L.val-73]!≠ 0 →
      finiteSign 37 table37[L.val-73]! (thirdLower 37 L.val) [37,L.val] := by
  have h : cacheBundle 37 table37 cacheM37 cacheZ37 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 37 table37 cacheM37 cacheZ37 h


noncomputable def table38 : List ℕ := [8246337217300,8246337217330,8246337217345,8246337217352,8246337217356,8246337217358,8246337217359,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360,8246337217360]

noncomputable def cacheM38 : List ℕ := [8246337217300,8246337217330,8246337217345,8246337217352,8246337217356,8246337217358,8246337217359,8246337217360]

noncomputable def cacheZ38 : List (ℤ × ℤ) := [(-545174470956,-554337064962),(-270296564362,-279459158300),(-132857611014,-142020205010),(-68719432776,-77882026864),(-32069045228,-41231639216),(-13743851478,-22906445472),(-4581254594,-13743848596),(4581342332,-4581251724)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate38 : ∀ L : Fin 173,75≤ L.val →
    table38[L.val-75]!≠ 0 →
      finiteSign 38 table38[L.val-75]! (thirdLower 38 L.val) [38,L.val] := by
  have h : cacheBundle 38 table38 cacheM38 cacheZ38 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 38 table38 cacheM38 cacheZ38 h


noncomputable def table39 : List ℕ := [16492674426103,16492674426133,16492674426148,16492674426156,16492674426160,16492674426162,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163,16492674426163]

noncomputable def cacheM39 : List ℕ := [16492674426103,16492674426133,16492674426148,16492674426156,16492674426160,16492674426162,16492674426163]

noncomputable def cacheZ39 : List (ℤ × ℤ) := [(-137438948726,-139729595056),(-68719472024,-71010118368),(-34359733682,-36650380016),(-16034539864,-18325186156),(-6871942986,-9162589300),(-2290644548,-4581290884),(4680,-2290641646)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def certificate39 : ∀ L : Fin 177,77≤ L.val →
    table39[L.val-77]!≠ 0 →
      finiteSign 39 table39[L.val-77]! (thirdLower 39 L.val) [39,L.val] := by
  have h : cacheBundle 39 table39 cacheM39 cacheZ39 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  exact certificate_of_cache 39 table39 cacheM39 cacheZ39 h



noncomputable def table : ℕ → List ℕ
  | 3 => table3
  | 4 => table4
  | 5 => table5
  | 6 => table6
  | 7 => table7
  | 8 => table8
  | 9 => table9
  | 10 => table10
  | 11 => table11
  | 12 => table12
  | 13 => table13
  | 14 => table14
  | 15 => table15
  | 16 => table16
  | 17 => table17
  | 18 => table18
  | 19 => table19
  | 20 => table20
  | 21 => table21
  | 22 => table22
  | 23 => table23
  | 24 => table24
  | 25 => table25
  | 26 => table26
  | 27 => table27
  | 28 => table28
  | 29 => table29
  | 30 => table30
  | 31 => table31
  | 32 => table32
  | 33 => table33
  | 34 => table34
  | 35 => table35
  | 36 => table36
  | 37 => table37
  | 38 => table38
  | 39 => table39
  | _ => []

def exceptions : List (ℕ × ℕ) := [(3,5),(3,6),(3,7),(4,7),(4,8),(4,9),(5,9),(5,10),(5,11),(6,11),(6,12),(7,13),(7,14)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def witness_guards : ∀ J : Fin 40,3≤ J.val → ∀ L : Fin (4*J.val+21),
    2*J.val-1≤ L.val → (table J.val)[L.val-(2*J.val-1)]!≠ 0 → 151≤ (table J.val)[L.val-(2*J.val-1)]! ∧ 9*J.val+92≤ (table J.val)[L.val-(2*J.val-1)]! := by
  dsimp only [table,exceptions]
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def zero_catalogue : ∀ J : Fin 40,3≤ J.val → ∀ L : Fin (4*J.val+21),
    2*J.val-1≤ L.val → (table J.val)[L.val-(2*J.val-1)]!≠ 0 ∨ (J.val,L.val)∈ exceptions := by
  dsimp only [table,exceptions]
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def all_common (J : ℕ) (hJ0 : 3≤ J) (hJ1 : J≤ 39)
    (L : Fin (4*J+21)) (hL : 2*J-1≤ L.val) (hn : (table J)[L.val-(2*J-1)]!≠ 0) :
    finiteSign J (table J)[L.val-(2*J-1)]! (thirdLower J L.val) [J,L.val] := by
  interval_cases J
  · exact certificate3 L hL hn
  · exact certificate4 L hL hn
  · exact certificate5 L hL hn
  · exact certificate6 L hL hn
  · exact certificate7 L hL hn
  · exact certificate8 L hL hn
  · exact certificate9 L hL hn
  · exact certificate10 L hL hn
  · exact certificate11 L hL hn
  · exact certificate12 L hL hn
  · exact certificate13 L hL hn
  · exact certificate14 L hL hn
  · exact certificate15 L hL hn
  · exact certificate16 L hL hn
  · exact certificate17 L hL hn
  · exact certificate18 L hL hn
  · exact certificate19 L hL hn
  · exact certificate20 L hL hn
  · exact certificate21 L hL hn
  · exact certificate22 L hL hn
  · exact certificate23 L hL hn
  · exact certificate24 L hL hn
  · exact certificate25 L hL hn
  · exact certificate26 L hL hn
  · exact certificate27 L hL hn
  · exact certificate28 L hL hn
  · exact certificate29 L hL hn
  · exact certificate30 L hL hn
  · exact certificate31 L hL hn
  · exact certificate32 L hL hn
  · exact certificate33 L hL hn
  · exact certificate34 L hL hn
  · exact certificate35 L hL hn
  · exact certificate36 L hL hn
  · exact certificate37 L hL hn
  · exact certificate38 L hL hn
  · exact certificate39 L hL hn

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive0 : finiteSign 3 209 13 [3,5,7,9,11] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive1 : finiteSign 3 209 14 [3,5,7,9,12] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive2 : finiteSign 3 210 18 [3,5,7,10,12,14,16] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive3 : finiteSign 3 210 19 [3,5,7,10,12,14,17] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive4 : finiteSign 3 210 19 [3,5,7,10,12,15,17] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive5 : finiteSign 3 211 12 [3,5,8,10] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive6 : finiteSign 3 211 13 [3,5,8,11] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive7 : finiteSign 3 228 13 [3,6,8,11] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive8 : finiteSign 3 229 16 [3,6,9,11,14] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive9 : finiteSign 3 229 16 [3,6,9,12,14] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive10 : finiteSign 3 229 17 [3,6,9,12,15] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive11 : finiteSign 3 229 19 [3,6,9,12,16] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive12 : finiteSign 3 229 16 [3,6,9,13] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive13 : finiteSign 3 229 13 [3,6,10] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive14 : finiteSign 3 236 13 [3,7,10] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive15 : finiteSign 3 236 14 [3,7,11] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive16 : finiteSign 3 236 16 [3,7,12] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive17 : finiteSign 4 484 16 [4,7,10,13] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive18 : finiteSign 4 484 17 [4,7,10,14] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive19 : finiteSign 4 485 17 [4,7,11,14] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive20 : finiteSign 4 485 18 [4,7,11,15] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive21 : finiteSign 4 504 18 [4,8,11,15] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive22 : finiteSign 4 505 22 [4,8,12,15,19] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive23 : finiteSign 4 505 19 [4,8,12,16] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive24 : finiteSign 4 505 21 [4,8,12,17] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive25 : finiteSign 4 505 17 [4,8,13] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive26 : finiteSign 4 513 17 [4,9,13] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive27 : finiteSign 4 513 18 [4,9,14] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive28 : finiteSign 4 513 20 [4,9,15] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive29 : finiteSign 5 1013 21 [5,9,13,17] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive30 : finiteSign 5 1013 22 [5,9,13,18] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive31 : finiteSign 5 1013 18 [5,9,14] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive32 : finiteSign 5 1034 18 [5,10,14] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive33 : finiteSign 5 1035 19 [5,10,15] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive34 : finiteSign 5 1035 21 [5,10,16] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive35 : finiteSign 5 1045 21 [5,11,16] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive36 : finiteSign 5 1045 22 [5,11,17] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive37 : finiteSign 5 1045 24 [5,11,18] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive38 : finiteSign 6 2036 21 [6,11,16] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive39 : finiteSign 6 2036 22 [6,11,17] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive40 : finiteSign 6 2060 22 [6,12,17] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive41 : finiteSign 6 2060 23 [6,12,18] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive42 : finiteSign 6 2060 25 [6,12,19] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive43 : finiteSign 7 4034 25 [7,13,19] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive44 : finiteSign 7 4034 26 [7,13,20] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive45 : finiteSign 7 4059 26 [7,14,20] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive46 : finiteSign 7 4060 27 [7,14,21] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive47 : finiteSign 7 4060 29 [7,14,22] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far3 : finiteSign 3 241 33 [3] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far4 : finiteSign 4 520 37 [4] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far5 : finiteSign 5 1053 41 [5] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far6 : finiteSign 6 2081 45 [6] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far7 : finiteSign 7 4083 49 [7] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far8 : finiteSign 8 8019 53 [8] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far9 : finiteSign 9 15809 57 [9] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far10 : finiteSign 10 31291 61 [10] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far11 : finiteSign 11 62146 65 [11] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far12 : finiteSign 12 123733 69 [12] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far13 : finiteSign 13 246773 73 [13] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far14 : finiteSign 14 492705 77 [14] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far15 : finiteSign 15 984409 81 [15] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far16 : finiteSign 16 1967645 85 [16] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far17 : finiteSign 17 3933934 89 [17] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far18 : finiteSign 18 7866315 93 [18] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far19 : finiteSign 19 15730868 97 [19] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far20 : finiteSign 20 31459754 101 [20] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far21 : finiteSign 21 62917293 105 [21] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far22 : finiteSign 22 125832124 109 [22] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far23 : finiteSign 23 251661527 113 [23] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far24 : finiteSign 24 503320063 117 [24] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far25 : finiteSign 25 1006636852 121 [25] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far26 : finiteSign 26 2013270133 125 [26] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far27 : finiteSign 27 4026536386 129 [27] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far28 : finiteSign 28 8053068572 133 [28] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far29 : finiteSign 29 16106132611 137 [29] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far30 : finiteSign 30 32212260342 141 [30] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far31 : finiteSign 31 64424515445 145 [31] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far32 : finiteSign 32 128849025281 149 [32] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far33 : finiteSign 33 257698044570 153 [33] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far34 : finiteSign 34 515396082751 157 [34] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far35 : finiteSign 35 1030792158704 161 [35] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far36 : finiteSign 36 2061584310190 165 [36] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far37 : finiteSign 37 4123168612729 169 [37] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far38 : finiteSign 38 8246337217360 173 [38] := by
  unfold finiteSign
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far39 : finiteSign 39 16492674426163 177 [39] := by
  unfold finiteSign
  decide +kernel



end M6MiddleDyadic


namespace M6MiddleFinite

open Finset M6Pascal M6MiddleExtras M6MiddlePrefix M6MiddleCells M6MiddleDyadic


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def nextLower_two (J L : ℕ) : nextLower [J,L]=thirdLower J L := by
  norm_num [nextLower,thirdLower,Finset.sup_insert]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive_root_3_5 (m : ℕ) (hm : 151≤ m) (a b e : ℤ)
    (hb : 0< b) (ha : 2*b< a) (hbc : 2*(a-2*b)< b) (he0 : 0≤ e) (heb : e< b)
    (hlevel1 : tailLevel a b e 1=3) (hlevel2 : tailLevel a b e 2=5) :
    upper (2*m) a b (cutD m a b e)≠ lower (2*m) a b (cutD m a b e) := by
  intro heq
  have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 2 3 5
    (by norm_num) hlevel1 hlevel2
  rcases hchoices with hlevel3 | hlevel3 | hlevel3
  · change tailLevel a b e 3=6 at hlevel3
    have hmatch : Matches b (a-2*b) e [3,5,6] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    exact impossible0 b (a-2*b) e (by omega) hbc he0 heb hmatch
  · change tailLevel a b e 3=7 at hlevel3
    have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 3 5 7
      (by norm_num) hlevel2 hlevel3
    rcases hchoices with hlevel4 | hlevel4 | hlevel4
    · change tailLevel a b e 4=8 at hlevel4
      have hmatch : Matches b (a-2*b) e [3,5,7,8] := by
        rintro ⟨i,hi⟩
        change i< 4 at hi
        interval_cases i
        · exact hlevel1
        · exact hlevel2
        · exact hlevel3
        · exact hlevel4
      exact impossible1 b (a-2*b) e (by omega) hbc he0 heb hmatch
    · change tailLevel a b e 4=9 at hlevel4
      have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 4 7 9
        (by norm_num) hlevel3 hlevel4
      rcases hchoices with hlevel5 | hlevel5 | hlevel5
      · change tailLevel a b e 5=10 at hlevel5
        have hmatch : Matches b (a-2*b) e [3,5,7,9,10] := by
          rintro ⟨i,hi⟩
          change i< 5 at hi
          interval_cases i
          · exact hlevel1
          · exact hlevel2
          · exact hlevel3
          · exact hlevel4
          · exact hlevel5
        exact impossible2 b (a-2*b) e (by omega) hbc he0 heb hmatch
      · change tailLevel a b e 5=11 at hlevel5
        have hmatch : Matches b (a-2*b) e [3,5,7,9,11] := by
          rintro ⟨i,hi⟩
          change i< 5 at hi
          interval_cases i
          · exact hlevel1
          · exact hlevel2
          · exact hlevel3
          · exact hlevel4
          · exact hlevel5
        have hT : 13≤ tailLevel a b e 6 := by
          have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [3,5,7,9,11] (by norm_num) hmatch
          change nextLower [3,5,7,9,11]≤ tailLevel a b e 6 at ht
          have he : nextLower [3,5,7,9,11]=13 := by decide +kernel
          rw [he] at ht
          exact ht
        exact (finiteSign_excludes m 3 209 13 [3,5,7,9,11] hm
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          a b e hb ha hbc.le he0 heb hmatch hT adaptive0) heq
      · change tailLevel a b e 5=12 at hlevel5
        have hmatch : Matches b (a-2*b) e [3,5,7,9,12] := by
          rintro ⟨i,hi⟩
          change i< 5 at hi
          interval_cases i
          · exact hlevel1
          · exact hlevel2
          · exact hlevel3
          · exact hlevel4
          · exact hlevel5
        have hT : 14≤ tailLevel a b e 6 := by
          have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [3,5,7,9,12] (by norm_num) hmatch
          change nextLower [3,5,7,9,12]≤ tailLevel a b e 6 at ht
          have he : nextLower [3,5,7,9,12]=14 := by decide +kernel
          rw [he] at ht
          exact ht
        exact (finiteSign_excludes m 3 209 14 [3,5,7,9,12] hm
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          a b e hb ha hbc.le he0 heb hmatch hT adaptive1) heq
    · change tailLevel a b e 4=10 at hlevel4
      have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 4 7 10
        (by norm_num) hlevel3 hlevel4
      rcases hchoices with hlevel5 | hlevel5 | hlevel5
      · change tailLevel a b e 5=12 at hlevel5
        have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 5 10 12
          (by norm_num) hlevel4 hlevel5
        rcases hchoices with hlevel6 | hlevel6 | hlevel6
        · change tailLevel a b e 6=13 at hlevel6
          have hmatch : Matches b (a-2*b) e [3,5,7,10,12,13] := by
            rintro ⟨i,hi⟩
            change i< 6 at hi
            interval_cases i
            · exact hlevel1
            · exact hlevel2
            · exact hlevel3
            · exact hlevel4
            · exact hlevel5
            · exact hlevel6
          exact impossible3 b (a-2*b) e (by omega) hbc he0 heb hmatch
        · change tailLevel a b e 6=14 at hlevel6
          have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 6 12 14
            (by norm_num) hlevel5 hlevel6
          rcases hchoices with hlevel7 | hlevel7 | hlevel7
          · change tailLevel a b e 7=15 at hlevel7
            have hmatch : Matches b (a-2*b) e [3,5,7,10,12,14,15] := by
              rintro ⟨i,hi⟩
              change i< 7 at hi
              interval_cases i
              · exact hlevel1
              · exact hlevel2
              · exact hlevel3
              · exact hlevel4
              · exact hlevel5
              · exact hlevel6
              · exact hlevel7
            exact impossible4 b (a-2*b) e (by omega) hbc he0 heb hmatch
          · change tailLevel a b e 7=16 at hlevel7
            have hmatch : Matches b (a-2*b) e [3,5,7,10,12,14,16] := by
              rintro ⟨i,hi⟩
              change i< 7 at hi
              interval_cases i
              · exact hlevel1
              · exact hlevel2
              · exact hlevel3
              · exact hlevel4
              · exact hlevel5
              · exact hlevel6
              · exact hlevel7
            have hT : 18≤ tailLevel a b e 8 := by
              have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [3,5,7,10,12,14,16] (by norm_num) hmatch
              change nextLower [3,5,7,10,12,14,16]≤ tailLevel a b e 8 at ht
              have he : nextLower [3,5,7,10,12,14,16]=18 := by decide +kernel
              rw [he] at ht
              exact ht
            exact (finiteSign_excludes m 3 210 18 [3,5,7,10,12,14,16] hm
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              a b e hb ha hbc.le he0 heb hmatch hT adaptive2) heq
          · change tailLevel a b e 7=17 at hlevel7
            have hmatch : Matches b (a-2*b) e [3,5,7,10,12,14,17] := by
              rintro ⟨i,hi⟩
              change i< 7 at hi
              interval_cases i
              · exact hlevel1
              · exact hlevel2
              · exact hlevel3
              · exact hlevel4
              · exact hlevel5
              · exact hlevel6
              · exact hlevel7
            have hT : 19≤ tailLevel a b e 8 := by
              have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [3,5,7,10,12,14,17] (by norm_num) hmatch
              change nextLower [3,5,7,10,12,14,17]≤ tailLevel a b e 8 at ht
              have he : nextLower [3,5,7,10,12,14,17]=19 := by decide +kernel
              rw [he] at ht
              exact ht
            exact (finiteSign_excludes m 3 210 19 [3,5,7,10,12,14,17] hm
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              a b e hb ha hbc.le he0 heb hmatch hT adaptive3) heq
        · change tailLevel a b e 6=15 at hlevel6
          have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 6 12 15
            (by norm_num) hlevel5 hlevel6
          rcases hchoices with hlevel7 | hlevel7 | hlevel7
          · change tailLevel a b e 7=17 at hlevel7
            have hmatch : Matches b (a-2*b) e [3,5,7,10,12,15,17] := by
              rintro ⟨i,hi⟩
              change i< 7 at hi
              interval_cases i
              · exact hlevel1
              · exact hlevel2
              · exact hlevel3
              · exact hlevel4
              · exact hlevel5
              · exact hlevel6
              · exact hlevel7
            have hT : 19≤ tailLevel a b e 8 := by
              have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [3,5,7,10,12,15,17] (by norm_num) hmatch
              change nextLower [3,5,7,10,12,15,17]≤ tailLevel a b e 8 at ht
              have he : nextLower [3,5,7,10,12,15,17]=19 := by decide +kernel
              rw [he] at ht
              exact ht
            exact (finiteSign_excludes m 3 210 19 [3,5,7,10,12,15,17] hm
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              a b e hb ha hbc.le he0 heb hmatch hT adaptive4) heq
          · change tailLevel a b e 7=18 at hlevel7
            have hmatch : Matches b (a-2*b) e [3,5,7,10,12,15,18] := by
              rintro ⟨i,hi⟩
              change i< 7 at hi
              interval_cases i
              · exact hlevel1
              · exact hlevel2
              · exact hlevel3
              · exact hlevel4
              · exact hlevel5
              · exact hlevel6
              · exact hlevel7
            exact impossible5 b (a-2*b) e (by omega) hbc he0 heb hmatch
          · change tailLevel a b e 7=19 at hlevel7
            have hmatch : Matches b (a-2*b) e [3,5,7,10,12,15,19] := by
              rintro ⟨i,hi⟩
              change i< 7 at hi
              interval_cases i
              · exact hlevel1
              · exact hlevel2
              · exact hlevel3
              · exact hlevel4
              · exact hlevel5
              · exact hlevel6
              · exact hlevel7
            exact impossible6 b (a-2*b) e (by omega) hbc he0 heb hmatch
      · change tailLevel a b e 5=13 at hlevel5
        have hmatch : Matches b (a-2*b) e [3,5,7,10,13] := by
          rintro ⟨i,hi⟩
          change i< 5 at hi
          interval_cases i
          · exact hlevel1
          · exact hlevel2
          · exact hlevel3
          · exact hlevel4
          · exact hlevel5
        exact impossible7 b (a-2*b) e (by omega) hbc he0 heb hmatch
      · change tailLevel a b e 5=14 at hlevel5
        have hmatch : Matches b (a-2*b) e [3,5,7,10,14] := by
          rintro ⟨i,hi⟩
          change i< 5 at hi
          interval_cases i
          · exact hlevel1
          · exact hlevel2
          · exact hlevel3
          · exact hlevel4
          · exact hlevel5
        exact impossible8 b (a-2*b) e (by omega) hbc he0 heb hmatch
  · change tailLevel a b e 3=8 at hlevel3
    have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 3 5 8
      (by norm_num) hlevel2 hlevel3
    rcases hchoices with hlevel4 | hlevel4 | hlevel4
    · change tailLevel a b e 4=10 at hlevel4
      have hmatch : Matches b (a-2*b) e [3,5,8,10] := by
        rintro ⟨i,hi⟩
        change i< 4 at hi
        interval_cases i
        · exact hlevel1
        · exact hlevel2
        · exact hlevel3
        · exact hlevel4
      have hT : 12≤ tailLevel a b e 5 := by
        have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [3,5,8,10] (by norm_num) hmatch
        change nextLower [3,5,8,10]≤ tailLevel a b e 5 at ht
        have he : nextLower [3,5,8,10]=12 := by decide +kernel
        rw [he] at ht
        exact ht
      exact (finiteSign_excludes m 3 211 12 [3,5,8,10] hm
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        a b e hb ha hbc.le he0 heb hmatch hT adaptive5) heq
    · change tailLevel a b e 4=11 at hlevel4
      have hmatch : Matches b (a-2*b) e [3,5,8,11] := by
        rintro ⟨i,hi⟩
        change i< 4 at hi
        interval_cases i
        · exact hlevel1
        · exact hlevel2
        · exact hlevel3
        · exact hlevel4
      have hT : 13≤ tailLevel a b e 5 := by
        have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [3,5,8,11] (by norm_num) hmatch
        change nextLower [3,5,8,11]≤ tailLevel a b e 5 at ht
        have he : nextLower [3,5,8,11]=13 := by decide +kernel
        rw [he] at ht
        exact ht
      exact (finiteSign_excludes m 3 211 13 [3,5,8,11] hm
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        a b e hb ha hbc.le he0 heb hmatch hT adaptive6) heq
    · change tailLevel a b e 4=12 at hlevel4
      have hmatch : Matches b (a-2*b) e [3,5,8,12] := by
        rintro ⟨i,hi⟩
        change i< 4 at hi
        interval_cases i
        · exact hlevel1
        · exact hlevel2
        · exact hlevel3
        · exact hlevel4
      exact impossible9 b (a-2*b) e (by omega) hbc he0 heb hmatch


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive_root_3_6 (m : ℕ) (hm : 151≤ m) (a b e : ℤ)
    (hb : 0< b) (ha : 2*b< a) (hbc : 2*(a-2*b)< b) (he0 : 0≤ e) (heb : e< b)
    (hlevel1 : tailLevel a b e 1=3) (hlevel2 : tailLevel a b e 2=6) :
    upper (2*m) a b (cutD m a b e)≠ lower (2*m) a b (cutD m a b e) := by
  intro heq
  have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 2 3 6
    (by norm_num) hlevel1 hlevel2
  rcases hchoices with hlevel3 | hlevel3 | hlevel3
  · change tailLevel a b e 3=8 at hlevel3
    have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 3 6 8
      (by norm_num) hlevel2 hlevel3
    rcases hchoices with hlevel4 | hlevel4 | hlevel4
    · change tailLevel a b e 4=9 at hlevel4
      have hmatch : Matches b (a-2*b) e [3,6,8,9] := by
        rintro ⟨i,hi⟩
        change i< 4 at hi
        interval_cases i
        · exact hlevel1
        · exact hlevel2
        · exact hlevel3
        · exact hlevel4
      exact impossible10 b (a-2*b) e (by omega) hbc he0 heb hmatch
    · change tailLevel a b e 4=10 at hlevel4
      have hmatch : Matches b (a-2*b) e [3,6,8,10] := by
        rintro ⟨i,hi⟩
        change i< 4 at hi
        interval_cases i
        · exact hlevel1
        · exact hlevel2
        · exact hlevel3
        · exact hlevel4
      exact impossible11 b (a-2*b) e (by omega) hbc he0 heb hmatch
    · change tailLevel a b e 4=11 at hlevel4
      have hmatch : Matches b (a-2*b) e [3,6,8,11] := by
        rintro ⟨i,hi⟩
        change i< 4 at hi
        interval_cases i
        · exact hlevel1
        · exact hlevel2
        · exact hlevel3
        · exact hlevel4
      have hT : 13≤ tailLevel a b e 5 := by
        have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [3,6,8,11] (by norm_num) hmatch
        change nextLower [3,6,8,11]≤ tailLevel a b e 5 at ht
        have he : nextLower [3,6,8,11]=13 := by decide +kernel
        rw [he] at ht
        exact ht
      exact (finiteSign_excludes m 3 228 13 [3,6,8,11] hm
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        a b e hb ha hbc.le he0 heb hmatch hT adaptive7) heq
  · change tailLevel a b e 3=9 at hlevel3
    have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 3 6 9
      (by norm_num) hlevel2 hlevel3
    rcases hchoices with hlevel4 | hlevel4 | hlevel4
    · change tailLevel a b e 4=11 at hlevel4
      have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 4 9 11
        (by norm_num) hlevel3 hlevel4
      rcases hchoices with hlevel5 | hlevel5 | hlevel5
      · change tailLevel a b e 5=12 at hlevel5
        have hmatch : Matches b (a-2*b) e [3,6,9,11,12] := by
          rintro ⟨i,hi⟩
          change i< 5 at hi
          interval_cases i
          · exact hlevel1
          · exact hlevel2
          · exact hlevel3
          · exact hlevel4
          · exact hlevel5
        exact impossible12 b (a-2*b) e (by omega) hbc he0 heb hmatch
      · change tailLevel a b e 5=13 at hlevel5
        have hmatch : Matches b (a-2*b) e [3,6,9,11,13] := by
          rintro ⟨i,hi⟩
          change i< 5 at hi
          interval_cases i
          · exact hlevel1
          · exact hlevel2
          · exact hlevel3
          · exact hlevel4
          · exact hlevel5
        exact impossible13 b (a-2*b) e (by omega) hbc he0 heb hmatch
      · change tailLevel a b e 5=14 at hlevel5
        have hmatch : Matches b (a-2*b) e [3,6,9,11,14] := by
          rintro ⟨i,hi⟩
          change i< 5 at hi
          interval_cases i
          · exact hlevel1
          · exact hlevel2
          · exact hlevel3
          · exact hlevel4
          · exact hlevel5
        have hT : 16≤ tailLevel a b e 6 := by
          have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [3,6,9,11,14] (by norm_num) hmatch
          change nextLower [3,6,9,11,14]≤ tailLevel a b e 6 at ht
          have he : nextLower [3,6,9,11,14]=16 := by decide +kernel
          rw [he] at ht
          exact ht
        exact (finiteSign_excludes m 3 229 16 [3,6,9,11,14] hm
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          a b e hb ha hbc.le he0 heb hmatch hT adaptive8) heq
    · change tailLevel a b e 4=12 at hlevel4
      have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 4 9 12
        (by norm_num) hlevel3 hlevel4
      rcases hchoices with hlevel5 | hlevel5 | hlevel5
      · change tailLevel a b e 5=14 at hlevel5
        have hmatch : Matches b (a-2*b) e [3,6,9,12,14] := by
          rintro ⟨i,hi⟩
          change i< 5 at hi
          interval_cases i
          · exact hlevel1
          · exact hlevel2
          · exact hlevel3
          · exact hlevel4
          · exact hlevel5
        have hT : 16≤ tailLevel a b e 6 := by
          have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [3,6,9,12,14] (by norm_num) hmatch
          change nextLower [3,6,9,12,14]≤ tailLevel a b e 6 at ht
          have he : nextLower [3,6,9,12,14]=16 := by decide +kernel
          rw [he] at ht
          exact ht
        exact (finiteSign_excludes m 3 229 16 [3,6,9,12,14] hm
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          a b e hb ha hbc.le he0 heb hmatch hT adaptive9) heq
      · change tailLevel a b e 5=15 at hlevel5
        have hmatch : Matches b (a-2*b) e [3,6,9,12,15] := by
          rintro ⟨i,hi⟩
          change i< 5 at hi
          interval_cases i
          · exact hlevel1
          · exact hlevel2
          · exact hlevel3
          · exact hlevel4
          · exact hlevel5
        have hT : 17≤ tailLevel a b e 6 := by
          have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [3,6,9,12,15] (by norm_num) hmatch
          change nextLower [3,6,9,12,15]≤ tailLevel a b e 6 at ht
          have he : nextLower [3,6,9,12,15]=17 := by decide +kernel
          rw [he] at ht
          exact ht
        exact (finiteSign_excludes m 3 229 17 [3,6,9,12,15] hm
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          a b e hb ha hbc.le he0 heb hmatch hT adaptive10) heq
      · change tailLevel a b e 5=16 at hlevel5
        have hmatch : Matches b (a-2*b) e [3,6,9,12,16] := by
          rintro ⟨i,hi⟩
          change i< 5 at hi
          interval_cases i
          · exact hlevel1
          · exact hlevel2
          · exact hlevel3
          · exact hlevel4
          · exact hlevel5
        have hT : 19≤ tailLevel a b e 6 := by
          have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [3,6,9,12,16] (by norm_num) hmatch
          change nextLower [3,6,9,12,16]≤ tailLevel a b e 6 at ht
          have he : nextLower [3,6,9,12,16]=19 := by decide +kernel
          rw [he] at ht
          exact ht
        exact (finiteSign_excludes m 3 229 19 [3,6,9,12,16] hm
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          a b e hb ha hbc.le he0 heb hmatch hT adaptive11) heq
    · change tailLevel a b e 4=13 at hlevel4
      have hmatch : Matches b (a-2*b) e [3,6,9,13] := by
        rintro ⟨i,hi⟩
        change i< 4 at hi
        interval_cases i
        · exact hlevel1
        · exact hlevel2
        · exact hlevel3
        · exact hlevel4
      have hT : 16≤ tailLevel a b e 5 := by
        have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [3,6,9,13] (by norm_num) hmatch
        change nextLower [3,6,9,13]≤ tailLevel a b e 5 at ht
        have he : nextLower [3,6,9,13]=16 := by decide +kernel
        rw [he] at ht
        exact ht
      exact (finiteSign_excludes m 3 229 16 [3,6,9,13] hm
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        a b e hb ha hbc.le he0 heb hmatch hT adaptive12) heq
  · change tailLevel a b e 3=10 at hlevel3
    have hmatch : Matches b (a-2*b) e [3,6,10] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 13≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [3,6,10] (by norm_num) hmatch
      change nextLower [3,6,10]≤ tailLevel a b e 4 at ht
      have he : nextLower [3,6,10]=13 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 3 229 13 [3,6,10] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive13) heq


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive_root_3_7 (m : ℕ) (hm : 151≤ m) (a b e : ℤ)
    (hb : 0< b) (ha : 2*b< a) (hbc : 2*(a-2*b)< b) (he0 : 0≤ e) (heb : e< b)
    (hlevel1 : tailLevel a b e 1=3) (hlevel2 : tailLevel a b e 2=7) :
    upper (2*m) a b (cutD m a b e)≠ lower (2*m) a b (cutD m a b e) := by
  intro heq
  have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 2 3 7
    (by norm_num) hlevel1 hlevel2
  rcases hchoices with hlevel3 | hlevel3 | hlevel3
  · change tailLevel a b e 3=10 at hlevel3
    have hmatch : Matches b (a-2*b) e [3,7,10] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 13≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [3,7,10] (by norm_num) hmatch
      change nextLower [3,7,10]≤ tailLevel a b e 4 at ht
      have he : nextLower [3,7,10]=13 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 3 236 13 [3,7,10] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive14) heq
  · change tailLevel a b e 3=11 at hlevel3
    have hmatch : Matches b (a-2*b) e [3,7,11] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 14≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [3,7,11] (by norm_num) hmatch
      change nextLower [3,7,11]≤ tailLevel a b e 4 at ht
      have he : nextLower [3,7,11]=14 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 3 236 14 [3,7,11] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive15) heq
  · change tailLevel a b e 3=12 at hlevel3
    have hmatch : Matches b (a-2*b) e [3,7,12] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 16≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [3,7,12] (by norm_num) hmatch
      change nextLower [3,7,12]≤ tailLevel a b e 4 at ht
      have he : nextLower [3,7,12]=16 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 3 236 16 [3,7,12] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive16) heq


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive_root_4_7 (m : ℕ) (hm : 151≤ m) (a b e : ℤ)
    (hb : 0< b) (ha : 2*b< a) (hbc : 2*(a-2*b)< b) (he0 : 0≤ e) (heb : e< b)
    (hlevel1 : tailLevel a b e 1=4) (hlevel2 : tailLevel a b e 2=7) :
    upper (2*m) a b (cutD m a b e)≠ lower (2*m) a b (cutD m a b e) := by
  intro heq
  have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 2 4 7
    (by norm_num) hlevel1 hlevel2
  rcases hchoices with hlevel3 | hlevel3 | hlevel3
  · change tailLevel a b e 3=9 at hlevel3
    have hmatch : Matches b (a-2*b) e [4,7,9] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    exact impossible14 b (a-2*b) e (by omega) hbc he0 heb hmatch
  · change tailLevel a b e 3=10 at hlevel3
    have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 3 7 10
      (by norm_num) hlevel2 hlevel3
    rcases hchoices with hlevel4 | hlevel4 | hlevel4
    · change tailLevel a b e 4=12 at hlevel4
      have hmatch : Matches b (a-2*b) e [4,7,10,12] := by
        rintro ⟨i,hi⟩
        change i< 4 at hi
        interval_cases i
        · exact hlevel1
        · exact hlevel2
        · exact hlevel3
        · exact hlevel4
      exact impossible15 b (a-2*b) e (by omega) hbc he0 heb hmatch
    · change tailLevel a b e 4=13 at hlevel4
      have hmatch : Matches b (a-2*b) e [4,7,10,13] := by
        rintro ⟨i,hi⟩
        change i< 4 at hi
        interval_cases i
        · exact hlevel1
        · exact hlevel2
        · exact hlevel3
        · exact hlevel4
      have hT : 16≤ tailLevel a b e 5 := by
        have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [4,7,10,13] (by norm_num) hmatch
        change nextLower [4,7,10,13]≤ tailLevel a b e 5 at ht
        have he : nextLower [4,7,10,13]=16 := by decide +kernel
        rw [he] at ht
        exact ht
      exact (finiteSign_excludes m 4 484 16 [4,7,10,13] hm
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        a b e hb ha hbc.le he0 heb hmatch hT adaptive17) heq
    · change tailLevel a b e 4=14 at hlevel4
      have hmatch : Matches b (a-2*b) e [4,7,10,14] := by
        rintro ⟨i,hi⟩
        change i< 4 at hi
        interval_cases i
        · exact hlevel1
        · exact hlevel2
        · exact hlevel3
        · exact hlevel4
      have hT : 17≤ tailLevel a b e 5 := by
        have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [4,7,10,14] (by norm_num) hmatch
        change nextLower [4,7,10,14]≤ tailLevel a b e 5 at ht
        have he : nextLower [4,7,10,14]=17 := by decide +kernel
        rw [he] at ht
        exact ht
      exact (finiteSign_excludes m 4 484 17 [4,7,10,14] hm
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        a b e hb ha hbc.le he0 heb hmatch hT adaptive18) heq
  · change tailLevel a b e 3=11 at hlevel3
    have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 3 7 11
      (by norm_num) hlevel2 hlevel3
    rcases hchoices with hlevel4 | hlevel4 | hlevel4
    · change tailLevel a b e 4=14 at hlevel4
      have hmatch : Matches b (a-2*b) e [4,7,11,14] := by
        rintro ⟨i,hi⟩
        change i< 4 at hi
        interval_cases i
        · exact hlevel1
        · exact hlevel2
        · exact hlevel3
        · exact hlevel4
      have hT : 17≤ tailLevel a b e 5 := by
        have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [4,7,11,14] (by norm_num) hmatch
        change nextLower [4,7,11,14]≤ tailLevel a b e 5 at ht
        have he : nextLower [4,7,11,14]=17 := by decide +kernel
        rw [he] at ht
        exact ht
      exact (finiteSign_excludes m 4 485 17 [4,7,11,14] hm
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        a b e hb ha hbc.le he0 heb hmatch hT adaptive19) heq
    · change tailLevel a b e 4=15 at hlevel4
      have hmatch : Matches b (a-2*b) e [4,7,11,15] := by
        rintro ⟨i,hi⟩
        change i< 4 at hi
        interval_cases i
        · exact hlevel1
        · exact hlevel2
        · exact hlevel3
        · exact hlevel4
      have hT : 18≤ tailLevel a b e 5 := by
        have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [4,7,11,15] (by norm_num) hmatch
        change nextLower [4,7,11,15]≤ tailLevel a b e 5 at ht
        have he : nextLower [4,7,11,15]=18 := by decide +kernel
        rw [he] at ht
        exact ht
      exact (finiteSign_excludes m 4 485 18 [4,7,11,15] hm
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        a b e hb ha hbc.le he0 heb hmatch hT adaptive20) heq
    · change tailLevel a b e 4=16 at hlevel4
      have hmatch : Matches b (a-2*b) e [4,7,11,16] := by
        rintro ⟨i,hi⟩
        change i< 4 at hi
        interval_cases i
        · exact hlevel1
        · exact hlevel2
        · exact hlevel3
        · exact hlevel4
      exact impossible16 b (a-2*b) e (by omega) hbc he0 heb hmatch


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive_root_4_8 (m : ℕ) (hm : 151≤ m) (a b e : ℤ)
    (hb : 0< b) (ha : 2*b< a) (hbc : 2*(a-2*b)< b) (he0 : 0≤ e) (heb : e< b)
    (hlevel1 : tailLevel a b e 1=4) (hlevel2 : tailLevel a b e 2=8) :
    upper (2*m) a b (cutD m a b e)≠ lower (2*m) a b (cutD m a b e) := by
  intro heq
  have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 2 4 8
    (by norm_num) hlevel1 hlevel2
  rcases hchoices with hlevel3 | hlevel3 | hlevel3
  · change tailLevel a b e 3=11 at hlevel3
    have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 3 8 11
      (by norm_num) hlevel2 hlevel3
    rcases hchoices with hlevel4 | hlevel4 | hlevel4
    · change tailLevel a b e 4=13 at hlevel4
      have hmatch : Matches b (a-2*b) e [4,8,11,13] := by
        rintro ⟨i,hi⟩
        change i< 4 at hi
        interval_cases i
        · exact hlevel1
        · exact hlevel2
        · exact hlevel3
        · exact hlevel4
      exact impossible17 b (a-2*b) e (by omega) hbc he0 heb hmatch
    · change tailLevel a b e 4=14 at hlevel4
      have hmatch : Matches b (a-2*b) e [4,8,11,14] := by
        rintro ⟨i,hi⟩
        change i< 4 at hi
        interval_cases i
        · exact hlevel1
        · exact hlevel2
        · exact hlevel3
        · exact hlevel4
      exact impossible18 b (a-2*b) e (by omega) hbc he0 heb hmatch
    · change tailLevel a b e 4=15 at hlevel4
      have hmatch : Matches b (a-2*b) e [4,8,11,15] := by
        rintro ⟨i,hi⟩
        change i< 4 at hi
        interval_cases i
        · exact hlevel1
        · exact hlevel2
        · exact hlevel3
        · exact hlevel4
      have hT : 18≤ tailLevel a b e 5 := by
        have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [4,8,11,15] (by norm_num) hmatch
        change nextLower [4,8,11,15]≤ tailLevel a b e 5 at ht
        have he : nextLower [4,8,11,15]=18 := by decide +kernel
        rw [he] at ht
        exact ht
      exact (finiteSign_excludes m 4 504 18 [4,8,11,15] hm
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        a b e hb ha hbc.le he0 heb hmatch hT adaptive21) heq
  · change tailLevel a b e 3=12 at hlevel3
    have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 3 8 12
      (by norm_num) hlevel2 hlevel3
    rcases hchoices with hlevel4 | hlevel4 | hlevel4
    · change tailLevel a b e 4=15 at hlevel4
      have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 4 12 15
        (by norm_num) hlevel3 hlevel4
      rcases hchoices with hlevel5 | hlevel5 | hlevel5
      · change tailLevel a b e 5=17 at hlevel5
        have hmatch : Matches b (a-2*b) e [4,8,12,15,17] := by
          rintro ⟨i,hi⟩
          change i< 5 at hi
          interval_cases i
          · exact hlevel1
          · exact hlevel2
          · exact hlevel3
          · exact hlevel4
          · exact hlevel5
        exact impossible19 b (a-2*b) e (by omega) hbc he0 heb hmatch
      · change tailLevel a b e 5=18 at hlevel5
        have hmatch : Matches b (a-2*b) e [4,8,12,15,18] := by
          rintro ⟨i,hi⟩
          change i< 5 at hi
          interval_cases i
          · exact hlevel1
          · exact hlevel2
          · exact hlevel3
          · exact hlevel4
          · exact hlevel5
        exact impossible20 b (a-2*b) e (by omega) hbc he0 heb hmatch
      · change tailLevel a b e 5=19 at hlevel5
        have hmatch : Matches b (a-2*b) e [4,8,12,15,19] := by
          rintro ⟨i,hi⟩
          change i< 5 at hi
          interval_cases i
          · exact hlevel1
          · exact hlevel2
          · exact hlevel3
          · exact hlevel4
          · exact hlevel5
        have hT : 22≤ tailLevel a b e 6 := by
          have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [4,8,12,15,19] (by norm_num) hmatch
          change nextLower [4,8,12,15,19]≤ tailLevel a b e 6 at ht
          have he : nextLower [4,8,12,15,19]=22 := by decide +kernel
          rw [he] at ht
          exact ht
        exact (finiteSign_excludes m 4 505 22 [4,8,12,15,19] hm
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          a b e hb ha hbc.le he0 heb hmatch hT adaptive22) heq
    · change tailLevel a b e 4=16 at hlevel4
      have hmatch : Matches b (a-2*b) e [4,8,12,16] := by
        rintro ⟨i,hi⟩
        change i< 4 at hi
        interval_cases i
        · exact hlevel1
        · exact hlevel2
        · exact hlevel3
        · exact hlevel4
      have hT : 19≤ tailLevel a b e 5 := by
        have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [4,8,12,16] (by norm_num) hmatch
        change nextLower [4,8,12,16]≤ tailLevel a b e 5 at ht
        have he : nextLower [4,8,12,16]=19 := by decide +kernel
        rw [he] at ht
        exact ht
      exact (finiteSign_excludes m 4 505 19 [4,8,12,16] hm
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        a b e hb ha hbc.le he0 heb hmatch hT adaptive23) heq
    · change tailLevel a b e 4=17 at hlevel4
      have hmatch : Matches b (a-2*b) e [4,8,12,17] := by
        rintro ⟨i,hi⟩
        change i< 4 at hi
        interval_cases i
        · exact hlevel1
        · exact hlevel2
        · exact hlevel3
        · exact hlevel4
      have hT : 21≤ tailLevel a b e 5 := by
        have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [4,8,12,17] (by norm_num) hmatch
        change nextLower [4,8,12,17]≤ tailLevel a b e 5 at ht
        have he : nextLower [4,8,12,17]=21 := by decide +kernel
        rw [he] at ht
        exact ht
      exact (finiteSign_excludes m 4 505 21 [4,8,12,17] hm
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        a b e hb ha hbc.le he0 heb hmatch hT adaptive24) heq
  · change tailLevel a b e 3=13 at hlevel3
    have hmatch : Matches b (a-2*b) e [4,8,13] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 17≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [4,8,13] (by norm_num) hmatch
      change nextLower [4,8,13]≤ tailLevel a b e 4 at ht
      have he : nextLower [4,8,13]=17 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 4 505 17 [4,8,13] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive25) heq


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive_root_4_9 (m : ℕ) (hm : 151≤ m) (a b e : ℤ)
    (hb : 0< b) (ha : 2*b< a) (hbc : 2*(a-2*b)< b) (he0 : 0≤ e) (heb : e< b)
    (hlevel1 : tailLevel a b e 1=4) (hlevel2 : tailLevel a b e 2=9) :
    upper (2*m) a b (cutD m a b e)≠ lower (2*m) a b (cutD m a b e) := by
  intro heq
  have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 2 4 9
    (by norm_num) hlevel1 hlevel2
  rcases hchoices with hlevel3 | hlevel3 | hlevel3
  · change tailLevel a b e 3=13 at hlevel3
    have hmatch : Matches b (a-2*b) e [4,9,13] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 17≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [4,9,13] (by norm_num) hmatch
      change nextLower [4,9,13]≤ tailLevel a b e 4 at ht
      have he : nextLower [4,9,13]=17 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 4 513 17 [4,9,13] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive26) heq
  · change tailLevel a b e 3=14 at hlevel3
    have hmatch : Matches b (a-2*b) e [4,9,14] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 18≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [4,9,14] (by norm_num) hmatch
      change nextLower [4,9,14]≤ tailLevel a b e 4 at ht
      have he : nextLower [4,9,14]=18 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 4 513 18 [4,9,14] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive27) heq
  · change tailLevel a b e 3=15 at hlevel3
    have hmatch : Matches b (a-2*b) e [4,9,15] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 20≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [4,9,15] (by norm_num) hmatch
      change nextLower [4,9,15]≤ tailLevel a b e 4 at ht
      have he : nextLower [4,9,15]=20 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 4 513 20 [4,9,15] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive28) heq


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive_root_5_9 (m : ℕ) (hm : 151≤ m) (a b e : ℤ)
    (hb : 0< b) (ha : 2*b< a) (hbc : 2*(a-2*b)< b) (he0 : 0≤ e) (heb : e< b)
    (hlevel1 : tailLevel a b e 1=5) (hlevel2 : tailLevel a b e 2=9) :
    upper (2*m) a b (cutD m a b e)≠ lower (2*m) a b (cutD m a b e) := by
  intro heq
  have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 2 5 9
    (by norm_num) hlevel1 hlevel2
  rcases hchoices with hlevel3 | hlevel3 | hlevel3
  · change tailLevel a b e 3=12 at hlevel3
    have hmatch : Matches b (a-2*b) e [5,9,12] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    exact impossible21 b (a-2*b) e (by omega) hbc he0 heb hmatch
  · change tailLevel a b e 3=13 at hlevel3
    have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 3 9 13
      (by norm_num) hlevel2 hlevel3
    rcases hchoices with hlevel4 | hlevel4 | hlevel4
    · change tailLevel a b e 4=16 at hlevel4
      have hmatch : Matches b (a-2*b) e [5,9,13,16] := by
        rintro ⟨i,hi⟩
        change i< 4 at hi
        interval_cases i
        · exact hlevel1
        · exact hlevel2
        · exact hlevel3
        · exact hlevel4
      exact impossible22 b (a-2*b) e (by omega) hbc he0 heb hmatch
    · change tailLevel a b e 4=17 at hlevel4
      have hmatch : Matches b (a-2*b) e [5,9,13,17] := by
        rintro ⟨i,hi⟩
        change i< 4 at hi
        interval_cases i
        · exact hlevel1
        · exact hlevel2
        · exact hlevel3
        · exact hlevel4
      have hT : 21≤ tailLevel a b e 5 := by
        have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [5,9,13,17] (by norm_num) hmatch
        change nextLower [5,9,13,17]≤ tailLevel a b e 5 at ht
        have he : nextLower [5,9,13,17]=21 := by decide +kernel
        rw [he] at ht
        exact ht
      exact (finiteSign_excludes m 5 1013 21 [5,9,13,17] hm
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        a b e hb ha hbc.le he0 heb hmatch hT adaptive29) heq
    · change tailLevel a b e 4=18 at hlevel4
      have hmatch : Matches b (a-2*b) e [5,9,13,18] := by
        rintro ⟨i,hi⟩
        change i< 4 at hi
        interval_cases i
        · exact hlevel1
        · exact hlevel2
        · exact hlevel3
        · exact hlevel4
      have hT : 22≤ tailLevel a b e 5 := by
        have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [5,9,13,18] (by norm_num) hmatch
        change nextLower [5,9,13,18]≤ tailLevel a b e 5 at ht
        have he : nextLower [5,9,13,18]=22 := by decide +kernel
        rw [he] at ht
        exact ht
      exact (finiteSign_excludes m 5 1013 22 [5,9,13,18] hm
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        a b e hb ha hbc.le he0 heb hmatch hT adaptive30) heq
  · change tailLevel a b e 3=14 at hlevel3
    have hmatch : Matches b (a-2*b) e [5,9,14] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 18≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [5,9,14] (by norm_num) hmatch
      change nextLower [5,9,14]≤ tailLevel a b e 4 at ht
      have he : nextLower [5,9,14]=18 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 5 1013 18 [5,9,14] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive31) heq


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive_root_5_10 (m : ℕ) (hm : 151≤ m) (a b e : ℤ)
    (hb : 0< b) (ha : 2*b< a) (hbc : 2*(a-2*b)< b) (he0 : 0≤ e) (heb : e< b)
    (hlevel1 : tailLevel a b e 1=5) (hlevel2 : tailLevel a b e 2=10) :
    upper (2*m) a b (cutD m a b e)≠ lower (2*m) a b (cutD m a b e) := by
  intro heq
  have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 2 5 10
    (by norm_num) hlevel1 hlevel2
  rcases hchoices with hlevel3 | hlevel3 | hlevel3
  · change tailLevel a b e 3=14 at hlevel3
    have hmatch : Matches b (a-2*b) e [5,10,14] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 18≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [5,10,14] (by norm_num) hmatch
      change nextLower [5,10,14]≤ tailLevel a b e 4 at ht
      have he : nextLower [5,10,14]=18 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 5 1034 18 [5,10,14] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive32) heq
  · change tailLevel a b e 3=15 at hlevel3
    have hmatch : Matches b (a-2*b) e [5,10,15] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 19≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [5,10,15] (by norm_num) hmatch
      change nextLower [5,10,15]≤ tailLevel a b e 4 at ht
      have he : nextLower [5,10,15]=19 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 5 1035 19 [5,10,15] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive33) heq
  · change tailLevel a b e 3=16 at hlevel3
    have hmatch : Matches b (a-2*b) e [5,10,16] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 21≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [5,10,16] (by norm_num) hmatch
      change nextLower [5,10,16]≤ tailLevel a b e 4 at ht
      have he : nextLower [5,10,16]=21 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 5 1035 21 [5,10,16] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive34) heq


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive_root_5_11 (m : ℕ) (hm : 151≤ m) (a b e : ℤ)
    (hb : 0< b) (ha : 2*b< a) (hbc : 2*(a-2*b)< b) (he0 : 0≤ e) (heb : e< b)
    (hlevel1 : tailLevel a b e 1=5) (hlevel2 : tailLevel a b e 2=11) :
    upper (2*m) a b (cutD m a b e)≠ lower (2*m) a b (cutD m a b e) := by
  intro heq
  have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 2 5 11
    (by norm_num) hlevel1 hlevel2
  rcases hchoices with hlevel3 | hlevel3 | hlevel3
  · change tailLevel a b e 3=16 at hlevel3
    have hmatch : Matches b (a-2*b) e [5,11,16] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 21≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [5,11,16] (by norm_num) hmatch
      change nextLower [5,11,16]≤ tailLevel a b e 4 at ht
      have he : nextLower [5,11,16]=21 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 5 1045 21 [5,11,16] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive35) heq
  · change tailLevel a b e 3=17 at hlevel3
    have hmatch : Matches b (a-2*b) e [5,11,17] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 22≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [5,11,17] (by norm_num) hmatch
      change nextLower [5,11,17]≤ tailLevel a b e 4 at ht
      have he : nextLower [5,11,17]=22 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 5 1045 22 [5,11,17] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive36) heq
  · change tailLevel a b e 3=18 at hlevel3
    have hmatch : Matches b (a-2*b) e [5,11,18] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 24≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [5,11,18] (by norm_num) hmatch
      change nextLower [5,11,18]≤ tailLevel a b e 4 at ht
      have he : nextLower [5,11,18]=24 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 5 1045 24 [5,11,18] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive37) heq


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive_root_6_11 (m : ℕ) (hm : 151≤ m) (a b e : ℤ)
    (hb : 0< b) (ha : 2*b< a) (hbc : 2*(a-2*b)< b) (he0 : 0≤ e) (heb : e< b)
    (hlevel1 : tailLevel a b e 1=6) (hlevel2 : tailLevel a b e 2=11) :
    upper (2*m) a b (cutD m a b e)≠ lower (2*m) a b (cutD m a b e) := by
  intro heq
  have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 2 6 11
    (by norm_num) hlevel1 hlevel2
  rcases hchoices with hlevel3 | hlevel3 | hlevel3
  · change tailLevel a b e 3=15 at hlevel3
    have hmatch : Matches b (a-2*b) e [6,11,15] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    exact impossible23 b (a-2*b) e (by omega) hbc he0 heb hmatch
  · change tailLevel a b e 3=16 at hlevel3
    have hmatch : Matches b (a-2*b) e [6,11,16] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 21≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [6,11,16] (by norm_num) hmatch
      change nextLower [6,11,16]≤ tailLevel a b e 4 at ht
      have he : nextLower [6,11,16]=21 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 6 2036 21 [6,11,16] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive38) heq
  · change tailLevel a b e 3=17 at hlevel3
    have hmatch : Matches b (a-2*b) e [6,11,17] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 22≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [6,11,17] (by norm_num) hmatch
      change nextLower [6,11,17]≤ tailLevel a b e 4 at ht
      have he : nextLower [6,11,17]=22 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 6 2036 22 [6,11,17] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive39) heq


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive_root_6_12 (m : ℕ) (hm : 151≤ m) (a b e : ℤ)
    (hb : 0< b) (ha : 2*b< a) (hbc : 2*(a-2*b)< b) (he0 : 0≤ e) (heb : e< b)
    (hlevel1 : tailLevel a b e 1=6) (hlevel2 : tailLevel a b e 2=12) :
    upper (2*m) a b (cutD m a b e)≠ lower (2*m) a b (cutD m a b e) := by
  intro heq
  have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 2 6 12
    (by norm_num) hlevel1 hlevel2
  rcases hchoices with hlevel3 | hlevel3 | hlevel3
  · change tailLevel a b e 3=17 at hlevel3
    have hmatch : Matches b (a-2*b) e [6,12,17] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 22≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [6,12,17] (by norm_num) hmatch
      change nextLower [6,12,17]≤ tailLevel a b e 4 at ht
      have he : nextLower [6,12,17]=22 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 6 2060 22 [6,12,17] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive40) heq
  · change tailLevel a b e 3=18 at hlevel3
    have hmatch : Matches b (a-2*b) e [6,12,18] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 23≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [6,12,18] (by norm_num) hmatch
      change nextLower [6,12,18]≤ tailLevel a b e 4 at ht
      have he : nextLower [6,12,18]=23 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 6 2060 23 [6,12,18] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive41) heq
  · change tailLevel a b e 3=19 at hlevel3
    have hmatch : Matches b (a-2*b) e [6,12,19] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 25≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [6,12,19] (by norm_num) hmatch
      change nextLower [6,12,19]≤ tailLevel a b e 4 at ht
      have he : nextLower [6,12,19]=25 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 6 2060 25 [6,12,19] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive42) heq


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive_root_7_13 (m : ℕ) (hm : 151≤ m) (a b e : ℤ)
    (hb : 0< b) (ha : 2*b< a) (hbc : 2*(a-2*b)< b) (he0 : 0≤ e) (heb : e< b)
    (hlevel1 : tailLevel a b e 1=7) (hlevel2 : tailLevel a b e 2=13) :
    upper (2*m) a b (cutD m a b e)≠ lower (2*m) a b (cutD m a b e) := by
  intro heq
  have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 2 7 13
    (by norm_num) hlevel1 hlevel2
  rcases hchoices with hlevel3 | hlevel3 | hlevel3
  · change tailLevel a b e 3=18 at hlevel3
    have hmatch : Matches b (a-2*b) e [7,13,18] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    exact impossible24 b (a-2*b) e (by omega) hbc he0 heb hmatch
  · change tailLevel a b e 3=19 at hlevel3
    have hmatch : Matches b (a-2*b) e [7,13,19] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 25≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [7,13,19] (by norm_num) hmatch
      change nextLower [7,13,19]≤ tailLevel a b e 4 at ht
      have he : nextLower [7,13,19]=25 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 7 4034 25 [7,13,19] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive43) heq
  · change tailLevel a b e 3=20 at hlevel3
    have hmatch : Matches b (a-2*b) e [7,13,20] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 26≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [7,13,20] (by norm_num) hmatch
      change nextLower [7,13,20]≤ tailLevel a b e 4 at ht
      have he : nextLower [7,13,20]=26 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 7 4034 26 [7,13,20] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive44) heq


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def adaptive_root_7_14 (m : ℕ) (hm : 151≤ m) (a b e : ℤ)
    (hb : 0< b) (ha : 2*b< a) (hbc : 2*(a-2*b)< b) (he0 : 0≤ e) (heb : e< b)
    (hlevel1 : tailLevel a b e 1=7) (hlevel2 : tailLevel a b e 2=14) :
    upper (2*m) a b (cutD m a b e)≠ lower (2*m) a b (cutD m a b e) := by
  intro heq
  have hchoices := next_choices b (a-2*b) e hb (by omega) he0 heb 2 7 14
    (by norm_num) hlevel1 hlevel2
  rcases hchoices with hlevel3 | hlevel3 | hlevel3
  · change tailLevel a b e 3=20 at hlevel3
    have hmatch : Matches b (a-2*b) e [7,14,20] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 26≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [7,14,20] (by norm_num) hmatch
      change nextLower [7,14,20]≤ tailLevel a b e 4 at ht
      have he : nextLower [7,14,20]=26 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 7 4059 26 [7,14,20] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive45) heq
  · change tailLevel a b e 3=21 at hlevel3
    have hmatch : Matches b (a-2*b) e [7,14,21] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 27≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [7,14,21] (by norm_num) hmatch
      change nextLower [7,14,21]≤ tailLevel a b e 4 at ht
      have he : nextLower [7,14,21]=27 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 7 4060 27 [7,14,21] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive46) heq
  · change tailLevel a b e 3=22 at hlevel3
    have hmatch : Matches b (a-2*b) e [7,14,22] := by
      rintro ⟨i,hi⟩
      change i< 3 at hi
      interval_cases i
      · exact hlevel1
      · exact hlevel2
      · exact hlevel3
    have hT : 29≤ tailLevel a b e 4 := by
      have ht := nextLower_bound b (a-2*b) e hb (by omega) he0 heb [7,14,22] (by norm_num) hmatch
      change nextLower [7,14,22]≤ tailLevel a b e 4 at ht
      have he : nextLower [7,14,22]=29 := by decide +kernel
      rw [he] at ht
      exact ht
    exact (finiteSign_excludes m 7 4060 29 [7,14,22] hm
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a b e hb ha hbc.le he0 heb hmatch hT adaptive47) heq


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def far_certificate (J : ℕ) (hJ0 : 3≤ J) (hJ1 : J≤ 39) :
    ∃ M : ℕ,151≤ M ∧ 9*J+91≤ M ∧ finiteSign J M (4*J+21) [J] := by
  interval_cases J
  · exact ⟨241,by norm_num,by norm_num,far3⟩
  · exact ⟨520,by norm_num,by norm_num,far4⟩
  · exact ⟨1053,by norm_num,by norm_num,far5⟩
  · exact ⟨2081,by norm_num,by norm_num,far6⟩
  · exact ⟨4083,by norm_num,by norm_num,far7⟩
  · exact ⟨8019,by norm_num,by norm_num,far8⟩
  · exact ⟨15809,by norm_num,by norm_num,far9⟩
  · exact ⟨31291,by norm_num,by norm_num,far10⟩
  · exact ⟨62146,by norm_num,by norm_num,far11⟩
  · exact ⟨123733,by norm_num,by norm_num,far12⟩
  · exact ⟨246773,by norm_num,by norm_num,far13⟩
  · exact ⟨492705,by norm_num,by norm_num,far14⟩
  · exact ⟨984409,by norm_num,by norm_num,far15⟩
  · exact ⟨1967645,by norm_num,by norm_num,far16⟩
  · exact ⟨3933934,by norm_num,by norm_num,far17⟩
  · exact ⟨7866315,by norm_num,by norm_num,far18⟩
  · exact ⟨15730868,by norm_num,by norm_num,far19⟩
  · exact ⟨31459754,by norm_num,by norm_num,far20⟩
  · exact ⟨62917293,by norm_num,by norm_num,far21⟩
  · exact ⟨125832124,by norm_num,by norm_num,far22⟩
  · exact ⟨251661527,by norm_num,by norm_num,far23⟩
  · exact ⟨503320063,by norm_num,by norm_num,far24⟩
  · exact ⟨1006636852,by norm_num,by norm_num,far25⟩
  · exact ⟨2013270133,by norm_num,by norm_num,far26⟩
  · exact ⟨4026536386,by norm_num,by norm_num,far27⟩
  · exact ⟨8053068572,by norm_num,by norm_num,far28⟩
  · exact ⟨16106132611,by norm_num,by norm_num,far29⟩
  · exact ⟨32212260342,by norm_num,by norm_num,far30⟩
  · exact ⟨64424515445,by norm_num,by norm_num,far31⟩
  · exact ⟨128849025281,by norm_num,by norm_num,far32⟩
  · exact ⟨257698044570,by norm_num,by norm_num,far33⟩
  · exact ⟨515396082751,by norm_num,by norm_num,far34⟩
  · exact ⟨1030792158704,by norm_num,by norm_num,far35⟩
  · exact ⟨2061584310190,by norm_num,by norm_num,far36⟩
  · exact ⟨4123168612729,by norm_num,by norm_num,far37⟩
  · exact ⟨8246337217360,by norm_num,by norm_num,far38⟩
  · exact ⟨16492674426163,by norm_num,by norm_num,far39⟩


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def finite_unequal (m J L : ℕ) (hm : 151≤ m) (hJ0 : 3≤ J) (hJ1 : J≤ 39)
    (a b e : ℤ) (hb : 0< b) (ha : 2*b< a) (hbc : 2*(a-2*b)< b)
    (he0 : 0≤ e) (heb : e< b)
    (hlevel1 : tailLevel a b e 1=J) (hlevel2 : tailLevel a b e 2=L) :
    upper (2*m) a b (cutD m a b e)≠ lower (2*m) a b (cutD m a b e) := by
  have hc : 0< a-2*b := by omega
  have hsecond : 2*tailLevel a b e 1≤ tailLevel a b e 2+1 := by
    simpa only [tailLevel,Nat.cast_one,Nat.cast_ofNat,one_mul] using
      M6EvenLevels.second_level_lower b (a-2*b) e hc he0 heb
  rw [hlevel1,hlevel2] at hsecond
  have hL0 : 2*J-1≤ L := by omega
  by_cases hfar : 4*J+20< L
  · obtain ⟨M,hM,hguard,hsign⟩ := far_certificate J hJ0 hJ1
    have hmatch : Matches b (a-2*b) e [J] := by
      rintro ⟨i,hi⟩
      change i< 1 at hi
      have hi0 : i=0 := by omega
      subst i
      exact hlevel1
    have hT : 4*J+21≤ tailLevel a b e 2 := by rw [hlevel2];omega
    exact finiteSign_excludes m J M (4*J+21) [J] hm hJ0 hJ1
      (by norm_num) hM (by simp only [List.length_cons,List.length_nil];omega)
      a b e hb ha hbc.le he0 heb hmatch hT hsign
  · have hL1 : L< 4*J+21 := by omega
    have hz := zero_catalogue ⟨J,by omega⟩ hJ0 ⟨L,hL1⟩ hL0
    change (table J)[L-(2*J-1)]!≠ 0 ∨ (J,L)∈ exceptions at hz
    rcases hz with hn | hexception
    · have hg := witness_guards ⟨J,by omega⟩ hJ0 ⟨L,hL1⟩ hL0 hn
      change 151≤ (table J)[L-(2*J-1)]! ∧ 9*J+92≤ (table J)[L-(2*J-1)]! at hg
      have hs := all_common J hJ0 hJ1 ⟨L,hL1⟩ hL0 hn
      have hmatch : Matches b (a-2*b) e [J,L] := by
        rintro ⟨i,hi⟩
        change i< 2 at hi
        interval_cases i
        · exact hlevel1
        · exact hlevel2
      have hT : thirdLower J L≤ tailLevel a b e 3 := by
        have ht := nextLower_bound b (a-2*b) e hb hc he0 heb [J,L] (by norm_num) hmatch
        change nextLower [J,L]≤ tailLevel a b e 3 at ht
        rw [nextLower_two] at ht
        exact ht
      exact finiteSign_excludes m J (table J)[L-(2*J-1)]! (thirdLower J L) [J,L]
        hm hJ0 hJ1 (by norm_num) hg.1 (by simp only [List.length_cons,List.length_nil];omega) a b e hb ha hbc.le he0 heb hmatch hT hs
    · simp only [exceptions,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at hexception
      rcases hexception with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact adaptive_root_3_5 m hm a b e hb ha hbc he0 heb hlevel1 hlevel2
      · exact adaptive_root_3_6 m hm a b e hb ha hbc he0 heb hlevel1 hlevel2
      · exact adaptive_root_3_7 m hm a b e hb ha hbc he0 heb hlevel1 hlevel2
      · exact adaptive_root_4_7 m hm a b e hb ha hbc he0 heb hlevel1 hlevel2
      · exact adaptive_root_4_8 m hm a b e hb ha hbc he0 heb hlevel1 hlevel2
      · exact adaptive_root_4_9 m hm a b e hb ha hbc he0 heb hlevel1 hlevel2
      · exact adaptive_root_5_9 m hm a b e hb ha hbc he0 heb hlevel1 hlevel2
      · exact adaptive_root_5_10 m hm a b e hb ha hbc he0 heb hlevel1 hlevel2
      · exact adaptive_root_5_11 m hm a b e hb ha hbc he0 heb hlevel1 hlevel2
      · exact adaptive_root_6_11 m hm a b e hb ha hbc he0 heb hlevel1 hlevel2
      · exact adaptive_root_6_12 m hm a b e hb ha hbc he0 heb hlevel1 hlevel2
      · exact adaptive_root_7_13 m hm a b e hb ha hbc he0 heb hlevel1 hlevel2
      · exact adaptive_root_7_14 m hm a b e hb ha hbc he0 heb hlevel1 hlevel2


end M6MiddleFinite


namespace M6MiddleFrame

open Finset M6Pascal M6EvenMiddle M6MiddleFixedAtoms M6MiddleExtras M6EvenMiddleCut M6MiddleProfile

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def row_lower_two (m K j : ℕ) (hm : 151≤ m) (hguard : 3*K+16≤ m) (hj : j≤ K)
    (a b e : ℤ) (hb : 0< b) (ha : 2*b< a) (he0 : 0≤ e) (heb : e< b)
    (hJ : tailLevel a b e 1≤ 2) :
    baseline m j+2*(if 2≤ j then ((2*m-j).choose (m+2*j-2):ℚ) else 0) ≤
      gap (2*m-j) (height a b (cutD m a b e) (2*m-j)) := by
  let r := 2*m-j
  let t := height a b (cutD m a b e) r
  let b0 := m+2*j-3
  have hlo := height_lower m j hm (by omega) a b e hb ha he0
  change min (r-1) b0≤ t at hlo
  have hbase : b0≤ r-1 := by dsimp only [b0,r];omega
  rw [Nat.min_eq_right hbase] at hlo
  change gap r b0+2*(if 2≤ j then (r.choose (m+2*j-2):ℚ) else 0)≤ gap r t
  by_cases hj2 : 2≤ j
  · have hlev : M6EvenLevels.level (a-2*b) (b-e)≤ j := by
      simpa only [tailLevel,Nat.cast_one,one_mul] using hJ.trans hj2
    have hs := (M6EvenLevels.level_le_iff (a-2*b) (b-e)
      (by linarith only [ha]) (by omega) j).mp hlev
    have hscore : a*(r:ℤ)+b*((b0+1:ℕ):ℤ)≤ cutD m a b e := by
      apply (terminal_score m j 1 (by omega) (by omega) a b e).mpr
      simpa only [Nat.cast_one,one_mul] using hs
    have ht : b0+1≤ t :=
      (height_score r (b0+1) (by omega) (by dsimp only [r,b0];omega)
        a b (cutD m a b e) hb).mp hscore
    have hmono := gap_mono r (b0+1) t ht
    have hshift := gap_shift r b0 1
    simp only [show Icc 1 1=({1}:Finset ℕ) by decide +kernel,sum_singleton] at hshift
    rw [hshift] at hmono
    rw [if_pos hj2]
    have hcol : m+2*j-2=b0+1 := by dsimp only [b0];omega
    rw [hcol]
    exact hmono
  · rw [if_neg hj2,mul_zero,add_zero]
    exact gap_mono r b0 t hlo



noncomputable def firstSum (m K : ℕ) : ℚ :=
  ∑ j ∈ range (K+1),if 2≤ j then ((2*m-j).choose (m+2*j-2):ℚ) else 0



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def lower_two_frame (m K : ℕ) (hm : 151≤ m) (hK : 3≤ K) (hguard : 3*K+16≤ m)
    (a b e : ℤ) (hb : 0< b) (ha : 2*b< a) (he0 : 0≤ e) (heb : e< b)
    (hJ : tailLevel a b e 1≤ 2) :
    C m*baseProfile m K+2*firstSum m K-5*(K:ℚ)^2*C m/(2:ℚ)^K ≤
      ∑ j ∈ range (2*m+1),gap (2*m-j) (height a b (cutD m a b e) (2*m-j)) := by
  have hrow : (∑ j ∈ range (K+1),
      (baseline m j+2*(if 2≤ j then ((2*m-j).choose (m+2*j-2):ℚ) else 0))) ≤
      ∑ j ∈ range (K+1),gap (2*m-j) (height a b (cutD m a b e) (2*m-j)) := by
    apply sum_le_sum
    intro j hj
    have hjN := mem_range.mp hj
    exact row_lower_two m K j hm hguard (by omega) a b e hb ha he0 heb hJ
  rw [sum_add_distrib,←mul_sum] at hrow
  change (∑ j ∈ range (K+1),baseline m j)+2*firstSum m K≤ _ at hrow
  have hb0 := baseline_telescoping m K (by omega) (by omega)
  have hprof := base_identity m K hm hK
  have hbase : (∑ j ∈ range (K+1),baseline m j)=C m*baseProfile m K-baseline m K := by
    linarith only [hb0,hprof]
  rw [hbase] at hrow
  have ht := baseline_terminal_cap m K hm hK (by omega)
  have hP : (0:ℚ)< 2^K := by positivity
  have htd : baseline m K≤ 5*(K:ℚ)^2*C m/(2:ℚ)^K := by
    apply (le_div_iff₀ hP).mpr
    linarith only [ht]
  have htotal := partial_le_total m K hm hK hguard a b e hb ha he0
  linarith only [hrow,htd,htotal]



end M6MiddleFrame


namespace M6MiddleSmall

open Finset M6Pascal M6EvenMiddle M6EvenMiddleCut M6MiddleExtras M6MiddleFrame
  M6MiddleProfile M6MiddleDyadic M6MiddleNumericProfile M6MiddleFixedAtoms


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def firstSum_tail (m : ℕ) (hm : 151≤ m) :
    firstSum m 40=C m*tailValue m 3 2 40 := by
  rw [tail_choose m 3 2 40 (by omega)]
  unfold firstSum
  apply sum_congr rfl
  intro j hj
  rw [show m+2*j+3-5=m+2*j-2 by omega]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def balanced_total_zero (m : ℕ) (a b e : ℤ) (hb : 0< b)
    (heq : upper (2*m) a b (cutD m a b e)=lower (2*m) a b (cutD m a b e)) :
    (∑ j ∈ range (2*m+1),gap (2*m-j) (height a b (cutD m a b e) (2*m-j)))=0 := by
  have hzero := balance_zero (2*m) a b (cutD m a b e) hb heq
  have hr := sum_range_reflect
    (fun r => gap r (height a b (cutD m a b e) r)) (2*m+1)
  calc
    _ = ∑ r ∈ range (2*m+1),gap r (height a b (cutD m a b e) r) := by
      simpa only [Nat.add_sub_cancel] using hr
    _ = 0 := hzero


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def small_unequal (m : ℕ) (hm : 151≤ m) (a b e : ℤ)
    (hb : 0< b) (ha : 2*b< a) (he0 : 0≤ e) (heb : e< b) (hJ : tailLevel a b e 1≤ 2) :
    upper (2*m) a b (cutD m a b e)≠ lower (2*m) a b (cutD m a b e) := by
  intro heq
  have hframe := lower_two_frame m 40 hm (by norm_num) (by omega) a b e hb ha he0 heb hJ
  have hnum := small_positive m hm
  have hC : 0< C m := by
    change 0< M6MiddleRatio.C m
    exact M6MiddleRatio.C_pos m
  have hpositive : 0< C m*baseProfile m 40+2*firstSum m 40-
      5*(40:ℚ)^2*C m/(2:ℚ)^40 := by
    calc
      _ < C m*(baseProfile m 40+2*tailValue m 3 2 40-5*(40:ℚ)^2/(2:ℚ)^40) :=
        mul_pos hC (sub_pos.mpr hnum)
      _ = _ := by rw [firstSum_tail m hm];ring
  rw [balanced_total_zero m a b e hb heq] at hframe
  linarith only [hframe,hpositive]


end M6MiddleSmall



namespace M6MiddleFinite

open M6Pascal M6MiddleExtras


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def below40_unequal (m : ℕ) (hm : 151≤ m) (a b e : ℤ)
    (hb : 0< b) (ha : 2*b< a) (hbc : 2*(a-2*b)< b) (he0 : 0≤ e) (heb : e< b)
    (hJ : tailLevel a b e 1≤ 39) :
    upper (2*m) a b (cutD m a b e)≠ lower (2*m) a b (cutD m a b e) := by
  by_cases hs : tailLevel a b e 1≤ 2
  · exact M6MiddleSmall.small_unequal m hm a b e hb ha he0 heb hs
  · exact finite_unequal m (tailLevel a b e 1) (tailLevel a b e 2) hm (by omega) hJ
      a b e hb ha hbc he0 heb rfl rfl


end M6MiddleFinite

open Finset



namespace M6Pascal



end M6Pascal



namespace M6Pascal


end M6Pascal



namespace M6EvenMiddle


open Finset M6Pascal



end M6EvenMiddle



namespace M6EvenMiddle


open Finset M6Pascal



end M6EvenMiddle



namespace M6EvenMiddle


open Finset M6Pascal



end M6EvenMiddle



namespace M6EvenMiddle


open Finset M6Pascal



end M6EvenMiddle



namespace M6EvenMiddle


end M6EvenMiddle



namespace M6MiddleFixedAtoms


open M6EvenMiddle



end M6MiddleFixedAtoms


namespace M6MiddleCap


open Finset M6Pascal M6EvenMiddle M6MiddleFixedAtoms


end M6MiddleCap


namespace M6EvenMiddleCut


open Finset M6Pascal M6EvenMiddle M6MiddleFixedAtoms M6MiddleCap



end M6EvenMiddleCut



namespace M6EvenMiddleCut


end M6EvenMiddleCut



namespace M6MiddleCoarse


open M6EvenMiddle M6MiddleCap M6MiddleFixedAtoms



end M6MiddleCoarse



namespace M6MiddleWindow


open Finset M6Pascal M6EvenMiddle M6MiddleCap



end M6MiddleWindow




namespace M6MiddleEndpoint


open Finset M6Pascal M6EvenMiddle M6MiddleCap M6MiddleFixedAtoms
  M6MiddleCoarse M6MiddleWindow M6EvenMiddleCut



end M6MiddleEndpoint




namespace M6BinomialBounds


end M6BinomialBounds



namespace M6MiddleNegative


open Finset M6Pascal M6EvenMiddle M6EvenMiddleCut M6MiddleCap M6MiddleFixedAtoms
  M6MiddleWindow M6MiddleCoarse M6BinomialBounds



end M6MiddleNegative



namespace M6MiddleNegative


open Finset


end M6MiddleNegative



namespace M6MiddleNegative


open Finset M6Pascal M6EvenMiddle M6EvenMiddleCut M6MiddleCap M6MiddleFixedAtoms
  M6MiddleWindow M6MiddleCoarse M6BinomialBounds



end M6MiddleNegative



namespace M6EvenLevels



end M6EvenLevels


namespace M6EvenLevels



end M6EvenLevels



namespace M6Pascal


open Finset


end M6Pascal



namespace M6MiddleExtras


open Finset M6Pascal M6EvenMiddle M6MiddleCap M6MiddleFixedAtoms M6EvenLevels M6EvenMiddleCut



end M6MiddleExtras



namespace M6MiddleExtras


open Finset M6Pascal M6EvenMiddle M6MiddleCap M6MiddleFixedAtoms M6EvenMiddleCut



end M6MiddleExtras




namespace M6MiddleRatio



end M6MiddleRatio




namespace M6MiddleRatio



end M6MiddleRatio


namespace M6MiddleMonotonic


open M6MiddleFixedAtoms



end M6MiddleMonotonic


namespace M6MiddleProfile


open Finset M6EvenMiddle M6MiddleFixedAtoms



end M6MiddleProfile



namespace M6MiddleFrame


open Finset M6Pascal M6EvenMiddle M6MiddleFixedAtoms M6MiddleExtras
  M6EvenMiddleCut M6MiddleEndpoint M6MiddleNegative



end M6MiddleFrame



namespace M6MiddleFrame


open Finset M6Pascal M6MiddleExtras M6EvenMiddle M6EvenMiddleCut


end M6MiddleFrame



namespace M6MiddleFrame


open Finset M6Pascal M6EvenMiddle M6MiddleFixedAtoms M6MiddleExtras M6EvenMiddleCut M6EvenLevels M6MiddleProfile M6MiddleCap



end M6MiddleFrame



namespace M6MiddleFrame


open Finset M6Pascal M6EvenMiddle M6MiddleFixedAtoms M6MiddleExtras M6MiddleCap M6MiddleProfile


end M6MiddleFrame



namespace M6MiddleSpacing


open M6EvenLevels Finset



end M6MiddleSpacing



namespace M6MiddleFrame


open Finset M6Pascal M6EvenMiddle M6MiddleExtras M6MiddleProfile M6EvenLevels M6MiddleCap M6MiddleFixedAtoms


end M6MiddleFrame



namespace M6MiddleDyadic



end M6MiddleDyadic





namespace M6MiddleDyadic


open Finset



end M6MiddleDyadic




namespace M6MiddleRatio


end M6MiddleRatio



namespace M6MiddleDyadicChoose


open M6MiddleRatio M6MiddleDyadic



end M6MiddleDyadicChoose



namespace M6MiddleDyadicChoose


open M6MiddleRatio M6MiddleDyadic



end M6MiddleDyadicChoose


namespace M6MiddleDyadic


open Finset



end M6MiddleDyadic







namespace M6MiddleNumericProfile


open Finset M6EvenMiddle M6MiddleFixedAtoms M6MiddleProfile M6MiddleDyadic



end M6MiddleNumericProfile



namespace M6MiddleDyadic


open Finset


end M6MiddleDyadic



namespace M6MiddleNumericProfile


open Finset M6EvenMiddle M6MiddleProfile M6MiddleDyadic



end M6MiddleNumericProfile



namespace M6MiddleDyadic



end M6MiddleDyadic



namespace M6MiddleDyadic


open Finset



end M6MiddleDyadic




namespace M6MiddleCeiling


open M6EvenLevels



end M6MiddleCeiling



namespace M6MiddleCells


open Finset M6EvenLevels M6MiddleCeiling



end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells



namespace M6MiddleCells


end M6MiddleCells





namespace M6MiddlePrefix


open Finset M6EvenMiddle M6MiddleFixedAtoms M6MiddleProfile M6MiddleDyadic M6MiddleNumericProfile



end M6MiddlePrefix




namespace M6MiddlePrefix


open Finset M6Pascal M6EvenMiddle M6EvenMiddleCut M6MiddleFixedAtoms M6MiddleExtras
  M6MiddleFrame M6MiddleProfile M6MiddleDyadic M6MiddleCells



end M6MiddlePrefix


open Finset



namespace M6Pascal



end M6Pascal



namespace M6Pascal


end M6Pascal



namespace M6EvenMiddle


open Finset M6Pascal



end M6EvenMiddle



namespace M6EvenMiddle


open Finset M6Pascal



end M6EvenMiddle



namespace M6EvenMiddle


open Finset M6Pascal



end M6EvenMiddle



namespace M6EvenMiddle


open Finset M6Pascal



end M6EvenMiddle



namespace M6EvenMiddle


end M6EvenMiddle



namespace M6MiddleFixedAtoms


open M6EvenMiddle



end M6MiddleFixedAtoms


namespace M6MiddleCap


open Finset M6Pascal M6EvenMiddle M6MiddleFixedAtoms


end M6MiddleCap


namespace M6EvenMiddleCut


open Finset M6Pascal M6EvenMiddle M6MiddleFixedAtoms M6MiddleCap



end M6EvenMiddleCut



namespace M6EvenMiddleCut


end M6EvenMiddleCut



namespace M6MiddleMonotonic


open M6MiddleFixedAtoms



end M6MiddleMonotonic






namespace M6MiddleRatio



end M6MiddleRatio




namespace M6MiddleRatio



end M6MiddleRatio



namespace M6MiddleRatio


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def down_step (r k : ℕ) (hk : k ≤ r+1) :
    B r k*((r:ℚ)+1) = B (r+1) k*((r:ℚ)+1-k) := by
  have h := congrArg (fun v : ℕ => (v:ℚ)) (Nat.choose_mul_succ_eq r k)
  push_cast [Nat.cast_sub hk] at h
  exact h



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def third_row_product (m : ℕ) (hm : 6 ≤ m) :
    4*B (2*m-3) m*(2*(m:ℚ)-1) = C m*((m:ℚ)-2) := by
  have h1 := down_step (2*m-1) m (by omega)
  have h2 := down_step (2*m-2) m (by omega)
  have h3 := down_step (2*m-3) m (by omega)
  rw [show 2*m-1+1 = 2*m by omega] at h1
  rw [show 2*m-2+1 = 2*m-1 by omega] at h2
  rw [show 2*m-3+1 = 2*m-2 by omega] at h3
  push_cast [Nat.cast_sub (by omega : 1 ≤ 2*m)] at h1
  push_cast [Nat.cast_sub (by omega : 2 ≤ 2*m)] at h2
  push_cast [Nat.cast_sub (by omega : 3 ≤ 2*m)] at h3
  have hm' : (6:ℚ) ≤ m := by exact_mod_cast hm
  unfold C
  apply (mul_right_inj' (show (m:ℚ)-1 ≠ 0 by linarith)).mp
  apply (mul_right_inj' (show (m:ℚ) ≠ 0 by linarith)).mp
  linear_combination
    ((m:ℚ)-1)*((m:ℚ)-2)*h1+
    2*m*((m:ℚ)-2)*h2+
    2*m*(2*(m:ℚ)-1)*h3



def U (m t : ℕ) : ℚ := 8*B (2*m-3) (m+t)/C m



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def U_zero (m : ℕ) (hm : 6 ≤ m) :
    U m 0 = 2*((m:ℚ)-2)/(2*m-1) := by
  have hp := third_row_product m hm
  have hc : C m ≠ 0 := ne_of_gt (C_pos m)
  have hd : 2*(m:ℚ)-1 ≠ 0 := by
    have hm' : (6:ℚ) ≤ m := by exact_mod_cast hm
    linarith
  unfold U
  simp only [Nat.add_zero]
  field_simp [hc,hd]
  linear_combination 2*hp




end M6MiddleRatio



namespace M6MiddleRatio



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def T_step_scaled (m j s : ℕ) (hs : s ≤ 5) (hm : 8*(j+6) ≤ m) :
    T m (j+1) s*((2*(m:ℚ)-j)*((m:ℚ)+2*j-s+1)*((m:ℚ)+2*j-s+2))=
      2*((m:ℚ)-3*j+s)*((m:ℚ)-3*j+s-1)*((m:ℚ)-3*j+s-2)*T m j s := by
  let r := 2*m-j
  let k := m+2*j-s
  have hj : j ≤ 2*m := by omega
  have hk : k+2 ≤ r := by dsimp only [r,k]; omega
  have hh := diagonal_two r k hk
  have hrc : (r:ℚ)=2*m-j := by
    dsimp only [r]
    rw [Nat.cast_sub hj]
    push_cast
    rfl
  have hkc : (k:ℚ)=(m:ℚ)+2*j-s := by
    dsimp only [k]
    rw [Nat.cast_sub (by omega : s ≤ m+2*j)]
    push_cast
    rfl
  rw [hrc,hkc] at hh
  have hrow : 2*m-(j+1)=r-1 := by dsimp only [r]; omega
  have hcol : m+2*(j+1)-s=k+2 := by dsimp only [k]; omega
  unfold T
  rw [hrow,hcol,pow_succ]
  change (2^j*2*B (r-1) (k+2)/C m)*_ = _*(2^j*B r k/C m)
  linear_combination (2^j*2/C m)*hh



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def U_step (m t : ℕ) (hm : 12 ≤ m) (ht : t ≤ 5) :
    U m (t+1)*((m:ℚ)+t+1)=U m t*((m:ℚ)-t-3) := by
  have hk : m+t ≤ 2*m-3 := by omega
  have hp := congrArg (fun v : ℕ => (v:ℚ))
    (Nat.choose_succ_right_eq (2*m-3) (m+t))
  push_cast [Nat.cast_sub hk] at hp
  push_cast [Nat.cast_sub (by omega : 3 ≤ 2*m)] at hp
  simp only [Nat.add_assoc] at hp
  unfold U B
  linear_combination (8/C m)*hp



def initialRow (m : ℚ) : ℕ → ℚ
  | 0 => 2*(m-2)/(2*m-1)
  | t+1 => initialRow m t*(m-(t:ℚ)-3)/(m+(t:ℚ)+1)



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def U_initial (m t : ℕ) (hm : 12 ≤ m) (ht : t ≤ 6) :
    U m t=initialRow m t := by
  induction t with
  | zero => exact U_zero m (by omega)
  | succ t ih =>
    have hi := ih (by omega)
    have hs := U_step m t hm (by omega)
    rw [initialRow,←hi]
    apply (eq_div_iff (show (m:ℚ)+(t:ℚ)+1 ≠ 0 by positivity)).mpr
    exact hs



def initial (m : ℚ) (s : ℕ) : ℚ := initialRow m (6-s)



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def T_initial (m s : ℕ) (hm : 12 ≤ m) (hs : s ≤ 5) :
    T m 3 s=initial m s := by
  have ht : T m 3 s=U m (6-s) := by
    unfold T U
    rw [show m+2*3-s=m+(6-s) by omega]
    norm_num only
  rw [ht]
  exact U_initial m (6-s) hm (by omega)



end M6MiddleRatio




namespace M6MiddleThird


def a (j q : ℚ) : ℚ := j*(1-j)/4-(2*j+q)*(3*j+q)


def log2 (j q : ℚ) : ℚ :=
  -(j-1)*(8*(2*j+q)^2+8*(2*j+q)*j+2*j^2-j)/16


def log3 (j q : ℚ) : ℚ :=
  -(3*j+q-1)^2*(3*j+q)^2/12-(2*j+q)^2*(2*j+q+1)^2/12+j^2*(j-1)^2/96


def b (j q : ℚ) : ℚ := log2 j q+(a j q)^2/2


def c (j q : ℚ) : ℚ := log3 j q+a j q*log2 j q+(a j q)^3/6


def poly (m j q : ℚ) : ℚ := m^3+a j q*m^2+b j q*m+c j q


def den (m j q : ℚ) : ℚ := (2*m-j)*(m+2*j+q+1)*(m+2*j+q+2)


def numer (m j q : ℚ) : ℚ := 2*(m-3*j-q)*(m-3*j-q-1)*(m-3*j-q-2)


def residual (m j q : ℚ) : ℚ :=
  numer m j q*poly m j q-den m j q*poly m (j+1) q


def delta (j : ℚ) : ℚ := 10000*((j+7)^8-(j+6)^8)


def approx (m j q : ℚ) : ℚ := poly m j q/m^3


def fac (m j q : ℚ) : ℚ := numer m j q/den m j q


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def den_pos (m j q : ℚ) (hj : 3 ≤ j) (hm : 8*j+48 ≤ m)
    (hq : -5 ≤ q) : 0 < den m j q := by
  unfold den
  have h1 : 0 < 2*m-j := by linarith only [hj,hm]
  have h2 : 0 < m+2*j+q+1 := by linarith only [hj,hm,hq]
  have h3 : 0 < m+2*j+q+2 := by linarith only [hj,hm,hq]
  exact mul_pos (mul_pos h1 h2) h3



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def cert_minus (m j q : ℚ) (hj : 3 ≤ j) (hm : 8*j+48 ≤ m)
    (hq : q = -5 ∨ q = -4 ∨ q = -3 ∨ q = -2) :
    0 ≤ 384*(delta j*den m j q - m*residual m j q) := by
  let u := j-3
  let v := m-8*j-48
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hj]
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hm]
  rcases hq with rfl | rfl | rfl | rfl

  · have hp : 0 ≤ 45923750000*u^10 +
        15296718750*u^9*v +
        4177989000000*u^9 +
        1681006250*u^8*v^2 +
        1266427731250*u^8*v +
        170793127800000*u^8 +
        61049375*u^7*v^3 +
        125677839375*u^7*v^2 +
        46518324523750*u^7*v +
        4133281714650000*u^7 +
        4082041250*u^6*v^3 +
        4100844251250*u^6*v^2 +
        995928513506500*u^6*v +
        65593268667186000*u^6 +
        116536073750*u^5*v^3 +
        76421058209250*u^5*v^2 +
        13701436951349350*u^5*v +
        713308958247271200*u^5 +
        1848769055000*u^4*v^3 +
        890139359484030*u^4*v^2 +
        125627663328107830*u^4*v +
        5383285203624010720*u^4 +
        17612151231635*u^3*v^3 +
        6636736762633335*u^3*v^2 +
        767686729762461670*u^3*v +
        27839291232725988240*u^3 +
        100758878105510*u^2*v^3 +
        30931268922018406*u^2*v^2 +
        3014730536055166836*u^2*v +
        94408842644073062304*u^2 +
        320534359686552*u*v^3 +
        82385824439737944*u*v^2 +
        6903278123978847504*u*v +
        189570712870300222080*u +
        437401177233216*v^3 +
        96009558423249216*v^2 +
        7022257202853069696*v +
        171144145728596007936 := by positivity
    convert hp using 1 <;> dsimp only [delta,den,residual,numer,poly,a,b,c,log2,log3,u,v] <;> ring

  · have hp : 0 ≤ 45923750000*u^10 +
        15296718750*u^9*v +
        4186773750000*u^9 +
        1681006250*u^8*v^2 +
        1268402975000*u^8*v +
        171544970700000*u^8 +
        61049375*u^7*v^3 +
        125776813125*u^7*v^2 +
        46674086582500*u^7*v +
        4161509676000000*u^7 +
        4080947500*u^6*v^3 +
        4108552065000*u^6*v^2 +
        1001140106706500*u^6*v +
        66207130747014000*u^6 +
        116525705000*u^5*v^3 +
        76650991368000*u^5*v^2 +
        13799750829263050*u^5*v +
        721860176031447600*u^5 +
        1848726861250*u^4*v^3 +
        893825769314280*u^4*v^2 +
        126781115816238980*u^4*v +
        5462569032057064000*u^4 +
        17612057081585*u^3*v^3 +
        6671938134685875*u^3*v^2 +
        776336576316341380*u^3*v +
        28328994152636730720*u^3 +
        100758756929890*u^2*v^3 +
        31132758700614646*u^2*v^2 +
        3055267924865475456*u^2*v +
        96352477761695896320*u^2 +
        320534274638712*u*v^3 +
        83026874277668760*u*v^2 +
        7011861268056689808*u*v +
        194069141348751803520*u +
        437401151872128*v^3 +
        96884355316497984*v^2 +
        7149540553486871616*v +
        175769653803008279040 := by positivity
    convert hp using 1 <;> dsimp only [delta,den,residual,numer,poly,a,b,c,log2,log3,u,v] <;> ring

  · have hp : 0 ≤ 45923750000*u^10 +
        15296718750*u^9*v +
        4195558500000*u^9 +
        1681006250*u^8*v^2 +
        1270378218750*u^8*v +
        172296718950000*u^8 +
        61049375*u^7*v^3 +
        125875786875*u^7*v^2 +
        46829557490000*u^7*v +
        4189768500840000*u^7 +
        4079853750*u^6*v^3 +
        4116203003750*u^6*v^2 +
        1006347934764000*u^6*v +
        66822717544362000*u^6 +
        116512711250*u^5*v^3 +
        76879845126750*u^5*v^2 +
        13898169201397250*u^5*v +
        730450847415184800*u^5 +
        1848661042500*u^4*v^3 +
        897505172892530*u^4*v^2 +
        127937597549544810*u^4*v +
        5542357037095952080*u^4 +
        17611875310535*u^3*v^3 +
        6707116950067455*u^3*v^2 +
        785019735469259600*u^3*v +
        28822638328839434880*u^3 +
        100758468671430*u^2*v^3 +
        31334208854741406*u^2*v^2 +
        3096003713815136472*u^2*v +
        98315046478702633536*u^2 +
        320534026146312*u*v^3 +
        83667887435331720*u*v^2 +
        7121082741161785248*u*v +
        198619258077066136320*u +
        437401061048064*v^3 +
        97759138103570304*v^2 +
        7277697693296934144*v +
        180456811187056994304 := by positivity
    convert hp using 1 <;> dsimp only [delta,den,residual,numer,poly,a,b,c,log2,log3,u,v] <;> ring

  · have hp : 0 ≤ 45923750000*u^10 +
        15296718750*u^9*v +
        4204343250000*u^9 +
        1681006250*u^8*v^2 +
        1272353462500*u^8*v +
        173048372550000*u^8 +
        61049375*u^7*v^3 +
        125974760625*u^7*v^2 +
        46984737246250*u^7*v +
        4218056204670000*u^7 +
        4078760000*u^6*v^3 +
        4123797067500*u^6*v^2 +
        1011551186816500*u^6*v +
        67439954479830000*u^6 +
        116497092500*u^5*v^3 +
        77107507135500*u^5*v^2 +
        13996669342129450*u^5*v +
        739079867256730800*u^5 +
        1848566348750*u^4*v^3 +
        901175531538780*u^4*v^2 +
        129096876220395220*u^4*v +
        5622641026605921040*u^4 +
        17611563498485*u^3*v^3 +
        6742261241088075*u^3*v^2 +
        793735114797003310*u^3*v +
        29320191270164249040*u^3 +
        100757881002530*u^2*v^3 +
        31535586865250206*u^2*v^2 +
        3136935262918446804*u^2*v +
        100296477900278753568*u^2 +
        320533425659112*u*v^3 +
        84308821147498344*u*v^2 +
        7230939317864040864*u*v +
        203220982140658479360*u +
        437400801420864*v^3 +
        98633884580700672*v^2 +
        7406727031766879424*v +
        185205579896375281152 := by positivity
    convert hp using 1 <;> dsimp only [delta,den,residual,numer,poly,a,b,c,log2,log3,u,v] <;> ring

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def cert_plus (m j q : ℚ) (hj : 3 ≤ j) (hm : 8*j+48 ≤ m)
    (hq : q = -5 ∨ q = -4 ∨ q = -3 ∨ q = -2) :
    0 ≤ 384*(delta j*den m j q + m*residual m j q) := by
  let u := j-3
  let v := m-8*j-48
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hj]
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hm]
  rcases hq with rfl | rfl | rfl | rfl

  · have hp : 0 ≤ 46236250000*u^10 +
        15423281250*u^9*v +
        4190139000000*u^9 +
        1698193750*u^8*v^2 +
        1270122668750*u^8*v +
        170983153800000*u^8 +
        61830625*u^7*v^3 +
        126011120625*u^7*v^2 +
        46559374036250*u^7*v +
        4134833331750000*u^7 +
        4089478750*u^6*v^3 +
        4103146788750*u^6*v^2 +
        996157103133500*u^6*v +
        65600615032014000*u^6 +
        116567286250*u^5*v^3 +
        76429481310750*u^5*v^2 +
        13702183405770650*u^5*v +
        713330730968728800*u^5 +
        1848843745000*u^4*v^3 +
        890157984515970*u^4*v^2 +
        125629200902292170*u^4*v +
        5383327255435189280*u^4 +
        17612260928365*u^3*v^3 +
        6636762711286665*u^3*v^2 +
        767688768917858330*u^3*v +
        27839344481168411760*u^3 +
        100758976614490*u^2*v^3 +
        30931291344221594*u^2*v^2 +
        3014732234489473164*u^2*v +
        94408885461936537696*u^2 +
        320534409593448*u*v^3 +
        82385835466822056*u*v^2 +
        6903278935582112496*u*v +
        189570732768816577920*u +
        437401188206784*v^3 +
        96009560790830784*v^2 +
        7022257373103410304*v +
        171144149808939992064 := by positivity
    convert hp using 1 <;> dsimp only [delta,den,residual,numer,poly,a,b,c,log2,log3,u,v] <;> ring

  · have hp : 0 ≤ 46236250000*u^10 +
        15423281250*u^9*v +
        4199786250000*u^9 +
        1698193750*u^8*v^2 +
        1272448225000*u^8*v +
        171768539700000*u^8 +
        61830625*u^7*v^3 +
        126157906875*u^7*v^2 +
        46725373257500*u^7*v +
        4163585133600000*u^7 +
        4090572500*u^6*v^3 +
        4111782015000*u^6*v^2 +
        1001482039853500*u^6*v +
        66218725713786000*u^6 +
        116577655000*u^5*v^3 +
        76665754872000*u^5*v^2 +
        13801119053616950*u^5*v +
        721901691488552400*u^5 +
        1848885938750*u^4*v^3 +
        893866800285720*u^4*v^2 +
        126784608164561020*u^4*v +
        5462667245395736000*u^4 +
        17612355078415*u^3*v^3 +
        6672010163554125*u^3*v^2 +
        776342351217738620*u^3*v +
        28329147796956869280*u^3 +
        100759097790110*u^2*v^3 +
        31132837275065354*u^2*v^2 +
        3055273948327484544*u^2*v +
        96352631342918503680*u^2 +
        320534494641288*u*v^3 +
        83026923167451240*u*v^2 +
        7011864886155150192*u*v +
        194069230521891396480*u +
        437401213567872*v^3 +
        96884368628462016*v^2 +
        7149541510812648384*v +
        175769676749055720960 := by positivity
    convert hp using 1 <;> dsimp only [delta,den,residual,numer,poly,a,b,c,log2,log3,u,v] <;> ring

  · have hp : 0 ≤ 46236250000*u^10 +
        15423281250*u^9*v +
        4209433500000*u^9 +
        1698193750*u^8*v^2 +
        1274773781250*u^8*v +
        172555863450000*u^8 +
        61830625*u^7*v^3 +
        126304693125*u^7*v^2 +
        46891909390000*u^7*v +
        4192445970840000*u^7 +
        4091666250*u^6*v^3 +
        4120474116250*u^6*v^2 +
        1006827084756000*u^6*v +
        66839760412758000*u^6 +
        116590648750*u^5*v^3 +
        76903107833250*u^5*v^2 +
        13900416413962750*u^5*v +
        730521530174575200*u^5 +
        1848951757500*u^4*v^3 +
        897582622307470*u^4*v^2 +
        127944381407255190*u^4*v +
        5542552788337647920*u^4 +
        17612536849465*u^3*v^3 +
        6707280172492545*u^3*v^2 +
        785033069742900400*u^3*v +
        28822999266388725120*u^3 +
        100759386048570*u^2*v^3 +
        31334422830378594*u^2*v^2 +
        3096020297735583528*u^2*v +
        98315473673571286464*u^2 +
        320534743133688*u*v^3 +
        83668047548348280*u*v^2 +
        7121094645239494752*u*v +
        198619552757053543680*u +
        437401304391936*v^3 +
        97759190572269696*v^2 +
        7277701464076505856*v +
        180456901513062045696 := by positivity
    convert hp using 1 <;> dsimp only [delta,den,residual,numer,poly,a,b,c,log2,log3,u,v] <;> ring

  · have hp : 0 ≤ 46236250000*u^10 +
        15423281250*u^9*v +
        4219080750000*u^9 +
        1698193750*u^8*v^2 +
        1277099337500*u^8*v +
        173345125050000*u^8 +
        61830625*u^7*v^3 +
        126451479375*u^7*v^2 +
        47058982433750*u^7*v +
        4221417827970000*u^7 +
        4092760000*u^6*v^3 +
        4129223092500*u^6*v^2 +
        1012193048703500*u^6*v +
        67463793708330000*u^6 +
        116606267500*u^5*v^3 +
        77141652544500*u^5*v^2 +
        14000098212430550*u^5*v +
        739191352168549200*u^5 +
        1849046451250*u^4*v^3 +
        901307489261220*u^4*v^2 +
        129108752938004780*u^4*v +
        5622992076395678960*u^4 +
        17612848661515*u^3*v^3 +
        6742584705791925*u^3*v^2 +
        793762016917556690*u^3*v +
        29320931380633830960*u^3 +
        100759973717470*u^2*v^3 +
        31536080529309794*u^2*v^2 +
        3136973922699473196*u^2*v +
        100297483348709406432*u^2 +
        320535343620888*u*v^3 +
        84309251374741656*u*v^2 +
        7230971438265239136*u*v +
        203221780388887760640*u +
        437401564019136*v^3 +
        98634048826019328*v^2 +
        7406738823411360576*v +
        185205862085325838848 := by positivity
    convert hp using 1 <;> dsimp only [delta,den,residual,numer,poly,a,b,c,log2,log3,u,v] <;> ring

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def cert_cap (m j q : ℚ) (hj : 3 ≤ j) (hm : 8*j+48 ≤ m)
    (hq : q = -5 ∨ q = -4 ∨ q = -3 ∨ q = -2) :
    0 ≤ den m j q-numer m j q := by
  let u := j-3
  let v := m-8*j-48
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hj]
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hm]
  rcases hq with rfl | rfl | rfl | rfl

  · have hp : 0 ≤ 1250*u^3 +
        350*u^2*v +
        26400*u^2 +
        25*u*v^2 +
        4015*u*v +
        158680*u +
        37*v^2 +
        5177*v +
        181158 := by positivity
    convert hp using 1 <;> dsimp only [delta,den,residual,numer,poly,a,b,c,log2,log3,u,v] <;> ring

  · have hp : 0 ≤ 1250*u^3 +
        350*u^2*v +
        26850*u^2 +
        25*u*v^2 +
        4145*u*v +
        167740*u +
        47*v^2 +
        6557*v +
        228840 := by positivity
    convert hp using 1 <;> dsimp only [delta,den,residual,numer,poly,a,b,c,log2,log3,u,v] <;> ring

  · have hp : 0 ≤ 1250*u^3 +
        350*u^2*v +
        27300*u^2 +
        25*u*v^2 +
        4275*u*v +
        176770*u +
        57*v^2 +
        7929*v +
        276012 := by positivity
    convert hp using 1 <;> dsimp only [delta,den,residual,numer,poly,a,b,c,log2,log3,u,v] <;> ring

  · have hp : 0 ≤ 1250*u^3 +
        350*u^2*v +
        27750*u^2 +
        25*u*v^2 +
        4405*u*v +
        185770*u +
        67*v^2 +
        9293*v +
        322686 := by positivity
    convert hp using 1 <;> dsimp only [delta,den,residual,numer,poly,a,b,c,log2,log3,u,v] <;> ring

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def scaled_defect (m j q : ℚ) (hj : 3 ≤ j) (hm : 8*j+48 ≤ m)
    (hq : q = -5 ∨ q = -4 ∨ q = -3 ∨ q = -2) :
    |m^4*(fac m j q*approx m j q-approx m (j+1) q)| ≤ delta j := by
  have hq0 : -5 ≤ q := by rcases hq with rfl | rfl | rfl | rfl <;> norm_num only
  have hd := den_pos m j q hj hm hq0
  have hm0 : m≠ 0 := by linarith only [hj,hm]
  have he :
      m^4*(fac m j q*approx m j q-approx m (j+1) q)=
        m*residual m j q/den m j q := by
    unfold fac approx residual
    field_simp [hm0,ne_of_gt hd] <;> ring
  rw [he,abs_div,abs_of_pos hd]
  apply (div_le_iff₀ hd).mpr
  have hl := cert_minus m j q hj hm hq
  have hh := cert_plus m j q hj hm hq
  exact abs_le.mpr ⟨by linarith only [hh],by linarith only [hl]⟩



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def fac_bounds (m j q : ℚ) (hj : 3 ≤ j) (hm : 8*j+48 ≤ m)
    (hq : q = -5 ∨ q = -4 ∨ q = -3 ∨ q = -2) :
    0 ≤ fac m j q ∧ fac m j q ≤ 1 := by
  have hq0 : -5 ≤ q := by rcases hq with rfl | rfl | rfl | rfl <;> norm_num only
  have hq1 : q ≤ 0 := by rcases hq with rfl | rfl | rfl | rfl <;> norm_num only
  have hd := den_pos m j q hj hm hq0
  have h1 : 0 ≤ m-3*j-q := by linarith only [hj,hm,hq1]
  have h2 : 0 ≤ m-3*j-q-1 := by linarith only [hj,hm,hq1]
  have h3 : 0 ≤ m-3*j-q-2 := by linarith only [hj,hm,hq1]
  have hn : 0 ≤ numer m j q := by unfold numer; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num only) h1) h2) h3
  constructor
  · exact div_nonneg hn hd.le
  · apply (div_le_one hd).mpr
    have hh := cert_cap m j q hj hm hq
    linarith only [hh]



end M6MiddleThird


namespace M6MiddleTaylor


open M6MiddleRatio M6MiddleThird


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def initial_error (m : ℚ) (s : ℕ) (hm : 72 ≤ m) (hs0 : 2 ≤ s) (hs : s ≤ 5) :
    |m^4*(initial m s-approx m 3 (-(s:ℚ)))| ≤ 10000*(9:ℚ)^8 := by
  have hm0 : 0 < m := by linarith only [hm]
  have hden0 : 0 < 2*m-1 := by linarith only [hm]
  let x := m-72
  have hx : 0 ≤ x := by dsimp only [x]; linarith only [hm]
  interval_cases s

  · let d : ℚ := (2*m-1)*(m+1)*(m+2)*(m+3)*(m+4)
    let n : ℚ := m*(m^3*(2*(m-2)*(m-3)*(m-4)*(m-5)*(m-6))-M6MiddleThird.poly m 3 (-2)*d)
    have hd : 0 < d := by dsimp only [d]; positivity
    have he : m^4*(initial m 2-approx m 3 (-(2:ℚ)))=n/d := by
      norm_num only [initial,initialRow,approx,poly,a,b,c,log2,log3,n,d]
      field_simp (disch := first | assumption | positivity | linarith | norm_num only)
      ring

    have hlo : 0 ≤ 384*((10000*(9:ℚ)^8)*d-n) := by
      have hp : 0 ≤ 330598798977552*x^5 + 122156256324337440*x^4 + 18052678046841956400*x^3 + 1333794411074964750240*x^2 + 49267136734416838608768*x + 727841392826231128642560 := by positivity
      convert hp using 1 <;> dsimp only [n,d,x,M6MiddleThird.poly,a,b,c,log2,log3] <;> ring

    have hhi : 0 ≤ 384*((10000*(9:ℚ)^8)*d+n) := by
      have hp : 0 ≤ 330598835582448*x^5 + 122156269645582560*x^4 + 18052679985941403600*x^3 + 1333794552203481329760*x^2 + 49267141869987431471232*x + 727841467576309927357440 := by positivity
      convert hp using 1 <;> dsimp only [n,d,x,M6MiddleThird.poly,a,b,c,log2,log3] <;> ring

    norm_num only [Nat.cast_ofNat,Nat.cast_zero,neg_zero] at he ⊢
    rw [he,abs_div,abs_of_pos hd]
    apply (div_le_iff₀ hd).mpr
    exact abs_le.mpr ⟨by linarith only [hhi],by linarith only [hlo]⟩

  · let d : ℚ := (2*m-1)*(m+1)*(m+2)*(m+3)
    let n : ℚ := m*(m^3*(2*(m-2)*(m-3)*(m-4)*(m-5))-M6MiddleThird.poly m 3 (-3)*d)
    have hd : 0 < d := by dsimp only [d]; positivity
    have he : m^4*(initial m 3-approx m 3 (-(3:ℚ)))=n/d := by
      norm_num only [initial,initialRow,approx,poly,a,b,c,log2,log3,n,d]
      field_simp (disch := first | assumption | positivity | linarith | norm_num only)
      ring

    have hlo : 0 ≤ 384*((10000*(9:ℚ)^8)*d-n) := by
      have hp : 0 ≤ 330598814275152*x^4 + 97030752000650208*x^3 + 10678341703463605872*x^2 + 522240500406345739488*x + 9576860840842618172160 := by positivity
      convert hp using 1 <;> dsimp only [n,d,x,M6MiddleThird.poly,a,b,c,log2,log3] <;> ring

    have hhi : 0 ≤ 384*((10000*(9:ℚ)^8)*d+n) := by
      have hp : 0 ≤ 330598820284848*x^4 + 97030753742709792*x^3 + 10678341892824394128*x^2 + 522240509554212340512*x + 9576861006559237827840 := by positivity
      convert hp using 1 <;> dsimp only [n,d,x,M6MiddleThird.poly,a,b,c,log2,log3] <;> ring

    norm_num only [Nat.cast_ofNat,Nat.cast_zero,neg_zero] at he ⊢
    rw [he,abs_div,abs_of_pos hd]
    apply (div_le_iff₀ hd).mpr
    exact abs_le.mpr ⟨by linarith only [hhi],by linarith only [hlo]⟩

  · let d : ℚ := (2*m-1)*(m+1)*(m+2)
    let n : ℚ := m*(m^3*(2*(m-2)*(m-3)*(m-4))-M6MiddleThird.poly m 3 (-4)*d)
    have hd : 0 < d := by dsimp only [d]; positivity
    have he : m^4*(initial m 4-approx m 3 (-(4:ℚ)))=n/d := by
      norm_num only [initial,initialRow,approx,poly,a,b,c,log2,log3,n,d]
      field_simp (disch := first | assumption | positivity | linarith | norm_num only)
      ring

    have hlo : 0 ≤ 384*((10000*(9:ℚ)^8)*d-n) := by
      have hp : 0 ≤ 330598817016144*x^3 + 72235841518586736*x^2 + 5260653675850175904*x + 127691478883683461376 := by positivity
      convert hp using 1 <;> dsimp only [n,d,x,M6MiddleThird.poly,a,b,c,log2,log3] <;> ring

    have hhi : 0 ≤ 384*((10000*(9:ℚ)^8)*d+n) := by
      have hp : 0 ≤ 330598817543856*x^3 + 72235841632773264*x^2 + 5260653684085824096*x + 127691479081674618624 := by positivity
      convert hp using 1 <;> dsimp only [n,d,x,M6MiddleThird.poly,a,b,c,log2,log3] <;> ring

    norm_num only [Nat.cast_ofNat,Nat.cast_zero,neg_zero] at he ⊢
    rw [he,abs_div,abs_of_pos hd]
    apply (div_le_iff₀ hd).mpr
    exact abs_le.mpr ⟨by linarith only [hhi],by linarith only [hlo]⟩

  · let d : ℚ := (2*m-1)*(m+1)
    let n : ℚ := m*(m^3*(2*(m-2)*(m-3))-M6MiddleThird.poly m 3 (-5)*d)
    have hd : 0 < d := by dsimp only [d]; positivity
    have he : m^4*(initial m 5-approx m 3 (-(5:ℚ)))=n/d := by
      norm_num only [initial,initialRow,approx,poly,a,b,c,log2,log3,n,d]
      field_simp (disch := first | assumption | positivity | linarith | norm_num only)
      ring

    have hlo : 0 ≤ 384*((10000*(9:ℚ)^8)*d-n) := by
      have hp : 0 ≤ 330598817273616*x^2 + 47771529096043536*x + 1725560526760069248 := by positivity
      convert hp using 1 <;> dsimp only [n,d,x,M6MiddleThird.poly,a,b,c,log2,log3] <;> ring

    have hhi : 0 ≤ 384*((10000*(9:ℚ)^8)*d+n) := by
      have hp : 0 ≤ 330598817286384*x^2 + 47771529097876464*x + 1725560526825850752 := by positivity
      convert hp using 1 <;> dsimp only [n,d,x,M6MiddleThird.poly,a,b,c,log2,log3] <;> ring

    norm_num only [Nat.cast_ofNat,Nat.cast_zero,neg_zero] at he ⊢
    rw [he,abs_div,abs_of_pos hd]
    apply (div_le_iff₀ hd).mpr
    exact abs_le.mpr ⟨by linarith only [hhi],by linarith only [hlo]⟩



end M6MiddleTaylor


namespace M6MiddleThird


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def propagate (m j q t : ℚ) (hj : 3 ≤ j) (hm : 8*j+48 ≤ m)
    (hq : q = -5 ∨ q = -4 ∨ q = -3 ∨ q = -2)
    (he : |m^4*(t-approx m j q)| ≤ 10000*(j+6)^8) :
    |m^4*(fac m j q*t-approx m (j+1) q)| ≤ 10000*(j+7)^8 := by
  have hf := fac_bounds m j q hj hm hq
  have hd := scaled_defect m j q hj hm hq
  have ha : |fac m j q| ≤ 1 := by rw [abs_of_nonneg hf.1]; exact hf.2
  have hh : m^4*(fac m j q*t-approx m (j+1) q) =
      fac m j q*(m^4*(t-approx m j q))+
        m^4*(fac m j q*approx m j q-approx m (j+1) q) := by ring
  have hb : |fac m j q*(m^4*(t-approx m j q))| ≤ 10000*(j+6)^8 := by
    calc
      _ = |fac m j q| * |m^4*(t-approx m j q)| := abs_mul _ _
      _ ≤ 1*(10000*(j+6)^8) :=
        mul_le_mul ha he (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hadd := abs_add_le
    (fac m j q*(m^4*(t-approx m j q)))
    (m^4*(fac m j q*approx m j q-approx m (j+1) q))
  rw [hh]
  unfold delta at hd
  linarith only [hadd,hb,hd]



end M6MiddleThird



namespace M6MiddleTaylor


open M6MiddleRatio M6MiddleThird



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def actual_step (m j s : ℕ) (hj : 3 ≤ j) (hs : s ≤ 5)
    (hm : 8*(j+6) ≤ m) :
    T m (j+1) s=fac m j (-(s:ℚ))*T m j s := by
  have hjQ : (3:ℚ) ≤ j := by exact_mod_cast hj
  have hmQ : 8*(j:ℚ)+48 ≤ m := by
    have h : (8:ℚ)*(j+6) ≤ m := by exact_mod_cast hm
    linarith only [h]
  have hq : -5 ≤ -(s:ℚ) := by
    have h : (s:ℚ) ≤ 5 := by exact_mod_cast hs
    linarith only [h]
  have hd := den_pos (m:ℚ) j (-(s:ℚ)) hjQ hmQ hq
  have hraw : T m (j+1) s*den m j (-(s:ℚ))=
      numer m j (-(s:ℚ))*T m j s := by
    have h := T_step_scaled m j s hs hm
    dsimp only [den,numer]
    convert h using 1 <;> ring
  apply (mul_right_inj' (ne_of_gt hd)).mp
  calc
    _ = numer m j (-(s:ℚ))*T m j s := by linear_combination hraw
    _ = _ := by
      unfold fac
      field_simp (disch := first | assumption | positivity | linarith | norm_num only) [ne_of_gt hd] <;> ring



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def choose_taylor3 (m s : ℕ) (hs0 : 2 ≤ s) (hs : s ≤ 5) :
    ∀ j : ℕ, 3 ≤ j → 8*(j+6) ≤ m →
      |(m:ℚ)^4*(T m j s-approx m j (-(s:ℚ)))| ≤ 10000*((j:ℚ)+6)^8 := by
  intro j
  induction j with
  | zero => intro hj;omega
  | succ j ih =>
    intro hj hm
    by_cases hj0 : j< 3
    · have hj2 : j=2 := by omega
      subst j
      have hmQ : (72:ℚ) ≤ m := by exact_mod_cast (show 72 ≤ m by omega)
      have hb := initial_error (m:ℚ) s hmQ hs0 hs
      rw [T_initial m s (by omega) hs]
      convert hb using 1 <;> norm_num only
    · have hj3 : 3 ≤ j := by omega
      have hi := ih hj3 (by omega)
      have hjQ : (3:ℚ) ≤ j := by exact_mod_cast hj3
      have hmQ : 8*(j:ℚ)+48 ≤ m := by
        have h : (8:ℚ)*(j+1+6) ≤ m := by exact_mod_cast hm
        linarith only [h]
      have hq : -(s:ℚ)= -5 ∨ -(s:ℚ)= -4 ∨ -(s:ℚ)= -3 ∨
          -(s:ℚ)= -2 := by
        interval_cases s <;> norm_num only [or_true,true_or,or_false,false_or]
      have hp := M6MiddleThird.propagate (m:ℚ) j (-(s:ℚ)) (T m j s) hjQ hmQ hq hi
      have hstep := actual_step m j s hj3 hs (by omega)
      rw [←hstep] at hp
      simpa only [Nat.cast_add,Nat.cast_one,
        show ((j:ℚ)+1)+6=(j:ℚ)+7 by ring] using hp



end M6MiddleTaylor



namespace M6MiddleMoments


open Finset




set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def finite_sum (f g : ℕ → ℚ) (h : ∀ j, f j = g j-g (j+1)/2) (L N : ℕ) :
    (∑ j ∈ range N, f (L+j)/(2:ℚ)^(L+j)) =
      g L/2^L-g (L+N)/2^(L+N) := by
  induction N with
  | zero => simp only [add_zero,sub_self,Finset.sum_range_zero]
  | succ N ih =>
    rw [sum_range_succ,ih]
    have ht : f (L+N)/(2:ℚ)^(L+N) =
        g (L+N)/2^(L+N)-g (L+N+1)/2^(L+N+1) := by
      rw [h (L+N),pow_succ]
      ring
    rw [ht,show L+(N+1) = L+N+1 by omega]
    ring



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def finite_upper (f g : ℕ → ℚ) (h : ∀ j, f j = g j-g (j+1)/2) (L N : ℕ)
    (hg : 0 ≤ g (L+N)) :
    (∑ j ∈ range N, f (L+j)/(2:ℚ)^(L+j)) ≤ g L/2^L := by
  rw [finite_sum f g h]
  have hp : 0 ≤ g (L+N)/(2:ℚ)^(L+N) := div_nonneg hg (by positivity)
  linarith






def pBaseA (t : ℚ) : ℚ := (-125/2)*t^2+(385/2)*t+(-150)


def pBaseB (t : ℚ) : ℚ := (3125/16)*t^4+(-9875/8)*t^3+(47795/16)*t^2+(-26225/8)*t+1374


def pBaseC (t : ℚ) : ℚ := (-78125/192)*t^6+(253125/64)*t^5+(-3153125/192)*t^4+(2381475/64)*t^3+(-4645735/96)*t^2+(273175/8)*t+(-10182)


def pE (t : ℚ) : ℚ := 1*t^8+48*t^7+1008*t^6+12096*t^5+90720*t^4+435456*t^3+1306368*t^2+2239488*t+1679616


def pSecond (t : ℚ) : ℚ := 13*t^2+(-11)*t+2


def qBaseA (t : ℚ) : ℚ := (-125)*t^2+135*t+(-290)


def qBaseB (t : ℚ) : ℚ := (3125/8)*t^4+(-3625/4)*t^3+(44795/8)*t^2+(13945/4)*t+11318


def qBaseC (t : ℚ) : ℚ := (-78125/96)*t^6+(96875/32)*t^5+(-2871875/96)*t^4+(-999775/32)*t^3+(-2111645/6)*t^2+(-6709795/8)*t+(-1269974)


def qTailA (t : ℚ) : ℚ := (-25/2)*t^2+(-9/2)*t+(-25)


def qTailB (t : ℚ) : ℚ := (625/16)*t^4+(175/8)*t^3+(7543/16)*t^2+(8549/8)*t+1621


def qTailC (t : ℚ) : ℚ := (-15625/192)*t^6+(-3125/64)*t^5+(-472375/192)*t^4+(-688095/64)*t^3+(-297269/6)*t^2+(-2265955/16)*t+(-204553)


def qE (t : ℚ) : ℚ := 2*t^8+112*t^7+2856*t^6+43792*t^5+447300*t^4+3159184*t^3+15257256*t^2+46497136*t+68766870


def qSecond (t : ℚ) : ℚ := 26*t^2+30*t+60


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def relation_pE (t : ℚ) : pE t=qE t-qE (t+1)/2 := by
  unfold pE qE
  ring



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def relation_pSecond (t : ℚ) : pSecond t=qSecond t-qSecond (t+1)/2 := by
  unfold pSecond qSecond
  ring



def early (m : ℚ) : ℚ :=
  -(85*m^3-306*m^2+455*m-306)/(4*(m+1)*(m+2)*(m+3)*(2*m-1))


def earlyDen (m : ℚ) : ℚ := 4*(m+1)*(m+2)*(m+3)*(2*m-1)


def earlyPoly (m : ℚ) : ℚ := (-85/8)/m+(1547/16)/m^2+(-16117/32)/m^3


def earlyErrorNum (m : ℚ) : ℚ := (130571/8)*m^4+(126369/4)*m^3+(34681/8)*m^2+(-48351/4)*m


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def earlyDen_pos (m : ℚ) (hm : 151≤ m) : 0< earlyDen m := by
  have hlast : 0< 2*m-1 := by linarith only [hm]
  unfold earlyDen
  positivity



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def early_error_identity (m : ℚ) (hm : 151≤ m) :
    earlyDen m*(m^4*(early m-earlyPoly m))=earlyErrorNum m := by
  have hm0 : m≠ 0 := by linarith only [hm]
  have hlast : 2*m-1≠ 0 := by linarith only [hm]
  unfold earlyDen early earlyPoly earlyErrorNum
  field_simp (disch := first | assumption | positivity | linarith only [hm] | norm_num only) <;> ring



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def early_lower_cert (m : ℚ) (hm : 151≤ m) : 0≤ 10000000*earlyDen m+earlyErrorNum m := by
  let u := m-151
  have hu : 0≤ u := by dsimp only [u];linarith only [hm]
  have hp : 0≤ (640130571/8)*u^4+(195079558811/4)*u^3+(89173497421221/8)*u^2+(4529047588317229/4)*u+43128939075439686 := by positivity
  have hid : (640130571/8)*u^4+(195079558811/4)*u^3+(89173497421221/8)*u^2+(4529047588317229/4)*u+43128939075439686=10000000*earlyDen m+earlyErrorNum m := by
    dsimp only [u]
    unfold earlyDen earlyErrorNum
    ring
  rw [hid] at hp
  exact hp



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def early_upper_cert (m : ℚ) (hm : 151≤ m) : 0≤ 10000000*earlyDen m-earlyErrorNum m := by
  let u := m-151
  have hu : 0≤ u := by dsimp only [u];linarith only [hm]
  have hp : 0≤ (639869429/8)*u^4+(195000441189/4)*u^3+(89137542578779/8)*u^2+(4527232091682771/4)*u+43111750844560314 := by positivity
  have hid : (639869429/8)*u^4+(195000441189/4)*u^3+(89137542578779/8)*u^2+(4527232091682771/4)*u+43111750844560314=10000000*earlyDen m-earlyErrorNum m := by
    dsimp only [u]
    unfold earlyDen earlyErrorNum
    ring
  rw [hid] at hp
  exact hp



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def early_error (m : ℚ) (hm : 151≤ m) :
    |m^4*(early m-earlyPoly m)|≤ 10000000 := by
  have hd := earlyDen_pos m hm
  have hi := early_error_identity m hm
  have hl := early_lower_cert m hm
  have hu := early_upper_cert m hm
  apply abs_le.mpr
  constructor
  · apply (mul_le_mul_iff_of_pos_left hd).mp
    rw [hi]
    linarith only [hl]
  · apply (mul_le_mul_iff_of_pos_left hd).mp
    rw [hi]
    linarith only [hu]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def qBaseA_lower_cert (t : ℚ) (ht : 0≤ t) : 0≤ 1000*(t+6)^2+qBaseA t := by
  have hp : 0≤ 875*t^2+12135*t+35710 := by positivity
  have hid : 875*t^2+12135*t+35710=1000*(t+6)^2+qBaseA t := by unfold qBaseA;ring
  rw [hid] at hp
  exact hp



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def qBaseA_upper_cert (t : ℚ) (ht : 0≤ t) : 0≤ 1000*(t+6)^2-qBaseA t := by
  have hp : 0≤ 1125*t^2+11865*t+36290 := by positivity
  have hid : 1125*t^2+11865*t+36290=1000*(t+6)^2-qBaseA t := by unfold qBaseA;ring
  rw [hid] at hp
  exact hp



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def qBaseA_bound (t : ℚ) (ht : 0≤ t) : |qBaseA t|≤ 1000*(t+6)^2 := by
  have hl := qBaseA_lower_cert t ht
  have hu := qBaseA_upper_cert t ht
  apply abs_le.mpr
  constructor <;> linarith only [hl,hu]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def qBaseB_lower_cert (t : ℚ) (ht : 0≤ t) : 0≤ 100000*(t+6)^4+qBaseB t := by
  have hp : 0≤ (803125/8)*t^4+(9596375/4)*t^3+(172844795/8)*t^2+(345613945/4)*t+129611318 := by positivity
  have hid : (803125/8)*t^4+(9596375/4)*t^3+(172844795/8)*t^2+(345613945/4)*t+129611318=100000*(t+6)^4+qBaseB t := by unfold qBaseB;ring
  rw [hid] at hp
  exact hp



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def qBaseB_upper_cert (t : ℚ) (ht : 0≤ t) : 0≤ 100000*(t+6)^4-qBaseB t := by
  have hp : 0≤ (796875/8)*t^4+(9603625/4)*t^3+(172755205/8)*t^2+(345586055/4)*t+129588682 := by positivity
  have hid : (796875/8)*t^4+(9603625/4)*t^3+(172755205/8)*t^2+(345586055/4)*t+129588682=100000*(t+6)^4-qBaseB t := by unfold qBaseB;ring
  rw [hid] at hp
  exact hp



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def qBaseB_bound (t : ℚ) (ht : 0≤ t) : |qBaseB t|≤ 100000*(t+6)^4 := by
  have hl := qBaseB_lower_cert t ht
  have hu := qBaseB_upper_cert t ht
  apply abs_le.mpr
  constructor <;> linarith only [hl,hu]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def qBaseC_lower_cert (t : ℚ) (ht : 0≤ t) : 0≤ 10000000*(t+6)^6+qBaseC t := by
  have hp : 0≤ (959921875/96)*t^6+(11520096875/32)*t^5+(518397128125/96)*t^4+(1382399000225/32)*t^3+(1166397888355/6)*t^2+(3732473290205/8)*t+466558730026 := by positivity
  have hid : (959921875/96)*t^6+(11520096875/32)*t^5+(518397128125/96)*t^4+(1382399000225/32)*t^3+(1166397888355/6)*t^2+(3732473290205/8)*t+466558730026=10000000*(t+6)^6+qBaseC t := by unfold qBaseC;ring
  rw [hid] at hp
  exact hp



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def qBaseC_upper_cert (t : ℚ) (ht : 0≤ t) : 0≤ 10000000*(t+6)^6-qBaseC t := by
  have hp : 0≤ (960078125/96)*t^6+(11519903125/32)*t^5+(518402871875/96)*t^4+(1382400999775/32)*t^3+(1166402111645/6)*t^2+(3732486709795/8)*t+466561269974 := by positivity
  have hid : (960078125/96)*t^6+(11519903125/32)*t^5+(518402871875/96)*t^4+(1382400999775/32)*t^3+(1166402111645/6)*t^2+(3732486709795/8)*t+466561269974=10000000*(t+6)^6-qBaseC t := by unfold qBaseC;ring
  rw [hid] at hp
  exact hp



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def qBaseC_bound (t : ℚ) (ht : 0≤ t) : |qBaseC t|≤ 10000000*(t+6)^6 := by
  have hl := qBaseC_lower_cert t ht
  have hu := qBaseC_upper_cert t ht
  apply abs_le.mpr
  constructor <;> linarith only [hl,hu]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def qTailA_lower_cert (t : ℚ) (ht : 0≤ t) : 0≤ 100*(t+6)^2+qTailA t := by
  have hp : 0≤ (175/2)*t^2+(2391/2)*t+3575 := by positivity
  have hid : (175/2)*t^2+(2391/2)*t+3575=100*(t+6)^2+qTailA t := by unfold qTailA;ring
  rw [hid] at hp
  exact hp



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def qTailA_upper_cert (t : ℚ) (ht : 0≤ t) : 0≤ 100*(t+6)^2-qTailA t := by
  have hp : 0≤ (225/2)*t^2+(2409/2)*t+3625 := by positivity
  have hid : (225/2)*t^2+(2409/2)*t+3625=100*(t+6)^2-qTailA t := by unfold qTailA;ring
  rw [hid] at hp
  exact hp



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def qTailA_bound (t : ℚ) (ht : 0≤ t) : |qTailA t|≤ 100*(t+6)^2 := by
  have hl := qTailA_lower_cert t ht
  have hu := qTailA_upper_cert t ht
  apply abs_le.mpr
  constructor <;> linarith only [hl,hu]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def qTailB_lower_cert (t : ℚ) (ht : 0≤ t) : 0≤ 1000*(t+6)^4+qTailB t := by
  have hp : 0≤ (16625/16)*t^4+(192175/8)*t^3+(3463543/16)*t^2+(6920549/8)*t+1297621 := by positivity
  have hid : (16625/16)*t^4+(192175/8)*t^3+(3463543/16)*t^2+(6920549/8)*t+1297621=1000*(t+6)^4+qTailB t := by unfold qTailB;ring
  rw [hid] at hp
  exact hp



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def qTailB_upper_cert (t : ℚ) (ht : 0≤ t) : 0≤ 1000*(t+6)^4-qTailB t := by
  have hp : 0≤ (15375/16)*t^4+(191825/8)*t^3+(3448457/16)*t^2+(6903451/8)*t+1294379 := by positivity
  have hid : (15375/16)*t^4+(191825/8)*t^3+(3448457/16)*t^2+(6903451/8)*t+1294379=1000*(t+6)^4-qTailB t := by unfold qTailB;ring
  rw [hid] at hp
  exact hp



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def qTailB_bound (t : ℚ) (ht : 0≤ t) : |qTailB t|≤ 1000*(t+6)^4 := by
  have hl := qTailB_lower_cert t ht
  have hu := qTailB_upper_cert t ht
  apply abs_le.mpr
  constructor <;> linarith only [hl,hu]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def qTailC_lower_cert (t : ℚ) (ht : 0≤ t) : 0≤ 1000*(t+6)^6+qTailC t := by
  have hp : 0≤ (176375/192)*t^6+(2300875/64)*t^5+(103207625/192)*t^4+(275791905/64)*t^3+(116342731/6)*t^2+(744230045/16)*t+46451447 := by positivity
  have hid : (176375/192)*t^6+(2300875/64)*t^5+(103207625/192)*t^4+(275791905/64)*t^3+(116342731/6)*t^2+(744230045/16)*t+46451447=1000*(t+6)^6+qTailC t := by unfold qTailC;ring
  rw [hid] at hp
  exact hp



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def qTailC_upper_cert (t : ℚ) (ht : 0≤ t) : 0≤ 1000*(t+6)^6-qTailC t := by
  have hp : 0≤ (207625/192)*t^6+(2307125/64)*t^5+(104152375/192)*t^4+(277168095/64)*t^3+(116937269/6)*t^2+(748761955/16)*t+46860553 := by positivity
  have hid : (207625/192)*t^6+(2307125/64)*t^5+(104152375/192)*t^4+(277168095/64)*t^3+(116937269/6)*t^2+(748761955/16)*t+46860553=1000*(t+6)^6-qTailC t := by unfold qTailC;ring
  rw [hid] at hp
  exact hp



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def qTailC_bound (t : ℚ) (ht : 0≤ t) : |qTailC t|≤ 1000*(t+6)^6 := by
  have hl := qTailC_lower_cert t ht
  have hu := qTailC_upper_cert t ht
  apply abs_le.mpr
  constructor <;> linarith only [hl,hu]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def qE_nonneg (t : ℚ) (ht : 0≤ t) : 0≤ qE t := by unfold qE;positivity



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def qE_bound (t : ℚ) (ht : 0≤ t) : qE t≤ 100*(t+6)^8 := by
  have hp : 0≤ 98*t^8+4688*t^7+97944*t^6+1165808*t^5+8624700*t^4+40386416*t^3+115379544*t^2+177451664*t+99194730 := by positivity
  have hid : 98*t^8+4688*t^7+97944*t^6+1165808*t^5+8624700*t^4+40386416*t^3+115379544*t^2+177451664*t+99194730=100*(t+6)^8-qE t := by unfold qE;ring
  rw [hid] at hp
  linarith only [hp]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def eighth_bound (L N : ℕ) :
    (∑ i ∈ Finset.range N,(((L+i:ℕ):ℚ)+6)^8/(2:ℚ)^(L+i))≤ qE L/(2:ℚ)^L := by
  have h := finite_upper (fun j => pE j) (fun j => qE j)
    (fun j => by simpa only [Nat.cast_add,Nat.cast_one] using relation_pE (j:ℚ))
    L N (qE_nonneg _ (by positivity))
  convert h using 1
  apply Finset.sum_congr rfl
  intro i hi
  unfold pE
  congr 1
  ring



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def weighted_approx (m t : ℚ) (hm : m≠ 0) :
    4*M6MiddleThird.approx m t (-3)+4*M6MiddleThird.approx m t (-4)+
      2*M6MiddleThird.approx m t (-5)=10+pBaseA t/m+pBaseB t/m^2+pBaseC t/m^3 := by
  dsimp only [M6MiddleThird.approx,M6MiddleThird.poly,M6MiddleThird.a,M6MiddleThird.b,
    M6MiddleThird.c,M6MiddleThird.log2,M6MiddleThird.log3,pBaseA,pBaseB,pBaseC]
  field_simp [hm] <;> ring



def basePotential (m t : ℚ) : ℚ := 20+qBaseA t/m+qBaseB t/m^2+qBaseC t/m^3


def tailPotential (m t : ℚ) : ℚ := 2+qTailA t/m+qTailB t/m^2+qTailC t/m^3



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def baseline_coefficients (m : ℚ) :
    earlyPoly m-5/4+basePotential m 4/16=
      -120/m+9900/m^2-1259700/m^3 := by
  unfold earlyPoly basePotential qBaseA qBaseB qBaseC
  ring



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def tailA_average (t : ℚ) : qTailA t = -2*((25*t^2+9*t+50)/4) := by
  unfold qTailA
  ring



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def tailB_average (t : ℚ) :
    qTailB t=2*((625*t^4+350*t^3+7543*t^2+17098*t+25936)/32) := by
  unfold qTailB
  ring



end M6MiddleMoments



namespace M6MiddleSums


open Finset M6MiddleThird M6MiddleTaylor M6MiddleRatio M6MiddleMoments



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def abs_sum_range_le (f : ℕ → ℚ) (N : ℕ) :
    |∑ i ∈ range N,f i|≤∑ i ∈ range N,|f i| := by
  induction N with
  | zero => norm_num only [sum_range_zero,abs_zero]
  | succ N ih =>
    rw [sum_range_succ,sum_range_succ]
    exact (abs_add_le _ _).trans (add_le_add ih (le_refl _))



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def tail_error (m s J N : ℕ) (hs0 : 2 ≤ s) (hs : s ≤ 5) (hJ : 3≤ J)
    (hm : 8*(J+N+6)≤ m) :
    |(m:ℚ)^4*((∑ i ∈ range N,T m (J+i) s/(2:ℚ)^(J+i))-
      ∑ i ∈ range N,approx m ((J+i:ℕ):ℚ) (-(s:ℚ))/(2:ℚ)^(J+i))|≤
        10000*qE J/(2:ℚ)^J := by
  have he :
      (m:ℚ)^4*((∑ i ∈ range N,T m (J+i) s/(2:ℚ)^(J+i))-
        ∑ i ∈ range N,approx m ((J+i:ℕ):ℚ) (-(s:ℚ))/(2:ℚ)^(J+i))=
      ∑ i ∈ range N,(m:ℚ)^4*
        (T m (J+i) s-approx m ((J+i:ℕ):ℚ) (-(s:ℚ)))/(2:ℚ)^(J+i) := by
    rw [←sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  rw [he]
  calc
    _ ≤ ∑ i ∈ range N,|(m:ℚ)^4*
        (T m (J+i) s-approx m ((J+i:ℕ):ℚ) (-(s:ℚ)))/(2:ℚ)^(J+i)| :=
      abs_sum_range_le _ N
    _ ≤ ∑ i ∈ range N,10000*(((J+i:ℕ):ℚ)+6)^8/(2:ℚ)^(J+i) := by
      apply sum_le_sum
      intro i hi
      have hiN := mem_range.mp hi
      have hb := choose_taylor3 m s hs0 hs (J+i) (by omega) (by omega)
      have hp : (0:ℚ)< 2^(J+i) := by positivity
      rw [abs_div,abs_of_pos hp]
      exact (div_le_div_iff₀ hp hp).mpr (mul_le_mul_of_nonneg_right hb hp.le)
    _ = 10000*(∑ i ∈ range N,(((J+i:ℕ):ℚ)+6)^8/(2:ℚ)^(J+i)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (eighth_bound J N)
        (by norm_num only : (0:ℚ)≤ 10000)
      simpa only [mul_div_assoc] using h



noncomputable def rawTail (m s J N : ℕ) : ℚ :=
  ∑ i ∈ range N,T m (J+i) s/(2:ℚ)^(J+i)



noncomputable def approxTail (m : ℚ) (s J N : ℕ) : ℚ :=
  ∑ i ∈ range N,approx m ((J+i:ℕ):ℚ) (-(s:ℚ))/(2:ℚ)^(J+i)



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def rawTail_error (m s J N : ℕ) (hs0 : 2 ≤ s) (hs : s ≤ 5) (hJ : 3≤ J) (hm : 8*(J+N+6)≤ m) :
    |(m:ℚ)^4*(rawTail m s J N-approxTail m s J N)|≤ 10000*qE J/(2:ℚ)^J :=
  tail_error m s J N hs0 hs hJ hm



noncomputable def baseTerm (m : ℚ) (j : ℕ) : ℚ :=
  (10+pBaseA j/m+pBaseB j/m^2+pBaseC j/m^3)/(2:ℚ)^j



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def base_relation (m t : ℚ) :
    10+pBaseA t/m+pBaseB t/m^2+pBaseC t/m^3=
      basePotential m t-basePotential m (t+1)/2 := by
  unfold pBaseA pBaseB pBaseC basePotential qBaseA qBaseB qBaseC
  ring



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def base_potential_sum (m : ℚ) (J N : ℕ) :
    (∑ i ∈ range N,baseTerm m (J+i))=
      basePotential m J/(2:ℚ)^J-basePotential m ((J+N:ℕ):ℚ)/(2:ℚ)^(J+N) := by
  exact finite_sum
    (fun j => 10+pBaseA j/m+pBaseB j/m^2+pBaseC j/m^3)
    (fun j => basePotential m j)
    (fun j => by simpa only [Nat.cast_add,Nat.cast_one] using base_relation m (j:ℚ)) J N



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def weighted_approx_sum (m : ℚ) (hm : m≠ 0) (J N : ℕ) :
    4*approxTail m 3 J N+4*approxTail m 4 J N+2*approxTail m 5 J N=
      ∑ i ∈ range N,baseTerm m (J+i) := by
  unfold approxTail baseTerm
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [←weighted_approx m ((J+i:ℕ):ℚ) hm]
  norm_num only [Nat.cast_ofNat]
  ring



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def first_relation (m t : ℚ) (hm : m≠ 0) :
    approx m t (-2)=tailPotential m t-tailPotential m (t+1)/2 := by
  dsimp only [approx,M6MiddleThird.poly,M6MiddleThird.a,M6MiddleThird.b,M6MiddleThird.c,
    M6MiddleThird.log2,M6MiddleThird.log3,tailPotential,qTailA,qTailB,qTailC]
  field_simp [hm] <;> ring



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def first_potential_sum (m : ℚ) (hm : m≠ 0) (J N : ℕ) :
    approxTail m 2 J N=tailPotential m J/(2:ℚ)^J-
      tailPotential m ((J+N:ℕ):ℚ)/(2:ℚ)^(J+N) := by
  exact finite_sum (fun j => approx m j (-2)) (fun j => tailPotential m j)
    (fun j => by simpa only [Nat.cast_add,Nat.cast_one] using first_relation m (j:ℚ) hm) J N



end M6MiddleSums



namespace M6MiddleProfile


open Finset M6EvenMiddle M6MiddleFixedAtoms



end M6MiddleProfile


namespace M6MiddleBaselineTaylor


open Finset M6MiddleProfile M6MiddleMoments M6MiddleSums



noncomputable def weightedRaw (m J N : ℕ) : ℚ :=
  4*M6MiddleSums.rawTail m 3 J N+4*M6MiddleSums.rawTail m 4 J N+
    2*M6MiddleSums.rawTail m 5 J N



noncomputable def weightedApprox (m : ℚ) (J N : ℕ) : ℚ :=
  4*approxTail m 3 J N+4*approxTail m 4 J N+2*approxTail m 5 J N



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def profile_as_raw (m K : ℕ) :
    baseProfile m K=early m-5/4+weightedRaw m 4 (K-3) := by
  have hs : 2*(∑ i ∈ range (K-3),atomValue m (i+4))=weightedRaw m 4 (K-3) := by
    unfold atomValue weightedRaw M6MiddleSums.rawTail
    rw [mul_sum,mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [show i+4=4+i by omega]
    ring
  have he : M6MiddleFixedAtoms.earlyScalar (m:ℚ)=early m := by
    unfold M6MiddleFixedAtoms.earlyScalar early
    ring
  unfold baseProfile
  rw [hs,he]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def weighted_error (m J N : ℕ) (hJ : 3≤ J) (hm : 8*(J+N+6)≤ m) :
    |(m:ℚ)^4*(weightedRaw m J N-weightedApprox m J N)|≤ 100000*qE J/(2:ℚ)^J := by
  let x := (m:ℚ)^4*(M6MiddleSums.rawTail m 3 J N-approxTail m 3 J N)
  let y := (m:ℚ)^4*(M6MiddleSums.rawTail m 4 J N-approxTail m 4 J N)
  let z := (m:ℚ)^4*(M6MiddleSums.rawTail m 5 J N-approxTail m 5 J N)
  have h3 := rawTail_error m 3 J N (by norm_num) (by norm_num) hJ hm
  have h4 := rawTail_error m 4 J N (by norm_num) (by norm_num) hJ hm
  have h5 := rawTail_error m 5 J N (by norm_num) (by norm_num) hJ hm
  change |x|≤ 10000*qE J/(2:ℚ)^J at h3
  change |y|≤ 10000*qE J/(2:ℚ)^J at h4
  change |z|≤ 10000*qE J/(2:ℚ)^J at h5
  have he : (m:ℚ)^4*(weightedRaw m J N-weightedApprox m J N)=4*x+4*y+2*z := by
    dsimp only [x,y,z]
    unfold weightedRaw weightedApprox
    ring
  have hTriangle : |4*x+4*y+2*z| ≤ 10*(10000*qE J/(2:ℚ)^J) :=
    M6WeightedAbs.three_term x y z (10000*qE J/(2:ℚ)^J) h3 h4 h5
  rw [he]
  calc
    _ ≤ 10*(10000*qE J/(2:ℚ)^J) := hTriangle
    _ = _ := by ring


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def baseline_error (m K : ℕ) (hm : 151≤ m) (hK : 3≤ K) (hguard : 8*(K+7)≤ m) :
    |(m:ℚ)^4*(baseProfile m K-
      (-120/(m:ℚ)+9900/(m:ℚ)^2-1259700/(m:ℚ)^3-
        basePotential m ((K+1:ℕ):ℚ)/(2:ℚ)^(K+1)))|≤ 10000000000000 := by
  let N := K-3
  have hmQ : (151:ℚ)≤ m := by exact_mod_cast hm
  have hm0 : (m:ℚ)≠ 0 := by exact_mod_cast (show m≠ 0 by omega)
  have hN : 4+N=K+1 := by dsimp only [N];omega
  have hW := weighted_error m 4 N (by norm_num) (by dsimp only [N];omega)
  have hE := early_error (m:ℚ) hmQ
  have hA : weightedApprox m 4 N=basePotential m 4/16-
      basePotential m ((K+1:ℕ):ℚ)/(2:ℚ)^(K+1) := by
    unfold weightedApprox
    rw [weighted_approx_sum (m:ℚ) hm0,base_potential_sum,hN]
    norm_num only [show (2:ℚ)^4=16 by norm_num only]
  have hB := baseline_coefficients (m:ℚ)
  have hR := profile_as_raw m K
  change baseProfile m K=early m-5/4+weightedRaw m 4 N at hR
  have hd :
      baseProfile m K-
        (-120/(m:ℚ)+9900/(m:ℚ)^2-1259700/(m:ℚ)^3-
          basePotential m ((K+1:ℕ):ℚ)/(2:ℚ)^(K+1))=
      (early m-earlyPoly m)+(weightedRaw m 4 N-weightedApprox m 4 N) := by
    linarith only [hR,hA,hB]
  calc
    _ ≤ |(m:ℚ)^4*(early m-earlyPoly m)|+
        |(m:ℚ)^4*(weightedRaw m 4 N-weightedApprox m 4 N)| := by
      rw [hd,mul_add]
      exact abs_add_le _ _
    _ ≤ 10000000+100000*qE 4/(2:ℚ)^4 := add_le_add hE hW
    _ ≤ _ := by norm_num [qE]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def first_error (m J N : ℕ) (hJ : 3≤ J) (hguard : 8*(J+N+6)≤ m) :
    |(m:ℚ)^4*(M6MiddleSums.rawTail m 2 J N-
      (tailPotential m J/(2:ℚ)^J-tailPotential m ((J+N:ℕ):ℚ)/(2:ℚ)^(J+N)))|≤
        10000*qE J/(2:ℚ)^J := by
  have hm0 : (m:ℚ)≠ 0 := by exact_mod_cast (show m≠ 0 by omega)
  rw [←first_potential_sum (m:ℚ) hm0 J N]
  exact rawTail_error m 2 J N (by norm_num) (by norm_num) hJ hguard



end M6MiddleBaselineTaylor


open Finset



namespace M6Pascal



end M6Pascal



namespace M6Pascal


end M6Pascal



namespace M6EvenMiddle


open Finset M6Pascal



end M6EvenMiddle



namespace M6EvenMiddle


open Finset M6Pascal



end M6EvenMiddle



namespace M6EvenMiddle


open Finset M6Pascal



end M6EvenMiddle



namespace M6EvenMiddle


open Finset M6Pascal



end M6EvenMiddle



namespace M6EvenMiddle


end M6EvenMiddle



namespace M6MiddleFixedAtoms


open M6EvenMiddle



end M6MiddleFixedAtoms


namespace M6MiddleCap


open Finset M6Pascal M6EvenMiddle M6MiddleFixedAtoms


end M6MiddleCap


namespace M6EvenMiddleCut


open Finset M6Pascal M6EvenMiddle M6MiddleFixedAtoms M6MiddleCap



end M6EvenMiddleCut



namespace M6EvenMiddleCut


end M6EvenMiddleCut



namespace M6MiddleCoarse


open M6EvenMiddle M6MiddleCap M6MiddleFixedAtoms



end M6MiddleCoarse



namespace M6MiddleWindow


open Finset M6Pascal M6EvenMiddle M6MiddleCap



end M6MiddleWindow




namespace M6MiddleEndpoint


open Finset M6Pascal M6EvenMiddle M6MiddleCap M6MiddleFixedAtoms
  M6MiddleCoarse M6MiddleWindow M6EvenMiddleCut



end M6MiddleEndpoint




namespace M6BinomialBounds


end M6BinomialBounds



namespace M6MiddleNegative


open Finset M6Pascal M6EvenMiddle M6EvenMiddleCut M6MiddleCap M6MiddleFixedAtoms
  M6MiddleWindow M6MiddleCoarse M6BinomialBounds



end M6MiddleNegative



namespace M6MiddleNegative


open Finset


end M6MiddleNegative



namespace M6MiddleNegative


open Finset M6Pascal M6EvenMiddle M6EvenMiddleCut M6MiddleCap M6MiddleFixedAtoms
  M6MiddleWindow M6MiddleCoarse M6BinomialBounds



end M6MiddleNegative



namespace M6EvenLevels



end M6EvenLevels


namespace M6EvenLevels



end M6EvenLevels



namespace M6Pascal


open Finset


end M6Pascal



namespace M6MiddleExtras


open Finset M6Pascal M6EvenMiddle M6MiddleCap M6MiddleFixedAtoms M6EvenLevels M6EvenMiddleCut



end M6MiddleExtras



namespace M6MiddleExtras


open Finset M6Pascal M6EvenMiddle M6MiddleCap M6MiddleFixedAtoms M6EvenMiddleCut



end M6MiddleExtras




namespace M6MiddleRatio



end M6MiddleRatio




namespace M6MiddleRatio



end M6MiddleRatio


namespace M6MiddleMonotonic


open M6MiddleFixedAtoms



end M6MiddleMonotonic


namespace M6MiddleProfile


open Finset M6EvenMiddle M6MiddleFixedAtoms



end M6MiddleProfile



namespace M6MiddleFrame


open Finset M6Pascal M6EvenMiddle M6MiddleFixedAtoms M6MiddleExtras
  M6EvenMiddleCut M6MiddleEndpoint M6MiddleNegative



end M6MiddleFrame



namespace M6MiddleThird


end M6MiddleThird



namespace M6MiddleMoments


open Finset




end M6MiddleMoments




namespace M6MiddleSecond


open Finset M6MiddleFixedAtoms M6MiddleMoments



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def C_pos (m : ℕ) : 0< C m := by
  change 0< M6MiddleRatio.C m
  exact M6MiddleRatio.C_pos m



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def cancel_scaled (c x : ℚ) (hc : c≠ 0) : c*(x/c)=x := by
  field_simp [hc]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def normalized_identity (m j : ℕ) (hj : 1≤ j) :
    C m*M6MiddleRatio.T m j 1=M6MiddleCoarse.T m j (2*j-1) := by
  have hcol : m+(2*j-1)=m+2*j-1 := by omega
  unfold M6MiddleRatio.T M6MiddleCoarse.T M6MiddleRatio.B M6MiddleCap.B
  rw [hcol]
  change M6MiddleRatio.C m*
      ((2:ℚ)^j*((2*m-j).choose (m+2*j-1):ℚ)/M6MiddleRatio.C m)=
      (2:ℚ)^j*((2*m-j).choose (m+2*j-1):ℚ)
  exact cancel_scaled _ _ (ne_of_gt (M6MiddleRatio.C_pos m))



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def normalized_loss (m j : ℕ) (hm : 1≤ m) (hj : 1≤ j) (hguard : 3*j≤ m) :
    2*(m:ℚ)*(1-M6MiddleRatio.T m j 1)≤ pSecond j := by
  have hp := M6MiddleCoarse.coarse_loss m j (2*j-1) hm (by omega)
  have hcast : ((2*j-1:ℕ):ℚ)=2*(j:ℚ)-1 := by
    push_cast [Nat.cast_sub (by omega : 1≤ 2*j)]
    ring
  have hcoef :
      2*((2*j-1:ℕ):ℚ)^2+2*(j:ℚ)*((2*j-1:ℕ):ℚ)+(j:ℚ)*((j:ℚ)-1)=pSecond j := by
    rw [hcast]
    unfold pSecond
    ring
  rw [hcoef] at hp
  apply (mul_le_mul_iff_of_pos_right (C_pos m)).mp
  calc
    _ = 2*(m:ℚ)*(C m-M6MiddleCoarse.T m j (2*j-1)) := by
      rw [←normalized_identity m j hj]
      ring
    _ ≤ _ := hp



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def normalized_lower (m j : ℕ) (hm : 1≤ m) (hj : 1≤ j) (hguard : 3*j≤ m) :
    1-pSecond j/(2*(m:ℚ))≤ M6MiddleRatio.T m j 1 := by
  have h := normalized_loss m j hm hj hguard
  have hden : 0< 2*(m:ℚ) := by exact_mod_cast (show 0< 2*m by omega)
  have hd : 1-M6MiddleRatio.T m j 1≤ pSecond j/(2*(m:ℚ)) := by
    apply (le_div_iff₀ hden).mpr
    linarith only [h]
  linarith only [hd]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def normalized_cap (m j : ℕ) (hj : 1≤ j) (hjm : j≤ 2*m) :
    M6MiddleRatio.T m j 1≤ 1 := by
  have hp := M6MiddleCap.power_cap m j (m+2*j-1) hjm (by omega)
  have hC : M6MiddleCoarse.T m j (2*j-1)≤ C m := by
    unfold M6MiddleCoarse.T
    rw [show m+(2*j-1)=m+2*j-1 by omega]
    exact hp
  apply (mul_le_mul_iff_of_pos_left (C_pos m)).mp
  rw [mul_one,normalized_identity m j hj]
  exact hC



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def moment_nonneg (t : ℚ) (ht : 0≤ t) : 0≤ qSecond t := by
  unfold qSecond
  positivity



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def moment_sum_cap (L N : ℕ) :
    (∑ i ∈ range N,pSecond ((L+i:ℕ):ℚ)/(2:ℚ)^(L+i))≤ qSecond L/(2:ℚ)^L := by
  exact finite_upper (fun j => pSecond j) (fun j => qSecond j)
    (fun j => by simpa only [Nat.cast_add,Nat.cast_one] using relation_pSecond (j:ℚ))
    L N (moment_nonneg _ (by positivity))



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def geometric_exact (L N : ℕ) :
    (∑ i ∈ range N,(1:ℚ)/(2:ℚ)^(L+i))=2/(2:ℚ)^L-2/(2:ℚ)^(L+N) :=
  finite_sum (fun _ => (1:ℚ)) (fun _ => (2:ℚ)) (fun _ => by norm_num) L N



noncomputable def rawSecond (m L N : ℕ) : ℚ :=
  ∑ i ∈ range N,M6MiddleRatio.T m (L+i) 1/(2:ℚ)^(L+i)



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def second_upper (m L N : ℕ) (hL : 1≤ L) (hguard : L+N≤ 2*m+1) :
    rawSecond m L N≤ 2/(2:ℚ)^L := by
  have hrows :
      (∑ i ∈ range N,M6MiddleRatio.T m (L+i) 1/(2:ℚ)^(L+i))≤
        ∑ i ∈ range N,(1:ℚ)/(2:ℚ)^(L+i) := by
    apply sum_le_sum
    intro i hi
    have hiN := mem_range.mp hi
    have h := normalized_cap m (L+i) (by omega) (by omega)
    have hp : (0:ℚ)< 2^(L+i) := by positivity
    exact (div_le_div_iff₀ hp hp).mpr (mul_le_mul_of_nonneg_right h hp.le)
  unfold rawSecond
  rw [geometric_exact] at hrows
  have hp : (0:ℚ)≤ 2/(2:ℚ)^(L+N) := by positivity
  linarith only [hrows,hp]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def second_lower (m L N : ℕ) (hm : 1≤ m) (hL : 1≤ L) (hguard : 3*(L+N)≤ m) :
    4/(2:ℚ)^L-4/(2:ℚ)^(L+N)-qSecond L/((m:ℚ)*(2:ℚ)^L)≤ 2*rawSecond m L N := by
  have hmp : (0:ℚ)< m := by exact_mod_cast hm
  have hrows :
      (∑ i ∈ range N,(1-pSecond ((L+i:ℕ):ℚ)/(2*(m:ℚ)))/(2:ℚ)^(L+i))≤
        rawSecond m L N := by
    unfold rawSecond
    apply sum_le_sum
    intro i hi
    have hiN := mem_range.mp hi
    have h := normalized_lower m (L+i) hm (by omega) (by omega)
    have hp : (0:ℚ)< 2^(L+i) := by positivity
    exact (div_le_div_iff₀ hp hp).mpr (mul_le_mul_of_nonneg_right h hp.le)
  have he :
      (∑ i ∈ range N,(1-pSecond ((L+i:ℕ):ℚ)/(2*(m:ℚ)))/(2:ℚ)^(L+i))=
      (∑ i ∈ range N,(1:ℚ)/(2:ℚ)^(L+i))-
        (1/(2*(m:ℚ)))*(∑ i ∈ range N,pSecond ((L+i:ℕ):ℚ)/(2:ℚ)^(L+i)) := by
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  rw [he] at hrows
  have hM := mul_le_mul_of_nonneg_left (moment_sum_cap L N)
    (show (0:ℚ)≤ 1/(2*(m:ℚ)) by positivity)
  have hraw :
      (∑ i ∈ range N,(1:ℚ)/(2:ℚ)^(L+i))-
        (1/(2*(m:ℚ)))*(qSecond L/(2:ℚ)^L)≤ rawSecond m L N := by
    linarith only [hrows,hM]
  have h2 := mul_le_mul_of_nonneg_left hraw (by norm_num : (0:ℚ)≤ 2)
  calc
    _ = 2*((∑ i ∈ range N,(1:ℚ)/(2:ℚ)^(L+i))-
        (1/(2*(m:ℚ)))*(qSecond L/(2:ℚ)^L)) := by
      rw [geometric_exact]
      have hm0 : (m:ℚ)≠ 0 := ne_of_gt hmp
      field_simp (disch := first | assumption | positivity) <;> ring
    _ ≤ _ := h2



end M6MiddleSecond


namespace M6MiddleThird


end M6MiddleThird



namespace M6MiddleMoments


open Finset




end M6MiddleMoments



namespace M6MiddleScalar



def avgA (J : ℚ) : ℚ := (25*J^2+9*J+50)/4


def avgB (J : ℚ) : ℚ := (625*J^4+350*J^3+7543*J^2+17098*J+25936)/32


def center (J : ℚ) : ℚ := avgA J-165/2


def error (J : ℚ) : ℚ := 7000*(J+6)^2+100000



def idealPoly (J M m D : ℚ) : ℚ :=
  -120*M^2*m^2+9900*M^2*m-1259700*M^2+
    4*M*m^3-4*avgA J*M*m^2+4*avgB J*M*m+(2/15)*D*m^3



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def ideal_identity (J M m D y : ℚ) (h : m=30*M+center J-D+y) :
    idealPoly J M m D=
      M*m*(4*avgB J-330*(m-30*M)+4*y*m)-1259700*M^2+
        (2/15)*D*m^2*(m-30*M) := by
  unfold idealPoly
  dsimp only [center] at h
  linear_combination 4*M*m^2*h



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def positive_margin (J : ℚ) (hJ : 40≤ J) : 0< 4*avgB J-330*center J-41990-error J := by
  let u := J-40
  have hu : 0≤ u := by dsimp only [u];linarith only [hJ]
  have hp : 0< (625/8)*u^4+(50175/4)*u^3+(5977043/8)*u^2+(77911299/4)*u+186136742 := by positivity
  have hid : (625/8)*u^4+(50175/4)*u^3+(5977043/8)*u^2+(77911299/4)*u+186136742=4*avgB J-330*center J-41990-error J := by
    dsimp only [u]
    unfold avgB center avgA error
    ring
  rw [hid] at hp
  exact hp



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def negative_margin (J : ℚ) (hJ : 40≤ J) : 0< 375*(J+6)^4-4*avgB J-256*center J-error J-22000 := by
  let u := J-40
  have hu : 0≤ u := by dsimp only [u];linarith only [hJ]
  have hp : 0< (2375/8)*u^4+(225825/4)*u^3+(31969657/8)*u^2+(499775427/4)*u+1457149548 := by positivity
  have hid : (2375/8)*u^4+(225825/4)*u^3+(31969657/8)*u^2+(499775427/4)*u+1457149548=375*(J+6)^4-4*avgB J-256*center J-error J-22000 := by
    dsimp only [u]
    unfold avgB center avgA error
    ring
  rw [hid] at hp
  exact hp





set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def positive_at_shift (J M m D y : ℚ) (hJ : 40≤ J) (hMbig : 1000000≤ M)
    (hm : 30*M≤ m) (hD0 : 0≤ D) (hy : 0≤ y) (heq : m=30*M+center J-D+y) :
    0< idealPoly J M m D-error J*M*m := by
  have hMp : 0< M := by linarith only [hMbig]
  have hmp : 0< m := by linarith only [hm,hMbig]
  have hMm : 0< M*m := mul_pos hMp hmp
  have hside : 0≤ m-30*M := by linarith only [hm]
  have htail : 0≤ (2/15)*D*m^2*(m-30*M) := by positivity
  have hloss : 1259700*M^2≤ 41990*M*m := by
    have h := mul_le_mul_of_nonneg_left hm (show 0≤ 41990*M by positivity)
    linarith only [h]
  have hD : 0≤ 330*D*M*m := by positivity
  have hcoef : 0≤ 4*m-330 := by linarith only [hm,hMbig]
  have hY : 0≤ M*m*y*(4*m-330) := by positivity
  have hid := ideal_identity J M m D y heq
  have hs : m-30*M=center J-D+y := by linarith only [heq]
  have hshift : 330*M*m*(m-30*M)=330*M*m*(center J-D+y) := by rw [hs]
  have hlo : M*m*(4*avgB J-330*center J-41990)≤ idealPoly J M m D := by
    linarith only [hid,hloss,hD,hY,htail,hshift]
  have hp := mul_pos hMm (positive_margin J hJ)
  linarith only [hlo,hp]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def negative_at_shift (J M m D v : ℚ) (hJ : 40≤ J) (hMbig : 1000000≤ M)
    (hM : 100*(J+6)^4≤ M) (hm : 30*M≤ m) (hm32 : m≤ 32*M)
    (hD0 : 0≤ D) (hD1 : D≤ 60) (hv0 : 1/32≤ v)
    (heq : m=30*M+center J-D-v) :
    idealPoly J M m D+(error J+22000)*M*m< 0 := by
  have hMp : 0< M := by linarith only [hMbig]
  have hmp : 0< m := by linarith only [hm,hMbig]
  have hMm : 0< M*m := mul_pos hMp hmp
  have hs0 : 0≤ m-30*M := by linarith only [hm]
  have hsc : m-30*M≤ center J := by linarith only [heq,hD0,hv0]
  have hD := mul_le_mul_of_nonneg_right hD1
    (show 0≤ (2/15)*m^2*(m-30*M) by positivity)
  have h32 := mul_le_mul_of_nonneg_left hm32
    (show 0≤ 8*m*(m-30*M) by positivity)
  have hc := mul_le_mul_of_nonneg_left hsc
    (show 0≤ 256*M*m by positivity)
  have htail : (2/15)*D*m^2*(m-30*M)≤ 256*M*m*center J := by
    linarith only [hD,h32,hc]
  have hside : 0≤ 330*(m-30*M)*M*m := by positivity
  have hloss : 0≤ 1259700*M^2 := by positivity
  have hv := mul_le_mul_of_nonneg_right hv0 (show 0≤ 4*M*m^2 by positivity)
  have hid := ideal_identity J M m D (-v) (by linarith only [heq])
  have hupper : idealPoly J M m D≤ M*m*(4*avgB J+256*center J-m/8) := by
    linarith only [hid,htail,hside,hloss,hv]
  have hfar : 375*(J+6)^4≤ m/8 := by linarith only [hM,hm]
  have hmargin := negative_margin J hJ
  have hneg : 4*avgB J+256*center J-m/8+error J+22000< 0 := by
    linarith only [hfar,hmargin]
  have hp := mul_neg_of_pos_of_neg hMm hneg
  linarith only [hupper,hp]



end M6MiddleScalar



namespace M6MiddlePotential


open M6MiddleMoments



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def abs_div_quarter (x d B : ℚ) (hd : 0< d) (hx : |x|≤ B) (hB : 4*B≤ d) :
    |x/d|≤ 1/4 := by
  rw [abs_div,abs_of_pos hd]
  apply (div_le_iff₀ hd).mpr
  linarith only [hx,hB]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def square_cube_bounds (m H : ℚ) (hH : 0≤ H) (hm0 : 0≤ m) (hm : 10000*H^2≤ m) :
    100000000*H^4≤ m^2 ∧ 1000000000000*H^6≤ m^3 := by
  have h1 := mul_nonneg (sub_nonneg.mpr hm) (show 0≤ m+10000*H^2 by positivity)
  have h2 := mul_nonneg (sub_nonneg.mpr hm)
    (show 0≤ m^2+m*(10000*H^2)+(10000*H^2)^2 by positivity)
  constructor
  · linarith only [h1]
  · linarith only [h2]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def basePotential_bound (m t : ℚ) (ht : 0≤ t) (hm : 10000*(t+6)^2≤ m) :
    |basePotential m t|≤ 21 := by
  have hH : 0< t+6 := by linarith only [ht]
  have hmp : 0< m := lt_of_lt_of_le (by positivity : 0< 10000*(t+6)^2) hm
  have hh := square_cube_bounds m (t+6) hH.le hmp.le hm
  have h2 : 0≤ (t+6)^2 := by positivity
  have h4 : 0≤ (t+6)^4 := by positivity
  have h6 : 0≤ (t+6)^6 := by positivity
  have hA := abs_div_quarter (qBaseA t) m (1000*(t+6)^2) hmp
    (qBaseA_bound t ht) (by linarith only [hm,h2])
  have hB := abs_div_quarter (qBaseB t) (m^2) (100000*(t+6)^4) (by positivity)
    (qBaseB_bound t ht) (by linarith only [hh.1,h4])
  have hC := abs_div_quarter (qBaseC t) (m^3) (10000000*(t+6)^6) (by positivity)
    (qBaseC_bound t ht) (by linarith only [hh.2,h6])
  rcases abs_le.mp hA with ⟨hAl,hAu⟩
  rcases abs_le.mp hB with ⟨hBl,hBu⟩
  rcases abs_le.mp hC with ⟨hCl,hCu⟩
  unfold basePotential
  apply abs_le.mpr
  constructor <;> linarith only [hAl,hAu,hBl,hBu,hCl,hCu]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def tailPotential_bound (m t : ℚ) (ht : 0≤ t) (hm : 10000*(t+6)^2≤ m) :
    |tailPotential m t|≤ 3 := by
  have hH : 0< t+6 := by linarith only [ht]
  have hmp : 0< m := lt_of_lt_of_le (by positivity : 0< 10000*(t+6)^2) hm
  have hh := square_cube_bounds m (t+6) hH.le hmp.le hm
  have h2 : 0≤ (t+6)^2 := by positivity
  have h4 : 0≤ (t+6)^4 := by positivity
  have h6 : 0≤ (t+6)^6 := by positivity
  have hA := abs_div_quarter (qTailA t) m (100*(t+6)^2) hmp
    (qTailA_bound t ht) (by linarith only [hm,h2])
  have hB := abs_div_quarter (qTailB t) (m^2) (1000*(t+6)^4) (by positivity)
    (qTailB_bound t ht) (by linarith only [hh.1,h4])
  have hC := abs_div_quarter (qTailC t) (m^3) (1000*(t+6)^6) (by positivity)
    (qTailC_bound t ht) (by linarith only [hh.2,h6])
  rcases abs_le.mp hA with ⟨hAl,hAu⟩
  rcases abs_le.mp hB with ⟨hBl,hBu⟩
  rcases abs_le.mp hC with ⟨hCl,hCu⟩
  unfold tailPotential
  apply abs_le.mpr
  constructor <;> linarith only [hAl,hAu,hBl,hBu,hCl,hCu]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def qSecond_nonneg (t : ℚ) (ht : 0≤ t) : 0≤ qSecond t := by
  unfold qSecond
  positivity



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def qSecond_step (L : ℕ) (hL : 1≤ L) : qSecond ((L+1:ℕ):ℚ)≤ 2*qSecond L := by
  have ht : (1:ℚ)≤ L := by exact_mod_cast hL
  have hp := mul_nonneg (show (0:ℚ)≤ L by positivity)
    (show (0:ℚ)≤ (L:ℚ)-1 by linarith only [ht])
  unfold qSecond
  push_cast
  linarith only [hp,ht]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def second_mono (L T : ℕ) (hL : 1≤ L) (hLT : L≤ T) :
    qSecond T/(2:ℚ)^T≤ qSecond L/(2:ℚ)^L := by
  induction T,hLT using Nat.le_induction with
  | base => exact le_rfl
  | succ T hT ih =>
    calc
      _ ≤ (2*qSecond T)/(2:ℚ)^(T+1) :=
        div_le_div_of_nonneg_right (qSecond_step T (by omega)) (by positivity)
      _ = qSecond T/(2:ℚ)^T := by rw [pow_succ];ring
      _ ≤ _ := ih



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def second_at_base (J : ℕ) (hJ : 1≤ J) : qSecond ((2*J-1:ℕ):ℚ)≤ 104*((J:ℚ)+6)^2 := by
  have hc : ((2*J-1:ℕ):ℚ)=2*(J:ℚ)-1 := by
    push_cast [Nat.cast_sub (by omega : 1≤ 2*J)]
    ring
  rw [hc]
  unfold qSecond
  have h0 : (0:ℚ)≤ J := by positivity
  linarith only [h0]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def fourth_doubling (J : ℚ) (hJ : 40≤ J) : (J+7)^4≤ 2*(J+6)^4 := by
  let u := J-40
  have hu : 0≤ u := by dsimp only [u];linarith only [hJ]
  have hp : 0≤ 1*u^4+180*u^3+12138*u^2+363396*u+4075231 := by positivity
  have hid : 1*u^4+180*u^3+12138*u^2+363396*u+4075231=2*(J+6)^4-(J+7)^4 := by
    dsimp only [u]
    ring
  rw [hid] at hp
  linarith only [hp]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def guard_polynomial (J : ℚ) (hJ : 40≤ J) : 0≤ 3000*(J+6)^4-10000*(10*J+7)^2 := by
  let u := J-40
  have hu : 0≤ u := by dsimp only [u];linarith only [hJ]
  have hp : 0≤ 3000*u^4+552000*u^3+37088000*u^2+1086632000*u+11775878000 := by positivity
  have hid : 3000*u^4+552000*u^3+37088000*u^2+1086632000*u+11775878000=3000*(J+6)^4-10000*(10*J+7)^2 := by
    dsimp only [u]
    ring
  rw [hid] at hp
  linarith only [hp]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def center_polynomial (J : ℚ) (hJ : 40≤ J) : 0≤ M6MiddleScalar.center J-61 := by
  let u := J-40
  have hu : 0≤ u := by dsimp only [u];linarith only [hJ]
  have hp : 0≤ (25/4)*u^2+(2009/4)*u+9959 := by positivity
  have hid : (25/4)*u^2+(2009/4)*u+9959=M6MiddleScalar.center J-61 := by
    dsimp only [u]
    unfold M6MiddleScalar.center M6MiddleScalar.avgA
    ring
  rw [hid] at hp
  linarith only [hp]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def center_upper_polynomial (J : ℚ) (hJ : 40≤ J) : 0≤ 100*(J+6)^4-M6MiddleScalar.center J-1 := by
  let u := J-40
  have hu : 0≤ u := by dsimp only [u];linarith only [hJ]
  have hp : 0≤ 100*u^4+18400*u^3+(5078375/4)*u^2+(155735591/4)*u+447735579 := by positivity
  have hid : 100*u^4+18400*u^3+(5078375/4)*u^2+(155735591/4)*u+447735579=100*(J+6)^4-M6MiddleScalar.center J-1 := by
    dsimp only [u]
    unfold M6MiddleScalar.center M6MiddleScalar.avgA
    ring
  rw [hid] at hp
  linarith only [hp]





set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def power_dominates_fourth (J : ℕ) (hJ : 40≤ J) :
    100*((J:ℚ)+6)^4≤ (2:ℚ)^J := by
  induction J,hJ using Nat.le_induction with
  | base => norm_num
  | succ J hJ ih =>
    have hjQ : (40:ℚ)≤ J := by exact_mod_cast hJ
    have hs := fourth_doubling (J:ℚ) hjQ
    have hp := mul_le_mul_of_nonneg_left ih (by norm_num only : (0:ℚ)≤ 2)
    norm_num only [Nat.cast_add,Nat.cast_one]
    calc
      100*((J:ℚ)+1+6)^4 = 100*((J:ℚ)+7)^4 := by ring
      _ ≤ 100*(2*((J:ℚ)+6)^4) :=
        mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = 2*(100*((J:ℚ)+6)^4) := by ring
      _ ≤ 2*(2:ℚ)^J := hp
      _ = (2:ℚ)^(J+1) := by rw [pow_succ];ring



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def power_large (J : ℕ) (hJ : 40≤ J) : (1000000000:ℚ)≤ 2^J := by
  have h := Nat.pow_le_pow_right (by decide +kernel : 1≤ (2:ℕ)) hJ
  have hh : (1000000000:ℕ)≤ 2^J :=
    (show (1000000000:ℕ)≤ 2^40 by decide +kernel).trans h
  exact_mod_cast hh



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def testpoint_guard (J M m : ℚ) (hJ : 40≤ J) (hM : 100*(J+6)^4≤ M)
    (hm : 30*M≤ m) : 10000*(10*J+7)^2≤ m := by
  have hp := guard_polynomial J hJ
  linarith only [hp,hM,hm]



end M6MiddlePotential



namespace M6EvenMiddleArithmetic



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def dyadic_window (z n : ℤ) (k : ℕ) :
    ¬ ((z:ℚ)/2-60/(2:ℚ)^k-1/32 < (n:ℚ) ∧
      (n:ℚ) < (z:ℚ)/2-60/(2:ℚ)^k) := by
  rintro ⟨hlo,hhi⟩
  have hp : 0 < (2:ℚ)^k := by positivity
  by_cases hk : k ≤ 7
  · interval_cases k
    · norm_num only at hlo hhi
      have hl : (1920:ℤ) < 16*z-32*n := by
        exact_mod_cast (show (1920:ℚ) < ((16*z-32*n:ℤ):ℚ) by
          push_cast
          linarith only [hhi])
      have hh : 16*z-32*n < (1921:ℤ) := by
        exact_mod_cast (show ((16*z-32*n:ℤ):ℚ) < (1921:ℚ) by
          push_cast
          linarith only [hlo])
      omega
    · norm_num only at hlo hhi
      have hl : (960:ℤ) < 16*z-32*n := by
        exact_mod_cast (show (960:ℚ) < ((16*z-32*n:ℤ):ℚ) by
          push_cast
          linarith only [hhi])
      have hh : 16*z-32*n < (961:ℤ) := by
        exact_mod_cast (show ((16*z-32*n:ℤ):ℚ) < (961:ℚ) by
          push_cast
          linarith only [hlo])
      omega
    · norm_num only at hlo hhi
      have hl : (480:ℤ) < 16*z-32*n := by
        exact_mod_cast (show (480:ℚ) < ((16*z-32*n:ℤ):ℚ) by
          push_cast
          linarith only [hhi])
      have hh : 16*z-32*n < (481:ℤ) := by
        exact_mod_cast (show ((16*z-32*n:ℤ):ℚ) < (481:ℚ) by
          push_cast
          linarith only [hlo])
      omega
    · norm_num only at hlo hhi
      have hl : (240:ℤ) < 16*z-32*n := by
        exact_mod_cast (show (240:ℚ) < ((16*z-32*n:ℤ):ℚ) by
          push_cast
          linarith only [hhi])
      have hh : 16*z-32*n < (241:ℤ) := by
        exact_mod_cast (show ((16*z-32*n:ℤ):ℚ) < (241:ℚ) by
          push_cast
          linarith only [hlo])
      omega
    · norm_num only at hlo hhi
      have hl : (120:ℤ) < 16*z-32*n := by
        exact_mod_cast (show (120:ℚ) < ((16*z-32*n:ℤ):ℚ) by
          push_cast
          linarith only [hhi])
      have hh : 16*z-32*n < (121:ℤ) := by
        exact_mod_cast (show ((16*z-32*n:ℤ):ℚ) < (121:ℚ) by
          push_cast
          linarith only [hlo])
      omega
    · norm_num only at hlo hhi
      have hl : (60:ℤ) < 16*z-32*n := by
        exact_mod_cast (show (60:ℚ) < ((16*z-32*n:ℤ):ℚ) by
          push_cast
          linarith only [hhi])
      have hh : 16*z-32*n < (61:ℤ) := by
        exact_mod_cast (show ((16*z-32*n:ℤ):ℚ) < (61:ℚ) by
          push_cast
          linarith only [hlo])
      omega
    · norm_num only at hlo hhi
      have hl : (30:ℤ) < 16*z-32*n := by
        exact_mod_cast (show (30:ℚ) < ((16*z-32*n:ℤ):ℚ) by
          push_cast
          linarith only [hhi])
      have hh : 16*z-32*n < (31:ℤ) := by
        exact_mod_cast (show ((16*z-32*n:ℤ):ℚ) < (31:ℚ) by
          push_cast
          linarith only [hlo])
      omega
    · norm_num only at hlo hhi
      have hl : (15:ℤ) < 16*z-32*n := by
        exact_mod_cast (show (15:ℚ) < ((16*z-32*n:ℤ):ℚ) by
          push_cast
          linarith only [hhi])
      have hh : 16*z-32*n < (16:ℤ) := by
        exact_mod_cast (show ((16*z-32*n:ℤ):ℚ) < (16:ℚ) by
          push_cast
          linarith only [hlo])
      omega
  · have hk' : 8 ≤ k := by omega
    have hhpow : (256:ℚ) ≤ 2^k := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num only : 1 ≤ 2) hk')
    have hd : 60/(2:ℚ)^k ≤ 15/64 := by
      apply (div_le_iff₀ hp).mpr
      nlinarith only [hhpow]
    have hd0 : 0 < 60/(2:ℚ)^k := div_pos (by norm_num only) hp
    have h1 : (2*n:ℤ) < z := by
      exact_mod_cast (show 2*(n:ℚ) < z by linarith only [hhi,hd0])
    have h2 : z-1 < (2*n:ℤ) := by
      exact_mod_cast (show (z:ℚ)-1 < 2*n by linarith only [hlo,hd])
    omega



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def center_half (J : ℕ) :
    ∃ z : ℤ, (25*(J:ℚ)^2+9*J-280)/4 = (z:ℚ)/2 := by
  let t := J/2
  have hpar : J%2=0 ∨ J%2=1 := by omega
  rcases hpar with h | h
  · have he : J = 2*t := by dsimp [t]; omega
    refine ⟨50*(t:ℤ)^2+9*t-140, ?_⟩
    rw [he]
    push_cast
    ring
  · have he : J = 2*t+1 := by dsimp [t]; omega
    refine ⟨50*(t:ℤ)^2+59*t-123, ?_⟩
    rw [he]
    push_cast
    ring



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def root_window (J k : ℕ) (n : ℤ) :
    ¬ ((30*(2:ℚ)^J+(25*(J:ℚ)^2+9*J-280)/4)-60/(2:ℚ)^k-1/32 < n ∧
      (n:ℚ) < (30*(2:ℚ)^J+(25*(J:ℚ)^2+9*J-280)/4)-60/(2:ℚ)^k) := by
  obtain ⟨z,hz⟩ := center_half J
  have he :
      30*(2:ℚ)^J+(25*(J:ℚ)^2+9*J-280)/4 =
        ((60*(2:ℤ)^J+z:ℤ):ℚ)/2 := by
    rw [hz]
    push_cast
    ring
  rw [he]
  exact dyadic_window _ _ _



end M6EvenMiddleArithmetic


namespace M6MiddleRoot


open M6MiddleScalar



noncomputable def correction (J L : ℕ) : ℚ := 60/(2:ℚ)^(L+1-2*J)



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def correction_bounds (J L : ℕ) : 0≤ correction J L ∧ correction J L≤ 60 := by
  have hp : (1:ℚ)≤ 2^(L+1-2*J) := by
    induction L+1-2*J with
    | zero => norm_num
    | succ k ih => rw [pow_succ];linarith only [ih]
  unfold correction
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith only [hp])⟩



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def correction_value (J L : ℕ) (hJ : 1≤ J) (hL : 2*J-1≤ L) :
    4/(2:ℚ)^L=(2/15)*correction J L/((2:ℚ)^J)^2 := by
  have hp : (2:ℚ)^L*2=((2:ℚ)^J)^2*(2:ℚ)^(L+1-2*J) := by
    calc
      _ = (2:ℚ)^(L+1) := (pow_succ _ _).symm
      _ = (2:ℚ)^(J*2+(L+1-2*J)) := by congr 1;omega
      _ = _ := by rw [pow_add,pow_mul]
  unfold correction
  field_simp (disch := positivity) <;> nlinarith only [hp]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def center_eq (J : ℕ) :
    center J=(25*(J:ℚ)^2+9*J-280)/4 := by
  unfold center avgA
  ring



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def integer_bracket (J k : ℕ)
    (hx : (152:ℚ)≤ 30*(2:ℚ)^J+center J-60/(2:ℚ)^k) :
    ∃ n : ℕ,151≤ n ∧
      30*(2:ℚ)^J+center J-60/(2:ℚ)^k-1≤ (n:ℚ) ∧
      (n:ℚ)≤ 30*(2:ℚ)^J+center J-60/(2:ℚ)^k-1/32 ∧
      30*(2:ℚ)^J+center J-60/(2:ℚ)^k≤ ((n+1:ℕ):ℚ) ∧
      ((n+1:ℕ):ℚ)≤ 30*(2:ℚ)^J+center J-60/(2:ℚ)^k+1 := by
  let x := 30*(2:ℚ)^J+center J-60/(2:ℚ)^k
  let N := Nat.ceil x
  have hle : x≤ (N:ℚ) := Nat.le_ceil x
  have hlt : (N:ℚ)< x+1 :=
    Nat.ceil_lt_add_one (show 0≤ x by dsimp only [x];linarith only [hx])
  have hN : 1≤ N := by
    by_contra! hh
    have hz : N=0 := by omega
    rw [hz,Nat.cast_zero] at hle
    dsimp only [x] at hle
    linarith only [hle,hx]
  let n := N-1
  have hnN : n+1=N := by dsimp only [n];omega
  have he : (n:ℚ)+1=(N:ℚ) := by exact_mod_cast hnN
  have hnlo : x-1≤ (n:ℚ) := by linarith only [hle,he]
  have hnhi : (n:ℚ)< x := by linarith only [hlt,he]
  have hn : 151≤ n := by
    have hh : (151:ℚ)≤ n := by dsimp only [x] at hnlo;linarith only [hnlo,hx]
    exact_mod_cast hh
  have hg := M6EvenMiddleArithmetic.root_window J k (n:ℤ)
  rw [←center_eq J] at hg
  change ¬(x-1/32< (n:ℚ) ∧ (n:ℚ)< x) at hg
  have hgap : (n:ℚ)≤ x-1/32 := by
    by_contra! hh
    exact hg ⟨hh,hnhi⟩
  refine ⟨n,hn,hnlo,hgap,?_,?_⟩
  · rw [hnN]
    exact hle
  · rw [hnN]
    exact hlt.le



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def point_bounds (P c D m : ℚ) (hP : 0≤ P) (hc : 61≤ c) (hcP : c+1≤ P)
    (hD0 : 0≤ D) (hD1 : D≤ 60)
    (hlo : 30*P+c-D-1≤ m) (hhi : m≤ 30*P+c-D+1) :
    30*P≤ m ∧ m≤ 32*P := by
  constructor <;> linarith only [hP,hc,hcP,hD0,hD1,hlo,hhi]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def actual_size (m J : ℕ) (hb : 15*2^J≤ 16*m) (hP : 10*J+1≤ 2^J) :
    10*J+1≤ 2*m := by
  omega



noncomputable def ideal (J P m D : ℚ) : ℚ :=
  -120/m+9900/m^2-1259700/m^3+
    4/P*(1-avgA J/m+avgB J/m^2)+(2/15)*D/P^2



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def ideal_scale (J P m D : ℚ) (hP : P≠ 0) (hm : m≠ 0) :
    P^2*m^3*ideal J P m D=idealPoly J P m D := by
  unfold ideal idealPoly
  field_simp [hP,hm] <;> ring



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def positive_transfer (A S I Q E F : ℚ) (hA : 0< A) (hS : 0< S)
    (hscale : A*S*I=Q) (hbound : -E≤ S*(F-I)) (hsign : 0< Q-E*A) :
    0< F := by
  have h := mul_le_mul_of_nonneg_left hbound hA.le
  have hp : 0< (A*S)*F := by linarith only [h,hscale,hsign]
  by_contra! hF
  have hn := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hA.le hS.le) hF
  linarith only [hp,hn]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def negative_transfer (A S I Q E F : ℚ) (hA : 0< A) (hS : 0< S)
    (hscale : A*S*I=Q) (hbound : S*(F-I)≤ E) (hsign : Q+E*A< 0) :
    F< 0 := by
  have h := mul_le_mul_of_nonneg_left hbound hA.le
  have hp : (A*S)*F< 0 := by linarith only [h,hscale,hsign]
  by_contra! hF
  have hn := mul_nonneg (mul_nonneg hA.le hS.le) hF
  linarith only [hp,hn]



end M6MiddleRoot



namespace M6MiddleBudgets



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def square_cap (P m : ℚ) (hP : 0≤ P) (hm0 : 0≤ m) (hm : m≤ 32*P) :
    m^2≤ 1024*P^2 := by
  have h := mul_nonneg (sub_nonneg.mpr hm) (show 0≤ 32*P+m by positivity)
  linarith only [h]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def truncation_budget (P m C : ℚ) (hP4 : 4≤ P) (hm0 : 0≤ m) (hm : m≤ 32*P)
    (hC0 : 0≤ C) (hC : C≤ P) :
    C*P*m^2/P^10≤ 1 := by
  have hP : 0< P := by linarith only [hP4]
  have hs := square_cap P m hP.le hm0 hm
  have hN := mul_le_mul_of_nonneg_left hs (show 0≤ C*P by positivity)
  have hC' := mul_le_mul_of_nonneg_right hC (show 0≤ 1024*P^3 by positivity)
  have hn : C*P*m^2≤ 1024*P^4 := by linarith only [hN,hC']
  have h2p := mul_nonneg (show 0≤ P-4 by linarith only [hP4])
    (show 0≤ P+4 by positivity)
  have h2 : 16≤ P^2 := by linarith only [h2p]
  have h4p := mul_nonneg (show 0≤ P^2-16 by linarith only [h2])
    (show 0≤ P^2+16 by positivity)
  have h4 : 256≤ P^4 := by linarith only [h4p]
  have h6p := mul_le_mul h4 h2 (by norm_num only : (0:ℚ)≤ 16) (by positivity : (0:ℚ)≤ P^4)
  have h6 : 1024≤ P^6 := by linarith only [h6p]
  have h10p := mul_le_mul_of_nonneg_right h6 (show 0≤ P^4 by positivity)
  have h10 : 1024*P^4≤ P^10 := by linarith only [h10p]
  apply (div_le_iff₀ (by positivity : (0:ℚ)< P^10)).mpr
  linarith only [hn,h10]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def baseline_budget (P m : ℚ) (hPbig : 1000000000≤ P) (hm : 30*P≤ m) :
    10000000000000*P/m^2≤ 12 := by
  have hP : 0< P := by linarith only [hPbig]
  have hmp : 0< m := by linarith only [hPbig,hm]
  have hs := mul_nonneg (show 0≤ m-30*P by linarith only [hm])
    (show 0≤ m+30*P by positivity)
  have hp := mul_le_mul_of_nonneg_right hPbig hP.le
  apply (div_le_iff₀ (by positivity : (0:ℚ)< m^2)).mpr
  linarith only [hs,hp,hP]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def first_budget (P m H : ℚ) (hH : 0≤ H) (hP : 100*H^4≤ P)
    (hPpos : 0< P) (hm : 30*P≤ m) :
    2000*H^6/m+2000000*H^8/m^2≤ (2/3)*H^2+1 := by
  have hmp : 0< m := by linarith only [hPpos,hm]
  have hmH : 3000*H^4≤ m := by linarith only [hP,hm]
  have hh := mul_le_mul_of_nonneg_right hmH (show 0≤ H^2 by positivity)
  have hfirst : 2000*H^6/m≤ (2/3)*H^2 := by
    apply (div_le_iff₀ hmp).mpr
    linarith only [hh]
  have hs := mul_nonneg (sub_nonneg.mpr hmH)
    (show 0≤ m+3000*H^4 by positivity)
  have h8 : 0≤ H^8 := by positivity
  have hsecond : 2000000*H^8/m^2≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0:ℚ)< m^2)).mpr
    linarith only [hs,h8]
  linarith only [hfirst,hsecond]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def second_budget (P m H X : ℚ) (hP : 0< P) (hm : m≤ 32*P)
    (hX0 : 0≤ X) (hX : X≤ 6240*H^2) :
    X*m/(30*P)≤ 6656*H^2 := by
  have h1 := mul_le_mul_of_nonneg_left hm hX0
  have h2 := mul_le_mul_of_nonneg_right hX (show 0≤ 32*P by positivity)
  apply (div_le_iff₀ (by positivity : (0:ℚ)< 30*P)).mpr
  linarith only [h1,h2]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def later_budget (P m : ℚ) (hP : 0< P) (hm0 : 0≤ m) (hm : m≤ 32*P) :
    (64/3)*m^2/P^2≤ 22000 := by
  have hs := square_cap P m hP.le hm0 hm
  have hp : 0≤ P^2 := by positivity
  apply (div_le_iff₀ (by positivity : (0:ℚ)< P^2)).mpr
  linarith only [hs,hp,hP]



end M6MiddleBudgets




namespace M6MiddleCompression


open M6MiddleMoments M6MiddlePotential M6MiddleRoot



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def correction_ratio (J L : ℕ) (hJ : 1≤ J) (hL : 2*J-1≤ L) :
    correction J L=30*((2:ℚ)^J)^2/(2:ℚ)^L := by
  have h := correction_value J L hJ hL
  have hJ0 : (2:ℚ)^J≠ 0 := by positivity
  have hL0 : (2:ℚ)^L≠ 0 := by positivity
  field_simp [hJ0,hL0] at h ⊢
  linarith only [h]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def second_moment_budget (J L : ℕ) (hJ : 40≤ J) (hL : 2*J-1≤ L) :
    correction J L*qSecond L≤ 6240*((J:ℚ)+6)^2 := by
  let L0 := 2*J-1
  let P : ℚ := (2:ℚ)^J
  have h0 : 1≤ L0 := by dsimp only [L0];omega
  have hm := second_mono L0 L h0 hL
  have hbase : correction J L0=60 := by
    unfold correction
    rw [show L0+1-2*J=0 by dsimp only [L0];omega]
    norm_num
  have hq := second_at_base J (by omega)
  change qSecond L0≤ 104*((J:ℚ)+6)^2 at hq
  calc
    _ = 30*P^2*(qSecond L/(2:ℚ)^L) := by
      rw [correction_ratio J L (by omega) hL]
      dsimp only [P]
      ring
    _ ≤ 30*P^2*(qSecond L0/(2:ℚ)^L0) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = correction J L0*qSecond L0 := by
      rw [correction_ratio J L0 (by omega) (by dsimp only [L0];omega)]
      dsimp only [P]
      ring
    _ = 60*qSecond L0 := by rw [hbase]
    _ ≤ 60*(104*((J:ℚ)+6)^2) := mul_le_mul_of_nonneg_left hq (by norm_num)
    _ = _ := by ring



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def second_nonneg (J L : ℕ) : 0≤ correction J L*qSecond L :=
  mul_nonneg (correction_bounds J L).1 (qSecond_nonneg L (by positivity))



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def second_loss_bound (J L : ℕ) (m : ℚ) (hJ : 40≤ J) (hL : 2*J-1≤ L)
    (hm : m≤ 32*(2:ℚ)^J) :
    correction J L*qSecond L*m/(30*(2:ℚ)^J)≤ 6656*((J:ℚ)+6)^2 :=
  M6MiddleBudgets.second_budget ((2:ℚ)^J) m ((J:ℚ)+6) (correction J L*qSecond L)
    (by positivity) hm (second_nonneg J L) (second_moment_budget J L hJ hL)



end M6MiddleCompression




namespace M6MiddleScaledErrors



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def scaled_abs (P m x B : ℚ) (hP : 0≤ P) (hm : 0< m) (h : |m^4*x|≤ B) :
    |P*m^2*x|≤ P*B/m^2 := by
  have hm0 : m≠ 0 := ne_of_gt hm
  have he : P*m^2*x=(P/m^2)*(m^4*x) := by field_simp [hm0] <;> ring
  calc
    _ = (P/m^2)*|m^4*x| := by
      rw [he,abs_mul,abs_of_nonneg (div_nonneg hP (by positivity))]
    _ ≤ (P/m^2)*B := mul_le_mul_of_nonneg_left h (div_nonneg hP (by positivity))
    _ = _ := by ring



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def scaled_twice_abs (P m x B : ℚ) (hP : 0≤ P) (hm : 0< m) (h : |m^4*x|≤ B) :
    |P*m^2*(2*x)|≤ 2*P*B/m^2 := by
  have hs := scaled_abs P m x B hP hm h
  calc
    _ = 2*|P*m^2*x| := by
      rw [show P*m^2*(2*x)=2*(P*m^2*x) by ring,abs_mul]
      norm_num only [abs_of_pos (by norm_num only : (0:ℚ)< 2)]
    _ ≤ 2*(P*B/m^2) := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = _ := by ring



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def third_abs (q B m : ℚ) (hm : 0< m) (h : |q|≤ B) : |2*q/m|≤ 2*B/m := by
  rw [abs_div,abs_mul,abs_of_pos hm]
  norm_num only [abs_of_pos (by norm_num only : (0:ℚ)< 2)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) hm.le



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def terminal_abs (S T b f : ℚ) (hS : 0≤ S) (hT : 0< T)
    (hb : |b|≤ 21) (hf : |f|≤ 3) :
    |-S*(b+2*f)/(2*T)|≤ (27/2)*(S/T) := by
  have hbf : |b+2*f|≤ 27 := by
    calc
      _ ≤ |b|+|2*f| := abs_add_le _ _
      _ = |b|+2*|f| := by
        rw [abs_mul]
        norm_num only [abs_of_pos (by norm_num only : (0:ℚ)< 2)]
      _ ≤ 27 := by linarith only [hb,hf]
  rw [abs_div,abs_mul,abs_neg,abs_of_nonneg hS,
    abs_of_pos (by positivity : (0:ℚ)< 2*T)]
  calc
    _ ≤ S*27/(2*T) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbf hS) (by positivity)
    _ = _ := by
      have hT0 : T≠ 0 := ne_of_gt hT
      field_simp [hT0] <;> ring



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def combine_bounds (H K U e0 e1 et es later : ℚ)
    (hU : 0≤ U) (h0 : |e0|≤ 12) (h1 : |e1|≤ (2/3)*H^2+1)
    (ht : |et|≤ (27/2)*U) (hslo : -2*U-6656*H^2≤ es) (hshi : es≤ 0)
    (hcushion : (5*K^2+28)*U≤ 1) (hlater : later≤ 22000) :
    -(7000*H^2+100000)≤ e0+e1+et+es-5*K^2*U ∧
      e0+e1+et+es+14*U+later≤ 7000*H^2+100000+22000 := by
  have h0b := abs_le.mp h0
  have h1b := abs_le.mp h1
  have htb := abs_le.mp ht
  have hH2 : 0≤ H^2 := by positivity
  have hKU : 0≤ K^2*U := by positivity
  constructor
  · linarith only [h0b.1,h1b.1,htb.1,hslo,hcushion,hU,hH2]
  · linarith only [h0b.2,h1b.2,htb.2,hshi,hcushion,hU,hH2,hKU,hlater]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def coefficient_dominance (J : ℚ) (hJ : 0≤ J) :
    500*J^2+28≤ 100*(J+6)^4 := by
  have hp : 0≤ 100*J^4+2400*J^3+21100*J^2+86400*J+129572 := by positivity
  linarith only [hp]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def guard_data (K n : ℕ) (hn : (10000:ℚ)*((K:ℚ)+7)^2≤ n) :
    151≤ n ∧ 8*(K+7)≤ n ∧ 3*K+17≤ n := by
  have hK : (0:ℚ)≤ K := by positivity
  have hp0 : 0≤ 10000*(K:ℚ)^2+140000*K+489849 := by positivity
  have hp1 : 0≤ 10000*(K:ℚ)^2+139992*K+489944 := by positivity
  have hp2 : 0≤ 10000*(K:ℚ)^2+139997*K+489983 := by positivity
  have h0 : (151:ℚ)≤ n := by linarith only [hn,hp0]
  have h1 : (8:ℚ)*((K:ℚ)+7)≤ n := by linarith only [hn,hp1]
  have h2 : (3:ℚ)*(K:ℚ)+17≤ n := by linarith only [hn,hp2]
  exact ⟨by exact_mod_cast h0,by exact_mod_cast h1,by exact_mod_cast h2⟩



end M6MiddleScaledErrors


namespace M6MiddleRatio


open Finset


end M6MiddleRatio



namespace M6MiddleFixedAtoms


open Finset


end M6MiddleFixedAtoms



namespace M6MiddleProfile


open Finset M6MiddleFixedAtoms


end M6MiddleProfile



namespace M6MiddlePrefix


open Finset M6MiddleFixedAtoms M6MiddleProfile


end M6MiddlePrefix



namespace M6MiddleSums


open Finset M6MiddleRatio M6MiddleFixedAtoms


end M6MiddleSums



namespace M6MiddleUniformBridge


open Finset M6MiddleFixedAtoms M6MiddleProfile



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def cancel_ratio (c p x : ℚ) (hc : c≠ 0) (hp : p≠ 0) :
    (p*x/c)/p=x/c := by
  field_simp [hc,hp] <;> ring



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def sum_division (f : ℕ → ℚ) (N : ℕ) (c : ℚ) :
    (∑ i ∈ range N,f i)/c=∑ i ∈ range N,f i/c := by
  simp only [div_eq_mul_inv,sum_mul]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def filtered_range_tail (f : ℕ → ℚ) (L K : ℕ) :
    (∑ j ∈ range (K+1),if L≤ j then f j else 0)=
      ∑ i ∈ range (K+1-L),f (L+i) := by
  by_cases hL : L≤ K+1
  · have hz : (∑ j ∈ range L,if L≤ j then f j else 0)=0 := by
      apply sum_eq_zero
      intro j hj
      rw [if_neg (by have hh := mem_range.mp hj;omega : ¬L≤ j)]
    conv_lhs => rw [show K+1=L+(K+1-L) by omega,sum_range_add]
    rw [hz,zero_add]
    apply sum_congr rfl
    intro i hi
    rw [if_pos (by omega : L≤ L+i)]
  · rw [show K+1-L=0 by omega,sum_range_zero]
    apply sum_eq_zero
    intro j hj
    rw [if_neg (by have hh := mem_range.mp hj;omega : ¬L≤ j)]



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def term_value (m j q : ℕ) (hm : 3≤ m) (hq : q=1 ∨ q=2) :
    ((2*m-j).choose (m+2*j-3+q):ℚ)/C m=M6MiddleRatio.T m j (3-q)/(2:ℚ)^j := by
  have hcol : m+2*j-3+q=m+2*j-(3-q) := by omega
  rw [hcol]
  unfold M6MiddleRatio.T M6MiddleRatio.B
  change ((2*m-j).choose (m+2*j-(3-q)):ℚ)/M6MiddleRatio.C m=
    ((2:ℚ)^j*((2*m-j).choose (m+2*j-(3-q)):ℚ)/M6MiddleRatio.C m)/(2:ℚ)^j
  exact (cancel_ratio _ _ _ (ne_of_gt (M6MiddleRatio.C_pos m)) (by positivity)).symm



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def rawTail_as_sum (m q L K : ℕ) (hm : 3≤ m) (hq : q=1 ∨ q=2) :
    M6MiddlePrefix.rawTail m q L K=M6MiddleSums.rawTail m (3-q) L (K+1-L) := by
  unfold M6MiddlePrefix.rawTail M6MiddlePrefix.chooseTail
  rw [sum_division]
  calc
    _ = ∑ j ∈ range (K+1),if L≤ j then M6MiddleRatio.T m j (3-q)/(2:ℚ)^j else 0 := by
      apply sum_congr rfl
      intro j hj
      by_cases hLj : L≤ j
      · rw [if_pos hLj,if_pos hLj]
        exact term_value m j q hm hq
      · rw [if_neg hLj,if_neg hLj,zero_div]
    _ = _ := filtered_range_tail (fun j => M6MiddleRatio.T m j (3-q)/(2:ℚ)^j) L K



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def profile_as_two_tails (m J L K : ℕ) (hm : 3≤ m) :
    M6MiddlePrefix.profile m K [J,L]=baseProfile m K+
      2*M6MiddleSums.rawTail m 2 J (K+1-J)+2*M6MiddleSums.rawTail m 1 L (K+1-L) := by
  simp [M6MiddlePrefix.profile,Finset.sum_range_succ]
  rw [rawTail_as_sum m 1 J K hm (Or.inl rfl),rawTail_as_sum m 2 L K hm (Or.inr rfl)]
  ring



end M6MiddleUniformBridge



namespace M6MiddleUniform

open Finset M6MiddleMoments M6MiddlePotential M6MiddleScaledErrors M6MiddleRoot
  M6MiddleBudgets M6MiddleCompression M6MiddleUniformBridge M6MiddleBaselineTaylor M6MiddleSecond


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def second_window_bounds (m L K : ℕ) (hm : 1≤ m) (hL : 1≤ L) (hguard : 3*(K+1)≤ m) :
    4/(2:ℚ)^L-4/(2:ℚ)^(K+1)-qSecond L/((m:ℚ)*(2:ℚ)^L)≤
      2*rawSecond m L (K+1-L) ∧
      2*rawSecond m L (K+1-L)≤ 4/(2:ℚ)^L := by
  by_cases hLK : L≤ K+1
  · have he : L+(K+1-L)=K+1 := by omega
    have hlo := second_lower m L (K+1-L) hm hL (by rw [he];exact hguard)
    have hhi := second_upper m L (K+1-L) hL (by rw [he];omega)
    rw [he] at hlo
    refine ⟨hlo,?_⟩
    calc
      _ ≤ 2*(2/(2:ℚ)^L) := mul_le_mul_of_nonneg_left hhi (by norm_num)
      _ = _ := by ring
  · have hN : K+1-L=0 := by omega
    rw [hN]
    unfold rawSecond
    rw [sum_range_zero,mul_zero]
    have hp : (2:ℚ)^(K+1)≤ 2^L :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : 4/(2:ℚ)^L≤ 4/(2:ℚ)^(K+1) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith only [hp]
    have hq : 0≤ qSecond L/((m:ℚ)*(2:ℚ)^L) :=
      div_nonneg (qSecond_nonneg L (by positivity)) (by positivity)
    constructor
    · linarith only [hdiv,hq]
    · positivity


noncomputable def lowerValue (m J L : ℕ) : ℚ :=
  M6MiddlePrefix.profile m (10*J) [J,L]-5*((10*J:ℕ):ℚ)^2/(2:ℚ)^(10*J)


noncomputable def upperValue (m J L : ℕ) : ℚ :=
  M6MiddlePrefix.profile m (10*J) [J,L]+14/(2:ℚ)^(10*J)+(16/3)/(2:ℚ)^(3*J-2)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def scaled_bounds (m J L : ℕ) (hJ : 40≤ J) (hL : 2*J-1≤ L)
    (hm30 : 30*(2:ℚ)^J≤ (m:ℚ)) (hm32 : (m:ℚ)≤ 32*(2:ℚ)^J) :
    -M6MiddleScalar.error J≤
      (2:ℚ)^J*(m:ℚ)^2*(lowerValue m J L-ideal J ((2:ℚ)^J) m (correction J L)) ∧
      (2:ℚ)^J*(m:ℚ)^2*(upperValue m J L-ideal J ((2:ℚ)^J) m (correction J L))≤
        M6MiddleScalar.error J+22000 := by
  let P : ℚ := (2:ℚ)^J
  let n : ℚ := m
  let H : ℚ := (J:ℚ)+6
  let K : ℕ := 10*J
  let S : ℚ := P*n^2
  let U : ℚ := S/(2:ℚ)^K
  let N1 := K+1-J
  let N2 := K+1-L
  let bpot := basePotential n ((K+1:ℕ):ℚ)
  let fpot := tailPotential n ((K+1:ℕ):ℚ)
  let ibase : ℚ := -120/n+9900/n^2-1259700/n^3
  let eb := M6MiddleProfile.baseProfile m K-(ibase-bpot/(2:ℚ)^(K+1))
  let ef := M6MiddleSums.rawTail m 2 J N1-
    (tailPotential n J/P-fpot/(2:ℚ)^(K+1))
  let e0 := S*eb
  let e1 := S*(2*ef)+2*qTailC J/n
  let et := -S*(bpot+2*fpot)/(2:ℚ)^(K+1)
  let es := S*(2*M6MiddleSums.rawTail m 1 L N2-4/(2:ℚ)^L)
  let lat := S*((16/3)/(2:ℚ)^(3*J-2))
  have hJQ : (40:ℚ)≤ J := by exact_mod_cast hJ
  have hP : 0< P := by dsimp only [P];positivity
  have hn30 : 30*P≤ n := hm30
  have hn32 : n≤ 32*P := hm32
  have hn : 0< n := by linarith only [hP,hn30]
  have hS : 0< S := by dsimp only [S];positivity
  have hU : 0≤ U := by dsimp only [U];positivity
  have hH : 0≤ H := by dsimp only [H];positivity
  have hP0 : P≠ 0 := ne_of_gt hP
  have hn0 : n≠ 0 := ne_of_gt hn
  have hExp := power_dominates_fourth J hJ
  change 100*H^4≤ P at hExp
  have hBig := power_large J hJ
  change (1000000000:ℚ)≤ P at hBig
  have hKcast : (K:ℚ)=10*(J:ℚ) := by dsimp only [K];push_cast;ring
  have hDom : (10000:ℚ)*((K:ℚ)+7)^2≤ n := by
    rw [hKcast]
    exact testpoint_guard (J:ℚ) P n hJQ hExp hn30
  have hSizes := guard_data K m hDom
  have hm151 : 151≤ m := hSizes.1
  have hK3 : 3≤ K := by dsimp only [K];omega
  have hN1 : J+N1=K+1 := by dsimp only [N1,K];omega
  have hBase := baseline_error m K hm151 hK3 hSizes.2.1
  change |n^4*eb|≤ 10000000000000 at hBase
  have hFirst := first_error m J N1 (by omega) (by rw [hN1];exact hSizes.2.1)
  rw [hN1] at hFirst
  change |n^4*ef|≤ 10000*qE J/P at hFirst
  have he0 : |e0|≤ 12 := by
    calc
      _ ≤ P*10000000000000/n^2 := scaled_abs P n eb _ hP.le hn hBase
      _ = 10000000000000*P/n^2 := by ring
      _ ≤ 12 := baseline_budget P n hBig hn30
  have hfScaled : |S*(2*ef)|≤ 2000000*H^8/n^2 := by
    calc
      _ ≤ 2*P*(10000*qE J/P)/n^2 := scaled_twice_abs P n ef _ hP.le hn hFirst
      _ = 20000*qE J/n^2 := by field_simp [hP0,hn0] <;> ring
      _ ≤ (20000*(100*H^8))/n^2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (qE_bound (J:ℚ) (by positivity)) (by norm_num))
          (by positivity)
      _ = _ := by ring
  have hcScaled : |2*qTailC J/n|≤ 2000*H^6/n := by
    calc
      _ ≤ 2*(1000*H^6)/n :=
        third_abs (qTailC J) (1000*H^6) n hn (qTailC_bound (J:ℚ) (by positivity))
      _ = _ := by ring
  have he1 : |e1|≤ (2/3)*H^2+1 := by
    calc
      _ ≤ |S*(2*ef)|+|2*qTailC J/n| := abs_add_le _ _
      _ ≤ 2000000*H^8/n^2+2000*H^6/n := add_le_add hfScaled hcScaled
      _ = 2000*H^6/n+2000000*H^8/n^2 := by ring
      _ ≤ _ := first_budget P n H hH hExp hP hn30
  have hEnd : (((K+1:ℕ):ℚ)+6)=(K:ℚ)+7 := by push_cast;ring
  have hBpot : |bpot|≤ 21 := basePotential_bound n ((K+1:ℕ):ℚ) (by positivity)
    (by rw [hEnd];exact hDom)
  have hFpot : |fpot|≤ 3 := tailPotential_bound n ((K+1:ℕ):ℚ) (by positivity)
    (by rw [hEnd];exact hDom)
  have hPowEnd : (2:ℚ)^(K+1)=2*(2:ℚ)^K := by rw [pow_succ];ring
  have het : |et|≤ (27/2)*U := by
    change |-S*(bpot+2*fpot)/(2:ℚ)^(K+1)|≤ (27/2)*(S/(2:ℚ)^K)
    rw [hPowEnd]
    exact terminal_abs S ((2:ℚ)^K) bpot fpot hS.le (by positivity) hBpot hFpot
  have hWindow := second_window_bounds m L K (by omega) (by omega) (by omega)
  have hRawSecond : rawSecond m L N2=M6MiddleSums.rawTail m 1 L N2 := rfl
  change 4/(2:ℚ)^L-4/(2:ℚ)^(K+1)-qSecond L/(n*(2:ℚ)^L)≤
    2*rawSecond m L N2 ∧ 2*rawSecond m L N2≤ 4/(2:ℚ)^L at hWindow
  rw [hRawSecond] at hWindow
  have hesHi : es≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hS.le
      (show 2*M6MiddleSums.rawTail m 1 L N2-4/(2:ℚ)^L≤ 0 by linarith only [hWindow.2])
  have hLoss := second_loss_bound J L n hJ hL hn32
  have hTerm :
      S*(qSecond L/(n*(2:ℚ)^L))=correction J L*qSecond L*n/(30*P) := by
    rw [correction_ratio J L (by omega) hL]
    change (P*n^2)*(qSecond L/(n*(2:ℚ)^L))=
      (30*P^2/(2:ℚ)^L)*qSecond L*n/(30*P)
    field_simp (disch := first | assumption | positivity) <;> ring
  have hTerm0 : S*(4/(2:ℚ)^(K+1))=2*U := by
    dsimp only [U]
    rw [hPowEnd]
    ring
  have hesLo : -2*U-6656*H^2≤ es := by
    have hrow : -4/(2:ℚ)^(K+1)-qSecond L/(n*(2:ℚ)^L)≤
        2*M6MiddleSums.rawTail m 1 L N2-4/(2:ℚ)^L := by
      have hh := sub_le_sub_right hWindow.1 (4/(2:ℚ)^L)
      convert hh using 1 <;> ring
    have hs := mul_le_mul_of_nonneg_left hrow hS.le
    have hi : S*(-4/(2:ℚ)^(K+1)-qSecond L/(n*(2:ℚ)^L))=
        -2*U-correction J L*qSecond L*n/(30*P) := by
      calc
        _ = -(S*(4/(2:ℚ)^(K+1)))-S*(qSecond L/(n*(2:ℚ)^L)) := by ring
        _ = _ := by rw [hTerm0,hTerm] <;> ring
    rw [hi] at hs
    change correction J L*qSecond L*n/(30*P)≤ 6656*H^2 at hLoss
    change -2*U-correction J L*qSecond L*n/(30*P)≤ es at hs
    linarith only [hs,hLoss]
  have hCoefficient : 5*(K:ℚ)^2+28≤ P := by
    rw [hKcast]
    calc
      _ = 500*(J:ℚ)^2+28 := by ring
      _ ≤ 100*H^4 := coefficient_dominance (J:ℚ) (by positivity)
      _ ≤ P := hExp
  have hPowK : (2:ℚ)^K=P^10 := by
    dsimp only [K,P]
    rw [Nat.mul_comm 10 J,pow_mul]
  have hCushion : (5*(K:ℚ)^2+28)*U≤ 1 := by
    calc
      _ = (5*(K:ℚ)^2+28)*P*n^2/P^10 := by dsimp only [U,S];rw [hPowK];ring
      _ ≤ 1 := truncation_budget P n (5*(K:ℚ)^2+28) (by linarith only [hBig]) hn.le hn32
        (by positivity) hCoefficient
  have hPow3 : (2:ℚ)^(3*J-2)*4=P^3 := by
    calc
      _ = (2:ℚ)^(3*J-2)*(2:ℚ)^2 := by norm_num
      _ = (2:ℚ)^(3*J-2+2) := (pow_add _ _ _).symm
      _ = (2:ℚ)^(J*3) := by congr 1;omega
      _ = _ := by rw [pow_mul]
  have hLater : lat≤ 22000 := by
    have he : lat=(64/3)*n^2/P^2 := by
      dsimp only [lat,S]
      field_simp (disch := first | assumption | positivity)
      linarith only [hPow3]
    rw [he]
    exact later_budget P n hP hn.le hn32
  have hAggregate := combine_bounds H (K:ℚ) U e0 e1 et es lat hU he0 he1 het hesLo hesHi hCushion hLater
  have hA : qTailA (J:ℚ)=-2*M6MiddleScalar.avgA J := by
    simpa only [M6MiddleScalar.avgA] using tailA_average (J:ℚ)
  have hB : qTailB (J:ℚ)=2*M6MiddleScalar.avgB J := by
    simpa only [M6MiddleScalar.avgB] using tailB_average (J:ℚ)
  have hPotJ : tailPotential n J=
      2-2*M6MiddleScalar.avgA J/n+2*M6MiddleScalar.avgB J/n^2+qTailC J/n^3 := by
    unfold tailPotential
    rw [hA,hB]
    ring
  have hDvalue : (2/15)*correction J L/P^2=4/(2:ℚ)^L :=
    (correction_value J L (by omega) hL).symm
  have hProfile := profile_as_two_tails m J L K (by omega)
  change M6MiddlePrefix.profile m K [J,L]=M6MiddleProfile.baseProfile m K+
    2*M6MiddleSums.rawTail m 2 J N1+2*M6MiddleSums.rawTail m 1 L N2 at hProfile
  have hDecomp :
      S*(M6MiddlePrefix.profile m K [J,L]-ideal J P n (correction J L))=e0+e1+et+es := by
    dsimp only [e0,e1,et,es,eb,ef,S,ibase,bpot,fpot]
    rw [hProfile,hPotJ]
    unfold ideal
    rw [hDvalue]
    field_simp (disch := first | assumption | positivity) <;> ring
  have hLow :
      S*(M6MiddlePrefix.profile m K [J,L]-5*(K:ℚ)^2/(2:ℚ)^K-ideal J P n (correction J L))=
      e0+e1+et+es-5*(K:ℚ)^2*U := by
    calc
      _ = S*(M6MiddlePrefix.profile m K [J,L]-ideal J P n (correction J L))-5*(K:ℚ)^2*U := by
        dsimp only [U]
        ring
      _ = _ := by rw [hDecomp]
  have hUp :
      S*(M6MiddlePrefix.profile m K [J,L]+14/(2:ℚ)^K+(16/3)/(2:ℚ)^(3*J-2)-
        ideal J P n (correction J L))=e0+e1+et+es+14*U+lat := by
    calc
      _ = S*(M6MiddlePrefix.profile m K [J,L]-ideal J P n (correction J L))+14*U+lat := by
        dsimp only [U,lat]
        ring
      _ = _ := by rw [hDecomp]
  change -M6MiddleScalar.error J≤
    S*(M6MiddlePrefix.profile m K [J,L]-5*(K:ℚ)^2/(2:ℚ)^K-ideal J P n (correction J L)) ∧
    S*(M6MiddlePrefix.profile m K [J,L]+14/(2:ℚ)^K+(16/3)/(2:ℚ)^(3*J-2)-
      ideal J P n (correction J L))≤ M6MiddleScalar.error J+22000
  rw [hLow,hUp]
  constructor
  · exact hAggregate.1
  · exact hAggregate.2


end M6MiddleUniform

open Finset


namespace M6Pascal


end M6Pascal


namespace M6Pascal

end M6Pascal


namespace M6EvenMiddle

open Finset M6Pascal


end M6EvenMiddle


namespace M6EvenMiddle

open Finset M6Pascal


end M6EvenMiddle


namespace M6EvenMiddle

open Finset M6Pascal


end M6EvenMiddle


namespace M6EvenMiddle

open Finset M6Pascal


end M6EvenMiddle


namespace M6EvenMiddle

end M6EvenMiddle


namespace M6MiddleFixedAtoms

open M6EvenMiddle


end M6MiddleFixedAtoms

namespace M6MiddleCap

open Finset M6Pascal M6EvenMiddle M6MiddleFixedAtoms

end M6MiddleCap

namespace M6EvenMiddleCut

open Finset M6Pascal M6EvenMiddle M6MiddleFixedAtoms M6MiddleCap


end M6EvenMiddleCut


namespace M6EvenMiddleCut

end M6EvenMiddleCut


namespace M6MiddleCoarse

open M6EvenMiddle M6MiddleCap M6MiddleFixedAtoms


end M6MiddleCoarse


namespace M6MiddleWindow

open Finset M6Pascal M6EvenMiddle M6MiddleCap


end M6MiddleWindow



namespace M6MiddleEndpoint

open Finset M6Pascal M6EvenMiddle M6MiddleCap M6MiddleFixedAtoms
  M6MiddleCoarse M6MiddleWindow M6EvenMiddleCut


end M6MiddleEndpoint


open Finset


namespace M6Pascal


end M6Pascal


namespace M6Pascal

end M6Pascal


namespace M6EvenMiddle

open Finset M6Pascal


end M6EvenMiddle


namespace M6EvenMiddle

open Finset M6Pascal


end M6EvenMiddle


namespace M6EvenMiddle

open Finset M6Pascal


end M6EvenMiddle


namespace M6EvenMiddle

open Finset M6Pascal


end M6EvenMiddle


namespace M6EvenMiddle

end M6EvenMiddle


namespace M6MiddleFixedAtoms

open M6EvenMiddle


end M6MiddleFixedAtoms

namespace M6MiddleCap

open Finset M6Pascal M6EvenMiddle M6MiddleFixedAtoms

end M6MiddleCap

namespace M6EvenMiddleCut

open Finset M6Pascal M6EvenMiddle M6MiddleFixedAtoms M6MiddleCap


end M6EvenMiddleCut


namespace M6EvenMiddleCut

end M6EvenMiddleCut


namespace M6MiddleCoarse

open M6EvenMiddle M6MiddleCap M6MiddleFixedAtoms


end M6MiddleCoarse


namespace M6MiddleWindow

open Finset M6Pascal M6EvenMiddle M6MiddleCap


end M6MiddleWindow



namespace M6MiddleEndpoint

open Finset M6Pascal M6EvenMiddle M6MiddleCap M6MiddleFixedAtoms
  M6MiddleCoarse M6MiddleWindow M6EvenMiddleCut


end M6MiddleEndpoint



namespace M6BinomialBounds

end M6BinomialBounds


namespace M6MiddleNegative

open Finset M6Pascal M6EvenMiddle M6EvenMiddleCut M6MiddleCap M6MiddleFixedAtoms
  M6MiddleWindow M6MiddleCoarse M6BinomialBounds


end M6MiddleNegative


namespace M6MiddleNegative

open Finset

end M6MiddleNegative


namespace M6MiddleNegative

open Finset M6Pascal M6EvenMiddle M6EvenMiddleCut M6MiddleCap M6MiddleFixedAtoms
  M6MiddleWindow M6MiddleCoarse M6BinomialBounds


end M6MiddleNegative

namespace M6MiddleThird

end M6MiddleThird


namespace M6MiddleMoments

open Finset



end M6MiddleMoments


namespace M6MiddleScalar


end M6MiddleScalar


namespace M6MiddlePotential

open M6MiddleMoments


end M6MiddlePotential


namespace M6EvenMiddleArithmetic


end M6EvenMiddleArithmetic

namespace M6MiddleRoot

open M6MiddleScalar


end M6MiddleRoot


namespace M6MiddleBudgets


end M6MiddleBudgets



namespace M6MiddleCompression

open M6MiddleMoments M6MiddlePotential M6MiddleRoot


end M6MiddleCompression



namespace M6MiddleScaledErrors


end M6MiddleScaledErrors

namespace M6MiddleLargeBracket

open M6MiddleScalar M6MiddleRoot M6MiddlePotential M6MiddleScaledErrors


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def cutoff_power (J : ℕ) (hJ : 40≤ J) : 10*J+1≤ 2^J := by
  have h := power_dominates_fourth J hJ
  have h0 : (0:ℚ)≤ J := by positivity
  have hp : 0≤ 100*(J:ℚ)^4+2400*(J:ℚ)^3+21600*(J:ℚ)^2+86390*(J:ℚ)+129599 := by positivity
  have he : 100*(J:ℚ)^4+2400*(J:ℚ)^3+21600*(J:ℚ)^2+86390*(J:ℚ)+129599=
      100*((J:ℚ)+6)^4-(10*(J:ℚ)+1) := by ring
  rw [he] at hp
  have hh : 10*(J:ℚ)+1≤ (2:ℚ)^J := by linarith only [h,hp]
  exact_mod_cast hh


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def signs (J L : ℕ) (hJ : 40≤ J) (F G : ℕ→ℚ)
    (hBound : ∀ m : ℕ,30*(2:ℚ)^J≤ (m:ℚ)→(m:ℚ)≤ 32*(2:ℚ)^J→
      -error J≤ (2:ℚ)^J*(m:ℚ)^2*(F m-ideal J ((2:ℚ)^J) m (correction J L)) ∧
      (2:ℚ)^J*(m:ℚ)^2*(G m-ideal J ((2:ℚ)^J) m (correction J L))≤ error J+22000) :
    ∃ M : ℕ,151≤ M ∧ 3*(10*J)+17≤ M ∧ 0< F (M+1) ∧ G M< 0 := by
  let P : ℚ := (2:ℚ)^J
  let D : ℚ := correction J L
  have hJQ : (40:ℚ)≤ J := by exact_mod_cast hJ
  have hP : 0< P := by dsimp only [P];positivity
  have hBig : (1000000000:ℚ)≤ P := power_large J hJ
  have hMillion : (1000000:ℚ)≤ P := by linarith only [hBig]
  have hExp : 100*((J:ℚ)+6)^4≤ P := power_dominates_fourth J hJ
  have hD := correction_bounds J L
  change 0≤ D ∧ D≤ 60 at hD
  have hc : 61≤ center J := by
    have hh := center_polynomial (J:ℚ) hJQ
    linarith only [hh]
  have hcP : center J+1≤ P := by
    have hh := center_upper_polynomial (J:ℚ) hJQ
    linarith only [hh,hExp]
  have hx : (152:ℚ)≤ 30*P+center J-D := by
    linarith only [hBig,hc,hD.2]
  obtain ⟨M,hM,hLo,hGap,hUp,hUp1⟩ :=
    integer_bracket J (L+1-2*J) hx
  change 30*P+center J-D-1≤ (M:ℚ) at hLo
  change (M:ℚ)≤ 30*P+center J-D-1/32 at hGap
  change 30*P+center J-D≤ ((M+1:ℕ):ℚ) at hUp
  change ((M+1:ℕ):ℚ)≤ 30*P+center J-D+1 at hUp1
  have hPoints0 := point_bounds P (center J) D (M:ℚ) hP.le hc hcP hD.1 hD.2 hLo
    (by linarith only [hGap])
  have hPoints1 := point_bounds P (center J) D ((M+1:ℕ):ℚ) hP.le hc hcP hD.1 hD.2
    (by linarith only [hUp]) hUp1
  have hGuard : 10000*((10*J:ℕ)+7:ℚ)^2≤ (M:ℚ) := by
    have hh := testpoint_guard (J:ℚ) P M hJQ hExp hPoints0.1
    convert hh using 1 <;> push_cast <;> ring
  have hGuardNat := (guard_data (10*J) M hGuard).2.2
  refine ⟨M,hM,hGuardNat,?_,?_⟩
  · let n : ℚ := ((M+1:ℕ):ℚ)
    let y := n-(30*P+center J-D)
    have hn : 0< n := by dsimp only [n];positivity
    have hy : 0≤ y := by dsimp only [y,n];linarith only [hUp]
    have heq : n=30*P+center J-D+y := by dsimp only [y];ring
    have hScalar := positive_at_shift (J:ℚ) P n D y hJQ hMillion hPoints1.1 hD.1 hy heq
    have hEnvelope := (hBound (M+1) hPoints1.1 hPoints1.2).1
    have hScale : (P*n)*(P*n^2)*ideal J P n D=idealPoly J P n D := by
      calc
        _ = P^2*n^3*ideal J P n D := by ring
        _ = _ := ideal_scale J P n D (ne_of_gt hP) (ne_of_gt hn)
    exact positive_transfer (P*n) (P*n^2) (ideal J P n D)
      (idealPoly J P n D) (error J) (F (M+1))
      (by positivity) (by positivity) hScale hEnvelope
      (by simpa only [mul_assoc] using hScalar)
  · let n : ℚ := M
    let v := 30*P+center J-D-n
    have hn : 0< n := by dsimp only [n];exact_mod_cast (show 0< M by omega)
    have hv : 1/32≤ v := by dsimp only [v,n];linarith only [hGap]
    have heq : n=30*P+center J-D-v := by dsimp only [v];ring
    have hScalar := negative_at_shift (J:ℚ) P n D v hJQ hMillion hExp
      hPoints0.1 hPoints0.2 hD.1 hD.2 hv heq
    have hEnvelope := (hBound M hPoints0.1 hPoints0.2).2
    have hScale : (P*n)*(P*n^2)*ideal J P n D=idealPoly J P n D := by
      calc
        _ = P^2*n^3*ideal J P n D := by ring
        _ = _ := ideal_scale J P n D (ne_of_gt hP) (ne_of_gt hn)
    exact negative_transfer (P*n) (P*n^2) (ideal J P n D)
      (idealPoly J P n D) (error J+22000) (G M)
      (by positivity) (by positivity) hScale hEnvelope
      (by simpa only [mul_assoc] using hScalar)


end M6MiddleLargeBracket


namespace M6MiddleUniform
open Finset M6Pascal M6MiddleExtras M6MiddleCells M6MiddlePrefix

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def large_unequal (m J L : ℕ) (hm : 151≤ m) (hJ : 40≤ J)
    (a b e : ℤ) (hb : 0< b) (ha : 2*b< a) (hbc : 2*(a-2*b)< b)
    (he0 : 0≤ e) (heb : e< b) (hlevel1 : tailLevel a b e 1=J)
    (hlevel2 : tailLevel a b e 2=L) :
    upper (2*m) a b (cutD m a b e)≠ lower (2*m) a b (cutD m a b e) := by
  intro heq
  have hc : 0< a-2*b := by omega
  have hsecond : 2*tailLevel a b e 1≤ tailLevel a b e 2+1 := by
    simpa only [tailLevel,Nat.cast_one,Nat.cast_ofNat,one_mul] using
      M6EvenLevels.second_level_lower b (a-2*b) e hc he0 heb
  rw [hlevel1,hlevel2] at hsecond
  have hL : 2*J-1≤ L := by omega
  obtain ⟨M,hM,hGuard,hPos,hNeg⟩ := M6MiddleLargeBracket.signs J L hJ
    (fun n => lowerValue n J L) (fun n => upperValue n J L)
    (fun n hn30 hn32 => scaled_bounds n J L hJ hL hn30 hn32)
  have hsize := balance_size m hm a b e hb ha he0 heb (by omega) heq
  rw [hlevel1] at hsize
  have hKm := M6MiddleRoot.actual_size m J hsize (M6MiddleLargeBracket.cutoff_power J hJ)
  have hmatch : Matches b (a-2*b) e [J,L] := by
    rintro ⟨i,hi⟩
    change i< 2 at hi
    interval_cases i
    · exact hlevel1
    · exact hlevel2
  have hT : 3*J-2≤ tailLevel a b e 3 := by
    have ht := M6EvenLevels.all_level_lower b (a-2*b) e hc he0 heb 3 (by norm_num)
    have h1 : M6EvenLevels.level (a-2*b) (b-e)=J := by
      simpa only [tailLevel,Nat.cast_one,one_mul] using hlevel1
    rw [h1] at ht
    change 3*(J-1)+1≤ tailLevel a b e 3 at ht
    omega
  have hPos' : 5*((10*J:ℕ):ℚ)^2/(2:ℚ)^(10*J)< profile (M+1) (10*J) [J,L] := by
    change 0< profile (M+1) (10*J) [J,L]-5*((10*J:ℕ):ℚ)^2/(2:ℚ)^(10*J) at hPos
    linarith only [hPos]
  have hNeg' : profile M (10*J) [J,L]+(10+2*([J,L].length:ℚ))/(2:ℚ)^(10*J)+
      (16/3)/(2:ℚ)^(3*J-2)< 0 := by
    norm_num only [List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
    exact hNeg
  exact (bracket_excludes m M (10*J) (3*J-2) [J,L] hm hM (by omega)
    (by simp only [List.length_cons,List.length_nil];omega)
    hKm (by simp only [List.length_cons,List.length_nil];omega)
    a b e hb ha hbc.le he0 heb hmatch hT hPos' hNeg') heq

end M6MiddleUniform

namespace M6EvenMiddleSolution
open M6Pascal M6MiddleExtras

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def even_unequal (m : ℕ) (hm : 151≤ m) (a b d : ℤ)
    (hb : 0< b) (ha0 : 5*b< 3*a) (ha1 : 2*a< 5*b) :
    upper (2*m) a b d≠ lower (2*m) a b d := by
  by_cases hs : a≤ 2*b
  · exact M6MiddleEndpoint.half_band m hm a b d hb ha0 hs
  intro heq
  have ha : 2*b< a := by omega
  have hpiv := M6MiddleNegative.balanced_pivot m hm a b d hb ha ha1 heq
  let e := d-2*(m:ℤ)*a-b*((m:ℤ)-3)
  have he0 : 0≤ e := by dsimp only [e];linarith only [hpiv.1]
  have heb : e< b := by dsimp only [e];linarith only [hpiv.2]
  have hd : cutD m a b e=d := by dsimp only [cutD,e];ring
  have hcut : upper (2*m) a b (cutD m a b e)=lower (2*m) a b (cutD m a b e) := by
    rw [hd]
    exact heq
  have hbc : 2*(a-2*b)< b := by linarith only [ha1]
  by_cases hJ : tailLevel a b e 1≤ 39
  · exact (M6MiddleFinite.below40_unequal m hm a b e hb ha hbc he0 heb hJ) hcut
  · exact (M6MiddleUniform.large_unequal m (tailLevel a b e 1) (tailLevel a b e 2)
      hm (by omega) a b e hb ha hbc he0 heb rfl rfl) hcut

end M6EvenMiddleSolution

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_mse_4815847_R1_H2_R2_H1_R1.H2 := by
  intro N hN hEven a b d _ha hb _haBound _hbBound _dBound _different _hba _quad _z hslope
  let m := N/2
  have hNm : N=2*m := by dsimp only [m];omega
  have hm : 151≤ m := by dsimp only [m];omega
  change M6Pascal.upper N a b d≠ M6Pascal.lower N a b d
  rw [hNm]
  exact M6EvenMiddleSolution.even_unequal m hm a b d hb hslope.1 hslope.2
