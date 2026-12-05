import OMAReductions.R_mse_4815847_R1_H2_R2_H1_R1


open Finset

namespace M6Pascal

noncomputable def binomPrefix (n t : ℕ) : ℕ := ∑ k ∈ range t, n.choose k

noncomputable def row (n : ℕ) : ℕ := ∑ k ∈ Ioo 0 n, n.choose k

noncomputable def triangle (n : ℕ) : ℕ := ∑ r ∈ range (n+1), row r

abbrev binomPrefix_pascal (n t : ℕ) :
    binomPrefix (n+1) (t+1) = binomPrefix n (t+1) + binomPrefix n t := by
  simp only [binomPrefix, sum_range_succ', Nat.choose_succ_succ, Nat.choose_zero_right,
    sum_add_distrib, Nat.succ_eq_add_one]
  omega

abbrev row_total (n : ℕ) (hn : 1 ≤ n) : row n + 2 = 2^n := by
  have h0 : (0 : ℕ) ∉ insert n (Ioo 0 n) := by simp only [Finset.mem_insert,Finset.mem_Ioo]; omega
  have hn' : n ∉ Ioo 0 n := by simp only [Finset.mem_Ioo]; omega
  have hs : range (n+1) = insert 0 (insert n (Ioo 0 n)) := by
    ext k
    simp only [mem_range, mem_insert, mem_Ioo]
    omega
  rw [← Nat.sum_range_choose n, hs, sum_insert h0, sum_insert hn']
  simp only [Nat.choose_zero_right, Nat.choose_self]
  dsimp [row]
  omega

abbrev triangle_total (n : ℕ) : triangle n + 2*n + 2 = 2^(n+1) := by
  induction n with
  | zero => norm_num only [triangle, row, Finset.sum_range_succ, Finset.sum_range_zero, Finset.Ioo_self, Finset.sum_empty, zero_add, add_zero, mul_zero, zero_mul, pow_zero]
  | succ n ih =>
    have hr := row_total (n+1) (by omega)
    have hs : triangle (n+1) = triangle n + row (n+1) := by
      simp only [triangle, sum_range_succ]
    rw [hs]
    calc
      _ = 2^(n+1)+2^(n+1) := by omega
      _ = _ := by rw [pow_succ]; omega

noncomputable def positions (N : ℕ) : Finset (ℕ × ℕ) :=
  ((range (N+1)) ×ˢ (range (N+1))).filter (fun p => 1 ≤ p.2 ∧ p.2+1 ≤ p.1)

abbrev sum_positions {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℕ × ℕ → A) :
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

abbrev total_positions (N : ℕ) :
    (∑ p ∈ positions N, p.1.choose p.2) + 2*N+2 = 2^(N+1) := by
  rw [sum_positions]
  exact triangle_total N

abbrev cut_rows (N : ℕ) (a b d : ℤ) :
    ∑ p ∈ (positions N).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2 =
    ∑ r ∈ range (N+1), ∑ k ∈ (Ioo 0 r).filter (fun k : ℕ => a*(r:ℤ)+b*(k:ℤ) ≤ d), r.choose k := by
  rw [sum_filter, sum_positions]
  simp only [sum_filter]



noncomputable def lower (N : ℕ) (a b d : ℤ) : ℕ :=
  ∑ p ∈ (positions N).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2

noncomputable def upper (N : ℕ) (a b d : ℤ) : ℕ :=
  ∑ p ∈ (positions N).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2

abbrev lower_upper (N : ℕ) (a b d : ℤ) :
    lower N a b d + upper N a b d = ∑ p ∈ positions N, p.1.choose p.2 := by
  simp only [lower, upper, sum_filter]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  by_cases h : a*(p.1:ℤ)+b*p.2 ≤ d
  · simp only [if_pos h, if_neg (not_lt.mpr h), add_zero]
  · simp only [if_neg h, if_pos (lt_of_not_ge h), zero_add]

abbrev balance_power (N : ℕ) (a b d : ℤ) :
    upper N a b d = lower N a b d ↔ lower N a b d + N+1 = 2^N := by
  have hs := lower_upper N a b d
  have ht := total_positions N
  have hp : 2^(N+1) = 2*2^N := by rw [pow_succ]; omega
  rw [hp] at ht
  omega




noncomputable def height (a b d : ℤ) (r : ℕ) : ℕ :=
  min (r-1) ((d-a*r)/b).toNat

abbrev height_le (a b d : ℤ) (r : ℕ) : height a b d r ≤ r-1 :=
  Nat.min_le_left _ _

abbrev height_score (r k : ℕ) (hk0 : 0 < k) (hkr : k < r)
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

noncomputable def rowHead (r t : ℕ) : ℕ := ∑ k ∈ Icc 1 t, r.choose k

abbrev rowHead_prefix (r t : ℕ) : rowHead r t + 1 = binomPrefix r (t+1) := by
  have h0 : (0:ℕ) ∉ Icc 1 t := by simp only [Finset.mem_Icc]; omega
  have hs : range (t+1) = insert 0 (Icc 1 t) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [binomPrefix, hs, sum_insert h0]
  simp only [Nat.choose_zero_right]
  dsimp [rowHead]
  omega

abbrev rowHead_zero (r : ℕ) : rowHead r 0 = 0 := by
  unfold rowHead
  rw [Finset.Icc_eq_empty_of_lt (by omega : (0:ℕ) < 1), sum_empty]

abbrev cut_row_height (r : ℕ) (a b d : ℤ) (hb : 0 < b) :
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

abbrev lower_height (N : ℕ) (a b d : ℤ) (hb : 0 < b) :
    lower N a b d = ∑ r ∈ range (N+1), rowHead r (height a b d r) := by
  rw [lower, cut_rows]
  exact sum_congr rfl (fun r _ => cut_row_height r a b d hb)

abbrev rowHead_le_row (r t : ℕ) (ht : t ≤ r-1) : rowHead r t ≤ row r := by
  unfold rowHead row
  apply sum_le_sum_of_subset
  intro k hk
  obtain ⟨hk0,hkt⟩ := mem_Icc.mp hk
  exact mem_Ioo.mpr ⟨hk0,by omega⟩

abbrev rowHead_one (n : ℕ) : rowHead n 1 = n := by
  simp only [rowHead, Finset.Icc_self, sum_singleton, Nat.choose_one_right]

abbrev rowHead_succ (n t : ℕ) :
    rowHead n (t+1) = rowHead n t + n.choose (t+1) := by
  have hp : binomPrefix n (t+1+1) = binomPrefix n (t+1) + n.choose (t+1) := by
    exact sum_range_succ (fun k => n.choose k) (t+1)
  simp only [← rowHead_prefix] at hp
  omega

abbrev rowHead_full (n : ℕ) : rowHead n (n-1) = row n := by
  unfold rowHead row
  have hs : Icc 1 (n-1) = Ioo 0 n := by
    ext k
    simp only [mem_Icc, mem_Ioo]
    omega
  rw [hs]

abbrev rowHead_complement (n k h : ℕ) (hs : n = k+h+1) :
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

noncomputable def rowExcess (r k : ℕ) : ℚ := 2*(binomPrefix r (k+1):ℚ)-(2:ℚ)^r

abbrev rowExcess_step (r k : ℕ) (hk : 1 ≤ k) :
    rowExcess r k = rowExcess (r+1) (k-1)/2+
      2*(r.choose k:ℚ)+(r.choose (k-1):ℚ) := by
  have hp := binomPrefix_pascal r (k-1)
  rw [show k-1+1 = k by omega] at hp
  have h1 : binomPrefix r (k+1) = binomPrefix r k+r.choose k :=
    sum_range_succ (fun i => r.choose i) k
  have h2 : binomPrefix r k = binomPrefix r (k-1)+r.choose (k-1) := by
    simpa only [binomPrefix,show k-1+1 = k by omega] using
      (sum_range_succ (fun i => r.choose i) (k-1))
  have hp' := congrArg (fun v : ℕ => (v:ℚ)) hp
  have h1' := congrArg (fun v : ℕ => (v:ℚ)) h1
  have h2' := congrArg (fun v : ℕ => (v:ℚ)) h2
  push_cast at hp' h1' h2'
  unfold rowExcess
  rw [show k-1+1 = k by omega,pow_succ]
  linarith

abbrev linear_recurrence_sum (N : ℕ) (h f : ℕ → ℚ)
    (hr : ∀ j, j < N → h (j+1) = h j/2+f j) :
    (∑ j ∈ range (N+1), h j) =
      2*h 0-h N+2*∑ j ∈ range N, f j := by
  induction N with
  | zero =>
    change (∑ j ∈ range 1, h j) = _
    rw [Finset.sum_range_one, Finset.sum_range_zero]
    ring
  | succ N ih =>
    have ht := ih (fun j hj => hr j (by omega))
    have hx := hr N (by omega)
    rw [sum_range_succ,ht,sum_range_succ]
    linarith

noncomputable def evenRowExcess (m j : ℕ) : ℚ := rowExcess (2*m-j) (m+j-2)

abbrev evenRowExcess_step (m j : ℕ) (hm : 3 ≤ m) (hj : j < 2*m) :
    evenRowExcess m (j+1) = evenRowExcess m j/2+
      2*((2*m-(j+1)).choose (m+(j+1)-2):ℚ)+
        ((2*m-(j+1)).choose (m+(j+1)-3):ℚ) := by
  have hp := rowExcess_step (2*m-(j+1)) (m+(j+1)-2) (by omega)
  have hrow : 2*m-(j+1)+1 = 2*m-j := by omega
  have hcol : m+(j+1)-2-1 = m+j-2 := by omega
  have hcol' : m+(j+1)-2-1 = m+(j+1)-3 := by omega
  change rowExcess (2*m-(j+1)) (m+(j+1)-2) = _
  simpa only [hrow,hcol,hcol',evenRowExcess,show m+(j+1)-3 = m+j-2 by omega] using hp



abbrev evenRowExcess_zero (m : ℕ) (hm : 2 ≤ m) :
    evenRowExcess m 0 =
      -((2*m).choose m:ℚ)-2*((2*m).choose (m-1):ℚ) := by
  have hc := rowHead_complement (2*m) (m-2) (m+1) (by omega)
  have h1 := rowHead_succ (2*m) (m-2)
  have h2 := rowHead_succ (2*m) (m-1)
  have h3 := rowHead_succ (2*m) m
  rw [show m-2+1 = m-1 by omega] at h1
  rw [show m-1+1 = m by omega] at h2
  have hs : (2*m).choose (m+1) = (2*m).choose (m-1) :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [hs] at h3
  have hn :
      2*rowHead (2*m) (m-2)+2*(2*m).choose (m-1)+(2*m).choose m+2 =
        2^(2*m) := by omega
  have hq := congrArg (fun v : ℕ => (v:ℚ)) hn
  push_cast at hq
  unfold evenRowExcess rowExcess
  simp only [Nat.sub_zero,Nat.add_zero]
  rw [← rowHead_prefix]
  push_cast
  linarith

abbrev previous_middle (m : ℕ) (hm : 1 ≤ m) :
    ((2*m).choose (m-1):ℚ)*((m:ℚ)+1) =
      ((2*m).choose m:ℚ)*(m:ℚ) := by
  have h := Nat.choose_succ_right_eq (2*m) (m-1)
  rw [show m-1+1 = m by omega,show 2*m-(m-1) = m+1 by omega] at h
  have hq := congrArg (fun v : ℕ => (v:ℚ)) h
  push_cast at hq
  linarith

abbrev evenRowExcess_zero_ratio (m : ℕ) (hm : 2 ≤ m) :
    evenRowExcess m 0/((2*m).choose m:ℚ) = -3+2/((m:ℚ)+1) := by
  have hh := evenRowExcess_zero m hm
  have hp := previous_middle m (by omega)
  have hC : (0:ℚ) < (2*m).choose m := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ 2*m)
  have hd : (m:ℚ)+1 ≠ 0 := by positivity
  have he :
      evenRowExcess m 0*((m:ℚ)+1) =
        ((2*m).choose m:ℚ)*(-3*(m:ℚ)-1) := by
    linear_combination ((m:ℚ)+1)*hh-2*hp
  have m6_nonzero_0_0 := (ne_of_gt hC)
  have m6_nonzero_0_1 := (hd)
  field_simp (disch := first | assumption | positivity | norm_num only)
  linear_combination he

abbrev baseline_height (m j : ℕ) (hm : 3 ≤ m) (hj : 2*j ≤ m) :
    height 1 1 (3*(m:ℤ)-2) (2*m-j) = m+j-2 := by
  unfold height
  simp only [one_mul,Int.ediv_one]
  omega


end M6Pascal

open Finset

namespace M6BinomialBounds

noncomputable def M (r : ℕ) : ℚ := r.choose (r/2)

abbrev M_nonneg (r : ℕ) : 0 ≤ M r := by unfold M; positivity

abbrev M_pos (r : ℕ) : 0 < M r := by
  unfold M
  exact_mod_cast Nat.choose_pos (Nat.div_le_self r 2)

abbrev coefficient_le (r k : ℕ) : (r.choose k:ℚ) ≤ M r := by
  unfold M
  exact_mod_cast Nat.choose_le_middle k r

abbrev central_growth (r : ℕ) :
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

abbrev central_power (r j : ℕ) :
    (2:ℚ)^j*((r:ℚ)+1)*M r ≤ ((r+j:ℕ)+1)*M (r+j) := by
  induction j with
  | zero => simp only [add_zero,one_mul,pow_zero]; exact le_rfl
  | succ j ih =>
    have hs := central_growth (r+j)
    have hh := mul_le_mul_of_nonneg_left ih (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] : (0:ℚ) ≤ 2)
    calc
      _ = 2*((2:ℚ)^j*((r:ℚ)+1)*M r) := by rw [pow_succ]; ring
      _ ≤ 2*(((r+j:ℕ)+1)*M (r+j)) := hh
      _ ≤ ((r+j:ℕ)+2)*M (r+j+1) := by
        convert hs using 1 <;> push_cast <;> ring
      _ = _ := by
        rw [show r+j+1 = r+(j+1) by omega]
        push_cast
        ring

abbrev central_mean (r : ℕ) : (2:ℚ)^r ≤ ((r:ℚ)+1)*M r := by
  have hs : (∑ k ∈ range (r+1), (r.choose k:ℚ)) ≤
      ∑ k ∈ range (r+1), M r :=
    sum_le_sum (fun k hk => coefficient_le r k)
  have ht := congrArg (fun n : ℕ => (n:ℚ)) (Nat.sum_range_choose r)
  push_cast at ht
  rw [ht] at hs
  simpa only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,Finset.sum_range_zero,Finset.sum_empty,Finset.sum_const_zero,Finset.mem_insert,Finset.mem_Icc,Finset.mem_Ioo,Finset.mem_range,Finset.mem_product,Finset.mem_filter,Finset.mem_erase,Finset.sum_const,Finset.card_range,Nat.card_Icc,nsmul_eq_mul,Nat.add_sub_cancel] using hs


end M6BinomialBounds

namespace M6Pascal

abbrev rowHead_mono (r s t : ℕ) (hst : s ≤ t) : rowHead r s ≤ rowHead r t := by
  unfold rowHead
  apply sum_le_sum_of_subset
  intro k hk
  simp only [mem_Icc] at *
  omega

abbrev rowHead_add_bound (r s u : ℕ) :
    rowHead r (s+u) ≤ rowHead r s+u*r.choose (r/2) := by
  induction u with
  | zero => simp only [add_zero,zero_mul]; exact le_rfl
  | succ u ih =>
    have hb := Nat.choose_le_middle (s+u+1) r
    rw [show s+(u+1) = s+u+1 by omega,rowHead_succ]
    nlinarith only [ih,hb]

abbrev rowHead_diff_bound (r s t : ℕ) :
    rowHead r t ≤ rowHead r s+(t-s)*r.choose (r/2) := by
  by_cases h : s ≤ t
  · have hs := rowHead_add_bound r s (t-s)
    rwa [show s+(t-s) = t by omega] at hs
  · have ht : t ≤ s := by omega
    have hh := rowHead_mono r t s ht
    simpa only [Nat.sub_eq_zero_of_le ht,zero_mul,add_zero] using hh

noncomputable def rowGap (r t : ℕ) : ℚ := 2*(rowHead r t:ℚ)-(row r:ℚ)

abbrev rowGap_complement (r t : ℕ) (hr : 1 ≤ r) (ht : t ≤ r-1) :
    rowGap r t = (rowHead r t:ℚ)-(rowHead r (r-t-1):ℚ) := by
  have hc := rowHead_complement r t (r-t-1) (by omega)
  have hh := row_total r hr
  have he : row r = rowHead r t+rowHead r (r-t-1) := by omega
  unfold rowGap
  rw [he]
  push_cast
  ring

abbrev rowGap_le_width (r t : ℕ) (hr : 1 ≤ r) (ht : t ≤ r-1) (w : ℚ)
    (hw : 0 ≤ w) (hwidth : 2*(t:ℚ)-r+1 ≤ w) :
    rowGap r t ≤ w*M6BinomialBounds.M r := by
  let h := r-t-1
  rw [rowGap_complement r t hr ht]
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

abbrev rowGap_abs (r t : ℕ) (ht : t ≤ r-1) : |rowGap r t| ≤ (row r:ℚ) := by
  have hb := rowHead_le_row r t ht
  have hb' : (rowHead r t:ℚ) ≤ row r := by exact_mod_cast hb
  have hh : (0:ℚ) ≤ rowHead r t := by positivity
  unfold rowGap
  exact abs_le.mpr ⟨by linarith,by linarith⟩

abbrev rowGap_eq_rowExcess (r t : ℕ) (hr : 1 ≤ r) :
    rowGap r t = rowExcess r t := by
  have hh := congrArg (fun v : ℕ => (v:ℚ)) (row_total r hr)
  push_cast at hh
  unfold rowGap rowExcess
  rw [← rowHead_prefix]
  push_cast
  linarith

abbrev earlier_triangle_bound (m K : ℕ) (hK : K+1 ≤ 2*m) :
    (2:ℚ)^K*(triangle (2*m-K-1):ℚ) ≤
      (2*(m:ℚ)+1)*M6BinomialBounds.M (2*m) := by
  have ht := triangle_total (2*m-K-1)
  rw [show 2*m-K-1+1 = 2*m-K by omega] at ht
  have hn : triangle (2*m-K-1) ≤ 2^(2*m-K) := by omega
  have hq : (triangle (2*m-K-1):ℚ) ≤ (2:ℚ)^(2*m-K) := by exact_mod_cast hn
  have hh := mul_le_mul_of_nonneg_left hq (show (0:ℚ) ≤ 2^K by positivity)
  rw [← pow_add,show K+(2*m-K) = 2*m by omega] at hh
  have hc := M6BinomialBounds.central_mean (2*m)
  push_cast at hc
  exact hh.trans hc

end M6Pascal


namespace M6BinomialBounds

abbrev central_global (N j : ℕ) (hj : j ≤ N) :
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

abbrev central_small (m j : ℕ) (hm : 151 ≤ m) (hj : j ≤ 15) :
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

namespace M6Pascal

abbrev endpoint_height_zero (m : ℕ) (hm : 3 ≤ m) :
    height 4 3 (11*(m:ℤ)-7) (2*m) = m-3 := by
  unfold height
  omega

abbrev endpoint_height_one (m : ℕ) (hm : 3 ≤ m) :
    height 4 3 (11*(m:ℤ)-7) (2*m-1) = m-1 := by
  unfold height
  omega

abbrev endpoint_row_upper (m j : ℕ) (hm : 151 ≤ m) (hj : 2 ≤ j) (hN : j ≤ 2*m) :
    rowGap (2*m-j) (height 4 3 (11*(m:ℤ)-7) (2*m-j)) ≤
      ((11*(j:ℚ)-11)/3)*M6BinomialBounds.M (2*m-j) := by
  let r := 2*m-j
  let t := height 4 3 (11*(m:ℤ)-7) r
  have ht : t ≤ r-1 := height_le _ _ _ _
  have hw : 0 ≤ (11*(j:ℚ)-11)/3 := by
    have hj' : (2:ℚ) ≤ j := by exact_mod_cast hj
    linarith
  change rowGap r t ≤ _
  by_cases hr0 : r = 0
  · have ht0 : t = 0 := by omega
    have hz : rowGap r t = 0 := by
      rw [hr0,ht0]
      norm_num only [Finset.Ioo_self, Finset.Icc_eq_empty_of_lt (by omega : (0:ℕ) < 1), Finset.sum_empty,ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,rowGap,rowHead,row]
    rw [hz]
    exact mul_nonneg hw (M6BinomialBounds.M_nonneg r)
  · have hr : 1 ≤ r := by omega
    apply rowGap_le_width r t hr ht _ hw
    by_cases ht0 : t = 0
    · rw [ht0]
      have hr' : (1:ℚ) ≤ r := by exact_mod_cast hr
      linarith
    · have htpos : 0 < t := by omega
      have htr : t < r := by omega
      have hs := (height_score r t htpos htr 4 3 (11*(m:ℤ)-7) (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat])).mpr (le_refl t)
      have heN : r+j = 2*m := by dsimp [r]; omega
      have he : (r:ℤ)+j = 2*m := by exact_mod_cast heN
      have hh : 3*(2*(t:ℤ)-r+1) ≤ 11*j-11 := by nlinarith only [hs,he]
      have hh' : 3*(2*(t:ℚ)-r+1) ≤ 11*j-11 := by exact_mod_cast hh
      linarith

end M6Pascal

namespace M6Geom

abbrev finite_sum (f g : ℕ → ℚ) (h : ∀ j, f j = g j-g (j+1)/2) (L N : ℕ) :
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

abbrev finite_upper (f g : ℕ → ℚ) (h : ∀ j, f j = g j-g (j+1)/2) (L N : ℕ)
    (hg : 0 ≤ g (L+N)) :
    (∑ j ∈ range N, f (L+j)/(2:ℚ)^(L+j)) ≤ g L/2^L := by
  rw [finite_sum f g h]
  have hp : 0 ≤ g (L+N)/(2:ℚ)^(L+N) := div_nonneg hg (by positivity)
  linarith



end M6Geom


namespace M6Pascal
open M6BinomialBounds

abbrev central_even (m : ℕ) : M (2*m) = ((2*m).choose m:ℚ) := by
  simp only [M,show 2*m/2 = m by omega]

abbrev adjacent_three_quarters (m : ℕ) (hm : 14 ≤ m) :
    (3/4:ℚ)*M (2*m) ≤ ((2*m).choose (m-1):ℚ) ∧
    (3/4:ℚ)*M (2*m) ≤ ((2*m).choose (m-2):ℚ) := by
  rw [central_even]
  have hC : (0:ℚ) ≤ (2*m).choose m := by positivity
  have hmQ : (14:ℚ) ≤ m := by exact_mod_cast hm
  have h1 := previous_middle m (by omega)
  have h2N := Nat.choose_succ_right_eq (2*m) (m-2)
  rw [show m-2+1 = m-1 by omega,
    show 2*m-(m-2) = m+2 by omega] at h2N
  have h2 := congrArg (fun v : ℕ => (v:ℚ)) h2N
  push_cast [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 1 ≤ m)] at h2
  have hp :
      ((2*m).choose (m-2):ℚ)*((m:ℚ)+1)*((m:ℚ)+2) =
        ((2*m).choose m:ℚ)*(m:ℚ)*((m:ℚ)-1) := by
    linear_combination -((m:ℚ)+1)*h2+((m:ℚ)-1)*h1
  constructor
  · apply (mul_le_mul_iff_of_pos_right (show 0 < (m:ℚ)+1 by positivity)).mp
    have hh := mul_nonneg hC (show 0 ≤ (m:ℚ)-3 by linarith)
    nlinarith only [h1,hh]
  · apply (mul_le_mul_iff_of_pos_right (show 0 < ((m:ℚ)+1)*((m:ℚ)+2) by positivity)).mp
    have hn : 3*((m:ℚ)+1)*((m:ℚ)+2) ≤ 4*(m:ℚ)*((m:ℚ)-1) := by
      nlinarith only [mul_nonneg (show 0 ≤ (m:ℚ)-14 by linarith)
        (show 0 ≤ (m:ℚ)+1 by positivity)]
    have hh := mul_le_mul_of_nonneg_left hn hC
    nlinarith only [hp,hh]

abbrev endpoint_row_zero (m : ℕ) (hm : 151 ≤ m) :
    rowGap (2*m) (height 4 3 (11*(m:ℤ)-7) (2*m)) ≤ -4*M (2*m) := by
  rw [endpoint_height_zero m (by omega)]
  have h0 := evenRowExcess_zero m (by omega)
  have hr := rowGap_eq_rowExcess (2*m) (m-2) (by omega)
  have hsN := rowHead_succ (2*m) (m-3)
  rw [show m-3+1 = m-2 by omega] at hsN
  have hs := congrArg (fun v : ℕ => (v:ℚ)) hsN
  push_cast at hs
  have hb := adjacent_three_quarters m (by omega)
  rw [central_even] at hb ⊢
  change rowGap (2*m) (m-2) = evenRowExcess m 0 at hr
  unfold rowGap at hr ⊢
  linarith only [h0,hr,hs,hb.1,hb.2]

abbrev endpoint_row_one (m : ℕ) (hm : 3 ≤ m) :
    rowGap (2*m-1) (height 4 3 (11*(m:ℤ)-7) (2*m-1)) = 0 := by
  rw [endpoint_height_one m hm]
  have hcN := rowHead_complement (2*m-1) (m-1) (m-1) (by omega)
  have hrN := row_total (2*m-1) (by omega)
  have hc := congrArg (fun v : ℕ => (v:ℚ)) hcN
  have hr := congrArg (fun v : ℕ => (v:ℚ)) hrN
  push_cast at hc hr
  unfold rowGap
  linarith only [hc,hr]

abbrev endpoint_small_scaled (m j : ℕ) (hm : 151 ≤ m)
    (hj : 2 ≤ j) (hj' : j ≤ 15) :
    rowGap (2*m-j) (height 4 3 (11*(m:ℤ)-7) (2*m-j)) ≤
      (17/16)*(11/3)*(((j:ℚ)-1)/(2:ℚ)^j)*M (2*m) := by
  have hu := endpoint_row_upper m j hm hj (by omega)
  have hc := central_small m j hm hj'
  have hw : 0 ≤ (11*(j:ℚ)-11)/3 := by
    have hh : (2:ℚ) ≤ j := by exact_mod_cast hj
    linarith
  have hp : (0:ℚ) < 2^j := by positivity
  have hgoal :
      (17/16)*(11/3)*(((j:ℚ)-1)/(2:ℚ)^j)*M (2*m) =
        (((11*(j:ℚ)-11)/3)*((17/16)*M (2*m)))/(2:ℚ)^j := by ring
  rw [hgoal]
  exact (le_div_iff₀ hp).mpr (by
    calc
      _ ≤ ((11*(j:ℚ)-11)/3)*M (2*m-j)*(2:ℚ)^j :=
        mul_le_mul_of_nonneg_right hu hp.le
      _ = ((11*(j:ℚ)-11)/3)*((2:ℚ)^j*M (2*m-j)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc hw)

abbrev endpoint_late_scaled (m j : ℕ) (hm : 151 ≤ m)
    (hj : 2 ≤ j) (hN : j ≤ 2*m) :
    rowGap (2*m-j) (height 4 3 (11*(m:ℤ)-7) (2*m-j)) ≤
      (11/3)*(((j:ℚ)^2-1)/(2:ℚ)^j)*M (2*m) := by
  have hu := endpoint_row_upper m j hm hj hN
  have hc := central_global (2*m) j hN
  have hw : 0 ≤ (11*(j:ℚ)-11)/3 := by
    have hh : (2:ℚ) ≤ j := by exact_mod_cast hj
    linarith
  have hp : (0:ℚ) < 2^j := by positivity
  have hgoal :
      (11/3)*(((j:ℚ)^2-1)/(2:ℚ)^j)*M (2*m) =
        (((11*(j:ℚ)-11)/3)*(((j:ℚ)+1)*M (2*m)))/(2:ℚ)^j := by ring
  rw [hgoal]
  exact (le_div_iff₀ hp).mpr (by
    calc
      _ ≤ ((11*(j:ℚ)-11)/3)*M (2*m-j)*(2:ℚ)^j :=
        mul_le_mul_of_nonneg_right hu hp.le
      _ = ((11*(j:ℚ)-11)/3)*((2:ℚ)^j*M (2*m-j)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc hw)

abbrev linear_geometric_bound (L N : ℕ) :
    (∑ i ∈ range N, (((L+i:ℕ):ℚ)-1)/(2:ℚ)^(L+i)) ≤
      2*(L:ℚ)/(2:ℚ)^L := by
  apply M6Geom.finite_upper (fun j => (j:ℚ)-1) (fun j => 2*(j:ℚ))
  · intro j
    push_cast
    ring
  · positivity

abbrev quadratic_geometric_bound (L N : ℕ) :
    (∑ i ∈ range N, (((L+i:ℕ):ℚ)^2-1)/(2:ℚ)^(L+i)) ≤
      (2*(L:ℚ)^2+4*L+4)/(2:ℚ)^L := by
  apply M6Geom.finite_upper (fun j => (j:ℚ)^2-1)
    (fun j => 2*(j:ℚ)^2+4*j+4)
  · intro j
    push_cast
    ring
  · positivity

abbrev endpoint_total_negative (m : ℕ) (hm : 151 ≤ m) :
    (∑ j ∈ range (2*m+1),
      rowGap (2*m-j) (height 4 3 (11*(m:ℤ)-7) (2*m-j))) < 0 := by
  let f := fun j => rowGap (2*m-j) (height 4 3 (11*(m:ℤ)-7) (2*m-j))
  have hfirst : (∑ j ∈ range 2, f j) = f 0+f 1 := by
    simp only [sum_range_succ, sum_range_zero, zero_add]
  have hsplit : (∑ j ∈ range (2*m+1), f j) =
      f 0+f 1+(∑ i ∈ range 14, f (2+i))+
        ∑ i ∈ range (2*m-15), f (16+i) := by
    rw [show 2*m+1 = 16+(2*m-15) by omega,sum_range_add,
      show (16:ℕ) = 2+14 by rfl,sum_range_add,hfirst]
  have hsmall : (∑ i ∈ range 14, f (2+i)) ≤ (17/16)*(11/3)*M (2*m) := by
    calc
      _ ≤ ∑ i ∈ range 14,
          (17/16)*(11/3)*((((2+i:ℕ):ℚ)-1)/(2:ℚ)^(2+i))*M (2*m) := by
        apply sum_le_sum
        intro i hi
        exact endpoint_small_scaled m (2+i) hm (by omega) (by
          have hh := mem_range.mp hi
          omega)
      _ = (17/16)*(11/3)*(∑ i ∈ range 14,
          ((((2+i:ℕ):ℚ)-1)/(2:ℚ)^(2+i)))*M (2*m) := by
        simp only [mul_sum,sum_mul]
      _ ≤ _ := by
        have hh : (∑ i ∈ range 14, (((2+i:ℕ):ℚ)-1)/(2:ℚ)^(2+i)) ≤ 1 := by
          exact (linear_geometric_bound 2 14).trans (by norm_num only [Nat.cast_ofNat,pow_two])
        nlinarith only [mul_nonneg (show (0:ℚ) ≤ (17/16)*(11/3) by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat])
          (M_nonneg (2*m)),mul_le_mul_of_nonneg_right hh (M_nonneg (2*m))]
  have hlate : (∑ i ∈ range (2*m-15), f (16+i)) ≤ (1/16)*M (2*m) := by
    calc
      _ ≤ ∑ i ∈ range (2*m-15),
          (11/3)*((((16+i:ℕ):ℚ)^2-1)/(2:ℚ)^(16+i))*M (2*m) := by
        apply sum_le_sum
        intro i hi
        exact endpoint_late_scaled m (16+i) hm (by omega) (by
          have hh := mem_range.mp hi
          omega)
      _ = (11/3)*(∑ i ∈ range (2*m-15),
          ((((16+i:ℕ):ℚ)^2-1)/(2:ℚ)^(16+i)))*M (2*m) := by
        simp only [mul_sum,sum_mul]
      _ ≤ _ := by
        have hh := quadratic_geometric_bound 16 (2*m-15)
        norm_num only [Nat.cast_ofNat] at hh
        have hp := M_nonneg (2*m)
        nlinarith only [mul_le_mul_of_nonneg_right hh hp,hp]
  have h0 := endpoint_row_zero m hm
  have h1 := endpoint_row_one m (by omega)
  change f 0 ≤ -4*M (2*m) at h0
  change f 1 = 0 at h1
  have hp := M_pos (2*m)
  change (∑ j ∈ range (2*m+1), f j) < 0
  rw [hsplit]
  linarith only [h0,h1,hsmall,hlate,hp]

end M6Pascal



namespace M6Pascal
open Finset

noncomputable def columnMass (N t : ℕ) : ℕ :=
  ∑ p ∈ (positions N).filter (fun p => p.2 ≤ t), p.1.choose p.2

abbrev columnMass_rows (N t : ℕ) :
    columnMass N t =
      ∑ k ∈ (range (N+1)).filter (fun k => 1 ≤ k ∧ k ≤ t),
        ∑ r ∈ Icc (k+1) N, r.choose k := by
  unfold columnMass positions
  simp only [sum_filter,sum_product]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  by_cases hk0 : 1 ≤ k
  · by_cases hkt : k ≤ t
    · simp only [hk0,hkt,true_and,if_true]
      have he : (range (N+1)).filter (fun r => k+1 ≤ r) = Icc (k+1) N := by
        ext r
        simp only [mem_filter,mem_range,mem_Icc]
        omega
      rw [← sum_filter,he]
    · simp only [hk0,hkt,true_and,and_false,if_false,ite_self,sum_const_zero]
  · simp only [hk0,false_and,if_false,sum_const_zero]

abbrev columnMass_columns (N t : ℕ) (ht : t ≤ N) :
    columnMass N t = ∑ k ∈ Icc 1 t, ∑ r ∈ Icc (k+1) N, r.choose k := by
  rw [columnMass_rows]
  congr 1
  ext k
  simp only [mem_filter,mem_range,mem_Icc]
  omega

abbrev hockey_interior (N k : ℕ) (hk : k ≤ N) :
    (∑ r ∈ Icc (k+1) N, r.choose k)+1 = (N+1).choose (k+1) := by
  have h := Nat.sum_Icc_choose N k
  have hs : Icc k N = insert k (Icc (k+1) N) := by
    ext r
    simp only [mem_Icc,mem_insert]
    omega
  have hn : k ∉ Icc (k+1) N := by simp only [Finset.mem_Icc]; omega
  rw [hs,sum_insert hn,Nat.choose_self] at h
  omega

abbrev sum_one_Icc_succ (f : ℕ → ℕ) (t : ℕ) :
    (∑ k ∈ Icc 1 (t+1), f k) = (∑ k ∈ Icc 1 t, f k)+f (t+1) := by
  have hs : Icc 1 (t+1) = insert (t+1) (Icc 1 t) := by
    ext k
    simp only [mem_Icc,mem_insert]
    omega
  rw [hs,sum_insert (by simp only [mem_Icc]; omega)]
  omega

abbrev shifted_heads (n t : ℕ) :
    rowHead n (t+1) = n+(∑ k ∈ Icc 1 t, n.choose (k+1)) := by
  induction t with
  | zero => simp only [zero_add, add_zero, rowHead_one, Finset.Icc_eq_empty_of_lt (by omega : (0:ℕ) < 1), sum_empty]
  | succ t ih =>
    rw [rowHead_succ,ih,sum_one_Icc_succ]
    omega

abbrev columnMass_hockey (N t : ℕ) (ht : t ≤ N) :
    columnMass N t+t+N+1 = rowHead (N+1) (t+1) := by
  rw [columnMass_columns N t ht]
  have hh :
      (∑ k ∈ Icc 1 t, ∑ r ∈ Icc (k+1) N, r.choose k)+t =
        ∑ k ∈ Icc 1 t, (N+1).choose (k+1) := by
    calc
      _ = ∑ k ∈ Icc 1 t, ((∑ r ∈ Icc (k+1) N, r.choose k)+1) := by
        rw [sum_add_distrib]
        simp only [Nat.cast_id,mul_one,Finset.sum_const,Nat.card_Icc,nsmul_eq_mul,Nat.add_sub_cancel]
      _ = _ := by
        apply sum_congr rfl
        intro k hk
        exact hockey_interior N k (by have h := mem_Icc.mp hk; omega)
  have hr := shifted_heads (N+1) t
  omega

abbrev even_columns (m : ℕ) (hm : 1 ≤ m) :
    columnMass (2*m) (m-1)+3*m+1 = 2^(2*m) := by
  have hh := columnMass_hockey (2*m) (m-1) (by omega)
  rw [show m-1+1 = m by omega] at hh
  have hc := rowHead_complement (2*m+1) m m (by omega)
  rw [pow_succ] at hc
  omega

abbrev gap_rows (N : ℕ) (a b d : ℤ) (hb : 0 < b) :
    (∑ r ∈ range (N+1), rowGap r (height a b d r)) =
      2*(lower N a b d:ℚ)-(triangle N:ℚ) := by
  rw [lower_height N a b d hb]
  unfold triangle rowGap
  push_cast
  rw [sum_sub_distrib,← mul_sum]

end M6Pascal


namespace M6Pascal
abbrev positions_mem (N : ℕ) (p : ℕ × ℕ) :
    p ∈ positions N ↔ p.1 ≤ N ∧ 0 < p.2 ∧ p.2 < p.1 := by
  simp only [positions,mem_filter,mem_product,mem_range]
  omega

noncomputable def capEnvelope (R q : ℕ) : ℕ :=
  ∑ j ∈ range R, (R-j+1).choose (q+j+1)

abbrev capEnvelope_succ (R q : ℕ) :
    capEnvelope (R+1) q = (R+2).choose (q+1)+capEnvelope R (q+1) := by
  unfold capEnvelope
  rw [sum_range_succ',add_comm]
  simp only [Nat.sub_zero,Nat.add_zero]
  congr 1
  apply sum_congr rfl
  intro j hj
  congr 1 <;> omega

abbrev choose_right_desc (n k : ℕ) (hn : n ≤ 2*k+1) :
    n.choose (k+1) ≤ n.choose k := by
  have he := Nat.choose_succ_right_eq n k
  have hh : n-k ≤ k+1 := by omega
  have hp := Nat.mul_le_mul_left (n.choose k) hh
  rw [← he] at hp
  exact Nat.le_of_mul_le_mul_right hp (by omega)

abbrev capEnvelope_bound (R q : ℕ) (hr : R ≤ 2*q) :
    capEnvelope R q ≤ (R+2).choose (q+2) := by
  induction R generalizing q with
  | zero => simp only [zero_add,Nat.zero_sub,Finset.sum_range_zero,capEnvelope]; exact Nat.zero_le _
  | succ R ih =>
    have ht := ih (q+1) (by omega)
    have hd := choose_right_desc (R+2) (q+2) (by omega)
    have hs := Nat.choose_succ_succ (R+2) (q+1)
    rw [capEnvelope_succ]
    change capEnvelope R (q+1) ≤ (R+2).choose (q+3) at ht
    change (R+2).choose (q+3) ≤ (R+2).choose (q+2) at hd
    change (R+3).choose (q+2) = (R+2).choose (q+1)+(R+2).choose (q+2) at hs
    change (R+2).choose (q+1)+capEnvelope R (q+1) ≤ (R+3).choose (q+2)
    omega

noncomputable def capPositions (R q : ℕ) : Finset (ℕ × ℕ) :=
  (positions R).filter (fun p => q ≤ p.2 ∧ p.1+(p.2-q) ≤ R)

abbrev cap_weight_bound (R q : ℕ) (hq : 0 < q) (hr : R ≤ 2*q) :
    (∑ p ∈ capPositions R q, p.1.choose p.2) ≤ (R+2).choose (q+2) := by
  let f : ℕ × ℕ → ℕ × ℕ := fun p => (p.2-q,p.1)
  let box := (range R) ×ˢ (range (R+1))
  let F : ℕ × ℕ → ℕ := fun p =>
    if q+p.1 ≤ p.2 ∧ p.2+p.1 ≤ R then p.2.choose (q+p.1) else 0
  have hpinfo (p : ℕ × ℕ) (hp : p ∈ capPositions R q) :
      p.1 ≤ R ∧ 0 < p.2 ∧ p.2 < p.1 ∧ q ≤ p.2 ∧ p.1+(p.2-q) ≤ R := by
    obtain ⟨he,hq',hd⟩ := mem_filter.mp hp
    obtain ⟨h1,h2,h3⟩ := (positions_mem R p).mp he
    exact ⟨h1,h2,h3,hq',hd⟩
  have hinj : Set.InjOn f (capPositions R q) := by
    intro p hp v hv he
    have hp' := hpinfo p hp
    have hv' := hpinfo v hv
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    apply Prod.ext <;> dsimp [f] at * <;> omega
  have hsub : (capPositions R q).image f ⊆ box := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have hh := hpinfo p hp
    simp only [box,f,mem_product,mem_range]
    omega
  have hw : (∑ x ∈ (capPositions R q).image f, F x) =
      ∑ p ∈ capPositions R q, p.1.choose p.2 := by
    rw [sum_image hinj]
    apply sum_congr rfl
    intro p hp
    have hh := hpinfo p hp
    have ht : q+(p.2-q) ≤ p.1 ∧ p.1+(p.2-q) ≤ R := by omega
    simp only [F,f,if_pos ht]
    congr 1
    omega
  have hb : (∑ x ∈ box, F x) = capEnvelope R q := by
    dsimp [box]
    rw [sum_product]
    unfold capEnvelope
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have hs : (range (R+1)).filter (fun r => q+j ≤ r ∧ r+j ≤ R) =
        Icc (q+j) (R-j) := by
      ext r
      simp only [mem_filter,mem_range,mem_Icc]
      omega
    change (∑ r ∈ range (R+1), if q+j ≤ r ∧ r+j ≤ R then r.choose (q+j) else 0) = _
    rw [← sum_filter,hs,Nat.sum_Icc_choose]
  calc
    _ = ∑ x ∈ (capPositions R q).image f, F x := hw.symm
    _ ≤ ∑ x ∈ box, F x := sum_le_sum_of_subset hsub
    _ = capEnvelope R q := hb
    _ ≤ _ := capEnvelope_bound R q hr


end M6Pascal


namespace M6Pascal
open Finset

abbrev balanced_double (N : ℕ) (a b d : ℤ)
    (he : upper N a b d = lower N a b d) :
    2*lower N a b d = triangle N := by
  have hh := lower_upper N a b d
  have ht : (∑ p ∈ positions N, p.1.choose p.2) = triangle N := by
    rw [sum_positions]
    rfl
  rw [he,ht] at hh
  omega

abbrev lower_mono_cut (N : ℕ) (a b d a' b' d' : ℤ)
    (h : ∀ p ∈ positions N,
      a*(p.1:ℤ)+b*p.2 ≤ d → a'*(p.1:ℤ)+b'*p.2 ≤ d') :
    lower N a b d ≤ lower N a' b' d' := by
  unfold lower
  apply sum_le_sum_of_subset
  intro p hp
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,h p hp hd⟩

abbrev endpoint_lower_negative (m : ℕ) (hm : 151 ≤ m) :
    2*(lower (2*m) 4 3 (11*(m:ℤ)-7):ℚ) < (triangle (2*m):ℚ) := by
  have hn := endpoint_total_negative m hm
  have hr := sum_range_reflect
    (fun r => rowGap r (height 4 3 (11*(m:ℤ)-7) r)) (2*m+1)
  rw [show 2*m+1-1 = 2*m by omega] at hr
  rw [hr,gap_rows (2*m) 4 3 (11*(m:ℤ)-7) (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat])] at hn
  linarith only [hn]

abbrev balanced_pivot_lower (m : ℕ) (hm : 151 ≤ m)
    (a b d : ℤ) (hb : 0 < b) (ha : b < a) (hs : 3*a < 4*b)
    (he : upper (2*m) a b d = lower (2*m) a b d) :
    a*(2*(m:ℤ))+b*((m:ℤ)-2) ≤ d := by
  by_contra! hd
  have hlow := lower_mono_cut (2*m) a b d 4 3 (11*(m:ℤ)-7) (by
    intro p hp hcut
    have hrN := ((positions_mem (2*m) p).mp hp).1
    have hr : (p.1:ℤ) ≤ 2*m := by exact_mod_cast hrN
    have hj : 0 ≤ 2*(m:ℤ)-p.1 := by omega
    have hprod := mul_nonneg (show 0 ≤ 4*b-3*a by omega) hj
    have hlt : b*(4*(p.1:ℤ)+3*p.2) < b*(11*(m:ℤ)-6) := by
      nlinarith only [hcut,hd,hprod]
    have hh : 4*(p.1:ℤ)+3*p.2 < 11*(m:ℤ)-6 := by
      by_contra! hge
      have hmul := mul_le_mul_of_nonneg_left hge hb.le
      linarith only [hlt,hmul]
    omega)
  have hn := endpoint_lower_negative m hm
  have hdbl := congrArg (fun v : ℕ => (v:ℚ)) (balanced_double (2*m) a b d he)
  have hlowQ : (lower (2*m) a b d:ℚ) ≤ lower (2*m) 4 3 (11*(m:ℤ)-7) := by
    exact_mod_cast hlow
  push_cast at hdbl
  linarith only [hn,hdbl,hlowQ]

abbrev balanced_pivot_upper (m : ℕ) (hm : 151 ≤ m)
    (a b d : ℤ) (hb : 0 < b) (ha : b < a)
    (he : upper (2*m) a b d = lower (2*m) a b d) :
    d < a*(2*(m:ℤ))+b*((m:ℤ)-1) := by
  by_contra! hd
  let cols := (positions (2*m)).filter (fun p => p.2 ≤ m-1)
  let q : ℕ × ℕ := (m+1,m)
  have hqmem : q ∈ positions (2*m) := by
    apply (positions_mem (2*m) q).mpr
    dsimp [q]
    omega
  have hqnot : q ∉ cols := by
    simp only [cols,q,mem_filter]
    omega
  have hsub : insert q cols ⊆
      (positions (2*m)).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d) := by
    intro p hp
    rcases mem_insert.mp hp with hq | hc
    · subst p
      apply mem_filter.mpr ⟨hqmem,?_⟩
      dsimp [q]
      push_cast
      have hmQ : (151:ℤ) ≤ m := by exact_mod_cast hm
      have hp := mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ (m:ℤ)-2 by omega)
      nlinarith only [hd,hp,ha]
    · obtain ⟨hp,hkN⟩ := mem_filter.mp hc
      have hrN := ((positions_mem (2*m) p).mp hp).1
      have hr : (p.1:ℤ) ≤ 2*m := by exact_mod_cast hrN
      have hk : (p.2:ℤ) ≤ (m:ℤ)-1 := by
        have hh : p.2+1 ≤ m := by omega
        have hcast : (p.2:ℤ)+1 ≤ m := by exact_mod_cast hh
        omega
      have hpr := mul_le_mul_of_nonneg_left hr (show 0 ≤ a by omega)
      have hpk := mul_le_mul_of_nonneg_left hk hb.le
      exact mem_filter.mpr ⟨hp,by nlinarith only [hd,hpr,hpk]⟩
  have hsum := sum_le_sum_of_subset hsub (f := fun p : ℕ × ℕ => p.1.choose p.2)
  rw [sum_insert hqnot] at hsum
  change (m+1).choose m+columnMass (2*m) (m-1) ≤ lower (2*m) a b d at hsum
  rw [Nat.choose_succ_self_right] at hsum
  have hcols := even_columns m (by omega)
  have hbal := (balance_power (2*m) a b d).mp he
  omega

abbrev balanced_pivot (m : ℕ) (hm : 151 ≤ m)
    (a b d : ℤ) (hb : 0 < b) (ha : b < a) (hs : 3*a < 4*b)
    (he : upper (2*m) a b d = lower (2*m) a b d) :
    a*(2*(m:ℤ))+b*((m:ℤ)-2) ≤ d ∧
      d < a*(2*(m:ℤ))+b*((m:ℤ)-1) :=
  ⟨balanced_pivot_lower m hm a b d hb ha hs he,
    balanced_pivot_upper m hm a b d hb ha he⟩

end M6Pascal



namespace M6BinomialBounds

abbrev central_twice (m K : ℕ) (hK : K ≤ m) :
    (2:ℚ)^K*M (2*m-K) ≤ 2*M (2*m) := by
  let r := 2*m-K
  have he : r+K = 2*m := by dsimp [r]; omega
  have hp := central_power r K
  rw [he] at hp
  push_cast at hp
  have hh : (2*(m:ℚ)+1) ≤ 2*((r:ℚ)+1) := by
    have hn : 2*m+1 ≤ 2*(r+1) := by dsimp [r]; omega
    exact_mod_cast hn
  have hmul := mul_le_mul_of_nonneg_right hh (M_nonneg (2*m))
  apply (mul_le_mul_iff_of_pos_right (show 0 < (r:ℚ)+1 by positivity)).mp
  change 2^K*M r*((r:ℚ)+1) ≤ _
  nlinarith only [hp,hmul]

end M6BinomialBounds

namespace M6Pascal
open Finset M6BinomialBounds

abbrev rowGap_mono (r s t : ℕ) (hst : s ≤ t) : rowGap r s ≤ rowGap r t := by
  have hh : (rowHead r s:ℚ) ≤ rowHead r t := by
    exact_mod_cast rowHead_mono r s t hst
  unfold rowGap
  linarith only [hh]

abbrev baseline_row_nonnegative (m r : ℕ) (hm : 3 ≤ m) (hr : r ≤ 2*m-1) :
    0 ≤ rowGap r (height 1 1 (3*(m:ℤ)-2) r) := by
  let t := height 1 1 (3*(m:ℤ)-2) r
  by_cases hz : r = 0
  · have ht : t = 0 := by dsimp [t]; have h := height_le 1 1 (3*(m:ℤ)-2) r; omega
    change 0 ≤ rowGap r t
    rw [hz,ht]
    norm_num only [Finset.Ioo_self, Finset.Icc_eq_empty_of_lt (by omega : (0:ℕ) < 1), Finset.sum_empty,ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,rowGap,rowHead,row]
  · have hr1 : 1 ≤ r := by omega
    have ht := height_le 1 1 (3*(m:ℤ)-2) r
    have hsym : r-t-1 ≤ t := by
      dsimp [t,height]
      simp only [one_mul,Int.ediv_one]
      omega
    have hmono : (rowHead r (r-t-1):ℚ) ≤ rowHead r t := by
      exact_mod_cast rowHead_mono r (r-t-1) t hsym
    change 0 ≤ rowGap r t
    rw [rowGap_complement r t hr1 ht]
    linarith only [hmono]

abbrev height_mono_of_score (r : ℕ) (a b d a' b' d' : ℤ)
    (hb : 0 < b) (hb' : 0 < b')
    (h : ∀ k : ℕ, 0 < k → k < r → a*(r:ℤ)+b*k ≤ d → a'*(r:ℤ)+b'*k ≤ d') :
    height a b d r ≤ height a' b' d' r := by
  let t := height a b d r
  by_cases hz : t = 0
  · change t ≤ _
    rw [hz]
    exact Nat.zero_le _
  · have ht0 : 0 < t := by omega
    have htr : t < r := by have ht := height_le a b d r; dsimp [t] at *; omega
    have hc := (height_score r t ht0 htr a b d hb).mpr (le_refl t)
    exact (height_score r t ht0 htr a' b' d' hb').mp (h t ht0 htr hc)

abbrev baseline_height_below (m r : ℕ) (hm : 3 ≤ m) (hr : r ≤ 2*m)
    (a b d : ℤ) (hb : 0 < b) (ha : b < a)
    (hd : a*(2*(m:ℤ))+b*((m:ℤ)-2) ≤ d) :
    height 1 1 (3*(m:ℤ)-2) r ≤ height a b d r := by
  apply height_mono_of_score r 1 1 (3*(m:ℤ)-2) a b d (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]) hb
  intro k hk hkr hscore
  have hrI : (r:ℤ) ≤ 2*m := by exact_mod_cast hr
  have h1 := mul_le_mul_of_nonneg_left hscore hb.le
  have h2 := mul_le_mul_of_nonneg_left hrI (show 0 ≤ a-b by omega)
  simp only [one_mul] at h1
  nlinarith only [h1,h2,hd]

abbrev evenRowExcess_terminal_bounds (m K : ℕ) (hK : 1 ≤ K) (hm : 2*K+3 ≤ m) :
    0 ≤ evenRowExcess m K ∧
      (2:ℚ)^K*evenRowExcess m K ≤ 6*(K:ℚ)*M (2*m) := by
  have ht := baseline_height m K (by omega) (by omega)
  have hr : 1 ≤ 2*m-K := by omega
  have he := rowGap_eq_rowExcess (2*m-K) (m+K-2) hr
  change rowGap (2*m-K) (m+K-2) = evenRowExcess m K at he
  have hn := baseline_row_nonnegative m (2*m-K) (by omega) (by omega)
  rw [ht,he] at hn
  have hu := rowGap_le_width (2*m-K) (m+K-2) hr
    (by omega) (3*(K:ℚ)) (by positivity) (by
      push_cast [Nat.cast_sub (by omega : K ≤ 2*m),
        Nat.cast_sub (by omega : 2 ≤ m+K)]
      linarith)
  rw [he] at hu
  have hc := central_twice m K (by omega)
  have hh := mul_le_mul_of_nonneg_right hu (show (0:ℚ) ≤ 2^K by positivity)
  have hc' := mul_le_mul_of_nonneg_left hc (show 0 ≤ 3*(K:ℚ) by positivity)
  exact ⟨hn,by nlinarith only [hh,hc']⟩

abbrev baseline_terminal_formula (m K : ℕ) (hm : 3 ≤ m) (hK : K ≤ 2*m) :
    (∑ j ∈ range (K+1), evenRowExcess m j) =
      2*evenRowExcess m 0-evenRowExcess m K+
        ∑ i ∈ range K,
          (4*((2*m-(1+i)).choose (m+(1+i)-2):ℚ)+
            2*((2*m-(1+i)).choose (m+(1+i)-3):ℚ)) := by
  have hh := linear_recurrence_sum K (evenRowExcess m)
    (fun j => 2*((2*m-(j+1)).choose (m+(j+1)-2):ℚ)+
      ((2*m-(j+1)).choose (m+(j+1)-3):ℚ))
    (fun j hj => by simpa only [add_assoc] using evenRowExcess_step m j hm (by omega : j < 2*m))
  rw [hh]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [show i+1 = 1+i by omega]
  ring

abbrev sum_terminal_split (N K : ℕ) (hK : K ≤ N) (f : ℕ → ℚ) :
    (∑ r ∈ range (N+1), f r) =
      (∑ j ∈ range (K+1), f (N-j))+(∑ r ∈ range (N-K), f r) := by
  have hr := sum_range_reflect (fun i => f (N-K+i)) (K+1)
  rw [show K+1-1 = K by omega] at hr
  have ht : (∑ j ∈ range (K+1), f (N-j)) =
      ∑ j ∈ range (K+1), f (N-K+(K-j)) := by
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    congr 1
    omega
  rw [hr] at ht
  conv_lhs => rw [show N+1 = (N-K)+(K+1) by omega,sum_range_add]
  rw [← ht]
  ring

end M6Pascal


namespace M6EvenLevels

noncomputable def level (c w : ℤ) : ℕ := ((w-1)/c).toNat+1

abbrev level_pos (c w : ℤ) : 0 < level c w := by unfold level; omega

abbrev level_le_iff (c w : ℤ) (hc : 0 < c) (hw : 0 < w) (j : ℕ) :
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

abbrev level_spec (c w : ℤ) (hc : 0 < c) (hw : 0 < w) :
    c*((level c w:ℤ)-1) < w ∧ w ≤ c*(level c w:ℤ) := by
  have hp := level_pos c w
  have hu := (level_le_iff c w hc hw (level c w)).mp (le_refl _)
  have hl : ¬ w ≤ c*(level c w-1:ℕ) := by
    rw [← level_le_iff c w hc hw]
    omega
  have he : ((level c w-1:ℕ):ℤ) = (level c w:ℤ)-1 := by omega
  rw [he] at hl
  exact ⟨lt_of_not_ge hl,hu⟩

abbrev second_level_lower (b c d : ℤ) (hc : 0 < c) (hd0 : 0 ≤ d) (hdb : d < b) :
    2*level c (b-d) ≤ level c (2*b-d)+1 := by
  have h1 := level_spec c (b-d) hc (by omega)
  have h2 := level_spec c (2*b-d) hc (by omega)
  by_contra! h
  have hh : (level c (2*b-d):ℤ) ≤ 2*(level c (b-d):ℤ)-2 := by omega
  have hp := mul_le_mul_of_nonneg_left hh hc.le
  nlinarith only [h1.1,h2.2,hp,hd0]

end M6EvenLevels


namespace M6EvenLevels

abbrev level_weight_positive (b d : ℤ) (hd0 : 0 ≤ d) (hdb : d < b)
    (q : ℕ) (hq : 1 ≤ q) : 0 < (q:ℤ)*b-d := by
  have hqI : (1:ℤ) ≤ q := by exact_mod_cast hq
  have hp := mul_nonneg (show 0 ≤ (q:ℤ)-1 by omega) (show 0 ≤ b by omega)
  nlinarith only [hp,hdb]

abbrev all_level_lower (b c d : ℤ) (hc : 0 < c)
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

abbrev all_second_lower (b c d : ℤ) (hc : 0 < c)
    (hd0 : 0 ≤ d) (hdb : d < b) (q : ℕ) (hq : 2 ≤ q) :
    (q-1)*level c (2*b-d) ≤
      level c ((q:ℤ)*b-d)+(q-2)*level c (b-d)+(q-2) := by
  let J := level c (b-d)
  let L := level c (2*b-d)
  let Q := level c ((q:ℤ)*b-d)
  have h1 := level_spec c (b-d) hc (by omega)
  have h2 := level_spec c (2*b-d) hc (by omega)
  have hqspec := level_spec c ((q:ℤ)*b-d) hc
    (level_weight_positive b d hd0 hdb q (by omega))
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

abbrev third_level_upper (b c d : ℤ) (hc : 0 < c)
    (hd0 : 0 ≤ d) (hdb : d < b) :
    level c (3*b-d)+level c (b-d) ≤ 2*level c (2*b-d)+1 := by
  let J := level c (b-d)
  let L := level c (2*b-d)
  let T := 2*L+1-J
  have h1 := level_spec c (b-d) hc (by omega)
  have h2 := level_spec c (2*b-d) hc (by omega)
  have hlow := second_level_lower b c d hc hd0 hdb
  have hTI : (T:ℤ) = 2*(L:ℤ)+1-J := by
    dsimp [T]
    rw [Nat.cast_sub (by dsimp [J,L] at *; omega)]
    push_cast
    ring
  have hw : 3*b-d ≤ c*(T:ℤ) := by
    rw [hTI]
    dsimp [J,L]
    nlinarith only [h1.1,h2.2]
  have hh := (level_le_iff c (3*b-d) hc (by omega) T).mpr hw
  dsimp [T,J,L] at hh
  omega

end M6EvenLevels



namespace M6Pascal
open Finset M6EvenLevels

abbrev rowHead_add_sum (r b u : ℕ) :
    rowHead r (b+u) =
      rowHead r b+(∑ q ∈ Icc 1 u, r.choose (b+q)) := by
  induction u with
  | zero => simp only [add_zero, Finset.Icc_eq_empty_of_lt (by omega : (0:ℕ) < 1), sum_empty]
  | succ u ih =>
    rw [show b+(u+1) = b+u+1 by omega,rowHead_succ,ih,sum_one_Icc_succ]
    rw [show b+(u+1) = b+u+1 by omega]
    omega

abbrev rowHead_increment_form (r b t Q : ℕ) (hb : b ≤ t) (hQ : t ≤ b+Q) :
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

noncomputable def cutD (m : ℕ) (a b e : ℤ) : ℤ :=
  a*(2*(m:ℤ))+b*((m:ℤ)-2)+e

noncomputable def tailLevel (a b e : ℤ) (q : ℕ) : ℕ :=
  M6EvenLevels.level (a-b) ((q:ℤ)*b-e)

abbrev terminal_score (m j q : ℕ) (hm : 3 ≤ m) (hj : j ≤ 2*m) (a b e : ℤ) :
    a*((2*m-j:ℕ):ℤ)+b*((m+j+q-2:ℕ):ℤ) ≤ cutD m a b e ↔
      (q:ℤ)*b-e ≤ (a-b)*(j:ℤ) := by
  unfold cutD
  push_cast [Nat.cast_sub hj,Nat.cast_sub (by omega : 2 ≤ m+j+q)]
  constructor <;> intro h <;> nlinarith only [h]

abbrev terminal_height_iff (m j q : ℕ) (hq : 1 ≤ q) (hm : 2*j+q+2 ≤ m)
    (a b e : ℤ) (hb : 0 < b) (ha : b < a) (he0 : 0 ≤ e) (heb : e < b) :
    m+j+q-2 ≤ height a b (cutD m a b e) (2*m-j) ↔ tailLevel a b e q ≤ j := by
  have hk0 : 0 < m+j+q-2 := by omega
  have hkr : m+j+q-2 < 2*m-j := by omega
  rw [← height_score (2*m-j) (m+j+q-2) hk0 hkr a b (cutD m a b e) hb,
    terminal_score m j q (by omega) (by omega)]
  unfold tailLevel
  exact (level_le_iff (a-b) ((q:ℤ)*b-e) (by omega)
    (level_weight_positive b e he0 heb q hq) j).symm

abbrev tailLevel_lower (a b e : ℤ) (hb : 0 < b) (ha : b < a)
    (he0 : 0 ≤ e) (heb : e < b) (q : ℕ) (hq : 1 ≤ q) :
    q*(tailLevel a b e 1-1)+1 ≤ tailLevel a b e q := by
  simpa only [tailLevel,Nat.cast_one,one_mul] using
    all_level_lower b (a-b) e (by omega) he0 heb q hq

abbrev terminal_height_lower (m j : ℕ) (hm : 2*j+3 ≤ m)
    (a b e : ℤ) (hb : 0 < b) (ha : b < a) (he0 : 0 ≤ e) :
    m+j-2 ≤ height a b (cutD m a b e) (2*m-j) := by
  have hh := baseline_height_below m (2*m-j) (by omega) (by omega)
    a b (cutD m a b e) hb ha (by unfold cutD; omega)
  rw [baseline_height m j (by omega) (by omega)] at hh
  exact hh

abbrev terminal_height_upper (m j K : ℕ) (hj : j ≤ K)
    (a b e : ℤ) (hb : 0 < b) (ha : b < a) (he0 : 0 ≤ e) (heb : e < b)
    (hJ : 2 ≤ tailLevel a b e 1)
    (hm : 2*K+K/(tailLevel a b e 1-1)+4 ≤ m) :
    height a b (cutD m a b e) (2*m-j) ≤ m+j-2+K/(tailLevel a b e 1-1) := by
  let J := tailLevel a b e 1
  let Q := K/(J-1)
  have hmQ : 2*K+Q+4 ≤ m := by simpa only [Q,J] using hm
  have hQN : 0 ≤ Q := Nat.zero_le _
  have hdiv : K < (Q+1)*(J-1) := by
    have he := Nat.mod_add_div K (J-1)
    have hr := Nat.mod_lt K (by dsimp [J]; omega : 0 < J-1)
    dsimp [Q]
    nlinarith only [he,hr]
  have hlev := tailLevel_lower a b e hb ha he0 heb (Q+1) (by omega)
  change (Q+1)*(J-1)+1 ≤ tailLevel a b e (Q+1) at hlev
  have hbad : ¬ tailLevel a b e (Q+1) ≤ j := by
    omega
  have hn : ¬ m+j+(Q+1)-2 ≤ height a b (cutD m a b e) (2*m-j) := by
    rw [terminal_height_iff m j (Q+1) (by omega) (by omega)
      a b e hb ha he0 heb]
    exact hbad
  change height a b (cutD m a b e) (2*m-j) ≤ m+j-2+Q
  have hqn : 0 ≤ K/(tailLevel a b e 1-1) := Nat.zero_le _
  omega

abbrev terminal_height_upper_small (m j K : ℕ) (hj : j ≤ K) (hm : 3*K+4 ≤ m)
    (a b e : ℤ) (hb : 0 < b) (ha : b < a) (hs : a < 2*b)
    (he0 : 0 ≤ e) (heb : e < b) :
    height a b (cutD m a b e) (2*m-j) ≤ m+j-2+K := by
  have hk0 : 0 < m+j+(j+1)-2 := by omega
  have hkr : m+j+(j+1)-2 < 2*m-j := by omega
  have hno : ¬ (m+j+(j+1)-2) ≤ height a b (cutD m a b e) (2*m-j) := by
    intro hh
    have hc := (height_score (2*m-j) (m+j+(j+1)-2) hk0 hkr
      a b (cutD m a b e) hb).mpr hh
    have hs' := (terminal_score m j (j+1) (by omega) (by omega) a b e).mp hc
    have hprod := mul_nonneg (show 0 ≤ 2*b-a by omega) (show 0 ≤ (j:ℤ) by positivity)
    push_cast at hs'
    nlinarith only [hs',hprod,heb]
  omega

end M6Pascal



namespace M6Pascal
open Finset

noncomputable def terminalGap (m K : ℕ) (a b e : ℤ) : ℚ :=
  ∑ j ∈ range (K+1), rowGap (2*m-j) (height a b (cutD m a b e) (2*m-j))

noncomputable def totalGap (m : ℕ) (a b e : ℤ) : ℚ :=
  2*(lower (2*m) a b (cutD m a b e):ℚ)-(triangle (2*m):ℚ)

abbrev cut_truncation (m K : ℕ) (hm : 3 ≤ m) (hK : K+1 ≤ 2*m)
    (a b e : ℤ) (hb : 0 < b) (ha : b < a) (he0 : 0 ≤ e) :
    0 ≤ totalGap m a b e-terminalGap m K a b e ∧
      (2:ℚ)^K*(totalGap m a b e-terminalGap m K a b e) ≤
        (2*(m:ℚ)+1)*M6BinomialBounds.M (2*m) := by
  let f := fun r => rowGap r (height a b (cutD m a b e) r)
  have he : totalGap m a b e =
      terminalGap m K a b e+(∑ r ∈ range (2*m-K), f r) := by
    unfold totalGap terminalGap
    rw [← gap_rows (2*m) a b (cutD m a b e) hb,
      sum_terminal_split (2*m) K (by omega)]
  have hlo : 0 ≤ ∑ r ∈ range (2*m-K), f r := by
    apply sum_nonneg
    intro r hr
    have hr' := mem_range.mp hr
    have hn := baseline_row_nonnegative m r hm (by omega)
    have hh := baseline_height_below m r hm (by omega) a b (cutD m a b e)
      hb ha (by unfold cutD; omega)
    have hmono := rowGap_mono r _ _ hh
    change 0 ≤ f r
    exact hn.trans hmono
  have hup :
      (∑ r ∈ range (2*m-K), f r) ≤ (triangle (2*m-K-1):ℚ) := by
    have ht : (∑ r ∈ range (2*m-K), (row r:ℚ)) = (triangle (2*m-K-1):ℚ) := by
      unfold triangle
      rw [show 2*m-K-1+1 = 2*m-K by omega]
      push_cast
      rfl
    rw [← ht]
    apply sum_le_sum
    intro r hr
    exact (le_abs_self (f r)).trans (rowGap_abs r _ (height_le a b (cutD m a b e) r))
  have hg := earlier_triangle_bound m K hK
  have hp := mul_le_mul_of_nonneg_left hup (show (0:ℚ) ≤ 2^K by positivity)
  rw [he]
  exact ⟨by linarith only [hlo],by nlinarith only [hp,hg]⟩

abbrev terminal_row_profile (m j Q : ℕ) (hm : 2*j+Q+4 ≤ m)
    (a b e : ℤ) (hb : 0 < b) (ha : b < a) (he0 : 0 ≤ e) (heb : e < b)
    (hupper : height a b (cutD m a b e) (2*m-j) ≤ m+j-2+Q) :
    rowGap (2*m-j) (height a b (cutD m a b e) (2*m-j)) =
      evenRowExcess m j+
        2*((∑ q ∈ Icc 1 Q,
          if tailLevel a b e q ≤ j then (2*m-j).choose (m+j+q-2) else 0:ℕ):ℚ) := by
  let r := 2*m-j
  let t := height a b (cutD m a b e) r
  let b0 := m+j-2
  have hlo : b0 ≤ t := terminal_height_lower m j (by omega) a b e hb ha he0
  have hh := rowHead_increment_form r b0 t Q hlo hupper
  have hhead : rowHead r t = rowHead r b0+
      ∑ q ∈ Icc 1 Q,
        if tailLevel a b e q ≤ j then r.choose (m+j+q-2) else 0 := by
    rw [hh]
    congr 1
    apply sum_congr rfl
    intro q hq
    obtain ⟨hq0,hqQ⟩ := mem_Icc.mp hq
    have hcol : b0+q = m+j+q-2 := by dsimp [b0]; omega
    rw [hcol]
    have hentry := terminal_height_iff m j q hq0 (by omega) a b e hb ha he0 heb
    by_cases hlev : tailLevel a b e q ≤ j
    · have hyes : m+j+q-2 ≤ t := hentry.mpr hlev
      simp only [if_pos hyes,if_pos hlev]
    · have hno : ¬ m+j+q-2 ≤ t := by
        intro hy
        exact hlev (hentry.mp hy)
      simp only [if_neg hno,if_neg hlev]
  have hheadQ := congrArg (fun v : ℕ => (v:ℚ)) hhead
  norm_num only [Nat.cast_add] at hheadQ
  have he := rowGap_eq_rowExcess r b0 (by dsimp [r]; omega)
  change rowGap r b0 = evenRowExcess m j at he
  change rowGap r t = evenRowExcess m j+_
  unfold rowGap at he ⊢
  linarith only [hheadQ,he]

end M6Pascal


namespace M6PascalRatio

noncomputable def B (r k : ℕ) : ℚ := r.choose k
noncomputable def C (m : ℕ) : ℚ := B (2*m) m

abbrev B_nonneg (r k : ℕ) : 0 ≤ B r k := by
  exact Nat.cast_nonneg _

abbrev C_pos (m : ℕ) : 0 < C m := by
  unfold C B
  exact_mod_cast (Nat.choose_pos (by omega : m ≤ 2*m))

abbrev two_step (r k : ℕ) (hk : k ≤ r) :
    B (r+2) (k+1) * ((k:ℚ)+1) * ((r:ℚ)-k+1) =
      B r k * ((r:ℚ)+1) * ((r:ℚ)+2) := by
  have hx := congrArg (fun v : ℕ => (v:ℚ)) (Nat.add_one_mul_choose_eq r k)
  have hy := congrArg (fun v : ℕ => (v:ℚ)) (Nat.choose_mul_succ_eq (r+1) (k+1))
  push_cast [Nat.cast_sub (by omega : k+1 ≤ r+1+1)] at hx hy
  push_cast [Nat.cast_sub (by omega : k ≤ r+1)] at hy
  unfold B
  linear_combination -((k:ℚ)+1)*hy - ((r:ℚ)+2)*hx

abbrev central_step (m : ℕ) :
    C (m+1) * ((m:ℚ)+1) = 2*((m:ℚ)*2+1)*C m := by
  have h := two_step (2*m) m (by omega)
  have hc : 2*(m+1) = 2*m+2 := by omega
  change B (2*(m+1)) (m+1) * ((m:ℚ)+1) = _
  rw [hc]
  apply (mul_right_inj' (show (m:ℚ)+1 ≠ 0 by positivity)).mp
  dsimp [C]
  push_cast at h
  linear_combination h

abbrev outside_denominator (m r k : ℕ) (hr : r ≤ 2*m) (hm : m ≤ k) :
    ((k:ℚ)+1)*((r:ℚ)-k+1) ≤
      ((m:ℚ)+1)*((r:ℚ)-m+1) := by
  have hm' : (m:ℚ) ≤ k := by exact_mod_cast hm
  have hkm : 0 ≤ (k:ℚ)-m := by linarith
  have hmr : 0 ≤ (k:ℚ)+m-r := by
    have hm' : (m:ℚ) ≤ k := by exact_mod_cast hm
    have hr' : (r:ℚ) ≤ 2*m := by exact_mod_cast hr
    linarith
  nlinarith only [mul_nonneg hkm hmr]

abbrev outer_coefficient (m r k : ℕ) (hr : r ≤ 2*m) (hm : m ≤ k) :
    2*(2*(m:ℚ)+1)*(((k:ℚ)+1)*((r:ℚ)-k+1)) ≤
      ((m:ℚ)+1)*((r:ℚ)+1)*((r:ℚ)+2) := by
  have hd := outside_denominator m r k hr hm
  have hj : 0 ≤ (2*(m:ℚ)-r)*(2*(m:ℚ)-r-1) := by
    rcases eq_or_lt_of_le hr with he | he
    · have he' : (r:ℚ) = 2*m := by exact_mod_cast he
      rw [he']
      norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
    · have he' : (r:ℚ)+1 ≤ 2*m := by exact_mod_cast he
      exact mul_nonneg (by linarith) (by linarith)
  have hp := mul_nonneg (show 0 ≤ (m:ℚ)+1 by positivity) hj
  have hd' := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*(2*(m:ℚ)+1) by positivity)
  nlinarith only [hp,hd']

abbrev outer_ratio_step (m r k : ℕ) (hr : r ≤ 2*m) (hm : m ≤ k)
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



abbrev diagonal_choose_step (r k : ℕ) (hk : k+1 ≤ r) :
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

noncomputable def T (m j s : ℕ) : ℚ := 2^j*B (2*m-j) (m+j-s)/C m

abbrev T_step_scaled (m j s : ℕ) (hj : 3 ≤ j) (hs : s ≤ 3)
    (hm : 4*(j+5) ≤ m) :
    T m (j+1) s * ((2*(m:ℚ)-j)*((m:ℚ)+j-s+1)) =
      2*((m:ℚ)-2*j+s)*((m:ℚ)-2*j+s-1)*T m j s := by
  let r := 2*m-j
  let k := m+j-s
  have hr : j ≤ 2*m := by omega
  have hk : k+1 ≤ r := by dsimp [r,k]; omega
  have hp := diagonal_choose_step r k hk
  have hrc : (r:ℚ) = 2*m-j := by
    dsimp [r]
    rw [Nat.cast_sub hr]
    push_cast
    rfl
  have hkc : (k:ℚ) = (m:ℚ)+j-s := by
    dsimp [k]
    rw [Nat.cast_sub (by omega : s ≤ m+j)]
    push_cast
    rfl
  rw [hrc,hkc] at hp
  have hrow : 2*m-(j+1) = r-1 := by dsimp [r]; omega
  have hcol : m+(j+1)-s = k+1 := by dsimp [k]; omega
  unfold T
  rw [hrow,hcol,pow_succ]
  change (2^j*2*B (r-1) (k+1)/C m)*_ = _*(2^j*B r k/C m)
  linear_combination (2^j*2/C m)*hp

abbrev down_step (r k : ℕ) (hk : k ≤ r+1) :
    B r k*((r:ℚ)+1) = B (r+1) k*((r:ℚ)+1-k) := by
  have h := congrArg (fun v : ℕ => (v:ℚ)) (Nat.choose_mul_succ_eq r k)
  push_cast [Nat.cast_sub hk] at h
  exact h

abbrev third_row_product (m : ℕ) (hm : 6 ≤ m) :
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

noncomputable def U (m t : ℕ) : ℚ := 8*B (2*m-3) (m+t)/C m

abbrev U_zero (m : ℕ) (hm : 6 ≤ m) :
    U m 0 = 2*((m:ℚ)-2)/(2*m-1) := by
  have hp := third_row_product m hm
  have hc : C m ≠ 0 := ne_of_gt (C_pos m)
  have hd : 2*(m:ℚ)-1 ≠ 0 := by
    have hm' : (6:ℚ) ≤ m := by exact_mod_cast hm
    linarith
  unfold U
  simp only [Nat.add_zero]
  have m6_nonzero_1_0 := (hc)
  have m6_nonzero_1_1 := (hd)
  field_simp (disch := first | assumption | positivity | norm_num only)
  linear_combination 2*hp

abbrev U_step (m t : ℕ) (hm : 6 ≤ m) (ht : t ≤ 2) :
    U m (t+1)*((m:ℚ)+t+1) = U m t*((m:ℚ)-t-3) := by
  have hk : m+t ≤ 2*m-3 := by omega
  have hp := congrArg (fun v : ℕ => (v:ℚ))
    (Nat.choose_succ_right_eq (2*m-3) (m+t))
  push_cast [Nat.cast_sub hk] at hp
  push_cast [Nat.cast_sub (by omega : 3 ≤ 2*m)] at hp
  simp only [Nat.add_assoc] at hp
  unfold U B
  linear_combination (8/C m)*hp

noncomputable def initial (m : ℚ) (s : ℕ) : ℚ :=
  let r := 2*(m-2)/(2*m-1)
  if s=3 then r else if s=2 then r*(m-3)/(m+1)
  else if s=1 then r*(m-3)/(m+1)*(m-4)/(m+2)
  else r*(m-3)/(m+1)*(m-4)/(m+2)*(m-5)/(m+3)

abbrev T_initial (m s : ℕ) (hm : 6 ≤ m) (hs : s ≤ 3) :
    T m 3 s = initial m s := by
  have hm' : (6:ℚ) ≤ m := by exact_mod_cast hm
  have h0 := U_zero m hm
  have h1 : U m 1 = U m 0*((m:ℚ)-3)/(m+1) := by
    have h := U_step m 0 hm (by omega)
    norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at h
    have m6_nonzero_2_0 := (show (m:ℚ)+1 ≠ 0 by linarith)
    field_simp (disch := first | assumption | positivity | norm_num only)
    linear_combination h
  have h2 : U m 2 = U m 1*((m:ℚ)-4)/(m+2) := by
    have h := U_step m 1 hm (by omega)
    norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at h
    have m6_nonzero_3_0 := (show (m:ℚ)+2 ≠ 0 by linarith)
    field_simp (disch := first | assumption | positivity | norm_num only)
    linear_combination h
  have h3 : U m 3 = U m 2*((m:ℚ)-5)/(m+3) := by
    have h := U_step m 2 hm (by omega)
    norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at h
    have m6_nonzero_4_0 := (show (m:ℚ)+3 ≠ 0 by linarith)
    field_simp (disch := first | assumption | positivity | norm_num only)
    linear_combination h
  have ht : T m 3 s = U m (3-s) := by
    unfold T U
    rw [show m+3-s = m+(3-s) by omega]
    norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  rw [ht]
  interval_cases s <;> norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,initial,h3,h2,h1,h0]



abbrev outer_half_step (r k : ℕ) (hm : r+1 ≤ 2*k) :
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

abbrev outer_power (r j k : ℕ) (hm : r+j ≤ 2*k) :
    (2:ℚ)^j*B r k ≤ B (r+j) k := by
  induction j with
  | zero => simp only [add_zero,one_mul,pow_zero]; exact le_rfl
  | succ j ih =>
    have hi := ih (by omega)
    have hs := outer_half_step (r+j) k (by omega)
    have hh := mul_le_mul_of_nonneg_left hi (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] : (0:ℚ) ≤ 2)
    calc
      _ = 2*((2:ℚ)^j*B r k) := by rw [pow_succ]; ring
      _ ≤ 2*B (r+j) k := hh
      _ ≤ B (r+j+1) k := hs
      _ = _ := by congr 1 <;> omega

abbrev T_le_one (m j s : ℕ) (hm : 1 ≤ m) (hj : s ≤ j) :
    T m j s ≤ 1 := by
  let r := 2*m-j
  let k := m+j-s
  have hmk : m ≤ k := by dsimp [k]; omega
  by_cases hr : j ≤ 2*m
  · have hp := outer_power r j k (by dsimp [r]; omega)
    rw [show r+j = 2*m by dsimp [r]; omega] at hp
    have hb := Nat.choose_le_middle k (2*m)
    rw [show 2*m/2 = m by omega] at hb
    have hb' : B (2*m) k ≤ C m := by unfold C B; exact_mod_cast hb
    unfold T
    change 2^j*B r k/C m ≤ 1
    apply (div_le_one (C_pos m)).mpr
    exact hp.trans hb'
  · have hz : r = 0 := by dsimp [r]; omega
    have hk : 0 < k := by omega
    have hb : B r k = 0 := by
      rw [hz]
      unfold B
      rw [Nat.choose_eq_zero_of_lt hk]
      rfl
    unfold T
    change 2^j*B r k/C m ≤ 1
    rw [hb]
    norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]


end M6PascalRatio

namespace M6Dyadic

noncomputable def times (u : ℕ × ℕ) (n d : ℕ) : ℕ × ℕ :=
  (u.1*n/d,u.2*n/d+1)

abbrev div_lower (n d : ℕ) : (n/d)*d ≤ n := by
  have h := Nat.mod_add_div n d
  nlinarith only [h,Nat.zero_le (n%d)]

abbrev div_upper (n d : ℕ) (hd : 0 < d) : n ≤ (n/d+1)*d := by
  have h := Nat.mod_add_div n d
  have hr := Nat.mod_lt n hd
  nlinarith only [h,hr]

abbrev times_sound (S : ℕ) (hS : 0 < S) (u : ℕ × ℕ)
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

abbrev centerBounds_sound (S m h : ℕ) (hS : 0 < S) (hh : h ≤ m) :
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
  (m+3-(2*j+p))*(m+2-(2*j+p))

noncomputable def stepDen (m j p : ℕ) : ℕ := (2*m-j)*(m+j+p-2)

noncomputable def rowValue (m p : ℕ) : ℕ → ℚ
  | 0 => centerValue m (p-3+(3-p))
  | j+1 => rowValue m p j*(stepNum m j p:ℚ)/(stepDen m j p:ℚ)

end M6Dyadic



namespace M6Dyadic
open Finset

noncomputable def seriesBounds (m p L : ℕ) : ℕ → ℕ → (ℕ × ℕ) → (ℕ × ℕ)
  | _,0,_ => (0,0)
  | j,N+1,b =>
    let r := seriesBounds m p L (j+1) N (times b (stepNum m j p) (stepDen m j p))
    if L ≤ j then (b.1+r.1,b.2+r.2) else r

abbrev seriesBounds_sound (S m p L j N : ℕ) (hS : 0 < S) (b : ℕ × ℕ)
    (hm : 2*(j+N)+p+4 ≤ m)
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
      apply Nat.mul_pos <;> omega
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
  else seriesBounds m p L 0 (K+1) (centerBounds S m (p-3+(3-p)))

abbrev tailBounds_sound (S m p L K : ℕ) (hS : 0 < S)
    (hm : 2*(K+1)+p+4 ≤ m) :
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
  · have hb := centerBounds_sound S m (p-3+(3-p)) hS (by omega)
    have hh := seriesBounds_sound S m p L 0 (K+1) hS
      (centerBounds S m (p-3+(3-p))) (by omega) hb.1 hb.2
    simpa only [tailBounds,if_neg hKL,Nat.zero_add] using hh

noncomputable def baseBounds (S m K : ℕ) : ℤ × ℤ :=
  let z := times (S,S) 4 (m+1)
  let a := tailBounds S m 1 1 K
  let b := tailBounds S m 0 1 K
  (-(6*(S:ℤ))+(z.1:ℤ)+4*(a.1:ℤ)+2*(b.1:ℤ),
   -(6*(S:ℤ))+(z.2:ℤ)+4*(a.2:ℤ)+2*(b.2:ℤ))

noncomputable def laterLevel (J L q : ℕ) : ℕ :=
  max (q*(J-1)+1) ((q-1)*L-(q-2)*J-(q-2))

noncomputable def finiteBounds (S m J L K : ℕ) : ℤ × ℤ :=
  let b := baseBounds S m K
  let t1 := tailBounds S m 2 J K
  let t2 := tailBounds S m 3 L K
  let later := ∑ q ∈ range (K/(J-1)+1),
    if 3 ≤ q then (tailBounds S m (q+1) (laterLevel J L q) K).2 else 0
  (b.1+2*(t1.1:ℤ)+2*(t2.1:ℤ),
   b.2+2*(t1.2:ℤ)+2*(t2.2:ℤ)+2*(later:ℤ))

noncomputable def finiteSign (J L m : ℕ) : Prop :=
  let S := 2^112
  let K := 3*J+25
  (finiteBounds S (m+1) J L K).1*(2:ℤ)^K > 6*(K:ℤ)*S ∧
    (finiteBounds S m J L K).2*(2:ℤ)^K+(2*(m:ℤ)+1)*S < 0

end M6Dyadic



namespace M6Dyadic
open Finset

noncomputable def tailValue (m p L K : ℕ) : ℚ :=
  ∑ j ∈ range (K+1), if L ≤ j then rowValue m p j else 0

noncomputable def baseValue (m K : ℕ) : ℚ :=
  -6+4/((m:ℚ)+1)+4*tailValue m 1 1 K+2*tailValue m 0 1 K

noncomputable def lowerValue (m J L K : ℕ) : ℚ :=
  baseValue m K+2*tailValue m 2 J K+2*tailValue m 3 L K

noncomputable def laterValue (m J L K : ℕ) : ℚ :=
  ∑ q ∈ range (K/(J-1)+1),
    if 3 ≤ q then tailValue m (q+1) (laterLevel J L q) K else 0

noncomputable def upperValue (m J L K : ℕ) : ℚ :=
  lowerValue m J L K+2*laterValue m J L K

abbrev baseBounds_sound (S m K : ℕ) (hS : 0 < S)
    (hm : 2*(K+1)+5 ≤ m) :
    ((baseBounds S m K).1:ℚ) ≤ (S:ℚ)*baseValue m K ∧
      (S:ℚ)*baseValue m K ≤ ((baseBounds S m K).2:ℚ) := by
  have hSQ : (0:ℚ) < S := by exact_mod_cast hS
  have hinit : (S:ℚ)/S = 1 := div_self (ne_of_gt hSQ)
  have hz := times_sound S hS (S,S) 4 (m+1) (by omega) 1
    (le_of_eq hinit) (le_of_eq hinit.symm)
  have hz' :
      ((times (S,S) 4 (m+1)).1:ℚ)/S ≤ 4/((m:ℚ)+1) ∧
        4/((m:ℚ)+1) ≤ ((times (S,S) 4 (m+1)).2:ℚ)/S := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,one_mul] using hz
  have ha := tailBounds_sound S m 1 1 K hS (by omega)
  have hb := tailBounds_sound S m 0 1 K hS (by omega)
  change _ ≤ tailValue m 1 1 K ∧ tailValue m 1 1 K ≤ _ at ha
  change _ ≤ tailValue m 0 1 K ∧ tailValue m 0 1 K ≤ _ at hb
  have hzl := (div_le_iff₀ hSQ).mp hz'.1
  have hzu := (le_div_iff₀ hSQ).mp hz'.2
  have hal := (div_le_iff₀ hSQ).mp ha.1
  have hau := (le_div_iff₀ hSQ).mp ha.2
  have hbl := (div_le_iff₀ hSQ).mp hb.1
  have hbu := (le_div_iff₀ hSQ).mp hb.2
  dsimp only [baseBounds,baseValue]
  push_cast
  constructor <;> nlinarith only [hzl,hzu,hal,hau,hbl,hbu]

abbrev finiteBounds_sound (S m J L K : ℕ) (hS : 0 < S)
    (hm : 2*(K+1)+K/(J-1)+8 ≤ m) :
    ((finiteBounds S m J L K).1:ℚ) ≤ (S:ℚ)*lowerValue m J L K ∧
      (S:ℚ)*upperValue m J L K ≤ ((finiteBounds S m J L K).2:ℚ) := by
  have hSQ : (0:ℚ) < S := by exact_mod_cast hS
  have hqn : 0 ≤ K/(J-1) := Nat.zero_le _
  have hb := baseBounds_sound S m K hS (by omega)
  have h1 := tailBounds_sound S m 2 J K hS (by omega)
  have h2 := tailBounds_sound S m 3 L K hS (by omega)
  change _ ≤ tailValue m 2 J K ∧ tailValue m 2 J K ≤ _ at h1
  change _ ≤ tailValue m 3 L K ∧ tailValue m 3 L K ≤ _ at h2
  have h1l := (div_le_iff₀ hSQ).mp h1.1
  have h1u := (le_div_iff₀ hSQ).mp h1.2
  have h2l := (div_le_iff₀ hSQ).mp h2.1
  have h2u := (le_div_iff₀ hSQ).mp h2.2
  have hlater :
      (S:ℚ)*laterValue m J L K ≤
        ((∑ q ∈ range (K/(J-1)+1),
          if 3 ≤ q then (tailBounds S m (q+1) (laterLevel J L q) K).2 else 0:ℕ):ℚ) := by
    unfold laterValue
    rw [mul_sum,Nat.cast_sum]
    apply sum_le_sum
    intro q hq
    by_cases hq3 : 3 ≤ q
    · simp only [if_pos hq3]
      have hq' := mem_range.mp hq
      have ht := tailBounds_sound S m (q+1) (laterLevel J L q) K hS (by omega)
      have hu := (le_div_iff₀ hSQ).mp ht.2
      change tailValue m (q+1) (laterLevel J L q) K*(S:ℚ) ≤ _ at hu
      nlinarith only [hu]
    · simp only [if_neg hq3,Nat.cast_zero,mul_zero,le_refl]
  dsimp only [finiteBounds,upperValue,lowerValue]
  push_cast at hlater ⊢
  constructor <;> nlinarith only [hb.1,hb.2,h1l,h1u,h2l,h2u,hlater]

abbrev finiteSign_values (J L m : ℕ) (h : finiteSign J L m)
    (hm : 2*((3*J+25)+1)+(3*J+25)/(J-1)+8 ≤ m) :
    6*((3*J+25:ℕ):ℚ)/(2:ℚ)^(3*J+25) <
        lowerValue (m+1) J L (3*J+25) ∧
      upperValue m J L (3*J+25) < -(2*(m:ℚ)+1)/(2:ℚ)^(3*J+25) := by
  let S : ℕ := 2^112
  let K : ℕ := 3*J+25
  have hS : 0 < S := by dsimp [S]; positivity
  have hSQ : (0:ℚ) < S := by exact_mod_cast hS
  have hP : (0:ℚ) < 2^K := by positivity
  have hbl := finiteBounds_sound S (m+1) J L K hS (by dsimp [K]; omega)
  have hbu := finiteBounds_sound S m J L K hS (by dsimp [K]; exact hm)
  change (finiteBounds S (m+1) J L K).1*(2:ℤ)^K > 6*(K:ℤ)*S ∧
    (finiteBounds S m J L K).2*(2:ℤ)^K+(2*(m:ℤ)+1)*S < 0 at h
  have hlQ : 6*(K:ℚ)*S <
      ((finiteBounds S (m+1) J L K).1:ℚ)*(2:ℚ)^K := by exact_mod_cast h.1
  have huQ :
      ((finiteBounds S m J L K).2:ℚ)*(2:ℚ)^K+(2*(m:ℚ)+1)*S < 0 := by
    exact_mod_cast h.2
  constructor
  · apply (div_lt_iff₀ hP).mpr
    apply (mul_lt_mul_iff_of_pos_right hSQ).mp
    have hp := mul_le_mul_of_nonneg_right hbl.1 hP.le
    nlinarith only [hlQ,hp]
  · apply (lt_div_iff₀ hP).mpr
    apply (mul_lt_mul_iff_of_pos_right hSQ).mp
    have hp := mul_le_mul_of_nonneg_right hbu.2 hP.le
    nlinarith only [huQ,hp]

end M6Dyadic


namespace M6DyadicChoose
open M6PascalRatio M6Dyadic

abbrev offset_step (m h : ℕ) (hh : h < m) :
    (B (2*m) (m+(h+1))/C m)*((m:ℚ)+h+1) =
      (B (2*m) (m+h)/C m)*((m:ℚ)-h) := by
  have hp := congrArg (fun v : ℕ => (v:ℚ))
    (Nat.choose_succ_right_eq (2*m) (m+h))
  push_cast [Nat.cast_sub (by omega : m+h ≤ 2*m)] at hp
  unfold B
  rw [show m+(h+1) = m+h+1 by omega]
  linear_combination (1/C m)*hp

abbrev centerValue_choose (m h : ℕ) (hh : h ≤ m) :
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

noncomputable def W (m j p : ℕ) : ℚ := B (2*m-j) (m+j+p-3)/C m

abbrev first_value (m p : ℕ) (hm : p+4 ≤ m) :
    rowValue m p 0 = W m 0 p := by
  unfold rowValue W
  simp only [Nat.sub_zero,Nat.add_zero]
  rw [centerValue_choose m (p-3+(3-p)) (by omega)]
  by_cases hp : p ≤ 3
  · rw [show p-3 = 0 by omega,zero_add]
    congr 1
    unfold B
    exact_mod_cast Nat.choose_symm_of_eq_add
      (by omega : 2*m = (m+(3-p))+(m+p-3))
  · rw [show 3-p = 0 by omega,Nat.add_zero]
    congr 2
    omega

abbrev W_step (m j p : ℕ) (hm : 2*j+p+4 ≤ m) :
    W m (j+1) p*(stepDen m j p:ℚ) =
      W m j p*(stepNum m j p:ℚ) := by
  let r := 2*m-j
  let k := m+j+p-3
  have hk : k+1 ≤ r := by dsimp [r,k]; omega
  have hp := diagonal_choose_step r k hk
  have hrow : 2*m-(j+1) = r-1 := by dsimp [r]; omega
  have hcol : m+(j+1)+p-3 = k+1 := by dsimp [k]; omega
  unfold W stepDen stepNum
  rw [hrow,hcol]
  dsimp [r,k] at hp ⊢
  push_cast [Nat.cast_sub (by omega : j ≤ 2*m),
    Nat.cast_sub (by omega : 3 ≤ m+j+p),
    Nat.cast_sub (by omega : 2 ≤ m+j+p),
    Nat.cast_sub (by omega : 2*j+p ≤ m+3),
    Nat.cast_sub (by omega : 2*j+p ≤ m+2)] at hp ⊢
  linear_combination (1/C m)*hp

abbrev rowValue_choose (m j p : ℕ) (hm : 2*j+p+4 ≤ m) :
    rowValue m p j = W m j p := by
  induction j with
  | zero => exact first_value m p (by omega)
  | succ j ih =>
    rw [rowValue,ih (by omega)]
    have hp := W_step m j p (by omega)
    have hdN : 0 < stepDen m j p := by
      unfold stepDen
      apply Nat.mul_pos <;> omega
    have hd : (stepDen m j p:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hdN
    apply (div_eq_iff hd).mpr
    exact hp.symm

end M6DyadicChoose


namespace M6EvenArithmetic

abbrev dyadic_window (z n : ℤ) (k : ℕ) :
    ¬ ((z:ℚ)/2-12/(2:ℚ)^k-1/8 < (n:ℚ) ∧
      (n:ℚ) < (z:ℚ)/2-12/(2:ℚ)^k) := by
  rintro ⟨hlo,hhi⟩
  have hp : 0 < (2:ℚ)^k := by positivity
  by_cases hk : k ≤ 5
  · interval_cases k
    · norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at hlo hhi
      have hl : (96:ℤ) < 4*z-8*n := by
        exact_mod_cast (show (96:ℚ) < ((4*z-8*n:ℤ):ℚ) by
          push_cast
          linarith only [hhi])
      have hh : 4*z-8*n < (97:ℤ) := by
        exact_mod_cast (show ((4*z-8*n:ℤ):ℚ) < (97:ℚ) by
          push_cast
          linarith only [hlo])
      omega
    · norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at hlo hhi
      have hl : (48:ℤ) < 4*z-8*n := by
        exact_mod_cast (show (48:ℚ) < ((4*z-8*n:ℤ):ℚ) by
          push_cast
          linarith only [hhi])
      have hh : 4*z-8*n < (49:ℤ) := by
        exact_mod_cast (show ((4*z-8*n:ℤ):ℚ) < (49:ℚ) by
          push_cast
          linarith only [hlo])
      omega
    · norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at hlo hhi
      have hl : (24:ℤ) < 4*z-8*n := by
        exact_mod_cast (show (24:ℚ) < ((4*z-8*n:ℤ):ℚ) by
          push_cast
          linarith only [hhi])
      have hh : 4*z-8*n < (25:ℤ) := by
        exact_mod_cast (show ((4*z-8*n:ℤ):ℚ) < (25:ℚ) by
          push_cast
          linarith only [hlo])
      omega
    · norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at hlo hhi
      have hl : (12:ℤ) < 4*z-8*n := by
        exact_mod_cast (show (12:ℚ) < ((4*z-8*n:ℤ):ℚ) by
          push_cast
          linarith only [hhi])
      have hh : 4*z-8*n < (13:ℤ) := by
        exact_mod_cast (show ((4*z-8*n:ℤ):ℚ) < (13:ℚ) by
          push_cast
          linarith only [hlo])
      omega
    · norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at hlo hhi
      have hl : (6:ℤ) < 4*z-8*n := by
        exact_mod_cast (show (6:ℚ) < ((4*z-8*n:ℤ):ℚ) by
          push_cast
          linarith only [hhi])
      have hh : 4*z-8*n < (7:ℤ) := by
        exact_mod_cast (show ((4*z-8*n:ℤ):ℚ) < (7:ℚ) by
          push_cast
          linarith only [hlo])
      omega
    · norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at hlo hhi
      have hl : (3:ℤ) < 4*z-8*n := by
        exact_mod_cast (show (3:ℚ) < ((4*z-8*n:ℤ):ℚ) by
          push_cast
          linarith only [hhi])
      have hh : 4*z-8*n < (4:ℤ) := by
        exact_mod_cast (show ((4*z-8*n:ℤ):ℚ) < (4:ℚ) by
          push_cast
          linarith only [hlo])
      omega
  · have hk' : 6 ≤ k := by omega
    have hhpow : (64:ℚ) ≤ 2^k := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] : 1 ≤ 2) hk')
    have hd : 12/(2:ℚ)^k ≤ 3/16 := by
      apply (div_le_iff₀ hp).mpr
      nlinarith only [hhpow]
    have hd0 : 0 < 12/(2:ℚ)^k := div_pos (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]) hp
    have h1 : (2*n:ℤ) < z := by
      exact_mod_cast (show 2*(n:ℚ) < z by linarith)
    have h2 : z-1 < (2*n:ℤ) := by
      exact_mod_cast (show (z:ℚ)-1 < 2*n by linarith)
    omega

abbrev center_half (J : ℕ) :
    ∃ z : ℤ, ((J:ℚ)-3)*(9*J+32)/4 = (z:ℚ)/2 := by
  let t := J/2
  have hpar : J%2=0 ∨ J%2=1 := by omega
  rcases hpar with h | h
  · have he : J = 2*t := by dsimp [t]; omega
    refine ⟨18*(t:ℤ)^2+5*t-48, ?_⟩
    rw [he]
    push_cast
    ring
  · have he : J = 2*t+1 := by dsimp [t]; omega
    refine ⟨18*(t:ℤ)^2+23*t-41, ?_⟩
    rw [he]
    push_cast
    ring

abbrev root_window (J k : ℕ) (n : ℤ) :
    ¬ ((6*(2:ℚ)^J+((J:ℚ)-3)*(9*J+32)/4)-12/(2:ℚ)^k-1/8 < n ∧
      (n:ℚ) < (6*(2:ℚ)^J+((J:ℚ)-3)*(9*J+32)/4)-12/(2:ℚ)^k) := by
  obtain ⟨z,hz⟩ := center_half J
  have he :
      6*(2:ℚ)^J+((J:ℚ)-3)*(9*J+32)/4 =
        ((12*(2:ℤ)^J+z:ℤ):ℚ)/2 := by
    rw [hz]
    push_cast
    ring
  rw [he]
  exact dyadic_window _ _ _



noncomputable def fixedBlock (m : ℚ) : ℚ :=
  4/(m+1)+m/(2*m-1)+
    (m-2)*(m-3)*(m-4)*(3*m-8)/(2*(m+1)*(m+2)*(2*m-1)*(2*m-3))

abbrev fixedBlock_step (m : ℚ) (hm : 150 ≤ m) :
    fixedBlock m < fixedBlock (m+1) := by
  have hm0 : 0 < m := by linarith
  have h1 : m+1 ≠ 0 := by positivity
  have h2 : m+2 ≠ 0 := by positivity
  have h3 : m+3 ≠ 0 := by positivity
  have h4p : 0 < 2*m-3 := by linarith
  have h5p : 0 < 2*m-1 := by linarith
  have h6p : 0 < 2*m+1 := by positivity
  have h4 := ne_of_gt h4p
  have h5 := ne_of_gt h5p
  have h6 := ne_of_gt h6p
  have hquad : 3-m*8+m^2*4 ≠ 0 := by
    apply ne_of_gt
    have hh := mul_pos h4p h5p
    nlinarith only [hh]
  have he :
      fixedBlock (m+1)-fixedBlock m =
        (8*m^4-639*m^3+1366*m^2-249*m-702)/
          (2*(m+1)*(m+2)*(m+3)*(2*m-3)*(2*m-1)*(2*m+1)) := by
    unfold fixedBlock
    rw [show 2*(m+1)-1 = 2*m+1 by ring,
      show 2*(m+1)-3 = 2*m-1 by ring,
      show m+1+1 = m+2 by ring,show m+1+2 = m+3 by ring]
    have m6_nonzero_5_0 := (h1)
    have m6_nonzero_5_1 := (h2)
    have m6_nonzero_5_2 := (h3)
    have m6_nonzero_5_3 := (h4)
    have m6_nonzero_5_4 := (h5)
    have m6_nonzero_5_5 := (h6)
    field_simp (disch := first | assumption | positivity | norm_num only)
    ring_nf
    have m6_nonzero_6_0 := (hquad)
    have m6_nonzero_6_1 := (show -3+m*2 ≠ 0 by linarith)
    have m6_nonzero_6_2 := (show -1+m*2 ≠ 0 by linarith)
    have m6_nonzero_6_3 := (show 1+m*2 ≠ 0 by linarith)
    field_simp (disch := first | assumption | positivity | norm_num only)
    ring
  have hn : 0 < 8*m^4-639*m^3+1366*m^2-249*m-702 := by
    let x := m-150
    have hx : 0 ≤ x := by dsimp [x]; linarith
    have hp : 0 < 8*x^4+4161*x^3+793816*x^2+65277051*x+1924071948 := by
      positivity
    convert hp using 1 <;> dsimp [x] <;> ring
  have hd : 0 < 2*(m+1)*(m+2)*(m+3)*(2*m-3)*(2*m-1)*(2*m+1) := by
    positivity
  apply sub_pos.mp
  rw [he]
  exact div_pos hn hd


end M6EvenArithmetic


namespace M6PascalRatio
open Finset

noncomputable def A (m j h : ℕ) : ℚ := B (2*m-j) (m+h)/C m
noncomputable def R (m j s : ℕ) : ℚ := B (2*m-j) (m+j-s)/C m

abbrev A_nonneg (m j h : ℕ) : 0 ≤ A m j h :=
  div_nonneg (B_nonneg _ _) (C_pos m).le

abbrev A_mono_step (m j h : ℕ) (hm : 1 ≤ m) :
    A m j h ≤ A (m+1) j h := by
  let r := 2*m-j
  let k := m+h
  by_cases hk : k ≤ r
  · have hj : j ≤ 2*m := by
      by_contra! hh
      have hz : r = 0 := by dsimp [r]; omega
      omega
    have hp := outer_ratio_step m r k (by dsimp [r]; omega) (by dsimp [k]; omega) hk
    have hrow : 2*(m+1)-j = r+2 := by dsimp [r]; omega
    have hcol : m+1+h = k+1 := by dsimp [k]; omega
    unfold A
    rw [hrow,hcol]
    exact hp
  · have hz : B r k = 0 := by
      unfold B
      rw [Nat.choose_eq_zero_of_lt (by omega : r < k)]
      norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
    have he : A m j h = 0 := by change B r k/C m = 0; rw [hz]; ring
    rw [he]
    exact A_nonneg _ _ _

abbrev R_mono_step (m j s : ℕ) (hm : 1 ≤ m) (hs : s ≤ j) :
    R m j s ≤ R (m+1) j s := by
  have he (n : ℕ) : R n j s = A n j (j-s) := by
    unfold R A
    congr 2
    omega
  rw [he,he]
  exact A_mono_step m j (j-s) hm

abbrev first_symmetry_two (m : ℕ) (hm : 3 ≤ m) :
    R m 1 2 = A m 1 0 := by
  unfold R A
  rw [show m+1-2 = m-1 by omega,show m+0 = m by omega]
  congr 1
  unfold B
  exact_mod_cast Nat.choose_symm_of_eq_add (by omega : 2*m-1 = (m-1)+m)

abbrev first_symmetry_three (m : ℕ) (hm : 3 ≤ m) :
    R m 1 3 = A m 1 1 := by
  unfold R A
  rw [show m+1-3 = m-2 by omega]
  congr 1
  unfold B
  exact_mod_cast Nat.choose_symm_of_eq_add (by omega : 2*m-1 = (m-2)+(m+1))

abbrev second_central_ratio (m : ℕ) (hm : 3 ≤ m) :
    R m 2 3 = (m:ℚ)/(2*(2*m-1)) := by
  have h := central_step (m-1)
  rw [show m-1+1 = m by omega] at h
  push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at h
  have he : B (2*m-2) (m+2-3) = C (m-1) := by
    unfold C
    congr 1 <;> omega
  unfold R
  rw [he]
  have hc := ne_of_gt (C_pos m)
  have hd : 2*(2*(m:ℚ)-1) ≠ 0 := by
    have hmQ : (3:ℚ) ≤ m := by exact_mod_cast hm
    linarith
  apply (div_eq_iff hc).mpr
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hd).mpr
  nlinarith only [h]

abbrev fourth_ratio_two (m : ℕ) (hm : 151 ≤ m) :
    R m 4 2 =
      ((m:ℚ)-2)*(m-3)*(m-4)*(m-5)/
        (4*(m+1)*(m+2)*(2*m-1)*(2*m-3)) := by
  have hmQ : (151:ℚ) ≤ m := by exact_mod_cast hm
  have h := T_step_scaled m 3 2 (by omega) (by omega) (by omega)
  have he : T m 4 2 = 16*R m 4 2 := by unfold T R; norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]; ring
  rw [show (3+1:ℕ) = 4 by rfl,he,T_initial m 2 (by omega) (by omega)] at h
  norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,initial] at h
  have h1 : (m:ℚ)+1 ≠ 0 := by positivity
  have h2 : (m:ℚ)+2 ≠ 0 := by positivity
  have h3 : 2*(m:ℚ)-1 ≠ 0 := by linarith
  have h4 : 2*(m:ℚ)-3 ≠ 0 := by linarith
  have m6_nonzero_7_0 := (h1)
  have m6_nonzero_7_1 := (h2)
  have m6_nonzero_7_2 := (h3)
  have m6_nonzero_7_3 := (h4)
  field_simp (disch := first | assumption | positivity | norm_num only) at h ⊢
  nlinarith only [h]

abbrev fourth_ratio_three (m : ℕ) (hm : 151 ≤ m) :
    R m 4 3 =
      ((m:ℚ)-2)*(m-3)*(m-4)/
        (4*(m+1)*(2*m-1)*(2*m-3)) := by
  have hmQ : (151:ℚ) ≤ m := by exact_mod_cast hm
  have h := T_step_scaled m 3 3 (by omega) (by omega) (by omega)
  have he : T m 4 3 = 16*R m 4 3 := by unfold T R; norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]; ring
  rw [show (3+1:ℕ) = 4 by rfl,he,T_initial m 3 (by omega) (by omega)] at h
  norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,initial] at h
  have h1 : (m:ℚ)+1 ≠ 0 := by positivity
  have h3 : 2*(m:ℚ)-1 ≠ 0 := by linarith
  have h4 : 2*(m:ℚ)-3 ≠ 0 := by linarith
  have m6_nonzero_8_0 := (h1)
  have m6_nonzero_8_1 := (h3)
  have m6_nonzero_8_2 := (h4)
  field_simp (disch := first | assumption | positivity | norm_num only) at h ⊢
  nlinarith only [h]

abbrev fixedBlock_choose (m : ℕ) (hm : 151 ≤ m) :
    4/((m:ℚ)+1)+2*R m 2 3+4*R m 4 2+2*R m 4 3 =
      M6EvenArithmetic.fixedBlock m := by
  rw [second_central_ratio m (by omega),fourth_ratio_two m hm,fourth_ratio_three m hm]
  unfold M6EvenArithmetic.fixedBlock
  have hmQ : (151:ℚ) ≤ m := by exact_mod_cast hm
  have m6_nonzero_9_0 := (show (m:ℚ)+1 ≠ 0 by positivity)
  have m6_nonzero_9_1 := (show (m:ℚ)+2 ≠ 0 by positivity)
  have m6_nonzero_9_2 := (show 2*(m:ℚ)-1 ≠ 0 by linarith)
  have m6_nonzero_9_3 := (show 2*(m:ℚ)-3 ≠ 0 by linarith)
  field_simp (disch := first | assumption | positivity | norm_num only)
  ring

end M6PascalRatio



namespace M6PascalRatio
open Finset M6EvenArithmetic

noncomputable def baseSurrogate (m K : ℕ) : ℚ :=
  -6+4/((m:ℚ)+1)+∑ i ∈ range K, (4*R m (1+i) 2+2*R m (1+i) 3)

abbrev baseSurrogate_split (m K : ℕ) (hm : 151 ≤ m) (hK : 4 ≤ K) :
    baseSurrogate m K =
      -6+fixedBlock m+4*R m 1 2+2*R m 1 3+4*R m 2 2+
        4*R m 3 2+2*R m 3 3+
          ∑ i ∈ range (K-4), (4*R m (5+i) 2+2*R m (5+i) 3) := by
  have hs :
      (∑ i ∈ range K, (4*R m (1+i) 2+2*R m (1+i) 3)) =
        (∑ i ∈ range 4, (4*R m (1+i) 2+2*R m (1+i) 3))+
          ∑ i ∈ range (K-4), (4*R m (5+i) 2+2*R m (5+i) 3) := by
    conv_lhs => rw [show K = 4+(K-4) by omega,sum_range_add]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [show 1+(4+i) = 5+i by omega]
  unfold baseSurrogate
  rw [hs]
  norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd]
  have hh := fixedBlock_choose m hm
  linarith only [hh]

abbrev baseSurrogate_step (m K : ℕ) (hm : 151 ≤ m) (hK : 4 ≤ K) :
    baseSurrogate m K < baseSurrogate (m+1) K := by
  rw [baseSurrogate_split m K hm hK,
    baseSurrogate_split (m+1) K (by omega) hK]
  have h1 := A_mono_step m 1 0 (by omega)
  have h2 := A_mono_step m 1 1 (by omega)
  rw [← first_symmetry_two m (by omega),
    ← first_symmetry_two (m+1) (by omega)] at h1
  rw [← first_symmetry_three m (by omega),
    ← first_symmetry_three (m+1) (by omega)] at h2
  have h3 := R_mono_step m 2 2 (by omega) (by omega)
  have h4 := R_mono_step m 3 2 (by omega) (by omega)
  have h5 := R_mono_step m 3 3 (by omega) (by omega)
  have h6 :
      (∑ i ∈ range (K-4), (4*R m (5+i) 2+2*R m (5+i) 3)) ≤
        ∑ i ∈ range (K-4), (4*R (m+1) (5+i) 2+2*R (m+1) (5+i) 3) := by
    apply sum_le_sum
    intro i hi
    have ha := R_mono_step m (5+i) 2 (by omega) (by omega)
    have hb := R_mono_step m (5+i) 3 (by omega) (by omega)
    linarith only [ha,hb]
  have h7 := fixedBlock_step (m:ℚ) (by
    have hh : (151:ℚ) ≤ m := by exact_mod_cast hm
    linarith)
  push_cast
  linarith only [h1,h2,h3,h4,h5,h6,h7]

end M6PascalRatio



namespace M6ChooseValues
open Finset M6PascalRatio M6Dyadic M6DyadicChoose

noncomputable def tailChoose (m p L K : ℕ) : ℚ :=
  ∑ j ∈ range (K+1), if L ≤ j then W m j p else 0

noncomputable def lowerChoose (m J L K : ℕ) : ℚ :=
  baseSurrogate m K+2*tailChoose m 2 J K+2*tailChoose m 3 L K

noncomputable def upperChoose (m J L K : ℕ) : ℚ :=
  lowerChoose m J L K+2*(∑ q ∈ range (K/(J-1)+1),
    if 3 ≤ q then tailChoose m (q+1) (laterLevel J L q) K else 0)

abbrev W_nonneg (m j p : ℕ) : 0 ≤ W m j p :=
  div_nonneg (B_nonneg _ _) (C_pos m).le

abbrev tailChoose_nonneg (m p L K : ℕ) : 0 ≤ tailChoose m p L K := by
  apply sum_nonneg
  intro j hj
  split_ifs <;> first | exact W_nonneg m j p | exact le_refl _

abbrev tailValue_choose (m p L K : ℕ) (hm : 2*K+p+4 ≤ m) :
    tailValue m p L K = tailChoose m p L K := by
  unfold tailValue tailChoose
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  by_cases hL : L ≤ j
  · simp only [if_pos hL]
    exact rowValue_choose m j p (by omega)
  · simp only [if_neg hL]

abbrev tailChoose_one (m p K : ℕ) :
    tailChoose m p 1 K = ∑ i ∈ range K, W m (1+i) p := by
  unfold tailChoose
  rw [sum_range_succ']
  rw [if_neg (by omega : ¬ (1:ℕ) ≤ 0),add_zero]
  apply sum_congr rfl
  intro i hi
  rw [if_pos (by omega : 1 ≤ i+1)]
  congr 1
  omega

abbrev baseValue_choose (m K : ℕ) (hm : 2*K+5 ≤ m) :
    baseValue m K = baseSurrogate m K := by
  have hW1 (j : ℕ) : W m j 1 = R m j 2 := by
    unfold W R
    congr 2 <;> omega
  have hW0 (j : ℕ) : W m j 0 = R m j 3 := by
    unfold W R
    congr 2 <;> omega
  unfold baseValue
  rw [tailValue_choose m 1 1 K (by omega),tailValue_choose m 0 1 K (by omega),
    tailChoose_one,tailChoose_one]
  simp_rw [hW1,hW0]
  unfold baseSurrogate
  simp only [mul_sum,sum_add_distrib]
  ring

abbrev W_mono_step (m j p : ℕ) (hm : 1 ≤ m) (hp : 3 ≤ j+p) :
    W m j p ≤ W (m+1) j p := by
  have he (n : ℕ) : W n j p = A n j (j+p-3) := by
    unfold W A
    congr 2
    omega
  rw [he,he]
  exact A_mono_step m j (j+p-3) hm

abbrev tailChoose_step (m p L K : ℕ) (hm : 1 ≤ m) (hp : 3 ≤ L+p) :
    tailChoose m p L K ≤ tailChoose (m+1) p L K := by
  unfold tailChoose
  apply sum_le_sum
  intro j hj
  by_cases hL : L ≤ j
  · simp only [if_pos hL]
    exact W_mono_step m j p hm (by omega)
  · simp only [if_neg hL,le_refl]

abbrev lowerChoose_step (m J L K : ℕ) (hm : 151 ≤ m)
    (hJ : 1 ≤ J) (hK : 4 ≤ K) :
    lowerChoose m J L K ≤ lowerChoose (m+1) J L K := by
  have hb := (baseSurrogate_step m K hm hK).le
  have h1 := tailChoose_step m 2 J K (by omega) (by omega)
  have h2 := tailChoose_step m 3 L K (by omega) (by omega)
  unfold lowerChoose
  linarith only [hb,h1,h2]

abbrev upperChoose_step (m J L K : ℕ) (hm : 151 ≤ m)
    (hJ : 1 ≤ J) (hK : 4 ≤ K) :
    upperChoose m J L K ≤ upperChoose (m+1) J L K := by
  have hb := lowerChoose_step m J L K hm hJ hK
  have ht :
      (∑ q ∈ range (K/(J-1)+1),
        if 3 ≤ q then tailChoose m (q+1) (laterLevel J L q) K else 0) ≤
      ∑ q ∈ range (K/(J-1)+1),
        if 3 ≤ q then tailChoose (m+1) (q+1) (laterLevel J L q) K else 0 := by
    apply sum_le_sum
    intro q hq
    by_cases hq3 : 3 ≤ q
    · simp only [if_pos hq3]
      exact tailChoose_step m (q+1) (laterLevel J L q) K (by omega) (by omega)
    · simp only [if_neg hq3,le_refl]
  unfold upperChoose
  linarith only [hb,ht]

abbrev lowerChoose_mono (m n J L K : ℕ) (hm : 151 ≤ m) (hn : m ≤ n)
    (hJ : 1 ≤ J) (hK : 4 ≤ K) :
    lowerChoose m J L K ≤ lowerChoose n J L K := by
  induction n, hn using Nat.le_induction with
  | base => exact le_refl _
  | succ n hmn ih => exact ih.trans (lowerChoose_step n J L K (by omega) hJ hK)

abbrev upperChoose_mono (m n J L K : ℕ) (hm : 151 ≤ m) (hn : m ≤ n)
    (hJ : 1 ≤ J) (hK : 4 ≤ K) :
    upperChoose m J L K ≤ upperChoose n J L K := by
  induction n, hn using Nat.le_induction with
  | base => exact le_refl _
  | succ n hmn ih => exact ih.trans (upperChoose_step n J L K (by omega) hJ hK)

abbrev lowerValue_choose (m J L K : ℕ) (hm : 2*K+7 ≤ m) :
    lowerValue m J L K = lowerChoose m J L K := by
  unfold lowerValue lowerChoose
  rw [baseValue_choose m K (by omega),tailValue_choose m 2 J K (by omega),
    tailValue_choose m 3 L K hm]

abbrev upperValue_choose (m J L K : ℕ) (hm : 2*K+K/(J-1)+8 ≤ m) :
    upperValue m J L K = upperChoose m J L K := by
  have hqn : 0 ≤ K/(J-1) := Nat.zero_le _
  have he : laterValue m J L K =
      ∑ q ∈ range (K/(J-1)+1),
        if 3 ≤ q then tailChoose m (q+1) (laterLevel J L q) K else 0 := by
    unfold laterValue
    apply sum_congr rfl
    intro q hq
    by_cases hq3 : 3 ≤ q
    · simp only [if_pos hq3]
      have hq' := mem_range.mp hq
      exact tailValue_choose m (q+1) (laterLevel J L q) K (by omega)
    · simp only [if_neg hq3]
  unfold upperValue upperChoose
  rw [lowerValue_choose m J L K (by omega),he]

abbrev finiteSign_choose (J L m : ℕ) (h : finiteSign J L m)
    (hm : 2*((3*J+25)+1)+(3*J+25)/(J-1)+8 ≤ m) :
    6*((3*J+25:ℕ):ℚ)/(2:ℚ)^(3*J+25) <
        lowerChoose (m+1) J L (3*J+25) ∧
      upperChoose m J L (3*J+25) < -(2*(m:ℚ)+1)/(2:ℚ)^(3*J+25) := by
  have hh := finiteSign_values J L m h hm
  have hqn : 0 ≤ (3*J+25)/(J-1) := Nat.zero_le _
  rw [lowerValue_choose (m+1) J L (3*J+25) (by omega),
    upperValue_choose m J L (3*J+25) (by omega)] at hh
  exact hh

end M6ChooseValues



namespace M6EvenProfile
open Finset M6Pascal M6BinomialBounds M6PascalRatio M6DyadicChoose M6ChooseValues

noncomputable def profile (m K Q : ℕ) (a b e : ℤ) : ℚ :=
  baseSurrogate m K+
    2*(∑ q ∈ Icc 1 Q, tailChoose m (q+1) (tailLevel a b e q) K)

abbrev central_C (m : ℕ) : M (2*m) = C m := by
  rw [central_even]
  rfl

abbrev baseline_scaled (m K : ℕ) (hm : 3 ≤ m) (hK : K ≤ 2*m) :
    C m*baseSurrogate m K =
      (∑ j ∈ range (K+1), evenRowExcess m j)+evenRowExcess m K := by
  have hc := ne_of_gt (C_pos m)
  have hi := evenRowExcess_zero_ratio m (by omega)
  change evenRowExcess m 0/C m = -3+2/((m:ℚ)+1) at hi
  have hi' := (div_eq_iff hc).mp hi
  have hinit : 2*evenRowExcess m 0 = C m*(-6+4/((m:ℚ)+1)) := by
    linear_combination 2*hi'
  have ht := baseline_terminal_formula m K hm hK
  have hr :
      C m*(∑ i ∈ range K, (4*R m (1+i) 2+2*R m (1+i) 3)) =
        ∑ i ∈ range K, (4*((2*m-(1+i)).choose (m+(1+i)-2):ℚ)+
          2*((2*m-(1+i)).choose (m+(1+i)-3):ℚ)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    unfold R B
    have m6_nonzero_10_0 := (hc)
    field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
  unfold baseSurrogate
  linear_combination -hinit+hr-ht

abbrev extras_scaled (m K Q : ℕ) (hm : 3 ≤ m) (a b e : ℤ) :
    C m*(∑ q ∈ Icc 1 Q, tailChoose m (q+1) (tailLevel a b e q) K) =
      ∑ j ∈ range (K+1),
        ((∑ q ∈ Icc 1 Q,
          if tailLevel a b e q ≤ j then (2*m-j).choose (m+j+q-2) else 0:ℕ):ℚ) := by
  have hc := ne_of_gt (C_pos m)
  rw [mul_sum]
  unfold tailChoose
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro q hq
  by_cases hlev : tailLevel a b e q ≤ j
  · simp only [if_pos hlev]
    unfold W B
    rw [show m+j+(q+1)-3 = m+j+q-2 by omega]
    have m6_nonzero_11_0 := (hc)
    field_simp (disch := first | assumption | positivity | norm_num only)
  · simp only [if_neg hlev,mul_zero,Nat.cast_zero]

abbrev profile_scaled (m K Q : ℕ) (hm : 2*K+Q+4 ≤ m)
    (a b e : ℤ) (hb : 0 < b) (ha : b < a) (he0 : 0 ≤ e) (heb : e < b)
    (hupper : ∀ j, j ≤ K →
      height a b (cutD m a b e) (2*m-j) ≤ m+j-2+Q) :
    C m*profile m K Q a b e = terminalGap m K a b e+evenRowExcess m K := by
  have hbase := baseline_scaled m K (by omega) (by omega)
  have hextra := extras_scaled m K Q (by omega) a b e
  have hterm : terminalGap m K a b e =
      (∑ j ∈ range (K+1), evenRowExcess m j)+
        2*(∑ j ∈ range (K+1),
          ((∑ q ∈ Icc 1 Q,
            if tailLevel a b e q ≤ j then (2*m-j).choose (m+j+q-2) else 0:ℕ):ℚ)) := by
    unfold terminalGap
    calc
      _ = ∑ j ∈ range (K+1), (evenRowExcess m j+
          2*((∑ q ∈ Icc 1 Q,
            if tailLevel a b e q ≤ j then (2*m-j).choose (m+j+q-2) else 0:ℕ):ℚ)) := by
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        exact terminal_row_profile m j Q (by omega) a b e hb ha he0 heb (hupper j (by omega))
      _ = _ := by rw [sum_add_distrib,← mul_sum]
  unfold profile
  linear_combination hbase+2*hextra-hterm

abbrev profile_frame (m K Q : ℕ) (hK : 1 ≤ K) (hm : 2*K+Q+4 ≤ m)
    (a b e : ℤ) (hb : 0 < b) (ha : b < a) (he0 : 0 ≤ e) (heb : e < b)
    (hupper : ∀ j, j ≤ K →
      height a b (cutD m a b e) (2*m-j) ≤ m+j-2+Q) :
    (2:ℚ)^K*(C m*profile m K Q a b e-totalGap m a b e) ≤ 6*(K:ℚ)*C m ∧
      (2:ℚ)^K*(totalGap m a b e-C m*profile m K Q a b e) ≤
        (2*(m:ℚ)+1)*C m := by
  have ht := cut_truncation m K (by omega) (by omega) a b e hb ha he0
  have hk := evenRowExcess_terminal_bounds m K hK (by omega)
  rw [central_C] at ht hk
  have hp := profile_scaled m K Q hm a b e hb ha he0 heb hupper
  have hp' := congrArg (fun v : ℚ => (2:ℚ)^K*v) hp
  have ho := mul_nonneg (show (0:ℚ) ≤ 2^K by positivity) ht.1
  have hhk := mul_nonneg (show (0:ℚ) ≤ 2^K by positivity) hk.1
  constructor <;> nlinarith only [ht.2,hk.2,hp',ho,hhk]

end M6EvenProfile



namespace M6BaselineEarly
open Finset M6Pascal M6PascalRatio

abbrev first_middle_ratio (m : ℕ) (hm : 3 ≤ m) : R m 1 2 = 1/2 := by
  have hp := down_step (2*m-1) m (by omega)
  rw [show 2*m-1+1 = 2*m by omega] at hp
  push_cast [Nat.cast_sub (by omega : 1 ≤ 2*m)] at hp
  have hr : B (2*m-1) m*(2*(m:ℚ)) = C m*(m:ℚ) := by
    unfold C
    nlinarith only [hp]
  have hm0 : (m:ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hb : 2*B (2*m-1) m = C m := by
    apply (mul_right_inj' hm0).mp
    linear_combination hr
  rw [first_symmetry_two m hm]
  unfold A
  simp only [Nat.add_zero]
  apply (div_eq_iff (ne_of_gt (C_pos m))).mpr
  nlinarith only [hb]

abbrev second_outer_ratio (m : ℕ) (hm : 3 ≤ m) :
    R m 2 2 = ((m:ℚ)-1)/(2*(2*m-1)) := by
  have hp := down_step (2*m-2) m (by omega)
  rw [show 2*m-2+1 = 2*m-1 by omega] at hp
  push_cast [Nat.cast_sub (by omega : 2 ≤ 2*m)] at hp
  have hr : R m 2 2*(2*(m:ℚ)-1) = R m 1 2*((m:ℚ)-1) := by
    rw [first_symmetry_two m hm]
    unfold R A B
    rw [show m+2-2 = m by omega]
    simp only [Nat.add_zero]
    unfold B at hp
    linear_combination (1/C m)*hp
  rw [first_middle_ratio m hm] at hr
  have hd : 2*(2*(m:ℚ)-1) ≠ 0 := by
    have hmQ : (3:ℚ) ≤ m := by exact_mod_cast hm
    linarith
  apply (eq_div_iff hd).mpr
  nlinarith only [hr]

abbrev first_row_weight (m : ℕ) (hm : 3 ≤ m) :
    4*R m 1 2+2*R m 1 3 = 3-2/((m:ℚ)+1) := by
  have hrow := endpoint_row_one m hm
  rw [endpoint_height_one m hm,rowGap_eq_rowExcess (2*m-1) (m-1) (by omega)] at hrow
  have h1 : evenRowExcess m 1 = 0 := by
    unfold evenRowExcess
    rw [show m+1-2 = m-1 by omega]
    exact hrow
  have hrec := evenRowExcess_step m 0 hm (by omega)
  norm_num only [Nat.zero_add,Nat.sub_zero,Nat.add_zero,Nat.reduceAdd] at hrec
  have hc := ne_of_gt (C_pos m)
  have hw : (4*R m 1 2+2*R m 1 3)*C m = -evenRowExcess m 0 := by
    unfold R B
    have m6_nonzero_12_0 := (hc)
    field_simp (disch := first | assumption | positivity | norm_num only)
    nlinarith only [hrec,h1]
  have hn : 4*R m 1 2+2*R m 1 3 = -(evenRowExcess m 0/C m) := by
    rw [← neg_div]
    exact (eq_div_iff hc).mpr hw
  have hi := evenRowExcess_zero_ratio m (by omega)
  change evenRowExcess m 0/C m = -3+2/((m:ℚ)+1) at hi
  rw [hn,hi]
  ring

noncomputable def early (m : ℚ) : ℚ := -3+2/(m+1)+(3*m-2)/(2*m-1)
noncomputable def earlyPoly (m : ℚ) : ℚ := -3/2+7/(4*m)-17/(8*m^2)+31/(16*m^3)

abbrev early_rows (m : ℕ) (hm : 3 ≤ m) :
    -6+4/((m:ℚ)+1)+(∑ i ∈ range 2, (4*R m (1+i) 2+2*R m (1+i) 3)) = early m := by
  norm_num only [sum_range_succ,sum_range_zero,zero_add,add_zero,Nat.reduceAdd]
  rw [first_row_weight m hm,second_outer_ratio m hm,second_central_ratio m hm]
  unfold early
  have hmQ : (3:ℚ) ≤ m := by exact_mod_cast hm
  have m6_nonzero_13_0 := (show (m:ℚ)+1 ≠ 0 by positivity)
  have m6_nonzero_13_1 := (show 2*(m:ℚ)-1 ≠ 0 by linarith)
  field_simp (disch := first | assumption | positivity | norm_num only) <;> ring

abbrev baseSurrogate_split (m K : ℕ) (hm : 3 ≤ m) (hK : 2 ≤ K) :
    baseSurrogate m K = early m+
      ∑ i ∈ range (K-2), (4*R m (3+i) 2+2*R m (3+i) 3) := by
  have hs :
      (∑ i ∈ range K, (4*R m (1+i) 2+2*R m (1+i) 3)) =
        (∑ i ∈ range 2, (4*R m (1+i) 2+2*R m (1+i) 3))+
          ∑ i ∈ range (K-2), (4*R m (3+i) 2+2*R m (3+i) 3) := by
    conv_lhs => rw [show K = 2+(K-2) by omega,sum_range_add]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [show 1+(2+i) = 3+i by omega]
  unfold baseSurrogate
  rw [hs,← add_assoc,early_rows m hm]

abbrev early_taylor (m : ℚ) (hm : 1 ≤ m) : |m^4*(early m-earlyPoly m)| ≤ 3 := by
  have hm0 : m ≠ 0 := by linarith
  have h1p : 0 < m+1 := by linarith
  have h2p : 0 < 2*m-1 := by linarith
  have he : m^4*(early m-earlyPoly m) = -(2*m/(m+1))-(m/(16*(2*m-1))) := by
    unfold early earlyPoly
    have hdN : -1+m*2 ≠ 0 := by linarith
    have hdN' : -1+2*m ≠ 0 := by linarith
    have m6_nonzero_14_0 := (hm0)
    have m6_nonzero_14_1 := (ne_of_gt h1p)
    have m6_nonzero_14_2 := (ne_of_gt h2p)
    field_simp (disch := first | assumption | positivity | norm_num only)
    ring_nf
    have m6_nonzero_15_0 := (hm0)
    have m6_nonzero_15_1 := (hdN)
    have m6_nonzero_15_2 := (hdN')
    field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
  have hb1 : 2*m/(m+1) ≤ 2 := (div_le_iff₀ h1p).mpr (by linarith)
  have hb2 : m/(16*(2*m-1)) ≤ 1 := (div_le_iff₀ (mul_pos (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]) h2p)).mpr (by linarith)
  have hp1 : 0 ≤ 2*m/(m+1) := div_nonneg (by linarith) h1p.le
  have hp2 : 0 ≤ m/(16*(2*m-1)) := div_nonneg (by linarith) (mul_nonneg (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]) h2p.le)
  rw [he]
  exact abs_le.mpr ⟨by linarith only [hb1,hb2],by linarith only [hp1,hp2]⟩

end M6BaselineEarly

namespace M6Third
noncomputable def a (j q : ℚ) : ℚ := j*(1-j)/4-(j+q)*(2*j+q)
noncomputable def log2 (j q : ℚ) : ℚ :=
  -(j-1)*(8*(j+q)^2+8*(j+q)*j+2*j^2-j)/16
noncomputable def log3 (j q : ℚ) : ℚ :=
  -(2*j+q-1)^2*(2*j+q)^2/12-(j+q)^2*(j+q+1)^2/12+j^2*(j-1)^2/96
noncomputable def b (j q : ℚ) : ℚ := log2 j q+(a j q)^2/2
noncomputable def c (j q : ℚ) : ℚ := log3 j q+a j q*log2 j q+(a j q)^3/6
noncomputable def poly (m j q : ℚ) : ℚ := m^3+a j q*m^2+b j q*m+c j q
noncomputable def den (m j q : ℚ) : ℚ := (2*m-j)*(m+j+q+1)
noncomputable def numer (m j q : ℚ) : ℚ := 2*(m-2*j-q)*(m-2*j-q-1)
noncomputable def residual (m j q : ℚ) : ℚ :=
  numer m j q*poly m j q-den m j q*poly m (j+1) q
noncomputable def delta (j : ℚ) : ℚ := 100*((j+6)^8-(j+5)^8)
noncomputable def approx (m j q : ℚ) : ℚ := poly m j q/m^3
noncomputable def fac (m j q : ℚ) : ℚ := numer m j q/den m j q

abbrev den_pos (m j q : ℚ) (hj : 3 ≤ j) (hm : 4*j+20 ≤ m)
    (hq : -3 ≤ q) : 0 < den m j q := by
  unfold den
  apply mul_pos <;> linarith


abbrev cert_minus (m j q : ℚ) (hj : 3 ≤ j) (hm : 4*j+20 ≤ m)
    (hq : q = -3 ∨ q = -2 ∨ q = -1 ∨ q = 0) :
    0 ≤ 384*(delta j*den m j q - m*residual m j q) := by
  let u := j-3
  let v := m-4*j-20
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  rcases hq with rfl | rfl | rfl | rfl

  · have hp : 0 ≤ 10673268*u^9 +
        5176473*u^8*v +
        802341588*u^8 +
        607839*u^7*v^2 +
        348975189*u^7*v +
        26728090752*u^7 +
        36505770*u^6*v^2 +
        10249800624*u^6*v +
        518728074312*u^6 +
        933108846*u^5*v^2 +
        171891110610*u^5*v +
        6468615598164*u^5 +
        13251557040*u^4*v^2 +
        1802221283313*u^4*v +
        53763675521988*u^4 +
        113029047579*u^3*v^2 +
        12099661837377*u^3*v +
        297839409597240*u^3 +
        579096110022*u^2*v^2 +
        50799013434918*u^2*v +
        1060410919978656*u^2 +
        1650165909048*u*v^2 +
        121934268081912*u*v +
        2201581446958080*u +
        2017497972672*v^2 +
        128111121280320*v +
        2030611709978112 := by positivity
    convert hp using 1 <;> dsimp [delta, den, residual, numer, poly, a, b, c, log2, log3, u, v] <;> ring

  · have hp : 0 ≤ 10673268*u^9 +
        5176473*u^8*v +
        804133320*u^8 +
        607839*u^7*v^2 +
        349377450*u^7*v +
        26864887680*u^7 +
        36475152*u^6*v^2 +
        10282519968*u^6*v +
        523006849080*u^6 +
        932833284*u^5*v^2 +
        172799728134*u^5*v +
        6542933784060*u^5 +
        13250503230*u^4*v^2 +
        1815391572963*u^4*v +
        54561907763904*u^4 +
        113026850949*u^3*v^2 +
        12212534762592*u^3*v +
        303310878157008*u^3 +
        579093469026*u^2*v^2 +
        51377931860820*u^2*v +
        1083845954222976*u^2 +
        1650164163624*u*v^2 +
        123584321284800*u*v +
        2258970933804288*u +
        2017497473856*v^2 +
        130128588100800*v +
        2092144912045056 := by positivity
    convert hp using 1 <;> dsimp [delta, den, residual, numer, poly, a, b, c, log2, log3, u, v] <;> ring

  · have hp : 0 ≤ 10673268*u^9 +
        5176473*u^8*v +
        805925052*u^8 +
        607839*u^7*v^2 +
        349779711*u^7*v +
        27000296592*u^7 +
        36444534*u^6*v^2 +
        10314402420*u^6*v +
        527246405592*u^6 +
        932435250*u^5*v^2 +
        173692771302*u^5*v +
        6616834179732*u^5 +
        13248292740*u^4*v^2 +
        1828458524433*u^4*v +
        55357939950540*u^4 +
        113020128039*u^3*v^2 +
        12325061857347*u^3*v +
        308775862162152*u^3 +
        579081645510*u^2*v^2 +
        51956210730306*u^2*v +
        1107269941332000*u^2 +
        1650152755080*u*v^2 +
        125233743108984*u*v +
        2316350141319936*u +
        2017492754688*v^2 +
        132145792257024*v +
        2153674030496256 := by positivity
    convert hp using 1 <;> dsimp [delta, den, residual, numer, poly, a, b, c, log2, log3, u, v] <;> ring

  · have hp : 0 ≤ 10673268*u^9 +
        5176473*u^8*v +
        807716784*u^8 +
        607839*u^7*v^2 +
        350181972*u^7*v +
        27134317488*u^7 +
        36413916*u^6*v^2 +
        10345447980*u^6*v +
        531442334856*u^6 +
        931914744*u^5*v^2 +
        174567504906*u^5*v +
        6690192154044*u^5 +
        13244517330*u^4*v^2 +
        1841371856163*u^4*v +
        56150467117896*u^4 +
        113005159329*u^3*v^2 +
        12436923671682*u^3*v +
        314227820140512*u^3 +
        579047413794*u^2*v^2 +
        52532884652616*u^2*v +
        1130665566163392*u^2 +
        1650109937976*u*v^2 +
        126881094660528*u*v +
        2373695417140992*u +
        2017469877120*v^2 +
        134161872941760*v +
        2215185792061440 := by positivity
    convert hp using 1 <;> dsimp [delta, den, residual, numer, poly, a, b, c, log2, log3, u, v] <;> ring

abbrev cert_plus (m j q : ℚ) (hj : 3 ≤ j) (hm : 4*j+20 ≤ m)
    (hq : q = -3 ∨ q = -2 ∨ q = -1 ∨ q = 0) :
    0 ≤ 384*(delta j*den m j q + m*residual m j q) := by
  let u := j-3
  let v := m-4*j-20
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  rcases hq with rfl | rfl | rfl | rfl

  · have hp : 0 ≤ 10830732*u^9 +
        5268327*u^8*v +
        806464812*u^8 +
        620961*u^7*v^2 +
        350519211*u^7*v +
        26767717248*u^7 +
        36607830*u^6*v^2 +
        10258564176*u^6*v +
        518909813688*u^6 +
        933438354*u^5*v^2 +
        171915916590*u^5*v +
        6469076766636*u^5 +
        13252122960*u^4*v^2 +
        1802260918287*u^4*v +
        53764365898812*u^4 +
        113029602021*u^3*v^2 +
        12099698981823*u^3*v +
        297840030069960*u^3 +
        579096427578*u^2*v^2 +
        50799034104282*u^2*v +
        1060411255688544*u^2 +
        1650166020552*u*v^2 +
        121934275175688*u*v +
        2201581559608320*u +
        2017497995328*v^2 +
        128111122687680*v +
        2030611731813888 := by positivity
    convert hp using 1 <;> dsimp [delta, den, residual, numer, poly, a, b, c, log2, log3, u, v] <;> ring

  · have hp : 0 ≤ 10830732*u^9 +
        5268327*u^8*v +
        808973880*u^8 +
        620961*u^7*v^2 +
        351345750*u^7*v +
        26924296320*u^7 +
        36638448*u^6*v^2 +
        10298958432*u^6*v +
        523393918920*u^6 +
        933713916*u^5*v^2 +
        172873846266*u^5*v +
        6544451150340*u^5 +
        13253176770*u^4*v^2 +
        1815594308637*u^4*v +
        54565701170496*u^4 +
        113031798651*u^3*v^2 +
        12212884706208*u^3*v +
        303317024204592*u^3 +
        579099068574*u^2*v^2 +
        51378308215980*u^2*v +
        1083852255594624*u^2 +
        1650167765976*u*v^2 +
        123584553902400*u*v +
        2258974682502912*u +
        2017498494144*v^2 +
        130128651835200*v +
        2092145906770944 := by positivity
    convert hp using 1 <;> dsimp [delta, den, residual, numer, poly, a, b, c, log2, log3, u, v] <;> ring

  · have hp : 0 ≤ 10830732*u^9 +
        5268327*u^8*v +
        811482948*u^8 +
        620961*u^7*v^2 +
        352172289*u^7*v +
        27082263408*u^7 +
        36669066*u^6*v^2 +
        10340189580*u^6*v +
        527917242408*u^6 +
        934111950*u^5*v^2 +
        173847350298*u^5*v +
        6620243324268*u^5 +
        13255387260*u^4*v^2 +
        1829031037167*u^4*v +
        55369236497460*u^4 +
        113038521561*u^3*v^2 +
        12326416261053*u^3*v +
        308800502893848*u^3 +
        579110892090*u^2*v^2 +
        51958221884094*u^2*v +
        1107304302636000*u^2 +
        1650179174520*u*v^2 +
        125235464007816*u*v +
        2316378084728064*u +
        2017503213312*v^2 +
        132146443646976*v +
        2153684165343744 := by positivity
    convert hp using 1 <;> dsimp [delta, den, residual, numer, poly, a, b, c, log2, log3, u, v] <;> ring

  · have hp : 0 ≤ 10830732*u^9 +
        5268327*u^8*v +
        813992016*u^8 +
        620961*u^7*v^2 +
        352998828*u^7*v +
        27241618512*u^7 +
        36699684*u^6*v^2 +
        10382257620*u^6*v +
        532484193144*u^6 +
        934632456*u^5*v^2 +
        174839163894*u^5*v +
        6696577919556*u^5 +
        13259162670*u^4*v^2 +
        1842621385437*u^4*v +
        56176276843704*u^4 +
        113053490271*u^3*v^2 +
        12440613096318*u^3*v +
        314297007609888*u^3 +
        579145123806*u^2*v^2 +
        52539740499384*u^2*v +
        1130784711955008*u^2 +
        1650221991624*u*v^2 +
        126888444385872*u*v +
        2373815418647808*u +
        2017526090880*v^2 +
        134165358930240*v +
        2215239780802560 := by positivity
    convert hp using 1 <;> dsimp [delta, den, residual, numer, poly, a, b, c, log2, log3, u, v] <;> ring


abbrev scaled_defect (m j q : ℚ) (hj : 3 ≤ j) (hm : 4*j+20 ≤ m)
    (hq : q = -3 ∨ q = -2 ∨ q = -1 ∨ q = 0) :
    |m^4*(fac m j q*approx m j q-approx m (j+1) q)| ≤ delta j := by
  have hq' : -3 ≤ q := by rcases hq with rfl | rfl | rfl | rfl <;> norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  have hd := den_pos m j q hj hm hq'
  have hm0 : m ≠ 0 := by linarith
  have he :
      m^4*(fac m j q*approx m j q-approx m (j+1) q) =
        m*residual m j q/den m j q := by
    unfold fac approx residual
    have m6_nonzero_16_0 := (hm0)
    have m6_nonzero_16_1 := (ne_of_gt hd)
    field_simp (disch := first | assumption | positivity | norm_num only)
    <;> ring
  rw [he,abs_div,abs_of_pos hd]
  apply (div_le_iff₀ hd).mpr
  have hl := cert_minus m j q hj hm hq
  have hh := cert_plus m j q hj hm hq
  apply abs_le.mpr
  constructor <;> linarith





abbrev fac_bounds (m j q : ℚ) (hj : 3 ≤ j) (hm : 4*j+20 ≤ m)
    (hq : q = -3 ∨ q = -2 ∨ q = -1 ∨ q = 0) :
    0 ≤ fac m j q ∧ fac m j q ≤ 1 := by
  have hq0 : -3 ≤ q ∧ q ≤ 0 := by
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,and_self]
  have hd := den_pos m j q hj hm hq0.1
  have hnp : 0 ≤ numer m j q := by
    have h1 : 0 ≤ m-2*j-q := by linarith
    have h2 : 0 ≤ m-2*j-q-1 := by linarith
    unfold numer
    positivity
  refine ⟨div_nonneg hnp hd.le, ?_⟩
  unfold fac
  apply (div_le_one hd).mpr
  have hn : 0 ≤ den m j q-numer m j q := by
    let u := j-3
    let v := m-4*j-20
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    rcases hq with rfl | rfl | rfl | rfl

    · have hp : 0 ≤ 27*u^2 +
        9*u*v +
        308*u +
        13*v +
        389 := by positivity
      convert hp using 1 <;> dsimp [den, numer, u, v] <;> ring

    · have hp : 0 ≤ 27*u^2 +
        9*u*v +
        323*u +
        19*v +
        562 := by positivity
      convert hp using 1 <;> dsimp [den, numer, u, v] <;> ring

    · have hp : 0 ≤ 27*u^2 +
        9*u*v +
        338*u +
        25*v +
        731 := by positivity
      convert hp using 1 <;> dsimp [den, numer, u, v] <;> ring

    · have hp : 0 ≤ 27*u^2 +
        9*u*v +
        353*u +
        31*v +
        896 := by positivity
      convert hp using 1 <;> dsimp [den, numer, u, v] <;> ring


  linarith

abbrev propagate (m j q t : ℚ) (hj : 3 ≤ j) (hm : 4*j+20 ≤ m)
    (hq : q = -3 ∨ q = -2 ∨ q = -1 ∨ q = 0)
    (he : |m^4*(t-approx m j q)| ≤ 100*(j+5)^8) :
    |m^4*(fac m j q*t-approx m (j+1) q)| ≤ 100*(j+6)^8 := by
  have hf := fac_bounds m j q hj hm hq
  have hd := scaled_defect m j q hj hm hq
  have ha : |fac m j q| ≤ 1 := by rw [abs_of_nonneg hf.1]; exact hf.2
  have hh : m^4*(fac m j q*t-approx m (j+1) q) =
      fac m j q*(m^4*(t-approx m j q))+
        m^4*(fac m j q*approx m j q-approx m (j+1) q) := by ring
  have hb : |fac m j q*(m^4*(t-approx m j q))| ≤ 100*(j+5)^8 := by
    calc
      _ = |fac m j q| * |m^4*(t-approx m j q)| := abs_mul _ _
      _ ≤ 1*(100*(j+5)^8) :=
        mul_le_mul ha he (abs_nonneg _) (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat])
      _ = _ := by ring
  have hadd := abs_add_le
    (fac m j q*(m^4*(t-approx m j q)))
    (m^4*(fac m j q*approx m j q-approx m (j+1) q))
  rw [hh]
  unfold delta at hd
  linarith only [hadd,hb,hd]

end M6Third

namespace M6TaylorChoose
open M6PascalRatio M6Third

abbrev initial_error (m : ℚ) (s : ℕ) (hm : 32 ≤ m) (hs : s ≤ 3) :
    |m^4*(initial m s-approx m 3 (-(s:ℚ)))| ≤ 100*(8:ℚ)^8 := by
  have hm0 : m ≠ 0 := by linarith
  have h1 : m+1 ≠ 0 := by linarith
  have h2 : m+2 ≠ 0 := by linarith
  have h3 : m+3 ≠ 0 := by linarith
  have h4 : 2*m-1 ≠ 0 := by linarith
  let d := (2*m-1)*(m+1)*(m+2)*(m+3)
  have hmpos : 0 < m := by linarith
  have hfactor : 0 < 2*m-1 := by linarith
  have h4alt : -1+m*2 ≠ 0 := by linarith
  have hd : 0 < d := by dsimp [d]; positivity
  let x := m-32
  have hx : 0 ≤ x := by dsimp [x]; linarith
  interval_cases s

  · let n := m*(m^3*((m-5)*(m-4)*(m-3)*(2*m-4))-M6Third.poly m 3 (0)*d)

    have he : m^4*(initial m 0-approx m 3 0) = n/d := by
      dsimp [initial,approx,M6Third.poly,a,b,c,log2,log3,n,d]
      norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
      have m6_nonzero_17_0 := (hm0)
      have m6_nonzero_17_1 := (h1)
      have m6_nonzero_17_2 := (h2)
      have m6_nonzero_17_3 := (h3)
      have m6_nonzero_17_4 := (h4)
      have m6_nonzero_17_5 := (h4alt)
      field_simp (disch := first | assumption | positivity | norm_num only)
      ring_nf
      have m6_nonzero_18_0 := (h4alt)
      field_simp (disch := first | assumption | positivity | norm_num only)
      ring

    have hlo : 0 ≤ 384*((100*(8:ℚ)^8)*d - n) := by
      have hp : 0 ≤ 1288487183952*x^4+172013049950688*x^3+8607095457824112*x^2+191315256274434528*x+1593865469883939840 := by positivity
      convert hp using 1 <;> dsimp [n,d,x,M6Third.poly,a,b,c,log2,log3] <;> ring

    have hhi : 0 ≤ 384*((100*(8:ℚ)^8)*d + n) := by
      have hp : 0 ≤ 1288493193648*x^4+172013830458912*x^3+8607133464543888*x^2+191316078681802272*x+1593872142109148160 := by positivity
      convert hp using 1 <;> dsimp [n,d,x,M6Third.poly,a,b,c,log2,log3] <;> ring

    norm_num only [Nat.cast_zero, neg_zero]
    rw [he,abs_div,abs_of_pos hd]
    apply (div_le_iff₀ hd).mpr
    apply abs_le.mpr
    constructor <;> linarith

  · let n := m*(m^3*((m-4)*(m-3)*(m+3)*(2*m-4))-M6Third.poly m 3 (-1)*d)

    have he : m^4*(initial m 1-approx m 3 (-1)) = n/d := by
      dsimp [initial,approx,M6Third.poly,a,b,c,log2,log3,n,d]
      norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
      have m6_nonzero_19_0 := (hm0)
      have m6_nonzero_19_1 := (h1)
      have m6_nonzero_19_2 := (h2)
      have m6_nonzero_19_3 := (h3)
      have m6_nonzero_19_4 := (h4)
      have m6_nonzero_19_5 := (h4alt)
      field_simp (disch := first | assumption | positivity | norm_num only)
      ring_nf
      have m6_nonzero_20_0 := (h4alt)
      field_simp (disch := first | assumption | positivity | norm_num only)
      ring

    have hlo : 0 ≤ 384*((100*(8:ℚ)^8)*d - n) := by
      have hp : 0 ≤ 1288489924944*x^4+172013405539296*x^3+8607112754243184*x^2+191315630142553056*x+1593868499919682560 := by positivity
      convert hp using 1 <;> dsimp [n,d,x,M6Third.poly,a,b,c,log2,log3] <;> ring

    have hhi : 0 ≤ 384*((100*(8:ℚ)^8)*d + n) := by
      have hp : 0 ≤ 1288490452656*x^4+172013474870304*x^3+8607116168124816*x^2+191315704813683744*x+1593869112073405440 := by positivity
      convert hp using 1 <;> dsimp [n,d,x,M6Third.poly,a,b,c,log2,log3] <;> ring

    norm_num only [Nat.cast_zero, neg_zero]
    rw [he,abs_div,abs_of_pos hd]
    apply (div_le_iff₀ hd).mpr
    apply abs_le.mpr
    constructor <;> linarith

  · let n := m*(m^3*((m-3)*(m+2)*(m+3)*(2*m-4))-M6Third.poly m 3 (-2)*d)

    have he : m^4*(initial m 2-approx m 3 (-2)) = n/d := by
      dsimp [initial,approx,M6Third.poly,a,b,c,log2,log3,n,d]
      norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
      have m6_nonzero_21_0 := (hm0)
      have m6_nonzero_21_1 := (h1)
      have m6_nonzero_21_2 := (h2)
      have m6_nonzero_21_3 := (h3)
      have m6_nonzero_21_4 := (h4)
      have m6_nonzero_21_5 := (h4alt)
      field_simp (disch := first | assumption | positivity | norm_num only)
      ring_nf
      have m6_nonzero_22_0 := (h4alt)
      field_simp (disch := first | assumption | positivity | norm_num only)
      ring

    have hlo : 0 ≤ 384*((100*(8:ℚ)^8)*d - n) := by
      have hp : 0 ≤ 1288490182416*x^4+172013439358560*x^3+8607114419144112*x^2+191315666550468192*x+1593868798325099520 := by positivity
      convert hp using 1 <;> dsimp [n,d,x,M6Third.poly,a,b,c,log2,log3] <;> ring

    have hhi : 0 ≤ 384*((100*(8:ℚ)^8)*d + n) := by
      have hp : 0 ≤ 1288490195184*x^4+172013441051040*x^3+8607114503223888*x^2+191315668405768608*x+1593868813667988480 := by positivity
      convert hp using 1 <;> dsimp [n,d,x,M6Third.poly,a,b,c,log2,log3] <;> ring

    norm_num only [Nat.cast_zero, neg_zero]
    rw [he,abs_div,abs_of_pos hd]
    apply (div_le_iff₀ hd).mpr
    apply abs_le.mpr
    constructor <;> linarith

  · let n := m*(m^3*((m+1)*(m+2)*(m+3)*(2*m-4))-M6Third.poly m 3 (-3)*d)

    have he : m^4*(initial m 3-approx m 3 (-3)) = n/d := by
      dsimp [initial,approx,M6Third.poly,a,b,c,log2,log3,n,d]
      norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
      have m6_nonzero_23_0 := (hm0)
      have m6_nonzero_23_1 := (h1)
      have m6_nonzero_23_2 := (h2)
      have m6_nonzero_23_3 := (h3)
      have m6_nonzero_23_4 := (h4)
      have m6_nonzero_23_5 := (h4alt)
      field_simp (disch := first | assumption | positivity | norm_num only)
      ring_nf
      have m6_nonzero_24_0 := (h4alt)
      field_simp (disch := first | assumption | positivity | norm_num only)
      ring

    have hlo : 0 ≤ 384*((100*(8:ℚ)^8)*d - n) := by
      have hp : 0 ≤ 1288490188944*x^4+172013440224096*x^3+8607114462153264*x^2+191315667499749216*x+1593868806177500160 := by positivity
      convert hp using 1 <;> dsimp [n,d,x,M6Third.poly,a,b,c,log2,log3] <;> ring

    have hhi : 0 ≤ 384*((100*(8:ℚ)^8)*d + n) := by
      have hp : 0 ≤ 1288490188656*x^4+172013440185504*x^3+8607114460214736*x^2+191315667456487584*x+1593868805815587840 := by positivity
      convert hp using 1 <;> dsimp [n,d,x,M6Third.poly,a,b,c,log2,log3] <;> ring

    norm_num only [Nat.cast_zero, neg_zero]
    rw [he,abs_div,abs_of_pos hd]
    apply (div_le_iff₀ hd).mpr
    apply abs_le.mpr
    constructor <;> linarith


end M6TaylorChoose


namespace M6TaylorChoose
open M6PascalRatio M6Third

abbrev actual_step (m j s : ℕ) (hj : 3 ≤ j) (hs : s ≤ 3)
    (hm : 4*(j+5) ≤ m) :
    T m (j+1) s = fac m j (-(s:ℚ))*T m j s := by
  have hj' : (3:ℚ) ≤ j := by exact_mod_cast hj
  have hm' : 4*(j:ℚ)+20 ≤ m := by
    have h : (4:ℚ)*(j+5) ≤ m := by exact_mod_cast hm
    linarith
  have hq : -3 ≤ -(s:ℚ) := by
    have h : (s:ℚ) ≤ 3 := by exact_mod_cast hs
    linarith
  have hd := den_pos (m:ℚ) j (-(s:ℚ)) hj' hm' hq
  have hraw : T m (j+1) s*den m j (-(s:ℚ)) =
      numer m j (-(s:ℚ))*T m j s := by
    have h := T_step_scaled m j s hj hs hm
    dsimp [den,numer]
    convert h using 1 <;> ring
  apply (mul_right_inj' (ne_of_gt hd)).mp
  calc
    _ = numer m j (-(s:ℚ))*T m j s := by linear_combination hraw
    _ = _ := by
      unfold fac
      have m6_nonzero_25_0 := (ne_of_gt hd)
      field_simp (disch := first | assumption | positivity | norm_num only)
      <;> ring

abbrev choose_taylor3 (m s : ℕ) (hs : s ≤ 3) :
    ∀ j : ℕ, 3 ≤ j → 4*(j+5) ≤ m →
      |(m:ℚ)^4*(T m j s-approx m j (-(s:ℚ)))| ≤ 100*((j:ℚ)+5)^8 := by
  intro j
  induction j with
  | zero => intro hj; omega
  | succ j ih =>
    intro hj hm
    by_cases hj0 : j < 3
    · have hj2 : j = 2 := by omega
      subst j
      have hm32 : (32:ℚ) ≤ m := by
        exact_mod_cast (show 32 ≤ m by omega)
      have hb := initial_error (m:ℚ) s hm32 hs
      rw [T_initial m s (by omega) hs]
      norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at hb ⊢
      exact hb
    · have hj3 : 3 ≤ j := by omega
      have hi := ih hj3 (by omega)
      have hj' : (3:ℚ) ≤ j := by exact_mod_cast hj3
      have hm' : 4*(j:ℚ)+20 ≤ m := by
        have h : (4:ℚ)*(j+1+5) ≤ m := by exact_mod_cast hm
        linarith
      have hq : -(s:ℚ) = -3 ∨ -(s:ℚ) = -2 ∨ -(s:ℚ) = -1 ∨ -(s:ℚ) = 0 := by
        interval_cases s <;> norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,or_true,or_false,false_or,true_or]
      have hp := propagate (m:ℚ) j (-(s:ℚ)) (T m j s) hj' hm' hq hi
      have hstep := actual_step m j s hj3 hs (by omega)
      rw [← hstep] at hp
      simpa only [Nat.cast_add,Nat.cast_one,
        show ((j:ℚ)+1)+5 = (j:ℚ)+6 by ring] using hp

end M6TaylorChoose

namespace M6Geom
open Finset
noncomputable def pA (t : ℚ) : ℚ := (-27/2)*t^2 + (87/2)*t + -34

noncomputable def qA (t : ℚ) : ℚ := -27*t^2 + 33*t + -62

abbrev relationA (t : ℚ) : pA t = qA t-qA (t+1)/2 := by
  unfold pA qA
  ring

abbrev sumA (N : ℕ) :
    (∑ j ∈ range N, pA ((1+j:ℕ):ℚ)/(2:ℚ)^(1+j)) =
      -28-qA ((1+N:ℕ):ℚ)/2^(1+N) := by
  rw [finite_sum (fun j => pA j) (fun j => qA j)
    (fun j => by simpa only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,Finset.sum_range_zero,Finset.sum_empty,Finset.sum_const_zero,Finset.mem_insert,Finset.mem_Icc,Finset.mem_Ioo,Finset.mem_range,Finset.mem_product,Finset.mem_filter,Finset.mem_erase,Finset.sum_const,Finset.card_range,Nat.card_Icc,nsmul_eq_mul,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] using relationA (j:ℚ))]
  norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,qA]

noncomputable def pB (t : ℚ) : ℚ := (243/16)*t^4 + (-837/8)*t^3 + (4293/16)*t^2 + (-2439/8)*t + 130

noncomputable def qB (t : ℚ) : ℚ := (243/8)*t^4 + (-351/4)*t^3 + (3645/8)*t^2 + (639/4)*t + 818

abbrev relationB (t : ℚ) : pB t = qB t-qB (t+1)/2 := by
  unfold pB qB
  ring

abbrev sumB (N : ℕ) :
    (∑ j ∈ range N, pB ((1+j:ℕ):ℚ)/(2:ℚ)^(1+j)) =
      688-qB ((1+N:ℕ):ℚ)/2^(1+N) := by
  rw [finite_sum (fun j => pB j) (fun j => qB j)
    (fun j => by simpa only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,Finset.sum_range_zero,Finset.sum_empty,Finset.sum_const_zero,Finset.mem_insert,Finset.mem_Icc,Finset.mem_Ioo,Finset.mem_range,Finset.mem_product,Finset.mem_filter,Finset.mem_erase,Finset.sum_const,Finset.card_range,Nat.card_Icc,nsmul_eq_mul,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] using relationB (j:ℚ))]
  norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,qB]

noncomputable def pC (t : ℚ) : ℚ := (-729/64)*t^6 + (8019/64)*t^5 + (-36801/64)*t^4 + (90213/64)*t^3 + (-62307/32)*t^2 + (11493/8)*t + -442

noncomputable def qC (t : ℚ) : ℚ := (-729/32)*t^6 + (3645/32)*t^5 + (-29511/32)*t^4 + (-5961/32)*t^3 + -9189*t^2 + (-154557/8)*t + -30410

abbrev relationC (t : ℚ) : pC t = qC t-qC (t+1)/2 := by
  unfold pC qC
  ring

abbrev sumC (N : ℕ) :
    (∑ j ∈ range N, pC ((1+j:ℕ):ℚ)/(2:ℚ)^(1+j)) =
      -29968-qC ((1+N:ℕ):ℚ)/2^(1+N) := by
  rw [finite_sum (fun j => pC j) (fun j => qC j)
    (fun j => by simpa only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,Finset.sum_range_zero,Finset.sum_empty,Finset.sum_const_zero,Finset.mem_insert,Finset.mem_Icc,Finset.mem_Ioo,Finset.mem_range,Finset.mem_product,Finset.mem_filter,Finset.mem_erase,Finset.sum_const,Finset.card_range,Nat.card_Icc,nsmul_eq_mul,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] using relationC (j:ℚ))]
  norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,qC]

noncomputable def pE (t : ℚ) : ℚ := 1*t^8 + 40*t^7 + 700*t^6 + 7000*t^5 + 43750*t^4 + 175000*t^3 + 437500*t^2 + 625000*t + 390625

noncomputable def qE (t : ℚ) : ℚ := 2*t^8 + 96*t^7 + 2128*t^6 + 28896*t^5 + 267400*t^4 + 1754592*t^3 + 8066128*t^2 + 23873568*t + 34774060

abbrev relationE (t : ℚ) : pE t = qE t-qE (t+1)/2 := by
  unfold pE qE
  ring

abbrev qE_nonneg (t : ℚ) (ht : 0 ≤ t) : 0 ≤ qE t := by
  unfold qE
  positivity


abbrev eighth_bound (L N : ℕ) :
    (∑ j ∈ range N, (((L+j:ℕ):ℚ)+5)^8/(2:ℚ)^(L+j)) ≤ qE L/2^L := by
  have h := finite_upper (fun j => pE j) (fun j => qE j)
    (fun j => by simpa only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,Finset.sum_range_zero,Finset.sum_empty,Finset.sum_const_zero,Finset.mem_insert,Finset.mem_Icc,Finset.mem_Ioo,Finset.mem_range,Finset.mem_product,Finset.mem_filter,Finset.mem_erase,Finset.sum_const,Finset.card_range,Nat.card_Icc,nsmul_eq_mul,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] using relationE (j:ℚ)) L N (qE_nonneg _ (by positivity))
  convert h using 1
  apply sum_congr rfl
  intro j hj
  unfold pE
  congr 1
  ring

end M6Geom

namespace M6TaylorSums
open Finset M6Third M6TaylorChoose M6PascalRatio M6Geom

abbrev abs_sum_range_le (f : ℕ → ℚ) (N : ℕ) :
    |∑ i ∈ range N, f i| ≤ ∑ i ∈ range N, |f i| := by
  induction N with
  | zero => norm_num only [sum_range_zero,abs_zero]
  | succ N ih =>
    rw [sum_range_succ,sum_range_succ]
    exact (abs_add_le _ _).trans (add_le_add ih (le_refl _))

abbrev tail_error (m s J N : ℕ) (hs : s ≤ 3) (hJ : 3 ≤ J)
    (hm : 4*(J+N+5) ≤ m) :
    |(m:ℚ)^4*((∑ i ∈ range N, T m (J+i) s/(2:ℚ)^(J+i))-
      ∑ i ∈ range N, approx m ((J+i:ℕ):ℚ) (-(s:ℚ))/(2:ℚ)^(J+i))| ≤
        100*qE J/(2:ℚ)^J := by
  have he :
      (m:ℚ)^4*((∑ i ∈ range N, T m (J+i) s/(2:ℚ)^(J+i))-
        ∑ i ∈ range N, approx m ((J+i:ℕ):ℚ) (-(s:ℚ))/(2:ℚ)^(J+i)) =
      ∑ i ∈ range N,
        (m:ℚ)^4*(T m (J+i) s-approx m ((J+i:ℕ):ℚ) (-(s:ℚ)))/(2:ℚ)^(J+i) := by
    rw [← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  rw [he]
  calc
    _ ≤ ∑ i ∈ range N,
        |(m:ℚ)^4*(T m (J+i) s-approx m ((J+i:ℕ):ℚ) (-(s:ℚ)))/(2:ℚ)^(J+i)| :=
      abs_sum_range_le _ N
    _ ≤ ∑ i ∈ range N, 100*(((J+i:ℕ):ℚ)+5)^8/(2:ℚ)^(J+i) := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      have hb := choose_taylor3 m s hs (J+i) (by omega) (by omega)
      have hp : (0:ℚ) < 2^(J+i) := by positivity
      rw [abs_div,abs_of_pos hp]
      exact (div_le_div_iff₀ hp hp).mpr (mul_le_mul_of_nonneg_right hb hp.le)
    _ = 100*(∑ i ∈ range N, (((J+i:ℕ):ℚ)+5)^8/(2:ℚ)^(J+i)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (eighth_bound J N)
        (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] : (0:ℚ) ≤ 100)
      simpa only [mul_div_assoc] using h

abbrev weighted_approx (m j : ℚ) (hm : m ≠ 0) :
    4*approx m j (-2)+2*approx m j (-3) =
      6+pA j/m+pB j/m^2+pC j/m^3 := by
  simp only [approx, M6Third.poly, a, b, c, log2, log3, pA, pB, pC]
  have m6_nonzero_26_0 := (hm)
  field_simp (disch := first | assumption | positivity | norm_num only)
  ring

end M6TaylorSums


namespace M6BaselineTaylor
open Finset M6PascalRatio M6Third M6TaylorSums M6Geom M6BaselineEarly

noncomputable def rawTail (m s J N : ℕ) : ℚ := ∑ i ∈ range N, R m (J+i) s
noncomputable def approxTail (m : ℚ) (s J N : ℕ) : ℚ :=
  ∑ i ∈ range N, approx m ((J+i:ℕ):ℚ) (-(s:ℚ))/(2:ℚ)^(J+i)

noncomputable def baselineTerm (m : ℚ) (j : ℕ) : ℚ :=
  (6+pA j/m+pB j/m^2+pC j/m^3)/(2:ℚ)^j

noncomputable def baselineApprox (m : ℚ) (K : ℕ) : ℚ :=
  -6+4*(1/m-1/m^2+1/m^3)+∑ i ∈ range K, baselineTerm m (1+i)

noncomputable def baselinePotential (m t : ℚ) : ℚ := 12+qA t/m+qB t/m^2+qC t/m^3

abbrev R_T (m j s : ℕ) : R m j s = T m j s/(2:ℚ)^j := by
  unfold R T
  have m6_nonzero_27_0 := (ne_of_gt (C_pos m))
  have m6_nonzero_27_1 := (show (2:ℚ)^j ≠ 0 by positivity)
  field_simp (disch := first | assumption | positivity | norm_num only) <;> ring

abbrev rawTail_error (m s J N : ℕ) (hs : s ≤ 3) (hJ : 3 ≤ J)
    (hm : 4*(J+N+5) ≤ m) :
    |(m:ℚ)^4*(rawTail m s J N-approxTail m s J N)| ≤ 100*qE J/(2:ℚ)^J := by
  unfold rawTail approxTail
  simp_rw [R_T]
  exact M6TaylorSums.tail_error m s J N hs hJ hm

abbrev weighted_sum (m : ℚ) (hm : m ≠ 0) (J N : ℕ) :
    (∑ i ∈ range N, baselineTerm m (J+i)) =
      4*approxTail m 2 J N+2*approxTail m 3 J N := by
  unfold approxTail
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  unfold baselineTerm
  rw [← weighted_approx m ((J+i:ℕ):ℚ) hm]
  norm_num only [Nat.cast_ofNat]
  ring

abbrev early_approx (m : ℚ) (hm : m ≠ 0) :
    earlyPoly m =
      -6+4*(1/m-1/m^2+1/m^3)+∑ i ∈ range 2, baselineTerm m (1+i) := by
  unfold earlyPoly baselineTerm
  norm_num only [sum_range_succ,sum_range_zero,zero_add,add_zero,Nat.reduceAdd,
    Nat.cast_ofNat,Nat.cast_one,pA,pB,pC]
  have m6_nonzero_28_0 := (hm)
  field_simp (disch := first | assumption | positivity | norm_num only) <;> ring

abbrev baselineApprox_split (m : ℚ) (hm : m ≠ 0) (K : ℕ) (hK : 2 ≤ K) :
    baselineApprox m K =
      earlyPoly m+4*approxTail m 2 3 (K-2)+2*approxTail m 3 3 (K-2) := by
  have hs : (∑ i ∈ range K, baselineTerm m (1+i)) =
      (∑ i ∈ range 2, baselineTerm m (1+i))+
        ∑ i ∈ range (K-2), baselineTerm m (3+i) := by
    conv_lhs => rw [show K = 2+(K-2) by omega,sum_range_add]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [show 1+(2+i) = 3+i by omega]
  unfold baselineApprox
  rw [hs,← add_assoc,← early_approx m hm,weighted_sum m hm 3 (K-2)]
  ring

abbrev baseline_actual_split (m K : ℕ) (hm : 3 ≤ m) (hK : 2 ≤ K) :
    baseSurrogate m K =
      early m+4*rawTail m 2 3 (K-2)+2*rawTail m 3 3 (K-2) := by
  rw [M6BaselineEarly.baseSurrogate_split m K hm hK]
  unfold rawTail
  simp only [mul_sum,sum_add_distrib]
  ring

abbrev baseline_error (m K : ℕ) (hK : 2 ≤ K) (hm : 4*(K+6) ≤ m) :
    |(m:ℚ)^4*(baseSurrogate m K-baselineApprox m K)| ≤ 21000000000 := by
  have hmQ : (1:ℚ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm0 : (m:ℚ) ≠ 0 := by linarith
  have he := early_taylor (m:ℚ) hmQ
  have h2 := rawTail_error m 2 3 (K-2) (by omega) (by omega) (by omega)
  have h3 := rawTail_error m 3 3 (K-2) (by omega) (by omega) (by omega)
  rw [baseline_actual_split m K (by omega) hK,baselineApprox_split m hm0 K hK]
  let A := (m:ℚ)^4*(early m-earlyPoly m)
  let B := (m:ℚ)^4*(rawTail m 2 3 (K-2)-approxTail m 2 3 (K-2))
  let D := (m:ℚ)^4*(rawTail m 3 3 (K-2)-approxTail m 3 3 (K-2))
  have hid :
      (m:ℚ)^4*((early m+4*rawTail m 2 3 (K-2)+2*rawTail m 3 3 (K-2))-
        (earlyPoly m+4*approxTail m 2 3 (K-2)+2*approxTail m 3 3 (K-2))) = A+4*B+2*D := by
    dsimp [A,B,D]
    ring
  rw [hid]
  have hB : |4*B| ≤ 4*(100*qE 3/(2:ℚ)^3) := by
    rw [abs_mul,abs_of_pos (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] : (0:ℚ) < 4)]
    exact mul_le_mul_of_nonneg_left h2 (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat])
  have hD : |2*D| ≤ 2*(100*qE 3/(2:ℚ)^3) := by
    rw [abs_mul,abs_of_pos (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] : (0:ℚ) < 2)]
    exact mul_le_mul_of_nonneg_left h3 (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat])
  calc
    _ ≤ |A+4*B|+|2*D| := abs_add_le _ _
    _ ≤ (|A|+|4*B|)+|2*D| := add_le_add (abs_add_le _ _) (le_refl _)
    _ ≤ (3+4*(100*qE 3/(2:ℚ)^3))+2*(100*qE 3/(2:ℚ)^3) :=
      add_le_add (add_le_add he hB) hD
    _ ≤ _ := by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,qE]

end M6BaselineTaylor


namespace M6BaselineTaylor
open Finset M6Geom

noncomputable def baselineIdeal (m : ℚ) : ℚ := -24/m+684/m^2-29964/m^3

abbrev baseline_closed (m : ℚ) (hm : m ≠ 0) (K : ℕ) :
    baselineApprox m K = baselineIdeal m-baselinePotential m (K+1)/(2:ℚ)^(K+1) := by
  have h0 := M6Geom.finite_sum (fun _ => (6:ℚ)) (fun _ => (12:ℚ))
    (by intro j; norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]) 1 K
  have hs :
      (∑ i ∈ range K, baselineTerm m (1+i)) =
        (∑ i ∈ range K, (6:ℚ)/(2:ℚ)^(1+i))+
        (∑ i ∈ range K, pA ((1+i:ℕ):ℚ)/(2:ℚ)^(1+i))/m+
        (∑ i ∈ range K, pB ((1+i:ℕ):ℚ)/(2:ℚ)^(1+i))/m^2+
        (∑ i ∈ range K, pC ((1+i:ℕ):ℚ)/(2:ℚ)^(1+i))/m^3 := by
    simp only [div_eq_mul_inv,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    unfold baselineTerm
    ring
  unfold baselineApprox
  rw [hs,h0,sumA,sumB,sumC]
  unfold baselineIdeal baselinePotential
  rw [show 1+K = K+1 by omega]
  simp only [Nat.cast_add,Nat.cast_one,pow_one]
  have m6_nonzero_29_0 := (hm)
  have m6_nonzero_29_1 := (show (2:ℚ)^(K+1) ≠ 0 by positivity)
  field_simp (disch := first | assumption | positivity | norm_num only) <;> ring

end M6BaselineTaylor

namespace M6FirstMoments
open Finset M6Third M6Geom

noncomputable def qA (t : ℚ) : ℚ := (-9/2)*t^2 + (-5/2)*t + -9

noncomputable def qB (t : ℚ) : ℚ := (81/16)*t^4 + (27/8)*t^3 + (975/16)*t^2 + (1133/8)*t + 213

noncomputable def qC (t : ℚ) : ℚ := (-243/64)*t^6 + (-81/64)*t^5 + (-7317/64)*t^4 + (-30883/64)*t^3 + (-17967/8)*t^2 + (-102579/16)*t + -9261

noncomputable def avgA (t : ℚ) : ℚ := (9*t^2+5*t+18)/4
noncomputable def avgB (t : ℚ) : ℚ := (81*t^4+54*t^3+975*t^2+2266*t+3408)/32

abbrev qA_avg (t : ℚ) : qA t = -2*avgA t := by
  unfold qA avgA
  ring

abbrev qB_avg (t : ℚ) : qB t = 2*avgB t := by
  unfold qB avgB
  ring

noncomputable def potential (m t : ℚ) : ℚ := 2+qA t/m+qB t/m^2+qC t/m^3

abbrev approximation_step (m : ℚ) (hm : m ≠ 0) (j : ℕ) :
    approx m j (-1) = potential m j-potential m (j+1)/2 := by
  simp only [approx,M6Third.poly,a,b,c,log2,log3,potential,qA,qB,qC]
  have m6_nonzero_30_0 := (hm)
  field_simp (disch := first | assumption | positivity | norm_num only)
  ring

abbrev approximation_sum (m : ℚ) (hm : m ≠ 0) (J N : ℕ) :
    (∑ i ∈ range N, approx m ((J+i:ℕ):ℚ) (-1)/(2:ℚ)^(J+i)) =
      potential m J/(2:ℚ)^J-potential m (J+N)/(2:ℚ)^(J+N) := by
  simpa only [Nat.cast_add,Nat.cast_one] using
    (M6Geom.finite_sum (fun j => approx m j (-1)) (fun j => potential m j)
      (fun j => by simpa only [Nat.cast_add,Nat.cast_one] using approximation_step m hm j) J N)


abbrev cubic_plus (t : ℚ) (ht : 0 ≤ t) : 0 ≤ 500000*(t+5)^6+qC t := by
  have he : 500000*(t+5)^6+qC t = (31999757/64)*t^6 + (959999919/64)*t^5 + (11999992683/64)*t^4 + (79999969117/64)*t^3 + (37499982033/8)*t^2 + (149999897421/16)*t + 7812490739 := by
    unfold qC
    ring
  rw [he]
  positivity

abbrev cubic_minus (t : ℚ) (ht : 0 ≤ t) : 0 ≤ 500000*(t+5)^6-qC t := by
  have he : 500000*(t+5)^6-qC t = (32000243/64)*t^6 + (960000081/64)*t^5 + (12000007317/64)*t^4 + (80000030883/64)*t^3 + (37500017967/8)*t^2 + (150000102579/16)*t + 7812509261 := by
    unfold qC
    ring
  rw [he]
  positivity

abbrev cubic_abs (t : ℚ) (ht : 0 ≤ t) : |qC t| ≤ 500000*(t+5)^6 := by
  have hp := cubic_plus t ht
  have hn := cubic_minus t ht
  exact abs_le.mpr ⟨by linarith only [hp],by linarith only [hn]⟩

abbrev eighth_budget (t : ℚ) (ht : 0 ≤ t) : M6Geom.qE t ≤ 1000*(t+5)^8 := by
  have he : 1000*(t+5)^8-M6Geom.qE t = 998*t^8 + 39904*t^7 + 697872*t^6 + 6971104*t^5 + 43482600*t^4 + 173245408*t^3 + 429433872*t^2 + 601126432*t + 355850940 := by
    unfold M6Geom.qE
    ring
  have hp : 0 ≤ 998*t^8 + 39904*t^7 + 697872*t^6 + 6971104*t^5 + 43482600*t^4 + 173245408*t^3 + 429433872*t^2 + 601126432*t + 355850940 := by positivity
  rw [← he] at hp
  linarith only [hp]

end M6FirstMoments

namespace M6Geom
open Finset
abbrev filtered_range_tail (f : ℕ → ℚ) (L K : ℕ) :
    (∑ j ∈ range (K+1), if L ≤ j then f j else 0) =
      ∑ i ∈ range (K+1-L), f (L+i) := by
  by_cases hL : L ≤ K+1
  · have hz : (∑ j ∈ range L, if L ≤ j then f j else 0) = 0 := by
      apply sum_eq_zero
      intro j hj
      rw [if_neg (by have hh := mem_range.mp hj; omega : ¬ L ≤ j)]
    conv_lhs => rw [show K+1 = L+(K+1-L) by omega,sum_range_add]
    rw [hz,zero_add]
    apply sum_congr rfl
    intro i hi
    rw [if_pos (by omega : L ≤ L+i)]
  · rw [show K+1-L = 0 by omega,sum_range_zero]
    apply sum_eq_zero
    intro j hj
    rw [if_neg (by have hh := mem_range.mp hj; omega : ¬ L ≤ j)]


end M6Geom

namespace M6FirstTail
open Finset M6PascalRatio M6BaselineTaylor M6FirstMoments M6ChooseValues M6DyadicChoose

noncomputable def firstLead (m : ℚ) (J : ℕ) : ℚ :=
  4/(2:ℚ)^J*(1-avgA J/m+avgB J/m^2)

noncomputable def firstApprox (m : ℚ) (J K : ℕ) : ℚ :=
  2*potential m J/(2:ℚ)^J-2*potential m (K+1)/(2:ℚ)^(K+1)

abbrev first_choose (m J K : ℕ) :
    tailChoose m 2 J K = rawTail m 1 J (K+1-J) := by
  unfold tailChoose rawTail
  have hW (j : ℕ) : W m j 2 = R m j 1 := by
    unfold W R
    congr 2 <;> omega
  simp_rw [hW]
  exact M6Geom.filtered_range_tail _ J K

abbrev first_approx (m : ℚ) (hm : m ≠ 0) (J K : ℕ) (hJK : J ≤ K+1) :
    firstApprox m J K = 2*approxTail m 1 J (K+1-J) := by
  unfold firstApprox approxTail
  norm_num only [Nat.cast_one]
  rw [M6FirstMoments.approximation_sum m hm J (K+1-J),
    show J+(K+1-J) = K+1 by omega]
  have hsumQ : (J:ℚ)+((K+1-J:ℕ):ℚ) = (K:ℚ)+1 := by
    exact_mod_cast (show J+(K+1-J) = K+1 by omega)
  rw [hsumQ]
  ring

abbrev first_scaled_error (m J K : ℕ) (hJ : 3 ≤ J) (hJK : J ≤ K+1)
    (hm : 4*(K+6) ≤ m) :
    |(m:ℚ)^4*(2*tailChoose m 2 J K-firstApprox m J K)| ≤
      200*M6Geom.qE J/(2:ℚ)^J := by
  have hm0 : (m:ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have he := rawTail_error m 1 J (K+1-J) (by omega) hJ (by omega)
  have hid :
      (m:ℚ)^4*(2*tailChoose m 2 J K-firstApprox m J K) =
        2*((m:ℚ)^4*(rawTail m 1 J (K+1-J)-approxTail m 1 J (K+1-J))) := by
    rw [first_choose,first_approx m hm0 J K hJK]
    ring
  rw [hid,abs_mul,abs_of_pos (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] : (0:ℚ) < 2)]
  calc
    _ ≤ 2*(100*M6Geom.qE J/(2:ℚ)^J) :=
      mul_le_mul_of_nonneg_left he (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat])
    _ = _ := by ring

abbrev approximation_expanded (m : ℚ) (hm : m ≠ 0) (J K : ℕ) :
    firstApprox m J K-firstLead m J =
      2*M6FirstMoments.qC J/((2:ℚ)^J*m^3)-
        2*potential m (K+1)/(2:ℚ)^(K+1) := by
  unfold firstApprox firstLead potential
  rw [M6FirstMoments.qA_avg,M6FirstMoments.qB_avg]
  have m6_nonzero_31_0 := (hm)
  have m6_nonzero_31_1 := (show (2:ℚ)^J ≠ 0 by positivity)
  have m6_nonzero_31_2 := (show (2:ℚ)^(K+1) ≠ 0 by positivity)
  field_simp (disch := first | assumption | positivity | norm_num only) <;> ring

abbrev first_error (m J K : ℕ) (hJ : 3 ≤ J) (hJK : J ≤ K+1)
    (hm : 4*(K+6) ≤ m) :
    |2*tailChoose m 2 J K-firstLead m J| ≤
      1000000*((J:ℚ)+5)^6/((2:ℚ)^J*(m:ℚ)^3)+
        200000*((J:ℚ)+5)^8/((2:ℚ)^J*(m:ℚ)^4)+
          2*|potential m (K+1)|/(2:ℚ)^(K+1) := by
  have hmP : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm4 : (0:ℚ) < (m:ℚ)^4 := by positivity
  have hM : (0:ℚ) < 2^J := by positivity
  have hK : (0:ℚ) < 2^(K+1) := by positivity
  have he := first_scaled_error m J K hJ hJK hm
  rw [abs_mul,abs_of_pos hm4] at he
  have hb := M6FirstMoments.eighth_budget (J:ℚ) (by positivity)
  have he' : |2*tailChoose m 2 J K-firstApprox m J K| ≤
      200000*((J:ℚ)+5)^8/((2:ℚ)^J*(m:ℚ)^4) := by
    apply (le_div_iff₀ (mul_pos hM hm4)).mpr
    have hh := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb
        (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] : (0:ℚ) ≤ 200)) hM.le) hM.le
    have heM := mul_le_mul_of_nonneg_right he hM.le
    have hclear : (200*M6Geom.qE J/(2:ℚ)^J)*(2:ℚ)^J = 200*M6Geom.qE J := by
      have m6_nonzero_32_0 := (ne_of_gt hM)
      field_simp (disch := first | assumption | positivity | norm_num only)
    rw [hclear] at heM
    nlinarith only [heM,hb]
  have hc := M6FirstMoments.cubic_abs (J:ℚ) (by positivity)
  have hc' : |2*M6FirstMoments.qC J/((2:ℚ)^J*(m:ℚ)^3)| ≤
      1000000*((J:ℚ)+5)^6/((2:ℚ)^J*(m:ℚ)^3) := by
    rw [abs_div,abs_of_pos (show (0:ℚ) < (2:ℚ)^J*(m:ℚ)^3 by positivity),
      abs_mul,abs_of_pos (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] : (0:ℚ) < 2)]
    exact div_le_div_of_nonneg_right
      (by nlinarith only [hc] : 2*|M6FirstMoments.qC J| ≤ 1000000*((J:ℚ)+5)^6)
      (by positivity)
  have ht :
      |2*potential (m:ℚ) (K+1)/(2:ℚ)^(K+1)| =
        2*|potential (m:ℚ) (K+1)|/(2:ℚ)^(K+1) := by
    rw [abs_div,abs_of_pos hK,abs_mul,abs_of_pos (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] : (0:ℚ) < 2)]
  have hid :
      2*tailChoose m 2 J K-firstLead m J =
        (2*tailChoose m 2 J K-firstApprox m J K)+
          (2*M6FirstMoments.qC J/((2:ℚ)^J*(m:ℚ)^3)-
            2*potential m (K+1)/(2:ℚ)^(K+1)) := by
    rw [← approximation_expanded m (ne_of_gt hmP) J K]
    ring
  rw [hid]
  calc
    _ ≤ |2*tailChoose m 2 J K-firstApprox m J K|+
        |2*M6FirstMoments.qC J/((2:ℚ)^J*(m:ℚ)^3)-
          2*potential m (K+1)/(2:ℚ)^(K+1)| := abs_add_le _ _
    _ ≤ |2*tailChoose m 2 J K-firstApprox m J K|+
        (|2*M6FirstMoments.qC J/((2:ℚ)^J*(m:ℚ)^3)|+
          |2*potential m (K+1)/(2:ℚ)^(K+1)|) :=
      add_le_add (le_refl _) (by simpa only [sub_eq_add_neg,abs_neg] using
        (abs_add_le (2*M6FirstMoments.qC J/((2:ℚ)^J*(m:ℚ)^3))
          (-(2*potential m (K+1)/(2:ℚ)^(K+1)))))
    _ ≤ _ := by rw [ht]; linarith only [he',hc']

end M6FirstTail

namespace M6CoarseFirst
open M6PascalRatio M6DyadicChoose

noncomputable def F (m j : ℚ) : ℚ :=
  2*(m-2*j)*(m-2*j-1)/((2*m-j)*(m+j+1))

abbrev factor_bounds (m j : ℚ) (hj : 0 ≤ j) (hm : 4*j+20 ≤ m) :
    0 ≤ F m j ∧ F m j ≤ 1 ∧ m*(1-F m j) ≤ 9*j+4 := by
  let D := (2*m-j)*(m+j+1)
  let P := 2*(m-2*j)*(m-2*j-1)
  have hm0 : 0 < m := by linarith
  have hD : 0 < D := by
    dsimp [D]
    exact mul_pos (by linarith) (by linarith)
  have hP : 0 ≤ P := by
    dsimp [P]
    exact mul_nonneg (mul_nonneg (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]) (by linarith)) (by linarith)
  have hDP : P ≤ D := by
    dsimp [D,P]
    have hh := mul_nonneg (show 0 ≤ m-4*j by linarith) (show 0 ≤ 9*j+4 by positivity)
    nlinarith only [hh,sq_nonneg j,hj]
  have hD2 : m^2 ≤ D := by
    dsimp [D]
    have hh := mul_nonneg (show 0 ≤ m-j by linarith) (show 0 ≤ m+j by positivity)
    nlinarith only [hh,mul_nonneg hm0.le hj,hm,hj]
  have hloss : m*(D-P) ≤ (9*j+4)*D := by
    have hh := mul_le_mul_of_nonneg_right hD2 (show 0 ≤ 9*j+4 by positivity)
    have hsmall : 0 ≤ m*(9*j^2+5*j) := by positivity
    dsimp [D,P] at *
    nlinarith only [hh,hsmall]
  change 0 ≤ P/D ∧ P/D ≤ 1 ∧ m*(1-P/D) ≤ 9*j+4
  refine ⟨div_nonneg hP hD.le,(div_le_one hD).mpr hDP,?_⟩
  have he : m*(1-P/D) = (m*(D-P))/D := by
    have m6_nonzero_33_0 := (ne_of_gt hD)
    field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
  rw [he]
  exact (div_le_iff₀ hD).mpr hloss

abbrev T_W (m j : ℕ) : T m j 0 = (2:ℚ)^j*W m j 3 := by
  unfold T W
  rw [Nat.sub_zero,show m+j+3-3 = m+j by omega]
  ring

abbrev T_forward (m j : ℕ) (hm : 4*(j+5) ≤ m) :
    T m (j+1) 0 = F m j*T m j 0 := by
  have h := W_step m j 3 (by omega)
  have hd :
      (M6Dyadic.stepDen m j 3:ℚ) = (2*(m:ℚ)-j)*((m:ℚ)+j+1) := by
    unfold M6Dyadic.stepDen
    push_cast [Nat.cast_sub (by omega : j ≤ 2*m),
      Nat.cast_sub (by omega : 2 ≤ m+j+3)]
    ring
  have hn :
      (M6Dyadic.stepNum m j 3:ℚ) = ((m:ℚ)-2*j)*((m:ℚ)-2*j-1) := by
    unfold M6Dyadic.stepNum
    rw [show m+3-(2*j+3) = m-2*j by omega,
      show m+2-(2*j+3) = m-2*j-1 by omega]
    simp only [Nat.cast_mul,Nat.cast_sub (by omega : 2*j ≤ m),
      Nat.cast_sub (by omega : 1 ≤ m-2*j),Nat.cast_ofNat,Nat.cast_one]

  rw [hd,hn] at h
  have hmQ : 4*((j:ℚ)+5) ≤ m := by exact_mod_cast hm
  have hden : (2*(m:ℚ)-j)*((m:ℚ)+j+1) ≠ 0 := by
    apply ne_of_gt
    exact mul_pos (by linarith) (by positivity)
  unfold F
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hden).mpr
  rw [T_W,T_W,pow_succ]
  linear_combination ((2:ℚ)^j*2)*h

abbrev first_order_loss (m j : ℕ) (hm : 4*(j+5) ≤ m) :
    (m:ℚ)*(1-T m j 0) ≤ 5*((j:ℚ)+3)^2 := by
  induction j with
  | zero =>
    have he : T m 0 0 = 1 := by
      unfold T
      simp only [pow_zero,Nat.sub_zero,Nat.add_zero,one_mul]
      change C m/C m = 1
      exact div_self (ne_of_gt (C_pos m))
    rw [he]
    norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,mul_zero]
  | succ j ih =>
    have hi := ih (by omega)
    have hmQ : 4*((j:ℚ)+5) ≤ m := by exact_mod_cast (show 4*(j+5) ≤ m by omega)
    have hf := factor_bounds (m:ℚ) (j:ℚ) (by positivity) (by linarith)
    have ht := T_le_one m j 0 (by omega) (by omega)
    have hp := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1-F (m:ℚ) j by linarith)
    have hpm := mul_le_mul_of_nonneg_left hp (show 0 ≤ (m:ℚ) by positivity)
    have hs := T_forward m j (by omega)
    rw [hs]
    push_cast
    nlinarith only [hi,hpm,hf.2.2,(Nat.cast_nonneg j : (0:ℚ) ≤ j)]

end M6CoarseFirst


namespace M6Geom
open Finset
noncomputable def secondP (t : ℚ) : ℚ := t^2+8*t+18

abbrev second_relation (t : ℚ) : (t+3)^2 = 2*secondP t-secondP (t+1) := by
  unfold secondP
  ring

abbrev second_nonneg (t : ℚ) (ht : 0 ≤ t) : 0 ≤ secondP t := by
  unfold secondP
  positivity

abbrev second_moment_bound (L N : ℕ) :
    (∑ i ∈ range N, (((L+i:ℕ):ℚ)+3)^2/(2:ℚ)^(L+i)) ≤
      2*secondP L/(2:ℚ)^L := by
  apply finite_upper (fun j => ((j:ℚ)+3)^2) (fun j => 2*secondP j)
  · intro j
    push_cast
    rw [second_relation]
    ring
  · exact mul_nonneg (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]) (second_nonneg _ (by positivity))

abbrev second_power_step (L : ℕ) :
    secondP (L+1)/(2:ℚ)^(L+1) ≤ secondP L/(2:ℚ)^L := by
  have hP : secondP ((L:ℚ)+1) ≤ 2*secondP (L:ℚ) := by
    rw [← sub_nonneg]
    unfold secondP
    nlinarith only [sq_nonneg ((L:ℚ)+3)]
  have hp : (0:ℚ) < 2^L := by positivity
  push_cast
  rw [pow_succ]
  apply (div_le_div_iff₀ (mul_pos hp (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat])) hp).mpr
  have hh := mul_le_mul_of_nonneg_right hP hp.le
  nlinarith only [hh]

abbrev second_power_mono (L H : ℕ) (hLH : L ≤ H) :
    secondP H/(2:ℚ)^H ≤ secondP L/(2:ℚ)^L := by
  induction H, hLH using Nat.le_induction with
  | base => exact le_refl _
  | succ H hLH ih => simpa only [Nat.cast_add,Nat.cast_one] using (second_power_step H).trans ih


end M6Geom

namespace M6CoarseFirst
open Finset M6PascalRatio M6Geom

noncomputable def secondTail (m L K : ℕ) : ℚ :=
  2*∑ j ∈ range (K+1), if L ≤ j then T m j 0/(2:ℚ)^j else 0

abbrev secondTail_upper (m L K : ℕ) (hm : 1 ≤ m) :
    secondTail m L K ≤ 4/(2:ℚ)^L := by
  unfold secondTail
  rw [filtered_range_tail]
  have hs :
      (∑ i ∈ range (K+1-L), T m (L+i) 0/(2:ℚ)^(L+i)) ≤
        ∑ i ∈ range (K+1-L), 1/(2:ℚ)^(L+i) := by
    apply sum_le_sum
    intro i hi
    exact div_le_div_of_nonneg_right (T_le_one m (L+i) 0 hm (by omega)) (by positivity)
  have hg := M6Geom.finite_upper (fun _ => (1:ℚ)) (fun _ => (2:ℚ))
    (by intro j; norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]) L (K+1-L) (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat])
  calc
    _ ≤ 2*(∑ i ∈ range (K+1-L), 1/(2:ℚ)^(L+i)) :=
      mul_le_mul_of_nonneg_left hs (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat])
    _ ≤ 2*(2/(2:ℚ)^L) := mul_le_mul_of_nonneg_left hg (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat])
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
abbrev secondTail_loss (m L K : ℕ) (hm : 4*(K+5) ≤ m) :
    (m:ℚ)*(4/(2:ℚ)^L-secondTail m L K) ≤
      20*secondP L/(2:ℚ)^L+2*(m:ℚ)/(2:ℚ)^K := by
  have hm0 : 0 ≤ (m:ℚ) := by positivity
  by_cases hLK : L ≤ K
  · let N := K+1-L
    have hsum := M6Geom.finite_sum (fun _ => (1:ℚ)) (fun _ => (2:ℚ))
      (by intro j; norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]) L N
    have hsum' :
        (∑ i ∈ range N, 1/(2:ℚ)^(L+i)) = 2/(2:ℚ)^L-1/(2:ℚ)^K := by
      rw [hsum,show L+N = K+1 by dsimp [N]; omega,pow_succ]
      ring
    have hloss :
        (m:ℚ)*((∑ i ∈ range N, 1/(2:ℚ)^(L+i))-
          ∑ i ∈ range N, T m (L+i) 0/(2:ℚ)^(L+i)) ≤
            5*(∑ i ∈ range N, (((L+i:ℕ):ℚ)+3)^2/(2:ℚ)^(L+i)) := by
      rw [← sum_sub_distrib,mul_sum,mul_sum]
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      have hh := first_order_loss m (L+i) (by dsimp [N] at hi'; omega)
      have hp : (0:ℚ) < 2^(L+i) := by positivity
      have hb := (div_le_div_iff₀ hp hp).mpr (mul_le_mul_of_nonneg_right hh hp.le)
      convert hb using 1 <;> ring
    have hmom := second_moment_bound L N
    unfold secondTail
    rw [filtered_range_tail]
    change (m:ℚ)*(4/(2:ℚ)^L-2*(∑ i ∈ range N, T m (L+i) 0/(2:ℚ)^(L+i))) ≤ _
    rw [hsum'] at hloss
    have hcom : (m:ℚ)*(2/(2:ℚ)^L-1/(2:ℚ)^K-
        ∑ i ∈ range N, T m (L+i) 0/(2:ℚ)^(L+i)) ≤ 10*secondP L/(2:ℚ)^L := by
      calc
        _ ≤ 5*(∑ i ∈ range N, (((L+i:ℕ):ℚ)+3)^2/(2:ℚ)^(L+i)) := hloss
        _ ≤ 5*(2*secondP L/(2:ℚ)^L) := mul_le_mul_of_nonneg_left hmom (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat])
        _ = _ := by ring
    calc
      _ = 2*((m:ℚ)*(2/(2:ℚ)^L-1/(2:ℚ)^K-
          ∑ i ∈ range N, T m (L+i) 0/(2:ℚ)^(L+i)))+2*(m:ℚ)/(2:ℚ)^K := by ring
      _ ≤ 2*(10*secondP L/(2:ℚ)^L)+2*(m:ℚ)/(2:ℚ)^K :=
        add_le_add (mul_le_mul_of_nonneg_left hcom (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] : (0:ℚ) ≤ 2)) (le_refl _)
      _ = _ := by ring
  · have hzero : secondTail m L K = 0 := by
      unfold secondTail
      rw [filtered_range_tail,show K+1-L = 0 by omega,sum_range_zero,mul_zero]
    have hpow : (2:ℚ)^(K+1) ≤ (2:ℚ)^L := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] : 1 ≤ 2) (show K+1 ≤ L by omega)
    have hpK : (0:ℚ) < 2^K := by positivity
    have hpL : (0:ℚ) < 2^L := by positivity
    have hlead : 4/(2:ℚ)^L ≤ 2/(2:ℚ)^K := by
      apply (div_le_div_iff₀ hpL hpK).mpr
      rw [pow_succ] at hpow
      nlinarith only [hpow]
    have hh := mul_le_mul_of_nonneg_left hlead hm0
    have hpn := second_nonneg (L:ℚ) (by positivity)
    have hhn : (m:ℚ)*(4/(2:ℚ)^L-0) ≤ 2*(m:ℚ)/(2:ℚ)^K := by
      calc
        _ = (m:ℚ)*(4/(2:ℚ)^L) := by ring
        _ ≤ (m:ℚ)*(2/(2:ℚ)^K) := hh
        _ = _ := by ring
    have hadd := div_nonneg (mul_nonneg (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] : (0:ℚ) ≤ 20) hpn) hpL.le
    rw [hzero]
    linarith only [hhn,hadd]

end M6CoarseFirst


namespace M6RowExtras
open Finset M6Pascal M6PascalRatio

abbrev outer_atom (m j k : ℕ) (hj : j ≤ 2*m) (hk : m ≤ k) :
    (2:ℚ)^j*B (2*m-j) k ≤ C m := by
  have hp := outer_power (2*m-j) j k (by omega)
  rw [show 2*m-j+j = 2*m by omega] at hp
  have hn := Nat.choose_le_middle k (2*m)
  rw [show 2*m/2 = m by omega] at hn
  have hq : B (2*m) k ≤ C m := by unfold C B; exact_mod_cast hn
  exact hp.trans hq

abbrev baseline_height_all (m j : ℕ) (hm : 3 ≤ m) (hj : j ≤ 2*m) :
    height 1 1 (3*(m:ℤ)-2) (2*m-j) = min (2*m-j-1) (m+j-2) := by
  unfold height
  simp only [one_mul,Int.ediv_one]
  omega

abbrev height_at_most_two (m j : ℕ) (hm : 3 ≤ m) (hj : j ≤ 2*m)
    (a b e : ℤ) (hb : 0 < b) (hs : a < 2*b) (heb : e < b) :
    height a b (cutD m a b e) (2*m-j) ≤ m+j-2+j := by
  let k := m+j+(j+1)-2
  by_cases hk : k < 2*m-j
  · have hk0 : 0 < k := by dsimp [k]; omega
    have hn : ¬ k ≤ height a b (cutD m a b e) (2*m-j) := by
      intro hh
      have hc := (height_score (2*m-j) k hk0 hk a b (cutD m a b e) hb).mpr hh
      have hc' := (terminal_score m j (j+1) hm hj a b e).mp hc
      have hp := mul_nonneg (show 0 ≤ 2*b-a by omega) (show 0 ≤ (j:ℤ) by positivity)
      push_cast at hc'
      nlinarith only [hc',hp,heb]
    dsimp [k] at hn
    omega
  · have hh := height_le a b (cutD m a b e) (2*m-j)
    dsimp [k] at hk
    omega

abbrev no_extra_before (m j : ℕ) (hm : 3 ≤ m) (hj : j ≤ 2*m)
    (a b e : ℤ) (hb : 0 < b) (ha : b < a) (he0 : 0 ≤ e) (heb : e < b)
    (hbefore : j < tailLevel a b e 1) :
    height a b (cutD m a b e) (2*m-j) = height 1 1 (3*(m:ℤ)-2) (2*m-j) := by
  let r := 2*m-j
  let b0 := m+j-2
  let t0 := height 1 1 (3*(m:ℤ)-2) r
  let t := height a b (cutD m a b e) r
  have hlo : t0 ≤ t := baseline_height_below m r hm (by dsimp [r]; omega)
    a b (cutD m a b e) hb ha (by unfold cutD; omega)
  have hmax := height_le a b (cutD m a b e) r
  by_cases hfull : t0 = r-1
  · change t = t0
    omega
  · have hb0 : t0 = b0 := by
      have he := baseline_height_all m j hm hj
      change t0 = min (r-1) b0 at he
      omega
    have hpart : b0 < r-1 := by
      have ht := height_le 1 1 (3*(m:ℤ)-2) r
      change t0 ≤ r-1 at ht
      omega
    have hno : ¬ b0+1 ≤ t := by
      intro hh
      have hk0 : 0 < b0+1 := by omega
      have hkr : b0+1 < r := by omega
      have hc := (height_score r (b0+1) hk0 hkr a b (cutD m a b e) hb).mpr hh
      have hcol : b0+1 = m+j+1-2 := by dsimp [b0]; omega
      rw [hcol] at hc
      have hs := (terminal_score m j 1 hm hj a b e).mp hc
      have hlev := (M6EvenLevels.level_le_iff (a-b) (b-e) (by omega) (by omega) j).mpr
        (by simpa only [Nat.cast_one,one_mul] using hs)
      have hlev' : tailLevel a b e 1 ≤ j := by
        simpa only [tailLevel,Nat.cast_one,one_mul] using hlev
      omega
    change t = t0
    omega

abbrev row_extra_bound (m j : ℕ) (hm : 3 ≤ m) (hj : j ≤ 2*m)
    (a b e : ℤ) (hb : 0 < b) (ha : b < a) (hs : a < 2*b)
    (he0 : 0 ≤ e) (heb : e < b) :
    (2:ℚ)^j*(rowGap (2*m-j) (height a b (cutD m a b e) (2*m-j))-
      rowGap (2*m-j) (height 1 1 (3*(m:ℤ)-2) (2*m-j))) ≤
        if tailLevel a b e 1 ≤ j then 2*(j:ℚ)*C m else 0 := by
  by_cases hJ : tailLevel a b e 1 ≤ j
  · rw [if_pos hJ]
    have hJ0 : 0 < tailLevel a b e 1 := by
      simpa only [tailLevel,Nat.cast_one,one_mul] using M6EvenLevels.level_pos (a-b) (b-e)
    have hj0 : 1 ≤ j := by omega
    let r := 2*m-j
    let b0 := m+j-2
    let t0 := height 1 1 (3*(m:ℤ)-2) r
    let t := height a b (cutD m a b e) r
    have hlo : t0 ≤ t := baseline_height_below m r hm (by dsimp [r]; omega)
      a b (cutD m a b e) hb ha (by unfold cutD; omega)
    have hmax := height_le a b (cutD m a b e) r
    by_cases hfull : t0 = r-1
    · have he : t = t0 := by omega
      change (2:ℚ)^j*(rowGap r t-rowGap r t0) ≤ _
      rw [he,sub_self,mul_zero]
      exact mul_nonneg (by positivity : 0 ≤ 2*(j:ℚ)) (C_pos m).le
    · have hb0 : t0 = b0 := by
        have he := baseline_height_all m j hm hj
        change t0 = min (r-1) b0 at he
        omega
      have hup : t ≤ b0+j := height_at_most_two m j hm hj a b e hb hs heb
      have hh := rowHead_increment_form r b0 t j (by omega) hup
      have hhQ := congrArg (fun v : ℕ => (v:ℚ)) hh
      norm_num only [Nat.cast_add] at hhQ
      have hsum : (2:ℚ)^j*
          ((∑ q ∈ Icc 1 j, if b0+q ≤ t then r.choose (b0+q) else 0:ℕ):ℚ) ≤
            (j:ℚ)*C m := by
        rw [Nat.cast_sum,mul_sum]
        calc
          _ ≤ ∑ q ∈ Icc 1 j, C m := by
            apply sum_le_sum
            intro q hq
            have hq' := mem_Icc.mp hq
            by_cases hqt : b0+q ≤ t
            · simp only [if_pos hqt]
              exact outer_atom m j (b0+q) hj (by dsimp [b0]; omega)
            · simp only [if_neg hqt,Nat.cast_zero,mul_zero]
              exact (C_pos m).le
          _ = _ := by simp only [Finset.sum_const,Nat.card_Icc,nsmul_eq_mul,Nat.add_sub_cancel,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
      change (2:ℚ)^j*(rowGap r t-rowGap r t0) ≤ _
      rw [hb0]
      unfold rowGap
      have hsum2 := mul_le_mul_of_nonneg_left hsum (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] : (0:ℚ) ≤ 2)
      nlinarith only [hsum2,congrArg (fun v : ℚ => (2:ℚ)^j*v) hhQ]
  · rw [if_neg hJ,no_extra_before m j hm hj a b e hb ha he0 heb (by omega)]
    simp only [sub_self,mul_zero,le_refl]

end M6RowExtras


namespace M6TailEnvelope
open Finset M6Pascal M6PascalRatio M6Dyadic M6ChooseValues M6CoarseFirst M6Geom M6DyadicChoose

abbrev second_choose (m L K : ℕ) :
    secondTail m L K = 2*tailChoose m 3 L K := by
  unfold secondTail tailChoose
  congr 1
  apply sum_congr rfl
  intro j hj
  by_cases hL : L ≤ j
  · simp only [if_pos hL]
    rw [T_W]
    have m6_nonzero_34_0 := (show (2:ℚ)^j ≠ 0 by positivity)
    field_simp (disch := first | assumption | positivity | norm_num only)
  · simp only [if_neg hL]

abbrev second_bounds (m L K : ℕ) (hm : 4*(K+5) ≤ m) :
    2*tailChoose m 3 L K ≤ 4/(2:ℚ)^L ∧
      (m:ℚ)*(4/(2:ℚ)^L-2*tailChoose m 3 L K) ≤
        20*secondP L/(2:ℚ)^L+2*(m:ℚ)/(2:ℚ)^K := by
  rw [← second_choose]
  exact ⟨secondTail_upper m L K (by omega),secondTail_loss m L K hm⟩

abbrev second_loss_level (m J L K : ℕ) (hJ : 1 ≤ J) (hL : 2*J-1 ≤ L)
    (hm : 4*(K+5) ≤ m) :
    4/(2:ℚ)^L-2*tailChoose m 3 L K ≤
      40*(4*(J:ℚ)^2+12*(J:ℚ)+11)/(((2:ℚ)^J)^2*(m:ℚ))+
        2/(2:ℚ)^K := by
  have h := (second_bounds m L K hm).2
  have hP := second_power_mono (2*J-1) L hL
  have hJP : (0:ℚ) < 2^J := by positivity
  have hmP : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hpow : (2:ℚ)^(2*J-1)*2 = ((2:ℚ)^J)^2 := by
    rw [← pow_succ,show 2*J-1+1 = J*2 by omega,pow_mul]
  have hpoly : secondP ((2*J-1:ℕ):ℚ) = 4*(J:ℚ)^2+12*(J:ℚ)+11 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*J)]
    push_cast
    unfold secondP
    ring
  have he : 20*secondP ((2*J-1:ℕ):ℚ)/(2:ℚ)^(2*J-1) =
      40*(4*(J:ℚ)^2+12*(J:ℚ)+11)/((2:ℚ)^J)^2 := by
    rw [hpoly]
    rw [← hpow]
    have m6_nonzero_35_0 := (show (2:ℚ)^(2*J-1) ≠ 0 by positivity)
    field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
  have hp' : 20*secondP L/(2:ℚ)^L ≤
      40*(4*(J:ℚ)^2+12*(J:ℚ)+11)/((2:ℚ)^J)^2 := by
    calc
      _ = 20*(secondP L/(2:ℚ)^L) := by ring
      _ ≤ 20*(secondP ((2*J-1:ℕ):ℚ)/(2:ℚ)^(2*J-1)) :=
        mul_le_mul_of_nonneg_left hP (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat])
      _ = _ := by rw [← mul_div_assoc,he]
  have hcombined :
      4/(2:ℚ)^L-2*tailChoose m 3 L K ≤
        (40*(4*(J:ℚ)^2+12*(J:ℚ)+11)/((2:ℚ)^J)^2+
          2*(m:ℚ)/(2:ℚ)^K)/(m:ℚ) :=
    (le_div_iff₀ hmP).mpr (by nlinarith only [h,hp'])
  have hid :
      (40*(4*(J:ℚ)^2+12*(J:ℚ)+11)/((2:ℚ)^J)^2+
          2*(m:ℚ)/(2:ℚ)^K)/(m:ℚ) =
      40*(4*(J:ℚ)^2+12*(J:ℚ)+11)/(((2:ℚ)^J)^2*(m:ℚ))+2/(2:ℚ)^K := by
    have m6_nonzero_36_0 := (ne_of_gt hmP)
    have m6_nonzero_36_1 := (ne_of_gt hJP)
    have m6_nonzero_36_2 := (show (2:ℚ)^K ≠ 0 by positivity)
    field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
  rw [hid] at hcombined
  exact hcombined

abbrev W_upper (m j p : ℕ) (hj : j ≤ 2*m) (hp : 3 ≤ p) :
    W m j p ≤ 1/(2:ℚ)^j := by
  have h := M6RowExtras.outer_atom m j (m+j+p-3) hj (by omega)
  unfold W
  apply (div_le_div_iff₀ (C_pos m) (by positivity : (0:ℚ) < 2^j)).mpr
  nlinarith only [h]

abbrev tail_upper (m p L S K : ℕ) (hK : K ≤ 2*m) (hp : 3 ≤ p) (hS : S ≤ L) :
    tailChoose m p L K ≤ 2/(2:ℚ)^S := by
  have hs :
      tailChoose m p L K ≤
        ∑ j ∈ range (K+1), if S ≤ j then 1/(2:ℚ)^j else 0 := by
    unfold tailChoose
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    by_cases hL : L ≤ j
    · have hSj : S ≤ j := by omega
      simp only [if_pos hL,if_pos hSj]
      exact W_upper m j p (by omega) hp
    · simp only [if_neg hL]
      split_ifs <;> positivity
  rw [filtered_range_tail] at hs
  exact hs.trans (finite_upper (fun _ => (1:ℚ)) (fun _ => (2:ℚ))
    (by intro j; norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]) S (K+1-S) (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]))

abbrev quotient_bound (J : ℕ) (hJ : 40 ≤ J) : 10*J/(J-1) ≤ 11 := by
  have hd := Nat.div_mul_le_self (10*J) (J-1)
  by_contra! hn
  have hmul := Nat.mul_le_mul_right (J-1) (show 12 ≤ 10*J/(J-1) by omega)
  have he : J-1+1 = J := by omega
  nlinarith only [hd,hmul,he,hJ]

abbrev later_upper (m J L : ℕ) (hJ : 40 ≤ J) (hm : 10*J ≤ 2*m) :
    2*(∑ q ∈ range (10*J/(J-1)+1),
      if 3 ≤ q then tailChoose m (q+1) (laterLevel J L q) (10*J) else 0) ≤
        16*(3*(J:ℚ)-1)/((2:ℚ)^J)^3 := by
  let Q := 10*J/(J-1)
  have hQ : Q ≤ 11 := quotient_bound J hJ
  have hs :
      (∑ q ∈ range (Q+1),
        if 3 ≤ q then tailChoose m (q+1) (laterLevel J L q) (10*J) else 0) ≤
      (Q+1:ℕ)*(2/(2:ℚ)^(3*J-2)) := by
    calc
      _ ≤ ∑ q ∈ range (Q+1), (2:ℚ)/(2:ℚ)^(3*J-2) := by
        apply sum_le_sum
        intro q hq
        by_cases h3 : 3 ≤ q
        · simp only [if_pos h3]
          have hl : 3*J-2 ≤ laterLevel J L q := by
            have hh := Nat.mul_le_mul_right (J-1) h3
            have hj : J-1+1 = J := by omega
            unfold laterLevel
            have hmax := le_max_left (q*(J-1)+1) ((q-1)*L-(q-2)*J-(q-2))
            have he : 3*J-2 = 3*(J-1)+1 := by omega
            rw [he]
            omega
          exact tail_upper m (q+1) (laterLevel J L q) (3*J-2) (10*J)
            hm (by omega) hl
        · simp only [if_neg h3]
          positivity
      _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]
  have hpow : (2:ℚ)^(3*J-2)*4 = ((2:ℚ)^J)^3 := by
    calc
      _ = (2:ℚ)^(3*J-2)*2^2 := by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
      _ = (2:ℚ)^(3*J-2+2) := (pow_add _ _ _).symm
      _ = (2:ℚ)^(J*3) := by congr 1; omega
      _ = _ := pow_mul _ _ _
  have he : 2*((Q+1:ℕ)*(2/(2:ℚ)^(3*J-2))) =
      16*(Q+1:ℕ)/((2:ℚ)^J)^3 := by
    rw [← hpow]
    have m6_nonzero_37_0 := (show (2:ℚ)^(3*J-2) ≠ 0 by positivity)
    field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
  have hQc : ((Q+1:ℕ):ℚ) ≤ 3*(J:ℚ)-1 := by
    have hQQ : (Q:ℚ) ≤ 11 := by exact_mod_cast hQ
    have hJQ : (40:ℚ) ≤ J := by exact_mod_cast hJ
    push_cast
    linarith only [hQQ,hJQ]
  calc
    _ ≤ 2*((Q+1:ℕ)*(2/(2:ℚ)^(3*J-2))) :=
      mul_le_mul_of_nonneg_left hs (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat])
    _ = _ := he
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hQc (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat])) (by positivity)

end M6TailEnvelope

namespace M6PotentialBounds
open M6BaselineTaylor M6FirstMoments
abbrev baseA (t : ℚ) (ht : 0 ≤ t) : |M6Geom.qA t| ≤ 500000*(t+5)^6 := by
  have hplus : 0 ≤ 500000*(t+5)^6+M6Geom.qA t := by
    have he : 500000*(t+5)^6+M6Geom.qA t = 500000*t^6 + 15000000*t^5 + 187500000*t^4 + 1250000000*t^3 + 4687499973*t^2 + 9375000033*t + 7812499938 := by
      unfold M6Geom.qA
      ring
    rw [he]
    positivity
  have hminus : 0 ≤ 500000*(t+5)^6-M6Geom.qA t := by
    have he : 500000*(t+5)^6-M6Geom.qA t = 500000*t^6 + 15000000*t^5 + 187500000*t^4 + 1250000000*t^3 + 4687500027*t^2 + 9374999967*t + 7812500062 := by
      unfold M6Geom.qA
      ring
    rw [he]
    positivity
  exact abs_le.mpr ⟨by linarith only [hplus],by linarith only [hminus]⟩

abbrev baseB (t : ℚ) (ht : 0 ≤ t) : |M6Geom.qB t| ≤ 500000*(t+5)^6 := by
  have hplus : 0 ≤ 500000*(t+5)^6+M6Geom.qB t := by
    have he : 500000*(t+5)^6+M6Geom.qB t = 500000*t^6 + 15000000*t^5 + (1500000243/8)*t^4 + (4999999649/4)*t^3 + (37500003645/8)*t^2 + (37500000639/4)*t + 7812500818 := by
      unfold M6Geom.qB
      ring
    rw [he]
    positivity
  have hminus : 0 ≤ 500000*(t+5)^6-M6Geom.qB t := by
    have he : 500000*(t+5)^6-M6Geom.qB t = 500000*t^6 + 15000000*t^5 + (1499999757/8)*t^4 + (5000000351/4)*t^3 + (37499996355/8)*t^2 + (37499999361/4)*t + 7812499182 := by
      unfold M6Geom.qB
      ring
    rw [he]
    positivity
  exact abs_le.mpr ⟨by linarith only [hplus],by linarith only [hminus]⟩

abbrev baseC (t : ℚ) (ht : 0 ≤ t) : |M6Geom.qC t| ≤ 500000*(t+5)^6 := by
  have hplus : 0 ≤ 500000*(t+5)^6+M6Geom.qC t := by
    have he : 500000*(t+5)^6+M6Geom.qC t = (15999271/32)*t^6 + (480003645/32)*t^5 + (5999970489/32)*t^4 + (39999994039/32)*t^3 + 4687490811*t^2 + (74999845443/8)*t + 7812469590 := by
      unfold M6Geom.qC
      ring
    rw [he]
    positivity
  have hminus : 0 ≤ 500000*(t+5)^6-M6Geom.qC t := by
    have he : 500000*(t+5)^6-M6Geom.qC t = (16000729/32)*t^6 + (479996355/32)*t^5 + (6000029511/32)*t^4 + (40000005961/32)*t^3 + 4687509189*t^2 + (75000154557/8)*t + 7812530410 := by
      unfold M6Geom.qC
      ring
    rw [he]
    positivity
  exact abs_le.mpr ⟨by linarith only [hplus],by linarith only [hminus]⟩

abbrev firstA (t : ℚ) (ht : 0 ≤ t) : |M6FirstMoments.qA t| ≤ 500000*(t+5)^6 := by
  have hplus : 0 ≤ 500000*(t+5)^6+M6FirstMoments.qA t := by
    have he : 500000*(t+5)^6+M6FirstMoments.qA t = 500000*t^6 + 15000000*t^5 + 187500000*t^4 + 1250000000*t^3 + (9374999991/2)*t^2 + (18749999995/2)*t + 7812499991 := by
      unfold M6FirstMoments.qA
      ring
    rw [he]
    positivity
  have hminus : 0 ≤ 500000*(t+5)^6-M6FirstMoments.qA t := by
    have he : 500000*(t+5)^6-M6FirstMoments.qA t = 500000*t^6 + 15000000*t^5 + 187500000*t^4 + 1250000000*t^3 + (9375000009/2)*t^2 + (18750000005/2)*t + 7812500009 := by
      unfold M6FirstMoments.qA
      ring
    rw [he]
    positivity
  exact abs_le.mpr ⟨by linarith only [hplus],by linarith only [hminus]⟩

abbrev firstB (t : ℚ) (ht : 0 ≤ t) : |M6FirstMoments.qB t| ≤ 500000*(t+5)^6 := by
  have hplus : 0 ≤ 500000*(t+5)^6+M6FirstMoments.qB t := by
    have he : 500000*(t+5)^6+M6FirstMoments.qB t = 500000*t^6 + 15000000*t^5 + (3000000081/16)*t^4 + (10000000027/8)*t^3 + (75000000975/16)*t^2 + (75000001133/8)*t + 7812500213 := by
      unfold M6FirstMoments.qB
      ring
    rw [he]
    positivity
  have hminus : 0 ≤ 500000*(t+5)^6-M6FirstMoments.qB t := by
    have he : 500000*(t+5)^6-M6FirstMoments.qB t = 500000*t^6 + 15000000*t^5 + (2999999919/16)*t^4 + (9999999973/8)*t^3 + (74999999025/16)*t^2 + (74999998867/8)*t + 7812499787 := by
      unfold M6FirstMoments.qB
      ring
    rw [he]
    positivity
  exact abs_le.mpr ⟨by linarith only [hplus],by linarith only [hminus]⟩


abbrev div_abs_bound (x H d : ℚ) (hd : 1 ≤ d) (hH : 0 ≤ H) (hx : |x| ≤ H) :
    |x/d| ≤ H := by
  have hd0 : 0 < d := by linarith
  rw [abs_div,abs_of_pos hd0]
  apply (div_le_iff₀ hd0).mpr
  have hh := mul_nonneg hH (show 0 ≤ d-1 by linarith)
  nlinarith only [hh,hx]

abbrev combined (c x y z m t : ℚ) (hm : 1 ≤ m) (ht : 0 ≤ t)
    (hc : |c| ≤ 12) (hx : |x| ≤ 500000*(t+5)^6)
    (hy : |y| ≤ 500000*(t+5)^6) (hz : |z| ≤ 500000*(t+5)^6) :
    |c+x/m+y/m^2+z/m^3| ≤ 2000000*(t+5)^6 := by
  have hm2 : 1 ≤ m^2 := by nlinarith only [sq_nonneg (m-1),hm]
  have hm3 : 1 ≤ m^3 := by
    have hh := mul_le_mul hm2 hm (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]) (by positivity)
    nlinarith only [hh]
  have hT : 1 ≤ (t+5)^6 := by
    have hh := le_self_pow₀ (show 1 ≤ t+5 by linarith) (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] : (6:ℕ) ≠ 0)
    linarith only [hh,ht]
  have hX := div_abs_bound x (500000*(t+5)^6) m hm (by positivity) hx
  have hY := div_abs_bound y (500000*(t+5)^6) (m^2) hm2 (by positivity) hy
  have hZ := div_abs_bound z (500000*(t+5)^6) (m^3) hm3 (by positivity) hz
  have hsum : |c+x/m+y/m^2+z/m^3| ≤ |c|+|x/m|+|y/m^2|+|z/m^3| := by
    calc
      _ ≤ |c+x/m+y/m^2|+|z/m^3| := abs_add_le _ _
      _ ≤ (|c+x/m|+|y/m^2|)+|z/m^3| :=
        add_le_add (abs_add_le _ _) (le_refl _)
      _ ≤ (|c|+|x/m|+|y/m^2|)+|z/m^3| :=
        add_le_add (add_le_add (abs_add_le _ _) (le_refl _)) (le_refl _)
  linarith only [hsum,hc,hX,hY,hZ,hT]

abbrev baseline_bound (m t : ℚ) (hm : 1 ≤ m) (ht : 0 ≤ t) :
    |baselinePotential m t| ≤ 2000000*(t+5)^6 := by
  exact combined 12 _ _ _ m t hm ht (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]) (baseA t ht) (baseB t ht) (baseC t ht)

abbrev first_bound (m t : ℚ) (hm : 1 ≤ m) (ht : 0 ≤ t) :
    |potential m t| ≤ 2000000*(t+5)^6 := by
  exact combined 2 _ _ _ m t hm ht (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]) (firstA t ht) (firstB t ht)
    (M6FirstMoments.cubic_abs t ht)

end M6PotentialBounds

namespace M6CombinedError
open Finset M6PascalRatio M6BaselineTaylor M6FirstMoments M6FirstTail M6ChooseValues M6PotentialBounds

noncomputable def coreError (m : ℚ) (J : ℕ) : ℚ :=
  21000000000/m^4+1000000*((J:ℚ)+5)^6/((2:ℚ)^J*m^3)+
    200000*((J:ℚ)+5)^8/((2:ℚ)^J*m^4)

abbrev baseline_unscaled (m K : ℕ) (hK : 2 ≤ K) (hm : 4*(K+6) ≤ m) :
    |baseSurrogate m K-baselineIdeal m| ≤
      21000000000/(m:ℚ)^4+
        |baselinePotential m (K+1)|/(2:ℚ)^(K+1) := by
  have hmP : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm4 : (0:ℚ) < (m:ℚ)^4 := by positivity
  have hP : (0:ℚ) < 2^(K+1) := by positivity
  have he := baseline_error m K hK hm
  rw [abs_mul,abs_of_pos hm4] at he
  have he' : |baseSurrogate m K-baselineApprox m K| ≤ 21000000000/(m:ℚ)^4 :=
    (le_div_iff₀ hm4).mpr (by nlinarith only [he])
  have hid : baseSurrogate m K-baselineIdeal m =
      (baseSurrogate m K-baselineApprox m K)-
        baselinePotential m (K+1)/(2:ℚ)^(K+1) := by
    rw [baseline_closed m (ne_of_gt hmP) K]
    ring
  rw [hid]
  calc
    _ ≤ |baseSurrogate m K-baselineApprox m K|+
        |baselinePotential m (K+1)/(2:ℚ)^(K+1)| := by
      simpa only [sub_eq_add_neg,abs_neg] using
        abs_add_le (baseSurrogate m K-baselineApprox m K)
          (-(baselinePotential m (K+1)/(2:ℚ)^(K+1)))
    _ ≤ _ := by
      rw [abs_div,abs_of_pos hP]
      exact add_le_add he' (le_refl _)

abbrev endpoint_bound (m K : ℕ) (hm : 1 ≤ m) :
    (|baselinePotential m (K+1)|+2*|potential m (K+1)|)/(2:ℚ)^(K+1) ≤
      1000000000*((K:ℚ)+5)^8/(2:ℚ)^K := by
  have hmQ : (1:ℚ) ≤ m := by exact_mod_cast hm
  have hb := baseline_bound (m:ℚ) ((K+1:ℕ):ℚ) hmQ (by positivity)
  have hf := first_bound (m:ℚ) ((K+1:ℕ):ℚ) hmQ (by positivity)
  simp only [Nat.cast_add,Nat.cast_one] at hb hf
  have hX : (1:ℚ) ≤ (K:ℚ)+5 := by exact_mod_cast (show 1 ≤ K+5 by omega)
  have hpow := pow_le_pow_left₀ (show (0:ℚ) ≤ (K:ℚ)+6 by positivity)
    (show (K:ℚ)+6 ≤ 2*((K:ℚ)+5) by linarith only [hX]) 6
  have hsq : 1 ≤ ((K:ℚ)+5)^2 := by
    nlinarith only [sq_nonneg ((K:ℚ)+5-1),hX]
  have hprod := mul_nonneg (show (0:ℚ) ≤ ((K:ℚ)+5)^6 by positivity)
    (show 0 ≤ ((K:ℚ)+5)^2-1 by linarith only [hsq])
  have h68 : ((K:ℚ)+5)^6 ≤ ((K:ℚ)+5)^8 := by
    nlinarith only [hprod]
  have hn : |baselinePotential m (K+1)|+2*|potential m (K+1)| ≤
      2000000000*((K:ℚ)+5)^8 := by
    have hb' : |baselinePotential m (K+1)| ≤ 2000000*((K:ℚ)+6)^6 := by
      calc
        _ ≤ 2000000*((K:ℚ)+1+5)^6 := hb
        _ = _ := by ring
    have hf' : |potential m (K+1)| ≤ 2000000*((K:ℚ)+6)^6 := by
      calc
        _ ≤ 2000000*((K:ℚ)+1+5)^6 := hf
        _ = _ := by ring
    have hp' : ((K:ℚ)+6)^6 ≤ 64*((K:ℚ)+5)^6 := by
      calc
        _ ≤ (2*((K:ℚ)+5))^6 := hpow
        _ = _ := by ring
    calc
      _ ≤ 6000000*((K:ℚ)+6)^6 := by linarith only [hb',hf']
      _ ≤ 384000000*((K:ℚ)+5)^6 := by nlinarith only [hp']
      _ ≤ 384000000*((K:ℚ)+5)^8 := mul_le_mul_of_nonneg_left h68 (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat])
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]) (by positivity)
  rw [pow_succ]
  calc
    _ ≤ (2000000000*((K:ℚ)+5)^8)/((2:ℚ)^K*2) :=
      div_le_div_of_nonneg_right hn (by positivity)
    _ = _ := by ring

abbrev combined_error (m J K : ℕ) (hJ : 3 ≤ J) (hJK : J ≤ K+1)
    (hK : 2 ≤ K) (hm : 4*(K+6) ≤ m) :
    |baseSurrogate m K+2*tailChoose m 2 J K-
      (baselineIdeal m+firstLead m J)| ≤
        coreError m J+1000000000*((K:ℚ)+5)^8/(2:ℚ)^K := by
  have hb := baseline_unscaled m K hK hm
  have hf := first_error m J K hJ hJK hm
  have he := endpoint_bound m K (by omega)
  have htriangle :
      |baseSurrogate m K+2*tailChoose m 2 J K-(baselineIdeal m+firstLead m J)| ≤
        |baseSurrogate m K-baselineIdeal m|+|2*tailChoose m 2 J K-firstLead m J| := by
    convert abs_add_le (baseSurrogate m K-baselineIdeal m)
      (2*tailChoose m 2 J K-firstLead m J) using 1 <;> congr 1 <;> ring
  unfold coreError
  have he' :
      |baselinePotential m (K+1)|/(2:ℚ)^(K+1)+
        2*|potential m (K+1)|/(2:ℚ)^(K+1) ≤
          1000000000*((K:ℚ)+5)^8/(2:ℚ)^K := by
    convert he using 1 <;> ring
  linarith only [htriangle,hb,hf,he']

end M6CombinedError

namespace M6ScalarRoot
noncomputable def avgA (J : ℚ) : ℚ := (9*J^2+5*J+18)/4
noncomputable def avgB (J : ℚ) : ℚ := (81*J^4+54*J^3+975*J^2+2266*J+3408)/32
noncomputable def center (J : ℚ) : ℚ := (J-3)*(9*J+32)/4

noncomputable def idealPoly (J M D m : ℚ) : ℚ :=
 M^3*(-24*m^3+684*m^2-29964*m)+4*M^2*(m^4-avgA J*m^3+avgB J*m^2)+(2/3)*D*M*m^4

noncomputable def errorPoly (J M m : ℚ) : ℚ :=
 30000000000*M^3+1000000*(J+5)^6*M^2*m+100000000000*(J+5)^8*M^2

noncomputable def positivePoly (J M D y : ℚ) : ℚ :=
 let m := 6*M+center J-D+y;
 idealPoly J M D m-errorPoly J M m-40*(4*J^2+12*J+11)*M*m^3

noncomputable def negativePoly (J M D u : ℚ) : ℚ :=
 let m := 6*M+center J-D-1/8-u;
 -idealPoly J M D m-errorPoly J M m-16*(3*J-1)*m^4



end M6ScalarRoot

namespace M6ScalarRoot

noncomputable def ideal (J M D m : ℚ) : ℚ :=
  -24/m+684/m^2-29964/m^3+
    4/M*(1-avgA J/m+avgB J/m^2)+(2/3)*D/M^2

noncomputable def remainder (J M m : ℚ) : ℚ :=
  30000000000/m^4+1000000*(J+5)^6/(M*m^3)+100000000000*(J+5)^8/(M*m^4)

noncomputable def secondLoss (J M m : ℚ) : ℚ := 40*(4*J^2+12*J+11)/(M^2*m)
noncomputable def laterAllowance (J M : ℚ) : ℚ := 16*(3*J-1)/M^3

abbrev positive_general
    (hpos : ∀ x t D y : ℚ, 0 ≤ x → 0 ≤ t → 0 ≤ D → D ≤ 12 → 0 ≤ y →
      0 < positivePoly (x+40) (1000*(x+45)^4+t) D y)
    (J M D y : ℚ) (hJ : 40 ≤ J) (hM : 1000*(J+5)^4 ≤ M)
    (hD : 0 ≤ D) (hD1 : D ≤ 12) (hy : 0 ≤ y) :
    0 < positivePoly J M D y := by
  let x := J-40
  let t := M-1000*(J+5)^4
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have heJ : J = x+40 := by dsimp [x]; ring
  have heM : M = 1000*(x+45)^4+t := by dsimp [x,t]; ring
  rw [heJ,heM]
  exact hpos x t D y hx ht hD hD1 hy

abbrev negative_general
    (hneg : ∀ x t D u : ℚ, 0 ≤ x → 0 ≤ t → 0 ≤ D → D ≤ 12 →
      0 ≤ u → u ≤ 7/8 → 0 < negativePoly (x+40) (1000*(x+45)^4+t) D u)
    (J M D u : ℚ) (hJ : 40 ≤ J) (hM : 1000*(J+5)^4 ≤ M)
    (hD : 0 ≤ D) (hD1 : D ≤ 12) (hu : 0 ≤ u) (hu1 : u ≤ 7/8) :
    0 < negativePoly J M D u := by
  let x := J-40
  let t := M-1000*(J+5)^4
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have heJ : J = x+40 := by dsimp [x]; ring
  have heM : M = 1000*(x+45)^4+t := by dsimp [x,t]; ring
  rw [heJ,heM]
  exact hneg x t D u hx ht hD hD1 hu hu1

abbrev positive_value
    (hpos : ∀ x t D y : ℚ, 0 ≤ x → 0 ≤ t → 0 ≤ D → D ≤ 12 → 0 ≤ y →
      0 < positivePoly (x+40) (1000*(x+45)^4+t) D y)
    (J M D m : ℚ) (hJ : 40 ≤ J) (hM : 1000*(J+5)^4 ≤ M)
    (hD : 0 ≤ D) (hD1 : D ≤ 12) (hMP : 0 < M) (hmP : 0 < m)
    (hm : 6*M+center J-D ≤ m) :
    0 < ideal J M D m-remainder J M m-secondLoss J M m := by
  let y := m-(6*M+center J-D)
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hp := positive_general hpos J M D y hJ hM hD hD1 hy
  have hmy : 6*M+center J-D+y = m := by dsimp [y]; ring
  have he :
      positivePoly J M D y =
        M^3*m^4*(ideal J M D m-remainder J M m-secondLoss J M m) := by
    unfold positivePoly
    rw [hmy]
    unfold idealPoly errorPoly ideal remainder secondLoss
    have m6_nonzero_38_0 := (ne_of_gt hMP)
    have m6_nonzero_38_1 := (ne_of_gt hmP)
    field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
  rw [he] at hp
  by_contra! hn
  have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ M^3*m^4 by positivity) hn
  linarith only [hp,hh]

abbrev negative_value
    (hneg : ∀ x t D u : ℚ, 0 ≤ x → 0 ≤ t → 0 ≤ D → D ≤ 12 →
      0 ≤ u → u ≤ 7/8 → 0 < negativePoly (x+40) (1000*(x+45)^4+t) D u)
    (J M D m : ℚ) (hJ : 40 ≤ J) (hM : 1000*(J+5)^4 ≤ M)
    (hD : 0 ≤ D) (hD1 : D ≤ 12) (hMP : 0 < M) (hmP : 0 < m)
    (hmlo : 6*M+center J-D-1 ≤ m) (hmhi : m ≤ 6*M+center J-D-1/8) :
    ideal J M D m+remainder J M m+laterAllowance J M < 0 := by
  let u := 6*M+center J-D-1/8-m
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : u ≤ 7/8 := by dsimp [u]; linarith
  have hp := negative_general hneg J M D u hJ hM hD hD1 hu hu1
  have hmu : 6*M+center J-D-1/8-u = m := by dsimp [u]; ring
  have he :
      negativePoly J M D u =
        -(M^3*m^4)*(ideal J M D m+remainder J M m+laterAllowance J M) := by
    unfold negativePoly
    rw [hmu]
    unfold idealPoly errorPoly ideal remainder laterAllowance
    have m6_nonzero_39_0 := (ne_of_gt hMP)
    have m6_nonzero_39_1 := (ne_of_gt hmP)
    field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
  rw [he] at hp
  by_contra! hn
  have hh := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (show 0 ≤ M^3*m^4 by positivity)) hn
  linarith only [hp,hh]

abbrev exponential_bound (J : ℕ) (hJ : 40 ≤ J) :
    1000*((J:ℚ)+5)^4 ≤ (2:ℚ)^J := by
  induction J, hJ using Nat.le_induction with
  | base => norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  | succ J hJ ih =>
    let x := (J:ℚ)+5
    have hx : 45 ≤ x := by dsimp [x]; exact_mod_cast (show 45 ≤ J+5 by omega)
    have hs : (x+1)^4 ≤ 2*x^4 := by
      let z := x-6
      have hz : 0 ≤ z := by dsimp [z]; linarith
      have hp : 0 ≤ z^4+20*z^3+138*z^2+356*z+191 := by positivity
      have he : 2*x^4-(x+1)^4 = z^4+20*z^3+138*z^2+356*z+191 := by dsimp [z]; ring
      linarith only [hp,he]
    have hi : 1000*x^4 ≤ (2:ℚ)^J := ih
    calc
      _ = 1000*(x+1)^4 := by dsimp [x]; push_cast; ring
      _ ≤ 2*(1000*x^4) := by nlinarith only [hs]
      _ ≤ 2*(2:ℚ)^J := mul_le_mul_of_nonneg_left hi (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat])
      _ = _ := by rw [pow_succ]; ring

end M6ScalarRoot


namespace M6ScalarRoot

abbrev center_bounds (J : ℚ) (hJ : 40 ≤ J) :
    13 ≤ center J ∧ center J+1 ≤ 1000*(J+5)^4 := by
  constructor
  · unfold center
    nlinarith only [sq_nonneg (J-40),hJ]
  · have hJ0 : 0 ≤ J := by linarith
    have hp : 0 ≤ 1000*J^4+20000*J^3+(599991/4)*J^2+(1999995/4)*J+625023 := by
      positivity
    have he : 1000*(J+5)^4-(center J+1) =
        1000*J^4+20000*J^3+(599991/4)*J^2+(1999995/4)*J+625023 := by
      unfold center
      ring
    linarith only [hp,he]

abbrev mass_lower (J M : ℚ) (hJ : 40 ≤ J) (hM : 1000*(J+5)^4 ≤ M) :
    10000 ≤ M ∧ J ≤ M := by
  have hx : 1 ≤ J+5 := by linarith
  have hp : J+5 ≤ (J+5)^4 := le_self_pow₀ hx (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] : (4:ℕ) ≠ 0)
  have hh : 1000*(J+5) ≤ M := by nlinarith only [hp,hM]
  exact ⟨by linarith only [hh,hJ],by linarith only [hh,hJ]⟩

abbrev point_bounds (J M D m : ℚ) (hJ : 40 ≤ J) (hM : 1000*(J+5)^4 ≤ M)
    (hD : 0 ≤ D) (hD1 : D ≤ 12)
    (hmlo : 6*M+center J-D-1 ≤ m) (hmhi : m ≤ 6*M+center J-D+1) :
    0 < M ∧ 6*M ≤ m ∧ m ≤ 7*M := by
  have hc := center_bounds J hJ
  have hb := mass_lower J M hJ hM
  exact ⟨by linarith only [hb.1],
    by linarith only [hc.1,hD1,hmlo],by linarith only [hc.2,hM,hD,hmhi]⟩

abbrev geometric_cushion (J M m : ℚ) (hJ : 40 ≤ J)
    (hM : 1000*(J+5)^4 ≤ M) (hm0 : 0 ≤ m) (hm : m ≤ 7*M) :
    (2*m+60*J+1000000000*(10*J+5)^8+100)*m^4 ≤ M^10 := by
  let X := J+5
  have hX : 0 ≤ X := by dsimp [X]; linarith
  have hb := mass_lower J M hJ hM
  have hMP : 0 < M := by linarith only [hb.1]
  have hMsq : 1000000*X^8 ≤ M^2 := by
    have hh := pow_le_pow_left₀ (show 0 ≤ 1000*X^4 by positivity) hM 2
    nlinarith only [hh]
  have hK : 0 ≤ 10*J+5 := by linarith
  have hKP : 10*J+5 ≤ 10*X := by dsimp [X]; linarith
  have hK8 := pow_le_pow_left₀ hK hKP 8
  have hlarge : 1000000000*(10*J+5)^8 ≤ 100000000000*M^2 := by
    calc
      _ ≤ 1000000000*(10*X)^8 := mul_le_mul_of_nonneg_left hK8 (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat])
      _ = 100000000000000000*X^8 := by ring
      _ ≤ _ := by nlinarith only [hMsq]
  have hMself : M ≤ M^2 := by
    have hh := mul_nonneg (show 0 ≤ M-1 by linarith only [hb.1]) hMP.le
    nlinarith only [hh]
  have hn : 2*m+60*J+1000000000*(10*J+5)^8+100 ≤ 1000000000000*M^2 := by
    nlinarith only [hlarge,hm,hb.1,hb.2,hMself]
  have hm4 := pow_le_pow_left₀ hm0 hm 4
  have hprod := mul_le_mul hn hm4 (show 0 ≤ m^4 by positivity)
    (show 0 ≤ 1000000000000*M^2 by positivity)
  have hM4 : (10000:ℚ)^4 ≤ M^4 := pow_le_pow_left₀ (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]) hb.1 4
  have hlast := mul_le_mul_of_nonneg_right hM4 (show 0 ≤ M^6 by positivity)
  calc
    _ ≤ 1000000000000*M^2*(7*M)^4 := hprod
    _ = 2401000000000000*M^6 := by ring
    _ ≤ 10000000000000000*M^6 :=
      mul_le_mul_of_nonneg_right (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]) (show 0 ≤ M^6 by positivity)
    _ ≤ _ := by norm_num only at hlast; nlinarith only [hlast]

end M6ScalarRoot


namespace M6ScalarRoot

noncomputable def dyadicCorrection (J L : ℕ) : ℚ := 12/(2:ℚ)^(L+1-2*J)

abbrev correction_bounds (J L : ℕ) :
    0 ≤ dyadicCorrection J L ∧ dyadicCorrection J L ≤ 12 := by
  have hp : (1:ℚ) ≤ 2^(L+1-2*J) := by
    induction L+1-2*J with
    | zero => norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
    | succ n ih => rw [pow_succ]; linarith only [ih]
  unfold dyadicCorrection
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith only [hp])⟩

abbrev correction_value (J L : ℕ) (hJ : 1 ≤ J) (hL : 2*J-1 ≤ L) :
    4/(2:ℚ)^L = (2/3)*dyadicCorrection J L/((2:ℚ)^J)^2 := by
  have hpow : (2:ℚ)^L*2 = ((2:ℚ)^J)^2*(2:ℚ)^(L+1-2*J) := by
    calc
      _ = (2:ℚ)^(L+1) := (pow_succ _ _).symm
      _ = (2:ℚ)^(J*2+(L+1-2*J)) := by congr 1; omega
      _ = _ := by rw [pow_add,pow_mul]
  unfold dyadicCorrection
  have m6_nonzero_40_0 := (show (2:ℚ)^L ≠ 0 by positivity)
  have m6_nonzero_40_1 := (show (2:ℚ)^J ≠ 0 by positivity)
  have m6_nonzero_40_2 := (show (2:ℚ)^(L+1-2*J) ≠ 0 by positivity)
  field_simp (disch := first | assumption | positivity | norm_num only)
  nlinarith only [hpow]

abbrev integer_bracket (J k : ℕ)
    (hx : (152:ℚ) ≤ 6*(2:ℚ)^J+center J-12/(2:ℚ)^k) :
    ∃ n : ℕ, 151 ≤ n ∧
      6*(2:ℚ)^J+center J-12/(2:ℚ)^k-1 ≤ (n:ℚ) ∧
      (n:ℚ) ≤ 6*(2:ℚ)^J+center J-12/(2:ℚ)^k-1/8 ∧
      6*(2:ℚ)^J+center J-12/(2:ℚ)^k ≤ (n+1:ℕ) ∧
      ((n+1:ℕ):ℚ) ≤ 6*(2:ℚ)^J+center J-12/(2:ℚ)^k+1 := by
  let x := 6*(2:ℚ)^J+center J-12/(2:ℚ)^k
  let N := Nat.ceil x
  have hle : x ≤ (N:ℚ) := Nat.le_ceil x
  have hlt : (N:ℚ) < x+1 := Nat.ceil_lt_add_one (show 0 ≤ x by dsimp [x]; linarith only [hx])
  have hN : 1 ≤ N := by
    by_contra! hh
    have hz : N = 0 := by omega
    rw [hz,Nat.cast_zero] at hle
    dsimp [x] at hle
    linarith only [hle,hx]
  let n := N-1
  have hne : n+1 = N := by dsimp [n]; omega
  have he : (n:ℚ)+1 = (N:ℚ) := by exact_mod_cast hne
  have hnlo : x-1 ≤ (n:ℚ) := by linarith only [hle,he]
  have hnhi : (n:ℚ) < x := by linarith only [hlt,he]
  have hn : 151 ≤ n := by
    have hq : (151:ℚ) ≤ n := by dsimp [x] at hnlo; linarith only [hnlo,hx]
    exact_mod_cast hq
  have hgrid := M6EvenArithmetic.root_window J k (n:ℤ)
  change ¬ (x-1/8 < (n:ℚ) ∧ (n:ℚ) < x) at hgrid
  have hgap : (n:ℚ) ≤ x-1/8 := by
    by_contra! hh
    exact hgrid ⟨hh,hnhi⟩
  refine ⟨n,hn,hnlo,hgap,?_,?_⟩
  · rw [hne]
    exact hle
  · rw [hne]
    exact hlt.le

end M6ScalarRoot

namespace M6UniformEnvelope
open Finset M6PascalRatio M6ChooseValues M6BaselineTaylor M6FirstTail M6CombinedError
  M6ScalarRoot M6TailEnvelope

abbrev core_budget (m : ℚ) (J : ℕ) (hm : 0 < m) :
    coreError m J+1/m^4 ≤ remainder J ((2:ℚ)^J) m := by
  have he :
      remainder J ((2:ℚ)^J) m-(coreError m J+1/m^4) =
        8999999999/m^4+99999800000*((J:ℚ)+5)^8/((2:ℚ)^J*m^4) := by
    unfold remainder coreError
    ring
  rw [← sub_nonneg,he]
  positivity

abbrev geometric_budget (m J : ℕ) (hJ : 40 ≤ J)
    (hmhi : (m:ℚ) ≤ 7*(2:ℚ)^J) (hmP : 0 < m) :
    (2*(m:ℚ)+6*((10*J:ℕ):ℚ)+1000000000*(((10*J:ℕ):ℚ)+5)^8+100)/(2:ℚ)^(10*J) ≤
      1/(m:ℚ)^4 := by
  have hJQ : (40:ℚ) ≤ J := by exact_mod_cast hJ
  have hM := exponential_bound J hJ
  have hmQ : (0:ℚ) < m := by exact_mod_cast hmP
  have hc := geometric_cushion (J:ℚ) ((2:ℚ)^J) (m:ℚ) hJQ hM hmQ.le hmhi
  have hpow : (2:ℚ)^(10*J) = ((2:ℚ)^J)^10 := by
    rw [← pow_mul]
    congr 1
    omega
  apply (div_le_div_iff₀ (by positivity : (0:ℚ) < 2^(10*J))
    (by positivity : (0:ℚ) < (m:ℚ)^4)).mpr
  rw [hpow,one_mul]
  calc
    _ = (2*(m:ℚ)+60*(J:ℚ)+1000000000*(10*(J:ℚ)+5)^8+100)*(m:ℚ)^4 := by
      simp only [Nat.cast_mul,Nat.cast_ofNat]
      ring
    _ ≤ _ := hc

abbrev uniform_envelopes (m J L : ℕ) (hJ : 40 ≤ J) (hL : 2*J-1 ≤ L)
    (hm : 4*(10*J+6) ≤ m) (hmhi : (m:ℚ) ≤ 7*(2:ℚ)^J) :
    ideal J ((2:ℚ)^J) (dyadicCorrection J L) m-
        remainder J ((2:ℚ)^J) m-secondLoss J ((2:ℚ)^J) m ≤
      lowerChoose m J L (10*J)-6*((10*J:ℕ):ℚ)/(2:ℚ)^(10*J) ∧
    upperChoose m J L (10*J)+(2*(m:ℚ)+1)/(2:ℚ)^(10*J) ≤
      ideal J ((2:ℚ)^J) (dyadicCorrection J L) m+
        remainder J ((2:ℚ)^J) m+laterAllowance J ((2:ℚ)^J) := by
  have hmP : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hC := combined_error m J (10*J) (by omega) (by omega) (by omega) hm
  have hCL := (abs_le.mp hC).1
  have hCU := (abs_le.mp hC).2
  have hS := second_loss_level m J L (10*J) (by omega) hL (by omega)
  change 4/(2:ℚ)^L-2*tailChoose m 3 L (10*J) ≤
    secondLoss J ((2:ℚ)^J) m+2/(2:ℚ)^(10*J) at hS
  have hSU := (second_bounds m L (10*J) (by omega)).1
  have hLater := later_upper m J L hJ (by omega)
  change 2*(∑ q ∈ range (10*J/(J-1)+1),
      if 3 ≤ q then tailChoose m (q+1) (M6Dyadic.laterLevel J L q) (10*J) else 0) ≤
        laterAllowance J ((2:ℚ)^J) at hLater
  have hcore := core_budget (m:ℚ) J hmP
  have hg := geometric_budget m J hJ hmhi (by omega)
  have hgl :
      1000000000*(((10*J:ℕ):ℚ)+5)^8/(2:ℚ)^(10*J)+
        6*((10*J:ℕ):ℚ)/(2:ℚ)^(10*J)+2/(2:ℚ)^(10*J) ≤ 1/(m:ℚ)^4 := by
    calc
      _ = (1000000000*(((10*J:ℕ):ℚ)+5)^8+6*((10*J:ℕ):ℚ)+2)/(2:ℚ)^(10*J) := by ring
      _ ≤ (2*(m:ℚ)+6*((10*J:ℕ):ℚ)+1000000000*(((10*J:ℕ):ℚ)+5)^8+100)/(2:ℚ)^(10*J) :=
        div_le_div_of_nonneg_right (by linarith only [(Nat.cast_nonneg m : (0:ℚ) ≤ m)]) (by positivity)
      _ ≤ _ := hg
  have hgu :
      1000000000*(((10*J:ℕ):ℚ)+5)^8/(2:ℚ)^(10*J)+
        (2*(m:ℚ)+1)/(2:ℚ)^(10*J) ≤ 1/(m:ℚ)^4 := by
    calc
      _ = (1000000000*(((10*J:ℕ):ℚ)+5)^8+(2*(m:ℚ)+1))/(2:ℚ)^(10*J) := by ring
      _ ≤ (2*(m:ℚ)+6*((10*J:ℕ):ℚ)+1000000000*(((10*J:ℕ):ℚ)+5)^8+100)/(2:ℚ)^(10*J) :=
        div_le_div_of_nonneg_right (by linarith only [(Nat.cast_nonneg (10*J) : (0:ℚ) ≤ (10*J:ℕ))]) (by positivity)
      _ ≤ _ := hg
  have hI : ideal J ((2:ℚ)^J) (dyadicCorrection J L) m =
      baselineIdeal m+firstLead m J+4/(2:ℚ)^L := by
    unfold ideal baselineIdeal firstLead
    rw [correction_value J L (by omega) hL]
    rfl
  constructor
  · rw [hI]
    unfold lowerChoose
    linarith only [hCL,hS,hgl,hcore]
  · rw [hI]
    unfold upperChoose lowerChoose
    linarith only [hCU,hSU,hLater,hgu,hcore]

end M6UniformEnvelope

namespace M6ProfileEnvelope
open Finset M6Pascal M6PascalRatio M6Dyadic M6ChooseValues M6EvenProfile

abbrev tail_antitone (m p S L K : ℕ) (hSL : S ≤ L) :
    tailChoose m p L K ≤ tailChoose m p S K := by
  unfold tailChoose
  apply sum_le_sum
  intro j hj
  by_cases hL : L ≤ j
  · have hS : S ≤ j := by omega
    simp only [if_pos hL,if_pos hS,le_refl]
  · simp only [if_neg hL]
    by_cases hS : S ≤ j
    · simp only [if_pos hS]
      exact W_nonneg m j p
    · simp only [if_neg hS,le_refl]

abbrev tail_cap (m p L K : ℕ) :
    tailChoose m p (min L (K+1)) K = tailChoose m p L K := by
  unfold tailChoose
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  by_cases hL : L ≤ j
  · have hc : min L (K+1) ≤ j := by omega
    simp only [if_pos hL,if_pos hc]
  · have hc : ¬ min L (K+1) ≤ j := by omega
    simp only [if_neg hL,if_neg hc]

abbrev sum_Icc_two (f : ℕ → ℚ) (Q : ℕ) (hQ : 2 ≤ Q) :
    (∑ q ∈ Icc 1 Q, f q) = f 1+f 2+(∑ q ∈ Icc 3 Q, f q) := by
  have hs1 : Icc 1 Q = insert 1 (Icc 2 Q) := by
    ext q
    simp only [mem_Icc,mem_insert]
    omega
  have hs2 : Icc 2 Q = insert 2 (Icc 3 Q) := by
    ext q
    simp only [mem_Icc,mem_insert]
    omega
  rw [hs1,sum_insert (by simp only [Finset.mem_Icc,mem_Icc]; omega),hs2,sum_insert (by simp only [Finset.mem_Icc,mem_Icc]; omega)]
  ring

abbrev sum_from_three (f : ℕ → ℚ) (Q : ℕ) :
    (∑ q ∈ Icc 3 Q, f q) = ∑ q ∈ range (Q+1), if 3 ≤ q then f q else 0 := by
  have hs : (range (Q+1)).filter (fun q => 3 ≤ q) = Icc 3 Q := by
    ext q
    simp only [mem_filter,mem_range,mem_Icc]
    omega
  rw [← sum_filter,hs]

abbrev lower_profile (m K Q : ℕ) (hQ : 2 ≤ Q) (a b e : ℤ) :
    lowerChoose m (tailLevel a b e 1) (min (tailLevel a b e 2) (K+1)) K ≤
      profile m K Q a b e := by
  have hs := sum_Icc_two (fun q => tailChoose m (q+1) (tailLevel a b e q) K) Q hQ
  have hn : 0 ≤ ∑ q ∈ Icc 3 Q, tailChoose m (q+1) (tailLevel a b e q) K := by
    apply sum_nonneg
    intro q hq
    exact tailChoose_nonneg _ _ _ _
  unfold lowerChoose profile
  rw [tail_cap,hs]
  norm_num only [Nat.reduceAdd]
  linarith only [hn]

abbrev earliest_level (K q : ℕ) (hq : 3 ≤ q) (a b e : ℤ)
    (hb : 0 < b) (ha : b < a) (he0 : 0 ≤ e) (heb : e < b) :
    laterLevel (tailLevel a b e 1) (min (tailLevel a b e 2) (K+1)) q ≤
      tailLevel a b e q := by
  have hfirst := tailLevel_lower a b e hb ha he0 heb q (by omega)
  have hsecond := M6EvenLevels.all_second_lower b (a-b) e (by omega) he0 heb q (by omega)
  have hs :
      (q-1)*tailLevel a b e 2 ≤
        tailLevel a b e q+(q-2)*tailLevel a b e 1+(q-2) := by
    simpa only [tailLevel,Nat.cast_one,Nat.cast_ofNat,one_mul] using hsecond
  have hmin := Nat.mul_le_mul_left (q-1) (Nat.min_le_left (tailLevel a b e 2) (K+1))
  have hsub :
      (q-1)*min (tailLevel a b e 2) (K+1)-(q-2)*tailLevel a b e 1-(q-2) ≤
        tailLevel a b e q := by omega
  unfold laterLevel
  exact max_le hfirst hsub

abbrev upper_profile (m K : ℕ) (a b e : ℤ)
    (hb : 0 < b) (ha : b < a) (he0 : 0 ≤ e) (heb : e < b)
    (hQ : 2 ≤ K/(tailLevel a b e 1-1)) :
    profile m K (K/(tailLevel a b e 1-1)) a b e ≤
      upperChoose m (tailLevel a b e 1) (min (tailLevel a b e 2) (K+1)) K := by
  let Q := K/(tailLevel a b e 1-1)
  have hs := sum_Icc_two (fun q => tailChoose m (q+1) (tailLevel a b e q) K) Q hQ
  have hr :
      (∑ q ∈ range (Q+1),
        if 3 ≤ q then tailChoose m (q+1) (tailLevel a b e q) K else 0) ≤
      ∑ q ∈ range (Q+1),
        if 3 ≤ q then tailChoose m (q+1)
          (laterLevel (tailLevel a b e 1) (min (tailLevel a b e 2) (K+1)) q) K else 0 := by
    apply sum_le_sum
    intro q hq
    by_cases hq3 : 3 ≤ q
    · simp only [if_pos hq3]
      exact tail_antitone m (q+1) _ _ K (earliest_level K q hq3 a b e hb ha he0 heb)
    · simp only [if_neg hq3,le_refl]
  unfold profile upperChoose lowerChoose
  rw [hs,sum_from_three,tail_cap]
  norm_num only [Nat.reduceAdd]
  dsimp only [Q] at hr
  linarith only [hr]

noncomputable def oneChoose (m K : ℕ) : ℚ := baseSurrogate m K+2*tailChoose m 2 4 K

abbrev small_lower (m K Q : ℕ) (hQ : 2 ≤ Q) (a b e : ℤ)
    (hJ : tailLevel a b e 1 ≤ 4) :
    oneChoose m K ≤ profile m K Q a b e := by
  have hl := lower_profile m K Q hQ a b e
  have ht := tail_antitone m 2 (tailLevel a b e 1) 4 K hJ
  have hn := tailChoose_nonneg m 3 (min (tailLevel a b e 2) (K+1)) K
  unfold oneChoose lowerChoose at *
  linarith only [hl,ht,hn]

end M6ProfileEnvelope


namespace M6ProfileEnvelope
open M6Pascal M6PascalRatio M6EvenProfile
abbrev balanced_frame (m K Q : ℕ) (hK : 1 ≤ K) (hm : 2*K+Q+4 ≤ m)
    (a b e : ℤ) (hb : 0 < b) (ha : b < a) (he0 : 0 ≤ e) (heb : e < b)
    (hupper : ∀ j, j ≤ K →
      height a b (cutD m a b e) (2*m-j) ≤ m+j-2+Q)
    (hbal : totalGap m a b e = 0) :
    -(2*(m:ℚ)+1)/(2:ℚ)^K ≤ profile m K Q a b e ∧
      profile m K Q a b e ≤ 6*(K:ℚ)/(2:ℚ)^K := by
  have hf := profile_frame m K Q hK hm a b e hb ha he0 heb hupper
  rw [hbal] at hf
  have hP : (0:ℚ) < 2^K := by positivity
  have hC := C_pos m
  constructor
  · apply (div_le_iff₀ hP).mpr
    apply (mul_le_mul_iff_of_pos_right hC).mp
    nlinarith only [hf.2]
  · apply (le_div_iff₀ hP).mpr
    apply (mul_le_mul_iff_of_pos_right hC).mp
    nlinarith only [hf.1]


end M6ProfileEnvelope

namespace M6ProfileEnvelope
open Finset M6Pascal M6PascalRatio M6Dyadic M6ChooseValues M6EvenProfile

abbrev quotient_two (K J : ℕ) (hJ : 2 ≤ J) (hK : 2*(J-1) ≤ K) :
    2 ≤ K/(J-1) := by
  have hr := Nat.mod_lt K (by omega : 0 < J-1)
  have he := Nat.mod_add_div K (J-1)
  by_contra! hn
  have hh := Nat.mul_le_mul_right (J-1) (show K/(J-1) ≤ 1 by omega)
  nlinarith only [hr,he,hh,hK]

abbrev bracket_not_balanced (m K n : ℕ) (hm : 151 ≤ m) (hn : 151 ≤ n)
    (hK : 4 ≤ K) (a b e : ℤ) (hb : 0 < b) (ha : b < a)
    (he0 : 0 ≤ e) (heb : e < b) (hJ : 2 ≤ tailLevel a b e 1)
    (hQ : 2 ≤ K/(tailLevel a b e 1-1))
    (hsize : 2*K+K/(tailLevel a b e 1-1)+4 ≤ m)
    (hpos : 6*(K:ℚ)/(2:ℚ)^K <
      lowerChoose (n+1) (tailLevel a b e 1) (min (tailLevel a b e 2) (K+1)) K)
    (hneg : upperChoose n (tailLevel a b e 1) (min (tailLevel a b e 2) (K+1)) K <
      -(2*(n:ℚ)+1)/(2:ℚ)^K) :
    totalGap m a b e ≠ 0 := by
  intro hbal
  have hu : ∀ j, j ≤ K →
      height a b (cutD m a b e) (2*m-j) ≤
        m+j-2+K/(tailLevel a b e 1-1) := by
    intro j hj
    exact terminal_height_upper m j K hj a b e hb ha he0 heb hJ hsize
  have hf := balanced_frame m K (K/(tailLevel a b e 1-1))
    (by omega) hsize a b e hb ha he0 heb hu hbal
  have hPL := lower_profile m K (K/(tailLevel a b e 1-1)) hQ a b e
  have hPU := upper_profile m K a b e hb ha he0 heb hQ
  by_cases hmn : m ≤ n
  · have hmono := upperChoose_mono m n (tailLevel a b e 1)
      (min (tailLevel a b e 2) (K+1)) K hm hmn (by omega) hK
    have hmnQ : (m:ℚ) ≤ n := by exact_mod_cast hmn
    have hcut : -(2*(n:ℚ)+1)/(2:ℚ)^K ≤ -(2*(m:ℚ)+1)/(2:ℚ)^K :=
      div_le_div_of_nonneg_right (by linarith only [hmnQ]) (by positivity)
    linarith only [hf.1,hPU,hmono,hneg,hcut]
  · have hnm : n+1 ≤ m := by omega
    have hmono := lowerChoose_mono (n+1) m (tailLevel a b e 1)
      (min (tailLevel a b e 2) (K+1)) K (by omega) hnm (by omega) hK
    linarith only [hf.2,hPL,hmono,hpos]

abbrev ordinary_not_balanced (m n : ℕ) (hm : 151 ≤ m) (hn : 151 ≤ n)
    (a b e : ℤ) (hb : 0 < b) (ha : b < a) (he0 : 0 ≤ e) (heb : e < b)
    (hJ : 5 ≤ tailLevel a b e 1)
    (hsize : 2*(3*tailLevel a b e 1+25)+
      (3*tailLevel a b e 1+25)/(tailLevel a b e 1-1)+4 ≤ m)
    (heval : 2*((3*tailLevel a b e 1+25)+1)+
      (3*tailLevel a b e 1+25)/(tailLevel a b e 1-1)+8 ≤ n)
    (hcert : finiteSign (tailLevel a b e 1)
      (min (tailLevel a b e 2) (3*tailLevel a b e 1+26)) n) :
    totalGap m a b e ≠ 0 := by
  let J := tailLevel a b e 1
  let K := 3*J+25
  have hQ : 2 ≤ K/(J-1) := quotient_two K J (by dsimp [J]; omega) (by dsimp [K]; omega)
  have hh := finiteSign_choose J (min (tailLevel a b e 2) (K+1)) n hcert heval
  exact bracket_not_balanced m K n hm hn (by dsimp [K]; omega) a b e hb ha he0 heb
    (by omega) hQ hsize hh.1 hh.2

end M6ProfileEnvelope

namespace M6LargeBranch
open Finset M6Pascal M6PascalRatio M6Dyadic M6ChooseValues M6EvenProfile
  M6ScalarRoot M6UniformEnvelope M6ProfileEnvelope

abbrev large_brackets
  (hpos : ∀ x t D y : ℚ, 0 ≤ x → 0 ≤ t → 0 ≤ D → D ≤ 12 → 0 ≤ y →
    0 < positivePoly (x+40) (1000*(x+45)^4+t) D y)
  (hneg : ∀ x t D u : ℚ, 0 ≤ x → 0 ≤ t → 0 ≤ D → D ≤ 12 →
    0 ≤ u → u ≤ 7/8 → 0 < negativePoly (x+40) (1000*(x+45)^4+t) D u)
    (J L : ℕ) (hJ : 40 ≤ J) (hL : 2*J-1 ≤ L) :
    ∃ n : ℕ, 151 ≤ n ∧
      6*((10*J:ℕ):ℚ)/(2:ℚ)^(10*J) < lowerChoose (n+1) J L (10*J) ∧
      upperChoose n J L (10*J) < -(2*(n:ℚ)+1)/(2:ℚ)^(10*J) := by
  let M : ℚ := (2:ℚ)^J
  let D := dyadicCorrection J L
  have hJQ : (40:ℚ) ≤ J := by exact_mod_cast hJ
  have hM : 1000*((J:ℚ)+5)^4 ≤ M := exponential_bound J hJ
  have hD := correction_bounds J L
  have hmass := mass_lower (J:ℚ) M hJQ hM
  have hc := center_bounds (J:ℚ) hJQ
  have hx : (152:ℚ) ≤ 6*M+center J-D := by
    change 0 ≤ D ∧ D ≤ 12 at hD
    linarith only [hmass.1,hc.1,hD.2]
  obtain ⟨n,hn,hlo,hgap,hhi,hhi1⟩ := integer_bracket J (L+1-2*J) hx
  change 6*M+center J-D-1 ≤ (n:ℚ) at hlo
  change (n:ℚ) ≤ 6*M+center J-D-1/8 at hgap
  change 6*M+center J-D ≤ ((n+1:ℕ):ℚ) at hhi
  change ((n+1:ℕ):ℚ) ≤ 6*M+center J-D+1 at hhi1
  have hnBounds := point_bounds (J:ℚ) M D (n:ℚ) hJQ hM hD.1 hD.2
    hlo (by linarith only [hgap])
  have hpBounds := point_bounds (J:ℚ) M D ((n+1:ℕ):ℚ) hJQ hM hD.1 hD.2
    (by linarith only [hhi]) hhi1
  have hX : (J:ℚ)+5 ≤ ((J:ℚ)+5)^4 :=
    le_self_pow₀ (show 1 ≤ (J:ℚ)+5 by linarith only [hJQ]) (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] : (4:ℕ) ≠ 0)
  have hMassLinear : 1000*((J:ℚ)+5) ≤ M := by nlinarith only [hX,hM]
  have hsize : 4*(10*J+6) ≤ n := by
    have hq : (4:ℚ)*(10*(J:ℚ)+6) ≤ n := by
      linarith only [hMassLinear,hnBounds.2.1,hJQ]
    exact_mod_cast hq
  have hsize' : 4*(10*J+6) ≤ n+1 := by omega
  have heN := uniform_envelopes n J L hJ hL hsize hnBounds.2.2
  have heP := uniform_envelopes (n+1) J L hJ hL hsize' hpBounds.2.2
  have hPositive := positive_value hpos (J:ℚ) M D ((n+1:ℕ):ℚ)
    hJQ hM hD.1 hD.2 hpBounds.1 (by exact_mod_cast (show 0 < n+1 by omega)) hhi
  have hNegative := negative_value hneg (J:ℚ) M D (n:ℚ)
    hJQ hM hD.1 hD.2 hnBounds.1 (by exact_mod_cast (show 0 < n by omega)) hlo hgap
  have heP1 := heP.1
  have heN2 := heN.2
  refine ⟨n,hn,?_,?_⟩
  · change 0 < ideal J M D ((n+1:ℕ):ℚ)-remainder J M ((n+1:ℕ):ℚ)-
      secondLoss J M ((n+1:ℕ):ℚ) at hPositive
    change ideal J M D ((n+1:ℕ):ℚ)-remainder J M ((n+1:ℕ):ℚ)-
      secondLoss J M ((n+1:ℕ):ℚ) ≤
        lowerChoose (n+1) J L (10*J)-6*((10*J:ℕ):ℚ)/(2:ℚ)^(10*J) at heP1
    linarith only [hPositive,heP1]
  · change ideal J M D (n:ℚ)+remainder J M (n:ℚ)+laterAllowance J M < 0 at hNegative
    change upperChoose n J L (10*J)+(2*(n:ℚ)+1)/(2:ℚ)^(10*J) ≤
      ideal J M D (n:ℚ)+remainder J M (n:ℚ)+laterAllowance J M at heN2
    calc
      _ < -((2*(n:ℚ)+1)/(2:ℚ)^(10*J)) := by linarith only [hNegative,heN2]
      _ = _ := by ring

abbrev actual_size (m J : ℕ) (hJ : 40 ≤ J)
    (hbal : 3*2^J ≤ 4*m*(J+1)) :
    4*(10*J+6) ≤ m ∧ 2*(10*J)+(10*J)/(J-1)+4 ≤ m := by
  have hJQ : (0:ℚ) ≤ J := by positivity
  have hM := exponential_bound J hJ
  have hB : (3:ℚ)*(2:ℚ)^J ≤ 4*(m:ℚ)*((J:ℚ)+1) := by exact_mod_cast hbal
  have hsize : 4*(10*J+6) ≤ m := by
    by_contra! hh
    have hsmall : (m:ℚ) ≤ 40*(J:ℚ)+23 := by exact_mod_cast (show m ≤ 40*J+23 by omega)
    have hmul := mul_le_mul_of_nonneg_right hsmall
      (show 0 ≤ 4*((J:ℚ)+1) by positivity)
    have hp : (0:ℚ) < 3000*(J:ℚ)^4+60000*(J:ℚ)^3+
        449840*(J:ℚ)^2+1499748*(J:ℚ)+1874908 := by positivity
    have he : 3000*((J:ℚ)+5)^4-4*(40*(J:ℚ)+23)*((J:ℚ)+1) =
        3000*(J:ℚ)^4+60000*(J:ℚ)^3+
          449840*(J:ℚ)^2+1499748*(J:ℚ)+1874908 := by ring
    nlinarith only [hM,hB,hmul,hp,he]
  have hQ := M6TailEnvelope.quotient_bound J hJ
  exact ⟨hsize,by omega⟩

abbrev large_not_balanced
  (hpos : ∀ x t D y : ℚ, 0 ≤ x → 0 ≤ t → 0 ≤ D → D ≤ 12 → 0 ≤ y →
    0 < positivePoly (x+40) (1000*(x+45)^4+t) D y)
  (hneg : ∀ x t D u : ℚ, 0 ≤ x → 0 ≤ t → 0 ≤ D → D ≤ 12 →
    0 ≤ u → u ≤ 7/8 → 0 < negativePoly (x+40) (1000*(x+45)^4+t) D u)
    (m : ℕ) (hm : 151 ≤ m) (a b e : ℤ)
    (hb : 0 < b) (ha : b < a) (he0 : 0 ≤ e) (heb : e < b)
    (hJ : 40 ≤ tailLevel a b e 1)
    (hsize : 2*(10*tailLevel a b e 1)+
      (10*tailLevel a b e 1)/(tailLevel a b e 1-1)+4 ≤ m) :
    totalGap m a b e ≠ 0 := by
  let J := tailLevel a b e 1
  let K := 10*J
  let L := min (tailLevel a b e 2) (K+1)
  have hsecond := M6EvenLevels.second_level_lower b (a-b) e (by omega) he0 heb
  have hs : 2*J ≤ tailLevel a b e 2+1 := by
    simpa only [J,tailLevel,Nat.cast_one,Nat.cast_ofNat,one_mul] using hsecond
  have hL : 2*J-1 ≤ L := by dsimp [L,K]; omega
  obtain ⟨n,hn,hp,hn'⟩ := large_brackets hpos hneg J L hJ hL
  have hQ : 2 ≤ K/(J-1) := quotient_two K J (by dsimp [J]; omega) (by dsimp [K]; omega)
  exact bracket_not_balanced m K n hm hn (by dsimp [K,J]; omega) a b e hb ha he0 heb
    (by omega) hQ hsize hp hn'

end M6LargeBranch

namespace M6Pascal
open Finset M6BinomialBounds
abbrev baseline_cap (m : ℕ) (hm : 151 ≤ m) :
    lower (2*m) 1 1 (3*(m:ℤ)-2)+(2*m).choose (m-1) ≤
      columnMass (2*m) (m-1)+(2*m).choose (m-2) := by
  let cut := (positions (2*m)).filter (fun p => (p.1:ℤ)+p.2 ≤ 3*(m:ℤ)-2)
  let cols := (positions (2*m)).filter (fun p => p.2 ≤ m-1)
  let p : ℕ × ℕ := (2*m,m-1)
  have hp : p ∈ cols := by
    apply mem_filter.mpr
    constructor
    · apply (positions_mem (2*m) p).mpr
      dsimp [p]
      omega
    · dsimp [p]
      exact le_refl _
  have hsub : cut ⊆ cols.erase p ∪ capPositions (2*m-2) m := by
    intro x hx
    obtain ⟨hx,hcut⟩ := mem_filter.mp hx
    obtain ⟨hr,hk0,hkr⟩ := (positions_mem (2*m) x).mp hx
    have hcutN : x.1+x.2+2 ≤ 3*m := by
      exact_mod_cast (show (x.1:ℤ)+x.2+2 ≤ 3*(m:ℤ) by omega)
    by_cases hk : x.2 ≤ m-1
    · apply mem_union_left
      apply mem_erase.mpr
      refine ⟨?_,mem_filter.mpr ⟨hx,hk⟩⟩
      intro he
      subst x
      dsimp [p] at hcutN
      omega
    · apply mem_union_right
      apply mem_filter.mpr
      constructor
      · apply (positions_mem (2*m-2) x).mpr
        omega
      · omega
  have hd : Disjoint (cols.erase p) (capPositions (2*m-2) m) := by
    apply disjoint_left.mpr
    intro x hx hc
    have hh := (mem_filter.mp (mem_of_mem_erase hx)).2
    have hg := (mem_filter.mp hc).2
    omega
  have hsum := sum_le_sum_of_subset hsub (f := fun x : ℕ × ℕ => x.1.choose x.2)
  rw [sum_union hd] at hsum
  have hcols := sum_insert (by intro h; exact (mem_erase.mp h).1 rfl : p ∉ cols.erase p) (f := fun x : ℕ × ℕ => x.1.choose x.2)
  rw [insert_erase hp] at hcols
  change columnMass (2*m) (m-1) =
    (2*m).choose (m-1)+(∑ x ∈ cols.erase p, x.1.choose x.2) at hcols
  have hcap := cap_weight_bound (2*m-2) m (by omega) (by omega)
  rw [show 2*m-2+2 = 2*m by omega] at hcap
  have hsym : (2*m).choose (m+2) = (2*m).choose (m-2) :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [hsym] at hcap
  have hcutmass : (∑ x ∈ cut, x.1.choose x.2) = lower (2*m) 1 1 (3*(m:ℤ)-2) := by
    simp only [lower,cut,one_mul]
  rw [hcutmass] at hsum
  omega

abbrev baseline_deficit (m : ℕ) (hm : 151 ≤ m) :
    (2*(lower (2*m) 1 1 (3*(m:ℤ)-2):ℚ)-(triangle (2*m):ℚ))*(m:ℚ) ≤
      -3*M (2*m) := by
  have hmQ : (151:ℚ) ≤ m := by exact_mod_cast hm
  have hC : (0:ℚ) ≤ (2*m).choose m := by positivity
  have hcapQ :
      (lower (2*m) 1 1 (3*(m:ℤ)-2):ℚ)+((2*m).choose (m-1):ℚ) ≤
        (columnMass (2*m) (m-1):ℚ)+((2*m).choose (m-2):ℚ) := by
    exact_mod_cast baseline_cap m hm
  have hcols := congrArg (fun v : ℕ => (v:ℚ)) (even_columns m (by omega))
  have htriN := triangle_total (2*m)
  rw [pow_succ] at htriN
  have htri := congrArg (fun v : ℕ => (v:ℚ)) htriN
  push_cast at hcols htri
  have hg :
      (2*(lower (2*m) 1 1 (3*(m:ℤ)-2):ℚ)-(triangle (2*m):ℚ)) ≤
        -2*(m:ℚ)-2*((2*m).choose (m-1):ℚ)+2*((2*m).choose (m-2):ℚ) := by
    linarith only [hcapQ,hcols,htri]
  have h1 := previous_middle m (by omega)
  have h2N := Nat.choose_succ_right_eq (2*m) (m-2)
  rw [show m-2+1 = m-1 by omega,show 2*m-(m-2) = m+2 by omega] at h2N
  have h2 := congrArg (fun v : ℕ => (v:ℚ)) h2N
  push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at h2
  have hp :
      (((2*m).choose (m-1):ℚ)-((2*m).choose (m-2):ℚ))*((m:ℚ)+1)*((m:ℚ)+2) =
        3*(m:ℚ)*((2*m).choose m:ℚ) := by
    linear_combination ((m:ℚ)+1)*h2+3*h1
  have hnum : 3*((m:ℚ)+1)*((m:ℚ)+2) ≤ 6*(m:ℚ)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ (m:ℚ)-4 by linarith)
      (show 0 ≤ (m:ℚ)+1 by positivity)]
  have hloss :
      3*((2*m).choose m:ℚ) ≤
        2*(m:ℚ)*(((2*m).choose (m-1):ℚ)-((2*m).choose (m-2):ℚ)) := by
    apply (mul_le_mul_iff_of_pos_right
      (show 0 < ((m:ℚ)+1)*((m:ℚ)+2) by positivity)).mp
    have hh := mul_le_mul_of_nonneg_right hnum hC
    have hpM := congrArg (fun v : ℚ => 2*(m:ℚ)*v) hp
    nlinarith only [hh,hpM]
  rw [central_even]
  have hgm := mul_le_mul_of_nonneg_right hg (show 0 ≤ (m:ℚ) by positivity)
  nlinarith only [hgm,hloss,sq_nonneg (m:ℚ)]

end M6Pascal


namespace M6EvenBootstrap
open Finset M6Pascal M6PascalRatio M6RowExtras

noncomputable def baselineGap (m : ℕ) : ℚ :=
  2*(lower (2*m) 1 1 (3*(m:ℤ)-2):ℚ)-(triangle (2*m):ℚ)

abbrev reversed_gap (m : ℕ) (a b d : ℤ) (hb : 0 < b) :
    (∑ j ∈ range (2*m+1), rowGap (2*m-j) (height a b d (2*m-j))) =
      2*(lower (2*m) a b d:ℚ)-(triangle (2*m):ℚ) := by
  have hr := sum_range_reflect (fun r => rowGap r (height a b d r)) (2*m+1)
  rw [show 2*m+1-1 = 2*m by omega] at hr
  rw [hr]
  exact gap_rows (2*m) a b d hb

abbrev total_extra_bound (m : ℕ) (hm : 3 ≤ m)
    (a b e : ℤ) (hb : 0 < b) (ha : b < a) (hs : a < 2*b)
    (he0 : 0 ≤ e) (heb : e < b) :
    totalGap m a b e-baselineGap m ≤
      4*((tailLevel a b e 1:ℕ):ℚ)*C m/(2:ℚ)^(tailLevel a b e 1)+
        4*C m/(2:ℚ)^(tailLevel a b e 1) := by
  let J := tailLevel a b e 1
  have hEq : totalGap m a b e-baselineGap m =
      ∑ j ∈ range (2*m+1),
        (rowGap (2*m-j) (height a b (cutD m a b e) (2*m-j))-
          rowGap (2*m-j) (height 1 1 (3*(m:ℤ)-2) (2*m-j))) := by
    unfold totalGap baselineGap
    rw [← reversed_gap m a b (cutD m a b e) hb,
      ← reversed_gap m 1 1 (3*(m:ℤ)-2) (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]),sum_sub_distrib]
  rw [hEq]
  have hsum :
      (∑ j ∈ range (2*m+1),
        (rowGap (2*m-j) (height a b (cutD m a b e) (2*m-j))-
          rowGap (2*m-j) (height 1 1 (3*(m:ℤ)-2) (2*m-j)))) ≤
      ∑ j ∈ range (2*m+1), if J ≤ j then 2*(j:ℚ)*C m/(2:ℚ)^j else 0 := by
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    have hr := row_extra_bound m j hm (by omega) a b e hb ha hs he0 heb
    have hp : (0:ℚ) < 2^j := by positivity
    have hh :
        rowGap (2*m-j) (height a b (cutD m a b e) (2*m-j))-
          rowGap (2*m-j) (height 1 1 (3*(m:ℤ)-2) (2*m-j)) ≤
        (if J ≤ j then 2*(j:ℚ)*C m else 0)/(2:ℚ)^j := by
      apply (le_div_iff₀ hp).mpr
      dsimp [J]
      nlinarith only [hr]
    by_cases hJ : J ≤ j
    · simpa only [if_pos hJ] using hh
    · simpa only [if_neg hJ,zero_div] using hh
  have hfactor :
      (∑ j ∈ range (2*m+1), if J ≤ j then 2*(j:ℚ)*C m/(2:ℚ)^j else 0) =
        2*C m*(∑ j ∈ range (2*m+1), if J ≤ j then (j:ℚ)/(2:ℚ)^j else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    by_cases hJ : J ≤ j
    · simp only [if_pos hJ]
      ring
    · simp only [if_neg hJ,mul_zero]
  have hgeo :
      (∑ j ∈ range (2*m+1), if J ≤ j then (j:ℚ)/(2:ℚ)^j else 0) ≤
        2*((J:ℚ)+1)/(2:ℚ)^J := by
    rw [M6Geom.filtered_range_tail]
    exact M6Geom.finite_upper (fun j => (j:ℚ)) (fun j => 2*((j:ℚ)+1))
      (by intro j; push_cast; ring) J (2*m+1-J) (by positivity)
  calc
    _ ≤ ∑ j ∈ range (2*m+1), if J ≤ j then 2*(j:ℚ)*C m/(2:ℚ)^j else 0 := hsum
    _ = 2*C m*(∑ j ∈ range (2*m+1), if J ≤ j then (j:ℚ)/(2:ℚ)^j else 0) := hfactor
    _ ≤ 2*C m*(2*((J:ℚ)+1)/(2:ℚ)^J) :=
      mul_le_mul_of_nonneg_left hgeo (mul_nonneg (by norm_num only [ite_true,ite_false,dite_true,dite_false,and_true,true_and,and_false,false_and,and_self,or_true,true_or,or_false,false_or,or_self,not_true_eq_false,not_false_eq_true,zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,sub_self,neg_zero,neg_neg,zero_div,div_zero,div_one,pow_zero,pow_one,abs_zero,Nat.zero_sub,Nat.sub_self,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]) (C_pos m).le)
    _ = _ := by dsimp [J]; ring

abbrev balance_size (m : ℕ) (hm : 151 ≤ m)
    (a b e : ℤ) (hb : 0 < b) (ha : b < a) (hs : a < 2*b)
    (he0 : 0 ≤ e) (heb : e < b)
    (he : upper (2*m) a b (cutD m a b e) = lower (2*m) a b (cutD m a b e)) :
    3*2^(tailLevel a b e 1) ≤ 4*m*(tailLevel a b e 1+1) := by
  let J := tailLevel a b e 1
  have hCeq : M6BinomialBounds.M (2*m) = C m := by rw [central_even]; rfl
  have hbase := baseline_deficit m hm
  rw [hCeq] at hbase
  change baselineGap m*(m:ℚ) ≤ -3*C m at hbase
  have hdbl := congrArg (fun v : ℕ => (v:ℚ))
    (balanced_double (2*m) a b (cutD m a b e) he)
  push_cast at hdbl
  have hzero : totalGap m a b e = 0 := by unfold totalGap; linarith only [hdbl]
  have hx := total_extra_bound m (by omega) a b e hb ha hs he0 heb
  rw [hzero] at hx
  have hx' : -baselineGap m ≤ 4*((J:ℚ)+1)*C m/(2:ℚ)^J := by
    convert hx using 1 <;> (try dsimp [J]) <;> ring
  have hp : (0:ℚ) < 2^J := by positivity
  have hcross := (le_div_iff₀ hp).mp hx'
  have hmul := mul_le_mul_of_nonneg_right hcross (show 0 ≤ (m:ℚ) by positivity)
  have hbmul := mul_le_mul_of_nonneg_right hbase hp.le
  have hQ : 3*(2:ℚ)^J ≤ 4*(m:ℚ)*((J:ℚ)+1) := by
    apply (mul_le_mul_iff_of_pos_right (C_pos m)).mp
    nlinarith only [hmul,hbmul]
  exact_mod_cast hQ

end M6EvenBootstrap


namespace M6Dyadic
open Finset

noncomputable def finiteThreeBounds (S m J L T K : ℕ) : ℤ × ℤ :=
  let b := baseBounds S m K
  let t1 := tailBounds S m 2 J K
  let t2 := tailBounds S m 3 L K
  let t3 := tailBounds S m 4 T K
  let later := ∑ q ∈ range (K/(J-1)+1),
    if 4 ≤ q then (tailBounds S m (q+1) (laterLevel J L q) K).2 else 0
  (b.1+2*(t1.1:ℤ)+2*(t2.1:ℤ)+2*(t3.1:ℤ),
   b.2+2*(t1.2:ℤ)+2*(t2.2:ℤ)+2*(t3.2:ℤ)+2*(later:ℤ))

noncomputable def threeSign (T m : ℕ) : Prop :=
  let S := 2^112
  let K := 52
  (finiteThreeBounds S (m+1) 9 18 T K).1*(2:ℤ)^K > 6*(K:ℤ)*S ∧
    (finiteThreeBounds S m 9 18 T K).2*(2:ℤ)^K+(2*(m:ℤ)+1)*S < 0

noncomputable def smallSign : Prop :=
  let S := 2^112
  let K := 40
  ((baseBounds S 151 K).1+2*((tailBounds S 151 2 4 K).1:ℤ))*(2:ℤ)^K >
    6*(K:ℤ)*S

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev small_certificate : smallSign := by
  unfold smallSign
  decide +kernel



set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev three_certificate26 : threeSign 26 3231 := by
  unfold threeSign
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev three_certificate27 : threeSign 27 3232 := by
  unfold threeSign
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev three_certificate28 : threeSign 28 3232 := by
  unfold threeSign
  decide +kernel

end M6Dyadic

namespace M6ProfileEnvelope
open Finset M6Pascal M6PascalRatio M6Dyadic M6ChooseValues M6EvenProfile
abbrev one_bounds (S m K : ℕ) (hS : 0 < S) (hm : 2*(K+1)+6 ≤ m) :
    ((baseBounds S m K).1+2*((tailBounds S m 2 4 K).1:ℤ):ℚ) ≤
      (S:ℚ)*oneChoose m K := by
  have hb := baseBounds_sound S m K hS (by omega)
  have ht := tailBounds_sound S m 2 4 K hS hm
  change _ ≤ tailValue m 2 4 K ∧ tailValue m 2 4 K ≤ _ at ht
  rw [baseValue_choose m K (by omega)] at hb
  rw [tailValue_choose m 2 4 K (by omega)] at ht
  have hSQ : (0:ℚ) < S := by exact_mod_cast hS
  have htl := (div_le_iff₀ hSQ).mp ht.1
  unfold oneChoose
  push_cast
  nlinarith only [hb.1,htl]

abbrev one_sign (S m K : ℕ) (hS : 0 < S) (hm : 2*(K+1)+6 ≤ m)
    (h : ((baseBounds S m K).1+2*((tailBounds S m 2 4 K).1:ℤ))*(2:ℤ)^K >
      6*(K:ℤ)*S) :
    6*(K:ℚ)/(2:ℚ)^K < oneChoose m K := by
  have hb := one_bounds S m K hS hm
  have hSQ : (0:ℚ) < S := by exact_mod_cast hS
  have hP : (0:ℚ) < 2^K := by positivity
  have hQ : 6*(K:ℚ)*S <
      (((baseBounds S m K).1:ℚ)+2*((tailBounds S m 2 4 K).1:ℚ))*(2:ℚ)^K := by
    exact_mod_cast h
  push_cast at hb
  apply (div_lt_iff₀ hP).mpr
  apply (mul_lt_mul_iff_of_pos_right hSQ).mp
  have hp := mul_le_mul_of_nonneg_right hb hP.le
  nlinarith only [hQ,hp]

abbrev small_positive : 6*(40:ℚ)/(2:ℚ)^40 < oneChoose 151 40 := by
  exact one_sign (2^112) 151 40 (by decide +kernel) (by decide +kernel) small_certificate

abbrev oneChoose_mono (m n K : ℕ) (hm : 151 ≤ m) (hn : m ≤ n)
    (hK : 4 ≤ K) : oneChoose m K ≤ oneChoose n K := by
  induction n, hn using Nat.le_induction with
  | base => exact le_refl _
  | succ n hmn ih =>
    have hb := (baseSurrogate_step n K (by omega) hK).le
    have ht := tailChoose_step n 2 4 K (by omega) (by omega)
    have hs : oneChoose n K ≤ oneChoose (n+1) K := by
      unfold oneChoose
      linarith only [hb,ht]
    exact ih.trans hs

abbrev small_not_balanced (m : ℕ) (hm : 151 ≤ m) (a b e : ℤ)
    (hb : 0 < b) (ha : b < a) (hs : a < 2*b) (he0 : 0 ≤ e) (heb : e < b)
    (hJ : tailLevel a b e 1 ≤ 4) : totalGap m a b e ≠ 0 := by
  intro hbal
  have hu : ∀ j, j ≤ 40 →
      height a b (cutD m a b e) (2*m-j) ≤ m+j-2+40 := by
    intro j hj
    exact terminal_height_upper_small m j 40 hj (by omega) a b e hb ha hs he0 heb
  have hf := balanced_frame m 40 40 (by omega) (by omega) a b e hb ha he0 heb hu hbal
  have hl := small_lower m 40 40 (by omega) a b e hJ
  have hmono := oneChoose_mono 151 m 40 (by omega) hm (by omega)
  have hp := small_positive
  linarith only [hf.2,hl,hmono,hp]

end M6ProfileEnvelope

namespace M6ThreeEnvelope
open Finset M6Pascal M6PascalRatio M6Dyadic M6DyadicChoose M6ChooseValues
  M6EvenProfile M6ProfileEnvelope

noncomputable def lowerThreeChoose (m J L T K : ℕ) : ℚ :=
  lowerChoose m J L K+2*tailChoose m 4 T K

noncomputable def upperThreeChoose (m J L T K : ℕ) : ℚ :=
  lowerThreeChoose m J L T K+2*(∑ q ∈ range (K/(J-1)+1),
    if 4 ≤ q then tailChoose m (q+1) (laterLevel J L q) K else 0)

abbrev tail_bounds_choose (S m p L K : ℕ) (hS : 0 < S) (hm : 2*(K+1)+p+4 ≤ m) :
    ((tailBounds S m p L K).1:ℚ) ≤ (S:ℚ)*tailChoose m p L K ∧
      (S:ℚ)*tailChoose m p L K ≤ ((tailBounds S m p L K).2:ℚ) := by
  have ht := tailBounds_sound S m p L K hS hm
  change _ ≤ tailValue m p L K ∧ tailValue m p L K ≤ _ at ht
  rw [tailValue_choose m p L K (by omega)] at ht
  have hSQ : (0:ℚ) < S := by exact_mod_cast hS
  have hl := (div_le_iff₀ hSQ).mp ht.1
  have hu := (le_div_iff₀ hSQ).mp ht.2
  constructor <;> nlinarith only [hl,hu]

abbrev three_bounds_choose (S m J L T K : ℕ) (hS : 0 < S)
    (hm : 2*(K+1)+K/(J-1)+8 ≤ m) :
    ((finiteThreeBounds S m J L T K).1:ℚ) ≤ (S:ℚ)*lowerThreeChoose m J L T K ∧
      (S:ℚ)*upperThreeChoose m J L T K ≤ ((finiteThreeBounds S m J L T K).2:ℚ) := by
  have hqn : 0 ≤ K/(J-1) := Nat.zero_le _
  have hb := baseBounds_sound S m K hS (by omega)
  rw [baseValue_choose m K (by omega)] at hb
  have h1 := tail_bounds_choose S m 2 J K hS (by omega)
  have h2 := tail_bounds_choose S m 3 L K hS (by omega)
  have h3 := tail_bounds_choose S m 4 T K hS (by omega)
  have hlater :
      (S:ℚ)*(∑ q ∈ range (K/(J-1)+1),
        if 4 ≤ q then tailChoose m (q+1) (laterLevel J L q) K else 0) ≤
      ((∑ q ∈ range (K/(J-1)+1),
        if 4 ≤ q then (tailBounds S m (q+1) (laterLevel J L q) K).2 else 0:ℕ):ℚ) := by
    rw [mul_sum,Nat.cast_sum]
    apply sum_le_sum
    intro q hq
    by_cases h4 : 4 ≤ q
    · simp only [if_pos h4]
      have hq' := mem_range.mp hq
      exact (tail_bounds_choose S m (q+1) (laterLevel J L q) K hS (by omega)).2
    · simp only [if_neg h4,Nat.cast_zero,mul_zero,le_refl]
  dsimp only [finiteThreeBounds,upperThreeChoose,lowerThreeChoose,lowerChoose]
  push_cast at hlater ⊢
  constructor <;> nlinarith only [hb.1,hb.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,hlater]

abbrev three_sign_choose (T n : ℕ) (h : threeSign T n) (hn : 120 ≤ n) :
    6*(52:ℚ)/(2:ℚ)^52 < lowerThreeChoose (n+1) 9 18 T 52 ∧
      upperThreeChoose n 9 18 T 52 < -(2*(n:ℚ)+1)/(2:ℚ)^52 := by
  let S : ℕ := 2^112
  have hS : 0 < S := by dsimp [S]; positivity
  have hSQ : (0:ℚ) < S := by exact_mod_cast hS
  have hP : (0:ℚ) < 2^52 := by positivity
  have hbl := three_bounds_choose S (n+1) 9 18 T 52 hS (by omega)
  have hbu := three_bounds_choose S n 9 18 T 52 hS (by omega)
  change (finiteThreeBounds S (n+1) 9 18 T 52).1*(2:ℤ)^52 > 6*(52:ℤ)*S ∧
    (finiteThreeBounds S n 9 18 T 52).2*(2:ℤ)^52+(2*(n:ℤ)+1)*S < 0 at h
  have hlQ : 6*(52:ℚ)*S <
      ((finiteThreeBounds S (n+1) 9 18 T 52).1:ℚ)*(2:ℚ)^52 := by exact_mod_cast h.1
  have huQ :
      ((finiteThreeBounds S n 9 18 T 52).2:ℚ)*(2:ℚ)^52+(2*(n:ℚ)+1)*S < 0 := by
    exact_mod_cast h.2
  constructor
  · apply (div_lt_iff₀ hP).mpr
    apply (mul_lt_mul_iff_of_pos_right hSQ).mp
    have hp := mul_le_mul_of_nonneg_right hbl.1 hP.le
    nlinarith only [hlQ,hp]
  · apply (lt_div_iff₀ hP).mpr
    apply (mul_lt_mul_iff_of_pos_right hSQ).mp
    have hp := mul_le_mul_of_nonneg_right hbu.2 hP.le
    nlinarith only [huQ,hp]

abbrev tailChoose_mono (m n p L K : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (hp : 3 ≤ L+p) :
    tailChoose m p L K ≤ tailChoose n p L K := by
  induction n, hn using Nat.le_induction with
  | base => exact le_refl _
  | succ n hmn ih => exact ih.trans (tailChoose_step n p L K (by omega) hp)

abbrev lowerThree_mono (m n J L T K : ℕ) (hm : 151 ≤ m) (hn : m ≤ n)
    (hJ : 1 ≤ J) (hK : 4 ≤ K) :
    lowerThreeChoose m J L T K ≤ lowerThreeChoose n J L T K := by
  have hb := lowerChoose_mono m n J L K hm hn hJ hK
  have ht := tailChoose_mono m n 4 T K (by omega) hn (by omega)
  unfold lowerThreeChoose
  linarith only [hb,ht]

abbrev upperThree_mono (m n J L T K : ℕ) (hm : 151 ≤ m) (hn : m ≤ n)
    (hJ : 1 ≤ J) (hK : 4 ≤ K) :
    upperThreeChoose m J L T K ≤ upperThreeChoose n J L T K := by
  have hb := lowerThree_mono m n J L T K hm hn hJ hK
  have ht :
      (∑ q ∈ range (K/(J-1)+1),
        if 4 ≤ q then tailChoose m (q+1) (laterLevel J L q) K else 0) ≤
      ∑ q ∈ range (K/(J-1)+1),
        if 4 ≤ q then tailChoose n (q+1) (laterLevel J L q) K else 0 := by
    apply sum_le_sum
    intro q hq
    by_cases h4 : 4 ≤ q
    · simp only [if_pos h4]
      exact tailChoose_mono m n (q+1) (laterLevel J L q) K (by omega) hn (by omega)
    · simp only [if_neg h4,le_refl]
  unfold upperThreeChoose
  linarith only [hb,ht]

abbrev sum_Icc_three (f : ℕ → ℚ) (Q : ℕ) (hQ : 3 ≤ Q) :
    (∑ q ∈ Icc 1 Q, f q) = f 1+f 2+f 3+(∑ q ∈ Icc 4 Q, f q) := by
  have hs : Icc 3 Q = insert 3 (Icc 4 Q) := by
    ext q
    simp only [mem_Icc,mem_insert]
    omega
  rw [sum_Icc_two f Q (by omega),hs,sum_insert (by simp only [Finset.mem_Icc,mem_Icc]; omega)]
  ring

abbrev sum_from_four (f : ℕ → ℚ) (Q : ℕ) :
    (∑ q ∈ Icc 4 Q, f q) = ∑ q ∈ range (Q+1), if 4 ≤ q then f q else 0 := by
  have hs : (range (Q+1)).filter (fun q => 4 ≤ q) = Icc 4 Q := by
    ext q
    simp only [mem_filter,mem_range,mem_Icc]
    omega
  rw [← sum_filter,hs]

abbrev lower_profile_three (m K Q : ℕ) (hQ : 3 ≤ Q) (a b e : ℤ) :
    lowerThreeChoose m (tailLevel a b e 1) (min (tailLevel a b e 2) (K+1))
      (tailLevel a b e 3) K ≤ profile m K Q a b e := by
  have hs := sum_Icc_three (fun q => tailChoose m (q+1) (tailLevel a b e q) K) Q hQ
  have hn : 0 ≤ ∑ q ∈ Icc 4 Q, tailChoose m (q+1) (tailLevel a b e q) K := by
    apply sum_nonneg
    intro q hq
    exact tailChoose_nonneg _ _ _ _
  unfold lowerThreeChoose lowerChoose profile
  rw [tail_cap,hs]
  norm_num only [Nat.reduceAdd]
  linarith only [hn]

abbrev upper_profile_three (m K : ℕ) (a b e : ℤ)
    (hb : 0 < b) (ha : b < a) (he0 : 0 ≤ e) (heb : e < b)
    (hQ : 3 ≤ K/(tailLevel a b e 1-1)) :
    profile m K (K/(tailLevel a b e 1-1)) a b e ≤
      upperThreeChoose m (tailLevel a b e 1) (min (tailLevel a b e 2) (K+1))
        (tailLevel a b e 3) K := by
  let Q := K/(tailLevel a b e 1-1)
  have hs := sum_Icc_three (fun q => tailChoose m (q+1) (tailLevel a b e q) K) Q hQ
  have hr :
      (∑ q ∈ range (Q+1),
        if 4 ≤ q then tailChoose m (q+1) (tailLevel a b e q) K else 0) ≤
      ∑ q ∈ range (Q+1),
        if 4 ≤ q then tailChoose m (q+1)
          (laterLevel (tailLevel a b e 1) (min (tailLevel a b e 2) (K+1)) q) K else 0 := by
    apply sum_le_sum
    intro q hq
    by_cases h4 : 4 ≤ q
    · simp only [if_pos h4]
      exact tail_antitone m (q+1) _ _ K (earliest_level K q (by omega) a b e hb ha he0 heb)
    · simp only [if_neg h4,le_refl]
  unfold profile upperThreeChoose lowerThreeChoose lowerChoose
  rw [hs,sum_from_four,tail_cap]
  norm_num only [Nat.reduceAdd]
  dsimp only [Q] at hr
  linarith only [hr]

end M6ThreeEnvelope

namespace M6ThreeEnvelope
open Finset M6Pascal M6PascalRatio M6Dyadic M6ChooseValues M6EvenProfile M6ProfileEnvelope

abbrev three_not_balanced (m n T : ℕ) (hm : 151 ≤ m) (hn : 151 ≤ n)
    (a b e : ℤ) (hb : 0 < b) (ha : b < a) (he0 : 0 ≤ e) (heb : e < b)
    (hJ : tailLevel a b e 1 = 9) (hL : tailLevel a b e 2 = 18)
    (hT : tailLevel a b e 3 = T) (hcert : threeSign T n) :
    totalGap m a b e ≠ 0 := by
  intro hbal
  have hQ : 3 ≤ 52/(tailLevel a b e 1-1) := by rw [hJ]; decide
  have hsize : 2*52+52/(tailLevel a b e 1-1)+4 ≤ m := by rw [hJ]; omega
  have hu : ∀ j, j ≤ 52 →
      height a b (cutD m a b e) (2*m-j) ≤ m+j-2+6 := by
    intro j hj
    have hh := terminal_height_upper m j 52 hj a b e hb ha he0 heb (by omega) hsize
    rw [hJ] at hh
    exact hh
  have hf := balanced_frame m 52 6 (by omega) (by omega) a b e hb ha he0 heb hu hbal
  have hPL := lower_profile_three m 52 6 (by omega) a b e
  have hPU := upper_profile_three m 52 a b e hb ha he0 heb hQ
  rw [hJ,hL,hT] at hPL hPU
  change lowerThreeChoose m 9 18 T 52 ≤ profile m 52 6 a b e at hPL
  change profile m 52 6 a b e ≤ upperThreeChoose m 9 18 T 52 at hPU
  have hh := three_sign_choose T n hcert (by omega)
  by_cases hmn : m ≤ n
  · have hmono := upperThree_mono m n 9 18 T 52 hm hmn (by omega) (by omega)
    have hmnQ : (m:ℚ) ≤ n := by exact_mod_cast hmn
    have hcut : -(2*(n:ℚ)+1)/(2:ℚ)^52 ≤ -(2*(m:ℚ)+1)/(2:ℚ)^52 :=
      div_le_div_of_nonneg_right (by linarith only [hmnQ]) (by positivity)
    linarith only [hf.1,hPU,hmono,hh.2,hcut]
  · have hmono := lowerThree_mono (n+1) m 9 18 T 52 (by omega) (by omega) (by omega) (by omega)
    linarith only [hf.2,hPL,hmono,hh.1]

abbrev exceptional_not_balanced (m : ℕ) (hm : 151 ≤ m)
    (a b e : ℤ) (hb : 0 < b) (ha : b < a) (he0 : 0 ≤ e) (heb : e < b)
    (hJ : tailLevel a b e 1 = 9) (hL : tailLevel a b e 2 = 18) :
    totalGap m a b e ≠ 0 := by
  have hlow := M6EvenLevels.all_second_lower b (a-b) e (by omega) he0 heb 3 (by omega)
  have hhigh := M6EvenLevels.third_level_upper b (a-b) e (by omega) he0 heb
  have hl : 2*tailLevel a b e 2 ≤ tailLevel a b e 3+tailLevel a b e 1+1 := by
    simpa only [tailLevel,Nat.cast_one,Nat.cast_ofNat,one_mul,Nat.reduceSub,
      Nat.one_mul,Nat.reduceMul,Nat.mul_one] using hlow
  have hu : tailLevel a b e 3+tailLevel a b e 1 ≤ 2*tailLevel a b e 2+1 := by
    simpa only [tailLevel,Nat.cast_one,Nat.cast_ofNat,one_mul] using hhigh
  rw [hJ,hL] at hl hu
  by_cases h26 : tailLevel a b e 3 = 26
  · exact three_not_balanced m 3231 26 hm (by omega) a b e hb ha he0 heb
      hJ hL h26 three_certificate26
  · by_cases h27 : tailLevel a b e 3 = 27
    · exact three_not_balanced m 3232 27 hm (by omega) a b e hb ha he0 heb
        hJ hL h27 three_certificate27
    · have h28 : tailLevel a b e 3 = 28 := by omega
      exact three_not_balanced m 3232 28 hm (by omega) a b e hb ha he0 heb
        hJ hL h28 three_certificate28

end M6ThreeEnvelope

namespace M6Dyadic

noncomputable def table5 : List ℕ := [221,225,226,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227]
noncomputable def table6 : List ℕ := [436,440,442,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443]
noncomputable def table7 : List ℕ := [849,853,855,856,857,857,857,857,857,857,857,857,857,857,857,857,857,857,857,857,857,857,857,857,857,857,857,857,857,857,857,857,857,857,857]
noncomputable def table8 : List ℕ := [1651,1656,1658,1659,1660,1660,1660,1660,1660,1660,1660,1660,1660,1660,1660,1660,1660,1660,1660,1660,1660,1660,1660,1660,1660,1660,1660,1660,1660,1660,1660,1660,1660,1660,1660,1660]
noncomputable def table9 : List ℕ := [3226,0,3234,3235,3236,3236,3236,3236,3236,3236,3236,3236,3236,3236,3236,3236,3236,3236,3236,3236,3236,3236,3236,3236,3236,3236,3236,3236,3236,3236,3236,3236,3236,3236,3236,3236,3236]
noncomputable def table10 : List ℕ := [6343,6348,6351,6352,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353,6353]
noncomputable def table11 : List ℕ := [12535,12541,12544,12545,12546,12546,12547,12547,12547,12547,12547,12547,12547,12547,12547,12547,12547,12547,12547,12547,12547,12547,12547,12547,12547,12547,12547,12547,12547,12547,12547,12547,12547,12547,12547,12547,12547,12547,12547]
noncomputable def table12 : List ℕ := [24877,24883,24886,24887,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888,24888]
noncomputable def table13 : List ℕ := [49511,49517,49520,49521,49522,49522,49522,49522,49523,49523,49523,49523,49523,49523,49523,49523,49523,49523,49523,49523,49523,49523,49523,49523,49523,49523,49523,49523,49523,49523,49523,49523,49523,49523,49523,49523,49523,49523,49523,49523,49523]
noncomputable def table14 : List ℕ := [98725,98731,98734,98736,98736,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737,98737]
noncomputable def table15 : List ℕ := [197096,197102,197105,197106,197107,197107,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108,197108]
noncomputable def table16 : List ℕ := [393775,393781,393784,393786,393786,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787,393787]
noncomputable def table17 : List ℕ := [787067,787073,787076,787077,787078,787078,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079,787079]
noncomputable def table18 : List ℕ := [1573579,1573585,1573588,1573589,1573590,1573590,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591,1573591]
noncomputable def table19 : List ℕ := [3146527,3146533,3146536,3146538,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539,3146539]
noncomputable def table20 : List ℕ := [6292344,6292350,6292353,6292355,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356,6292356]
noncomputable def table21 : List ℕ := [12583894,12583900,12583903,12583904,12583905,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906,12583906]
noncomputable def table22 : List ℕ := [25166904,25166910,25166913,25166914,25166915,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916,25166916]
noncomputable def table23 : List ℕ := [50332830,50332836,50332839,50332841,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842,50332842]
noncomputable def table24 : List ℕ := [100664585,100664591,100664594,100664596,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597,100664597]
noncomputable def table25 : List ℕ := [201327993,201327999,201328002,201328003,201328004,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005,201328005]
noncomputable def table26 : List ℕ := [402654701,402654707,402654710,402654711,402654712,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713,402654713]
noncomputable def table27 : List ℕ := [805308005,805308011,805308014,805308016,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017,805308017]
noncomputable def table28 : List ℕ := [1610614498,1610614504,1610614507,1610614509,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510,1610614510]
noncomputable def table29 : List ℕ := [3221227364,3221227370,3221227373,3221227374,3221227375,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376,3221227376]
noncomputable def table30 : List ℕ := [6442452970,6442452976,6442452979,6442452980,6442452981,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982,6442452982]
noncomputable def table31 : List ℕ := [12884904052,12884904058,12884904061,12884904063,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064,12884904064]
noncomputable def table32 : List ℕ := [25769806083,25769806089,25769806092,25769806094,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095,25769806095]
noncomputable def table33 : List ℕ := [51539610007,51539610013,51539610016,51539610017,51539610018,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019,51539610019]
noncomputable def table34 : List ℕ := [103079217711,103079217717,103079217720,103079217721,103079217722,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723,103079217723]
noncomputable def table35 : List ℕ := [206158432971,206158432977,206158432980,206158432982,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983,206158432983]
noncomputable def table36 : List ℕ := [412316863340,412316863346,412316863349,412316863351,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352,412316863352]
noncomputable def table37 : List ℕ := [824633723922,824633723928,824633723931,824633723932,824633723933,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934,824633723934]
noncomputable def table38 : List ℕ := [1649267444924,1649267444930,1649267444933,1649267444934,1649267444935,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936,1649267444936]
noncomputable def table39 : List ℕ := [3298534886762,3298534886768,3298534886771,3298534886773,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774,3298534886774]
noncomputable def finiteM (J L : ℕ) : ℕ :=
  match J with

  | 5 => table5[L-9]!

  | 6 => table6[L-11]!

  | 7 => table7[L-13]!

  | 8 => table8[L-15]!

  | 9 => table9[L-17]!

  | 10 => table10[L-19]!

  | 11 => table11[L-21]!

  | 12 => table12[L-23]!

  | 13 => table13[L-25]!

  | 14 => table14[L-27]!

  | 15 => table15[L-29]!

  | 16 => table16[L-31]!

  | 17 => table17[L-33]!

  | 18 => table18[L-35]!

  | 19 => table19[L-37]!

  | 20 => table20[L-39]!

  | 21 => table21[L-41]!

  | 22 => table22[L-43]!

  | 23 => table23[L-45]!

  | 24 => table24[L-47]!

  | 25 => table25[L-49]!

  | 26 => table26[L-51]!

  | 27 => table27[L-53]!

  | 28 => table28[L-55]!

  | 29 => table29[L-57]!

  | 30 => table30[L-59]!

  | 31 => table31[L-61]!

  | 32 => table32[L-63]!

  | 33 => table33[L-65]!

  | 34 => table34[L-67]!

  | 35 => table35[L-69]!

  | 36 => table36[L-71]!

  | 37 => table37[L-73]!

  | 38 => table38[L-75]!

  | 39 => table39[L-77]!

  | _ => 0

abbrev all_certificates

    (c5 : ∀ L : Fin 42, 9 ≤ L.val → finiteSign 5 L.val (table5[L.val-9]!))

    (c6 : ∀ L : Fin 45, 11 ≤ L.val → finiteSign 6 L.val (table6[L.val-11]!))

    (c7 : ∀ L : Fin 48, 13 ≤ L.val → finiteSign 7 L.val (table7[L.val-13]!))

    (c8 : ∀ L : Fin 51, 15 ≤ L.val → finiteSign 8 L.val (table8[L.val-15]!))

    (c9 : ∀ L : Fin 54, 17 ≤ L.val → L.val ≠ 18 → finiteSign 9 L.val (table9[L.val-17]!))

    (c10 : ∀ L : Fin 57, 19 ≤ L.val → finiteSign 10 L.val (table10[L.val-19]!))

    (c11 : ∀ L : Fin 60, 21 ≤ L.val → finiteSign 11 L.val (table11[L.val-21]!))

    (c12 : ∀ L : Fin 63, 23 ≤ L.val → finiteSign 12 L.val (table12[L.val-23]!))

    (c13 : ∀ L : Fin 66, 25 ≤ L.val → finiteSign 13 L.val (table13[L.val-25]!))

    (c14 : ∀ L : Fin 69, 27 ≤ L.val → finiteSign 14 L.val (table14[L.val-27]!))

    (c15 : ∀ L : Fin 72, 29 ≤ L.val → finiteSign 15 L.val (table15[L.val-29]!))

    (c16 : ∀ L : Fin 75, 31 ≤ L.val → finiteSign 16 L.val (table16[L.val-31]!))

    (c17 : ∀ L : Fin 78, 33 ≤ L.val → finiteSign 17 L.val (table17[L.val-33]!))

    (c18 : ∀ L : Fin 81, 35 ≤ L.val → finiteSign 18 L.val (table18[L.val-35]!))

    (c19 : ∀ L : Fin 84, 37 ≤ L.val → finiteSign 19 L.val (table19[L.val-37]!))

    (c20 : ∀ L : Fin 87, 39 ≤ L.val → finiteSign 20 L.val (table20[L.val-39]!))

    (c21 : ∀ L : Fin 90, 41 ≤ L.val → finiteSign 21 L.val (table21[L.val-41]!))

    (c22 : ∀ L : Fin 93, 43 ≤ L.val → finiteSign 22 L.val (table22[L.val-43]!))

    (c23 : ∀ L : Fin 96, 45 ≤ L.val → finiteSign 23 L.val (table23[L.val-45]!))

    (c24 : ∀ L : Fin 99, 47 ≤ L.val → finiteSign 24 L.val (table24[L.val-47]!))

    (c25 : ∀ L : Fin 102, 49 ≤ L.val → finiteSign 25 L.val (table25[L.val-49]!))

    (c26 : ∀ L : Fin 105, 51 ≤ L.val → finiteSign 26 L.val (table26[L.val-51]!))

    (c27 : ∀ L : Fin 108, 53 ≤ L.val → finiteSign 27 L.val (table27[L.val-53]!))

    (c28 : ∀ L : Fin 111, 55 ≤ L.val → finiteSign 28 L.val (table28[L.val-55]!))

    (c29 : ∀ L : Fin 114, 57 ≤ L.val → finiteSign 29 L.val (table29[L.val-57]!))

    (c30 : ∀ L : Fin 117, 59 ≤ L.val → finiteSign 30 L.val (table30[L.val-59]!))

    (c31 : ∀ L : Fin 120, 61 ≤ L.val → finiteSign 31 L.val (table31[L.val-61]!))

    (c32 : ∀ L : Fin 123, 63 ≤ L.val → finiteSign 32 L.val (table32[L.val-63]!))

    (c33 : ∀ L : Fin 126, 65 ≤ L.val → finiteSign 33 L.val (table33[L.val-65]!))

    (c34 : ∀ L : Fin 129, 67 ≤ L.val → finiteSign 34 L.val (table34[L.val-67]!))

    (c35 : ∀ L : Fin 132, 69 ≤ L.val → finiteSign 35 L.val (table35[L.val-69]!))

    (c36 : ∀ L : Fin 135, 71 ≤ L.val → finiteSign 36 L.val (table36[L.val-71]!))

    (c37 : ∀ L : Fin 138, 73 ≤ L.val → finiteSign 37 L.val (table37[L.val-73]!))

    (c38 : ∀ L : Fin 141, 75 ≤ L.val → finiteSign 38 L.val (table38[L.val-75]!))

    (c39 : ∀ L : Fin 144, 77 ≤ L.val → finiteSign 39 L.val (table39[L.val-77]!))

    (J L : ℕ) (hJ : 5 ≤ J) (hJ' : J ≤ 39)
    (hL : 2*J-1 ≤ L) (hL' : L ≤ 3*J+26) (hnot : J ≠ 9 ∨ L ≠ 18) :
    finiteSign J L (finiteM J L) := by
  have hcases : J = 5 ∨ J = 6 ∨ J = 7 ∨ J = 8 ∨ J = 9 ∨ J = 10 ∨ J = 11 ∨ J = 12 ∨ J = 13 ∨ J = 14 ∨ J = 15 ∨ J = 16 ∨ J = 17 ∨ J = 18 ∨ J = 19 ∨ J = 20 ∨ J = 21 ∨ J = 22 ∨ J = 23 ∨ J = 24 ∨ J = 25 ∨ J = 26 ∨ J = 27 ∨ J = 28 ∨ J = 29 ∨ J = 30 ∨ J = 31 ∨ J = 32 ∨ J = 33 ∨ J = 34 ∨ J = 35 ∨ J = 36 ∨ J = 37 ∨ J = 38 ∨ J = 39 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

  · exact c5 (⟨L,by omega⟩ : Fin 42) hL

  · exact c6 (⟨L,by omega⟩ : Fin 45) hL

  · exact c7 (⟨L,by omega⟩ : Fin 48) hL

  · exact c8 (⟨L,by omega⟩ : Fin 51) hL

  · exact c9 (⟨L,by omega⟩ : Fin 54) hL (hnot.elim (fun h => False.elim (h rfl)) (fun h => h))

  · exact c10 (⟨L,by omega⟩ : Fin 57) hL

  · exact c11 (⟨L,by omega⟩ : Fin 60) hL

  · exact c12 (⟨L,by omega⟩ : Fin 63) hL

  · exact c13 (⟨L,by omega⟩ : Fin 66) hL

  · exact c14 (⟨L,by omega⟩ : Fin 69) hL

  · exact c15 (⟨L,by omega⟩ : Fin 72) hL

  · exact c16 (⟨L,by omega⟩ : Fin 75) hL

  · exact c17 (⟨L,by omega⟩ : Fin 78) hL

  · exact c18 (⟨L,by omega⟩ : Fin 81) hL

  · exact c19 (⟨L,by omega⟩ : Fin 84) hL

  · exact c20 (⟨L,by omega⟩ : Fin 87) hL

  · exact c21 (⟨L,by omega⟩ : Fin 90) hL

  · exact c22 (⟨L,by omega⟩ : Fin 93) hL

  · exact c23 (⟨L,by omega⟩ : Fin 96) hL

  · exact c24 (⟨L,by omega⟩ : Fin 99) hL

  · exact c25 (⟨L,by omega⟩ : Fin 102) hL

  · exact c26 (⟨L,by omega⟩ : Fin 105) hL

  · exact c27 (⟨L,by omega⟩ : Fin 108) hL

  · exact c28 (⟨L,by omega⟩ : Fin 111) hL

  · exact c29 (⟨L,by omega⟩ : Fin 114) hL

  · exact c30 (⟨L,by omega⟩ : Fin 117) hL

  · exact c31 (⟨L,by omega⟩ : Fin 120) hL

  · exact c32 (⟨L,by omega⟩ : Fin 123) hL

  · exact c33 (⟨L,by omega⟩ : Fin 126) hL

  · exact c34 (⟨L,by omega⟩ : Fin 129) hL

  · exact c35 (⟨L,by omega⟩ : Fin 132) hL

  · exact c36 (⟨L,by omega⟩ : Fin 135) hL

  · exact c37 (⟨L,by omega⟩ : Fin 138) hL

  · exact c38 (⟨L,by omega⟩ : Fin 141) hL

  · exact c39 (⟨L,by omega⟩ : Fin 144) hL


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev finite_sizes_check :
    ∀ J : Fin 40, ∀ L : Fin 144,
      5 ≤ J.val → 2*J.val-1 ≤ L.val → L.val ≤ 3*J.val+26 →
      (J.val ≠ 9 ∨ L.val ≠ 18) →
      151 ≤ finiteM J.val L.val ∧
        2*((3*J.val+25)+1)+(3*J.val+25)/(J.val-1)+8 ≤ finiteM J.val L.val := by
  decide +kernel

abbrev finite_sizes (J L : ℕ) (hJ : 5 ≤ J) (hJ' : J ≤ 39)
    (hL : 2*J-1 ≤ L) (hL' : L ≤ 3*J+26) (hnot : J ≠ 9 ∨ L ≠ 18) :
    151 ≤ finiteM J L ∧
      2*((3*J+25)+1)+(3*J+25)/(J-1)+8 ≤ finiteM J L := by
  exact finite_sizes_check ⟨J,by omega⟩ ⟨L,by omega⟩ hJ hL hL' hnot

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev small_terminal_check :
    ∀ J : Fin 16, 5 ≤ J.val →
      2*(3*J.val+25)+(3*J.val+25)/(J.val-1)+5 ≤ 151 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
abbrev larger_terminal_check :
    ∀ J : Fin 40, 16 ≤ J.val →
      4*(2*(3*J.val+25)+(3*J.val+25)/(J.val-1)+4)*(J.val+1) <
        3*2^J.val := by
  decide +kernel

abbrev terminal_size (m J : ℕ) (hm : 151 ≤ m) (hJ : 5 ≤ J) (hJ' : J ≤ 39)
    (hbalance : 3*2^J ≤ 4*m*(J+1)) :
    2*(3*J+25)+(3*J+25)/(J-1)+5 ≤ m := by
  by_cases hsmall : J ≤ 15
  · have hg : 2*(3*J+25)+(3*J+25)/(J-1)+5 ≤ 151 :=
      small_terminal_check (⟨J,by omega⟩ : Fin 16) hJ
    exact hg.trans hm
  · have h16 : 16 ≤ J := by omega
    have hg : 4*(2*(3*J+25)+(3*J+25)/(J-1)+4)*(J+1) < 3*2^J :=
      larger_terminal_check (⟨J,by omega⟩ : Fin 40) h16
    by_contra! hh
    have hmul := Nat.mul_le_mul_left (4*(J+1))
      (show m ≤ 2*(3*J+25)+(3*J+25)/(J-1)+4 by omega)
    nlinarith only [hbalance,hg,hmul]

end M6Dyadic

namespace M6EvenSolution
open Finset M6Pascal M6PascalRatio M6Dyadic M6ChooseValues M6EvenProfile
  M6ProfileEnvelope M6ThreeEnvelope M6ScalarRoot M6LargeBranch

abbrev even_unequal
  (hpos : ∀ x t D y : ℚ, 0 ≤ x → 0 ≤ t → 0 ≤ D → D ≤ 12 → 0 ≤ y →
    0 < positivePoly (x+40) (1000*(x+45)^4+t) D y)
  (hneg : ∀ x t D u : ℚ, 0 ≤ x → 0 ≤ t → 0 ≤ D → D ≤ 12 →
    0 ≤ u → u ≤ 7/8 → 0 < negativePoly (x+40) (1000*(x+45)^4+t) D u)
  (hfinite : ∀ J L : ℕ, 5 ≤ J → J ≤ 39 → 2*J-1 ≤ L → L ≤ 3*J+26 →
    (J ≠ 9 ∨ L ≠ 18) → finiteSign J L (finiteM J L))
    (m : ℕ) (hm : 151 ≤ m) (a b d : ℤ)
    (hb : 0 < b) (ha : b < a) (hs : 3*a < 4*b) :
    upper (2*m) a b d ≠ lower (2*m) a b d := by
  intro hbal
  have hl := balanced_pivot m hm a b d hb ha hs hbal
  let e := d-(a*(2*(m:ℤ))+b*((m:ℤ)-2))
  have he0 : 0 ≤ e := by dsimp [e]; omega
  have heb : e < b := by dsimp [e]; linarith only [hl.2]
  have hcut : cutD m a b e = d := by unfold cutD; dsimp [e]; ring
  have hab : a < 2*b := by omega
  have hbcut : upper (2*m) a b (cutD m a b e) = lower (2*m) a b (cutD m a b e) := by
    rw [hcut]
    exact hbal
  have hbootstrap := M6EvenBootstrap.balance_size m hm a b e hb ha hab he0 heb hbcut
  have hdbl := congrArg (fun v : ℕ => (v:ℚ)) (balanced_double (2*m) a b (cutD m a b e) hbcut)
  push_cast at hdbl
  have hzero : totalGap m a b e = 0 := by unfold totalGap; linarith only [hdbl]
  let J := tailLevel a b e 1
  by_cases hsmall : J ≤ 4
  · exact small_not_balanced m hm a b e hb ha hab he0 heb hsmall hzero
  · have hJ5 : 5 ≤ J := by omega
    by_cases hJ39 : J ≤ 39
    · let K := 3*J+25
      let L := min (tailLevel a b e 2) (K+1)
      have hSecond := M6EvenLevels.second_level_lower b (a-b) e (by omega) he0 heb
      have hsL : 2*J ≤ tailLevel a b e 2+1 := by
        simpa only [J,tailLevel,Nat.cast_one,Nat.cast_ofNat,one_mul] using hSecond
      have hLlo : 2*J-1 ≤ L := by dsimp [L,K]; omega
      have hLhi : L ≤ 3*J+26 := by dsimp [L,K]; omega
      have hsize := terminal_size m J hm hJ5 hJ39 hbootstrap
      have hsize' : 2*(3*J+25)+(3*J+25)/(J-1)+4 ≤ m :=
        (Nat.add_le_add_left (by decide : (4:ℕ) ≤ 5) _).trans hsize
      by_cases hExc : J = 9 ∧ L = 18
      · have hrawL : tailLevel a b e 2 = 18 := by
          dsimp [L,K] at hExc
          omega
        exact exceptional_not_balanced m hm a b e hb ha he0 heb hExc.1 hrawL hzero
      · have hnot : J ≠ 9 ∨ L ≠ 18 := by omega
        have hcert := hfinite J L hJ5 hJ39 hLlo hLhi hnot
        have hEval := finite_sizes J L hJ5 hJ39 hLlo hLhi hnot
        exact ordinary_not_balanced m (finiteM J L) hm hEval.1 a b e hb ha he0 heb
          hJ5 hsize' hEval.2 hcert hzero
    · have hJ40 : 40 ≤ J := by omega
      have hsize := M6LargeBranch.actual_size m J hJ40 hbootstrap
      exact large_not_balanced hpos hneg m hm a b e hb ha he0 heb hJ40 hsize.2 hzero

end M6EvenSolution


namespace M6Dyadic
open Finset

noncomputable def firstLower (J m : ℕ) : ℤ :=
  (baseBounds (2^112) (m+1) (3*J+25)).1+
    2*((tailBounds (2^112) (m+1) 2 J (3*J+25)).1:ℤ)

noncomputable def firstUpper (J m : ℕ) : ℤ :=
  (baseBounds (2^112) m (3*J+25)).2+
    2*((tailBounds (2^112) m 2 J (3*J+25)).2:ℤ)

noncomputable def reducedSign (J L m : ℕ) (lo hi : ℤ) : Prop :=
  let S : ℕ := 2^112
  let K := 3*J+25
  let tlo := tailBounds S (m+1) 3 L K
  let thi := tailBounds S m 3 L K
  let later := ∑ q ∈ range (K/(J-1)+1),
    if 3 ≤ q then (tailBounds S m (q+1) (laterLevel J L q) K).2 else 0
  (lo+2*(tlo.1:ℤ))*(2:ℤ)^K > 6*(K:ℤ)*S ∧
    (hi+2*(thi.2:ℤ)+2*(later:ℤ))*(2:ℤ)^K+(2*(m:ℤ)+1)*S < 0

abbrev finiteSign_of_reduced (J L m : ℕ) (lo hi : ℤ)
    (hl : firstLower J m = lo) (hu : firstUpper J m = hi)
    (h : reducedSign J L m lo hi) : finiteSign J L m := by
  dsimp only [firstLower, firstUpper] at hl hu
  dsimp only [finiteSign, finiteBounds]
  rw [hl,hu]
  exact h

noncomputable def cacheBundle (J : ℕ) (data ms : List ℕ) (zs : List (ℤ × ℤ)) : Prop :=
  (∀ i : Fin ms.length,
    firstLower J ms[i.val]! = (zs[i.val]!).1 ∧ firstUpper J ms[i.val]! = (zs[i.val]!).2) ∧
  (∀ L : Fin (3*J+27), 2*J-1 ≤ L.val →
    ∃ i : Fin ms.length, data[L.val-(2*J-1)]! = ms[i.val]!) ∧
  (∀ i : Fin ms.length, ∀ L : Fin (3*J+27), 2*J-1 ≤ L.val →
    (J ≠ 9 ∨ L.val ≠ 18) → data[L.val-(2*J-1)]! = ms[i.val]! →
    reducedSign J L.val ms[i.val]! (zs[i.val]!).1 (zs[i.val]!).2)

abbrev certificate_of_cache (J : ℕ) (data ms : List ℕ) (zs : List (ℤ × ℤ))
    (h : cacheBundle J data ms zs) :
    ∀ L : Fin (3*J+27), 2*J-1 ≤ L.val → (J ≠ 9 ∨ L.val ≠ 18) →
      finiteSign J L.val data[L.val-(2*J-1)]! := by
  intro L hL hn
  rcases h with ⟨hp,hc,hr⟩
  obtain ⟨i,hi⟩ := hc L hL
  have hpre := hp i
  have hred := hr i L hL hn hi
  have hg := finiteSign_of_reduced J L.val ms[i.val]!
    (zs[i.val]!).1 (zs[i.val]!).2 hpre.1 hpre.2 hred
  simpa only [hi] using hg

noncomputable def cacheM5 : List ℕ := [221, 225, 226, 227]
noncomputable def cacheZ5 : List (ℤ × ℤ) := [(-14556129928233918690849854256760,-17199695245677133241549824079989),(-4189301669766376869606802316619,-6750385996362115355786418944257),(-1648232015378272719614644255824,-4189301669766376869606802316158),(873057603917901641644846064162,-1648232015378272719614644255325)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate5 : ∀ L : Fin 42, 9 ≤ L.val → finiteSign 5 L.val (table5[L.val-9]!) := by
  have h : cacheBundle 5 table5 cacheM5 cacheZ5 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 5 table5 cacheM5 cacheZ5 h L hL (.inl (by decide +kernel))

noncomputable def cacheM6 : List ℕ := [436, 440, 442, 443]
noncomputable def cacheZ6 : List (ℤ × ℤ) := [(-4755931818174100472133694136580,-5459102346886683669496909865197),(-1973014417775338714541351026471,-2664316998452988219239639331413),(-599150666236433517726047293250,-1284631803777266426191770970989),(83447329052061863203609863310,-599150666236433517726047292683)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate6 : ∀ L : Fin 45, 11 ≤ L.val → finiteSign 6 L.val (table6[L.val-11]!) := by
  have h : cacheBundle 6 table6 cacheM6 cacheZ6 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 6 table6 cacheM6 cacheZ6 h L hL (.inl (by decide +kernel))

noncomputable def cacheM7 : List ℕ := [849, 853, 855, 856, 857]
noncomputable def cacheZ7 : List (ℤ × ℤ) := [(-1409184745203981646611987718677,-1594687926016101443009508424295),(-671355757911390950627141319272,-855188279864494842951129698028),(-304931724246744991874014632923,-487937372256287230962394900957),(-122337421524850170988384769467,-304931724246744991874014632250),(59846922008175632170083247800,-122337421524850170988384768776)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate7 : ∀ L : Fin 48, 13 ≤ L.val → finiteSign 7 L.val (table7[L.val-13]!) := by
  have h : cacheBundle 7 table7 cacheM7 cacheZ7 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 7 table7 cacheM7 cacheZ7 h L hL (.inl (by decide +kernel))

noncomputable def cacheM8 : List ℕ := [1651, 1656, 1658, 1659, 1660]
noncomputable def cacheZ8 : List (ℤ × ℤ) := [(-424113643547546613048631280060,-472531608327549040392475409726),(-182883281071537875065632311132,-231015097999411631202576866964),(-86790321429383442751502179334,-134808389196786420926047800017),(-38828977062134404023869167408,-86790321429383442751502178605),(9075744374280485197529697199,-38828977062134404023869166663)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate8 : ∀ L : Fin 51, 15 ≤ L.val → finiteSign 8 L.val (table8[L.val-15]!) := by
  have h : cacheBundle 8 table8 cacheM8 cacheZ8 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 8 table8 cacheM8 cacheZ8 h L hL (.inl (by decide +kernel))

noncomputable def cacheM9 : List ℕ := [0, 3226, 3234, 3235, 3236]
noncomputable def cacheZ9 : List (ℤ × ℤ) := [(-20769187434139310514121985316880384,-10384593717069655257060992658439791),(-124057106814847468678639636842,-136542761568073927058359173283),(-24446978148230337724194057948,-36871562993967086200331566468),(-12029995522264171608465739542,-24446978148230337724194057175),(379391859519287399653904894,-12029995522264171608465738753)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate9 : ∀ L : Fin 54, 17 ≤ L.val → L.val ≠ 18 → finiteSign 9 L.val (table9[L.val-17]!) := by
  have h : cacheBundle 9 table9 cacheM9 cacheZ9 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL hN
  exact certificate_of_cache 9 table9 cacheM9 cacheZ9 h L hL (.inr hN)

noncomputable def cacheM10 : List ℕ := [6343, 6348, 6351, 6352, 6353]
noncomputable def cacheZ10 : List (ℤ × ℤ) := [(-31313286489760254547369303422,-34499722863709257663329236284),(-15396085598741254412569116442,-18577529878557538125066429505),(-5857732950923975470102935685,-9036187603380838171403337091),(-2680273904496661943898607518,-5857732950923975470102934844),(496190003624103674623920024,-2680273904496661943898606689)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate10 : ∀ L : Fin 57, 19 ≤ L.val → finiteSign 10 L.val (table10[L.val-19]!) := by
  have h : cacheBundle 10 table10 cacheM10 cacheZ10 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 10 table10 cacheM10 cacheZ10 h L hL (.inl (by decide +kernel))

noncomputable def cacheM11 : List ℕ := [12535, 12541, 12544, 12545, 12546, 12547]
noncomputable def cacheZ11 : List (ℤ × ℤ) := [(-9053221812744129525913156849,-9860962595211694618263575292),(-4209475329892623995359627902,-5016445347957970270248575818),(-1789335274043177753804188916,-2595920323551136962549011433),(-982878486172090856145641811,-1789335274043177753804188031),(-176549929346303847974196819,-982878486172090856145640922),(629650427016027935375232334,-176549929346303847974195928)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate11 : ∀ L : Fin 60, 21 ≤ L.val → finiteSign 11 L.val (table11[L.val-21]!) := by
  have h : cacheBundle 11 table11 cacheM11 cacheZ11 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 11 table11 cacheM11 cacheZ11 h L hL (.inl (by decide +kernel))

noncomputable def cacheM12 : List ℕ := [24877, 24883, 24886, 24887, 24888]
noncomputable def cacheZ12 : List (ℤ × ℤ) := [(-2235051291204410001318944495,-2438718386296618724335594067),(-1013392055957845644637163706,-1216961065091803165428058518),(-402783065310147881598339266,-606303058034327976442093869),(-199279407455133314734427260,-402783065310147881598338333),(4207917497236292760311510,-199279407455133314734426333)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate12 : ∀ L : Fin 63, 23 ≤ L.val → finiteSign 12 L.val (table12[L.val-23]!) := by
  have h : cacheBundle 12 table12 cacheM12 cacheZ12 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 12 table12 cacheM12 cacheZ12 h L hL (.inl (by decide +kernel))

noncomputable def cacheM13 : List ℕ := [49511, 49517, 49520, 49521, 49522, 49523]
noncomputable def cacheZ13 : List (ℤ × ℤ) := [(-567219414209457330534002205,-618406780548739260985789122),(-260138605897743942565308940,-311313575798554020357925342),(-106626089506630433512168727,-157794862876841090464430285),(-55459381396518526187082481,-106626089506630433512167750),(-4294738421471663625818200,-55459381396518526187081502),(46867839543533766284878947,-4294738421471663625817221)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate13 : ∀ L : Fin 66, 25 ≤ L.val → finiteSign 13 L.val (table13[L.val-25]!) := by
  have h : cacheBundle 13 table13 cacheM13 cacheZ13 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 13 table13 cacheM13 cacheZ13 h L hL (.inl (by decide +kernel))

noncomputable def cacheM14 : List ℕ := [98725, 98731, 98734, 98736, 98737]
noncomputable def cacheZ14 : List (ℤ × ℤ) := [(-148081669248936211298057176,-160919557331190379988703830),(-71059800287296501638547855,-83896128542783834320431583),(-32552375150185194641225029,-45387923598892964085817734),(-6882058004281141300566219,-19717086621279581333898588),(5952710708704788581750476,-6882058004281141300565190)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate14 : ∀ L : Fin 69, 27 ≤ L.val → finiteSign 14 L.val (table14[L.val-27]!) := by
  have h : cacheBundle 14 table14 cacheM14 cacheZ14 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 14 table14 cacheM14 cacheZ14 h L hL (.inl (by decide +kernel))

noncomputable def cacheM15 : List ℕ := [197096, 197102, 197105, 197106, 197107, 197108]
noncomputable def cacheZ15 : List (ℤ × ℤ) := [(-36524875609789918691328121,-39740405766660093604981258),(-17232379753558008219621831,-20447714174342197324980770),(-7586572214880181910420834,-10801808774323423106442526),(-4371368274891094950449701,-7586572214880181910419767),(-1156196953859764813760302,-4371368274891094950448636),(2058941748710195840344321,-1156196953859764813759237)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate15 : ∀ L : Fin 72, 29 ≤ L.val → finiteSign 15 L.val (table15[L.val-29]!) := by
  have h : cacheBundle 15 table15 cacheM15 cacheZ15 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 15 table15 cacheM15 cacheZ15 h L hL (.inl (by decide +kernel))

noncomputable def cacheM16 : List ℕ := [393775, 393781, 393784, 393786, 393787]
noncomputable def cacheZ16 : List (ℤ × ℤ) := [(-9321368659721159367500729,-10126139660673678520247265),(-4492828482968121797884848,-5297574961515722532792116),(-2078613568951876692652925,-2883347786717332476711303),(-469157393985177254785396,-1273883438051535888122634),(335564563278331699485609,-469157393985177254784287)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate16 : ∀ L : Fin 75, 31 ≤ L.val → finiteSign 16 L.val (table16[L.val-31]!) := by
  have h : cacheBundle 16 table16 cacheM16 cacheZ16 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 16 table16 cacheM16 cacheZ16 h L hL (.inl (by decide +kernel))

noncomputable def cacheM17 : List ℕ := [787067, 787073, 787076, 787077, 787078, 787079]
noncomputable def cacheZ17 : List (ℤ × ℤ) := [(-2261422627161614312094820,-2462743220211290441336257),(-1053509811380643164247191,-1254827335149472109431521),(-449560309306260410900377,-650876298460987012301287),(-248244831685668545963636,-449560309306260410899224),(-46929865597261744941022,-248244831685668545962481),(154384588960909654810391,-46929865597261744939869)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate17 : ∀ L : Fin 78, 33 ≤ L.val → finiteSign 17 L.val (table17[L.val-33]!) := by
  have h : cacheBundle 17 table17 cacheM17 cacheZ17 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 17 table17 cacheM17 cacheZ17 h L hL (.inl (by decide +kernel))

noncomputable def cacheM18 : List ℕ := [1573579, 1573585, 1573588, 1573589, 1573590, 1573591]
noncomputable def cacheZ18 : List (ℤ × ℤ) := [(-570530655796187971997312,-620879122353323588041361),(-268441200261130293395477,-318789282873802735063604),(-117397336364526289070043,-167745227006614063707386),(-67049509712389417337630,-117397336364526289068840),(-16701747050081455976070,-67049509712389417336429),(33645951622519587239600,-16701747050081455974873)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate18 : ∀ L : Fin 81, 35 ≤ L.val → finiteSign 18 L.val (table18[L.val-35]!) := by
  have h : cacheBundle 18 table18 cacheM18 cacheZ18 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 18 table18 cacheM18 cacheZ18 h L hL (.inl (by decide +kernel))

noncomputable def cacheM19 : List ℕ := [3146527, 3146533, 3146536, 3146538, 3146539]
noncomputable def cacheZ19 : List (ℤ × ℤ) := [(-149757639820120393037811,-162347352507000122702548),(-74219531745056034868668,-86809196418769906225982),(-36450585736889542749937,-49040226404123482556644),(-11271328408848188762827,-23860953071800321284905),(1318288251974484213959,-11271328408848188761582)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate19 : ∀ L : Fin 84, 37 ≤ L.val → finiteSign 19 L.val (table19[L.val-37]!) := by
  have h : cacheBundle 19 table19 cacheM19 cacheZ19 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 19 table19 cacheM19 cacheZ19 h L hL (.inl (by decide +kernel))

noncomputable def cacheM20 : List ℕ := [6292344, 6292350, 6292353, 6292355, 6292356]
noncomputable def cacheZ20 : List (ℤ × ℤ) := [(-37570687489396978110035,-40718479200193631178216),(-18683958235309517654782,-21831743943053567783956),(-9240607115118044966048,-12388389821342233252535),(-2945044704186191175075,-6092825409399523274496),(202735000522428343585,-2945044704186191173784)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate20 : ∀ L : Fin 87, 39 ≤ L.val → finiteSign 20 L.val (table20[L.val-39]!) := by
  have h : cacheBundle 20 table20 cacheM20 cacheZ20 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 20 table20 cacheM20 cacheZ20 h L hL (.inl (by decide +kernel))

noncomputable def cacheM21 : List ℕ := [12583894, 12583900, 12583903, 12583904, 12583905, 12583906]
noncomputable def cacheZ21 : List (ℤ × ℤ) := [(-9019621771392644247913,-9806620364484720553336),(-4297632839518983922930,-5084630682131552890260),(-1936640062160038881290,-2723637529533256735384),(-1149642719866545092367,-1936640062160038879961),(-362645502652745551201,-1149642719866545091038),(424351589481389561377,-362645502652745549860)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate21 : ∀ L : Fin 90, 41 ≤ L.val → finiteSign 21 L.val (table21[L.val-41]!) := by
  have h : cacheBundle 21 table21 cacheM21 cacheZ21 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 21 table21 cacheM21 cacheZ21 h L hL (.inl (by decide +kernel))

noncomputable def cacheM22 : List ℕ := [25166904, 25166910, 25166913, 25166914, 25166915, 25166916]
noncomputable def cacheZ22 : List (ℤ × ℤ) := [(-2258049513658685578457,-2454806206614538321874),(-1077509684282172125360,-1274266283421290469514),(-487239980681504890942,-683996532912281197948),(-290483444086838867159,-487239980681504889565),(-93726923128281264165,-290483444086838865784),(103029582194169782085,-93726923128281262788)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate22 : ∀ L : Fin 93, 43 ≤ L.val → finiteSign 22 L.val (table22[L.val-43]!) := by
  have h : cacheBundle 22 table22 cacheM22 cacheZ22 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 22 table22 cacheM22 cacheZ22 h L hL (.inl (by decide +kernel))

noncomputable def cacheM23 : List ℕ := [50332830, 50332836, 50332839, 50332841, 50332842]
noncomputable def cacheZ23 : List (ℤ × ℤ) := [(-589586332462817069757,-638776478646591924384),(-294445496406631682443,-343635630862846048362),(-146875104765546156465,-196065233357981850790),(-48494853444452620981,-97684978127703116790),(695269284205451717,-48494853444452619560)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate23 : ∀ L : Fin 96, 45 ≤ L.val → finiteSign 23 L.val (table23[L.val-45]!) := by
  have h : cacheBundle 23 table23 cacheM23 cacheZ23 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 23 table23 cacheM23 cacheZ23 h L hL (.inl (by decide +kernel))

noncomputable def cacheM24 : List ℕ := [100664585, 100664591, 100664594, 100664596, 100664597]
noncomputable def cacheZ24 : List (ℤ × ℤ) := [(-147468896355898947348,-159766566248121867039),(-73682882133481626749,-85980550559727380996),(-36789878320721343211,-49087546013978612960),(-12194543667195234254,-24492210871793550737),(103123293073618108,-12194543667195232791)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate24 : ∀ L : Fin 99, 47 ≤ L.val → finiteSign 24 L.val (table24[L.val-47]!) := by
  have h : cacheBundle 24 table24 cacheM24 cacheZ24 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 24 table24 cacheM24 cacheZ24 h L hL (.inl (by decide +kernel))

noncomputable def cacheM25 : List ℕ := [201327993, 201327999, 201328002, 201328003, 201328004, 201328005]
noncomputable def cacheZ25 : List (ℤ × ℤ) := [(-35340821146713305685,-38415256838062562645),(-16894207639990444125,-19968643148090363650),(-7670901298940007326,-10745336715415264184),(-4596465913006302216,-7670901298940005815),(-1522030557614149956,-4596465913006300711),(1552404767236449912,-1522030557614148451)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate25 : ∀ L : Fin 102, 49 ≤ L.val → finiteSign 25 L.val (table25[L.val-49]!) := by
  have h : cacheBundle 25 table25 cacheM25 cacheZ25 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 25 table25 cacheM25 cacheZ25 h L hL (.inl (by decide +kernel))

noncomputable def cacheM26 : List ℕ := [402654701, 402654707, 402654710, 402654711, 402654712, 402654713]
noncomputable def cacheZ26 : List (ℤ × ℤ) := [(-8836808847159262536,-9605420255350686942),(-4225140478182815440,-4993751863467923310),(-1919306345233803124,-2687917719065753061),(-1150694975219570879,-1919306345233801573),(-382083609023057795,-1150694975219569322),(386527753355736093,-382083609023056244)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate26 : ∀ L : Fin 105, 51 ≤ L.val → finiteSign 26 L.val (table26[L.val-51]!) := by
  have h : cacheBundle 26 table26 cacheM26 cacheZ26 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 26 table26 cacheM26 cacheZ26 h L hL (.inl (by decide +kernel))

noncomputable def cacheM27 : List ℕ := [805308005, 805308011, 805308014, 805308016, 805308017]
noncomputable def cacheZ27 : List (ℤ × ℤ) := [(-2305515070986737700,-2497668260547416899),(-1152595943644202179,-1344749130341581658),(-576136386415358701,-768289571681088315),(-191830017315546044,-383983201626842482),(323166518535337,-191830017315544451)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate27 : ∀ L : Fin 108, 53 ≤ L.val → finiteSign 27 L.val (table27[L.val-53]!) := by
  have h : cacheBundle 27 table27 cacheM27 cacheZ27 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 27 table27 cacheM27 cacheZ27 h L hL (.inl (by decide +kernel))

noncomputable def cacheM28 : List ℕ := [1610614498, 1610614504, 1610614507, 1610614509, 1610614510]
noncomputable def cacheZ28 : List (ℤ × ℤ) := [(-576413372649188039,-624451715628643485),(-288183316025141326,-336221658646683660),(-144068288518422628,-192106630961008400),(-47991603812204355,-96029946135485743),(46738451426391,-47991603812202716)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate28 : ∀ L : Fin 111, 55 ≤ L.val → finiteSign 28 L.val (table28[L.val-55]!) := by
  have h : cacheBundle 28 table28 cacheM28 cacheZ28 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 28 table28 cacheM28 cacheZ28 h L hL (.inl (by decide +kernel))

noncomputable def cacheM29 : List ℕ := [3221227364, 3221227370, 3221227373, 3221227374, 3221227375, 3221227376]
noncomputable def cacheZ29 : List (ℤ × ℤ) := [(-138103581445667067,-150113173334718847),(-66046030267933092,-78055622112245775),(-30017254779729295,-42026846601672398),(-18007662965241149,-30017254779727612),(-5998071158209508,-18007662965239466),(6011520641365639,-5998071158207835)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate29 : ∀ L : Fin 114, 57 ≤ L.val → finiteSign 29 L.val (table29[L.val-57]!) := by
  have h : cacheBundle 29 table29 cacheM29 cacheZ29 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 29 table29 cacheM29 cacheZ29 h L hL (.inl (by decide +kernel))

noncomputable def cacheM30 : List ℕ := [6442452970, 6442452976, 6442452979, 6442452980, 6442452981, 6442452982]
noncomputable def cacheZ30 : List (ℤ × ℤ) := [(-34526623217063191,-37529022016534827),(-16512230439796663,-19514629233675880),(-7505034063746296,-10507432854829352),(-4502635273593592,-7505034063744599),(-1500236484373020,-4502635273591897),(1502162303915466,-1500236484371325)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate30 : ∀ L : Fin 117, 59 ≤ L.val → finiteSign 30 L.val (table30[L.val-59]!) := by
  have h : cacheBundle 30 table30 cacheM30 cacheZ30 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 30 table30 cacheM30 cacheZ30 h L hL (.inl (by decide +kernel))

noncomputable def cacheM31 : List ℕ := [12884904052, 12884904058, 12884904061, 12884904063, 12884904064]
noncomputable def cacheZ31 : List (ℤ × ℤ) := [(-9007060461432188,-9757660272302225),(-4503461598648392,-5254061408819384),(-2251662168829336,-3002261978650785),(-750462549532483,-1501062359120936),(137259941138,-750462549530768)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate31 : ∀ L : Fin 120, 61 ≤ L.val → finiteSign 31 L.val (table31[L.val-61]!) := by
  have h : cacheBundle 31 table31 cacheM31 cacheZ31 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 31 table31 cacheM31 cacheZ31 h L hL (.inl (by decide +kernel))

noncomputable def cacheM32 : List ℕ := [25769806083, 25769806089, 25769806092, 25769806094, 25769806095]
noncomputable def cacheZ32 : List (ℤ × ℤ) := [(-2251780125612818,-2439430093165625),(-1125880320591270,-1313530288056767),(-562930418277146,-750580385698848),(-187630483473813,-375280450866464),(19483905978,-187630483472076)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate32 : ∀ L : Fin 123, 63 ≤ L.val → finiteSign 32 L.val (table32[L.val-63]!) := by
  have h : cacheBundle 32 table32 cacheM32 cacheZ32 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 32 table32 cacheM32 cacheZ32 h L hL (.inl (by decide +kernel))

noncomputable def cacheM33 : List ℕ := [51539610007, 51539610013, 51539610016, 51539610017, 51539610018, 51539610019]
noncomputable def cacheZ33 : List (ℤ × ℤ) := [(-539490924516627,-586403418383266),(-258015961344636,-304928455200324),(-117278479783229,-164190973633433),(-70365985933051,-117278479781474),(-23453492084675,-70365985931292),(23459001761845,-23453492082918)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate33 : ∀ L : Fin 126, 65 ≤ L.val → finiteSign 33 L.val (table33[L.val-65]!) := by
  have h : cacheBundle 33 table33 cacheM33 cacheZ33 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 33 table33 cacheM33 cacheZ33 h L hL (.inl (by decide +kernel))

noncomputable def cacheM34 : List ℕ := [103079217711, 103079217717, 103079217720, 103079217721, 103079217722, 103079217723]
noncomputable def cacheZ34 : List (ℤ × ℤ) := [(-134873034823420,-146601158552699),(-64504292441884,-76232416169782),(-29319921254130,-41048044981387),(-17591797525369,-29319921252347),(-5863673796833,-17591797523596),(5864449931504,-5863673795060)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate34 : ∀ L : Fin 129, 67 ≤ L.val → finiteSign 34 L.val (table34[L.val-67]!) := by
  have h : cacheBundle 34 table34 cacheM34 cacheZ34 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 34 table34 cacheM34 cacheZ34 h L hL (.inl (by decide +kernel))

noncomputable def cacheM35 : List ℕ := [206158432971, 206158432977, 206158432980, 206158432982, 206158432983]
noncomputable def cacheZ35 : List (ℤ × ℤ) := [(-35184317137163,-38116348103238),(-17592131330471,-20524162296397),(-8796038427601,-11728069393386),(-2931976492411,-5864007458192),(54475115,-2931976490618)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate35 : ∀ L : Fin 132, 69 ≤ L.val → finiteSign 35 L.val (table35[L.val-69]!) := by
  have h : cacheBundle 35 table35 cacheM35 cacheZ35 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 35 table35 cacheM35 cacheZ35 h L hL (.inl (by decide +kernel))

noncomputable def cacheM36 : List ℕ := [412316863340, 412316863346, 412316863349, 412316863351, 412316863352]
noncomputable def cacheZ36 : List (ℤ × ℤ) := [(-8796085338090,-9529093082889),(-4398038858444,-5131046603231),(-2199015618617,-2932023363411),(-733000125489,-1466007870208),(7621122,-733000123674)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate36 : ∀ L : Fin 135, 71 ≤ L.val → finiteSign 36 L.val (table36[L.val-71]!) := by
  have h : cacheBundle 36 table36 cacheM36 cacheZ36 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 36 table36 cacheM36 cacheZ36 h L hL (.inl (by decide +kernel))

noncomputable def cacheM37 : List ℕ := [824633723922, 824633723928, 824633723931, 824633723932, 824633723933, 824633723934]
noncomputable def cacheZ37 : List (ℤ × ℤ) := [(-2107396216484,-2290648151944),(-1007884592831,-1191136528321),(-458128781042,-641380716474),(-274876843813,-458128779205),(-91624906495,-274876841980),(91627030764,-91624904662)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate37 : ∀ L : Fin 138, 73 ≤ L.val → finiteSign 37 L.val (table37[L.val-73]!) := by
  have h : cacheBundle 37 table37 cacheM37 cacheZ37 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 37 table37 cacheM37 cacheZ37 h L hL (.inl (by decide +kernel))

noncomputable def cacheM38 : List ℕ := [1649267444924, 1649267444930, 1649267444933, 1649267444934, 1649267444935, 1649267444936]
noncomputable def cacheZ38 : List (ℤ × ℤ) := [(-526849173786,-572662156328),(-251971267381,-297784249921),(-114532314214,-160345296752),(-68719329791,-114532312359),(-22906345405,-68719327932),(22906638998,-22906343550)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate38 : ∀ L : Fin 141, 75 ≤ L.val → finiteSign 38 L.val (table38[L.val-75]!) := by
  have h : cacheBundle 38 table38 cacheM38 cacheZ38 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 38 table38 cacheM38 cacheZ38 h L hL (.inl (by decide +kernel))

noncomputable def cacheM39 : List ℕ := [3298534886762, 3298534886768, 3298534886771, 3298534886773, 3298534886774]
noncomputable def cacheZ39 : List (ℤ × ℤ) := [(-137438933865,-148892178077),(-68719457174,-80172701427),(-34359718860,-45812963077),(-11453226635,-22906470836),(19479,-11453224758)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
abbrev certificate39 : ∀ L : Fin 144, 77 ≤ L.val → finiteSign 39 L.val (table39[L.val-77]!) := by
  have h : cacheBundle 39 table39 cacheM39 cacheZ39 := by
    unfold cacheBundle reducedSign firstLower firstUpper
    decide +kernel
  intro L hL
  exact certificate_of_cache 39 table39 cacheM39 cacheZ39 h L hL (.inl (by decide +kernel))
end M6Dyadic

namespace M6ScalarRoot
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
lemma direct_ranges (J M : ℚ) (hJ : 40 ≤ J) (hM : 1000*(J+5)^4 ≤ M) :
    1000000 ≤ M ∧ 13 ≤ center J ∧ center J ≤ M ∧
      40*(4*J^2+12*J+11) ≤ M := by
  have hH : (45:ℚ) ≤ J+5 := by linarith only [hJ]
  have h2 : (2025:ℚ) ≤ (J+5)^2 := by linarith only [hH,sq_nonneg (J+5-45)]
  have h4 : (4100625:ℚ) ≤ (J+5)^4 := by
    linarith only [h2,sq_nonneg ((J+5)^2-2025)]
  have h42 : (J+5)^2 ≤ (J+5)^4 := by
    have hp := mul_nonneg (sq_nonneg (J+5)) (show 0 ≤ (J+5)^2-1 by linarith only [h2])
    linarith only [hp]
  have hsmall : 1000*(J+5)^2 ≤ M := by linarith only [hM,h42]
  refine ⟨by linarith only [hM,h4],?_,?_,?_⟩
  · unfold center
    linarith only [hJ,sq_nonneg (J-40)]
  · unfold center
    linarith only [hsmall,hJ,sq_nonneg J]
  · linarith only [hsmall,hJ,sq_nonneg J]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
lemma direct_error (J M m : ℚ) (hJ : 40 ≤ J) (hM : 1000*(J+5)^4 ≤ M)
    (hm : 6*M ≤ m) :
    errorPoly J M m ≤ M^2*m^2*((500/3)*(J+5)^2+4000) := by
  have hr := direct_ranges J M hJ hM
  have hMp : 0 ≤ M := by linarith only [hr.1]
  have hmp : 0 ≤ m := by linarith only [hm,hMp]
  have h6 : 6000*(J+5)^4 ≤ m := by linarith only [hm,hM]
  have hsq := mul_nonneg (show 0 ≤ m-6*M by linarith only [hm])
    (show 0 ≤ m+6*M by positivity)
  have hlarge := mul_nonneg hMp (show 0 ≤ M-1000000 by linarith only [hr.1])
  have ht1 : 0 ≤ 1000*m^2-30000000000*M := by linarith only [hsq,hlarge,hMp]
  have h1 := mul_nonneg (sq_nonneg M) ht1
  have h2 := mul_nonneg
    (show 0 ≤ (500/3)*(J+5)^2*M^2*m by positivity)
    (show 0 ≤ m-6000*(J+5)^4 by linarith only [h6])
  have hs8 := mul_nonneg (show 0 ≤ m-6000*(J+5)^4 by linarith only [h6])
    (show 0 ≤ m+6000*(J+5)^4 by positivity)
  have ht3 : 0 ≤ 3000*m^2-100000000000*(J+5)^8 := by
    linarith only [hs8,sq_nonneg ((J+5)^4)]
  have h3 := mul_nonneg (sq_nonneg M) ht3
  unfold errorPoly
  linarith only [h1,h2,h3]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
lemma direct_ideal (J M D m y : ℚ)
    (hm : m=6*M+center J-D+y) :
    idealPoly J M D m =
      M^2*m^2*(4*avgB J-114*(m-6*M)+4*y*m)-29964*M^3*m+
        (2/3)*D*M*m^3*(m-6*M) := by
  have hA : avgA J=center J+57/2 := by unfold avgA center; ring
  unfold idealPoly
  rw [hA]
  linear_combination (4*M^2*m^3)*hm

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
lemma direct_positive_margin (J : ℚ) (hJ : 40 ≤ J) :
    (500/3)*(J+5)^2+4000+280*(4*J^2+12*J+11) <
      4*avgB J-114*center J-4994 := by
  let x := J-40
  have hx : 0 ≤ x := by dsimp only [x]; linarith only [hJ]
  have hp : 0 < (81/8)*x^4+(6507/4)*x^3+(2318129/24)*x^2+
      (10023243/4)*x+23869418 := by positivity
  have he : (4*avgB J-114*center J-4994)-
      ((500/3)*(J+5)^2+4000+280*(4*J^2+12*J+11)) =
      (81/8)*x^4+(6507/4)*x^3+(2318129/24)*x^2+
        (10023243/4)*x+23869418 := by
    dsimp only [avgB,center,x]
    ring
  exact sub_pos.mp (he.symm ▸ hp)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
lemma direct_negative_margin (J : ℚ) (hJ : 40 ≤ J) :
    4*avgB J+56*center J+((500/3)*(J+5)^2+4000)+784*(3*J-1) <
      3000*(J+5)^4 := by
  let x := J-40
  have hx : 0 ≤ x := by dsimp only [x]; linarith only [hJ]
  have hp : 0 < (23919/8)*x^4+(2153493/4)*x^3+(872437811/24)*x^2+
      (4363352259/4)*x+12274678392 := by positivity
  have he : 3000*(J+5)^4-
      (4*avgB J+56*center J+((500/3)*(J+5)^2+4000)+784*(3*J-1)) =
      (23919/8)*x^4+(2153493/4)*x^3+(872437811/24)*x^2+
        (4363352259/4)*x+12274678392 := by
    dsimp only [avgB,center,x]
    ring
  exact sub_pos.mp (he.symm ▸ hp)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
lemma positive_direct (J M D y : ℚ) (hJ : 40 ≤ J)
    (hM : 1000*(J+5)^4 ≤ M) (hD : 0 ≤ D) (hD1 : D ≤ 12) (hy : 0 ≤ y) :
    0 < positivePoly J M D y := by
  let m := 6*M+center J-D+y
  have hmdef : m=6*M+center J-D+y := rfl
  have hr := direct_ranges J M hJ hM
  have hMp : 0 < M := by linarith only [hr.1]
  have hm6 : 6*M ≤ m := by dsimp only [m]; linarith only [hr.2.1,hD1,hy]
  have hmp : 0 < m := by linarith only [hm6,hMp]
  have hm7 : m ≤ 7*M+y := by dsimp only [m]; linarith only [hr.2.2.1,hD]
  have he := direct_error J M m hJ hM hm6
  have hd := direct_ideal J M D m y hmdef
  have hdiff :
      idealPoly J M D m-
        M^2*m^2*(4*avgB J-114*center J-4994+y*(4*m-114)) =
      114*D*M^2*m^2+4994*M^2*m*(m-6*M)+(2/3)*D*M*m^3*(m-6*M) := by
    rw [hd]
    linear_combination (-114*M^2*m^2)*hmdef
  have hd1 : 0 ≤ 114*D*M^2*m^2 := by positivity
  have hd2 : 0 ≤ 4994*M^2*m*(m-6*M) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hm6)
  have hd3 : 0 ≤ (2/3)*D*M*m^3*(m-6*M) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hm6)
  have hi : M^2*m^2*(4*avgB J-114*center J-4994+y*(4*m-114)) ≤
      idealPoly J M D m := by linarith only [hdiff,hd1,hd2,hd3]
  have hJ0 : 0 ≤ J := by linarith only [hJ]
  have hP : 0 ≤ 40*(4*J^2+12*J+11) := by positivity
  have hbound := mul_nonneg hP (show 0 ≤ 7*M+y-m by linarith only [hm7])
  have hyP := mul_nonneg hy
    (show 0 ≤ M-40*(4*J^2+12*J+11) by linarith only [hr.2.2.2])
  have hs : 40*(4*J^2+12*J+11)*m ≤ M*(280*(4*J^2+12*J+11)+y) := by
    linarith only [hbound,hyP]
  have hscaled := mul_le_mul_of_nonneg_left hs (show 0 ≤ M*m^2 by positivity)
  have hl : 40*(4*J^2+12*J+11)*M*m^3 ≤
      M^2*m^2*(280*(4*J^2+12*J+11)+y) := by linarith only [hscaled]
  have hyextra := mul_nonneg hy (show 0 ≤ 4*m-115 by linarith only [hm6,hr.1])
  have hmargin := direct_positive_margin J hJ
  have hcoeff : ((500/3)*(J+5)^2+4000)+(280*(4*J^2+12*J+11)+y) <
      4*avgB J-114*center J-4994+y*(4*m-114) := by linarith only [hyextra,hmargin]
  have hfinal := mul_lt_mul_of_pos_left hcoeff (show 0 < M^2*m^2 by positivity)
  change 0 < idealPoly J M D m-errorPoly J M m-40*(4*J^2+12*J+11)*M*m^3
  linarith only [he,hi,hl,hfinal]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
lemma negative_direct (J M D u : ℚ) (hJ : 40 ≤ J)
    (hM : 1000*(J+5)^4 ≤ M) (hD : 0 ≤ D) (hD1 : D ≤ 12)
    (hu : 0 ≤ u) (hu1 : u ≤ 7/8) :
    0 < negativePoly J M D u := by
  let v := (1/8:ℚ)+u
  let m := 6*M+center J-D-1/8-u
  have hv0 : 1/8 ≤ v := by dsimp only [v]; linarith only [hu]
  have hv1 : v ≤ 1 := by dsimp only [v]; linarith only [hu1]
  have hmdef : m=6*M+center J-D+(-v) := by dsimp only [m,v]; ring
  have hr := direct_ranges J M hJ hM
  have hMp : 0 < M := by linarith only [hr.1]
  have hm6 : 6*M ≤ m := by linarith only [hmdef,hr.2.1,hD1,hv1]
  have hmp : 0 < m := by linarith only [hm6,hMp]
  have hm7 : m ≤ 7*M := by linarith only [hmdef,hr.2.2.1,hD,hv0]
  have hs0 : 0 ≤ m-6*M := by linarith only [hm6]
  have hs1 : m-6*M ≤ center J := by linarith only [hmdef,hD,hv0]
  have he := direct_error J M m hJ hM hm6
  have hd := direct_ideal J M D m (-v) hmdef
  have hDs : D*(m-6*M) ≤ 12*center J := by
    calc
      _ ≤ 12*(m-6*M) := mul_le_mul_of_nonneg_right hD1 hs0
      _ ≤ _ := mul_le_mul_of_nonneg_left hs1 (by norm_num only)
  have hDm := mul_le_mul hm7 hDs
    (mul_nonneg hD hs0) (show 0 ≤ 7*M by positivity)
  have hscaled := mul_le_mul_of_nonneg_left hDm
    (show 0 ≤ (2/3)*M*m^2 by positivity)
  have hDcorr : (2/3)*D*M*m^3*(m-6*M) ≤ 56*center J*M^2*m^2 := by
    linarith only [hscaled]
  have hvterm := mul_nonneg (show 0 ≤ v-1/8 by linarith only [hv0])
    (show 0 ≤ 4*M^2*m^3 by positivity)
  have hn1 : 0 ≤ 114*M^2*m^2*(m-6*M) := mul_nonneg (by positivity) hs0
  have hn2 : 0 ≤ 29964*M^3*m := by positivity
  have hi : idealPoly J M D m ≤ M^2*m^2*(4*avgB J+56*center J-m/2) := by
    linarith only [hd,hDcorr,hvterm,hn1,hn2]
  have hmsq := mul_nonneg (show 0 ≤ 7*M-m by linarith only [hm7])
    (show 0 ≤ 7*M+m by positivity)
  have hlate := mul_nonneg (mul_nonneg (show 0 ≤ 16*(3*J-1) by linarith only [hJ]) (sq_nonneg m))
    (show 0 ≤ 49*M^2-m^2 by linarith only [hmsq])
  have hl : 16*(3*J-1)*m^4 ≤ M^2*m^2*(784*(3*J-1)) := by
    linarith only [hlate]
  have hmargin := direct_negative_margin J hJ
  have hmlo : 3000*(J+5)^4 ≤ m/2 := by linarith only [hM,hm6]
  have hcoeff : (4*avgB J+56*center J-m/2)+
      ((500/3)*(J+5)^2+4000)+784*(3*J-1) < 0 := by
    linarith only [hmargin,hmlo]
  have hfinal := mul_lt_mul_of_pos_left hcoeff (show 0 < M^2*m^2 by positivity)
  change 0 < -idealPoly J M D m-errorPoly J M m-16*(3*J-1)*m^4
  linarith only [he,hi,hl,hfinal]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem positive_at_shift (x t D y : ℚ) (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hD : 0 ≤ D) (hD1 : D ≤ 12) (hy : 0 ≤ y) :
    0 < positivePoly (x+40) (1000*(x+45)^4+t) D y := by
  apply positive_direct _ _ _ _ (by linarith only [hx]) _ hD hD1 hy
  rw [show x+40+5=x+45 by ring]
  linarith only [ht]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem negative_at_shift (x t D u : ℚ) (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hD : 0 ≤ D) (hD1 : D ≤ 12) (hu : 0 ≤ u) (hu1 : u ≤ 7/8) :
    0 < negativePoly (x+40) (1000*(x+45)^4+t) D u := by
  apply negative_direct _ _ _ _ (by linarith only [hx]) _ hD hD1 hu hu1
  rw [show x+40+5=x+45 by ring]
  linarith only [ht]

end M6ScalarRoot


namespace M6EvenSolution
theorem even_unequal_checked (m : ℕ) (hm : 151 ≤ m) (a b d : ℤ)
    (hb : 0 < b) (ha : b < a) (hs : 3*a < 4*b) :
    M6Pascal.upper (2*m) a b d ≠ M6Pascal.lower (2*m) a b d := by
  exact even_unequal M6ScalarRoot.positive_at_shift M6ScalarRoot.negative_at_shift
    (M6Dyadic.all_certificates M6Dyadic.certificate5 M6Dyadic.certificate6 M6Dyadic.certificate7 M6Dyadic.certificate8 M6Dyadic.certificate9 M6Dyadic.certificate10 M6Dyadic.certificate11 M6Dyadic.certificate12 M6Dyadic.certificate13 M6Dyadic.certificate14 M6Dyadic.certificate15 M6Dyadic.certificate16 M6Dyadic.certificate17 M6Dyadic.certificate18 M6Dyadic.certificate19 M6Dyadic.certificate20 M6Dyadic.certificate21 M6Dyadic.certificate22 M6Dyadic.certificate23 M6Dyadic.certificate24 M6Dyadic.certificate25 M6Dyadic.certificate26 M6Dyadic.certificate27 M6Dyadic.certificate28 M6Dyadic.certificate29 M6Dyadic.certificate30 M6Dyadic.certificate31 M6Dyadic.certificate32 M6Dyadic.certificate33 M6Dyadic.certificate34 M6Dyadic.certificate35 M6Dyadic.certificate36 M6Dyadic.certificate37 M6Dyadic.certificate38 M6Dyadic.certificate39) m hm a b d hb ha hs
end M6EvenSolution

theorem OMA.solution : OMA.R_mse_4815847_R1_H2_R2_H1_R1.H1 := by
  intro N hN hEven a b d _ha hb _haBound _hbBound _dBound _different hba _quad _z hslope
  let m := N/2
  have hNm : N = 2*m := by dsimp [m]; omega
  have hm : 151 ≤ m := by dsimp [m]; omega
  change M6Pascal.upper N a b d ≠ M6Pascal.lower N a b d
  rw [hNm]
  exact M6EvenSolution.even_unequal_checked m hm a b d hb hba hslope
