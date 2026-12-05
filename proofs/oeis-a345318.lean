import OMAStatements.S_oeis_a345318
import Mathlib

/-!
Proof of the conjecture of A345318: a(n) ~ (sqrt(3)/4) * n^2 (counting squeeze).
The sorted list of doubled squares is itself, so its median M lies in [n^2/2, n^2/2 + n + 1].
An entry at position i of a sorted list is at most v if more than i entries are at most v, and at
least v if at most i entries are below v. With r = sqrt 3 the k with |2k^2 - M| at most
(r/4 + eps) n^2 contain an interval of more than n/2 + 1 integers around [(r-1)/4 n, (r+1)/4 n],
and those with |2k^2 - M| below (r/4 - eps) n^2 lie in an interval of at most (n-1)/2 integers.
-/

namespace A345318P
open OMA.S_oeis_a345318

lemma srt_perm (l : List ℚ) : (l.mergeSort (fun x y => decide (x ≤ y))).Perm l :=
  List.mergeSort_perm _ _

lemma srt_pw (l : List ℚ) : (l.mergeSort (fun x y => decide (x ≤ y))).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun x y : ℚ => decide (x ≤ y))
    (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; exact le_trans h1 h2)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a b) l
  simpa using h

open Classical in
lemma idx_le (v : ℝ) : ∀ (s : List ℚ), s.Pairwise (· ≤ ·) → ∀ i : ℕ,
    i < s.countP (fun x : ℚ => decide ((x : ℝ) ≤ v)) → ((s.getD i 0 : ℚ) : ℝ) ≤ v := by
  intro s
  induction s with
  | nil => intro _ i hi; simp at hi
  | cons a t ih =>
    intro hs i hi
    rw [List.pairwise_cons] at hs
    cases i with
    | zero =>
      simp only [List.getD_cons_zero]
      rw [List.countP_pos_iff] at hi
      obtain ⟨x, hx, hxv⟩ := hi
      simp only [decide_eq_true_eq] at hxv
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact hxv
      · have : (a : ℝ) ≤ x := by exact_mod_cast hs.1 x hx'
        linarith
    | succ j =>
      simp only [List.getD_cons_succ]
      apply ih hs.2
      rw [List.countP_cons] at hi
      split_ifs at hi <;> omega

open Classical in
lemma idx_ge (v : ℝ) : ∀ (s : List ℚ), s.Pairwise (· ≤ ·) → ∀ i : ℕ, i < s.length →
    ((s.getD i 0 : ℚ) : ℝ) < v → i < s.countP (fun x : ℚ => decide ((x : ℝ) < v)) := by
  intro s
  induction s with
  | nil => intro _ i hi; simp at hi
  | cons a t ih =>
    intro hs i hi hv
    rw [List.pairwise_cons] at hs
    cases i with
    | zero =>
      simp only [List.getD_cons_zero] at hv
      rw [List.countP_cons]
      simp [hv]
    | succ j =>
      simp only [List.getD_cons_succ] at hv
      simp only [List.length_cons] at hi
      have hj : j < t.length := by omega
      have h1 := ih hs.2 j hj hv
      have hmem : t.getD j 0 ∈ t := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      have : (a : ℝ) ≤ t.getD j 0 := by exact_mod_cast hs.1 _ hmem
      have hav : (a : ℝ) < v := by linarith
      rw [List.countP_cons]
      simp [hav, h1]

open Classical in
lemma median_le (l : List ℚ) (hN : 0 < l.length) (v : ℝ)
    (h : l.length / 2 < l.countP (fun x : ℚ => decide ((x : ℝ) ≤ v))) : ((median l : ℚ) : ℝ) ≤ v := by
  have hc := (srt_perm l).countP_eq (fun x : ℚ => decide ((x : ℝ) ≤ v))
  rw [← hc] at h
  have h1 := idx_le v _ (srt_pw l) (l.length / 2) h
  have h2 := idx_le v _ (srt_pw l) ((l.length - 1) / 2) (by omega)
  unfold median
  push_cast
  linarith

open Classical in
lemma le_median (l : List ℚ) (hN : 0 < l.length) (v : ℝ)
    (h : l.countP (fun x : ℚ => decide ((x : ℝ) < v)) ≤ (l.length - 1) / 2) :
    v ≤ ((median l : ℚ) : ℝ) := by
  have hc := (srt_perm l).countP_eq (fun x : ℚ => decide ((x : ℝ) < v))
  have hl := (srt_perm l).length_eq
  rw [← hc] at h
  have h1 : v ≤ (((l.mergeSort (fun x y => decide (x ≤ y))).getD (l.length / 2) 0 : ℚ) : ℝ) := by
    by_contra hh
    have := idx_ge v _ (srt_pw l) (l.length / 2) (by omega) (not_le.1 hh)
    omega
  have h2 : v ≤ (((l.mergeSort (fun x y => decide (x ≤ y))).getD ((l.length - 1) / 2) 0 : ℚ) : ℝ) := by
    by_contra hh
    have := idx_ge v _ (srt_pw l) ((l.length - 1) / 2) (by omega) (not_le.1 hh)
    omega
  unfold median
  push_cast
  linarith

lemma countP_range' (n : ℕ) (p : ℕ → Bool) :
    (List.range' 1 n).countP p = ((Finset.Icc 1 n).filter (fun k => p k = true)).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    ((List.nodup_range' (step := 1) (by norm_num)).filter _)]
  congr 1
  ext k
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1, Finset.mem_filter,
    Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩

/-- the median of the doubled squares -/
lemma median_base (n : ℕ) (hn : 0 < n) :
    median ((List.range' 1 n).map fun k : ℕ => 2 * (k : ℚ) ^ 2)
      = (((n - 1) / 2 : ℕ) + 1 : ℚ) ^ 2 + ((n / 2 : ℕ) + 1 : ℚ) ^ 2 := by
  have hs : ((List.range' 1 n).map fun k : ℕ => 2 * (k : ℚ) ^ 2).mergeSort
      (fun x y => decide (x ≤ y)) = (List.range' 1 n).map fun k : ℕ => 2 * (k : ℚ) ^ 2 := by
    apply List.mergeSort_of_pairwise
    rw [List.pairwise_map]
    refine (List.pairwise_lt_range' (s := 1) (n := n)).imp ?_
    intro x y hxy
    simp only [decide_eq_true_eq]
    have : (x : ℚ) < y := by exact_mod_cast hxy
    have h0 : (0 : ℚ) ≤ x := by positivity
    nlinarith
  unfold median
  simp only [hs]
  have hg : ∀ i, i < n → ((List.range' 1 n).map fun k : ℕ => 2 * (k : ℚ) ^ 2).getD i 0
      = 2 * ((i : ℚ) + 1) ^ 2 := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp [add_comm]
  simp only [List.length_map, List.length_range']
  rw [hg _ (by omega), hg _ (by omega)]
  ring

lemma n_ge (eps n : ℝ) (he : 0 < eps) (he2 : eps ≤ 1 / 2) (hn : 5 ≤ eps * n) : 10 ≤ n := by
  have hnpos : 0 < n := by
    by_contra h
    simp only [not_le, not_lt] at h
    nlinarith
  nlinarith

lemma real_up (r eps n k M : ℝ) (hr : r ^ 2 = 3) (hr1 : 17 / 10 < r) (hr2 : r < 18 / 10)
    (he : 0 < eps) (he2 : eps ≤ 1 / 2) (hn : 5 ≤ eps * n) (hM1 : n ^ 2 / 2 ≤ M)
    (hM2 : M ≤ n ^ 2 / 2 + n + 1) (hk1 : ((r - 1) / 4 - eps / 5) * n ≤ k)
    (hk2 : k ≤ ((r + 1) / 4 + eps / 5) * n) : |2 * k ^ 2 - M| ≤ (r / 4 + eps) * n ^ 2 := by
  have hn0 := n_ge eps n he he2 hn
  have A : 0 ≤ ((r - 1) / 4 - eps / 5) * n := by
    have : 0 ≤ (r - 1) / 4 - eps / 5 := by linarith
    positivity
  have k0 : 0 ≤ k := le_trans A hk1
  have h1 : k ^ 2 ≤ (((r + 1) / 4 + eps / 5) * n) ^ 2 := pow_le_pow_left₀ k0 hk2 2
  have h2 : (((r - 1) / 4 - eps / 5) * n) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ A hk1 2
  have c1 : 2 * ((r + 1) / 4 + eps / 5) ^ 2 ≤ 1 / 2 + r / 4 + eps := by
    nlinarith [mul_nonneg he.le (sub_nonneg.2 hr2.le), mul_nonneg he.le (sub_nonneg.2 he2)]
  have c2 : 1 / 2 - r / 4 - 4 / 25 * eps ≤ 2 * ((r - 1) / 4 - eps / 5) ^ 2 := by
    nlinarith [mul_nonneg he.le (sub_nonneg.2 hr2.le), sq_nonneg eps]
  have n2 : 0 ≤ n ^ 2 := sq_nonneg n
  have e1 : 5 * n ≤ eps * n ^ 2 := by nlinarith
  have d1 := mul_le_mul_of_nonneg_right c1 n2
  have d2 := mul_le_mul_of_nonneg_right c2 n2
  rw [abs_le]
  constructor <;> nlinarith

lemma real_lo (r eps n k M : ℝ) (hr : r ^ 2 = 3) (hr1 : 17 / 10 < r) (hr2 : r < 18 / 10)
    (he : 0 < eps) (he2 : eps ≤ 1 / 2) (hn : 5 ≤ eps * n) (hM1 : n ^ 2 / 2 ≤ M)
    (hM2 : M ≤ n ^ 2 / 2 + n + 1) (hk0 : 0 ≤ k)
    (hd : |2 * k ^ 2 - M| < (r / 4 - eps) * n ^ 2) :
    ((r - 1) / 4 + eps / 5) * n ≤ k ∧ k ≤ ((r + 1) / 4 - eps / 5) * n := by
  have hn0 := n_ge eps n he he2 hn
  have n2 : 0 ≤ n ^ 2 := sq_nonneg n
  have e1 : 5 * n ≤ eps * n ^ 2 := by nlinarith
  rw [abs_lt] at hd
  constructor
  · by_contra h
    simp only [not_le, not_lt] at h
    have h1 : k ^ 2 < (((r - 1) / 4 + eps / 5) * n) ^ 2 := pow_lt_pow_left₀ h hk0 (by norm_num)
    have c1 : 2 * ((r - 1) / 4 + eps / 5) ^ 2 ≤ 1 / 2 - r / 4 + eps := by
      nlinarith [mul_nonneg he.le (sub_nonneg.2 hr2.le), mul_nonneg he.le (sub_nonneg.2 he2)]
    have d1 := mul_le_mul_of_nonneg_right c1 n2
    nlinarith
  · by_contra h
    simp only [not_le, not_lt] at h
    have B : 0 ≤ ((r + 1) / 4 - eps / 5) * n := by
      have : 0 ≤ (r + 1) / 4 - eps / 5 := by linarith
      positivity
    have h1 : (((r + 1) / 4 - eps / 5) * n) ^ 2 < k ^ 2 := pow_lt_pow_left₀ h B (by norm_num)
    have c2 : 1 / 2 + r / 4 - 14 / 25 * eps ≤ 2 * ((r + 1) / 4 - eps / 5) ^ 2 := by
      nlinarith [mul_nonneg he.le (sub_nonneg.2 hr2.le), sq_nonneg eps]
    have d2 := mul_le_mul_of_nonneg_right c2 n2
    nlinarith

lemma median_base_bounds (n : ℕ) (hn : 0 < n) :
    (n : ℝ) ^ 2 / 2 ≤ ((median ((List.range' 1 n).map fun k : ℕ => 2 * (k : ℚ) ^ 2) : ℚ) : ℝ) ∧
    ((median ((List.range' 1 n).map fun k : ℕ => 2 * (k : ℚ) ^ 2) : ℚ) : ℝ)
      ≤ (n : ℝ) ^ 2 / 2 + n + 1 := by
  rw [median_base n hn]
  push_cast
  have h1 : (((n - 1) / 2 : ℕ) : ℝ) + ((n / 2 : ℕ) : ℝ) + 1 = n := by
    have : (n - 1) / 2 + n / 2 + 1 = n := by omega
    exact_mod_cast this
  have h2 : (((n - 1) / 2 : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
    have : (n - 1) / 2 ≤ n / 2 := by omega
    exact_mod_cast this
  have h3 : ((n / 2 : ℕ) : ℝ) ≤ (((n - 1) / 2 : ℕ) : ℝ) + 1 := by
    have : n / 2 ≤ (n - 1) / 2 + 1 := by omega
    exact_mod_cast this
  constructor <;> nlinarith

lemma sqrt3 : Real.sqrt 3 ^ 2 = 3 ∧ 17 / 10 < Real.sqrt 3 ∧ Real.sqrt 3 < 18 / 10 := by
  refine ⟨Real.sq_sqrt (by norm_num), ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

open Classical in
lemma upper (n : ℕ) (eps : ℝ) (he : 0 < eps) (he2 : eps ≤ 1 / 2) (hn : 5 ≤ eps * n) :
    (a n : ℝ) ≤ (Real.sqrt 3 / 4 + eps) * (n : ℝ) ^ 2 := by
  obtain ⟨hr, hr1, hr2⟩ := sqrt3
  have hn10 := n_ge eps n he he2 hn
  have hnpos : 0 < n := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  obtain ⟨hM1, hM2⟩ := median_base_bounds n hnpos
  unfold a medianAbsDev
  apply median_le
  · simpa using hnpos
  rw [List.map_map, List.countP_map, countP_range']
  simp only [List.length_map, List.length_range']
  set lo : ℝ := ((Real.sqrt 3 - 1) / 4 - eps / 5) * n with hlo
  set hi : ℝ := ((Real.sqrt 3 + 1) / 4 + eps / 5) * n with hhi
  have hlo0 : 0 < lo := by
    have : 0 < (Real.sqrt 3 - 1) / 4 - eps / 5 := by linarith
    positivity
  have hhi0 : 0 ≤ hi := by
    have : 0 ≤ (Real.sqrt 3 + 1) / 4 + eps / 5 := by linarith
    positivity
  have hhin : hi ≤ n := by
    have : (Real.sqrt 3 + 1) / 4 + eps / 5 ≤ 1 := by linarith
    rw [hhi]; nlinarith
  have hsub : Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊ ⊆ (Finset.Icc 1 n).filter (fun k =>
      ((fun x : ℚ => decide ((x : ℝ) ≤ (Real.sqrt 3 / 4 + eps) * (n : ℝ) ^ 2)) ∘
        ((fun x : ℚ => |x - median ((List.range' 1 n).map fun k : ℕ => 2 * (k : ℚ) ^ 2)|) ∘
          fun k : ℕ => 2 * (k : ℚ) ^ 2)) k = true) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : lo ≤ k := Nat.ceil_le.1 hk.1
    have hk2 : (k : ℝ) ≤ hi := (Nat.le_floor_iff hhi0).1 hk.2
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : (0 : ℝ) < k := by linarith
      have : 0 < k := by exact_mod_cast this
      omega
    · have : (k : ℝ) ≤ n := by linarith
      exact_mod_cast this
    · simp only [Function.comp, decide_eq_true_eq]
      push_cast
      exact real_up _ eps n k _ hr hr1 hr2 he he2 hn hM1 hM2 hk1 hk2
  refine lt_of_lt_of_le ?_ (Finset.card_le_card hsub)
  rw [Nat.card_Icc]
  have b1 : hi < ⌊hi⌋₊ + 1 := Nat.lt_floor_add_one hi
  have b2 : (⌈lo⌉₊ : ℝ) < lo + 1 := Nat.ceil_lt_add_one hlo0.le
  have b3 : hi - lo = n / 2 + 2 * (eps / 5 * n) := by rw [hhi, hlo]; ring
  have b4 : (n : ℝ) + 2 + 2 * (⌈lo⌉₊ : ℝ) < 2 * ((⌊hi⌋₊ : ℝ) + 1) := by nlinarith
  have b5 : n + 2 + 2 * ⌈lo⌉₊ < 2 * (⌊hi⌋₊ + 1) := by exact_mod_cast b4
  omega

open Classical in
lemma lower (n : ℕ) (eps : ℝ) (he : 0 < eps) (he2 : eps ≤ 1 / 2) (hn : 5 ≤ eps * n) :
    (Real.sqrt 3 / 4 - eps) * (n : ℝ) ^ 2 ≤ (a n : ℝ) := by
  obtain ⟨hr, hr1, hr2⟩ := sqrt3
  have hn10 := n_ge eps n he he2 hn
  have hnpos : 0 < n := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  obtain ⟨hM1, hM2⟩ := median_base_bounds n hnpos
  unfold a medianAbsDev
  apply le_median
  · simpa using hnpos
  rw [List.map_map, List.countP_map, countP_range']
  simp only [List.length_map, List.length_range']
  set lo : ℝ := ((Real.sqrt 3 - 1) / 4 + eps / 5) * n with hlo
  set hi : ℝ := ((Real.sqrt 3 + 1) / 4 - eps / 5) * n with hhi
  have hlo0 : 0 ≤ lo := by
    have : 0 ≤ (Real.sqrt 3 - 1) / 4 + eps / 5 := by linarith
    positivity
  have hhi0 : 0 ≤ hi := by
    have : 0 ≤ (Real.sqrt 3 + 1) / 4 - eps / 5 := by linarith
    positivity
  have hsub : (Finset.Icc 1 n).filter (fun k =>
      ((fun x : ℚ => decide ((x : ℝ) < (Real.sqrt 3 / 4 - eps) * (n : ℝ) ^ 2)) ∘
        ((fun x : ℚ => |x - median ((List.range' 1 n).map fun k : ℕ => 2 * (k : ℚ) ^ 2)|) ∘
          fun k : ℕ => 2 * (k : ℚ) ^ 2)) k = true) ⊆ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊ := by
    intro k hk
    rw [Finset.mem_filter] at hk
    have hk' := hk.2
    simp only [Function.comp, decide_eq_true_eq] at hk'
    push_cast at hk'
    obtain ⟨g1, g2⟩ := real_lo _ eps n k _ hr hr1 hr2 he he2 hn hM1 hM2 (Nat.cast_nonneg k) hk'
    rw [Finset.mem_Icc]
    exact ⟨Nat.ceil_le.2 g1, (Nat.le_floor_iff hhi0).2 g2⟩
  refine le_trans (Finset.card_le_card hsub) ?_
  rw [Nat.card_Icc]
  have b1 : (⌊hi⌋₊ : ℝ) ≤ hi := Nat.floor_le hhi0
  have b2 : lo ≤ (⌈lo⌉₊ : ℝ) := Nat.le_ceil lo
  have b3 : hi - lo = n / 2 - 2 * (eps / 5 * n) := by rw [hhi, hlo]; ring
  have b4 : 2 * ((⌊hi⌋₊ : ℝ) + 1) + 2 ≤ (n : ℝ) + 2 * (⌈lo⌉₊ : ℝ) := by nlinarith
  have b5 : 2 * (⌊hi⌋₊ + 1) + 2 ≤ n + 2 * ⌈lo⌉₊ := by exact_mod_cast b4
  omega

open Filter Asymptotics in
theorem final :
    IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n => Real.sqrt 3 / 4 * (n : ℝ) ^ 2) := by
  obtain ⟨hr, hr1, hr2⟩ := sqrt3
  rw [IsEquivalent, isLittleO_iff]
  intro c hc
  set eps : ℝ := min (c * (Real.sqrt 3 / 4)) (1 / 2) with heps
  have he : 0 < eps := by
    rw [heps]; apply lt_min
    · have : 0 < Real.sqrt 3 / 4 := by linarith
      positivity
    · norm_num
  have he2 : eps ≤ 1 / 2 := min_le_right _ _
  have he3 : eps ≤ c * (Real.sqrt 3 / 4) := min_le_left _ _
  filter_upwards [eventually_ge_atTop ⌈5 / eps⌉₊] with n hn
  have hn' : 5 ≤ eps * n := by
    have h1 : 5 / eps ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
    rw [div_le_iff₀ he] at h1
    linarith
  have hu := upper n eps he he2 hn'
  have hl := lower n eps he he2 hn'
  have n2 : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
  have hm := mul_le_mul_of_nonneg_right he3 n2
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt 3 / 4 * (n : ℝ) ^ 2), abs_le]
  constructor <;> nlinarith
end A345318P

theorem OMA.solution : type_of% @OMA.S_oeis_a345318.main := A345318P.final
