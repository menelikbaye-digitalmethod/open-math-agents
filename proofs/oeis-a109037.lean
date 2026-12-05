import OMAStatements.S_oeis_a109037
import Mathlib

/-!
# Proof of oeis-a109037 (Growth of irreducible triangular partitions)

We prove that for every `K : ℕ`, every sufficiently large non-triangular `n`
admits at least `K` distinct absolutely irreducible triangular partitions,
and hence `absoluteCount n` is unbounded.

The proof has three elementary ingredients:
1. A coarsening (reduction) lemma: any triangular partition `p` of a
   non-triangular `n` with a large part `t` that cannot merge with any
   nonempty sub-multiset of `p.erase t` into a triangular number can be
   reduced to an absolutely irreducible partition whose unique maximum is `t`.
2. An explicit representation lemma: for every `c ≥ 1`, every integer
   `u ≥ 26 * c ^ 3` can be written as a sum of copies of `T (2 * c)`,
   `T (2 * c + 1)`, and `T (2 * c + 2)`, all of which are triangular and
   strictly greater than `d` when `c = Nat.sqrt d + 1`.
3. For large `n = T m + d` (`1 ≤ d ≤ m`) and each `j ∈ {1, ..., K}`, we
   construct a starting triangular partition with unique maximum `T (m - j)`:
   - when `d ^ 2 > 2 * (K + 1) * m`, using `T (m - j)`, the largest triangular
     number `T a ≤ n - T (m - j)`, and `1`s;
   - when `d ^ 2 ≤ 2 * (K + 1) * m`, using `T (m - j)`, the largest triangular
     number `T a ≤ n - T (m - j) - 26 * c ^ 3`, and parts `≥ T (2 * c) > d`.
-/

namespace OMA.P_oeis_a109037

open OMA.S_oeis_a109037

private def tri (k : ℕ) : ℕ := k * (k + 1) / 2

private lemma two_mul_tri (k : ℕ) : 2 * tri k = k * (k + 1) := by
  unfold tri
  have h : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
  exact Nat.mul_div_cancel' h

private lemma tri_succ (k : ℕ) : tri (k + 1) = tri k + k + 1 := by
  have h1 := two_mul_tri (k + 1)
  have h2 := two_mul_tri k
  nlinarith only [h1, h2]

private lemma tri_strictMono : StrictMono tri := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [tri_succ]
  omega

private lemma tri_mono : Monotone tri := tri_strictMono.monotone

private lemma isTri_tri (k : ℕ) : IsTri (tri k) := ⟨k, rfl⟩

private lemma not_isTri_between {k x : ℕ} (h1 : tri k < x) (h2 : x < tri (k + 1)) :
    ¬ IsTri x := by
  rintro ⟨r, hr⟩
  change tri r = x at hr
  have hkr : k < r := tri_strictMono.lt_iff_lt.mp (hr ▸ h1)
  have hrk : r < k + 1 := tri_strictMono.lt_iff_lt.mp (hr ▸ h2)
  omega

private lemma isTri_between_pred_succ {m x : ℕ} (hm : 1 ≤ m)
    (h1 : tri (m - 1) < x) (h2 : x < tri (m + 1)) (hx : IsTri x) : x = tri m := by
  rcases hx with ⟨r, hr⟩
  change tri r = x at hr
  have hlt1 : m - 1 < r := tri_strictMono.lt_iff_lt.mp (hr ▸ h1)
  have hlt2 : r < m + 1 := tri_strictMono.lt_iff_lt.mp (hr ▸ h2)
  have hrm : r = m := by omega
  rw [← hr, hrm]

private lemma exists_tri_floor (n : ℕ) : ∃ m, tri m ≤ n ∧ n < tri (m + 1) := by
  induction n with
  | zero => exact ⟨0, by simp [tri], by simp [tri]⟩
  | succ n ih =>
    rcases ih with ⟨m, hm1, hm2⟩
    by_cases h : n + 1 = tri (m + 1)
    · refine ⟨m + 1, le_of_eq h.symm, ?_⟩
      rw [h]
      conv_rhs => rw [tri_succ]
      omega
    · exact ⟨m, by omega, by omega⟩

private lemma tri_sub_le (m j : ℕ) (hj : j ≤ m) : tri m - tri (m - j) ≤ j * m := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp
  · have h1 := two_mul_tri m
    have h2 := two_mul_tri (m - j)
    have hle : tri (m - j) ≤ tri m := tri_mono (Nat.sub_le m j)
    have hmul : 2 * (tri m - tri (m - j)) ≤ 2 * (j * m) := by
      zify [hle, hj] at h1 h2 ⊢
      nlinarith only [h1, h2, show (1 : ℤ) ≤ j by exact_mod_cast hjpos]
    omega

private lemma tri_sub_ge (m j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    m - j + 1 ≤ tri m - tri (m - j) := by
  have h1 : m - j + 1 ≤ m := by omega
  have h2 : tri (m - j + 1) ≤ tri m := tri_mono h1
  rw [tri_succ] at h2
  omega

private lemma multiset_sum_le_sum {a b : Multiset ℕ} (h : a ≤ b) : a.sum ≤ b.sum := by
  have hadd := congrArg Multiset.sum (Multiset.sub_add_cancel h)
  simp only [Multiset.sum_add] at hadd
  omega

private lemma exists_absIrred_with_max :
    ∀ k : ℕ, ∀ {n t : ℕ} {p : Multiset ℕ},
      p.card ≤ k →
      p.sum = n →
      (∀ x ∈ p, 0 < x ∧ IsTri x) →
      t ∈ p →
      (p.erase t).sum < t →
      (∀ s ≤ p.erase t, s ≠ 0 → ¬ IsTri (t + s.sum)) →
      ∃ q : Nat.Partition n, AbsolutelyIrreducible q ∧ t ∈ q.parts ∧ ∀ x ∈ q.parts, x ≤ t := by
  intro k
  induction k with
  | zero =>
    intro n t p hcard _ _ ht _ _
    have hpos : 0 < p.card := Multiset.card_pos_iff_exists_mem.mpr ⟨t, ht⟩
    omega
  | succ k ih =>
    intro n t p hcard hsum hpos ht hrest hno
    by_cases hirr : ∀ s ≤ p, 2 ≤ s.card → ¬ IsTri s.sum
    · refine ⟨⟨p, fun hx => (hpos _ hx).1, hsum⟩, ⟨fun x hx => (hpos x hx).2, hirr⟩, ht, ?_⟩
      intro x hx
      by_cases hxt : x = t
      · exact le_of_eq hxt
      · have hxe : x ∈ p.erase t := (Multiset.mem_erase_of_ne hxt).mpr hx
        have hle : x ≤ (p.erase t).sum := Multiset.le_sum_of_mem hxe
        omega
    · push Not at hirr
      rcases hirr with ⟨s, hsp, hscard, hstri⟩
      have htns : t ∉ s := by
        intro hts
        have hse : s.erase t ≤ p.erase t := Multiset.erase_le_erase t hsp
        have hsnz : s.erase t ≠ 0 := by
          intro h0
          have hc : (s.erase t).card + 1 = s.card := by
            have := congrArg Multiset.card (Multiset.cons_erase hts)
            simpa using this
          rw [h0, Multiset.card_zero] at hc
          omega
        have hssum : t + (s.erase t).sum = s.sum := by
          have := Multiset.cons_erase hts
          conv_rhs => rw [← this]
          simp
        exact hno (s.erase t) hse hsnz (hssum.symm ▸ hstri)
      have hsle : s ≤ p.erase t := by
        rw [Multiset.le_iff_count]
        intro a
        by_cases hat : a = t
        · subst hat
          rw [Multiset.count_eq_zero.mpr htns]
          exact Nat.zero_le _
        · rw [Multiset.count_erase_of_ne hat]
          exact Multiset.le_iff_count.mp hsp a
      let p' : Multiset ℕ := s.sum ::ₘ (p - s)
      have hcard' : p'.card ≤ k := by
        have hsub : (p - s).card = p.card - s.card := Multiset.card_sub hsp
        simp only [p', Multiset.card_cons, hsub]
        have hle : s.card ≤ p.card := Multiset.card_le_card hsp
        omega
      have hsum' : p'.sum = n := by
        simp only [p', Multiset.sum_cons]
        have hadd : (p - s) + s = p := Multiset.sub_add_cancel hsp
        have := congrArg Multiset.sum hadd
        simp only [Multiset.sum_add] at this
        omega
      have hspos : 0 < s.sum := by
        have hne : s ≠ 0 := by
          intro h0
          rw [h0, Multiset.card_zero] at hscard
          omega
        rcases Multiset.exists_mem_of_ne_zero hne with ⟨y, hy⟩
        have hypos : 0 < y := (hpos y (Multiset.mem_of_le hsp hy)).1
        have hyle : y ≤ s.sum := Multiset.le_sum_of_mem hy
        omega
      have hpos' : ∀ x ∈ p', 0 < x ∧ IsTri x := by
        intro x hx
        simp only [p', Multiset.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨hspos, hstri⟩
        · exact hpos x (Multiset.mem_of_le (Multiset.sub_le_self p s) hx)
      have ht' : t ∈ p' := by
        simp only [p', Multiset.mem_cons]
        right
        rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_eq_zero.mpr htns]
        simpa using Multiset.count_pos.mpr ht
      have hsne : s.sum ≠ t := by
        have hle : s.sum ≤ (p.erase t).sum := multiset_sum_le_sum hsle
        omega
      have herase_eq : p'.erase t = s.sum ::ₘ ((p.erase t) - s) := by
        dsimp only [p']
        rw [Multiset.erase_cons_tail _ hsne]
        congr 1
        ext a
        by_cases hat : a = t
        · subst hat
          rw [Multiset.count_erase_self, Multiset.count_sub, Multiset.count_sub,
            Multiset.count_erase_self, Multiset.count_eq_zero.mpr htns]
          omega
        · rw [Multiset.count_erase_of_ne hat, Multiset.count_sub, Multiset.count_sub,
            Multiset.count_erase_of_ne hat]
      have hrest' : (p'.erase t).sum < t := by
        rw [herase_eq, Multiset.sum_cons]
        have hadd : ((p.erase t) - s) + s = p.erase t := Multiset.sub_add_cancel hsle
        have := congrArg Multiset.sum hadd
        simp only [Multiset.sum_add] at this
        omega
      have hno' : ∀ s' ≤ p'.erase t, s' ≠ 0 → ¬ IsTri (t + s'.sum) := by
        intro s' hs' hne'
        rw [herase_eq] at hs'
        by_cases hmem : s.sum ∈ s'
        · have hsub : s'.erase s.sum ≤ (p.erase t) - s := by
            have := Multiset.erase_le_erase s.sum hs'
            simpa using this
          have hle_orig : s'.erase s.sum + s ≤ p.erase t := by
            calc s'.erase s.sum + s
                ≤ ((p.erase t) - s) + s := add_le_add hsub le_rfl
              _ = p.erase t := Multiset.sub_add_cancel hsle
          have hnz_orig : s'.erase s.sum + s ≠ 0 := by
            intro h0
            have hc := congrArg Multiset.card h0
            simp only [Multiset.card_add, Multiset.card_zero] at hc
            omega
          have hsum_eq : (s'.erase s.sum + s).sum = s'.sum := by
            rw [Multiset.sum_add]
            have := Multiset.cons_erase hmem
            conv_rhs => rw [← this]
            simp [add_comm]
          rw [← hsum_eq]
          exact hno _ hle_orig hnz_orig
        · have hsub : s' ≤ (p.erase t) - s := by
            rw [Multiset.le_iff_count]
            intro a
            by_cases ha : a = s.sum
            · subst ha
              rw [Multiset.count_eq_zero.mpr hmem]
              exact Nat.zero_le _
            · have := Multiset.le_iff_count.mp hs' a
              rwa [Multiset.count_cons_of_ne ha] at this
          exact hno s' (hsub.trans (Multiset.sub_le_self _ _)) hne'
      exact ih hcard' hsum' hpos' ht' hrest' hno'

private lemma tri_two_mul (c : ℕ) : tri (2 * c) = c * (2 * c + 1) := by
  have h := two_mul_tri (2 * c)
  nlinarith only [h]

private lemma tri_two_mul_add_one (c : ℕ) : tri (2 * c + 1) = (c + 1) * (2 * c + 1) := by
  rw [tri_succ, tri_two_mul]
  ring

private lemma tri_two_mul_add_two (c : ℕ) :
    tri (2 * c + 2) = (c + 2) * (2 * c + 1) + 1 := by
  rw [tri_succ, tri_two_mul_add_one]
  ring

private lemma exists_tri_decomp_ge (c u : ℕ) (hc : 1 ≤ c) (hu : 26 * c ^ 3 ≤ u) :
    ∃ q : Multiset ℕ, q.sum = u ∧ ∀ x ∈ q, IsTri x ∧ tri (2 * c) ≤ x := by
  let z := u % (2 * c + 1)
  have hz_lt : z < 2 * c + 1 := Nat.mod_lt u (by omega)
  have hT2 : tri (2 * c + 2) = (c + 2) * (2 * c + 1) + 1 := tri_two_mul_add_two c
  have hbound : z * tri (2 * c + 2) + (c ^ 2 + c) * (2 * c + 1) ≤ u := by
    have h1 : z ≤ 2 * c := by omega
    nlinarith only [hc, hu, h1, hT2]
  let u1 := u - z * tri (2 * c + 2)
  have hu1_eq : u1 + z * tri (2 * c + 2) = u := Nat.sub_add_cancel (by omega)
  have hdvd1 : 2 * c + 1 ∣ u1 := by
    have hmod : u = (u / (2 * c + 1)) * (2 * c + 1) + z := by
      have hdm := Nat.div_add_mod u (2 * c + 1)
      have hcomm := mul_comm (2 * c + 1) (u / (2 * c + 1))
      omega
    have hle_div : z * (c + 2) ≤ u / (2 * c + 1) := by
      nlinarith only [hmod, hu1_eq, hT2]
    refine ⟨u / (2 * c + 1) - z * (c + 2), ?_⟩
    zify [hle_div] at hmod hu1_eq hT2 ⊢
    nlinarith only [hmod, hu1_eq, hT2]
  let q1 := u1 / (2 * c + 1)
  have hq1_eq : q1 * (2 * c + 1) = u1 := Nat.div_mul_cancel hdvd1
  have hq1_ge : c ^ 2 + c ≤ q1 := by nlinarith only [hbound, hu1_eq, hq1_eq]
  let y := q1 % c
  have hy_lt : y < c := Nat.mod_lt q1 (by omega)
  have hy_bound : y * (c + 1) ≤ q1 := by nlinarith only [hq1_ge, hy_lt]
  have hdvd2 : c ∣ q1 - y * (c + 1) := by
    have hmod : q1 = (q1 / c) * c + y := by
      have hdm := Nat.div_add_mod q1 c
      have hcomm := mul_comm c (q1 / c)
      omega
    have hle_div : y ≤ q1 / c := by nlinarith only [hmod, hy_bound, hc]
    refine ⟨q1 / c - y, ?_⟩
    zify [hy_bound, hle_div] at hmod ⊢
    nlinarith only [hmod]
  let x := (q1 - y * (c + 1)) / c
  have hx_eq : x * c = q1 - y * (c + 1) := Nat.div_mul_cancel hdvd2
  have hlin : x * c + y * (c + 1) = q1 := by omega
  have hsum : x * tri (2 * c) + y * tri (2 * c + 1) + z * tri (2 * c + 2) = u := by
    rw [tri_two_mul, tri_two_mul_add_one]
    have hmul : (x * c + y * (c + 1)) * (2 * c + 1) = u1 := by
      rw [hlin, hq1_eq]
    nlinarith only [hmul, hu1_eq]
  refine ⟨Multiset.replicate x (tri (2 * c)) + Multiset.replicate y (tri (2 * c + 1)) +
      Multiset.replicate z (tri (2 * c + 2)), ?_, ?_⟩
  · simp [hsum]
  · intro t ht
    simp only [Multiset.mem_add, Multiset.mem_replicate] at ht
    rcases ht with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · exact ⟨isTri_tri _, le_rfl⟩
    · exact ⟨isTri_tri _, tri_mono (by omega)⟩
    · exact ⟨isTri_tri _, tri_mono (by omega)⟩

private lemma exists_partition_for_shift (K m n j' : ℕ)
    (hM : 104 ^ 4 * (32 * (K + 1)) ^ 3 + 10 * (K + 1) ^ 2 + 100 ≤ m)
    (hm1 : tri m < n) (hm2 : n < tri (m + 1))
    (hj1 : 1 ≤ j') (hjK : j' ≤ K) :
    ∃ q : Nat.Partition n, AbsolutelyIrreducible q ∧
      tri (m - j') ∈ q.parts ∧ ∀ x ∈ q.parts, x ≤ tri (m - j') := by
  have hKm : 10 * (K + 1) ^ 2 + 100 ≤ m := by omega
  have hK_le_sq : K ≤ (K + 1) ^ 2 := by nlinarith only []
  have hKm_lin : 10 * K + 100 ≤ m := by omega
  set d := n - tri m with hd_def
  have hd1 : 1 ≤ d := by omega
  have hdm : d ≤ m := by
    rw [tri_succ] at hm2
    omega
  have hjm : j' ≤ m := by omega
  have ht_lt_n : tri (m - j') < n := lt_of_le_of_lt (tri_mono (Nat.sub_le m j')) hm1
  set r := n - tri (m - j') with hr_def
  have hr_le : r ≤ (K + 1) * m := by
    have h1 := tri_sub_le m j' hjm
    have h2 : tri (m - j') ≤ tri m := tri_mono (Nat.sub_le m j')
    have h3 : r = (tri m - tri (m - j')) + d := by omega
    nlinarith only [h1, h3, hdm, hjK]
  have hr_ge : m - j' + 1 ≤ r := by
    have h1 := tri_sub_ge m j' hj1 hjm
    have h2 : tri (m - j') ≤ tri m := tri_mono (Nat.sub_le m j')
    omega
  have hr_lt_t : r < tri (m - j') := by
    have h2t := two_mul_tri (m - j')
    have hmj : m - K ≤ m - j' := by omega
    have hK_le_m : K ≤ m := by omega
    have hsq : 2 * ((K + 1) * m) < (m - K) * (m - K + 1) := by
      zify [hK_le_m] at hKm_lin ⊢
      nlinarith only [hKm_lin, show (0 : ℤ) ≤ K by positivity]
    have hle_mul : (m - K) * (m - K + 1) ≤ (m - j') * (m - j' + 1) :=
      Nat.mul_le_mul hmj (by omega)
    omega
  by_cases hcase : 2 * (K + 1) * m < d ^ 2
  · rcases exists_tri_floor r with ⟨a, ha1, ha2⟩
    have ha_pos : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      subst ha0
      simp [tri] at ha2
      omega
    have ha_sq : a ^ 2 ≤ 2 * (K + 1) * m := by
      have h2a := two_mul_tri a
      nlinarith only [h2a, ha1, hr_le]
    have ha_lt_d : a < d := by nlinarith only [ha_sq, hcase]
    have ha_lt_gap : a < m - j' + 1 := by
      have hK_le_m : K ≤ m := by omega
      have hsq : 2 * (K + 1) * m < (m - K) ^ 2 := by
        zify [hK_le_m] at hKm ⊢
        nlinarith only [hKm, show (0 : ℤ) ≤ K by positivity]
      have hlt : a < m - K := by nlinarith only [ha_sq, hsq]
      omega
    set u := r - tri a
    have hu_le_a : u ≤ a := by
      rw [tri_succ] at ha2
      omega
    have hu_lt_d : u < d := by omega
    have hu_lt_gap : u < m - j' + 1 := by omega
    let p : Multiset ℕ := tri (m - j') ::ₘ tri a ::ₘ Multiset.replicate u 1
    refine exists_absIrred_with_max p.card le_rfl ?_ ?_ ?_ ?_ ?_
    · simp only [p, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
      omega
    · intro x hx
      simp only [p, Multiset.mem_cons, Multiset.mem_replicate] at hx
      rcases hx with rfl | rfl | ⟨_, rfl⟩
      · exact ⟨by have h := two_mul_tri (m - j'); have hmj : 1 ≤ m - j' := (by omega); nlinarith only [h, hmj], isTri_tri _⟩
      · exact ⟨by have h := two_mul_tri a; nlinarith only [h, ha_pos], isTri_tri _⟩
      · exact ⟨by omega, isTri_tri 1⟩
    · simp [p]
    · simp only [p, Multiset.erase_cons_head, Multiset.sum_cons, Multiset.sum_replicate,
        smul_eq_mul, mul_one]
      omega
    · intro s hs hne
      simp only [p, Multiset.erase_cons_head] at hs
      by_cases hmem : tri a ∈ s
      · have hs_ge : tri a ≤ s.sum := Multiset.le_sum_of_mem hmem
        have hs_le : s.sum ≤ r := by
          have := multiset_sum_le_sum hs
          simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
          omega
        refine not_isTri_between (k := m) ?_ ?_
        · omega
        · omega
      · have hs_rep : s ≤ Multiset.replicate u 1 := by
          rw [Multiset.le_iff_count]
          intro x
          by_cases hx : x = tri a
          · subst hx
            rw [Multiset.count_eq_zero.mpr hmem]
            exact Nat.zero_le _
          · have := Multiset.le_iff_count.mp hs x
            rwa [Multiset.count_cons_of_ne hx] at this
        have hs_pos : 1 ≤ s.sum := by
          rcases Multiset.exists_mem_of_ne_zero hne with ⟨y, hy⟩
          have hy1 : y = 1 := (Multiset.mem_replicate.mp (Multiset.mem_of_le hs_rep hy)).2
          have hyle : y ≤ s.sum := Multiset.le_sum_of_mem hy
          omega
        have hs_le : s.sum ≤ u := by
          have := multiset_sum_le_sum hs_rep
          simpa using this
        refine not_isTri_between (k := m - j') ?_ ?_
        · omega
        · rw [tri_succ]
          omega
  · push Not at hcase
    set c := Nat.sqrt d + 1 with hc_def
    have hc1 : 1 ≤ c := by omega
    have hTc_gt_d : d < tri (2 * c) := by
      have hsq : d < c ^ 2 := by
        simpa [sq] using Nat.lt_succ_sqrt d
      rw [tri_two_mul]
      nlinarith only [hsq, hc1]
    have hc2_le : c ^ 2 ≤ 4 * d := by
      have hsq : Nat.sqrt d * Nat.sqrt d ≤ d := Nat.sqrt_le d
      have hle : Nat.sqrt d ≤ d := Nat.sqrt_le_self d
      nlinarith only [hsq, hle, hd1, hc_def]
    have hc4_le : c ^ 4 ≤ 32 * (K + 1) * m := by
      have h1 : c ^ 4 = (c ^ 2) ^ 2 := by ring
      nlinarith only [h1, hc2_le, hcase]
    have h104c : 104 * c ^ 3 < m := by
      by_contra hle
      push Not at hle
      have hpow1 : m ^ 4 ≤ (104 * c ^ 3) ^ 4 := Nat.pow_le_pow_left hle 4
      have hpow2 : (104 * c ^ 3) ^ 4 = 104 ^ 4 * (c ^ 4) ^ 3 := by ring
      have hpow3 : (c ^ 4) ^ 3 ≤ (32 * (K + 1) * m) ^ 3 := Nat.pow_le_pow_left hc4_le 3
      have hpow4 : 104 ^ 4 * (32 * (K + 1) * m) ^ 3 =
          (104 ^ 4 * (32 * (K + 1)) ^ 3) * m ^ 3 := by ring
      have hm_gt : 104 ^ 4 * (32 * (K + 1)) ^ 3 < m := by omega
      have hstrict : (104 ^ 4 * (32 * (K + 1)) ^ 3) * m ^ 3 < m * m ^ 3 :=
        Nat.mul_lt_mul_of_pos_right hm_gt (pow_pos (show 0 < m by omega) 3)
      have hm4 : m * m ^ 3 = m ^ 4 := by ring
      omega
    have h26c_lt : 26 * c ^ 3 < m - j' + 1 := by omega
    have hr_sub_pos : 1 ≤ r - 26 * c ^ 3 := by omega
    rcases exists_tri_floor (r - 26 * c ^ 3) with ⟨a, ha1, ha2⟩
    have ha_pos : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      subst ha0
      simp [tri] at ha2
      omega
    have ha_sq : a ^ 2 ≤ 2 * (K + 1) * m := by
      have h2a := two_mul_tri a
      have hta_le : tri a ≤ r := le_trans ha1 (Nat.sub_le _ _)
      nlinarith only [h2a, hta_le, hr_le]
    have h4a_lt : 4 * a < m := by
      have h32 : 32 * (K + 1) < m := by
        have h1 : 32 * (K + 1) ≤ (32 * (K + 1)) ^ 3 :=
          Nat.le_self_pow (by omega : 3 ≠ 0) (32 * (K + 1))
        omega
      nlinarith only [ha_sq, h32]
    set u := r - tri a
    have hu_ge : 26 * c ^ 3 ≤ u := by omega
    have hu_le : u ≤ 26 * c ^ 3 + a := by
      rw [tri_succ] at ha2
      omega
    have hu_lt_gap : u < m - j' + 1 := by omega
    rcases exists_tri_decomp_ge c u hc1 hu_ge with ⟨q, hq_sum, hq_mem⟩
    let p : Multiset ℕ := tri (m - j') ::ₘ tri a ::ₘ q
    refine exists_absIrred_with_max p.card le_rfl ?_ ?_ ?_ ?_ ?_
    · simp only [p, Multiset.sum_cons, hq_sum]
      have hta_le : tri a ≤ r := le_trans ha1 (Nat.sub_le _ _)
      omega
    · intro x hx
      simp only [p, Multiset.mem_cons] at hx
      rcases hx with rfl | rfl | hxq
      · exact ⟨by have h := two_mul_tri (m - j'); have hmj : 1 ≤ m - j' := (by omega); nlinarith only [h, hmj], isTri_tri _⟩
      · exact ⟨by have h := two_mul_tri a; nlinarith only [h, ha_pos], isTri_tri _⟩
      · rcases hq_mem x hxq with ⟨htri, hge⟩
        exact ⟨by omega, htri⟩
    · simp [p]
    · simp only [p, Multiset.erase_cons_head, Multiset.sum_cons, hq_sum]
      have hta_le : tri a ≤ r := le_trans ha1 (Nat.sub_le _ _)
      omega
    · intro s hs hne
      simp only [p, Multiset.erase_cons_head] at hs
      by_cases hmem : tri a ∈ s
      · let s' := s.erase (tri a)
        have hs'_le : s' ≤ q := by
          have := Multiset.erase_le_erase (tri a) hs
          simpa [s'] using this
        have hs_sum : s.sum = tri a + s'.sum := by
          have := Multiset.cons_erase hmem
          conv_lhs => rw [← this]
          simp [s']
        have hta_le : tri a ≤ r := le_trans ha1 (Nat.sub_le _ _)
        have hs'_le_u : s'.sum ≤ u := by
          have := multiset_sum_le_sum hs'_le
          omega
        intro htri_sum
        have hgt_pred : tri (m - 1) < tri (m - j') + s.sum := by
          have hsucc : tri m = tri (m - 1) + (m - 1) + 1 := by
            have := tri_succ (m - 1)
            rwa [Nat.sub_add_cancel (by omega)] at this
          omega
        have hlt_succ : tri (m - j') + s.sum < tri (m + 1) := by omega
        have heq_tm : tri (m - j') + s.sum = tri m :=
          isTri_between_pred_succ (by omega) hgt_pred hlt_succ htri_sum
        have hcomp_sum : (q - s').sum = d := by
          have hadd := congrArg Multiset.sum (Multiset.sub_add_cancel hs'_le)
          simp only [Multiset.sum_add] at hadd
          omega
        have hcomp_ne : q - s' ≠ 0 := by
          intro h0
          rw [h0, Multiset.sum_zero] at hcomp_sum
          omega
        rcases Multiset.exists_mem_of_ne_zero hcomp_ne with ⟨x, hx⟩
        have hxq : x ∈ q := Multiset.mem_of_le (Multiset.sub_le_self q s') hx
        have hxd : d < x := lt_of_lt_of_le hTc_gt_d (hq_mem x hxq).2
        have hxle : x ≤ (q - s').sum := Multiset.le_sum_of_mem hx
        omega
      · have hs_q : s ≤ q := by
          rw [Multiset.le_iff_count]
          intro x
          by_cases hx : x = tri a
          · subst hx
            rw [Multiset.count_eq_zero.mpr hmem]
            exact Nat.zero_le _
          · have := Multiset.le_iff_count.mp hs x
            rwa [Multiset.count_cons_of_ne hx] at this
        have hs_pos : 1 ≤ s.sum := by
          rcases Multiset.exists_mem_of_ne_zero hne with ⟨y, hy⟩
          have hyq : y ∈ q := Multiset.mem_of_le hs_q hy
          have hyd : d < y := lt_of_lt_of_le hTc_gt_d (hq_mem y hyq).2
          have hyle : y ≤ s.sum := Multiset.le_sum_of_mem hy
          omega
        have hs_le : s.sum ≤ u := by
          have := multiset_sum_le_sum hs_q
          omega
        refine not_isTri_between (k := m - j') ?_ ?_
        · omega
        · rw [tri_succ]
          omega

private lemma first_conjunct (K : ℕ) :
    ∃ N, ∀ n ≥ N, ¬ IsTri n → K ≤ absoluteCount n := by
  let M := 104 ^ 4 * (32 * (K + 1)) ^ 3 + 10 * (K + 1) ^ 2 + 100
  refine ⟨tri M, fun n hn hntri => ?_⟩
  rcases exists_tri_floor n with ⟨m, hm1, hm2⟩
  have hm1_lt : tri m < n := lt_of_le_of_ne hm1 (fun h => hntri ⟨m, h⟩)
  have hMm : M ≤ m := by
    have hlt : tri M < tri (m + 1) := lt_of_le_of_lt hn hm2
    have := tri_strictMono.lt_iff_lt.mp hlt
    omega
  have hK_le_m : K ≤ m := by
    have h1 : K ≤ (K + 1) ^ 2 := by nlinarith only []
    omega
  have hchoice : ∀ j : Fin K, ∃ q : {p : Nat.Partition n // AbsolutelyIrreducible p},
      tri (m - (j.1 + 1)) ∈ q.1.parts ∧ ∀ x ∈ q.1.parts, x ≤ tri (m - (j.1 + 1)) := by
    intro j
    rcases exists_partition_for_shift K m n (j.1 + 1) hMm hm1_lt hm2 (by omega) j.2 with
      ⟨q, hq, hmem, hmax⟩
    exact ⟨⟨q, hq⟩, hmem, hmax⟩
  choose f hf_mem hf_max using hchoice
  have hinj : Function.Injective f := by
    intro j1 j2 hfeq
    have h1 : tri (m - (j1.1 + 1)) ≤ tri (m - (j2.1 + 1)) :=
      hf_max j2 _ (hfeq ▸ hf_mem j1)
    have h2 : tri (m - (j2.1 + 1)) ≤ tri (m - (j1.1 + 1)) :=
      hf_max j1 _ (hfeq.symm ▸ hf_mem j2)
    have heq : tri (m - (j1.1 + 1)) = tri (m - (j2.1 + 1)) := le_antisymm h1 h2
    have hsub : m - (j1.1 + 1) = m - (j2.1 + 1) := tri_strictMono.injective heq
    have hj1m : j1.1 + 1 ≤ m := by omega
    have hj2m : j2.1 + 1 ≤ m := by omega
    exact Fin.ext (by omega)
  have hcard := Nat.card_le_card_of_injective f hinj
  simpa [absoluteCount] using hcard

end OMA.P_oeis_a109037

theorem OMA.solution : type_of% @OMA.S_oeis_a109037.main := by
  refine ⟨OMA.P_oeis_a109037.first_conjunct, fun K => ?_⟩
  rcases OMA.P_oeis_a109037.first_conjunct K with ⟨N, hN⟩
  refine ⟨OMA.P_oeis_a109037.tri (N + 1) + 1, hN _ ?_ ?_⟩
  · have h2 := OMA.P_oeis_a109037.two_mul_tri (N + 1)
    nlinarith only [h2]
  · refine OMA.P_oeis_a109037.not_isTri_between (k := N + 1) (by omega) ?_
    conv_rhs => rw [OMA.P_oeis_a109037.tri_succ]
    omega
