import OMAReductions.R_Erdos1135_erdos_1135_R2

/-! Affine and orbit lemmas for the cycle exclusion step of Erdős Problem 1135. -/

namespace OMA.R_Erdos1135_erdos_1135_R2_H2_R1

open Finset Function

open OMA.R_Erdos1135_erdos_1135_R2
  (shortcut_rec small_descent no_large_cycle affine_identity product_identity orbit_correction)

variable {T : ℕ → ℕ}

lemma affine_insert_last {k : ℕ} {A : Finset ℕ} (hA : A ⊆ range k) (n : ℕ) :
    3 ^ (insert k A).card * n +
        ∑ i ∈ insert k A, 2 ^ i * 3 ^ ((insert k A).filter fun j => i < j).card =
      3 * (3 ^ A.card * n + ∑ i ∈ A, 2 ^ i * 3 ^ (A.filter fun j => i < j).card) + 2 ^ k := by
  have hlt {i : ℕ} (hi : i ∈ A) : i < k := mem_range.mp (hA hi)
  have hk : k ∉ A := fun hi => (lt_irrefl k) (hlt hi)
  have hlast : ((insert k A).filter fun j => k < j) = ∅ := by
    ext i
    simp only [mem_filter, mem_insert, notMem_empty, iff_false, not_and]
    rintro (rfl | hi) hki
    · omega
    · exact (not_lt_of_ge (hlt hi).le) hki
  have hterm (i : ℕ) (hi : i ∈ A) :
      2 ^ i * 3 ^ ((insert k A).filter fun j => i < j).card =
        3 * (2 ^ i * 3 ^ (A.filter fun j => i < j).card) := by
    rw [filter_insert, if_pos (hlt hi), card_insert_of_notMem (fun h => hk (mem_filter.mp h).1),
      pow_succ]
    ring
  rw [card_insert_of_notMem hk, sum_insert hk, hlast, card_empty, pow_zero, mul_one,
    sum_congr rfl hterm, ← mul_sum, pow_succ]
  ring

/-- Integer endpoints force every prescribed bit to be the actual parity. -/
lemma affine_converse (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (k n m : ℕ) (S : Finset ℕ) (hS : S ⊆ range k)
    (he : 2 ^ k * m = 3 ^ S.card * n + ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card) :
    T^[k] n = m ∧ S = (range k).filter (fun i => T^[i] n % 2 = 1) := by
  induction k generalizing m S with
  | zero =>
    have h : S = ∅ := by simpa using hS
    subst S
    simp_all
  | succ k ih =>
    rw [range_add_one] at hS
    by_cases hk : k ∈ S
    · set A := S.erase k with hAeq
      have hS' : S = insert k A := (insert_erase hk).symm
      have hA : A ⊆ range k := by
        intro i hi
        have hmem := mem_erase.mp hi
        exact (mem_insert.mp (hS hmem.2)).resolve_left hmem.1
      rw [hS', affine_insert_last hA, pow_succ, mul_assoc] at he
      set B := 3 ^ A.card * n + ∑ i ∈ A, 2 ^ i * 3 ^ (A.filter fun j => i < j).card with hB
      have hd : 2 ^ k ∣ 3 * B := by
        refine ⟨2 * m - 1, ?_⟩
        rw [Nat.mul_sub_left_distrib, mul_one]
        omega
      have hc : (2 ^ k).Coprime 3 := (by decide : (2 : ℕ).Coprime 3).pow_left k
      obtain ⟨v, hv⟩ := hc.dvd_of_dvd_mul_left hd
      obtain ⟨hv', hA'⟩ := ih v A hA hv.symm
      have hstep : 2 * m = 3 * v + 1 := by
        rw [hv, show 3 * (2 ^ k * v) + 2 ^ k = 2 ^ k * (3 * v + 1) by ring] at he
        exact Nat.eq_of_mul_eq_mul_left (by positivity) he
      have hodd : v % 2 = 1 := by omega
      constructor
      · rw [iterate_succ_apply', hv', hT]
        simp only [if_neg (by omega : v % 2 ≠ 0)]
        omega
      · rw [hS', hA', range_add_one, filter_insert, hv', if_pos hodd]
    · have hS' : S ⊆ range k := by
        intro i hi
        exact (mem_insert.mp (hS hi)).resolve_left (fun e => hk (e ▸ hi))
      rw [pow_succ, mul_assoc] at he
      obtain ⟨hv, hword⟩ := ih (2 * m) S hS' he
      constructor
      · rw [iterate_succ_apply', hv, hT]
        simp
      · rw [range_add_one, filter_insert, hv, if_neg (by omega : 2 * m % 2 ≠ 1)]
        exact hword

lemma iterate_le_two (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {n : ℕ} (hn : n ≤ 2) (i : ℕ) : T^[i] n ≤ 2 := by
  induction i with
  | zero => exact hn
  | succ i ih =>
    rw [iterate_succ_apply', hT]
    generalize T^[i] n = x at ih ⊢
    interval_cases x <;> decide

/-- Rotate a positive nontrivial cycle to its minimum and take its least positive period. -/
lemma minimal_cycle (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {n k : ℕ} (hn : 2 < n) (hk : 0 < k) (hfix : T^[k] n = n) :
    ∃ m d : ℕ, 2048 < m ∧ 0 < d ∧ T^[d] m = m ∧
      (∀ i, m ≤ T^[i] m) ∧ Set.InjOn (fun i => T^[i] m) (Set.Iio d) := by
  classical
  let hex : ∃ x : ℕ, ∃ i : ℕ, T^[i] n = x := ⟨n, 0, rfl⟩
  let m := Nat.find hex
  obtain ⟨i, hi⟩ : ∃ i : ℕ, T^[i] n = m := Nat.find_spec hex
  have hmin (j : ℕ) : m ≤ T^[j] m := by
    refine Nat.find_min' hex ⟨j + i, ?_⟩
    rw [iterate_add_apply, hi]
  have hmfix : T^[k] m = m := by
    rw [← hi, ← iterate_add_apply, add_comm k i, iterate_add_apply, hfix]
  have hm2 : 2 < m := by
    by_contra! hsmall
    have hperiod : IsPeriodicPt T k n := hfix
    have hc : T^[k - i % k] m = n := by
      rw [← hi, ← hperiod.iterate_mod_apply i, ← iterate_add_apply,
        Nat.sub_add_cancel (Nat.mod_lt i hk).le, hfix]
    have hh := iterate_le_two hT hsmall (k - i % k)
    rw [hc] at hh
    omega
  have hm : 2048 < m := by
    by_contra! hsmall
    let r : Fin 2047 := ⟨m - 2, by omega⟩
    obtain ⟨j, hj⟩ := small_descent T (funext hT) r
    have hr : r.val + 2 = m := by dsimp [r]; omega
    rw [hr] at hj
    exact (not_lt_of_ge (hmin j.val)) hj
  let hper : ∃ d : ℕ, 0 < d ∧ T^[d] m = m := ⟨k, hk, hmfix⟩
  let d := Nat.find hper
  have ⟨hd, hdfix⟩ := Nat.find_spec hper
  refine ⟨m, d, hm, hd, hdfix, hmin, ?_⟩
  have no_repeat (a b : ℕ) (hb : b < d) (hab : a < b) (he : T^[a] m = T^[b] m) : False := by
    have ht := congrArg (T^[d - a]) he
    rw [← iterate_add_apply, ← iterate_add_apply, Nat.sub_add_cancel (by omega : a ≤ d),
      show d - a + b = (b - a) + d by omega, iterate_add_apply, hdfix] at ht
    have hbd : d ≤ b - a := Nat.find_min' hper ⟨by omega, ht.symm⟩
    omega
  intro a ha b hb he
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (no_repeat a b hb hab he).elim
  · exact hab
  · exact (no_repeat b a ha hab he.symm).elim

/-- The affine statement exactly excludes positive Collatz cycles other than 1 and 2. -/
lemma target_iff_no_nontrivial_cycle
    (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2) :
    OMA.R_Erdos1135_erdos_1135_R2.H2 ↔ ∀ n k : ℕ, 2 < n → 0 < k → T^[k] n ≠ n := by
  constructor
  · intro h n k hn hk he
    obtain ⟨m, d, hm, hd, hfix, hmin, _⟩ := minimal_cycle hT hn hk he
    exact no_large_cycle h hT m d hd (fun i => hm.trans_le (hmin i)) hfix
  · intro h k n S hn hS hc _ _ he
    have hk : 0 < k := by
      have hcard := card_le_card hS
      rw [card_range] at hcard
      omega
    exact h n k (by omega) hk (affine_converse hT k n n S hS he).1

/-- At the minimum of a nontrivial cycle the first two states are odd, and the minimum
is not divisible by three. -/
lemma cycle_min_residues (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {m d : ℕ} (hm : 2 < m) (hd : 0 < d) (hfix : T^[d] m = m)
    (hmin : ∀ i, m ≤ T^[i] m) : m % 4 = 3 ∧ m % 3 ≠ 0 := by
  have h1 := hmin 1
  have h2 := hmin 2
  change m ≤ T m at h1
  change m ≤ T (T m) at h2
  have ho : m % 2 ≠ 0 := by
    intro he
    rw [hT, if_pos he] at h1
    omega
  have hm4 : m % 4 = 3 := by
    by_contra hbad
    have he' : ((3 * m + 1) / 2) % 2 = 0 := by omega
    simp only [hT, if_neg ho, if_pos he'] at h2
    omega
  have step3 (x : ℕ) (hx : x % 3 ≠ 0) : T x % 3 ≠ 0 := by
    rw [hT]
    split <;> omega
  have stay3 (i : ℕ) : T^[i] (T m) % 3 ≠ 0 := by
    induction i with
    | zero =>
      change T m % 3 ≠ 0
      rw [hT, if_neg ho]
      omega
    | succ i ih => rw [iterate_succ_apply']; exact step3 _ ih
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [iterate_succ_apply] at hfix
  exact ⟨hm4, hfix ▸ stay3 e⟩

lemma descent_test_sound (T : ℕ → ℕ) (n j y : ℕ)
    (h : Nat.rec (fun x => decide (x < n)) (fun _ f x => if x < n then true else f (T x))
      j y = true) : ∃ i, T^[i] y < n := by
  induction j generalizing y with
  | zero => exact ⟨0, of_decide_eq_true h⟩
  | succ j ih =>
    change (if y < n then true else
      Nat.rec (fun x => decide (x < n)) (fun _ f x => if x < n then true else f (T x))
        j (T y)) = true at h
    split at h
    next hy => exact ⟨0, hy⟩
    next _ =>
      obtain ⟨i, hi⟩ := ih (T y) h
      exact ⟨i + 1, by simpa only [iterate_succ_apply] using hi⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
/-- Finite descent for the only two possible residues of a cycle minimum. -/
lemma small_minimum_descent (T : ℕ → ℕ)
    (hT : T = fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (b : ℕ) (hb : b < 6) :
    let drops (n : ℕ) : ℕ → ℕ → Bool := Nat.rec (fun x => decide (x < n))
      (fun _ f x => if x < n then true else f (T x))
    ((List.range 128).all fun r =>
      let q := b * 128 + r
      drops (12 * q + 7) 81 (12 * q + 7) && drops (12 * q + 11) 81 (12 * q + 11)) = true := by
  subst T
  interval_cases b <;> decide +kernel

lemma cycle_min_gt_8192 (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {n : ℕ} (h4 : n % 4 = 3) (h3 : n % 3 ≠ 0)
    (hmin : ∀ i, n ≤ T^[i] n) : 8192 < n := by
  by_contra! hsmall
  let b := n / 12 / 128
  let r := n / 12 % 128
  have hb : b < 6 := by dsimp [b]; omega
  have hr : r ∈ List.range 128 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hq : b * 128 + r = n / 12 := by dsimp [b, r]; omega
  have hres : n = 12 * (n / 12) + 7 ∨ n = 12 * (n / 12) + 11 := by omega
  have hc := List.all_eq_true.mp (small_minimum_descent T (funext hT) b hb) r hr
  dsimp only at hc
  rw [hq] at hc
  obtain hr | hr := hres
  · obtain ⟨j, hj⟩ := descent_test_sound T _ 81 _ (Bool.and_eq_true_iff.mp hc).1
    rw [← hr] at hj
    exact (not_lt_of_ge (hmin j)) hj
  · obtain ⟨j, hj⟩ := descent_test_sound T _ 81 _ (Bool.and_eq_true_iff.mp hc).2
    rw [← hr] at hj
    exact (not_lt_of_ge (hmin j)) hj

/-- A positive cycle has slope strictly less than one before the odd corrections. -/
lemma cycle_slope_lt (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hfix : T^[d] n = n) :
    3 ^ ((range d).filter fun i => T^[i] n % 2 = 1).card < 2 ^ d := by
  let odds := fun k => (range k).filter fun i => T^[i] n % 2 = 1
  have ha := affine_identity (x := fun i => T^[i] n) (odds := odds)
    (shortcut_rec hT n) (fun _ => rfl) d
  change 2 ^ d * T^[d] n = 3 ^ (odds d).card * n + _ at ha
  rw [hfix] at ha
  have hle : 3 ^ (odds d).card ≤ 2 ^ d :=
    le_of_mul_le_mul_right (by omega : 3 ^ (odds d).card * n ≤ 2 ^ d * n) hn
  have hodd : 3 ^ (odds d).card % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have heven : 2 ^ d % 2 = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    simp [pow_succ]
  change 3 ^ (odds d).card < 2 ^ d
  omega

/-- Distinct odd inputs give a sharper slope bound than using only their minimum. -/
lemma cycle_sixth_bound (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (b : ℕ) {n d : ℕ} (hlow : ∀ i, 2 * b + 3 ≤ T^[i] n) (hfix : T^[d] n = n)
    (hinj : Set.InjOn (fun i => T^[i] n) (Set.Iio d)) :
    let s := ((range d).filter fun i => T^[i] n % 2 = 1).card
    (2 * b + 1) * (2 ^ d) ^ 6 ≤ (2 * b + 1 + 2 * s) * (3 ^ s) ^ 6 := by
  let odds := fun k => (range k).filter fun i => T^[i] n % 2 = 1
  let s := (odds d).card
  let P := ∏ i ∈ odds d, (3 * T^[i] n + 1)
  let D := ∏ i ∈ odds d, (3 * T^[i] n)
  have hs : Set.InjOn (fun i => T^[i] n) (odds d) :=
    fun _ hi _ hj he => hinj (mem_range.mp (mem_filter.mp hi).1)
      (mem_range.mp (mem_filter.mp hj).1) he
  have hc : (2 * b + 1) * P ^ 6 ≤ (2 * (b + s) + 1) * D ^ 6 :=
    orbit_correction b _ _ (fun _ hi => (mem_filter.mp hi).2) (fun i _ => hlow i) hs
  have hp := product_identity (x := fun i => T^[i] n) (odds := odds)
    (shortcut_rec hT n) (fun _ => rfl) d
  change (2 ^ d * T^[d] n) * D = (3 ^ s * n) * P at hp
  rw [hfix] at hp
  have hn : 0 < n := by have h := hlow 0; change 2 * b + 3 ≤ n at h; omega
  have hD : 0 < D := prod_pos fun i _ => Nat.mul_pos (by decide) (by have := hlow i; omega)
  have hpd : 2 ^ d * D = 3 ^ s * P := by
    rw [mul_right_comm (2 ^ d) n D, mul_right_comm (3 ^ s) n P] at hp
    exact Nat.eq_of_mul_eq_mul_right hn hp
  change (2 * b + 1) * (2 ^ d) ^ 6 ≤ (2 * b + 1 + 2 * s) * (3 ^ s) ^ 6
  apply le_of_mul_le_mul_right _ (show 0 < D ^ 6 by positivity)
  calc
    _ = (2 * b + 1) * (2 ^ d * D) ^ 6 := by ring
    _ = (3 ^ s) ^ 6 * ((2 * b + 1) * P ^ 6) := by rw [hpd]; ring
    _ ≤ (3 ^ s) ^ 6 * ((2 * (b + s) + 1) * D ^ 6) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

set_option maxRecDepth 12000 in
/-- The first power of two above `3^s` fails the sixth-power bound for `s < 200`. -/
lemma finite_cycle_gap : ∀ s : Fin 200,
    (8191 + 2 * s.val) * (3 ^ s.val) ^ 6 < 8191 * (2 ^ ((3 ^ s.val).log2 + 1)) ^ 6 := by
  decide +kernel

lemma cycle_odds_ge_200 (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {n d : ℕ} (hd : 0 < d) (hfix : T^[d] n = n) (hmin : ∀ i, 8193 ≤ T^[i] n)
    (hinj : Set.InjOn (fun i => T^[i] n) (Set.Iio d)) :
    200 ≤ ((range d).filter fun i => T^[i] n % 2 = 1).card := by
  let s := ((range d).filter fun i => T^[i] n % 2 = 1).card
  have hlt : 3 ^ s < 2 ^ d := cycle_slope_lt hT (by have h := hmin 0; exact lt_of_lt_of_le (by decide) h) hd hfix
  have hc : 8191 * (2 ^ d) ^ 6 ≤ (8191 + 2 * s) * (3 ^ s) ^ 6 :=
    cycle_sixth_bound hT 4095 hmin hfix hinj
  have hlog := (Nat.log2_lt (by positivity : 3 ^ s ≠ 0)).mpr hlt
  have hpow : 2 ^ ((3 ^ s).log2 + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hlog
  have hpow6 : 8191 * (2 ^ ((3 ^ s).log2 + 1)) ^ 6 ≤ 8191 * (2 ^ d) ^ 6 := by gcongr
  change 200 ≤ s
  by_contra! hsmall
  exact (not_lt_of_ge (hpow6.trans hc)) (finite_cycle_gap ⟨s, hsmall⟩)

lemma cycle_period_ge_317 {s d : ℕ} (hs : 200 ≤ s) (hd : 3 ^ s < 2 ^ d) : 317 ≤ d := by
  have hle : (3 : ℕ) ^ 200 ≤ 3 ^ s := Nat.pow_le_pow_right (by decide) hs
  have hlog := (Nat.log2_lt (by positivity : (3 : ℕ) ^ 200 ≠ 0)).mpr (hle.trans_lt hd)
  have hvalue : ((3 : ℕ) ^ 200).log2 = 316 := by decide +kernel
  rw [hvalue] at hlog
  exact hlog

/-- The step into the minimum of a nontrivial cycle must be a halving. -/
lemma cycle_last_even (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hfix : T^[d] n = n)
    (hmin : ∀ i, n ≤ T^[i] n) : T^[d - 1] n % 2 = 0 := by
  have hstep : T (T^[d - 1] n) = n := by
    have hidx : (d - 1).succ = d := by omega
    rw [← iterate_succ_apply' T (d - 1) n, hidx, hfix]
  by_contra hbad
  rw [hT, if_neg hbad] at hstep
  have hh := hmin (d - 1)
  omega

/-- If the last even-to-odd transition is the only one, all the odd positions
are an initial interval. This lemma just uses the parity of the finite word. -/
lemma odd_word_of_one_transition (x : ℕ → ℕ) {d : ℕ} (hd : 0 < d)
    (hlast : x (d - 1) % 2 = 0) (hreturn : x d % 2 = 1)
    (hc : ((range d).filter fun i => x i % 2 = 0 ∧ x (i + 1) % 2 = 1).card ≤ 1) :
    ∃ s < d, (range d).filter (fun i => x i % 2 = 1) = range s := by
  classical
  let B := (range d).filter fun i => x i % 2 = 0 ∧ x (i + 1) % 2 = 1
  have hmem : d - 1 ∈ B := mem_filter.mpr
    ⟨mem_range.mpr (by omega), hlast, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)]⟩
  let hex : ∃ i : ℕ, i < d ∧ x i % 2 = 0 := ⟨d - 1, by omega, hlast⟩
  let s := Nat.find hex
  have ⟨hs, he⟩ := Nat.find_spec hex
  have htail (j : ℕ) (hj : s + j < d) : x (s + j) % 2 = 0 := by
    induction j with
    | zero => exact he
    | succ j ih =>
      have he' := ih (by omega)
      by_contra! ho
      have hnext : x (s + j + 1) % 2 = 1 := by rw [Nat.add_assoc]; omega
      have hnew : s + j ∈ B := mem_filter.mpr ⟨mem_range.mpr (by omega), he', hnext⟩
      have hsame := card_le_one_iff.mp hc hnew hmem
      omega
  refine ⟨s, hs, ?_⟩
  ext i
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hi, ho⟩
    by_contra! hsi
    have hh := htail (i - s) (by omega)
    rw [Nat.add_sub_of_le hsi] at hh
    omega
  · intro hi
    have hh := Nat.find_min hex hi
    exact ⟨hi.trans hs, by omega⟩

lemma affine_initial_block (s n : ℕ) :
    (3 ^ (range s).card * n + ∑ i ∈ range s, 2 ^ i * 3 ^ ((range s).filter fun j => i < j).card) +
        2 ^ s = 3 ^ s * (n + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [range_add_one, affine_insert_last (Subset.rfl : range s ⊆ range s)]
    calc
      _ = 3 * ((3 ^ (range s).card * n + ∑ i ∈ range s, 2 ^ i *
          3 ^ ((range s).filter fun j => i < j).card) + 2 ^ s) := by rw [pow_succ]; ring
      _ = _ := by rw [ih, pow_succ]; ring

/-- When the odd positions form one initial block, the cycle equation reduces to
the classical two-exponent equation using `(n + 1) / 2^s`. -/
lemma initial_block_equation (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {n d s : ℕ} (hs : s ≤ d) (hfix : T^[d] n = n)
    (hword : (range d).filter (fun i => T^[i] n % 2 = 1) = range s) :
    ∃ q : ℕ, 0 < q ∧ n + 1 = 2 ^ s * q ∧
      2 ^ (s + (d - s)) * q + 1 = 3 ^ s * q + 2 ^ (d - s) := by
  let odds := fun k => (range k).filter fun i => T^[i] n % 2 = 1
  have ha := affine_identity (x := fun i => T^[i] n) (odds := odds)
    (shortcut_rec hT n) (fun _ => rfl) d
  change 2 ^ d * T^[d] n = 3 ^ (odds d).card * n + _ at ha
  have hS : odds d = range s := hword
  rw [hfix, hS] at ha
  have hbase : 2 ^ d * n + 2 ^ s = 3 ^ s * (n + 1) := by
    rw [ha]
    exact affine_initial_block s n
  have hleft : 2 ^ s * (2 ^ (d - s) * n + 1) = 2 ^ d * n + 2 ^ s := by
    rw [Nat.mul_add, mul_one, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hs]
  have hc : (2 ^ s).Coprime (3 ^ s) := ((by decide : (2 : ℕ).Coprime 3).pow_left s).pow_right s
  obtain ⟨q, hq⟩ := hc.dvd_of_dvd_mul_left (show 2 ^ s ∣ 3 ^ s * (n + 1) from
    ⟨2 ^ (d - s) * n + 1, (hleft.trans hbase).symm⟩)
  have hqpos : 0 < q := Nat.pos_of_ne_zero (by intro he; simp [he] at hq)
  have hfact : 2 ^ (d - s) * n + 1 = 3 ^ s * q := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ s by positivity)
    rw [hleft, hbase, hq]
    ring
  refine ⟨q, hqpos, hq, ?_⟩
  have hh : 2 ^ (s + (d - s)) * q = 2 ^ (d - s) * (n + 1) := by rw [pow_add, hq]; ring
  rw [hh, ← hfact]
  ring

/-- A solution of the two-exponent equation really gives the indicated cycle. -/
lemma periodic_of_initial_block_equation
    (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {s e q : ℕ} (hs : 2 ≤ s) (hq : 0 < q)
    (he : 2 ^ (s + e) * q + 1 = 3 ^ s * q + 2 ^ e) :
    ∃ n : ℕ, 2 < n ∧ T^[s + e] n = n ∧
      (range (s + e)).filter (fun i => T^[i] n % 2 = 1) = range s := by
  let n := 2 ^ s * q - 1
  have hq' : n + 1 = 2 ^ s * q := by
    dsimp [n]
    have : 0 < (2 : ℕ) ^ s * q := by positivity
    omega
  have hn : 2 < n := by
    have hle : 4 ≤ (2 : ℕ) ^ s := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hs
    have hle' : (2 : ℕ) ^ s ≤ 2 ^ s * q := by
      simpa using Nat.mul_le_mul_left (2 ^ s) hq
    omega
  have he' : 2 ^ e * (n + 1) + 1 = 3 ^ s * q + 2 ^ e := by
    calc
      _ = 2 ^ (s + e) * q + 1 := by rw [hq', pow_add]; ring
      _ = _ := he
  have hcore : 2 ^ e * n + 1 = 3 ^ s * q := by rw [mul_add, mul_one] at he'; omega
  have hg : 2 ^ (s + e) * n + 2 ^ s = 3 ^ s * (n + 1) := by
    calc
      _ = 2 ^ s * (2 ^ e * n + 1) := by rw [pow_add]; ring
      _ = _ := by rw [hcore, hq']; ring
  have hA := affine_initial_block s n
  have ha : 2 ^ (s + e) * n = 3 ^ (range s).card * n +
      ∑ i ∈ range s, 2 ^ i * 3 ^ ((range s).filter fun j => i < j).card := by omega
  have hf := affine_converse hT (s + e) n n (range s) (range_mono (Nat.le_add_right s e)) ha
  exact ⟨n, hn, hf.1, hf.2.symm⟩

/-- A cycle with one local minimum reduces to this equation in two exponents. -/
def H1 : Prop :=
  ∀ (s e q : ℕ), 200 ≤ s → 0 < e → 0 < q →
    2 ^ (s + e) * q + 1 ≠ 3 ^ s * q + 2 ^ e

/-- Cycles with two through ninety-one local minima, counted by even-to-odd steps. -/
def H2 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ (n k : ℕ), 8192 < n → n % 4 = 3 → n % 3 ≠ 0 → 0 < k →
    (∀ i : ℕ, n ≤ T^[i] n) → Set.InjOn (fun i => T^[i] n) (Set.Iio k) →
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    let m := ((range k).filter fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1).card
    200 ≤ s → 3 ^ s < 2 ^ k → (n - 2) * (2 ^ k) ^ 6 ≤ (n - 2 + 2 * s) * (3 ^ s) ^ 6 →
    2 ≤ m → m ≤ 91 → T^[k] n ≠ n

/-- The case of at least ninety-two local minima, with the same period and size filters. -/
def H3 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ (n k : ℕ), 8192 < n → n % 4 = 3 → n % 3 ≠ 0 → 0 < k →
    (∀ i : ℕ, n ≤ T^[i] n) → Set.InjOn (fun i => T^[i] n) (Set.Iio k) →
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    let m := ((range k).filter fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1).card
    200 ≤ s → 3 ^ s < 2 ^ k → (n - 2) * (2 ^ k) ^ 6 ≤ (n - 2 + 2 * s) * (3 ^ s) ^ 6 →
    92 ≤ m → T^[k] n ≠ n

theorem main : H1 → H2 → H3 → OMA.R_Erdos1135_erdos_1135_R2.H2 := by
  intro h1 h2 h3
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  have hT (v : ℕ) : T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2 := rfl
  apply (target_iff_no_nontrivial_cycle hT).2
  intro n k hn hk he
  obtain ⟨a, d, ha, hd, hfix, hmin, hinj⟩ := minimal_cycle hT hn hk he
  obtain ⟨ha4, ha3⟩ := cycle_min_residues hT (by omega : 2 < a) hd hfix hmin
  have hbig := cycle_min_gt_8192 hT ha4 ha3 hmin
  let s := ((range d).filter fun i => T^[i] a % 2 = 1).card
  let m := ((range d).filter fun i => T^[i] a % 2 = 0 ∧ T^[i + 1] a % 2 = 1).card
  have hs : 200 ≤ s := cycle_odds_ge_200 hT hd hfix (fun i => hbig.trans_le (hmin i)) hinj
  have hg : 3 ^ s < 2 ^ d := cycle_slope_lt hT (by omega : 0 < a) hd hfix
  have hc : (a - 2) * (2 ^ d) ^ 6 ≤ (a - 2 + 2 * s) * (3 ^ s) ^ 6 := by
    let b := (a - 3) / 2
    have hb : 2 * b + 3 = a := by dsimp [b]; omega
    have h : (2 * b + 1) * (2 ^ d) ^ 6 ≤ (2 * b + 1 + 2 * s) * (3 ^ s) ^ 6 :=
      cycle_sixth_bound hT b (fun i => hb ▸ hmin i) hfix hinj
    rwa [show 2 * b + 1 = a - 2 by omega] at h
  by_cases hm : m ≤ 1
  · have hlast := cycle_last_even hT (by omega : 0 < a) hd hfix hmin
    have hreturn : T^[d] a % 2 = 1 := by rw [hfix]; omega
    obtain ⟨p, hpd, hword⟩ := odd_word_of_one_transition (fun i => T^[i] a) hd hlast hreturn hm
    have hp : s = p := by dsimp only [s]; rw [hword, card_range]
    obtain ⟨q, hq, _, heq⟩ := initial_block_equation hT hpd.le hfix hword
    exact h1 p (d - p) q (by omega) (by omega) hq heq
  · by_cases hm' : m ≤ 91
    · exact h2 a d hbig ha4 ha3 hd hmin hinj hs hg hc (by omega : 2 ≤ m) hm' hfix
    · exact h3 a d hbig ha4 ha3 hd hmin hinj hs hg hc (by omega : 92 ≤ m) hfix

/-- The three cases are also necessary for the original affine statement. -/
theorem target_iff_cases : OMA.R_Erdos1135_erdos_1135_R2.H2 ↔ H1 ∧ H2 ∧ H3 := by
  constructor
  · intro h
    let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
    have hT (v : ℕ) : T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2 := rfl
    have hno := (target_iff_no_nontrivial_cycle hT).1 h
    refine ⟨?_, ?_, ?_⟩
    · intro s e q hs he hq heq
      obtain ⟨n, hn, hfix, _⟩ := periodic_of_initial_block_equation hT (by omega) hq heq
      exact hno n (s + e) hn (by omega) hfix
    · dsimp [H2]
      intro n k hn _ _ hk _ _ _ _ _ _ _
      exact hno n k (by omega) hk
    · dsimp [H3]
      intro n k hn _ _ hk _ _ _ _ _ _
      exact hno n k (by omega) hk
  · rintro ⟨h1, h2, h3⟩
    exact main h1 h2 h3

end OMA.R_Erdos1135_erdos_1135_R2_H2_R1
