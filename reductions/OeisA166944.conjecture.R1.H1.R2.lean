import OMAReductions.R_OeisA166944_conjecture_R1

-- Reduction OeisA166944.conjecture.R1.H1.R2 of step OeisA166944.conjecture.R1.H1
-- Credit: @Sheep12358

/-! TIGHT / HIGH-EXCESS split of the record alignment step.

Conventions: a is the sequence A166944, d n = a n - a (n - 1). An odd K is ALIGNED when
a (K + 1) = 2 K; then d (K + 2) = K. The PHASE of an aligned K up to an index n is the
stretch in which no aligned j with K < j and j + 2 ≤ n occurs.

Unconditional cofactor dichotomy (jump_cofactor, big_jump_dichotomy_sharp below): let K be
aligned and n > K + 2 a non-aligned index with d n > K. Then EITHER n = 2 g and
a (n - 1) = 5 g for g = d n (the tight state, cofactor 3), OR the index is late and the excess
is huge: n ≥ 3 K + 8 and a (n - 1) - n ≥ 5 K + 8 (cofactor at least 5).

H1 excludes the first branch, H2 excludes the second. Together they say that no increment in
the phase of an aligned K exceeds K, so every increment above 5 at a non-aligned index is
dominated by the last aligned value before it, and every record above 5 is aligned. -/

namespace OMA.R_OeisA166944_conjecture_R1_H1_R2
open OeisA166944

/-- No tight state above the last aligned value. If K is aligned, g > K and no aligned index
lies in the phase of K up to the index 2 g, then a (2 g - 1) ≠ 5 g. -/
def H1 : Prop := ∀ K g : ℕ, K % 2 = 1 → a (K + 1) = 2 * K → K < g →
  (∀ j, K < j → j + 2 ≤ 2 * g → j % 2 = 1 → a (j + 1) ≠ 2 * j) → a (2 * g - 1) ≠ 5 * g

/-- No increment above K at a late index with huge excess. If K is aligned, n ≥ 3 K + 8 lies in
the phase of K and a (n - 1) ≥ n + 5 K + 8, then d n ≤ K. -/
def H2 : Prop := ∀ K n : ℕ, K % 2 = 1 → a (K + 1) = 2 * K → 3 * K + 8 ≤ n →
  (∀ j, K < j → j + 2 ≤ n → j % 2 = 1 → a (j + 1) ≠ 2 * j) →
  n + 5 * K + 8 ≤ a (n - 1) → d n ≤ K

/- Basic lemmas -/

lemma step (n : ℕ) :
    a (n + 2) = a (n + 1) + Nat.gcd (if (n + 2) % 2 = 0 then n + 2 else n) (a (n + 1)) := by
  rw [a]
  split <;> simp_all

lemma difference (n : ℕ) :
    d (n + 2) = Nat.gcd (if (n + 2) % 2 = 0 then n + 2 else n) (a (n + 1)) := by
  unfold d
  rw [step]
  simp

lemma odd_dvd_of_odd {v w : ℕ} (hw : w % 2 = 1) (hd : v ∣ w) :
    v % 2 = 1 := by
  by_contra h
  have hzero : v % 2 = 0 := by omega
  have := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero hzero).trans hd)
  omega

/-- Parity: a(n) has the parity of n for every n ≥ 2. -/
lemma parity (n : ℕ) : a (n + 2) % 2 = (n + 2) % 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [step (n + 1)]
    let u := Nat.gcd (if (n + 3) % 2 = 0 then n + 3 else n + 1) (a (n + 2))
    change (a (n + 2) + u) % 2 = (n + 3) % 2
    have hu : u % 2 = 1 := by
      by_cases h : (n + 3) % 2 = 0
      · exact odd_dvd_of_odd (by omega : a (n + 2) % 2 = 1) (Nat.gcd_dvd_right ..)
      · have hslot : (if (n + 3) % 2 = 0 then n + 3 else n + 1) % 2 = 1 := by
          simp only [if_neg h]; omega
        exact odd_dvd_of_odd hslot (Nat.gcd_dvd_left ..)
    omega

/-- Global bounds: n ≤ a(n) ≤ 3n for every n. -/
lemma bounds (n : ℕ) : n ≤ a n ∧ a n ≤ 3 * n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases n with _|n
    · decide
    rw [step]
    let u := Nat.gcd (if (n + 2) % 2 = 0 then n + 2 else n) (a (n + 1))
    have left : u ∣ (if (n + 2) % 2 = 0 then n + 2 else n) := Nat.gcd_dvd_left ..
    have right : u ∣ a (n + 1) := Nat.gcd_dvd_right ..
    have slotpos : 0 < (if (n + 2) % 2 = 0 then n + 2 else n) := by split <;> omega
    have pos : 0 < u := Nat.gcd_pos_of_pos_left _ slotpos
    change n + 2 ≤ a (n + 1) + u ∧ a (n + 1) + u ≤ 3 * (n + 2)
    refine ⟨by omega, ?_⟩
    by_cases h : (n + 2) % 2 = 0
    · have l : u ∣ n + 2 := by simpa only [if_pos h] using left
      have hd := Nat.dvd_sub (l.mul_left 3) right
      have := Nat.le_of_dvd (by omega : 0 < 3 * (n + 2) - a (n + 1)) hd
      omega
    · have l : u ∣ n := by simpa only [if_neg h] using left
      have hpositive : 0 < n := by omega
      have heven : a (n + 1) % 2 = 0 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        change a (k + 2) % 2 = 0
        have := parity k
        omega
      have ne : 3 * n ≠ a (n + 1) := by omega
      by_cases less : a (n + 1) < 3 * n
      · have hd := Nat.dvd_sub (l.mul_left 3) right
        have := Nat.le_of_dvd (by omega : 0 < 3 * n - a (n + 1)) hd
        omega
      · have hd := Nat.dvd_sub right (l.mul_left 3)
        have := Nat.le_of_dvd (by omega : 0 < a (n + 1) - 3 * n) hd
        omega

lemma a_even_step (k : ℕ) (hk : (k + 2) % 2 = 0) :
    a (k + 2) = a (k + 1) + Nat.gcd (k + 2) (a (k + 1)) := by
  rw [a]; simp [hk]

lemma a_odd_step (k : ℕ) (hk : (k + 2) % 2 = 1) :
    a (k + 2) = a (k + 1) + Nat.gcd k (a (k + 1)) := by
  rw [a]; simp [hk]

/-- Lower barrier: a(m) ≥ 2m - 2 for m ≥ 1. -/
lemma barrier (m : ℕ) : 2 * (m + 1) ≤ a (m + 1) + 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rcases m with _ | m
    · decide
    have hp := parity m
    rcases Nat.mod_two_eq_zero_or_one (m + 1 + 2) with h | h
    · rw [a_even_step (m + 1) h]
      have hpos : 0 < Nat.gcd (m + 1 + 2) (a (m + 1 + 1)) :=
        Nat.gcd_pos_of_pos_left _ (by omega)
      have hp' : a (m + 1 + 1) % 2 = 1 := by
        rw [show m + 1 + 1 = m + 2 by omega]; omega
      omega
    · rw [a_odd_step (m + 1) h]
      have hp' : a (m + 1 + 1) % 2 = 0 := by
        rw [show m + 1 + 1 = m + 2 by omega]; omega
      by_cases heq : a (m + 1 + 1) = 2 * (m + 1)
      · rw [heq, Nat.gcd_eq_left (Dvd.intro_left 2 rfl)]
        rcases m with _ | m
        · exact absurd heq (by decide)
        · omega
      · have hpos : 0 < Nat.gcd (m + 1) (a (m + 1 + 1)) :=
          Nat.gcd_pos_of_pos_left _ (by omega)
        omega

/-- Even index n = k+2: d n = gcd(n, a(n-1)). -/
lemma d_even (k : ℕ) (hk : (k + 2) % 2 = 0) : d (k + 2) = Nat.gcd (k + 2) (a (k + 1)) := by
  rw [difference, if_pos hk]

/-- Odd index n = k+2: d n = gcd(n-2, a(n-1)). -/
lemma d_odd (k : ℕ) (hk : (k + 2) % 2 = 1) : d (k + 2) = Nat.gcd k (a (k + 1)) := by
  rw [difference, if_neg (by omega)]

/-- a(n+1) = a(n) + d(n+1) for every n (also n = 0). -/
lemma a_succ (n : ℕ) : a (n + 1) = a n + d (n + 1) := by
  rcases n with _ | n
  · decide
  · change a (n + 2) = a (n + 1) + d (n + 2)
    rw [difference, step]

/-- Every increment at an index n ≥ 3 is odd. -/
lemma d_odd_value (k : ℕ) : d (k + 3) % 2 = 1 := by
  have h : a (k + 3) = a (k + 2) + d (k + 3) := a_succ (k + 2)
  have p1 : a (k + 2) % 2 = (k + 2) % 2 := parity k
  have p2 : a (k + 3) % 2 = (k + 3) % 2 := parity (k + 1)
  omega

/-- d n divides a(n-1). -/
lemma d_dvd_pred (k : ℕ) : d (k + 2) ∣ a (k + 1) := by
  rw [difference]; exact Nat.gcd_dvd_right ..

/-- Even n: d n divides n. -/
lemma d_dvd_index_even (k : ℕ) (hk : (k + 2) % 2 = 0) : d (k + 2) ∣ k + 2 := by
  rw [d_even k hk]; exact Nat.gcd_dvd_left ..

/-- Odd n: d n divides n - 2. -/
lemma d_dvd_index_odd (k : ℕ) (hk : (k + 2) % 2 = 1) : d (k + 2) ∣ k := by
  rw [d_odd k hk]; exact Nat.gcd_dvd_left ..

/-- Odd index n = k+2 with increment g: either a(n-1) = 2(n-2), or
a(n-1) ≥ 2(n-2) + 2g. -/
lemma odd_jump_dichotomy (k : ℕ) (hk : (k + 2) % 2 = 1) :
    a (k + 1) = 2 * k ∨ 2 * k + 2 * d (k + 2) ≤ a (k + 1) := by
  have hb := barrier k
  have hgk := d_dvd_index_odd k hk
  have hga := d_dvd_pred k
  have hgodd : d (k + 2) % 2 = 1 := odd_dvd_of_odd (by omega) hgk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hp : a (j + 1 + 1) % 2 = (j + 2) % 2 := parity j
  by_cases heq : a (j + 1 + 1) = 2 * (j + 1)
  · exact Or.inl heq
  · right
    have hsub : d (j + 1 + 2) ∣ a (j + 1 + 1) - 2 * (j + 1) := Nat.dvd_sub hga (hgk.mul_left 2)
    obtain ⟨c, hc⟩ := hsub
    rcases c with _ | _ | c
    · omega
    · omega
    · have := Nat.mul_le_mul_left (d (j + 1 + 2)) (by omega : 2 ≤ c + 1 + 1)
      omega

/-- Sharp odd-index dichotomy for n ≥ 5: either the index is aligned
(a(n-1) = 2(n-2) and d n = n-2), or a(n-1) ≥ 2(n-2) + 2 d(n) and 3 d(n) ≤ n-2. -/
lemma odd_jump_dichotomy_sharp (k : ℕ) (hk : (k + 2) % 2 = 1) (h3 : 3 ≤ k) :
    (a (k + 1) = 2 * k ∧ d (k + 2) = k) ∨
      (2 * k + 2 * d (k + 2) ≤ a (k + 1) ∧ 3 * d (k + 2) ≤ k) := by
  rcases odd_jump_dichotomy k hk with h | h
  · left
    refine ⟨h, ?_⟩
    rw [d_odd k hk, h]
    exact Nat.gcd_eq_left (Nat.dvd_mul_left ..)
  · by_cases hk3 : k = 3
    · subst hk3
      left
      decide
    · right
      refine ⟨h, ?_⟩
      have hub := (bounds (k + 1)).2
      have hgodd : d (k + 2) % 2 = 1 := odd_dvd_of_odd (by omega) (d_dvd_index_odd k hk)
      obtain ⟨c, hc⟩ := d_dvd_index_odd k hk
      rcases c with _ | _ | _ | c
      · omega
      · omega
      · omega
      · have := Nat.mul_le_mul_left (d (k + 2)) (by omega : 3 ≤ c + 1 + 1 + 1)
        omega

/-- Even index n ≥ 4: 2 d(n) ≤ n. -/
lemma even_jump_half (k : ℕ) (hk : (k + 2) % 2 = 0) (h1 : 1 ≤ k) : 2 * d (k + 2) ≤ k + 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hgodd : d (j + 1 + 2) % 2 = 1 := d_odd_value j
  obtain ⟨c, hc⟩ := d_dvd_index_even (j + 1) hk
  rcases c with _ | _ | c
  · omega
  · omega
  · have := Nat.mul_le_mul_left (d (j + 1 + 2)) (by omega : 2 ≤ c + 1 + 1)
    omega

/-- Even index n ≥ 10: n + 3 d(n) ≤ a(n-1), that is 3 d(n) ≤ E(n)
(no size hypothesis on d n). -/
lemma even_jump_third_all (k : ℕ) (hk : (k + 2) % 2 = 0) (h8 : 8 ≤ k) :
    k + 2 + 3 * d (k + 2) ≤ a (k + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hhalf := even_jump_half (j + 1) hk (by omega)
  have hgodd : d (j + 1 + 2) % 2 = 1 := d_odd_value j
  have hp : a (j + 1 + 1) % 2 = (j + 2) % 2 := parity j
  have hb := barrier (j + 1)
  have hsub : d (j + 1 + 2) ∣ a (j + 1 + 1) - (j + 1 + 2) :=
    Nat.dvd_sub (d_dvd_pred (j + 1)) (d_dvd_index_even (j + 1) hk)
  obtain ⟨c, hc⟩ := hsub
  rcases c with _ | _ | _ | c
  · omega
  · omega
  · omega
  · have := Nat.mul_le_mul_left (d (j + 1 + 2)) (by omega : 3 ≤ c + 1 + 1 + 1)
    omega

/-- Aligned record: R odd and a(R+1) = 2R give d(R+2) = R and a(R+2) = 3R. -/
lemma aligned_jump (R : ℕ) (hR : R % 2 = 1) (ha : a (R + 1) = 2 * R) :
    d (R + 2) = R ∧ a (R + 2) = 3 * R := by
  have hd : d (R + 2) = R := by
    rw [d_odd R (by omega), ha]
    exact Nat.gcd_eq_left (Nat.dvd_mul_left ..)
  refine ⟨hd, ?_⟩
  have h : a (R + 2) = a (R + 1) + d (R + 2) := a_succ (R + 1)
  omega

/-- An aligned record has R ≥ 3. -/
lemma aligned_three_le (R : ℕ) (hR : R % 2 = 1) (ha : a (R + 1) = 2 * R) : 3 ≤ R := by
  by_contra h
  have h1 : R = 1 := by omega
  subst h1
  exact absurd ha (by decide)

lemma early_appearance {R n : ℕ} (hR : 5 < R) (hn : 2 ≤ n) (hit : d n = R)
    (early : n < 2 * R) : R % 2 = 1 ∧ a (R + 1) = 2 * R := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  rw [difference] at hit
  have left : R ∣ (if (j + 2) % 2 = 0 then j + 2 else j) := hit ▸ Nat.gcd_dvd_left ..
  have right : R ∣ a (j + 1) := hit ▸ Nat.gcd_dvd_right ..
  have hj : 0 < j := by
    by_contra hz
    have : j = 0 := by omega
    subst j
    change 2 = R at hit
    omega
  have hp := parity (j - 1)
  rw [show j - 1 + 2 = j + 1 by omega] at hp
  have odd : (j + 2) % 2 = 1 := by
    by_contra ho
    have he : (j + 2) % 2 = 0 := by omega
    have rOdd := odd_dvd_of_odd (by omega : a (j + 1) % 2 = 1) right
    have dl : R ∣ j + 2 := by simpa only [if_pos he] using left
    obtain ⟨m, hm⟩ := dl
    have m1 : m = 1 := by
      by_contra hn
      have h2 : 2 ≤ m := by
        by_cases hz : m = 0
        · simp [hz] at hm
        · omega
      have := Nat.mul_le_mul_left R h2
      omega
    rw [m1, Nat.mul_one] at hm
    omega
  have dl : R ∣ j := by simpa only [if_neg (by omega : (j + 2) % 2 ≠ 0)] using left
  have rOdd := odd_dvd_of_odd (by omega : j % 2 = 1) dl
  have jEq : j = R := by
    obtain ⟨m, hm⟩ := dl
    by_cases hm1 : m ≤ 1
    · interval_cases m <;> simp_all
    · have := Nat.mul_le_mul_left R (by omega : 2 ≤ m)
      omega
  subst j
  refine ⟨rOdd, ?_⟩
  obtain ⟨m, hm⟩ := right
  have hbound := bounds (R + 1)
  have small : m < 4 := by
    by_contra h
    have := Nat.mul_le_mul_left R (by omega : 4 ≤ m)
    omega
  interval_cases m <;> simp only [Nat.mul_zero, Nat.mul_succ] at hm <;> omega

/-- For R > 5: R is aligned (R odd and a(R+1) = 2R) exactly when the increment R occurs at
some index n with 2 ≤ n < 2R. -/
lemma alignment_iff_early (R : ℕ) (hR : 5 < R) :
    (R % 2 = 1 ∧ a (R + 1) = 2 * R) ↔ ∃ n : ℕ, 2 ≤ n ∧ n < 2 * R ∧ d n = R := by
  constructor
  · rintro ⟨odd, ha⟩
    refine ⟨R + 2, by omega, by omega, ?_⟩
    rw [difference, ha]
    rw [if_neg (by omega)]
    exact Nat.gcd_eq_left (dvd_mul_left ..)
  · rintro ⟨n, hn, he, h⟩
    exact early_appearance hR hn h he

/-- If every increment above 5 at an even index, and at an odd index n with 3 d n + 2 ≤ n,
is dominated by an earlier increment, then every difference record above 5 is aligned. -/
lemma record_aligned_of_dominance
    (evenSmall : ∀ n : ℕ, 2 ≤ n → n % 2 = 0 → 5 < d n →
      ∃ i : ℕ, 2 ≤ i ∧ i < n ∧ d n ≤ d i)
    (oddSmall : ∀ n : ℕ, 2 ≤ n → n % 2 = 1 → 5 < d n → 3 * d n + 2 ≤ n →
      ∃ i : ℕ, 2 ≤ i ∧ i < n ∧ d n ≤ d i) :
    ∀ R, 5 < R → IsDifferenceRecord R → R % 2 = 1 ∧ a (R + 1) = 2 * R := by
  rintro R hR ⟨n, hn, hit, record⟩
  have nondom : ¬ ∃ i : ℕ, 2 ≤ i ∧ i < n ∧ d n ≤ d i := by
    rintro ⟨i, hi, lt, h⟩
    exact (not_le_of_gt (record i hi lt)) (hit ▸ h)
  have odd : n % 2 = 1 := by
    by_contra ho
    exact nondom (evenSmall n hn (by omega) (by omega))
  have bound : n < 3 * R + 2 := by
    by_contra! h
    exact nondom (oddSmall n hn odd (by omega) (by omega))
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  have ddiv : R ∣ j := by
    rw [difference] at hit
    have hd : R ∣ (if (j + 2) % 2 = 0 then j + 2 else j) := hit ▸ Nat.gcd_dvd_left ..
    simpa only [if_neg (by omega : (j + 2) % 2 ≠ 0)] using hd
  obtain ⟨m, hm⟩ := ddiv
  have small : m < 3 := by
    by_contra h
    have := Nat.mul_le_mul_left R (by omega : 3 ≤ m)
    omega
  have hidx : j = R := by
    interval_cases m <;> simp only [Nat.mul_zero, Nat.mul_succ] at hm <;> omega
  exact (alignment_iff_early R hR).mpr ⟨j + 2, hn, by omega, hit⟩

lemma two_le_of_large {n : ℕ} (h : 2 < d n) : 2 ≤ n := by
  by_contra hn
  have h01 : n = 0 ∨ n = 1 := by omega
  rcases h01 with h0 | h1
  · rw [h0] at h
    have : d 0 = 0 := by decide
    omega
  · rw [h1] at h
    have : d 1 = 2 := by decide
    omega

/-- An increment above 2 at index m satisfies d m + 2 ≤ m. -/
lemma d_add_two_le {m : ℕ} (h : 2 < d m) : d m + 2 ≤ m := by
  have h2 := two_le_of_large h
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one (k + 2) with hk | hk
  · rcases k with _ | k
    · have : d (0 + 2) = 2 := by decide
      omega
    · have := even_jump_half (k + 1) hk (by omega)
      omega
  · have hdvd := d_dvd_index_odd k hk
    have := Nat.le_of_dvd (by omega) hdvd
    omega

/-- Cofactor dichotomy at an even index n = k+2 with g = d n ≥ 5: either the tight state
n = 2g, a(n-1) = 5g (cofactor 3), or n + 5g ≤ a(n-1) and 4g ≤ n (cofactor at least 5). -/
lemma even_cofactor (k : ℕ) (hk : (k + 2) % 2 = 0) (h5 : 5 ≤ d (k + 2)) :
    (k + 2 = 2 * d (k + 2) ∧ a (k + 1) = 5 * d (k + 2)) ∨
      (k + 2 + 5 * d (k + 2) ≤ a (k + 1) ∧ 4 * d (k + 2) ≤ k + 2) := by
  have h1 : 1 ≤ k := by
    rcases k with _ | k
    · have : d (0 + 2) = 2 := by decide
      omega
    · omega
  have hhalf := even_jump_half k hk h1
  have h8 : 8 ≤ k := by omega
  have hthird := even_jump_third_all k hk h8
  have hb := barrier k
  have hub := (bounds (k + 1)).2
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hp : a (j + 1 + 1) % 2 = (j + 2) % 2 := parity j
  have hgodd : d (j + 1 + 2) % 2 = 1 := d_odd_value j
  obtain ⟨c, hc⟩ := Nat.dvd_sub (d_dvd_pred (j + 1)) (d_dvd_index_even (j + 1) hk)
  obtain ⟨r, hr⟩ := d_dvd_index_even (j + 1) hk
  generalize d (j + 1 + 2) = g at *
  rcases c with _ | _ | _ | _ | _ | c
  · omega
  · omega
  · omega
  · left
    rcases r with _ | _ | _ | _ | r
    · omega
    · omega
    · omega
    · omega
    · have := Nat.mul_le_mul_left g (by omega : 4 ≤ r + 1 + 1 + 1 + 1)
      omega
  · omega
  · right
    have h5c := Nat.mul_le_mul_left g (by omega : 5 ≤ c + 1 + 1 + 1 + 1 + 1)
    refine ⟨by omega, ?_⟩
    rcases r with _ | _ | _ | _ | r
    · omega
    · omega
    · omega
    · omega
    · have := Nat.mul_le_mul_left g (by omega : 4 ≤ r + 1 + 1 + 1 + 1)
      omega

/-- Cofactor bound at an odd index n = k+2 with g = d n ≥ 5 that is not aligned
(a(n-1) ≠ 2(n-2)): (n-2) + 5g ≤ a(n-1) and 3g ≤ n-2 (cofactor at least 5). -/
lemma odd_cofactor (k : ℕ) (hk : (k + 2) % 2 = 1) (h5 : 5 ≤ d (k + 2))
    (hna : a (k + 1) ≠ 2 * k) :
    k + 5 * d (k + 2) ≤ a (k + 1) ∧ 3 * d (k + 2) ≤ k := by
  have hpos : 0 < k := by omega
  have hle := Nat.le_of_dvd hpos (d_dvd_index_odd k hk)
  rcases odd_jump_dichotomy_sharp k hk (by omega) with h | h
  · exact absurd h.1 hna
  · omega

/-- Cofactor dichotomy, both parities. A jump g = d n ≥ 5 at an index that is not aligned is
either TIGHT (n even, n = 2g, a(n-1) = 5g), or has excess a(n-1) - n ≥ 5g - 2 and index
n ≥ 3g + 2 (for even n: excess ≥ 5g and n ≥ 4g). No hypothesis on the history. -/
theorem jump_cofactor (n : ℕ) (h5 : 5 ≤ d n) (hna : a (n - 1) ≠ 2 * (n - 2)) :
    (n % 2 = 0 ∧ n = 2 * d n ∧ a (n - 1) = 5 * d n) ∨
      (n + 5 * d n ≤ a (n - 1) + 2 ∧ 3 * d n + 2 ≤ n ∧
        (n % 2 = 0 → n + 5 * d n ≤ a (n - 1) ∧ 4 * d n ≤ n)) := by
  have h2 := two_le_of_large (by omega : 2 < d n)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have e1 : k + 2 - 1 = k + 1 := by omega
  have e2 : k + 2 - 2 = k := by omega
  rw [e1, e2] at hna
  rw [e1]
  rcases Nat.mod_two_eq_zero_or_one (k + 2) with hk | hk
  · rcases even_cofactor k hk h5 with h | h
    · exact Or.inl ⟨hk, h.1, h.2⟩
    · exact Or.inr ⟨by omega, by omega, fun _ => h⟩
  · right
    have h := odd_cofactor k hk h5 hna
    exact ⟨by omega, by omega, fun h0 => absurd h0 (by omega)⟩

/-- Sharp phase form. K aligned, n > K + 2 not an aligned index, d n > K. Then either the
tight state (n even, n = 2 d n, a(n-1) = 5 d n), or the excess is huge and the index late:
a(n-1) - n ≥ 5K + 8 and n ≥ 3K + 8 (n ≥ 4K + 8 for even n). -/
theorem big_jump_dichotomy_sharp (K n : ℕ) (hK : K % 2 = 1) (ha : a (K + 1) = 2 * K)
    (hn : K + 2 < n) (hna : a (n - 1) ≠ 2 * (n - 2)) (hg : K < d n) :
    (n % 2 = 0 ∧ n = 2 * d n ∧ a (n - 1) = 5 * d n) ∨
      (n + 5 * K + 8 ≤ a (n - 1) ∧ 3 * K + 8 ≤ n ∧ (n % 2 = 0 → 4 * K + 8 ≤ n)) := by
  have h3 := aligned_three_le K hK ha
  have hodd : d n % 2 = 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact d_odd_value m
  rcases jump_cofactor n (by omega) hna with h | ⟨h1, h2, h4⟩
  · exact Or.inl h
  · right
    refine ⟨by omega, by omega, fun h0 => ?_⟩
    have := (h4 h0).2
    omega

/-- Every index n ≥ 6 has a last aligned value K with K + 2 < n. -/
lemma last_aligned (n : ℕ) (h6 : 6 ≤ n) :
    ∃ K, K % 2 = 1 ∧ a (K + 1) = 2 * K ∧ K + 2 < n ∧
      ∀ j, K < j → j + 2 < n → j % 2 = 1 → a (j + 1) ≠ 2 * j := by
  induction n, h6 using Nat.le_induction with
  | base => exact ⟨3, by decide, by decide, by decide, fun j h1 h2 => absurd h2 (by omega)⟩
  | succ n hn ih =>
    obtain ⟨K, hK, ha, hlt, hph⟩ := ih
    by_cases hal : (n - 2) % 2 = 1 ∧ a (n - 2 + 1) = 2 * (n - 2)
    · exact ⟨n - 2, hal.1, hal.2, by omega, fun j h1 h2 => absurd h2 (by omega)⟩
    · refine ⟨K, hK, ha, by omega, fun j h1 h2 hj hja => ?_⟩
      by_cases hj2 : j + 2 < n
      · exact hph j h1 hj2 hj hja
      · have hjn : j = n - 2 := by omega
        subst hjn
        exact hal ⟨hj, hja⟩

/-- Under H1 and H2 every increment above 5 at a non-aligned index is dominated by the
last aligned value before it. -/
lemma dominated_of_tight_excess (hA : H1) (hB : H2) (n : ℕ) (h5 : 5 < d n)
    (hna : a (n - 1) ≠ 2 * (n - 2)) : ∃ i : ℕ, 2 ≤ i ∧ i < n ∧ d n ≤ d i := by
  have hd2 := d_add_two_le (by omega : 2 < d n)
  obtain ⟨K, hK, ha, hlt, hph⟩ := last_aligned n (by omega)
  by_cases hle : d n ≤ K
  · exact ⟨K + 2, by omega, hlt, by rw [(aligned_jump K hK ha).1]; exact hle⟩
  · exfalso
    have hphase : ∀ j, K < j → j + 2 ≤ n → j % 2 = 1 → a (j + 1) ≠ 2 * j := by
      intro j h1 h2 hj hja
      by_cases hj2 : j + 2 < n
      · exact hph j h1 hj2 hj hja
      · have hjn : j = n - 2 := by omega
        subst hjn
        apply hna
        rw [show n - 1 = n - 2 + 1 by omega]
        exact hja
    rcases big_jump_dichotomy_sharp K n hK ha hlt hna (by omega) with h | h
    · have hA' := hA K (d n) hK ha (by omega) (fun j h1 h2 => hphase j h1 (by omega))
      apply hA'
      rw [show 2 * d n - 1 = n - 1 by omega]
      exact h.2.2
    · have := hB K n hK ha h.2.1 hphase h.1
      omega

/-- H1 and H2 together give the dominance statement at both parities. -/
lemma dominance_of_tight_excess (hA : H1) (hB : H2) :
    (∀ n : ℕ, 2 ≤ n → n % 2 = 0 → 5 < d n →
      ∃ i : ℕ, 2 ≤ i ∧ i < n ∧ d n ≤ d i) ∧
    (∀ n : ℕ, 2 ≤ n → n % 2 = 1 → 5 < d n → 3 * d n + 2 ≤ n →
      ∃ i : ℕ, 2 ≤ i ∧ i < n ∧ d n ≤ d i) := by
  constructor
  · intro n hn he h5
    refine dominated_of_tight_excess hA hB n h5 ?_
    have hd2 := d_add_two_le (by omega : 2 < d n)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have hp := parity k
    rw [show k + 3 - 1 = k + 2 by omega]
    omega
  · intro n hn ho h5 h3
    refine dominated_of_tight_excess hA hB n h5 ?_
    intro hal
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega] at hal
    have := (aligned_jump k (by omega) hal).1
    omega

/-- The reduction: H1 (no tight state above the last aligned value) and H2 (no increment above
K at a late index with huge excess) imply that every difference record above 5 is aligned. -/
theorem main : H1 → H2 → OMA.R_OeisA166944_conjecture_R1.H1 := by
  intro hA hB
  have h := dominance_of_tight_excess hA hB
  exact record_aligned_of_dominance h.1 h.2

end OMA.R_OeisA166944_conjecture_R1_H1_R2
