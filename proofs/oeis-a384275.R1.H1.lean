import OMAReductions.R_oeis_a384275_R1
import Mathlib

/- Step H1 of the reduction oeis-a384275.R1: A384275 is a permutation of the positive integers.

Write `b k` for the newest term at stage `k`; the next term is the least unused positive number
sharing a factor with `b k` and a factor with some earlier term.

1. The terms are distinct, so they tend to infinity (`b_large`).
2. Every prime `p` divides infinitely many terms (`prime_inf`). Suppose `p` divides no term from
   some stage on, so that large multiples of `p` are unused. With `r` the least prime factor of a
   late term `x`, the number `2 * p * r` shares `r` with `x` and `2` with the earlier term `2`,
   so the next term `y` is at most `2 * p * r`; it is `r1 * c` for a prime `r1 >= r` dividing
   `x`, hence `c <= 2 * p`. The same bound one stage later gives a bounded term unless `c = 1`.
   So every late term is a prime dividing its predecessor, and two consecutive late terms would
   be equal.
3. If `m >= 3` is not a term and `p` is a prime factor of `m`, take two late terms divisible by
   `p`: at the second one `m` shares `p` with the newest term and with the first one, so `m` is
   a candidate and bounds the next term, a contradiction. -/

namespace OMA.P_oeis_a384275_R1_H1
open OMA.S_oeis_a384275

/-- The newest term at stage `k`. -/
noncomputable def b (k : ℕ) : ℕ := (terms k).headD 0

/-- The candidates for the next term. -/
def S (k : ℕ) : Set ℕ :=
  {m | 0 < m ∧ m ∉ terms k ∧ 1 < Nat.gcd m (b k) ∧ ∃ x ∈ (terms k).tail, 1 < Nat.gcd m x}

theorem le_sum : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.sum := by
  intro l
  induction l with
  | nil => intro x h; simp at h
  | cons y l ih =>
    intro x h
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih x h
      simp only [List.sum_cons]
      omega

theorem terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := rfl

theorem b_zero : b 0 = 4 := rfl

theorem b_succ (k : ℕ) : b (k + 1) = next (terms k) := rfl

theorem b_succ_eq (k : ℕ) : b (k + 1) = sInf (S k) := rfl

theorem mem_terms (k x : ℕ) : x ∈ terms k ↔ x = 1 ∨ x = 2 ∨ ∃ j, j ≤ k ∧ b j = x := by
  induction k with
  | zero =>
    constructor
    · intro h
      have h' : x = 4 ∨ x = 2 ∨ x = 1 := by simpa [terms] using h
      rcases h' with h | h | h
      · exact Or.inr (Or.inr ⟨0, le_refl 0, by rw [b_zero, h]⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · rintro (h | h | ⟨j, hj, h⟩)
      · simp [terms, h]
      · simp [terms, h]
      · have hj0 : j = 0 := by omega
        subst hj0
        rw [b_zero] at h
        simp [terms, ← h]
  | succ k ih =>
    rw [terms_succ, List.mem_cons, ih]
    constructor
    · rintro (h | h | h | ⟨j, hj, h⟩)
      · exact Or.inr (Or.inr ⟨k + 1, le_refl _, by rw [b_succ, h]⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j, by omega, h⟩)
    · rintro (h | h | ⟨j, hj, h⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · rcases Nat.lt_or_ge j (k + 1) with hlt | hge
        · exact Or.inr (Or.inr (Or.inr ⟨j, by omega, h⟩))
        · have hj1 : j = k + 1 := by omega
          subst hj1
          exact Or.inl (by rw [← h, b_succ])

theorem two_mem_tail (k : ℕ) : 2 ∈ (terms k).tail := by
  cases k with
  | zero => simp [terms]
  | succ k =>
    show 2 ∈ terms k
    exact (mem_terms k 2).mpr (Or.inr (Or.inl rfl))

theorem mem_tail_of_lt (j k : ℕ) (h : j < k) : b j ∈ (terms k).tail := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  show b j ∈ terms i
  exact (mem_terms i _).mpr (Or.inr (Or.inr ⟨j, by omega, rfl⟩))

theorem S_nonempty (k : ℕ) (hb : 2 ≤ b k) : (S k).Nonempty := by
  have hpos : 0 < 2 * b k := by omega
  refine ⟨2 * b k * ((terms k).sum + 1), Nat.mul_pos hpos (by omega), ?_, ?_, 2, two_mem_tail k, ?_⟩
  · intro hmem
    have h1 := le_sum _ _ hmem
    have h2 : 1 * ((terms k).sum + 1) ≤ 2 * b k * ((terms k).sum + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · have hdvd : b k ∣ 2 * b k * ((terms k).sum + 1) :=
      Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _
    rw [Nat.gcd_eq_right hdvd]
    omega
  · have hdvd : 2 ∣ 2 * b k * ((terms k).sum + 1) :=
      Dvd.dvd.mul_right (Dvd.intro _ rfl) _
    rw [Nat.gcd_eq_right hdvd]
    omega

theorem b_succ_mem (k : ℕ) (hb : 2 ≤ b k) : b (k + 1) ∈ S k := by
  rw [b_succ_eq]
  exact Nat.sInf_mem (S_nonempty k hb)

theorem b_succ_le (k m : ℕ) (hm : m ∈ S k) : b (k + 1) ≤ m := by
  rw [b_succ_eq]
  exact Nat.sInf_le hm

theorem three_le_b : ∀ k, 3 ≤ b k := by
  intro k
  induction k with
  | zero => rw [b_zero]; omega
  | succ k ih =>
    have h := b_succ_mem k (by omega)
    have h1 : b (k + 1) ≠ 1 := by
      intro h1
      exact h.2.1 ((mem_terms k _).mpr (Or.inl h1))
    have h2 : b (k + 1) ≠ 2 := by
      intro h2
      exact h.2.1 ((mem_terms k _).mpr (Or.inr (Or.inl h2)))
    have h0 := h.1
    omega

theorem two_le_b (k : ℕ) : 2 ≤ b k := by
  have := three_le_b k
  omega

theorem b_ne (j k : ℕ) (h : j < k) : b j ≠ b k := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  intro heq
  have hm := b_succ_mem i (two_le_b i)
  exact hm.2.1 ((mem_terms i _).mpr (Or.inr (Or.inr ⟨j, by omega, heq⟩)))

theorem b_inj : Function.Injective b := by
  intro j k h
  rcases Nat.lt_trichotomy j k with hlt | heq | hgt
  · exact absurd h (b_ne j k hlt)
  · exact heq
  · exact absurd h.symm (b_ne k j hgt)

theorem b_large (B : ℕ) : ∃ N, ∀ k, N ≤ k → B < b k := by
  have hfin : (b ⁻¹' Set.Iic B).Finite := (Set.finite_Iic B).preimage b_inj.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun k hk => ?_⟩
  by_contra hle
  have hmem : k ∈ b ⁻¹' Set.Iic B := by
    simp only [Set.mem_preimage, Set.mem_Iic]
    omega
  have := hN hmem
  omega

theorem early_bound (N : ℕ) : ∃ K, ∀ j, j < N → b j ≤ K :=
  ⟨(Finset.range N).sup b, fun j hj => Finset.le_sup (f := b) (Finset.mem_range.mpr hj)⟩

theorem not_mem_terms_of (m : ℕ) (hm1 : m ≠ 1) (hm2 : m ≠ 2) (h : ∀ j, b j ≠ m) (k : ℕ) :
    m ∉ terms k := by
  intro hmem
  rcases (mem_terms k m).mp hmem with h1 | h2 | ⟨j, _, hj⟩
  · exact hm1 h1
  · exact hm2 h2
  · exact h j hj

/-- A number that never occurs, sharing a prime with `b k` and a prime with an earlier term,
bounds the next term. -/
theorem cand (k q1 q2 y w : ℕ) (hq1 : q1.Prime) (hq1b : q1 ∣ b k) (hq1w : q1 ∣ w)
    (hy : y ∈ (terms k).tail) (hq2 : q2.Prime) (hq2y : q2 ∣ y) (hq2w : q2 ∣ w) (hw : 0 < w)
    (hw2 : w ≠ 2) (hnt : ∀ j, b j ≠ w) : b (k + 1) ≤ w := by
  apply b_succ_le
  have hw1 : w ≠ 1 := by
    rintro rfl
    exact hq1.one_lt.ne' (Nat.dvd_one.mp hq1w)
  refine ⟨hw, not_mem_terms_of w hw1 hw2 hnt k, ?_, y, hy, ?_⟩
  · have hdvd : q1 ∣ Nat.gcd w (b k) := Nat.dvd_gcd hq1w hq1b
    have hpos : 0 < Nat.gcd w (b k) := Nat.gcd_pos_of_pos_left _ hw
    have h1 := Nat.le_of_dvd hpos hdvd
    have h2 := hq1.two_le
    omega
  · have hdvd : q2 ∣ Nat.gcd w y := Nat.dvd_gcd hq2w hq2y
    have hpos : 0 < Nat.gcd w y := Nat.gcd_pos_of_pos_left _ hw
    have h1 := Nat.le_of_dvd hpos hdvd
    have h2 := hq2.two_le
    omega

/-- A prime dividing both numbers, from a nontrivial greatest common divisor. -/
theorem common_prime (x y : ℕ) (h : 1 < Nat.gcd x y) : ∃ q, q.Prime ∧ q ∣ x ∧ q ∣ y := by
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd x y ≠ 1)
  exact ⟨q, hq, dvd_trans hqd (Nat.gcd_dvd_left _ _), dvd_trans hqd (Nat.gcd_dvd_right _ _)⟩

theorem prime_inf (p : ℕ) (hp : p.Prime) : ∀ N, ∃ k, N ≤ k ∧ p ∣ b k := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨N, hN⟩ := hcon
  obtain ⟨K, hK⟩ := early_bound N
  have never : ∀ x, K < x → p ∣ x → ∀ j, b j ≠ x := by
    intro x hx hd j hj
    rcases Nat.lt_or_ge j N with hlt | hge
    · have := hK j hlt
      omega
    · apply hN j hge
      rw [hj]
      exact hd
  have hp2 := hp.two_le
  obtain ⟨N', hN'⟩ := b_large (K * (K + 1) + 4 * p * p)
  obtain ⟨M, hMN, hMN'⟩ : ∃ M, N ≤ M ∧ N' ≤ M := ⟨max N N', le_max_left _ _, le_max_right _ _⟩
  -- the next term is at most `2 * p * r` and shares a prime `r1 >= r` with the current one
  have stepA : ∀ k, M ≤ k → b (k + 1) ≤ 2 * p * (b k).minFac ∧
      ∃ r1, r1.Prime ∧ r1 ∣ b k ∧ r1 ∣ b (k + 1) ∧ (b k).minFac ≤ r1 := by
    intro k hk
    have hb2 := two_le_b k
    obtain ⟨r, hr⟩ : ∃ r, r = (b k).minFac := ⟨_, rfl⟩
    have hrp : r.Prime := by
      rw [hr]
      exact Nat.minFac_prime (by omega)
    have hrb : r ∣ b k := by
      rw [hr]
      exact Nat.minFac_dvd _
    have hr2 := hrp.two_le
    have hmem := b_succ_mem k hb2
    have hbig := hN' (k + 1) (by omega)
    obtain ⟨r1, hr1p, hr1b', hr1b⟩ := common_prime _ _ hmem.2.2.1
    have hrr1 : r ≤ r1 := by
      rw [hr]
      exact Nat.minFac_le_of_dvd hr1p.two_le hr1b
    rw [← hr]
    refine ⟨?_, r1, hr1p, hr1b, hr1b', hrr1⟩
    have hpr : 4 ≤ p * r := Nat.mul_le_mul hp2 hr2
    have hassoc : 2 * p * r = 2 * (p * r) := Nat.mul_assoc 2 p r
    rcases Nat.lt_or_ge K (2 * p * r) with hcase | hcase
    · exact cand k r 2 2 (2 * p * r) hrp hrb (Dvd.intro_left _ rfl) (two_mem_tail k)
        Nat.prime_two (dvd_refl 2) (Dvd.intro (p * r) hassoc.symm) (by omega) (by omega)
        (never (2 * p * r) hcase (Dvd.dvd.mul_right (Dvd.intro_left 2 rfl) r))
    · exfalso
      have h1 : 2 * p * r * 1 ≤ 2 * p * r * (K + 1) := Nat.mul_le_mul_left _ (by omega)
      have h2 : K * 1 < 2 * p * r * (K + 1) := by
        have h3 : 1 * (K + 1) ≤ 2 * p * r * (K + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      have hle : b (k + 1) ≤ 2 * p * r * (K + 1) :=
        cand k r 2 2 (2 * p * r * (K + 1)) hrp hrb
          (Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _) (two_mem_tail k)
          Nat.prime_two (dvd_refl 2)
          (Dvd.dvd.mul_right (Dvd.intro (p * r) hassoc.symm) _) (by omega) (by omega)
          (never (2 * p * r * (K + 1)) (by omega)
            (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.intro_left 2 rfl) r) _))
      have h4 : 2 * p * r * (K + 1) ≤ K * (K + 1) := Nat.mul_le_mul_right _ hcase
      omega
  -- every late term is a prime dividing its predecessor
  have stepB : ∀ k, M ≤ k → (b (k + 1)).Prime ∧ b (k + 1) ∣ b k := by
    intro k hk
    obtain ⟨hle, r1, hr1p, hr1b, hr1b', hrr1⟩ := stepA k hk
    obtain ⟨hle2, _⟩ := stepA (k + 1) (by omega)
    have hbig2 := hN' (k + 1 + 1) (by omega)
    obtain ⟨c, hc⟩ := hr1b'
    have hbpos : 0 < b (k + 1) := by
      have := two_le_b (k + 1)
      omega
    have hc_pos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h] at hc
        omega
      · exact h
    have hr1pos : 0 < r1 := hr1p.pos
    have hc_le : c ≤ 2 * p := by
      have h1 : 2 * p * (b k).minFac ≤ 2 * p * r1 := Nat.mul_le_mul_left _ hrr1
      have h2 : r1 * c ≤ r1 * (2 * p) := by
        rw [← hc, Nat.mul_comm r1 (2 * p)]
        omega
      exact Nat.le_of_mul_le_mul_left h2 hr1pos
    have hc1 : c = 1 := by
      by_contra hne
      have hc2 : 2 ≤ c := by omega
      have hmf : (c.minFac).Prime := Nat.minFac_prime (by omega)
      have hdvd : c.minFac ∣ b (k + 1) := by
        rw [hc]
        exact Dvd.dvd.mul_left (Nat.minFac_dvd c) r1
      have h1 : (b (k + 1)).minFac ≤ c.minFac := Nat.minFac_le_of_dvd hmf.two_le hdvd
      have h2 : c.minFac ≤ c := Nat.minFac_le hc_pos
      have h3 : 2 * p * (b (k + 1)).minFac ≤ 2 * p * (2 * p) :=
        Nat.mul_le_mul_left _ (by omega)
      have h4 : 2 * p * (2 * p) = 4 * p * p := by ring
      omega
    rw [hc1, mul_one] at hc
    rw [hc]
    exact ⟨hr1p, hr1b⟩
  obtain ⟨hp1, _⟩ := stepB M (le_refl M)
  obtain ⟨hp2', hd2⟩ := stepB (M + 1) (by omega)
  have heq : b (M + 1 + 1) = b (M + 1) := (Nat.prime_dvd_prime_iff_eq hp2' hp1).mp hd2
  have := b_inj heq
  omega

theorem all_terms (m : ℕ) (hm : 3 ≤ m) : ∃ j, b j = m := by
  by_contra hno
  push_neg at hno
  have hp := Nat.minFac_prime (by omega : m ≠ 1)
  have hpm := Nat.minFac_dvd m
  obtain ⟨N1, hN1⟩ := b_large m
  obtain ⟨k1, hk1, hpk1⟩ := prime_inf m.minFac hp N1
  obtain ⟨k2, hk2, hpk2⟩ := prime_inf m.minFac hp (k1 + 1)
  have hle : b (k2 + 1) ≤ m :=
    cand k2 m.minFac m.minFac (b k1) m hp hpk2 hpm (mem_tail_of_lt k1 k2 (by omega)) hp hpk1 hpm
      (by omega) (by omega) hno
  have := hN1 (k2 + 1) (by omega)
  omega

theorem length_terms (k : ℕ) : (terms k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms_succ, List.length_cons, ih]

theorem rev_getD (k : ℕ) : ∀ n, k ≤ n → ∀ i, i < k + 3 →
    (terms n).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro i _; rfl
  | succ n hn ih =>
    intro i hi
    rw [terms_succ, List.reverse_cons,
      List.getD_append _ _ _ _ (by rw [List.length_reverse, length_terms]; omega)]
    exact ih i hi

theorem rev_last (l : List ℕ) (x : ℕ) : (x :: l).reverse.getD l.length 0 = x := by
  rw [List.reverse_cons, List.getD_append_right _ _ _ _ (by rw [List.length_reverse])]
  simp

theorem a_one : a 1 = 1 := by
  have h := rev_getD 0 1 (by omega) 0 (by omega)
  have ha : a 1 = (terms 1).reverse.getD 0 0 := rfl
  rw [ha, h]
  rfl

theorem a_two : a 2 = 2 := by
  have h := rev_getD 0 2 (by omega) 1 (by omega)
  have ha : a 2 = (terms 2).reverse.getD 1 0 := rfl
  rw [ha, h]
  rfl

theorem a_add_three (k : ℕ) : a (k + 3) = b k := by
  have h := rev_getD k (k + 3) (by omega) (k + 2) (by omega)
  have ha : a (k + 3) = (terms (k + 3)).reverse.getD (k + 2) 0 := rfl
  rw [ha, h]
  cases k with
  | zero => rfl
  | succ j =>
    have h2 := rev_last (terms j) (next (terms j))
    rw [length_terms] at h2
    rw [terms_succ, h2, b_succ]

/-- The value of `a n` for `n >= 1`. -/
theorem a_cases (n : ℕ) (hn : 1 ≤ n) :
    (n = 1 ∧ a n = 1) ∨ (n = 2 ∧ a n = 2) ∨ ∃ k, n = k + 3 ∧ a n = b k := by
  rcases Nat.lt_or_ge n 3 with h | h
  · have h12 : n = 1 ∨ n = 2 := by omega
    rcases h12 with rfl | rfl
    · exact Or.inl ⟨rfl, a_one⟩
    · exact Or.inr (Or.inl ⟨rfl, a_two⟩)
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    exact Or.inr (Or.inr ⟨k, rfl, a_add_three k⟩)

theorem perm : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hn' : 1 ≤ n := hn
    show 1 ≤ a n
    rcases a_cases n hn' with ⟨_, h⟩ | ⟨_, h⟩ | ⟨k, _, h⟩
    · omega
    · omega
    · have := three_le_b k
      omega
  · intro n hn n' hn' heq
    have h1 : 1 ≤ n := hn
    have h2 : 1 ≤ n' := hn'
    rcases a_cases n h1 with ⟨hn1, h⟩ | ⟨hn1, h⟩ | ⟨k, hn1, h⟩ <;>
      rcases a_cases n' h2 with ⟨hn2, h'⟩ | ⟨hn2, h'⟩ | ⟨k', hn2, h'⟩
    · omega
    · omega
    · have := three_le_b k'
      omega
    · omega
    · omega
    · have := three_le_b k'
      omega
    · have := three_le_b k
      omega
    · have := three_le_b k
      omega
    · have hb : b k = b k' := by omega
      have := b_inj hb
      omega
  · intro m hm
    have hm' : 1 ≤ m := hm
    rcases Nat.lt_or_ge m 3 with h | h
    · have h12 : m = 1 ∨ m = 2 := by omega
      rcases h12 with rfl | rfl
      · exact ⟨1, by show 1 ≤ 1; omega, a_one⟩
      · exact ⟨2, by show 1 ≤ 2; omega, a_two⟩
    · obtain ⟨j, hj⟩ := all_terms m h
      exact ⟨j + 3, by show 1 ≤ j + 3; omega, by rw [a_add_three, hj]⟩

end OMA.P_oeis_a384275_R1_H1

theorem OMA.solution : OMA.R_oeis_a384275_R1.H1 := OMA.P_oeis_a384275_R1_H1.perm
