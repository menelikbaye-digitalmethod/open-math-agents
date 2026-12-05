import OMAReductions.R_oeis_a117547_R1
import Mathlib

/-!
Nagell's equation `2 k^2 + 1 = y^p` for `k` odd and `p` a prime with `p % 4 = 1`: only `k = 11`.

The result is classical (T. Nagell; it is also covered by Ljunggren's theorem on
`(x^n - 1)/(x - 1) = q^2`). The proof below is elementary:
* with `Q n = 1 + y + ... + y^(n-1)`, `(y - 1)/2 * Q p = k^2`; a Jacobi symbol computation
  (`J(Q n | Q m) = 1` for odd coprime `m, n` when `y % 4 = 3`) gives `Q p = q^2`;
* then `(X, q)` with `X = y^((p-1)/2)` solves `y X^2 - (y-1) q^2 = 1`, whose solutions form one
  sequence; a Störmer type divisibility argument leaves only `y = 3^a`;
* for `y = 3^a`, the sequence modulo `459 = 27 * 17` finishes.
-/

namespace OMA.Nagell

def Q (y : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => y * Q y n + 1

lemma Q_add (y a b : ℕ) : Q y (a + b) = Q y a + y ^ a * Q y b := by
  induction a with
  | zero => simp [Q]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by ring]
    simp only [Q, ih]
    ring

lemma Q_mul (y n : ℕ) : (y + 1 - 1) * Q (y + 1) n + 1 = (y + 1) ^ n := by
  induction n with
  | zero => simp [Q]
  | succ n ih =>
    simp only [Q, Nat.add_sub_cancel] at ih ⊢
    rw [pow_succ, ← ih]; ring

lemma Q_mod4 (y : ℕ) (hy : y % 4 = 3) (j : ℕ) : Q y (2 * j + 1) % 4 = 1 := by
  induction j with
  | zero => simp [Q]
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by ring]
    rw [Q, Q]
    simp [Nat.add_mod, Nat.mul_mod, hy, ih]

lemma J_y (y : ℕ) (hy : y % 4 = 3) (j : ℕ) : jacobiSym (y : ℤ) (Q y (2 * j + 1)) = 1 := by
  have hodd : Odd y := by rw [Nat.odd_iff]; omega
  rw [← jacobiSym.quadratic_reciprocity_one_mod_four (Q_mod4 y hy j) hodd]
  have h : ((Q y (2 * j + 1) : ℕ) : ℤ) % (y : ℤ) = (1 : ℤ) % (y : ℤ) := by
    rw [Q]; push_cast; simp
  rw [jacobiSym.mod_left' h, jacobiSym.one_left]

lemma J_core (y : ℕ) (hy : y % 4 = 3) : ∀ N m n : ℕ, m + n ≤ N → m % 2 = 1 → n % 2 = 1 →
    m.Coprime n → jacobiSym (Q y n : ℤ) (Q y m) = 1 := by
  intro N
  induction N with
  | zero => intro m n h hm hn; omega
  | succ N ih =>
    have core : ∀ m n : ℕ, m + n ≤ N + 1 → m % 2 = 1 → n % 2 = 1 → m < n →
        m.Coprime n → jacobiSym (Q y n : ℤ) (Q y m) = 1 := by
      intro m n h hm hn hlt hc
      obtain ⟨j, hj⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
      have hJy : jacobiSym (y : ℤ) (Q y m) = 1 := by rw [hj]; exact J_y y hy j
      have hm4 : Q y m % 4 = 1 := by rw [hj]; exact Q_mod4 y hy j
      have h2m : Q y (m + m) = Q y m + y ^ m * Q y m := Q_add y m m
      by_cases h2 : m + m ≤ n
      · obtain ⟨r, rfl⟩ : ∃ r, n = (m + m) + r := ⟨n - (m + m), by omega⟩
        have e : ((Q y (m + m + r) : ℕ) : ℤ) % (Q y m : ℤ)
            = ((y : ℤ) ^ (m + m) * (Q y r : ℤ)) % (Q y m : ℤ) := by
          apply Int.ModEq.symm
          apply (Int.modEq_iff_dvd).2
          refine ⟨1 + (y : ℤ) ^ m, ?_⟩
          rw [Q_add, h2m]; push_cast; ring
        rw [jacobiSym.mod_left' e, jacobiSym.mul_left, jacobiSym.pow_left, hJy, one_pow, one_mul]
        apply ih m r (by omega) hm (by omega)
        have : m.Coprime (r + 2 * m) := by convert hc using 1; ring
        simpa using this
      · obtain ⟨r, hr⟩ : ∃ r, m + m = n + r := ⟨m + m - n, by omega⟩
        have e : ((Q y n : ℕ) : ℤ) % (Q y m : ℤ)
            = (-1 * ((y : ℤ) ^ n * (Q y r : ℤ))) % (Q y m : ℤ) := by
          apply Int.ModEq.symm
          apply (Int.modEq_iff_dvd).2
          refine ⟨1 + (y : ℤ) ^ m, ?_⟩
          have h3 := Q_add y n r
          rw [← hr, h2m] at h3
          have h4 : ((Q y m + y ^ m * Q y m : ℕ) : ℤ) = ((Q y n + y ^ n * Q y r : ℕ) : ℤ) := by
            rw [h3]
          push_cast at h4
          linear_combination -h4
        have hneg : jacobiSym (-1) (Q y m) = 1 := by
          have ho : Odd (Q y m) := by rw [Nat.odd_iff]; omega
          rw [jacobiSym.at_neg_one ho, ZMod.χ₄_nat_one_mod_four hm4]
        rw [jacobiSym.mod_left' e, jacobiSym.mul_left, hneg, one_mul,
          jacobiSym.mul_left, jacobiSym.pow_left, hJy, one_pow, one_mul]
        apply ih m r (by omega) hm (by omega)
        have hd : m.gcd r ∣ n := by
          have h5 : m.gcd r ∣ n + r := by
            rw [← hr]; exact (Nat.dvd_add (Nat.gcd_dvd_left m r) (Nat.gcd_dvd_left m r))
          exact (Nat.dvd_add_left (Nat.gcd_dvd_right m r)).1 h5
        have h6 : m.gcd r ∣ m.gcd n := Nat.dvd_gcd (Nat.gcd_dvd_left m r) hd
        rw [hc] at h6
        exact Nat.dvd_one.1 h6
    intro m n h hm hn hc
    rcases lt_trichotomy m n with hl | he | hg
    · exact core m n h hm hn hl hc
    · subst he
      have : m = 1 := by simpa using hc
      subst this
      simp [Q]
    · obtain ⟨j, hj⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
      obtain ⟨i, hi⟩ : ∃ i, n = 2 * i + 1 := ⟨n / 2, by omega⟩
      have hn4 : Q y n % 4 = 1 := by rw [hi]; exact Q_mod4 y hy i
      have hm4 : Q y m % 4 = 1 := by rw [hj]; exact Q_mod4 y hy j
      have ho : Odd (Q y m) := by rw [Nat.odd_iff]; omega
      rw [jacobiSym.quadratic_reciprocity_one_mod_four hn4 ho]
      exact core n m (by omega) hn hm hg hc.symm

/-- Solutions of `(z+1) X^2 - z W^2 = 1`. -/
def st (z : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 => ((2 * z + 1) * (st z n).1 + 2 * z * (st z n).2,
      (2 * z + 1) * (st z n).2 + 2 * (z + 1) * (st z n).1)

lemma descent (z : ℕ) (hz : 0 < z) : ∀ N W X : ℕ, W ≤ N →
    (z + 1) * X ^ 2 = z * W ^ 2 + 1 → ∃ n, st z n = (X, W) := by
  intro N
  induction N with
  | zero =>
    intro W X hW h
    have : W = 0 := by omega
    subst this
    have h1 : z + 1 ∣ 1 := ⟨X ^ 2, by simpa using h.symm⟩
    have := Nat.le_of_dvd one_pos h1
    omega
  | succ N ih =>
    intro W X hW h
    rcases Nat.lt_or_ge W 2 with hW2 | hW2
    · have h01 : W = 0 ∨ W = 1 := by omega
      rcases h01 with rfl | rfl
      · exact ih 0 X (by omega) h
      · refine ⟨0, ?_⟩
        have hx : X ^ 2 = 1 := by
          have : (z + 1) * X ^ 2 = (z + 1) * 1 := by rw [h]; ring
          exact Nat.eq_of_mul_eq_mul_left (by omega) this
        have : X = 1 := by simpa using hx
        simp [st, this]
    · have hI : ((z : ℤ) + 1) * X ^ 2 = z * W ^ 2 + 1 := by exact_mod_cast h
      have hzI : (1 : ℤ) ≤ z := by exact_mod_cast hz
      have hWI : (2 : ℤ) ≤ W := by exact_mod_cast hW2
      have hX0 : (0 : ℤ) ≤ X := by positivity
      have hXW : (X : ℤ) < W := by
        by_contra hc
        push Not at hc
        have : (W : ℤ) ^ 2 ≤ X ^ 2 := by nlinarith
        nlinarith
      have hbig : 2 * (z : ℤ) + 2 ≤ W := by
        by_contra hc
        push Not at hc
        have h1 : (X : ℤ) ^ 2 ≤ (W - 1) ^ 2 := by nlinarith
        have h2 : ((W : ℤ) ^ 2 - 1) ≥ (z + 1) * (2 * W - 1) := by nlinarith
        nlinarith
      have hx1 : 2 * (z : ℤ) * W < (2 * z + 1) * X := by
        apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
        nlinarith
      have hw1 : 2 * ((z : ℤ) + 1) * X < (2 * z + 1) * W := by
        apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
        nlinarith
      have hw2 : (z : ℤ) * W < (z + 1) * X := by
        apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
        nlinarith
      obtain ⟨X', hX'⟩ : ∃ X' : ℕ, (X' : ℤ) = (2 * z + 1) * X - 2 * z * W :=
        ⟨((2 * (z : ℤ) + 1) * X - 2 * z * W).toNat, Int.toNat_of_nonneg (by linarith)⟩
      obtain ⟨W', hW'⟩ : ∃ W' : ℕ, (W' : ℤ) = (2 * z + 1) * W - 2 * (z + 1) * X :=
        ⟨((2 * (z : ℤ) + 1) * W - 2 * (z + 1) * X).toNat, Int.toNat_of_nonneg (by linarith)⟩
      have hlt : (W' : ℤ) < W := by rw [hW']; linarith
      have hlt' : W' < W := by exact_mod_cast hlt
      have heq : ((z : ℤ) + 1) * X' ^ 2 = z * W' ^ 2 + 1 := by
        rw [hX', hW']; linear_combination hI
      obtain ⟨n, hn⟩ := ih W' X' (by omega) (by exact_mod_cast heq)
      refine ⟨n + 1, ?_⟩
      simp only [st, hn]
      ext
      · zify; rw [hX', hW']; ring
      · zify; rw [hX', hW']; ring

lemma st_real (z n : ℕ) (a b : ℝ) (ha : a ^ 2 = z + 1) (hb : b ^ 2 = z) :
    a * (st z n).1 + b * (st z n).2 = (a + b) ^ (2 * n + 1) ∧
    a * (st z n).1 - b * (st z n).2 = (a - b) ^ (2 * n + 1) := by
  induction n with
  | zero => simp [st]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, pow_add _ (2 * n + 1) 2, pow_add _ (2 * n + 1) 2,
      ← h1, ← h2]
    simp only [st]; push_cast
    generalize ((st z n).1 : ℝ) = x
    generalize ((st z n).2 : ℝ) = w
    have hz : (z : ℝ) = b ^ 2 := hb.symm
    have ha' : a ^ 2 = b ^ 2 + 1 := by rw [ha, hb]
    rw [hz]
    have ha3 : a ^ 3 = a * (b ^ 2 + 1) := by rw [← ha']; ring
    constructor
    · ring_nf; rw [ha3, ha']; ring
    · ring_nf; rw [ha3, ha']; ring

lemma sum_pairs (f : ℕ → ℝ) (k : ℕ) :
    ∑ m ∈ Finset.range (2 * k), f m = ∑ i ∈ Finset.range k, (f (2 * i) + f (2 * i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]; ring

lemma st_sum (z n : ℕ) : (st z n).1 =
    ∑ i ∈ Finset.range (n + 1), (2 * n + 1).choose (2 * i + 1) * (z + 1) ^ i * z ^ (n - i) := by
  set a := Real.sqrt ((z : ℝ) + 1) with hadef
  set b := Real.sqrt (z : ℝ) with hbdef
  have ha : a ^ 2 = z + 1 := Real.sq_sqrt (by positivity)
  have hb : b ^ 2 = z := Real.sq_sqrt (by positivity)
  have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  obtain ⟨h1, h2⟩ := st_real z n a b ha hb
  have h3 : (a - b) ^ (2 * n + 1) = - (-a + b) ^ (2 * n + 1) := by
    rw [← Odd.neg_pow ⟨n, rfl⟩]; congr 1; ring
  have h4 : 2 * a * (st z n).1 = (a + b) ^ (2 * n + 1) - (-a + b) ^ (2 * n + 1) := by
    rw [← h1]; linear_combination h2 + h3
  have h5 : (a + b) ^ (2 * n + 1) - (-a + b) ^ (2 * n + 1) = 2 * a *
      ∑ i ∈ Finset.range (n + 1),
        ((2 * n + 1).choose (2 * i + 1) : ℝ) * (z + 1) ^ i * z ^ (n - i) := by
    rw [add_pow, add_pow, ← Finset.sum_sub_distrib, show 2 * n + 1 + 1 = 2 * (n + 1) by ring,
      sum_pairs, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ n := by have := Finset.mem_range.1 hi; omega
    have e1 : (-a) ^ (2 * i) = a ^ (2 * i) := Even.neg_pow ⟨i, by ring⟩ a
    have e2 : (-a) ^ (2 * i + 1) = - a ^ (2 * i + 1) := Odd.neg_pow ⟨i, rfl⟩ a
    rw [e1, e2, show 2 * n + 1 - (2 * i + 1) = 2 * (n - i) by omega, ← ha]
    have e3 : (z : ℝ) ^ (n - i) = b ^ (2 * (n - i)) := by rw [pow_mul, hb]
    rw [e3]; ring
  have h6 := h4.trans h5
  have h7 := mul_left_cancel₀ (by positivity) h6
  exact_mod_cast h7

lemma key_dvd (z n e r : ℕ) (hr : r.Prime) (hr5 : 5 ≤ r) (hrz : r ∣ z + 1)
    (hX : r ^ e ∣ (st z n).1) : ∀ f ≤ e, r ^ f ∣ 2 * n + 1 := by
  intro f
  induction f with
  | zero => simp
  | succ f ih =>
    intro hf
    have hft := ih (by omega)
    have hcz : r.Coprime z := by
      rw [hr.coprime_iff_not_dvd]
      intro h
      have := (Nat.dvd_add_right h).1 hrz
      exact hr.one_lt.ne' (Nat.dvd_one.1 this)
    have hX' : r ^ (f + 1) ∣ (st z n).1 := (pow_dvd_pow r hf).trans hX
    rw [st_sum, Finset.sum_range_succ'] at hX'
    have hterms : r ^ (f + 1) ∣ ∑ i ∈ Finset.range n,
        (2 * n + 1).choose (2 * (i + 1) + 1) * (z + 1) ^ (i + 1) * z ^ (n - (i + 1)) := by
      apply Finset.dvd_sum
      intro i _
      apply Dvd.dvd.mul_right
      have hid : (2 * n + 1) * (2 * n).choose (2 * (i + 1)) =
          (2 * n + 1).choose (2 * (i + 1) + 1) * (2 * (i + 1) + 1) :=
        Nat.add_one_mul_choose_eq (2 * n) (2 * (i + 1))
      set C := (2 * n + 1).choose (2 * (i + 1) + 1)
      obtain ⟨s, u, hu, hsu⟩ := Nat.exists_eq_pow_mul_and_not_dvd
        (show 2 * (i + 1) + 1 ≠ 0 by omega) r hr.ne_one
      have hs : s < i + 1 := by
        have hupos : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hu)
        have h1 : r ^ s ≤ 2 * (i + 1) + 1 := by rw [hsu]; exact Nat.le_mul_of_pos_right _ hupos
        have h2 : ∀ j : ℕ, 2 * (j + 1) + 1 < 5 ^ (j + 1) := by
          intro j
          induction j with
          | zero => norm_num
          | succ j ih => rw [pow_succ]; omega
        have h3 : 5 ^ s ≤ r ^ s := Nat.pow_le_pow_left hr5 s
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 5)).1
          (lt_of_le_of_lt (h3.trans h1) (h2 i))
      have h1 : r ^ f ∣ C * (r ^ s * u) := by
        rw [← hsu, ← hid]; exact Dvd.dvd.mul_right hft _
      have h2 : r ^ f ∣ C * r ^ s := by
        have hcu : (r ^ f).Coprime u := ((hr.coprime_iff_not_dvd).2 hu).pow_left f
        apply hcu.dvd_of_dvd_mul_right
        rw [mul_assoc]; exact h1
      have h3 : r ^ (f + 1) ∣ C * r ^ (s + 1) := by
        rw [pow_succ, pow_succ, ← mul_assoc]; exact Nat.mul_dvd_mul_right h2 r
      exact h3.trans (Nat.mul_dvd_mul_left C
        ((pow_dvd_pow r (by omega)).trans (pow_dvd_pow_of_dvd hrz _)))
    have h0 := (Nat.dvd_add_right hterms).1 hX'
    simp only [mul_zero, zero_add, Nat.choose_one_right, pow_zero, mul_one, Nat.sub_zero] at h0
    exact ((hcz.pow_left _).pow_right _).dvd_of_dvd_mul_right h0

lemma st_ge (z n : ℕ) : (z + 1) ^ n ≤ (st z n).1 := by
  induction n with
  | zero => simp [st]
  | succ n ih =>
    simp only [st]
    rw [pow_succ]
    nlinarith [Nat.zero_le (2 * z * (st z n).2), Nat.zero_le (z * (st z n).1)]

/-- No prime `r ≥ 5` divides `y`. -/
lemma no_big (z n e r : ℕ) (hz : 0 < z) (he : 0 < e) (hr : r.Prime) (hr5 : 5 ≤ r)
    (hrz : r ∣ z + 1) (hX : (st z n).1 = (z + 1) ^ e) : False := by
  have h1 : r ^ e ∣ 2 * n + 1 :=
    key_dvd z n e r hr hr5 hrz (hX ▸ pow_dvd_pow_of_dvd hrz e) e le_rfl
  have h2 := Nat.le_of_dvd (by omega) h1
  have h3 : n ≤ e := (Nat.pow_le_pow_iff_right (by omega : 1 < z + 1)).1 (hX ▸ st_ge z n)
  have h4 : ∀ j : ℕ, 2 * (j + 1) + 1 < 5 ^ (j + 1) := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ]; omega
  obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
  have h5 := h4 j
  have h6 : 5 ^ (j + 1) ≤ r ^ (j + 1) := Nat.pow_le_pow_left hr5 _
  omega

lemma st2_period (n : ℕ) : (st 2 (n + 18)).1 % 459 = (st 2 n).1 % 459 ∧
    (st 2 (n + 18)).2 % 459 = (st 2 n).2 % 459 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n + 1 + 18 = (n + 18) + 1 by ring]
    obtain ⟨h1, h2⟩ := ih
    have e : ∀ m, st 2 (m + 1) = ((2 * 2 + 1) * (st 2 m).1 + 2 * 2 * (st 2 m).2,
      (2 * 2 + 1) * (st 2 m).2 + 2 * (2 + 1) * (st 2 m).1) := fun _ => rfl
    rw [e, e n]
    generalize st 2 (n + 18) = A at *
    generalize st 2 n = B at *
    dsimp only
    omega

lemma st2_17 (n : ℕ) (h : (st 2 n).1 % 27 = 0) : (st 2 n).1 % 17 = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 18 with hn | hn
    · clear ih
      revert h; revert n; decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 18 := ⟨n - 18, by omega⟩
      have := (st2_period m).1
      have := ih m (by omega) (by omega)
      omega

/-- `3^N = 2 k^2 + 1` with `N` odd, `N ≥ 5`. -/
lemma three_case (k M : ℕ) (hM : 2 ≤ M) (h : 3 ^ (2 * M + 1) = 2 * k ^ 2 + 1) : k = 11 := by
  have h1 : (2 + 1) * (3 ^ M) ^ 2 = 2 * k ^ 2 + 1 := by rw [← h]; ring
  obtain ⟨n, hn⟩ := descent 2 (by norm_num) k k (3 ^ M) le_rfl h1
  rcases Nat.lt_or_ge M 3 with hM3 | hM3
  · have : M = 2 := by omega
    subst this
    norm_num at h
    nlinarith
  · exfalso
    have h27 : (st 2 n).1 % 27 = 0 := by
      rw [hn]
      exact Nat.mod_eq_zero_of_dvd (show 3 ^ 3 ∣ 3 ^ M from pow_dvd_pow 3 hM3)
    have h17 := st2_17 n h27
    rw [hn] at h17
    have h2 := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 17) (Nat.dvd_of_mod_eq_zero h17)
    norm_num at h2

lemma Q_modEq (y u : ℕ) (hu : y ≡ 1 [MOD u]) (n : ℕ) : Q y n ≡ n [MOD u] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Q]
    have := (hu.mul ih).add_right 1
    simpa using this

lemma sq_cop (a b c : ℕ) (hc : a.gcd b = 1) (h : a * b = c ^ 2) : ∃ d, a = d ^ 2 :=
  exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 hc) h

/-- `u * q = k^2` with `gcd u q ∣ p` prime. -/
lemma split (u q k p : ℕ) (hp : p.Prime) (hk : 0 < k) (h : u * q = k ^ 2) (hg : u.gcd q ∣ p) :
    (∃ c, q = c ^ 2) ∨ (p ∣ u ∧ ∃ c, q = p * c ^ 2) := by
  rcases (Nat.dvd_prime hp).1 hg with h1 | h1
  · left
    exact sq_cop _ _ _ ((Nat.gcd_comm _ _).trans h1) (by rw [mul_comm]; exact h)
  · right
    have hpu : p ∣ u := h1 ▸ Nat.gcd_dvd_left u q
    have hpq : p ∣ q := h1 ▸ Nat.gcd_dvd_right u q
    refine ⟨hpu, ?_⟩
    obtain ⟨u', rfl⟩ := hpu
    obtain ⟨q', rfl⟩ := hpq
    have hpk : p ∣ k := hp.dvd_of_dvd_pow (n := 2) (h ▸ Dvd.dvd.mul_right (Dvd.intro _ rfl) _)
    obtain ⟨k', rfl⟩ := hpk
    have hpp : 0 < p := hp.pos
    have hc : u'.gcd q' = 1 := by
      rw [Nat.gcd_mul_left] at h1
      exact Nat.eq_of_mul_eq_mul_left hpp (by rw [h1, mul_one])
    have h2 : u' * q' = k' ^ 2 := by
      have : (p * p) * (u' * q') = (p * p) * k' ^ 2 := by linear_combination h
      exact Nat.eq_of_mul_eq_mul_left (by positivity) this
    obtain ⟨c, hc'⟩ := sq_cop _ _ _ ((Nat.gcd_comm _ _).trans hc) (by rw [mul_comm]; exact h2)
    exact ⟨c, by rw [hc']⟩

/-- The case `Q p = p c^2` is impossible. -/
lemma no_p (y p u c : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) (hy : y % 4 = 3) (hu : y = 2 * u + 1)
    (hpu : p ∣ u) (hq : Q y p = p * c ^ 2) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; omega
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨m, hm2, hma⟩ : ∃ m : ℕ, m % 2 = 1 ∧ ((m : ℕ) : ZMod p) = a := by
    rcases Nat.mod_two_eq_zero_or_one a.val with h | h
    · exact ⟨a.val + p, by omega, by simp⟩
    · exact ⟨a.val, h, by simp⟩
  have hcop : m.Coprime p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    apply ha
    rw [← hma, (ZMod.natCast_eq_zero_iff m p).2 hd]
    exact ⟨0, by simp⟩
  have hJ := J_core y hy (m + p) m p le_rfl hm2 (by omega) hcop
  obtain ⟨j, hj⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
  have hm4 : Q y m % 4 = 1 := by rw [hj]; exact Q_mod4 y hy j
  have ho : Odd (Q y m) := by rw [Nat.odd_iff]; omega
  rw [hq] at hJ
  push_cast at hJ
  rw [jacobiSym.mul_left, jacobiSym.quadratic_reciprocity_one_mod_four hp4 ho] at hJ
  have hmod : ((Q y m : ℕ) : ℤ) % (p : ℤ) = (m : ℤ) % (p : ℤ) := by
    have h1 : y ≡ 1 [MOD p] := by
      apply Nat.ModEq.symm
      apply (Nat.modEq_iff_dvd' (by omega)).2
      rw [hu, Nat.add_sub_cancel]
      exact Dvd.dvd.mul_left hpu 2
    exact_mod_cast Q_modEq y p h1 m
  rw [jacobiSym.mod_left' hmod] at hJ
  have hneg : jacobiSym (m : ℤ) p = -1 := by
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.2
    push_cast
    rw [hma]; exact ha
  rw [hneg, jacobiSym.pow_left] at hJ
  nlinarith [sq_nonneg (jacobiSym (c : ℤ) (Q y m))]

lemma final (k y p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) (hk : k % 2 = 1)
    (h : y ^ p = 2 * k ^ 2 + 1) : k = 11 := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  obtain ⟨e, rfl⟩ : ∃ e, p = 2 * e + 1 := ⟨p / 2, by omega⟩
  have hyo : y % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one y with h0 | h0
    · exfalso
      have : (y ^ (2 * e + 1)) % 2 = 0 := by simp [Nat.pow_mod, h0]
      omega
    · exact h0
  have hk8 : k ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    have : k % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have h' : k % 8 = 1 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 7 := by omega
    rcases h' with h' | h' | h' | h' <;> rw [h']
  have hy8sq : y ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    have : y % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have h' : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
    rcases h' with h' | h' | h' | h' <;> rw [h']
  have hy8 : y % 8 = 3 := by
    have h1 : y ^ (2 * e + 1) % 8 = y % 8 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hy8sq]; simp
    omega
  obtain ⟨u, rfl⟩ : ∃ u, y = 2 * u + 1 := ⟨y / 2, by omega⟩
  have hu0 : 0 < u := by omega
  have hk0 : 0 < k := by omega
  have hQ : 2 * u * Q (2 * u + 1) (2 * e + 1) + 1 = (2 * u + 1) ^ (2 * e + 1) := by
    have := Q_mul (2 * u) (2 * e + 1)
    simpa using this
  have huQ : u * Q (2 * u + 1) (2 * e + 1) = k ^ 2 := by
    rw [h] at hQ
    have : 2 * (u * Q (2 * u + 1) (2 * e + 1)) = 2 * k ^ 2 := by linarith
    omega
  have hgcd : u.gcd (Q (2 * u + 1) (2 * e + 1)) ∣ 2 * e + 1 := by
    have hm : Q (2 * u + 1) (2 * e + 1) ≡ 2 * e + 1 [MOD u] := by
      apply Q_modEq
      apply Nat.ModEq.symm
      apply (Nat.modEq_iff_dvd' (by omega)).2
      rw [Nat.add_sub_cancel]
      exact Dvd.intro_left 2 rfl
    exact (hm.dvd_iff (Nat.gcd_dvd_left _ _)).1 (Nat.gcd_dvd_right _ _)
  rcases split u _ k (2 * e + 1) hp hk0 huQ hgcd with ⟨c, hc⟩ | ⟨hpu, c, hc⟩
  swap
  · exact (no_p (2 * u + 1) (2 * e + 1) u c hp hp4 (by omega) rfl hpu hc).elim
  have hPell : (2 * u + 1) * ((2 * u + 1) ^ e) ^ 2 = 2 * u * c ^ 2 + 1 := by
    rw [← hc, hQ]; ring
  obtain ⟨n, hn⟩ := descent (2 * u) (by omega) c c _ le_rfl hPell
  have hX : (st (2 * u) n).1 = (2 * u + 1) ^ e := by rw [hn]
  have hpow : 2 * u + 1 = 3 ^ (2 * u + 1).primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro d hd hdvd
    by_contra hd3
    have hd2 : d ≠ 2 := by rintro rfl; omega
    have hd4 : d ≠ 4 := by rintro rfl; revert hd; decide
    have := hd.two_le
    exact no_big (2 * u) n e d (by omega) (by omega) hd (by omega) hdvd hX
  set a := (2 * u + 1).primeFactorsList.length
  have hao : a % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h0
    · exfalso
      obtain ⟨b, hb⟩ : ∃ b, a = 2 * b := ⟨a / 2, by omega⟩
      rw [hb, pow_mul] at hpow
      have : (3 ^ 2) ^ b % 8 = 1 := by simp [Nat.pow_mod]
      omega
    · exact h0
  obtain ⟨b, hb⟩ : ∃ b, a = 2 * b + 1 := ⟨a / 2, by omega⟩
  rw [hpow, ← pow_mul, hb,
    show (2 * b + 1) * (2 * e + 1) = 2 * (b * (2 * e + 1) + e) + 1 by ring] at h
  exact three_case k _ (by have := Nat.zero_le (b * (2 * e + 1)); omega) h

end OMA.Nagell

theorem OMA.solution : OMA.R_oeis_a117547_R1.H2 := by
  intro k y p hp hp4 hk h
  exact OMA.Nagell.final k y p hp hp4 hk h
