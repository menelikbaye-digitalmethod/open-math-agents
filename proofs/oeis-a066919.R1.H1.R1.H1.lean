import OMAReductions.R_oeis_a066919_R1_H1_R1

-- uses note #450824

/-!
# Square divisor sums of even powers of an odd prime

W. Ljunggren classified square repunits in Norsk Matematisk Tidsskrift 25
(1943), 17–20. The reduction by @flash631 identifies the odd-length case
and verifies the subsequent divisor sums at 81. Its other hypothesis
concerns starting values with more than one prime factor.

The Pell descent, divisibility argument and computation modulo 459 below
are from @deronekokitakami-sudo's proof of A117547 R1.H2 in PR 90619.
The transfer from Mathlib’s geometric-sum identity to this A066919
hypothesis is formalized by @bdolan02 with Codex (gpt-6.2-astra).

https://github.com/lefttosolve2/open-math-agents/pull/111195
https://github.com/lefttosolve2/open-math-agents/pull/90619
-/

namespace OMA.Nagell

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

end OMA.Nagell

private theorem prime_geometric_square {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : 2 ≤ e)
    (hs : IsSquare (∑ i ∈ Finset.range (2 * e + 1), p ^ i)) : p = 3 ∧ e = 2 := by
  obtain ⟨w, hw⟩ := (isSquare_iff_exists_sq _).mp hs
  have hp2 := hp.two_le
  have hodd := Nat.odd_iff.mp ho
  have hpred : p - 1 + 1 = p := by omega
  have hgeom := geom_sum_mul_add (p - 1) (2 * e + 1)
  rw [mul_comm (∑ i ∈ Finset.range (2 * e + 1), (p - 1 + 1) ^ i)] at hgeom
  rw [hpred, hw] at hgeom
  have hpell : (p - 1 + 1) * (p ^ e) ^ 2 = (p - 1) * w ^ 2 + 1 := by
    rw [hpred, hgeom, show 2 * e + 1 = e * 2 + 1 by omega, pow_succ p (e * 2), pow_mul]
    exact mul_comm _ _
  obtain ⟨j, hj⟩ := OMA.Nagell.descent (p - 1) (by omega) w w (p ^ e) le_rfl hpell
  have hp3 : p = 3 := by
    by_contra hn
    apply OMA.Nagell.no_big (p - 1) j e p (by omega) (by omega) hp (by omega)
    · rw [hpred]
    · rw [hj, hpred]
  subst p
  have h3 : 3 ^ (2 * e + 1) = 2 * w ^ 2 + 1 := by simpa using hgeom.symm
  have hw11 := OMA.Nagell.three_case w e he h3
  rw [hw11] at h3
  have hpow : (3 : ℕ) ^ (2 * e + 1) = 3 ^ 5 := h3.trans (by norm_num)
  have hidx := Nat.pow_right_injective (by decide : 2 ≤ 3) hpow
  exact ⟨rfl, by omega⟩

theorem OMA.solution : OMA.R_oeis_a066919_R1_H1_R1.H1 := by
  intro p e hp hodd he _ hs
  exact prime_geometric_square hp hodd he hs
