import OMAStatements.S_oeis_a357520

namespace A357520
open OMA.S_oeis_a357520 PowerSeries

private def c : ℕ → ℕ → ℤ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => c k n - if lucas k ≤ n then c k (n - lucas k) else 0

private theorem coeff_eq (k n : ℕ) :
    coeff n (∏ i ∈ Finset.range k, (1 - X ^ lucas i : PowerSeries ℤ)) = c k n := by
  induction k generalizing n with
  | zero => simp [c, coeff_one]
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_sub, mul_one, map_sub, coeff_mul_X_pow', ih, c]
    split <;> simp_all

private theorem a_eq (n : ℕ) : a n = c (n + 2) n := coeff_eq _ _

private def deg : ℕ → ℕ
  | 0 => 0
  | k + 1 => deg k + lucas k

private theorem degree (k : ℕ) : deg k + 1 = lucas (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [deg, lucas]
    omega

private theorem support (k n : ℕ) (h : deg k < n) : c k n = 0 := by
  induction k generalizing n with
  | zero => simp [c, show n ≠ 0 by simp [deg] at h; omega]
  | succ k ih =>
    rw [deg] at h
    rw [c, if_pos (by omega), ih n (by omega), ih _ (by omega), sub_zero]

-- Complementing a subset of factors reflects its degree and changes its sign by (-1)^k.
private theorem reflect (k i j : ℕ) (h : i + j = deg k) :
    c k i = (-1 : ℤ)^k * c k j := by
  induction k generalizing i j with
  | zero =>
    have hi : i = 0 := by simp [deg] at h; omega
    have hj : j = 0 := by simp [deg] at h; omega
    simp [hi, hj]
  | succ k ih =>
    rw [deg] at h
    rw [c, c, pow_succ]
    by_cases hi : lucas k ≤ i
    · rw [if_pos hi]
      by_cases hj : lucas k ≤ j
      · rw [if_pos hj, ih i (j - lucas k) (by omega), ih (i - lucas k) j (by omega)]
        ring
      · rw [if_neg hj, support k i (by omega), ih (i - lucas k) j (by omega)]
        ring
    · rw [if_neg hi, support k j (by omega)]
      by_cases hj : lucas k ≤ j
      · rw [if_pos hj, ih i (j - lucas k) (by omega)]
        ring
      · rw [if_neg hj, support k i (by omega)]
        ring

private theorem luc_rec (k : ℕ) : lucas (k + 2) = lucas (k + 1) + lucas k := rfl

private theorem luc_step (k : ℕ) : lucas (k + 1) ≤ lucas (k + 2) := by
  rw [luc_rec]
  omega

private theorem luc_lower (n : ℕ) : n < lucas (n + 2) := by
  have pos (k : ℕ) : 0 < lucas k := by
    cases k with
    | zero => decide
    | succ k =>
      induction k with
      | zero => decide
      | succ k ih =>
        change 0 < lucas (k + 2)
        rw [luc_rec]
        omega
  induction n with
  | zero => decide
  | succ n ih =>
    change n + 1 < lucas ((n + 1) + 2)
    rw [luc_rec]
    change n + 1 < lucas (n + 2) + lucas (n + 1)
    have := pos (n + 1)
    omega

private theorem stable (k l n : ℕ) (hk : 2 ≤ k) (hkl : k ≤ l) (hn : n < lucas k) :
    c l n = c k n := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases he : k = l + 1
    · rw [he]
    · have hl : k ≤ l := by omega
      have hm := monotone_nat_of_le_succ (fun i => luc_step (i + 1))
      have hkluc : lucas k ≤ lucas l := by
        have hh := hm (show k - 2 ≤ l - 2 by omega)
        change lucas (k - 2 + 2) ≤ lucas (l - 2 + 2) at hh
        rwa [show k - 2 + 2 = k by omega, show l - 2 + 2 = l by omega] at hh
      rw [c, if_neg (by omega), sub_zero, ih hl]

private theorem low (k n : ℕ) (hk : 2 ≤ k) (hn : n < lucas k) : a n = c k n := by
  rw [a_eq]
  rcases le_total k (n + 2) with h | h
  · exact stable k (n + 2) n hk h hn
  · exact (stable (n + 2) k n (by omega) h (luc_lower n)).symm

private def sign (k : ℕ) : ℤ := (-1)^(k + 1)

private theorem sign_step (k : ℕ) : sign (k + 1) = -sign k := by
  simp [sign, pow_succ]

private theorem sign_two (k : ℕ) : sign (k + 2) = sign k := by
  rw [show k + 2 = (k + 1) + 1 by omega, sign_step, sign_step, neg_neg]

private theorem sign_sq (k : ℕ) : sign k * sign k = 1 := by
  rw [sign, ← mul_pow]
  norm_num

private noncomputable def b (k t : ℕ) : ℤ := sign k * a (lucas k - 1 - t) - a t

private theorem b_reflect (k t : ℕ) (h : t < lucas k) :
    sign k * b k (lucas k - 1 - t) = -b k t := by
  unfold b
  rw [show lucas k - 1 - (lucas k - 1 - t) = t by omega, mul_sub, ← mul_assoc, sign_sq]
  ring

-- In the new block, the old product contributes by reflection and the shifted product by subtraction.
private theorem tail (k t : ℕ) (hk : 2 ≤ k) (ht : t < lucas k) :
    a (lucas (k + 1) + t) = b k t := by
  have hd := degree (k + 1)
  change deg (k + 1) + 1 = lucas (k + 2) at hd
  have hr := luc_rec k
  have hs := luc_step (k - 1)
  rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at hs
  rw [low (k + 2) _ (by omega) (by omega), c, if_pos (by omega)]
  rw [show lucas (k + 1) + t - lucas (k + 1) = t by omega]
  rw [reflect (k + 1) (lucas (k + 1) + t) (lucas k - 1 - t) (by omega)]
  rw [← low (k + 1) t (by omega) (by omega),
      ← low (k + 1) (lucas k - 1 - t) (by omega) (by omega)]
  rfl

private theorem abs_sign (k : ℕ) : |sign k| = 1 := by
  simp [sign, abs_pow]

private theorem b_bound (q : ℕ) (hq : 2 ≤ q)
    (ih : ∀ n < lucas (q + 1), |a n| ≤ 2) (t : ℕ) (ht : t < lucas (q + 3)) :
    |b (q + 3) t| ≤ 2 := by
  have h3 := luc_rec (q + 1)
  have h2 := luc_rec q
  change lucas (q + 3) = lucas (q + 2) + lucas (q + 1) at h3
  have hs₁ : sign (q + 3) = sign (q + 1) := sign_two (q + 1)
  have hs₂ : sign (q + 3) = -sign q := by
    rw [hs₁, sign_step]
  -- On the outer intervals the reflected difference reduces to one earlier coefficient.
  have outer (u : ℕ) (hu : u < lucas (q + 1)) : |b (q + 3) u| ≤ 2 := by
    have he : lucas (q + 3) - 1 - u =
        lucas (q + 2) + (lucas (q + 1) - 1 - u) := by omega
    calc
      |b (q + 3) u| = |-(sign (q + 1) * a (lucas (q + 1) - 1 - u))| := by
        congr 1
        rw [b, he, tail (q + 1) _ (by omega) (by omega), hs₁, b_reflect _ _ hu, b]
        ring
      _ = |a (lucas (q + 1) - 1 - u)| := by rw [abs_neg, abs_mul, abs_sign, one_mul]
      _ ≤ 2 := ih _ (by omega)
  by_cases hsmall : t < lucas (q + 1)
  · exact outer t hsmall
  by_cases hlarge : lucas (q + 2) ≤ t
  · have href := congrArg abs (b_reflect (q + 3) t ht)
    rw [abs_mul, abs_sign, one_mul, abs_neg] at href
    rw [← href]
    exact outer _ (by omega)
  -- On the middle interval the two reflected terms cancel.
  · let u := t - lucas (q + 1)
    have hu : u < lucas q := by dsimp [u]; omega
    have hleft : t = lucas (q + 1) + u := by dsimp [u]; omega
    have hright : lucas (q + 3) - 1 - t =
        lucas (q + 1) + (lucas q - 1 - u) := by dsimp [u]; omega
    have hz : b (q + 3) t = 0 := by
      rw [b, hright, tail q _ hq (by omega), hs₂, neg_mul, b_reflect _ _ hu, neg_neg]
      rw [hleft, tail q u hq hu, sub_self]
    simp [hz]

private theorem bound (k : ℕ) : ∀ n < lucas k, |a n| ≤ 2 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n hn
    by_cases hk : k ≤ 6
    · have hn' : n < 18 := by
        interval_cases k <;> simp [lucas] at hn <;> omega
      rw [low 6 n (by decide) (by exact hn')]
      interval_cases n <;> decide
    · let q := k - 5
      have hq : 2 ≤ q := by dsimp [q]; omega
      have he : k = q + 5 := by dsimp [q]; omega
      have hr : lucas (q + 5) = lucas (q + 4) + lucas (q + 3) := luc_rec (q + 3)
      by_cases hl : n < lucas (q + 4)
      · exact ih (q + 4) (by omega) n hl
      · rw [he] at hn
        have hn' : n = lucas (q + 4) + (n - lucas (q + 4)) := by omega
        conv_lhs => rw [hn', tail (q + 3) _ (by omega) (by omega)]
        exact b_bound q hq (ih (q + 1) (by omega)) _ (by omega)

end A357520

theorem OMA.solution : type_of% @OMA.S_oeis_a357520.main := by
  intro n
  exact A357520.bound (n + 2) n (A357520.luc_lower n)
