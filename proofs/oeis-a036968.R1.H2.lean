import OMAReductions.R_oeis_a036968_R1

open Finset OMA.S_oeis_a036968

namespace Gen

theorem a0 : a 0 = 0 := by simp [a]

theorem a1 : a 1 = 1 := by unfold a; rw [bernoulli_one]; norm_num

theorem a2 : a 2 = -1 := by unfold a; rw [bernoulli_two]; norm_num

theorem aodd (n : ℕ) : a (2 * n + 3) = 0 := by
  unfold a
  rw [bernoulli_eq_zero_of_odd ⟨n + 1, by ring⟩ (by omega), mul_zero]

theorem seidel_ps : (PowerSeries.mk fun n => a n / (n.factorial : ℚ)) * (PowerSeries.exp ℚ + 1)
    = PowerSeries.X + PowerSeries.X := by
  have hB : bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1) = PowerSeries.X :=
    bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hR : PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ) * (PowerSeries.exp ℚ ^ 2 - 1)
      = PowerSeries.X + PowerSeries.X := by
    have h := congrArg (PowerSeries.rescale (2 : ℚ)) hB
    have he : PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ) = PowerSeries.exp ℚ ^ 2 := by
      have h2 := PowerSeries.exp_pow_eq_rescale_exp (A := ℚ) 2
      rw [h2]; norm_num
    rw [map_mul, map_sub, he, map_one] at h
    rw [h]
    ext n
    rw [PowerSeries.coeff_rescale, map_add, PowerSeries.coeff_X]
    split_ifs with hn
    · subst hn; norm_num
    · simp
  have hG : (PowerSeries.mk fun n => a n / (n.factorial : ℚ)) = bernoulliPowerSeries ℚ + bernoulliPowerSeries ℚ
      - (PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ) + PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ)) := by
    ext n
    simp [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, bernoulliPowerSeries, a]
    ring
  have hne : PowerSeries.exp ℚ - 1 ≠ 0 := by
    intro h
    have h1 := congrArg (PowerSeries.coeff 1) h
    simp [PowerSeries.coeff_exp] at h1
  apply mul_right_cancel₀ hne
  rw [hG]
  calc _ = (bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1)) * (PowerSeries.exp ℚ + 1)
        + (bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1)) * (PowerSeries.exp ℚ + 1)
        - (PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ) * (PowerSeries.exp ℚ ^ 2 - 1)
          + PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ) * (PowerSeries.exp ℚ ^ 2 - 1)) := by ring
    _ = _ := by rw [hB, hR]; ring

theorem seidel (n : ℕ) (hn : 2 ≤ n) :
    ∑ l ∈ range (n + 1), (n.choose l : ℚ) * a l = - a n := by
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  have e : PowerSeries.coeff n ((PowerSeries.mk fun n => a n / (n.factorial : ℚ)) * PowerSeries.exp ℚ)
      = (∑ l ∈ range (n + 1), (n.choose l : ℚ) * a l) / (n.factorial : ℚ) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl2 : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 : ((n - l).factorial : ℚ) ≠ 0 := by positivity
    have h2 : (l.factorial : ℚ) ≠ 0 := by positivity
    simp [PowerSeries.coeff_exp, Nat.cast_choose ℚ hl2]
    field_simp
  have h := congrArg (PowerSeries.coeff n) seidel_ps
  rw [mul_add, mul_one, map_add, e, map_add, PowerSeries.coeff_X, if_neg (by omega), add_zero,
    PowerSeries.coeff_mk, ← add_div, div_eq_zero_iff] at h
  rcases h with h | h
  · linarith
  · exact absurd h hf

def b : ℕ → ℕ → ℚ
  | i, 0 => a i
  | i, j + 1 => b i j + b (i + 1) j

theorem b_zero (i : ℕ) : b i 0 = a i := by rw [b]

theorem b_succ (i j : ℕ) : b i (j + 1) = b i j + b (i + 1) j := by rw [b]

theorem b_sum : ∀ j i : ℕ, b i j = ∑ l ∈ range (j + 1), (j.choose l : ℚ) * a (i + l) := by
  intro j
  induction j with
  | zero => intro i; simp [b]
  | succ j ih =>
    intro i
    have h1 : ∑ l ∈ range (j + 1 + 1), ((j + 1).choose l : ℚ) * a (i + l)
        = ∑ l ∈ range (j + 1), (((j.choose l : ℚ) + (j.choose (l + 1) : ℚ)) * a (i + (l + 1))) + a i := by
      rw [Finset.sum_range_succ']
      congr 1
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [Nat.choose_succ_succ']; push_cast; ring
      · simp
    have h2 : ∑ l ∈ range (j + 1), (j.choose (l + 1) : ℚ) * a (i + (l + 1))
        = ∑ l ∈ range j, (j.choose (l + 1) : ℚ) * a (i + (l + 1)) := by
      rw [Finset.sum_range_succ]; simp [Nat.choose_succ_self]
    have h3 : ∑ l ∈ range (j + 1), (j.choose l : ℚ) * a (i + l)
        = ∑ l ∈ range j, (j.choose (l + 1) : ℚ) * a (i + (l + 1)) + a i := by
      rw [Finset.sum_range_succ']; simp
    have h4 : ∑ l ∈ range (j + 1), (j.choose l : ℚ) * a (i + 1 + l)
        = ∑ l ∈ range (j + 1), (j.choose l : ℚ) * a (i + (l + 1)) :=
      Finset.sum_congr rfl fun l _ => by rw [show i + 1 + l = i + (l + 1) by ring]
    rw [b_succ, ih, ih, h1, h3, h4, ← h2]
    simp only [add_mul, Finset.sum_add_distrib]
    ring

theorem b0 (n : ℕ) (hn : 2 ≤ n) : b 0 n = - a n := by
  rw [b_sum]; simpa using seidel n hn

theorem A_sum (n : ℕ) : ∑ p ∈ antidiagonal n, b p.2 p.1 = b 0 (n + 1) - b (n + 1) 0 := by
  have h1 := Finset.Nat.sum_antidiagonal_succ (f := fun p : ℕ × ℕ => b p.2 p.1) (n := n)
  have h2 := Finset.Nat.sum_antidiagonal_succ' (f := fun p : ℕ × ℕ => b p.2 p.1) (n := n)
  have h3 : ∀ p : ℕ × ℕ, b p.2 (p.1 + 1) = b p.2 p.1 + b (p.2 + 1) p.1 := fun p => b_succ _ _
  dsimp only at h1 h2
  simp only [h3, Finset.sum_add_distrib] at h1
  linarith

theorem Alt_sum : ∀ n : ℕ, ∑ p ∈ antidiagonal n, (-1 : ℚ) ^ p.1 * b p.2 p.1 = 0 := by
  intro n
  induction n with
  | zero => simp [b, a0]
  | succ n ih =>
    have h1 := Finset.Nat.sum_antidiagonal_succ (f := fun p : ℕ × ℕ => (-1 : ℚ) ^ p.1 * b p.2 p.1) (n := n)
    have h2 := Finset.Nat.sum_antidiagonal_succ' (f := fun p : ℕ × ℕ => (-1 : ℚ) ^ p.1 * b p.2 p.1) (n := n)
    have h3 : ∀ p : ℕ × ℕ, (-1 : ℚ) ^ (p.1 + 1) * b p.2 (p.1 + 1)
        = -((-1 : ℚ) ^ p.1 * b p.2 p.1) - (-1 : ℚ) ^ p.1 * b (p.2 + 1) p.1 := fun p => by
      rw [b_succ, pow_succ]; ring
    dsimp only at h1 h2
    simp only [h3, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ih, pow_zero, one_mul] at h1
    have hz : b (n + 1) 0 + (-1 : ℚ) ^ (n + 1) * b 0 (n + 1) = 0 := by
      rcases n with _ | n
      · simp [b, a0, a1]
      · rw [b0 _ (by omega), b_zero]
        rcases Nat.even_or_odd (n + 1 + 1) with he | ho
        · rw [he.neg_one_pow]; ring
        · obtain ⟨k, hk⟩ := ho
          have e : n + 1 + 1 = 2 * (k - 1) + 3 := by omega
          rw [e, aodd]; ring
    linarith

theorem pair {R : Type*} [CommRing R] (g : ℕ → R) (M : ℕ) :
    ∑ k ∈ range (2 * M), g k = ∑ l ∈ range M, (g (2 * l) + g (2 * l + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem odd_sum (m : ℕ) : ∑ l ∈ range (m + 1), b (2 * m + 2 - 2 * l) (2 * l + 1) = - a (2 * m + 4) := by
  have conv : ∀ f : ℕ × ℕ → ℚ, ∑ p ∈ antidiagonal (2 * m + 3), f p
      = ∑ l ∈ range (m + 2), (f (2 * l, 2 * m + 3 - 2 * l) + f (2 * l + 1, 2 * m + 3 - (2 * l + 1))) := fun f => by
    have h := pair (fun k => f (k, 2 * m + 3 - k)) (m + 2)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [show 2 * (m + 2) = (2 * m + 3) + 1 by ring] at h
    exact h
  have hA := A_sum (2 * m + 3)
  have hAlt := Alt_sum (2 * m + 3)
  rw [conv] at hA hAlt
  rw [show 2 * m + 3 + 1 = 2 * m + 4 by ring, b0 _ (by omega), b_zero] at hA
  have h3 : ∀ l : ℕ, (-1 : ℚ) ^ (2 * l) = 1 := fun l => by simp
  have h4 : ∀ l : ℕ, (-1 : ℚ) ^ (2 * l + 1) = -1 := fun l => by rw [pow_succ, h3]; ring
  simp only [h3, h4, Finset.sum_add_distrib, one_mul, neg_one_mul, Finset.sum_neg_distrib] at hA hAlt
  have hO : ∑ l ∈ range (m + 2), b (2 * m + 3 - (2 * l + 1)) (2 * l + 1)
      = ∑ l ∈ range (m + 1), b (2 * m + 2 - 2 * l) (2 * l + 1) := by
    rw [Finset.sum_range_succ, show 2 * m + 3 - (2 * (m + 1) + 1) = 0 by omega, b0 _ (by omega),
      show 2 * (m + 1) + 1 = 2 * m + 3 by ring, aodd, neg_zero, add_zero]
    exact Finset.sum_congr rfl fun l _ => by rw [show 2 * m + 3 - (2 * l + 1) = 2 * m + 2 - 2 * l by omega]
  rw [← hO]; linarith

theorem delta (N : ℕ) : ∀ k : ℕ, k ≤ N + 1 →
    b (N + 1 - k) (k + 1) = b (N + 1) 1 + ∑ i ∈ range k, b (N - i) (i + 1) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [Finset.sum_range_succ, ← add_assoc, ← ih (by omega), show N + 1 - (k + 1) = N - k by omega,
      show N + 1 - k = N - k + 1 by omega, b_succ (N - k) (k + 1)]
    ring

theorem b_one (i : ℕ) : b i 1 = a i + a (i + 1) := by simp [b]

def nxt (m : ℕ) (r : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => if k % 2 = 0 then nxt m r k + ∑ i ∈ Icc k (2 * m + 1), r i
      else nxt m r k - ∑ i ∈ Icc 1 (k - 1), r i

def Kr : ℕ → ℕ → ℤ
  | 0 => fun k => if k = 1 then 1 else 0
  | m + 1 => nxt m (Kr m)

theorem Kr_zero (m : ℕ) : Kr m 0 = 0 := by cases m <;> simp [Kr, nxt]

theorem Kr_s (m k : ℕ) : Kr (m + 1) (k + 1) =
    if k % 2 = 0 then Kr (m + 1) k + ∑ i ∈ Icc k (2 * m + 1), Kr m i
      else Kr (m + 1) k - ∑ i ∈ Icc 1 (k - 1), Kr m i := by rfl

theorem icc (f : ℕ → ℤ) (p q : ℕ) (h : p ≤ q + 1) :
    ∑ i ∈ Icc p q, f i = ∑ i ∈ range (q + 1), f i - ∑ i ∈ range p, f i := by
  have e : Icc p q = Ico p (q + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [e, Finset.sum_Ico_eq_sub f h]

def U (m k : ℕ) : ℤ := ∑ i ∈ range k, Kr m i

theorem r1 (m j : ℕ) (h : j ≤ m + 1) :
    Kr (m + 1) (2 * j + 1) = Kr (m + 1) (2 * j) + U m (2 * m + 2) - U m (2 * j) := by
  rw [Kr_s, if_pos (by omega), icc _ _ _ (by omega), show 2 * m + 1 + 1 = 2 * m + 2 from rfl]
  unfold U
  ring

theorem r2 (m j : ℕ) : Kr (m + 1) (2 * j + 2) = Kr (m + 1) (2 * j + 1) - U m (2 * j + 1) := by
  rw [show 2 * j + 2 = 2 * j + 1 + 1 from rfl, Kr_s, if_neg (by omega), Nat.add_sub_cancel,
    icc _ _ _ (by omega), Finset.sum_range_one, Kr_zero, sub_zero]
  unfold U
  ring

theorem step2 (m k : ℕ) (h : k ≤ 2 * m + 1) :
    Kr (m + 1) (k + 2) = Kr (m + 1) k + U m (2 * m + 2) - U m k - U m (k + 1) := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [r2, r1 m j (by omega)]
  · rw [show 2 * j + 1 + 1 = 2 * j + 2 from rfl, show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by ring,
      r1 m (j + 1) (by omega), show 2 * (j + 1) = 2 * j + 2 by ring, r2]
    ring

theorem Vl (m : ℕ) : ∀ k : ℕ, U m k + U m (k + 1) = ∑ i ∈ range k, (Kr m i + Kr m (i + 1)) := by
  intro k
  induction k with
  | zero => simp [U, Kr_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold U
    simp only [Finset.sum_range_succ]
    ring

theorem US (m : ℕ) (ih : ∀ k : ℕ, k ≤ 2 * m →
    ((Kr m k + Kr m (k + 1) : ℤ) : ℚ) = (-1) ^ (m + 1) * b (2 * m + 2 - k) (k + 1)) :
    ((U m (2 * m + 2) : ℤ) : ℚ) = (-1) ^ m * a (2 * m + 4) := by
  have e : ∀ l ∈ range (m + 1), ((Kr m (2 * l) : ℚ) + (Kr m (2 * l + 1) : ℚ))
      = (-1) ^ (m + 1) * b (2 * m + 2 - 2 * l) (2 * l + 1) := fun l hl => by
    have h := ih (2 * l) (by have := Finset.mem_range.mp hl; omega)
    push_cast at h
    exact h
  rw [show 2 * m + 2 = 2 * (m + 1) by ring]
  unfold U
  rw [pair]
  push_cast
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, odd_sum]
  ring

theorem main_pair : ∀ m k : ℕ, k ≤ 2 * m →
    ((Kr m k + Kr m (k + 1) : ℤ) : ℚ) = (-1) ^ (m + 1) * b (2 * m + 2 - k) (k + 1) := by
  intro m
  induction m with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    show ((Kr 0 0 + Kr 0 1 : ℤ) : ℚ) = (-1) ^ (0 + 1) * b 2 1
    have e0 : Kr 0 0 = 0 := Kr_zero 0
    have e1 : Kr 0 1 = 1 := by simp [Kr]
    rw [e0, e1, b_one, a2, show a (2 + 1) = 0 from aodd 0]
    norm_num
  | succ m ih =>
    have hS := US m ih
    have hstep : ∀ k : ℕ, k ≤ 2 * m + 1 →
        ((Kr (m + 1) (k + 1) + Kr (m + 1) (k + 1 + 1) : ℤ) : ℚ)
          - ((Kr (m + 1) k + Kr (m + 1) (k + 1) : ℤ) : ℚ)
          = (-1) ^ (m + 1 + 1) * b (2 * m + 3 - k) (k + 1) := by
      intro k hk
      have h1 := step2 m k hk
      have h2 := Vl m k
      have h1q : ((Kr (m + 1) (k + 1 + 1) : ℤ) : ℚ) = (Kr (m + 1) k : ℚ) + (U m (2 * m + 2) : ℚ)
          - ((U m k : ℚ) + (U m (k + 1) : ℚ)) := by
        rw [show k + 1 + 1 = k + 2 from rfl, h1]; push_cast; ring
      have h2q : (U m k : ℚ) + (U m (k + 1) : ℚ)
          = ((∑ i ∈ range k, (Kr m i + Kr m (i + 1)) : ℤ) : ℚ) := by
        rw [← h2, Int.cast_add]
      have h3 : ((∑ i ∈ range k, (Kr m i + Kr m (i + 1)) : ℤ) : ℚ)
          = (-1) ^ (m + 1) * ∑ i ∈ range k, b (2 * m + 2 - i) (i + 1) := by
        rw [Int.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi => ih i (by have := Finset.mem_range.mp hi; omega)
      have h4 := delta (2 * m + 2) k (by omega)
      rw [show 2 * m + 2 + 1 - k = 2 * m + 3 - k by omega, show 2 * m + 2 + 1 = 2 * m + 3 by ring,
        b_one (2 * m + 3), aodd m, show 2 * m + 3 + 1 = 2 * m + 4 by ring] at h4
      push_cast
      linear_combination h1q - h2q - h3 + hS - (-1) ^ m * h4
    have key : ∀ k : ℕ, k ≤ 2 * m + 2 →
        ((Kr (m + 1) k + Kr (m + 1) (k + 1) : ℤ) : ℚ) = (-1) ^ (m + 1 + 1) * b (2 * m + 4 - k) (k + 1) := by
      intro k
      induction k with
      | zero =>
        intro _
        show ((Kr (m + 1) 0 + Kr (m + 1) 1 : ℤ) : ℚ) = (-1) ^ (m + 1 + 1) * b (2 * m + 4) 1
        have h : Kr (m + 1) 1 = U m (2 * m + 2) := by
          have h0 := r1 m 0 (by omega)
          simpa [Kr_zero, U] using h0
        rw [Kr_zero, zero_add, h, hS, b_one, show 2 * m + 4 + 1 = 2 * (m + 1) + 3 by ring, aodd]
        ring
      | succ k ihk =>
        intro hk
        have h5 := hstep k (by omega)
        have h6 := ihk (by omega)
        have h7 : b (2 * m + 4 - (k + 1)) (k + 1 + 1)
            = b (2 * m + 3 - k) (k + 1) + b (2 * m + 4 - k) (k + 1) := by
          rw [b_succ, show 2 * m + 4 - (k + 1) = 2 * m + 3 - k by omega,
            show 2 * m + 3 - k + 1 = 2 * m + 4 - k by omega]
        rw [h7]
        push_cast at h5 h6 ⊢
        linear_combination h5 + h6
    intro k hk
    rw [show 2 * (m + 1) + 2 - k = 2 * m + 4 - k by omega]
    exact key k (by omega)

theorem sol : OMA.R_oeis_a036968_R1.H2 := by
  refine ⟨Kr, Kr_zero, by simp [Kr], ?_, ?_, ?_⟩
  · intro m j _
    rw [Kr_s m (2 * j), if_pos (by omega)]
  · intro m j _
    rw [show 2 * j + 2 = 2 * j + 1 + 1 from rfl, Kr_s m (2 * j + 1), if_neg (by omega),
      Nat.add_sub_cancel]
  · intro m
    have h := US m (main_pair m)
    have e : (∑ k ∈ Icc 1 (2 * m + 1), Kr m k) = ∑ i ∈ range (2 * m + 1 + 1), Kr m i := by
      rw [icc _ _ _ (by omega), Finset.sum_range_one, Kr_zero, sub_zero]
    have e2 : U m (2 * m + 2) = ∑ i ∈ range (2 * m + 1 + 1), Kr m i := rfl
    rw [e, ← e2, h, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨m, rfl⟩, one_mul]

end Gen

theorem OMA.solution : OMA.R_oeis_a036968_R1.H2 := Gen.sol
