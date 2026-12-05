import OMAStatements.S_oeis_a079495
import Mathlib

open Finset OMA.S_oeis_a079495

namespace OMA.A079495

theorem s_step (b : ℕ) (hb : 2 ≤ b) (m d : ℕ) (hd : d < b) :
    digitSqSum b (b * m + d) = digitSqSum b m + d ^ 2 := by
  unfold digitSqSum
  rcases Nat.eq_zero_or_pos (b * m + d) with h | h
  · have hd0 : d = 0 := by omega
    have hm0 : m = 0 := by
      have h0 : b * m = 0 := by omega
      rcases Nat.mul_eq_zero.mp h0 with h1 | h1
      · omega
      · exact h1
    subst hd0; subst hm0; simp
  · rw [Nat.digits_def' (by omega) h]
    have h1 : (b * m + d) % b = d := by
      rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hd
    have h2 : (b * m + d) / b = m := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd, add_zero]
    rw [h1, h2]; simp [add_comm]

theorem s_block (b : ℕ) (hb : 2 ≤ b) (L : ℕ) : ∀ m k, k < b ^ L →
    digitSqSum b (b ^ L * m + k) = digitSqSum b m + digitSqSum b k := by
  induction L with
  | zero =>
    intro m k hk
    have h0 : k = 0 := by simpa using hk
    subst h0; simp [digitSqSum]
  | succ L ih =>
    intro m k hk
    have hk1 : k / b < b ^ L := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ] at hk; exact hk
    have hk2 : k % b < b := Nat.mod_lt _ (by omega)
    have hdm := Nat.div_add_mod k b
    have e1 : b ^ (L+1) * m + k = b * (b ^ L * m + k / b) + k % b := by
      rw [pow_succ]
      calc b ^ L * b * m + k = b ^ L * b * m + (b * (k / b) + k % b) := by rw [hdm]
        _ = b * (b ^ L * m + k / b) + k % b := by ring
    have e2 : digitSqSum b k = digitSqSum b (k / b) + (k % b) ^ 2 := by
      have h3 := s_step b hb (k / b) (k % b) hk2
      rwa [hdm] at h3
    rw [e1, s_step b hb _ _ hk2, ih m _ hk1, e2]; ring

def ones (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => b * ones b t + 1

theorem ones_s (b : ℕ) (hb : 2 ≤ b) : ∀ t, digitSqSum b (ones b t) = t
  | 0 => by simp [ones, digitSqSum]
  | t+1 => by rw [ones, s_step b hb _ 1 (by omega), ones_s b hb t]; simp

theorem ones_lt (b : ℕ) (hb : 2 ≤ b) : ∀ t, ones b t < b ^ t
  | 0 => by simp [ones]
  | t+1 => by
    have h1 := ones_lt b hb t
    have h2 : b * (ones b t + 1) ≤ b * b ^ t := Nat.mul_le_mul_left _ h1
    rw [ones, pow_succ]
    rw [mul_add] at h2
    linarith [mul_comm b (b ^ t)]

noncomputable def g (b : ℕ) (r : ZMod b) (n : ℕ) : ℝ :=
  if (digitSqSum b n : ZMod b) = r then (b:ℝ) - 1 else -1

noncomputable def G (b : ℕ) (N : ℕ) (r : ZMod b) : ℝ := ∑ n ∈ range N, g b r n

theorem g_abs (b : ℕ) (hb : 2 ≤ b) (r : ZMod b) (n : ℕ) : |g b r n| ≤ b := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  unfold g
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem g_sum (b : ℕ) [NeZero b] (n : ℕ) : ∑ r : ZMod b, g b r n = 0 := by
  have h : ∀ r : ZMod b, g b r n
      = (if (digitSqSum b n : ZMod b) = r then (b:ℝ) else 0) - 1 := by
    intro r; unfold g; split_ifs <;> ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp [ZMod.card]

theorem G_sum (b : ℕ) [NeZero b] (N : ℕ) : ∑ r : ZMod b, G b N r = 0 := by
  unfold G
  rw [Finset.sum_comm]
  simp [g_sum]

theorem sum_g_abs (b : ℕ) (hb : 2 ≤ b) (r : ZMod b) (f : ℕ → ℕ) (N : ℕ) :
    |∑ n ∈ range N, g b r (f n)| ≤ b * N := by
  calc |∑ n ∈ range N, g b r (f n)| ≤ ∑ n ∈ range N, |g b r (f n)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ range N, (b:ℝ) := Finset.sum_le_sum (fun n _ => g_abs b hb r (f n))
    _ = b * N := by simp [mul_comm]

theorem G_abs (b : ℕ) (hb : 2 ≤ b) (N : ℕ) (r : ZMod b) : |G b N r| ≤ b * N :=
  sum_g_abs b hb r (fun n => n) N

theorem g_block (b : ℕ) (hb : 2 ≤ b) (L : ℕ) (r : ZMod b) (m k : ℕ) (hk : k < b ^ L) :
    g b r (b ^ L * m + k) = g b (r - (digitSqSum b k : ZMod b)) m := by
  simp only [g, s_block b hb L m k hk, Nat.cast_add, eq_sub_iff_add_eq]

theorem sum_blocks (f : ℕ → ℝ) (B : ℕ) : ∀ M,
    ∑ n ∈ range (B * M), f n = ∑ m ∈ range M, ∑ k ∈ range B, f (B * m + k)
  | 0 => by simp
  | M+1 => by
    rw [Nat.mul_succ, Finset.sum_range_add, sum_blocks f B M, Finset.sum_range_succ]

theorem G_rec (b : ℕ) (hb : 2 ≤ b) (L M d : ℕ) (r : ZMod b) :
    G b (b ^ L * M + d) r
      = ∑ k ∈ range (b ^ L), G b M (r - (digitSqSum b k : ZMod b))
        + ∑ e ∈ range d, g b r (b ^ L * M + e) := by
  unfold G
  rw [Finset.sum_range_add, sum_blocks]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  refine Finset.sum_congr rfl (fun m _ => ?_)
  exact g_block b hb L r m k (Finset.mem_range.mp hk)

theorem contr (b : ℕ) [NeZero b] (hb : 2 ≤ b) (M : ℕ) (D : ℝ)
    (hD : ∀ x : ZMod b, |G b M x| ≤ D) (r : ZMod b) :
    |∑ k ∈ range (b ^ b), G b M (r - (digitSqSum b k : ZMod b))|
      ≤ ((b:ℝ) ^ b - b) * D := by
  let c : ZMod b → ℝ := fun t =>
    ∑ k ∈ range (b ^ b), if (digitSqSum b k : ZMod b) = t then (1:ℝ) else 0
  have step1 : ∑ k ∈ range (b ^ b), G b M (r - (digitSqSum b k : ZMod b))
      = ∑ t : ZMod b, c t * G b M (r - t) := by
    simp only [c, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp
  have step2 : ∀ t : ZMod b, 1 ≤ c t := by
    intro t
    have hmem : ones b t.val ∈ range (b ^ b) := by
      rw [Finset.mem_range]
      exact lt_of_lt_of_le (ones_lt b hb _)
        (Nat.pow_le_pow_right (by omega) (ZMod.val_lt t).le)
    have h1 := Finset.single_le_sum
      (f := fun k => if (digitSqSum b k : ZMod b) = t then (1:ℝ) else 0)
      (fun k _ => by split_ifs <;> norm_num) hmem
    have h2 : ((digitSqSum b (ones b t.val) : ℕ) : ZMod b) = t := by
      rw [ones_s b hb]; exact ZMod.natCast_zmod_val t
    simp only [h2, if_true] at h1
    exact h1
  have step3 : ∑ t : ZMod b, c t = (b:ℝ) ^ b := by
    simp only [c]
    rw [Finset.sum_comm]
    simp
  have step4 : ∑ t : ZMod b, G b M (r - t) = 0 := by
    have h := (Equiv.subLeft r).sum_comp (G b M)
    rw [G_sum] at h
    simpa using h
  rw [step1]
  calc |∑ t : ZMod b, c t * G b M (r - t)|
      = |∑ t : ZMod b, (c t - 1) * G b M (r - t)| := by
        congr 1
        simp [sub_mul, Finset.sum_sub_distrib, step4]
    _ ≤ ∑ t : ZMod b, |(c t - 1) * G b M (r - t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t : ZMod b, (c t - 1) * D := Finset.sum_le_sum (fun t _ => by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (step2 t))]
        exact mul_le_mul_of_nonneg_left (hD _) (sub_nonneg.2 (step2 t)))
    _ = ((b:ℝ) ^ b - b) * D := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, step3]
        simp [ZMod.card]

theorem G_step (b : ℕ) [NeZero b] (hb : 2 ≤ b) (D : ℝ) (M d : ℕ) (hd : d < b ^ b)
    (hD : ∀ x : ZMod b, |G b M x| ≤ D) (r : ZMod b) :
    |G b (b ^ b * M + d) r| ≤ ((b:ℝ) ^ b - b) * D + (b:ℝ) ^ b * b := by
  rw [G_rec b hb]
  have h1 := contr b hb M D hD r
  have h2 := sum_g_abs b hb r (fun e => b ^ b * M + e) d
  have hb0 : (0:ℝ) ≤ b := Nat.cast_nonneg b
  have h3 : (b:ℝ) * d ≤ (b:ℝ) ^ b * b := by
    have h4 : (d:ℝ) ≤ (b:ℝ) ^ b := by exact_mod_cast hd.le
    nlinarith
  have h5 := abs_add_le (∑ k ∈ range (b ^ b), G b M (r - (digitSqSum b k : ZMod b)))
    (∑ e ∈ range d, g b r (b ^ b * M + e))
  linarith

theorem Q (b : ℕ) [NeZero b] (hb : 2 ≤ b) : ∀ j : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ N0 : ℕ, ∀ N ≥ N0, ∀ r : ZMod b,
      |G b N r| ≤ ((((b:ℝ) ^ b - b) / (b:ℝ) ^ b) ^ j * b + ε) * N := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hB : (b:ℝ) ≤ (b:ℝ) ^ b := le_self_pow₀ (by linarith) (by omega)
  have hBpos : (0:ℝ) < (b:ℝ) ^ b := pow_pos (by linarith) _
  have hBn : 0 < b ^ b := Nat.pow_pos (by omega)
  have hθB : (b:ℝ) ^ b - b = ((b:ℝ) ^ b - b) / (b:ℝ) ^ b * (b:ℝ) ^ b := by
    field_simp
  have hθ0 : 0 ≤ ((b:ℝ) ^ b - b) / (b:ℝ) ^ b := div_nonneg (by linarith) hBpos.le
  have hθ1 : ((b:ℝ) ^ b - b) / (b:ℝ) ^ b ≤ 1 := by
    rw [div_le_one hBpos]; linarith
  generalize ((b:ℝ) ^ b - b) / (b:ℝ) ^ b = θ at hθB hθ0 hθ1 ⊢
  intro j
  induction j with
  | zero =>
    intro ε hε
    refine ⟨0, fun N _ r => ?_⟩
    have h := G_abs b hb N r
    have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
    simp only [pow_zero, one_mul]
    nlinarith
  | succ j ih =>
    intro ε hε
    obtain ⟨N0, hN0⟩ := ih (ε / 2) (by linarith)
    refine ⟨b ^ b * N0 + ⌈2 * (b:ℝ) ^ b * b / ε⌉₊, fun N hN r => ?_⟩
    have hM : N0 ≤ N / b ^ b := by
      rw [Nat.le_div_iff_mul_le hBn]
      calc N0 * b ^ b = b ^ b * N0 := mul_comm _ _
        _ ≤ b ^ b * N0 + ⌈2 * (b:ℝ) ^ b * b / ε⌉₊ := Nat.le_add_right _ _
        _ ≤ N := hN
    have hd : N % b ^ b < b ^ b := Nat.mod_lt _ hBn
    have hNeq : b ^ b * (N / b ^ b) + N % b ^ b = N := Nat.div_add_mod N (b ^ b)
    have hc0 : 0 ≤ θ ^ j * b + ε / 2 :=
      add_nonneg (mul_nonneg (pow_nonneg hθ0 _) (by linarith)) (by linarith)
    have h := G_step b hb ((θ ^ j * b + ε / 2) * ((N / b ^ b : ℕ) : ℝ)) (N / b ^ b)
      (N % b ^ b) hd (fun x => hN0 _ hM x) r
    rw [hNeq] at h
    have h2 : (b:ℝ) ^ b * ((N / b ^ b : ℕ) : ℝ) ≤ N := by
      have h7 : b ^ b * (N / b ^ b) ≤ N := Nat.mul_div_le N (b ^ b)
      exact_mod_cast h7
    have h5 : (b:ℝ) ^ b * b ≤ ε / 2 * N := by
      have h6 : 2 * (b:ℝ) ^ b * b / ε ≤ N := by
        calc 2 * (b:ℝ) ^ b * b / ε ≤ ⌈2 * (b:ℝ) ^ b * b / ε⌉₊ := Nat.le_ceil _
          _ ≤ N := by exact_mod_cast (le_trans (Nat.le_add_left _ _) hN)
      rw [div_le_iff₀ hε] at h6
      linarith
    have h3 : θ * (θ ^ j * b + ε / 2) * ((b:ℝ) ^ b * ((N / b ^ b : ℕ) : ℝ))
        ≤ θ * (θ ^ j * b + ε / 2) * N :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hθ0 hc0)
    have h4 : θ * (θ ^ j * b + ε / 2) ≤ θ ^ (j + 1) * b + ε / 2 := by
      rw [pow_succ]; nlinarith [mul_nonneg hε.le (sub_nonneg.2 hθ1)]
    have h4' : θ * (θ ^ j * b + ε / 2) * N ≤ (θ ^ (j + 1) * b + ε / 2) * N :=
      mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg N)
    have e1 : ((b:ℝ) ^ b - b) * ((θ ^ j * b + ε / 2) * ((N / b ^ b : ℕ) : ℝ))
        = θ * (θ ^ j * b + ε / 2) * ((b:ℝ) ^ b * ((N / b ^ b : ℕ) : ℝ)) := by
      rw [hθB]; ring
    have e2 : (θ ^ (j + 1) * b + ε) * N = (θ ^ (j + 1) * b + ε / 2) * N + ε / 2 * N := by
      ring
    rw [e2]; linarith

end OMA.A079495

open OMA.A079495 in
theorem OMA.solution : type_of% @OMA.S_oeis_a079495.main := by
  intro b hb r hr
  have : NeZero b := ⟨by omega⟩
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hB : (b:ℝ) ≤ (b:ℝ) ^ b := le_self_pow₀ (by linarith) (by omega)
  have hBpos : (0:ℝ) < (b:ℝ) ^ b := pow_pos (by linarith) _
  have hθ0 : 0 ≤ ((b:ℝ) ^ b - b) / (b:ℝ) ^ b := div_nonneg (by linarith) hBpos.le
  have hθ1 : ((b:ℝ) ^ b - b) / (b:ℝ) ^ b < 1 := by
    rw [div_lt_one hBpos]; linarith
  have key : ∀ N : ℕ, G b N (r : ZMod b)
      = b * (((Finset.range N).filter (fun k => digitSqSum b k % b = r)).card : ℝ) - N := by
    intro N
    have hg : ∀ n, g b (r : ZMod b) n
        = b * (if digitSqSum b n % b = r then (1:ℝ) else 0) - 1 := by
      intro n
      have hiff : ((digitSqSum b n : ℕ) : ZMod b) = (r : ZMod b) ↔ digitSqSum b n % b = r := by
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr]
      unfold g
      simp only [hiff]
      split_ifs <;> ring
    unfold G
    simp_rw [hg]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.card_filter]
    simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < ε / 2 by linarith) hθ1
  obtain ⟨N0, hN0⟩ := Q b hb j (ε / 2) (by linarith)
  refine ⟨max N0 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
  have hG := hN0 N (le_trans (le_max_left _ _) hN) (r : ZMod b)
  have hbN : (0:ℝ) < b * N := by nlinarith
  have e : (((Finset.range N).filter (fun k => digitSqSum b k % b = r)).card : ℝ) / N - 1 / b
      = G b N (r : ZMod b) / (b * N) := by
    rw [key]; field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos hbN, div_lt_iff₀ hbN]
  have h1 : (((b:ℝ) ^ b - b) / (b:ℝ) ^ b) ^ j * b + ε / 2 < ε * b := by nlinarith
  calc |G b N (r : ZMod b)| ≤ ((((b:ℝ) ^ b - b) / (b:ℝ) ^ b) ^ j * b + ε / 2) * N := hG
    _ < ε * b * N := mul_lt_mul_of_pos_right h1 hNpos
    _ = ε * (b * N) := by ring
