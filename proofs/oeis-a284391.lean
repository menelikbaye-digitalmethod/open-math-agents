import OMAStatements.S_oeis_a284391
import Mathlib

/-!
Proof of the frequency conjecture of A284391 / A284388. Let D(w) be the number of 0's minus the
number of other letters in a word w. The square s2 of the morphism maps 0 to 001 and 1 to 11001,
so D(s2 c) = D(c), and every image has length at least 3. Hence a prefix of length n of s2 l
differs in D by at most 5 from a prefix of length m of l with 3m ≤ n, which gives the bound
|D| ≤ 5 log_3 n + 6 on every prefix of every iterate; so the frequency of 0's tends to 1/2.
The even and the odd iterates form prefix chains, which gives the stability of the letters.
-/

namespace OMA.P_oeis_a284391

open OMA.S_oeis_a284391 Filter Topology

/-- The square of the morphism on words. -/
def s2 (l : List ℕ) : List ℕ := (l.flatMap sub).flatMap sub

/-- Number of 0's minus number of other letters. -/
def D (l : List ℕ) : ℤ := (l.map (fun x => if x = 0 then (1 : ℤ) else -1)).sum

theorem D_append (l1 l2 : List ℕ) : D (l1 ++ l2) = D l1 + D l2 := by
  simp [D]

theorem D_abs_le (l : List ℕ) : |D l| ≤ l.length := by
  induction l with
  | nil => simp [D]
  | cons c l ih =>
    have h : D (c :: l) = D [c] + D l := D_append [c] l
    rw [h, List.length_cons]
    have hc : |D [c]| ≤ 1 := by
      by_cases hc : c = 0 <;> simp [D, hc]
    have := abs_add_le (D [c]) (D l)
    push_cast
    linarith

theorem s2_cons (c : ℕ) (l : List ℕ) : s2 (c :: l) = s2 [c] ++ s2 l := by
  simp [s2, List.flatMap_append]

theorem s2_single (c : ℕ) :
    (c = 0 ∧ s2 [c] = [0, 0, 1]) ∨ (c ≠ 0 ∧ s2 [c] = [1, 1, 0, 0, 1]) := by
  rcases Nat.eq_zero_or_pos c with h | h
  · left; subst h; exact ⟨rfl, rfl⟩
  · right
    refine ⟨by omega, ?_⟩
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    rfl

theorem s2_single_D (c : ℕ) : D (s2 [c]) = D [c] ∧ 3 ≤ (s2 [c]).length ∧
    (s2 [c]).length ≤ 5 := by
  rcases s2_single c with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> simp [D, h1]

theorem step (l : List ℕ) (n : ℕ) :
    ∃ m, 3 * m ≤ n ∧ |D ((s2 l).take n) - D (l.take m)| ≤ 5 := by
  induction l generalizing n with
  | nil => exact ⟨0, by omega, by simp [s2, D]⟩
  | cons c l ih =>
    obtain ⟨hD, h3, h5⟩ := s2_single_D c
    rw [s2_cons, List.take_append]
    by_cases hn : n ≤ (s2 [c]).length
    · refine ⟨0, by omega, ?_⟩
      have h0 : n - (s2 [c]).length = 0 := by omega
      rw [h0]
      have hD0 : D [] = 0 := rfl
      simp only [List.take_zero, List.append_nil, hD0, sub_zero]
      have h1 := D_abs_le ((s2 [c]).take n)
      have h2 : (((s2 [c]).take n).length : ℤ) ≤ 5 := by
        rw [List.length_take]; exact_mod_cast (show min n (s2 [c]).length ≤ 5 by omega)
      linarith
    · obtain ⟨m, hm, hb⟩ := ih (n - (s2 [c]).length)
      refine ⟨m + 1, by omega, ?_⟩
      rw [List.take_of_length_le (by omega), D_append, List.take_succ_cons]
      rw [show c :: l.take m = [c] ++ l.take m from rfl, D_append, hD]
      have : D [c] + D (List.take (n - (s2 [c]).length) (s2 l)) - (D [c] + D (List.take m l)) =
          D (List.take (n - (s2 [c]).length) (s2 l)) - D (List.take m l) := by ring
      rw [this]
      exact hb

theorem s2_append (l1 l2 : List ℕ) : s2 (l1 ++ l2) = s2 l1 ++ s2 l2 := by
  simp [s2, List.flatMap_append]

theorem s2_len (l : List ℕ) : 3 * l.length ≤ (s2 l).length := by
  induction l with
  | nil => simp [s2]
  | cons c l ih =>
    rw [s2_cons, List.length_append, List.length_cons]
    have := (s2_single_D c).2.1
    omega

theorem iter_two (k : ℕ) : iter (k + 2) = s2 (iter k) := rfl

/-- The bound on every prefix of every iterate. -/
theorem bound (e k n : ℕ) (he : e ≤ 1) :
    |D ((iter (2 * k + e)).take n)| ≤ 5 * (Nat.log 3 n : ℤ) + 6 := by
  induction k generalizing n with
  | zero =>
    have h1 := D_abs_le ((iter (2 * 0 + e)).take n)
    have h2 : (iter (2 * 0 + e)).length ≤ 1 := by
      interval_cases e
      · simp [iter]
      · simp [iter, sub]
    have h3 : (((iter (2 * 0 + e)).take n).length : ℤ) ≤ 1 := by
      rw [List.length_take]; exact_mod_cast (show min n _ ≤ 1 by omega)
    have : (0 : ℤ) ≤ Nat.log 3 n := by positivity
    linarith
  | succ k ih =>
    rw [show 2 * (k + 1) + e = 2 * k + e + 2 by ring, iter_two]
    obtain ⟨m, hm, hb⟩ := step (iter (2 * k + e)) n
    have hi := ih m
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      have hD0 : D ((iter (2 * k + e)).take 0) = 0 := rfl
      rw [hD0, sub_zero] at hb
      have : (0 : ℤ) ≤ Nat.log 3 n := by positivity
      linarith
    · have hlog : Nat.log 3 m + 1 ≤ Nat.log 3 n := by
        have h1 : Nat.log 3 (3 * m) = Nat.log 3 m + 1 := by
          rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
        rw [← h1]
        exact Nat.log_mono_right hm
      have hlog' : (Nat.log 3 m : ℤ) + 1 ≤ Nat.log 3 n := by exact_mod_cast hlog
      have := abs_sub_abs_le_abs_sub (D (List.take n (s2 (iter (2 * k + e)))))
        (D (List.take m (iter (2 * k + e))))
      linarith

theorem s2_prefix {l1 l2 : List ℕ} (h : l1 <+: l2) : s2 l1 <+: s2 l2 := by
  obtain ⟨t, rfl⟩ := h
  rw [s2_append]
  exact List.prefix_append _ _

theorem iter_prefix_base (e : ℕ) (he : e ≤ 1) : iter e <+: iter (e + 2) := by
  interval_cases e
  · exact ⟨[0, 1], rfl⟩
  · exact ⟨[1, 0, 0, 1], rfl⟩

theorem iter_prefix (e k d : ℕ) (he : e ≤ 1) : iter (2 * k + e) <+: iter (2 * (k + d) + e) := by
  induction k generalizing d with
  | zero =>
    induction d with
    | zero => exact List.prefix_refl _
    | succ d ih =>
      refine ih.trans ?_
      rw [show 2 * (0 + (d + 1)) + e = 2 * (0 + d) + e + 2 by ring, iter_two]
      rw [show 2 * (0 + d) + e = 2 * 0 + e + 2 * d by ring]
      clear ih
      induction d with
      | zero => simpa [iter_two] using iter_prefix_base e he
      | succ d ih2 =>
        rw [show 2 * 0 + e + 2 * (d + 1) = 2 * 0 + e + 2 * d + 2 by ring, iter_two]
        exact s2_prefix ih2
  | succ k ih =>
    rw [show 2 * (k + 1) + e = 2 * k + e + 2 by ring, iter_two,
      show 2 * (k + 1 + d) + e = 2 * (k + d) + e + 2 by ring, iter_two]
    exact s2_prefix (ih d)

theorem iter_len (e k : ℕ) : k + 1 ≤ (iter (2 * k + e)).length := by
  induction k with
  | zero =>
    rcases e with _ | e
    · simp [iter]
    · have : ∀ j, 1 ≤ (iter j).length := by
        intro j
        induction j with
        | zero => simp [iter]
        | succ j ihj =>
          obtain ⟨c, t, ht⟩ : ∃ c t, iter j = c :: t := by
            rcases h : iter j with _ | ⟨c, t⟩
            · rw [h] at ihj; simp at ihj
            · exact ⟨c, t, rfl⟩
          show 1 ≤ ((iter j).flatMap sub).length
          rw [ht, List.flatMap_cons, List.length_append]
          rcases c with _ | c <;> simp [sub] <;> omega
      exact this _
  | succ k ih =>
    rw [show 2 * (k + 1) + e = 2 * k + e + 2 by ring, iter_two]
    have := s2_len (iter (2 * k + e))
    omega

theorem stable (e m n : ℕ) (he : e ≤ 1) (h1 : 1 ≤ m) (h2 : m ≤ n) :
    (iter (2 * n + e)).getD (m - 1) 0 = (iter (2 * m + e)).getD (m - 1) 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  obtain ⟨t, ht⟩ := iter_prefix e m d he
  rw [← ht]
  exact List.getD_append _ _ _ _ (by have := iter_len e m; omega)

theorem zeros_succ (w : ℕ → ℕ) (n : ℕ) :
    zeros w (n + 1) = zeros w n + if w (n + 1) = 0 then 1 else 0 := by
  unfold zeros
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_Icc_succ_top (by omega)]

theorem cnt (w : ℕ → ℕ) (L : List ℕ) (n : ℕ) (hlen : n ≤ L.length)
    (hw : ∀ m, 1 ≤ m → m ≤ n → w m = L.getD (m - 1) 0) :
    2 * (zeros w n : ℤ) - n = D (L.take n) := by
  induction n with
  | zero => simp [zeros, D]
  | succ n ih =>
    rw [zeros_succ, List.take_add_one, D_append, ← ih (by omega) (fun m h1 h2 => hw m h1 (by omega))]
    have hx : L[n]? = some (L.getD n 0) := by
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem (by omega)]
    rw [hx, hw (n + 1) (by omega) le_rfl]
    simp only [Nat.add_sub_cancel, Option.toList_some]
    generalize L.getD n 0 = x
    by_cases h : x = 0 <;> simp [h, D] <;> ring

theorem key (e : ℕ) (he : e ≤ 1) (w : ℕ → ℕ)
    (hw : ∀ m, w m = (iter (2 * m + e)).getD (m - 1) 0) (n : ℕ) :
    |2 * (zeros w n : ℤ) - n| ≤ 5 * (Nat.log 3 n : ℤ) + 6 := by
  rw [cnt w (iter (2 * n + e)) n (by have := iter_len e n; omega)
    (fun m h1 h2 => by rw [hw, stable e m n he h1 h2])]
  exact bound e n n he

theorem freq (f : ℕ → ℕ) (hf : ∀ n, |2 * (f n : ℤ) - n| ≤ 5 * (Nat.log 3 n : ℤ) + 6) :
    Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  have hg : Tendsto (fun n : ℕ => (5 * Real.logb 3 n + 6) / (2 * n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.logb 3 x ^ 1 / (1 * x + 0)) atTop (𝓝 0) :=
      Real.tendsto_pow_logb_div_mul_add_atTop 1 0 1 one_ne_zero
    have h1' := h1.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    have h3 := ((h1'.const_mul (5 / 2)).add (h2.const_mul 3))
    simp only [mul_zero, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Function.comp, pow_one, one_mul]
    field_simp
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hg
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : |2 * (f n : ℝ) - n| ≤ 5 * (Nat.log 3 n : ℝ) + 6 := by exact_mod_cast hf n
  have hl : (Nat.log 3 n : ℝ) ≤ Real.logb 3 n := by exact_mod_cast Real.natLog_le_logb n 3
  rw [Real.norm_eq_abs, show (f n : ℝ) / n - 1 / 2 = (2 * f n - n) / (2 * n) by field_simp,
    abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end OMA.P_oeis_a284391

theorem OMA.solution : type_of% @OMA.S_oeis_a284391.main :=
  ⟨OMA.P_oeis_a284391.freq _ (OMA.P_oeis_a284391.key 1 le_rfl _ (fun _ => rfl)),
   OMA.P_oeis_a284391.freq _ (OMA.P_oeis_a284391.key 0 (by omega) _ (fun _ => rfl))⟩
