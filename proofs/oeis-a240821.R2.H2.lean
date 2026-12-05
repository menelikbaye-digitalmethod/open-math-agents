import OMAReductions.R_oeis_a240821_R2

/-!
# Immortality of the `(4k, k)` meta-Fibonacci family (OEIS A240821, step R2.H2)

We construct the Hofstadter-Huber-Tanny `V`-sequence (`V(1..4) = 1`,
`V(n) = V(n - V(n - 1)) + V(n - V(n - 4))`) via a memoized prefix list and prove by strong
induction (following Balamohan-Kuznetsov-Tanny 2007, Theorem 1) that successive terms increase by
`0` or `1` and three-step differences lie in `{1, 2}` for `n ≥ 9`. Shifting by `3` gives the
base `(4, 1)` sequence `f₁(m) = V(m + 3)`, and for general `k ≥ 1` the block-interleaved sequence
`f_k(k * q + r) = k * f₁(q + 1) - (f₁(q + 2) - f₁(q + 1)) * (k - r)` (`1 ≤ r ≤ k`) witnesses
`Immortal (4 * k) k`.
-/

namespace MetaFibFourK

open OMA.S_oeis_a240821

private lemma getD_append_left : ∀ (xs ys : List ℕ) (i d : ℕ), i < xs.length →
    (xs ++ ys).getD i d = xs.getD i d
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _, _ => rfl
  | _ :: xs, ys, i + 1, d, h => getD_append_left xs ys i d (Nat.lt_of_succ_lt_succ h)

private lemma getD_append_length : ∀ (xs : List ℕ) (x d : ℕ),
    (xs ++ [x]).getD xs.length d = x
  | [], _, _ => rfl
  | _ :: xs, x, d => getD_append_length xs x d

private def vNext (xs : List ℕ) : ℕ :=
  let n := xs.length
  if n = 0 then 0
  else if n ≤ 4 then 1
  else xs.getD (n - xs.getD (n - 1) 0) 0 + xs.getD (n - xs.getD (n - 4) 0) 0

private def vList : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let xs := vList n
    xs ++ [vNext xs]

private lemma length_vList : ∀ n : ℕ, (vList n).length = n + 1
  | 0 => rfl
  | n + 1 => by simp [vList, length_vList n]

private def V (n : ℕ) : ℕ := (vList n).getD n 0

private lemma vList_getD_eq_V {n i : ℕ} (hi : i ≤ n) : (vList n).getD i 0 = V i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · dsimp only [vList]
      rw [getD_append_left (vList n) _ i 0 (by rw [length_vList]; omega)]
      exact ih (by omega)

private lemma V_step_raw (n : ℕ) : V (n + 1) = vNext (vList n) := by
  dsimp only [V, vList]
  have hlen : (vList n).length = n + 1 := length_vList n
  rw [← hlen, getD_append_length]

private lemma V_rec {m : ℕ} (hm : 5 ≤ m) (h1 : 1 ≤ V (m - 1)) (h4 : 1 ≤ V (m - 4)) :
    V m = V (m - V (m - 1)) + V (m - V (m - 4)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1 ⊢
  rw [V_step_raw n]
  dsimp only [vNext]
  rw [length_vList n]
  have hn0 : ¬ n + 1 = 0 := by omega
  have hn4 : ¬ n + 1 ≤ 4 := by omega
  simp only [hn0, hn4, ↓reduceIte, Nat.add_sub_cancel]
  have e1 : (vList n).getD n 0 = V n := vList_getD_eq_V le_rfl
  have e4 : (vList n).getD (n + 1 - 4) 0 = V (n + 1 - 4) := vList_getD_eq_V (by omega)
  rw [e1, e4, vList_getD_eq_V (by omega : n + 1 - V n ≤ n),
    vList_getD_eq_V (by omega : n + 1 - V (n + 1 - 4) ≤ n)]

private def P (m : ℕ) : Prop :=
  (1 ≤ m → 1 ≤ V m) ∧
  (2 ≤ m → V (m - 1) ≤ V m ∧ V m ≤ V (m - 1) + 1 ∧ 3 * V m ≤ 2 * m) ∧
  (9 ≤ m → V (m - 3) + 1 ≤ V m ∧ V m ≤ V (m - 3) + 2)

private instance (m : ℕ) : Decidable (P m) := by
  unfold P
  infer_instance

private lemma P_base : ∀ m ≤ 30, P m := by decide

private lemma V_five : V 5 = 2 := by decide

private lemma ih_mono {n : ℕ} (ih : ∀ m < n, P m) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b < n) :
    V a ≤ V b := by
  induction b with
  | zero => omega
  | succ b ihb =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ihb (by omega) (by omega)).trans ((ih (b + 1) hb).2.1 (by omega)).1

private lemma ih_v5 {n : ℕ} (ih : ∀ m < n, P m) {m : ℕ} (hm5 : 5 ≤ m) (hlt : m < n) : 2 ≤ V m := by
  have h := ih_mono ih (by omega : 1 ≤ 5) hm5 hlt
  rwa [V_five] at h

private lemma ih_veq {n : ℕ} (ih : ∀ m < n, P m) {m : ℕ} (hm5 : 5 ≤ m) (hle : m ≤ n) :
    V m = V (m - V (m - 1)) + V (m - V (m - 4)) :=
  V_rec hm5 ((ih (m - 1) (by omega)).1 (by omega)) ((ih (m - 4) (by omega)).1 (by omega))

private lemma P_goalA_c1 {n : ℕ} (hn : 31 ≤ n) (ih : ∀ m < n, P m)
    (eq7 : V (n - 1) = V (n - 2)) (eq8 : V (n - 4) = V (n - 5))
    (eq9 : V (n - V (n - 1)) = V (n - 1 - V (n - 2)) + 1)
    (hc1 : V (n - 2) = V (n - 4) + 2) :
    V (n - V (n - 4)) = V (n - 1 - V (n - 5)) := by
  have ub4 := ((ih (n - 4) (by omega)).2.1 (by omega)).2.2
  have lb4 := ih_v5 ih (by omega : 5 ≤ n - 4) (by omega)
  have lb6 := ih_v5 ih (by omega : 5 ≤ n - 6) (by omega)
  have lb7 := ih_v5 ih (by omega : 5 ≤ n - 7) (by omega)
  have s1_2 := (ih (n - 2) (by omega)).2.1 (by omega)
  have s1_3 := (ih (n - 3) (by omega)).2.1 (by omega)
  have s1_5 := (ih (n - 5) (by omega)).2.1 (by omega)
  have s1_6 := (ih (n - 6) (by omega)).2.1 (by omega)
  have s3_4 := (ih (n - 4) (by omega)).2.2 (by omega)
  rw [show n - 2 - 1 = n - 3 by omega] at s1_2
  rw [show n - 3 - 1 = n - 4 by omega] at s1_3
  rw [show n - 5 - 1 = n - 6 by omega] at s1_5
  rw [show n - 6 - 1 = n - 7 by omega] at s1_6
  rw [show n - 4 - 3 = n - 7 by omega] at s3_4
  have eq10 : V (n - 2 - V (n - 4)) = V (n - 3 - V (n - 4)) + 1 := by
    have i1 : n - V (n - 1) = n - 2 - V (n - 4) := by omega
    have i2 : n - 1 - V (n - 2) = n - 3 - V (n - 4) := by omega
    rw [← i1, ← i2]; exact eq9
  have eq_n2 : V (n - 2) = V (n - 2 - V (n - 3)) + V (n - 2 - V (n - 6)) := by
    simpa [Nat.sub_sub] using ih_veq ih (by omega : 5 ≤ n - 2) (by omega)
  have eq_n3 : V (n - 3) = V (n - 3 - V (n - 4)) + V (n - 3 - V (n - 7)) := by
    simpa [Nat.sub_sub] using ih_veq ih (by omega : 5 ≤ n - 3) (by omega)
  have hm23 : n - 2 - V (n - 3) = n - 3 - V (n - 4) := by omega
  rw [hm23] at eq_n2
  have eq11 : V (n - 2 - V (n - 6)) = V (n - 3 - V (n - 7)) + 1 := by omega
  have eq67 : V (n - 6) = V (n - 7) := by
    by_contra hne
    have : n - 2 - V (n - 6) = n - 3 - V (n - 7) := by omega
    rw [this] at eq11; omega
  have eq12 : V (n - 1 - V (n - 4)) = V (n - 2 - V (n - 4)) + 1 := by
    have i1 : n - 2 - V (n - 6) = n - 1 - V (n - 4) := by omega
    have i2 : n - 3 - V (n - 7) = n - 2 - V (n - 4) := by omega
    rw [← i1, ← i2]; exact eq11
  have hs3_f := (ih (n - V (n - 4)) (by omega)).2.2 (by omega)
  have hs1_f := (ih (n - V (n - 4)) (by omega)).2.1 (by omega)
  have i3 : n - V (n - 4) - 3 = n - 3 - V (n - 4) := by omega
  have i3' : n - V (n - 4) - 1 = n - 1 - V (n - 4) := by omega
  have i4 : n - 1 - V (n - 5) = n - 1 - V (n - 4) := by omega
  rw [i3] at hs3_f
  rw [i3'] at hs1_f
  rw [i4]
  omega

private lemma P_goalA_c2 {n : ℕ} (hn : 31 ≤ n) (ih : ∀ m < n, P m)
    (eq7 : V (n - 1) = V (n - 2)) (eq8 : V (n - 4) = V (n - 5))
    (eq9 : V (n - V (n - 1)) = V (n - 1 - V (n - 2)) + 1)
    (hc2 : V (n - 2) = V (n - 4) + 1) :
    V (n - V (n - 4)) = V (n - 1 - V (n - 5)) := by
  have ub5 := ((ih (n - 5) (by omega)).2.1 (by omega)).2.2
  have ub8 := ((ih (n - 8) (by omega)).2.1 (by omega)).2.2
  have lb5 := ih_v5 ih (by omega : 5 ≤ n - 5) (by omega)
  have s3_5 := (ih (n - 5) (by omega)).2.2 (by omega)
  rw [show n - 5 - 3 = n - 8 by omega] at s3_5
  have eq_n1 : V (n - 1) = V (n - 1 - V (n - 2)) + V (n - 1 - V (n - 5)) := by
    simpa [Nat.sub_sub] using ih_veq ih (by omega : 5 ≤ n - 1) (by omega)
  have eq_n4 : V (n - 4) = V (n - 4 - V (n - 5)) + V (n - 4 - V (n - 8)) := by
    simpa [Nat.sub_sub] using ih_veq ih (by omega : 5 ≤ n - 4) (by omega)
  have i_m0 : n - 1 - V (n - 2) = n - 2 - V (n - 5) := by omega
  have i_m1 : n - V (n - 1) = n - 1 - V (n - 5) := by omega
  have eq14 : V (n - 1 - V (n - 5)) = V (n - 2 - V (n - 5)) + 1 := by
    rw [← i_m1, ← i_m0]; exact eq9
  have eq15 : 2 * V (n - 2 - V (n - 5)) = V (n - 4 - V (n - 5)) + V (n - 4 - V (n - 8)) := by
    rw [i_m0, eq14] at eq_n1; omega
  have hle_a : V (n - 4 - V (n - 8)) ≤ V (n - 2 - V (n - 5)) :=
    ih_mono ih (by omega) (by omega) (by omega)
  have hle_b : V (n - 4 - V (n - 5)) ≤ V (n - 2 - V (n - 5)) :=
    ih_mono ih (by omega) (by omega) (by omega)
  have eq17 : V (n - 2 - V (n - 5)) = V (n - 4 - V (n - 5)) := by omega
  have hs3_k2 := (ih (n - 2 - V (n - 5)) (by omega)).2.2 (by omega)
  have hs1_k4 := (ih (n - 4 - V (n - 5)) (by omega)).2.1 (by omega)
  have ik5 : n - 2 - V (n - 5) - 3 = n - 5 - V (n - 5) := by omega
  have ik5' : n - 4 - V (n - 5) - 1 = n - 5 - V (n - 5) := by omega
  rw [ik5] at hs3_k2
  rw [ik5'] at hs1_k4
  have eq18 : V (n - 4 - V (n - 5)) = V (n - 5 - V (n - 5)) + 1 := by omega
  set k := n - V (n - 5)
  have hk_eq : n - V (n - 4) = k := by omega
  have eq_k : V k = V (k - V (k - 1)) + V (k - V (k - 4)) :=
    ih_veq ih (by omega : 5 ≤ k) (by omega)
  have eq_k1 : V (k - 1) = V (k - 1 - V (k - 2)) + V (k - 1 - V (k - 5)) := by
    simpa [Nat.sub_sub] using ih_veq ih (by omega : 5 ≤ k - 1) (by omega)
  have jk1 : k - 1 = n - 1 - V (n - 5) := by omega
  have jk2 : k - 2 = n - 2 - V (n - 5) := by omega
  have jk4 : k - 4 = n - 4 - V (n - 5) := by omega
  have jk5 : k - 5 = n - 5 - V (n - 5) := by omega
  have ek1 : V (k - 1) = V (k - 2) + 1 := by rw [jk1, jk2]; exact eq14
  have ek4 : V (k - 4) = V (k - 5) + 1 := by rw [jk4, jk5]; exact eq18
  have im : k - V (k - 1) = k - 1 - V (k - 2) := by omega
  have ifa : k - V (k - 4) = k - 1 - V (k - 5) := by omega
  rw [hk_eq, ← jk1, eq_k, im, ifa, eq_k1]

private lemma P_goalA {n : ℕ} (hn : 31 ≤ n) (ih : ∀ m < n, P m) :
    V (n - 1) ≤ V n ∧ V n ≤ V (n - 1) + 1 := by
  have ub1 := ((ih (n - 1) (by omega)).2.1 (by omega)).2.2
  have ub4 := ((ih (n - 4) (by omega)).2.1 (by omega)).2.2
  have lb1 := ih_v5 ih (by omega : 5 ≤ n - 1) (by omega)
  have lb4 := ih_v5 ih (by omega : 5 ≤ n - 4) (by omega)
  have s1_1 := (ih (n - 1) (by omega)).2.1 (by omega)
  have s1_4 := (ih (n - 4) (by omega)).2.1 (by omega)
  have s3_1 := (ih (n - 1) (by omega)).2.2 (by omega)
  rw [show n - 1 - 1 = n - 2 by omega] at s1_1
  rw [show n - 4 - 1 = n - 5 by omega] at s1_4
  rw [show n - 1 - 3 = n - 4 by omega] at s3_1
  have eq_n := ih_veq ih (by omega : 5 ≤ n) le_rfl
  have eq_n1 : V (n - 1) = V (n - 1 - V (n - 2)) + V (n - 1 - V (n - 5)) := by
    simpa [Nat.sub_sub] using ih_veq ih (by omega : 5 ≤ n - 1) (by omega)
  have hm_step : V (n - 1 - V (n - 2)) ≤ V (n - V (n - 1)) ∧
      V (n - V (n - 1)) ≤ V (n - 1 - V (n - 2)) + 1 := by
    rcases (by omega : V (n - 1) = V (n - 2) + 1 ∨ V (n - 1) = V (n - 2)) with h | h
    · have heq : n - V (n - 1) = n - 1 - V (n - 2) := by omega
      rw [heq]; exact ⟨le_rfl, by omega⟩
    · have heq : n - 1 - V (n - 2) = n - V (n - 1) - 1 := by omega
      rw [heq]
      have hs := (ih (n - V (n - 1)) (by omega)).2.1 (by omega)
      exact ⟨hs.1, hs.2.1⟩
  have hf_step : V (n - 1 - V (n - 5)) ≤ V (n - V (n - 4)) ∧
      V (n - V (n - 4)) ≤ V (n - 1 - V (n - 5)) + 1 := by
    rcases (by omega : V (n - 4) = V (n - 5) + 1 ∨ V (n - 4) = V (n - 5)) with h | h
    · have heq : n - V (n - 4) = n - 1 - V (n - 5) := by omega
      rw [heq]; exact ⟨le_rfl, by omega⟩
    · have heq : n - 1 - V (n - 5) = n - V (n - 4) - 1 := by omega
      rw [heq]
      have hs := (ih (n - V (n - 4)) (by omega)).2.1 (by omega)
      exact ⟨hs.1, hs.2.1⟩
  refine ⟨by omega, ?_⟩
  by_cases h7 : V (n - 1) = V (n - 2) + 1
  · have heq : n - V (n - 1) = n - 1 - V (n - 2) := by omega
    rw [heq] at eq_n; omega
  have eq7 : V (n - 1) = V (n - 2) := by omega
  by_cases h8 : V (n - 4) = V (n - 5) + 1
  · have heq : n - V (n - 4) = n - 1 - V (n - 5) := by omega
    rw [heq] at eq_n; omega
  have eq8 : V (n - 4) = V (n - 5) := by omega
  by_cases h9 : V (n - V (n - 1)) = V (n - 1 - V (n - 2))
  · omega
  have eq9 : V (n - V (n - 1)) = V (n - 1 - V (n - 2)) + 1 := by omega
  suffices hfeq : V (n - V (n - 4)) = V (n - 1 - V (n - 5)) by omega
  rcases (by omega : V (n - 2) = V (n - 4) + 2 ∨ V (n - 2) = V (n - 4) + 1) with hc1 | hc2
  · exact P_goalA_c1 hn ih eq7 eq8 eq9 hc1
  · exact P_goalA_c2 hn ih eq7 eq8 eq9 hc2

private lemma P_goalC {n : ℕ} (hn : 31 ≤ n) (ih : ∀ m < n, P m)
    (goalA : V (n - 1) ≤ V n ∧ V n ≤ V (n - 1) + 1) :
    V (n - 3) + 1 ≤ V n ∧ V n ≤ V (n - 3) + 2 := by
  have ub1 := ((ih (n - 1) (by omega)).2.1 (by omega)).2.2
  have ub4 := ((ih (n - 4) (by omega)).2.1 (by omega)).2.2
  have ub7 := ((ih (n - 7) (by omega)).2.1 (by omega)).2.2
  have lb1 := ih_v5 ih (by omega : 5 ≤ n - 1) (by omega)
  have lb4 := ih_v5 ih (by omega : 5 ≤ n - 4) (by omega)
  have lb5 := ih_v5 ih (by omega : 5 ≤ n - 5) (by omega)
  have lb6 := ih_v5 ih (by omega : 5 ≤ n - 6) (by omega)
  have s1_1 := (ih (n - 1) (by omega)).2.1 (by omega)
  have s1_2 := (ih (n - 2) (by omega)).2.1 (by omega)
  have s1_3 := (ih (n - 3) (by omega)).2.1 (by omega)
  have s1_4 := (ih (n - 4) (by omega)).2.1 (by omega)
  have s1_5 := (ih (n - 5) (by omega)).2.1 (by omega)
  have s3_1 := (ih (n - 1) (by omega)).2.2 (by omega)
  have s3_3 := (ih (n - 3) (by omega)).2.2 (by omega)
  have s3_4 := (ih (n - 4) (by omega)).2.2 (by omega)
  rw [show n - 1 - 1 = n - 2 by omega] at s1_1
  rw [show n - 2 - 1 = n - 3 by omega] at s1_2
  rw [show n - 3 - 1 = n - 4 by omega] at s1_3
  rw [show n - 4 - 1 = n - 5 by omega] at s1_4
  rw [show n - 5 - 1 = n - 6 by omega] at s1_5
  rw [show n - 1 - 3 = n - 4 by omega] at s3_1
  rw [show n - 3 - 3 = n - 6 by omega] at s3_3
  rw [show n - 4 - 3 = n - 7 by omega] at s3_4
  rcases (by omega : V (n - 1) = V (n - 3) + 1 ∨ V (n - 1) = V (n - 3) + 2 ∨
      V (n - 1) = V (n - 3)) with hc1 | hc2 | hc3
  · omega
  · have eq_n1 : V (n - 1) = V (n - 1 - V (n - 2)) + V (n - 1 - V (n - 5)) := by
      simpa [Nat.sub_sub] using ih_veq ih (by omega : 5 ≤ n - 1) (by omega)
    have eq_n2 : V (n - 2) = V (n - 2 - V (n - 3)) + V (n - 2 - V (n - 6)) := by
      simpa [Nat.sub_sub] using ih_veq ih (by omega : 5 ≤ n - 2) (by omega)
    have im12 : n - 1 - V (n - 2) = n - 2 - V (n - 3) := by omega
    rw [im12] at eq_n1
    have eq56 : V (n - 1 - V (n - 5)) = V (n - 2 - V (n - 6)) + 1 := by omega
    have hv56 : V (n - 5) = V (n - 6) := by
      by_contra hne
      have : n - 1 - V (n - 5) = n - 2 - V (n - 6) := by omega
      rw [this] at eq56; omega
    have hv45 : V (n - 4) = V (n - 5) + 1 := by omega
    have eq_n := ih_veq ih (by omega : 5 ≤ n) le_rfl
    have eq_n1' : V (n - 1) = V (n - 1 - V (n - 2)) + V (n - 1 - V (n - 5)) := by
      simpa [Nat.sub_sub] using ih_veq ih (by omega : 5 ≤ n - 1) (by omega)
    have j1 : n - V (n - 1) = n - 1 - V (n - 2) := by omega
    have j4 : n - V (n - 4) = n - 1 - V (n - 5) := by omega
    rw [j1, j4] at eq_n
    omega
  · have eq_n := ih_veq ih (by omega : 5 ≤ n) le_rfl
    have eq_n3 : V (n - 3) = V (n - 3 - V (n - 4)) + V (n - 3 - V (n - 7)) := by
      simpa [Nat.sub_sub] using ih_veq ih (by omega : 5 ≤ n - 3) (by omega)
    have hs3_f := (ih (n - V (n - 4)) (by omega)).2.2 (by omega)
    have i3 : n - V (n - 4) - 3 = n - 3 - V (n - 4) := by omega
    rw [i3] at hs3_f
    have hmono_m : V (n - 3 - V (n - 7)) ≤ V (n - V (n - 1)) :=
      ih_mono ih (by omega) (by omega) (by omega)
    omega

private theorem P_all (n : ℕ) : P n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn30 : n ≤ 30
    · exact P_base n hn30
    have hn : 31 ≤ n := by omega
    have goalA := P_goalA hn ih
    have goalC := P_goalC hn ih goalA
    have ub3 := ((ih (n - 3) (by omega)).2.1 (by omega)).2.2
    have lb1 := ih_v5 ih (by omega : 5 ≤ n - 1) (by omega)
    refine ⟨fun _ => by omega, fun _ => ⟨goalA.1, goalA.2, by omega⟩, fun _ => goalC⟩

private def f1 (m : ℕ) : ℕ := V (m + 3)

private lemma f1_seed : ∀ m, 1 ≤ m → m ≤ 4 → f1 m = m := by
  intro m h1 h4
  interval_cases m <;> decide

private lemma f1_five : f1 5 = 5 := by decide

private lemma f1_pos {m : ℕ} : 1 ≤ f1 m :=
  (P_all (m + 3)).1 (by omega)

private lemma f1_step1 (m : ℕ) : f1 m ≤ f1 (m + 1) ∧ f1 (m + 1) ≤ f1 m + 1 := by
  have h := (P_all (m + 4)).2.1 (by omega)
  exact ⟨h.1, h.2.1⟩

private lemma f1_mono {a b : ℕ} (hab : a ≤ b) : f1 a ≤ f1 b := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega)).trans (f1_step1 b).1

private lemma f1_lt_self {m : ℕ} (hm : 4 < m) : f1 (m - 1) < m ∧ f1 (m - 4) < m := by
  by_cases hm5 : m = 5
  · subst hm5; decide
  have hub := ((P_all (m + 2)).2.1 (by omega)).2.2
  have h1 : f1 (m - 1) < m := by
    have heq : m - 1 + 3 = m + 2 := by omega
    dsimp only [f1]
    rw [heq]
    omega
  exact ⟨h1, lt_of_le_of_lt (f1_mono (by omega)) h1⟩

private lemma f1_rec {m : ℕ} (hm : 4 < m) :
    f1 m = f1 (m - f1 (m - 1)) + f1 (m - f1 (m - 4)) := by
  obtain ⟨hl1, hl4⟩ := f1_lt_self hm
  have hv := V_rec (m := m + 3) (by omega) ((P_all (m + 2)).1 (by omega))
    ((P_all (m - 1)).1 (by omega))
  have e1 : m + 3 - 1 = m - 1 + 3 := by omega
  have e4 : m + 3 - 4 = m - 4 + 3 := by omega
  rw [e1, e4] at hv
  change V (m + 3) = V (m - f1 (m - 1) + 3) + V (m - f1 (m - 4) + 3)
  have s1 : m + 3 - V (m - 1 + 3) = m - f1 (m - 1) + 3 := by dsimp only [f1] at hl1 ⊢; omega
  have s4 : m + 3 - V (m - 4 + 3) = m - f1 (m - 4) + 3 := by dsimp only [f1] at hl4 ⊢; omega
  rw [← s1, ← s4]
  exact hv

private def fk (k i : ℕ) : ℕ :=
  let q := (i - 1) / k
  let r := (i - 1) % k + 1
  k * f1 (q + 1) - (f1 (q + 2) - f1 (q + 1)) * (k - r)

private lemma qr_spec {k : ℕ} (hk : 1 ≤ k) (q r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    (k * q + r - 1) / k = q ∧ (k * q + r - 1) % k + 1 = r := by
  have h1 : k * q + r - 1 = (r - 1) + k * q := by omega
  have hlt : r - 1 < k := by omega
  rw [h1, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hlt, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  exact ⟨rfl, by omega⟩

private lemma qr_decomp {k i : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i) :
    ∃ q r : ℕ, 1 ≤ r ∧ r ≤ k ∧ i = k * q + r := by
  refine ⟨(i - 1) / k, (i - 1) % k + 1, by omega, ?_, ?_⟩
  · have := Nat.mod_lt (i - 1) hk
    omega
  · have := Nat.div_add_mod (i - 1) k
    omega

private lemma fk_block {k : ℕ} (hk : 1 ≤ k) (q r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    fk k (k * q + r) = k * f1 (q + 1) - (f1 (q + 2) - f1 (q + 1)) * (k - r) := by
  obtain ⟨hq, hr⟩ := qr_spec hk q r hr1 hrk
  simp only [fk, hq, hr]

private lemma fk_lag_eval {k q r s : ℕ} (hk : 1 ≤ k) (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (hs : s ≤ q) (hf_le : f1 (q + 1 - s) ≤ q) :
    fk k (k * q + r - s * k) < k * q + r ∧
      fk k (k * q + r - fk k (k * q + r - s * k)) =
        k * f1 (q + 1 - f1 (q + 1 - s)) -
          (f1 (q + 2 - f1 (q + 2 - s)) - f1 (q + 1 - f1 (q + 1 - s))) * (k - r) := by
  have hsub : k * q + r - s * k = k * (q - s) + r := by
    have : k * (q - s) + s * k = k * q := by
      rw [mul_comm s k, ← Nat.mul_add, Nat.sub_add_cancel hs]
    omega
  rw [hsub]
  have he1 : q - s + 1 = q + 1 - s := by omega
  have he2 : q - s + 2 = q + 2 - s := by omega
  rw [fk_block hk (q - s) r hr1 hrk, he1, he2]
  have hf_pos : 1 ≤ f1 (q + 1 - s) := f1_pos
  have hk_f : k ≤ k * f1 (q + 1 - s) := by simpa using Nat.mul_le_mul_left k hf_pos
  have hk_q : k * f1 (q + 1 - s) ≤ k * q := Nat.mul_le_mul_left k hf_le
  have hst := f1_step1 (q + 1 - s)
  have hst_eq : q + 1 - s + 1 = q + 2 - s := by omega
  rw [hst_eq] at hst
  set u := q + 1 - f1 (q + 1 - s)
  rcases (by omega : f1 (q + 2 - s) = f1 (q + 1 - s) ∨
      f1 (q + 2 - s) = f1 (q + 1 - s) + 1) with hd0 | hd1
  · -- d = 0
    have ha : k * f1 (q + 1 - s) - (f1 (q + 2 - s) - f1 (q + 1 - s)) * (k - r) =
        k * f1 (q + 1 - s) := by
      rw [hd0, Nat.sub_self, zero_mul, Nat.sub_zero]
    rw [ha]
    refine ⟨by omega, ?_⟩
    have hidx : k * q + r - k * f1 (q + 1 - s) = k * (u - 1) + r := by
      have : k * (u - 1) + k * f1 (q + 1 - s) = k * q := by
        rw [← Nat.mul_add]
        congr 1
        omega
      omega
    have hu1 : u - 1 + 1 = u := by omega
    have hu2 : u - 1 + 2 = u + 1 := by omega
    have hu3 : q + 2 - f1 (q + 2 - s) = u + 1 := by omega
    rw [hidx, fk_block hk (u - 1) r hr1 hrk, hu1, hu2, hu3]
  · -- d = 1
    have h1 : f1 (q + 2 - s) - f1 (q + 1 - s) = 1 := by omega
    rw [h1, one_mul]
    refine ⟨by omega, ?_⟩
    have hidx : k * q + r - (k * f1 (q + 1 - s) - (k - r)) = k * (u - 1) + k := by
      have : k * (u - 1) + k + k * f1 (q + 1 - s) = k * q + k := by
        have : k * (u - 1) + k * f1 (q + 1 - s) = k * q := by
          rw [← Nat.mul_add]
          congr 1
          omega
        omega
      omega
    have hu1 : u - 1 + 1 = u := by omega
    have hu3 : q + 2 - f1 (q + 2 - s) = u := by omega
    rw [hidx, fk_block hk (u - 1) k hk le_rfl, hu1, hu3, Nat.sub_self, mul_zero,
      Nat.sub_self, zero_mul, Nat.sub_zero]

end MetaFibFourK

theorem OMA.solution : OMA.R_oeis_a240821_R2.H2 := by
  intro k hk
  refine ⟨MetaFibFourK.fk k, ?_, ?_⟩
  · intro i hi1 hi4
    obtain ⟨q, r, hr1, hrk, rfl⟩ := MetaFibFourK.qr_decomp hk hi1
    have hq3 : q ≤ 3 := by
      by_contra hgt
      have : 4 * k ≤ k * q := by
        rw [mul_comm 4 k]
        exact Nat.mul_le_mul_left k (by omega : 4 ≤ q)
      omega
    rw [MetaFibFourK.fk_block hk q r hr1 hrk]
    have hq1 : MetaFibFourK.f1 (q + 1) = q + 1 := MetaFibFourK.f1_seed (q + 1) (by omega) (by omega)
    have hq2 : MetaFibFourK.f1 (q + 2) = q + 2 := by
      rcases (by omega : q ≤ 2 ∨ q = 3) with hle2 | rfl
      · exact MetaFibFourK.f1_seed (q + 2) (by omega) (by omega)
      · exact MetaFibFourK.f1_five
    have hk_mul : k * (q + 1) = k * q + k := Nat.mul_succ k q
    have hq21 : q + 2 - (q + 1) = 1 := by omega
    rw [hq1, hq2, hq21, one_mul]
    omega
  · intro i hi4
    obtain ⟨q, r, hr1, hrk, rfl⟩ := MetaFibFourK.qr_decomp hk (by omega : 1 ≤ i)
    have hq4 : 4 ≤ q := by
      by_contra hlt
      have : k * q ≤ 3 * k := by
        rw [mul_comm 3 k]
        exact Nat.mul_le_mul_left k (by omega : q ≤ 3)
      omega
    set m := q + 1
    have hm4 : 4 < m := by omega
    obtain ⟨hlt1, hlt4⟩ := MetaFibFourK.f1_lt_self hm4
    have hl1 := MetaFibFourK.fk_lag_eval (q := q) (s := 1) hk hr1 hrk
      (by omega) (by dsimp only [m] at hlt1; omega)
    have hl4 := MetaFibFourK.fk_lag_eval (q := q) (s := 4) hk hr1 hrk
      (by omega) (by dsimp only [m] at hlt4; omega)
    have h1k : 1 * k = k := one_mul k
    rw [h1k] at hl1
    refine ⟨hl1.1, hl4.1, ?_⟩
    rw [hl1.2, hl4.2, MetaFibFourK.fk_block hk q r hr1 hrk]
    have hrec_m := MetaFibFourK.f1_rec hm4
    have hrec_m1 := MetaFibFourK.f1_rec (m := m + 1) (by omega)
    have e1 : q + 1 - 1 = m - 1 := by omega
    have e2 : q + 2 - 1 = m := by omega
    have e3 : q + 1 - 4 = m - 4 := by omega
    have e4 : q + 2 - 4 = m - 3 := by omega
    have e5 : m + 1 - 1 = m := by omega
    have e6 : m + 1 - 4 = m - 3 := by omega
    rw [e5, e6] at hrec_m1
    set a0 := MetaFibFourK.f1 (m - MetaFibFourK.f1 (m - 1))
    set a1 := MetaFibFourK.f1 (m + 1 - MetaFibFourK.f1 m)
    set b0 := MetaFibFourK.f1 (m - MetaFibFourK.f1 (m - 4))
    set b1 := MetaFibFourK.f1 (m + 1 - MetaFibFourK.f1 (m - 3))
    have ha_pos : k ≤ k * a0 := by simpa using Nat.mul_le_mul_left k (MetaFibFourK.f1_pos)
    have hb_pos : k ≤ k * b0 := by simpa using Nat.mul_le_mul_left k (MetaFibFourK.f1_pos)
    have ha_step : a0 ≤ a1 ∧ a1 ≤ a0 + 1 := by
      have hs := MetaFibFourK.f1_step1 (m - 1)
      have hs_eq : m - 1 + 1 = m := by omega
      rw [hs_eq] at hs
      rcases (by omega : MetaFibFourK.f1 m = MetaFibFourK.f1 (m - 1) + 1 ∨
          MetaFibFourK.f1 m = MetaFibFourK.f1 (m - 1)) with h | h
      · have hi_eq : m + 1 - MetaFibFourK.f1 m = m - MetaFibFourK.f1 (m - 1) := by omega
        dsimp only [a0, a1]; rw [hi_eq]; exact ⟨le_rfl, by omega⟩
      · have hi_eq : m + 1 - MetaFibFourK.f1 m = m - MetaFibFourK.f1 (m - 1) + 1 := by omega
        dsimp only [a0, a1]; rw [hi_eq]; exact MetaFibFourK.f1_step1 _
    have hb_step : b0 ≤ b1 ∧ b1 ≤ b0 + 1 := by
      have hs := MetaFibFourK.f1_step1 (m - 4)
      have hs_eq : m - 4 + 1 = m - 3 := by omega
      rw [hs_eq] at hs
      rcases (by omega : MetaFibFourK.f1 (m - 3) = MetaFibFourK.f1 (m - 4) + 1 ∨
          MetaFibFourK.f1 (m - 3) = MetaFibFourK.f1 (m - 4)) with h | h
      · have hi_eq : m + 1 - MetaFibFourK.f1 (m - 3) = m - MetaFibFourK.f1 (m - 4) := by omega
        dsimp only [b0, b1]; rw [hi_eq]; exact ⟨le_rfl, by omega⟩
      · have hi_eq : m + 1 - MetaFibFourK.f1 (m - 3) = m - MetaFibFourK.f1 (m - 4) + 1 := by omega
        dsimp only [b0, b1]; rw [hi_eq]; exact MetaFibFourK.f1_step1 _
    have hk_sum : k * MetaFibFourK.f1 m = k * a0 + k * b0 := by
      rw [hrec_m, Nat.mul_add]
    have hd_sum : MetaFibFourK.f1 (q + 2) - MetaFibFourK.f1 (q + 1) = (a1 - a0) + (b1 - b0) := by
      have q2 : q + 2 = m + 1 := by omega
      have q1 : q + 1 = m := rfl
      rw [q2, q1, hrec_m1, hrec_m]
      omega
    have he_a1 : MetaFibFourK.f1 (q + 2 - MetaFibFourK.f1 (q + 2 - 1)) = a1 := by rw [e2]
    have he_b1 : MetaFibFourK.f1 (q + 2 - MetaFibFourK.f1 (q + 2 - 4)) = b1 := by rw [e4]
    have hq1_m : MetaFibFourK.f1 (q + 1) = MetaFibFourK.f1 m := rfl
    rw [he_a1, he_b1, hd_sum, hq1_m, Nat.add_mul, hk_sum]
    rcases (by omega : a1 - a0 = 0 ∨ a1 - a0 = 1) with da | da <;>
      rcases (by omega : b1 - b0 = 0 ∨ b1 - b0 = 1) with db | db <;>
      rw [da, db] <;> simp only [zero_mul, one_mul] <;> omega
