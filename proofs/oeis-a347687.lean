import OMAStatements.S_oeis_a347687
import Mathlib

-- Problem: A347687, Sloane's conjecture that every block difference of row n of A347684 is 2n T(n,i).
-- Upstream: formal-conjectures statements/oeis-a347687.lean:0 (declaration OMA.S_oeis_a347687.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Fix `n ≥ 2` and `1 ≤ i ≤ n`, and let `y = j n + i`, so `gcd(n, y) = gcd(n, i)`. If this is not
1, every value is 0. Otherwise `i < n`; let `s = i^(-1) mod n`, which is also `y^(-1) mod n`, and
`r = n^(-1) mod y`. For `y ≥ 2`, `n r + y s ≡ 1` modulo `n` and modulo `y`, and `1 < n r + y s <
2 n y`, so `n r + y s = 1 + n y`. Comparing `2r` with `y` through this identity gives
`f(n,y) = 2 y s - 1` when `2 s ≤ n` and `f(n,y) = 1 + 2 y (n - s)` when `2 s > n` (also for `y = 1`).
So `f(n, y)` is affine in `y` along `y ≡ i (mod n)`, with slope `2 s` or `2 (n - s)`, and the block
differences are all `2 n D` with `D = T(n,i)`. Row `n = 1` is `0, 1, 1, ...`. -/

namespace A347687Aux

open OMA.S_oeis_a347687

theorem invMod_eq (u v r : ℕ) (hr : r < v) (hp : u * r % v = 1 % v)
    (huniq : ∀ r' < v, u * r' % v = 1 % v → r' = r) : invMod u v = r := by
  unfold invMod
  have hs : ((List.range v).find? (fun r => u * r % v == 1 % v)).isSome := by
    rw [List.find?_isSome]
    exact ⟨r, List.mem_range.mpr hr, by simpa using hp⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
  have h1 := List.find?_some hx
  have h2 := List.mem_of_find?_eq_some hx
  rw [hx, Option.getD_some]
  exact huniq x (List.mem_range.mp h2) (by simpa using h1)

theorem uniq {u v r r' : ℕ} (hc : Nat.Coprime u v) (hr : r < v) (hr' : r' < v)
    (h : u * r % v = u * r' % v) : r = r' := by
  have h2 : r ≡ r' [MOD v] := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hc) h
  unfold Nat.ModEq at h2
  rwa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at h2

theorem invMod_spec {u v : ℕ} (hc : Nat.Coprime u v) (hv : 1 < v) :
    invMod u v < v ∧ u * invMod u v % v = 1 := by
  obtain ⟨m, hmv, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hv
  have h1v : 1 % v = 1 := Nat.mod_eq_of_lt hv
  have e : invMod u v = m := invMod_eq u v m hmv (by rw [hm, h1v])
    (fun r' hr' h => uniq hc hr' hmv (by rw [h, hm, h1v]))
  rw [e]
  exact ⟨hmv, hm⟩

theorem invMod_shift (i j n : ℕ) : invMod (j * n + i) n = invMod i n := by
  have h : (fun r => (j * n + i) * r % n == 1 % n) = (fun r => i * r % n == 1 % n) := by
    funext r
    rw [show (j * n + i) * r = i * r + n * (j * r) by ring, Nat.add_mul_mod_self_left]
  unfold invMod
  rw [h]

theorem f_formula (n i j : ℕ) (hn : 2 ≤ n) (hi : 1 ≤ i) (hin : i < n) (hc : Nat.Coprime n i) :
    (f n (j * n + i) : ℤ) = if n < 2 * invMod i n then
      1 + 2 * ((j * n + i : ℕ) : ℤ) * ((n : ℤ) - (invMod i n : ℕ))
      else 2 * ((j * n + i : ℕ) : ℤ) * (invMod i n : ℕ) - 1 := by
  obtain ⟨hs_lt, hs_eq⟩ := invMod_spec (Nat.Coprime.symm hc) (by omega : 1 < n)
  have hys : invMod (j * n + i) n = invMod i n := invMod_shift i j n
  have hgcd : Nat.gcd n (j * n + i) = 1 := by
    rw [add_comm, Nat.gcd_add_mul_right_right]
    exact hc
  have hysn : (j * n + i) * invMod i n % n = 1 := by
    rw [show (j * n + i) * invMod i n = i * invMod i n + n * (j * invMod i n) by ring,
      Nat.add_mul_mod_self_left]
    exact hs_eq
  generalize hs : invMod i n = s at hs_lt hs_eq hys hysn ⊢
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h, mul_zero, Nat.zero_mod] at hs_eq
      exact absurd hs_eq (by norm_num)
    · exact h
  generalize hy : j * n + i = y at hys hgcd hysn ⊢
  have hy1 : 1 ≤ y := by omega
  unfold f redInv
  rw [if_pos hgcd, hys]
  rcases Nat.lt_or_ge 1 y with hy2 | hy2
  · obtain ⟨hr_lt, hr_eq⟩ := invMod_spec (hgcd : Nat.Coprime n y) hy2
    generalize hr : invMod n y = r at hr_lt hr_eq ⊢
    have key : n * r + y * s = 1 + n * y := by
      have h1 : (n * r + y * s) % n = 1 % n := by
        rw [show n * r + y * s = y * s + n * r by ring, Nat.add_mul_mod_self_left, hysn,
          Nat.mod_eq_of_lt (by omega : 1 < n)]
      have h2 : (n * r + y * s) % y = 1 % y := by
        rw [Nat.add_mul_mod_self_left, hr_eq, Nat.mod_eq_of_lt hy2]
      have h3 : n * r + y * s ≡ 1 [MOD n * y] :=
        (Nat.modEq_and_modEq_iff_modEq_mul (hgcd : Nat.Coprime n y)).mp ⟨h1, h2⟩
      have hP : 1 < n * y := by nlinarith
      unfold Nat.ModEq at h3
      rw [Nat.mod_eq_of_lt hP] at h3
      have h4 := Nat.div_add_mod (n * r + y * s) (n * y)
      rw [h3] at h4
      have hb1 : n * r < n * y := Nat.mul_lt_mul_of_pos_left hr_lt (by omega)
      have hb2 : y * s < y * n := Nat.mul_lt_mul_of_pos_left hs_lt (by omega)
      have hb3 : y ≤ y * s := Nat.le_mul_of_pos_right y hs1
      have hyn : y * n = n * y := by ring
      have hq1 : (n * r + y * s) / (n * y) < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        linarith
      generalize (n * r + y * s) / (n * y) = q at hq1 h4
      have hq0 : q ≠ 0 := by
        intro h0
        rw [h0, mul_zero, zero_add] at h4
        omega
      have h5 : q = 1 := by omega
      rw [h5, mul_one] at h4
      omega
    have keyZ : (n : ℤ) * r + y * s = 1 + n * y := by exact_mod_cast key
    split_ifs with hA hB hB
    · exfalso
      have e1 : n * y < n * (2 * r) := Nat.mul_lt_mul_of_pos_left hA (by omega)
      have e2 : y * (n + 1) ≤ y * (2 * s) := Nat.mul_le_mul_left y hB
      have e1' : (n : ℤ) * y < n * (2 * r) := by exact_mod_cast e1
      have e2' : (y : ℤ) * (n + 1) ≤ y * (2 * s) := by exact_mod_cast e2
      have hy2' : (2 : ℤ) ≤ y := by exact_mod_cast hy2
      nlinarith
    · have hry : r ≤ y := le_of_lt hr_lt
      push_cast [hry]
      linarith
    · have hsn : s ≤ n := le_of_lt hs_lt
      push_cast [hsn]
      linarith
    · exfalso
      have hA' : 2 * r ≤ y := by omega
      have hB' : 2 * s ≤ n := by omega
      have e1 : n * (2 * r) ≤ n * y := Nat.mul_le_mul_left n hA'
      have e2 : y * (2 * s) ≤ y * n := Nat.mul_le_mul_left y hB'
      have e1' : (n : ℤ) * (2 * r) ≤ n * y := by exact_mod_cast e1
      have e2' : (y : ℤ) * (2 * s) ≤ y * n := by exact_mod_cast e2
      nlinarith
  · have hy' : y = 1 := by omega
    subst hy'
    have hs' : s = 1 := by
      rw [one_mul, Nat.mod_eq_of_lt hs_lt] at hysn
      exact hysn
    subst hs'
    have hr0 : invMod n 1 = 0 :=
      invMod_eq n 1 0 (by norm_num) (by simp) (fun r' hr' _ => by omega)
    rw [hr0, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    push_cast
    ring

theorem f_zero (n i j : ℕ) (hc : ¬ Nat.Coprime n i) : f n (j * n + i) = 0 := by
  unfold f
  rw [if_neg]
  rw [add_comm, Nat.gcd_add_mul_right_right]
  exact hc

theorem f1 (y : ℕ) (hy : 2 ≤ y) : f 1 y = 1 := by
  have h1 : invMod 1 y = 1 := invMod_eq 1 y 1 (by omega) (by simp)
    (fun r' hr' h => by
      rw [one_mul, Nat.mod_eq_of_lt hr', Nat.mod_eq_of_lt (by omega : 1 < y)] at h
      exact h)
  have h0 : invMod y 1 = 0 := invMod_eq y 1 0 (by norm_num) (by simp) (fun r' hr' _ => by omega)
  unfold f redInv
  rw [if_pos (Nat.gcd_one_left y), h1, h0, if_neg (by omega), if_neg (by omega)]
  simp

theorem f11 : f 1 1 = 0 := by
  have h0 : invMod 1 1 = 0 := invMod_eq 1 1 0 (by norm_num) (by simp) (fun r' hr' _ => by omega)
  unfold f redInv
  rw [if_pos (Nat.gcd_one_left 1), h0, if_neg (by omega)]

theorem solve : ∀ n j i : ℕ, 1 ≤ n → 1 ≤ i → i ≤ n →
    ((A347684 n ((j + 1) * n + i) : ℤ) - A347684 n (j * n + i)) / (2 * n) = T n i ∧
    (2 ≤ n → (A347684 n ((j + 1) * n + i) : ℤ) - A347684 n (j * n + i) = 2 * n * T n i) := by
  intro n j i hn hi hin
  simp only [T, A347684]
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · have hn' : n = 1 := by omega
    subst hn'
    have hi' : i = 1 := by omega
    subst hi'
    refine ⟨?_, fun h => by omega⟩
    rw [f1 2 (by norm_num), f11, f1 ((j + 1) * 1 + 1) (by omega)]
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      norm_num [f11]
    · rw [f1 (j * 1 + 1) (by omega)]
      norm_num
  · have hD : ∃ D : ℤ, ∀ j : ℕ,
        (f n ((j + 1) * n + i) : ℤ) - f n (j * n + i) = 2 * n * D := by
      by_cases hc : Nat.Coprime n i
      · have hin' : i < n := by
          rcases Nat.lt_or_ge i n with h | h
          · exact h
          · exfalso
            have : i = n := by omega
            subst this
            rw [Nat.Coprime, Nat.gcd_self] at hc
            omega
        refine ⟨if n < 2 * invMod i n then (n : ℤ) - (invMod i n : ℕ) else (invMod i n : ℕ),
          fun j => ?_⟩
        rw [f_formula n i (j + 1) hn2 hi hin' hc, f_formula n i j hn2 hi hin' hc]
        split_ifs
        · push_cast
          ring
        · push_cast
          ring
      · exact ⟨0, fun j => by rw [f_zero n i (j + 1) hc, f_zero n i j hc]; simp⟩
    obtain ⟨D, hD⟩ := hD
    have e0 : (f n (n + i) : ℤ) - f n i = 2 * n * D := by
      have := hD 0
      simpa using this
    have h2n : (2 * (n : ℤ)) ≠ 0 := by positivity
    rw [e0, Int.mul_ediv_cancel_left D h2n, hD j, Int.mul_ediv_cancel_left D h2n]
    exact ⟨rfl, fun _ => rfl⟩

end A347687Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a347687.main := A347687Aux.solve
