import OMAStatements.S_oeis_a350021

-- Credit: @alex036

/-!
# Removing powers of 16 from Sun's restricted four-square conjecture

Scaling the fourth-power coordinate by 2 and the three square coordinates by 4
gives every representation of 16n exactly once. The inverse follows from the
quadratic residues modulo 16. The remaining cases use the sum and difference
of the two constrained coordinates. When 4 divides n their difference is even,
so both their midpoint and half-difference are integers.

Zhi-Wei Sun records the sum-and-difference identity and the necessary size bound
in the original sequence entry, https://oeis.org/A350021.
-/

namespace OMA.R_oeis_a350021_R2

private theorem residues (u : ℕ) :
    u ^ 4 % 16 = u % 2 ∧
    ((u ^ 2 % 16 = 0 ∧ u % 4 = 0) ∨ u ^ 2 % 16 = 1 ∨
      u ^ 2 % 16 = 4 ∨ u ^ 2 % 16 = 9) := by
  have table : ∀ j : Fin 16,
      j.val ^ 4 % 16 = j.val % 2 ∧
      ((j.val ^ 2 % 16 = 0 ∧ j.val % 4 = 0) ∨ j.val ^ 2 % 16 = 1 ∨
        j.val ^ 2 % 16 = 4 ∨ j.val ^ 2 % 16 = 9) := by decide
  have h := table ⟨u % 16, Nat.mod_lt _ (by decide)⟩
  have h4 := (Nat.mod_modEq u 16).pow 4
  have h2 := (Nat.mod_modEq u 16).pow 2
  change (u % 16) ^ 4 % 16 = u ^ 4 % 16 at h4
  change (u % 16) ^ 2 % 16 = u ^ 2 % 16 at h2
  simpa only [h4, h2, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16),
    Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 16)] using h

theorem scale {n w x y z k : ℕ} (h : x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n) :
    4 * x = 4 * y + 2 ^ (k + 2) ∧
      (2 * w) ^ 4 + (4 * x) ^ 2 + (4 * y) ^ 2 + (4 * z) ^ 2 = 16 * n := by
  obtain ⟨hx, hn⟩ := h
  constructor
  · rw [hx, pow_add]
    ring
  · rw [← hn]
    ring

/-- Every representation at 16n is the scale of the tuple obtained by division. -/
theorem unscale {n w x y z k : ℕ} (h : x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 16 * n) :
    w = 2 * (w / 2) ∧ x = 4 * (x / 4) ∧ y = 4 * (y / 4) ∧
    z = 4 * (z / 4) ∧ 2 ≤ k ∧
    x / 4 = y / 4 + 2 ^ (k - 2) ∧
    (w / 2) ^ 4 + (x / 4) ^ 2 + (y / 4) ^ 2 + (z / 4) ^ 2 = n := by
  obtain ⟨hx, hn⟩ := h
  have hm := (((Nat.mod_modEq (w ^ 4) 16).add
    (Nat.mod_modEq (x ^ 2) 16)).add (Nat.mod_modEq (y ^ 2) 16)).add
      (Nat.mod_modEq (z ^ 2) 16)
  change (w ^ 4 % 16 + x ^ 2 % 16 + y ^ 2 % 16 + z ^ 2 % 16) % 16 =
    (w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2) % 16 at hm
  rw [hn, Nat.mul_mod_right] at hm
  have hw := (residues w).1
  have rx := (residues x).2
  have ry := (residues y).2
  have rz := (residues z).2
  have hd : w = 2 * (w / 2) ∧ x = 4 * (x / 4) ∧ y = 4 * (y / 4) ∧ z = 4 * (z / 4) := by
    omega
  obtain ⟨dw, dx, dy, dz⟩ := hd
  have hk : 2 ≤ k := by
    by_contra! hlt
    interval_cases k <;> norm_num at hx <;> omega
  refine ⟨dw, dx, dy, dz, hk, ?_, ?_⟩
  · have hk' : k - 2 + 2 = k := by omega
    have hp : 2 ^ k = 2 ^ (k - 2) * 4 := by
      calc
        _ = 2 ^ ((k - 2) + 2) := by rw [hk']
        _ = _ := by rw [pow_add]; norm_num
    omega
  · conv at hn => lhs; rw [dw, dx, dy, dz]
    nlinarith only [hn]

private theorem rep_midpoint {n w z t j : ℕ} (hb : 2 ^ j ≤ t)
    (hn : n = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2)) :
    t + 2 ^ j = (t - 2 ^ j) + 2 ^ (j + 1) ∧
      w ^ 4 + (t + 2 ^ j) ^ 2 + (t - 2 ^ j) ^ 2 + z ^ 2 = n := by
  have ht : t - 2 ^ j + 2 ^ j = t := Nat.sub_add_cancel hb
  constructor
  · rw [pow_succ]; omega
  · rw [hn]
    nlinarith only [sq_nonneg (t - 2 ^ j), congrArg (fun a : ℕ => a ^ 2) ht,
      congrArg (fun a : ℕ => a * 2 ^ j) ht]

private theorem rep_norm {n w z s k : ℕ} (hb : 2 ^ k ≤ s)
    (hn : 2 * n = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2) :
    (s + 2 ^ k) / 2 = (s - 2 ^ k) / 2 + 2 ^ k ∧
      w ^ 4 + ((s + 2 ^ k) / 2) ^ 2 + ((s - 2 ^ k) / 2) ^ 2 + z ^ 2 = n := by
  let d := 2 ^ k
  change d ≤ s at hb
  change 2 * n = 2 * w ^ 4 + s ^ 2 + d ^ 2 + 2 * z ^ 2 at hn
  have parity (a : ℕ) : a ^ 2 % 2 = a % 2 := by
    have hh := (Nat.mod_modEq a 2).pow 2
    change (a % 2) ^ 2 % 2 = a ^ 2 % 2 at hh
    have hl : a % 2 < 2 := Nat.mod_lt _ (by decide)
    rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with h | h <;> rw [h] at hh ⊢ <;> norm_num at hh ⊢ <;> omega
  have hpar : s % 2 = d % 2 := by
    have hs := parity s
    have hd := parity d
    omega
  have ha : 2 * ((s + d) / 2) = s + d := by omega
  have hb' : 2 * ((s - d) / 2) + d = s := by omega
  change (s + d) / 2 = (s - d) / 2 + d ∧
    w ^ 4 + ((s + d) / 2) ^ 2 + ((s - d) / 2) ^ 2 + z ^ 2 = n
  constructor
  · change (s + d) / 2 = (s - d) / 2 + d
    omega
  · have hplus := congrArg (fun a : ℕ => a ^ 2) ha
    have hminus := congrArg (fun a : ℕ => a ^ 2) hb'
    have hprod := congrArg (fun a : ℕ => a * d) hb'
    nlinarith only [hn, hplus, hminus, hprod]

/-- Sun's sum-and-difference identity sends an actual representation to the norm problem. -/
theorem norm_of_rep {n w x y z k : ℕ} (h : x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n) :
    2 ^ k ≤ x + y ∧ 2 * n = 2 * w ^ 4 + (x + y) ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 := by
  obtain ⟨hx, hn⟩ := h
  constructor
  · omega
  · rw [← hn, hx]
    ring

private theorem gap_one {w y z : ℕ} :
    ¬ 4 ∣ w ^ 4 + (y + 1) ^ 2 + y ^ 2 + z ^ 2 := by
  have table : ∀ a b c : Fin 4,
      ((a : ℕ) ^ 4 + ((b : ℕ) + 1) ^ 2 + (b : ℕ) ^ 2 + (c : ℕ) ^ 2) % 4 ≠ 0 := by decide
  have bound (i : ℕ) : i % 4 < 4 := Nat.mod_lt _ (by decide)
  have ht := table ⟨_, bound w⟩ ⟨_, bound y⟩ ⟨_, bound z⟩
  have rw4 := (Nat.mod_modEq w 4).pow 4
  have ry2 := (Nat.mod_modEq y 4).pow 2
  have rs2 := ((Nat.mod_modEq y 4).add (Nat.ModEq.refl 1)).pow 2
  have rz2 := (Nat.mod_modEq z 4).pow 2
  have hh := ((rw4.add rs2).add ry2).add rz2
  intro hd
  exact ht (hh.trans (Nat.modEq_zero_iff_dvd.mpr hd))

/-- A multiple of four rules out unit gap, so the half-gap and midpoint are integers. -/
theorem midpoint_of_rep {n w x y z k : ℕ} (h4 : 4 ∣ n) (h : x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n) :
    ∃ t j : ℕ, k = j + 1 ∧ 2 ^ j ≤ t ∧
      n = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) := by
  obtain ⟨hx, hn⟩ := h
  cases k with
  | zero =>
    simp only [pow_zero] at hx
    rw [← hn, hx] at h4
    exact (gap_one h4).elim
  | succ j =>
    refine ⟨y + 2 ^ j, j, rfl, by omega, ?_⟩
    rw [← hn, hx, pow_succ]
    ring

/-- For integers not divisible by four, seek a norm s² + 2z² with s at least the prescribed gap. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ 4 ∣ n → ∃ w z s k : ℕ, 2 ^ k ≤ s ∧
    2 * n = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2

/-- For primitive multiples of 4, the midpoint and half-gap are integral. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 4 ∣ n → ¬ 16 ∣ n → ∃ w z t j : ℕ, 2 ^ j ≤ t ∧
    n = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350021.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h16 : 16 ∣ n
    · obtain ⟨m, rfl⟩ := h16
      obtain ⟨w, x, y, z, k, hr⟩ := ih m (by omega) (by omega)
      exact ⟨_, _, _, _, _, scale (n := m) (w := w) (x := x) (y := y) (z := z) (k := k) hr⟩
    · by_cases h4 : 4 ∣ n
      · obtain ⟨w, z, t, j, hb, he⟩ := h2 n hn h4 h16
        exact ⟨_, _, _, _, _, rep_midpoint hb he⟩
      · obtain ⟨w, z, s, k, hb, he⟩ := h1 n hn h4
        exact ⟨_, _, _, _, _, rep_norm hb he⟩

end OMA.R_oeis_a350021_R2
