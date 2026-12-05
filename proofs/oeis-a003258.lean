import OMAStatements.S_oeis_a003258

-- Proof of OEIS A003258 conjecture: A003258(n) = A078489(n) + n - 1.
-- Credit: @CydeWeys

section

open OMA.S_oeis_a003258

private noncomputable def s5 : ℝ := Real.sqrt 5
private noncomputable def phi : ℝ := (1 + s5) / 2
private noncomputable def alpha : ℝ := (5 + s5) / 2
private noncomputable def beta : ℝ := (5 - s5) / 2

private lemma s5_sq : s5 ^ 2 = 5 := by
  dsimp [s5]
  norm_num

private lemma s5_pos : 0 < s5 := by
  dsimp [s5]
  positivity

private lemma s5_bounds : 2 < s5 ∧ s5 < 3 := by
  have hsq := s5_sq
  have hp := s5_pos
  constructor <;> nlinarith

private lemma beta_gt_one : 1 < beta := by
  have ⟨_, h3⟩ := s5_bounds
  dsimp [beta]
  linarith

private lemma phi_gt_three_halves : (3 : ℝ) / 2 < phi := by
  have ⟨h2, _⟩ := s5_bounds
  dsimp [phi]
  linarith

private lemma phi_pos : 0 < phi := by
  linarith [phi_gt_three_halves]

private lemma A249115_strictMono : StrictMono A249115 := by
  intro a b hab
  dsimp [A249115]
  change ⌊(a : ℝ) * beta⌋₊ < ⌊(b : ℝ) * beta⌋₊
  have h1 : (a : ℝ) * beta + 1 ≤ (b : ℝ) * beta := by
    have hab' : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
    nlinarith [beta_gt_one]
  have hnonneg : 0 ≤ (a : ℝ) * beta := by positivity [beta_gt_one.le]
  calc
    ⌊(a : ℝ) * beta⌋₊ < ⌊(a : ℝ) * beta⌋₊ + 1 := Nat.lt_succ_self _
    _ = ⌊(a : ℝ) * beta + 1⌋₊ := (Nat.floor_add_one hnonneg).symm
    _ ≤ ⌊(b : ℝ) * beta⌋₊ := Nat.floor_mono h1

private lemma A003231_eq (n : ℕ) :
    A003231 n = 2 * n + ⌊(n : ℝ) * phi⌋₊ := by
  dsimp [A003231]
  have h : (n : ℝ) * ((5 + Real.sqrt 5) / 2) = (n : ℝ) * phi + ((2 * n : ℕ) : ℝ) := by
    dsimp [phi, s5]
    push_cast
    ring
  rw [h, Nat.floor_add_natCast (by positivity [phi_pos.le]), add_comm]

private lemma theta_ne_beta_div_five (n F : ℕ) :
    (n : ℝ) * phi - (F : ℝ) ≠ beta / 5 := by
  intro h
  have h1 : (5 * (n : ℝ) + 1) * s5 = 10 * (F : ℝ) + 5 - 5 * (n : ℝ) := by
    dsimp [phi, beta] at h
    linarith
  have hsq : 5 * (5 * (n : ℝ) + 1) ^ 2 = (10 * (F : ℝ) + 5 - 5 * (n : ℝ)) ^ 2 := by
    calc
      5 * (5 * (n : ℝ) + 1) ^ 2 = ((5 * (n : ℝ) + 1) * s5) ^ 2 := by
        linear_combination (5 * (n : ℝ) + 1) ^ 2 * (-s5_sq)
      _ = (10 * (F : ℝ) + 5 - 5 * (n : ℝ)) ^ 2 := by rw [h1]
  have hz : (5 * (n : ℤ) + 1) ^ 2 = 5 * (2 * (F : ℤ) + 1 - (n : ℤ)) ^ 2 := by
    have hreal : ((5 * (n : ℤ) + 1 : ℤ) : ℝ) ^ 2 =
        (5 : ℝ) * ((2 * (F : ℤ) + 1 - (n : ℤ) : ℤ) : ℝ) ^ 2 := by
      push_cast
      linarith [hsq]
    exact_mod_cast hreal
  have hmod : (5 * (n : ℤ) + 1) ^ 2 % 5 = (5 * (2 * (F : ℤ) + 1 - (n : ℤ)) ^ 2) % 5 :=
    congrArg (· % 5) hz
  have hl : (5 * (n : ℤ) + 1) ^ 2 % 5 = 1 := by
    have : (5 * (n : ℤ) + 1) ^ 2 = 5 * (5 * (n : ℤ) ^ 2 + 2 * (n : ℤ)) + 1 := by ring
    omega
  have hr : (5 * (2 * (F : ℤ) + 1 - (n : ℤ)) ^ 2) % 5 = 0 := by omega
  omega

private lemma A249115_eq_A005206 (n : ℕ) (hn : 0 < n) :
    let F := ⌊(n : ℝ) * phi⌋₊
    let m := if (n : ℝ) * phi - (F : ℝ) < beta / 5 then F else F + 1
    A249115 m = A005206 (A003231 n) := by
  intro F m
  rw [A003231_eq n]
  set θ : ℝ := (n : ℝ) * phi - (F : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (by positivity [phi_pos.le]))
  have hθ1 : θ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)
  have hn_le_F : n ≤ F := by
    refine Nat.le_floor ?_
    have : (1 : ℝ) ≤ phi := by linarith [phi_gt_three_halves]
    nlinarith [show (n : ℝ) ≥ 1 by exact_mod_cast hn]
  have hle : n ≤ 2 * F := by omega
  have hcast1 : ((2 * F - n : ℕ) : ℝ) = 2 * (F : ℝ) - (n : ℝ) := by
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hcast2 : ((2 * F - n + 1 : ℕ) : ℝ) = 2 * (F : ℝ) - (n : ℝ) + 1 := by
    rw [Nat.cast_add, hcast1]
    push_cast
    ring
  have hF_beta' : (F : ℝ) * beta = 2 * (F : ℝ) - (n : ℝ) + θ * (phi - 1) := by
    have hθ_def : θ = (n : ℝ) * phi - (F : ℝ) := rfl
    rw [hθ_def]
    dsimp [beta, phi]
    ring_nf
    rw [s5_sq]
    ring
  have hF_beta : (F : ℝ) * beta = ((2 * F - n : ℕ) : ℝ) + θ * (phi - 1) := by
    linarith [hF_beta', hcast1]
  have hG_arg : (((2 * n + F : ℕ) : ℝ) + 1) / ((1 + Real.sqrt 5) / 2) =
      2 * (F : ℝ) - (n : ℝ) + (phi - 1) + beta * θ := by
    have hinv : (1 : ℝ) / ((1 + s5) / 2) = phi - 1 := by
      rw [div_eq_iff (by linarith [s5_pos])]
      dsimp [phi]
      ring_nf
      rw [s5_sq]
      ring
    have h_eq : (((2 * n + F : ℕ) : ℝ) + 1) / ((1 + Real.sqrt 5) / 2) =
        (2 * (n : ℝ) + (F : ℝ) + 1) * (phi - 1) := by
      change (↑(2 * n + F) + 1) / ((1 + s5) / 2) = _
      rw [div_eq_mul_one_div, hinv]
      push_cast
      ring
    rw [h_eq]
    have hθ_def : θ = (n : ℝ) * phi - (F : ℝ) := rfl
    rw [hθ_def]
    dsimp [phi, beta]
    ring_nf
    rw [s5_sq]
    ring
  have hβ_sq' : (phi - 1) + beta * (beta / 5) = 1 := by
    dsimp [phi, beta]
    ring_nf
    rw [s5_sq]
    ring
  have hφβ_sum : (phi - 1) + beta = 2 := by
    dsimp [phi, beta]
    ring
  by_cases hlt : θ < beta / 5
  · have hm : m = F := if_pos hlt
    rw [hm]
    have hL : A249115 F = 2 * F - n := by
      dsimp [A249115]
      change ⌊(F : ℝ) * beta⌋₊ = 2 * F - n
      rw [hF_beta, add_comm]
      have h0 : 0 ≤ θ * (phi - 1) := by
        have : 0 ≤ phi - 1 := by linarith [phi_gt_three_halves]
        positivity
      have hlt1 : θ * (phi - 1) < 1 := by
        have h1 : phi - 1 < 1 := by
          have ⟨_, h3⟩ := s5_bounds
          dsimp [phi]
          linarith
        nlinarith
      rw [Nat.floor_add_natCast h0, Nat.floor_eq_zero.mpr hlt1, zero_add]
    have hR : A005206 (2 * n + F) = 2 * F - n := by
      dsimp [A005206]
      rw [hG_arg, ← hcast1]
      have h0 : 0 ≤ (phi - 1) + beta * θ := by
        have hp1 : 0 ≤ phi - 1 := by linarith [phi_gt_three_halves]
        have hb : 0 ≤ beta := by linarith [beta_gt_one]
        positivity
      have hlt1 : (phi - 1) + beta * θ < 1 := by
        have hb : 0 < beta := by linarith [beta_gt_one]
        nlinarith [hβ_sq']
      rw [add_assoc, add_comm ((2 * F - n : ℕ) : ℝ), Nat.floor_add_natCast h0,
        Nat.floor_eq_zero.mpr hlt1, zero_add]
    rw [hL, hR]
  · have hne : θ ≠ beta / 5 := theta_ne_beta_div_five n F
    have hgt : beta / 5 < θ := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
    have hm : m = F + 1 := if_neg hlt
    rw [hm]
    have hL : A249115 (F + 1) = 2 * F - n + 1 := by
      dsimp [A249115]
      change ⌊((F + 1 : ℕ) : ℝ) * beta⌋₊ = 2 * F - n + 1
      have hmul : ((F + 1 : ℕ) : ℝ) * beta =
          (θ * (phi - 1) + beta - 1) + ((2 * F - n + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [hF_beta', hcast2]
      rw [hmul]
      have h0 : 0 ≤ θ * (phi - 1) + beta - 1 := by
        have hp1 : 0 ≤ phi - 1 := by linarith [phi_gt_three_halves]
        nlinarith [beta_gt_one]
      have hlt1 : θ * (phi - 1) + beta - 1 < 1 := by
        have hp1 : 0 < phi - 1 := by linarith [phi_gt_three_halves]
        nlinarith [hφβ_sum]
      rw [Nat.floor_add_natCast h0, Nat.floor_eq_zero.mpr hlt1, zero_add]
    have hR : A005206 (2 * n + F) = 2 * F - n + 1 := by
      dsimp [A005206]
      have hadd : (((2 * n + F : ℕ) : ℝ) + 1) / ((1 + Real.sqrt 5) / 2) =
          ((phi - 1) + beta * θ - 1) + ((2 * F - n + 1 : ℕ) : ℝ) := by
        linarith [hG_arg, hcast2]
      rw [hadd]
      have h0 : 0 ≤ (phi - 1) + beta * θ - 1 := by
        have hb : 0 < beta := by linarith [beta_gt_one]
        nlinarith [hβ_sq']
      have hlt1 : (phi - 1) + beta * θ - 1 < 1 := by
        have hb : 0 < beta := by linarith [beta_gt_one]
        nlinarith [hφβ_sum]
      rw [Nat.floor_add_natCast h0, Nat.floor_eq_zero.mpr hlt1, zero_add]
    rw [hL, hR]

private lemma choose_mul_identity (n j : ℕ) (hj2 : 2 ≤ j) (hjn : j ≤ n) :
    j * (j - 1) * Nat.choose n j = n * (n - j + 1) * Nat.choose (n - 1) (j - 2) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj2
  have hj' : j' ≤ n' := by omega
  have h1 : (n' + 1) * Nat.choose n' (j' + 1) = Nat.choose (n' + 1) (j' + 2) * (j' + 2) :=
    Nat.add_one_mul_choose_eq n' (j' + 1)
  have h2 : Nat.choose n' (j' + 1) * (j' + 1) = Nat.choose n' j' * (n' - j') :=
    Nat.choose_succ_right_eq n' j'
  have hsub1 : j' + 2 - 1 = j' + 1 := by omega
  have hsub2 : n' + 1 - 1 = n' := by omega
  have hsub3 : j' + 2 - 2 = j' := by omega
  have hsub4 : n' + 1 - (j' + 2) + 1 = n' - j' := by omega
  rw [hsub1, hsub2, hsub3, hsub4]
  calc
    (j' + 2) * (j' + 1) * Nat.choose (n' + 1) (j' + 2)
        = (j' + 1) * (Nat.choose (n' + 1) (j' + 2) * (j' + 2)) := by ring
    _ = (j' + 1) * ((n' + 1) * Nat.choose n' (j' + 1)) := by rw [← h1]
    _ = (n' + 1) * (Nat.choose n' (j' + 1) * (j' + 1)) := by ring
    _ = (n' + 1) * (Nat.choose n' j' * (n' - j')) := by rw [h2]
    _ = (n' + 1) * (n' - j') * Nat.choose n' j' := by ring

private lemma mem_threshold_iff (n j : ℕ) (hn : 0 < n) :
    j ∈ threshold n ↔ 2 ≤ j ∧ 5 * n ^ 2 + 2 * n + 1 ≤ (2 * j + n - 1) ^ 2 := by
  change (2 ≤ j ∧ Nat.choose n j ≤ Nat.choose (n - 1) (j - 2)) ↔ _
  refine and_congr_right fun hj2 => ?_
  by_cases hjn : j ≤ n
  · have hpos_c : 0 < Nat.choose (n - 1) (j - 2) := Nat.choose_pos (by omega)
    have hpos_j : 0 < j * (j - 1) := Nat.mul_pos (by omega) (by omega)
    have hid := choose_mul_identity n j hj2 hjn
    have h1 : Nat.choose n j ≤ Nat.choose (n - 1) (j - 2) ↔
        j * (j - 1) * Nat.choose n j ≤ j * (j - 1) * Nat.choose (n - 1) (j - 2) :=
      (Nat.mul_le_mul_left_iff hpos_j).symm
    have h2 : j * (j - 1) * Nat.choose n j ≤ j * (j - 1) * Nat.choose (n - 1) (j - 2) ↔
        n * (n - j + 1) ≤ j * (j - 1) := by
      rw [hid]
      exact Nat.mul_le_mul_right_iff hpos_c
    rw [h1, h2]
    zify [hjn, show 1 ≤ j by omega, show 1 ≤ 2 * j + n by omega]
    constructor <;> intro h <;> nlinarith
  · have hgt : n < j := Nat.lt_of_not_ge hjn
    have hL : Nat.choose n j ≤ Nat.choose (n - 1) (j - 2) := by
      rw [Nat.choose_eq_zero_of_lt hgt]
      exact Nat.zero_le _
    have hR : 5 * n ^ 2 + 2 * n + 1 ≤ (2 * j + n - 1) ^ 2 := by
      have hge : 3 * n + 1 ≤ 2 * j + n - 1 := by omega
      have hsq : (3 * n + 1) ^ 2 ≤ (2 * j + n - 1) ^ 2 := Nat.pow_le_pow_left hge 2
      nlinarith
    exact iff_of_true hL hR

end

open OMA.S_oeis_a003258 in
theorem OMA.solution : type_of% @OMA.S_oeis_a003258.main := by
  intro n hn
  set F : ℕ := ⌊(n : ℝ) * phi⌋₊
  set θ : ℝ := (n : ℝ) * phi - (F : ℝ)
  set m : ℕ := if θ < beta / 5 then F else F + 1
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (by positivity [phi_pos.le]))
  have hθ1 : θ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)
  have hm_ge : n + 1 ≤ m := by
    by_cases hn1 : n = 1
    · subst hn1
      have hF1 : F = 1 := by
        dsimp [F]
        have h1 : ((1 : ℕ) : ℝ) ≤ (1 : ℕ) * phi := by
          push_cast
          linarith [phi_gt_three_halves]
        have h2 : ((1 : ℕ) : ℝ) * phi < ((1 : ℕ) : ℝ) + 1 := by
          have ⟨_, h3⟩ := s5_bounds
          dsimp [phi]
          push_cast
          linarith
        exact (Nat.floor_eq_iff (by positivity [phi_pos.le])).mpr ⟨h1, h2⟩
      have hnot : ¬ (θ < beta / 5) := by
        dsimp [θ]
        rw [hF1]
        have ⟨h2, h3⟩ := s5_bounds
        dsimp [phi, beta]
        push_cast
        linarith
      change 1 + 1 ≤ if θ < beta / 5 then F else F + 1
      rw [if_neg hnot, hF1]
    · have hn2 : 2 ≤ n := by omega
      have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hF_ge : n + 1 ≤ F := by
        refine Nat.le_floor ?_
        push_cast
        nlinarith [phi_gt_three_halves]
      dsimp [m]
      split_ifs <;> omega
  refine ⟨m - n + 1, ?_, ?_⟩
  · have hwindow_lo : (n : ℝ) * phi - beta / 5 < (m : ℝ) := by
      dsimp [m]
      split_ifs with hlt
      · linarith [hθ0]
      · have hle_θ : beta / 5 ≤ θ := le_of_not_gt hlt
        dsimp [θ, beta] at hle_θ ⊢
        have ⟨h2, _⟩ := s5_bounds
        push_cast
        linarith
    have hwindow_hi : (m : ℝ) < (n : ℝ) * phi + alpha / 5 := by
      dsimp [m]
      split_ifs with hlt
      · have hα_gt : 0 < alpha / 5 := by
          dsimp [alpha]
          linarith [s5_pos]
        linarith [hθ0]
      · have hne : θ ≠ beta / 5 := theta_ne_beta_div_five n F
        have hgt : beta / 5 < θ := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
        have hsum : alpha / 5 + beta / 5 = 1 := by
          dsimp [alpha, beta]
          ring
        dsimp [θ] at hgt
        push_cast
        linarith
    have hlo_real : (n : ℝ) * s5 + s5 / 5 < ((2 * m - n + 1 : ℕ) : ℝ) := by
      have hcast : ((2 * m - n + 1 : ℕ) : ℝ) = 2 * (m : ℝ) - (n : ℝ) + 1 := by
        have : n ≤ 2 * m := by omega
        rw [Nat.cast_add, Nat.cast_sub this]
        push_cast
        ring
      rw [hcast]
      dsimp [phi, beta] at hwindow_lo
      linarith
    have hhi_real : ((2 * m - n - 1 : ℕ) : ℝ) < (n : ℝ) * s5 + s5 / 5 := by
      have hcast : ((2 * m - n - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - (n : ℝ) - 1 := by
        have hle1 : n ≤ 2 * m := by omega
        have hle2 : 1 ≤ 2 * m - n := by omega
        rw [Nat.cast_sub hle2, Nat.cast_sub hle1]
        push_cast
        ring
      rw [hcast]
      dsimp [phi, alpha] at hwindow_hi
      linarith
    have hsq_rhs : ((n : ℝ) * s5 + s5 / 5) ^ 2 = 5 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1 / 5 := by
      ring_nf
      rw [s5_sq]
      ring
    have hge_sq : 5 * n ^ 2 + 2 * n + 1 ≤ (2 * m - n + 1) ^ 2 := by
      have h1 : 5 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1 / 5 < ((2 * m - n + 1 : ℕ) : ℝ) ^ 2 := by
        have hp : 0 ≤ (n : ℝ) * s5 + s5 / 5 := by positivity [s5_pos.le]
        nlinarith [hsq_rhs]
      have hcast_l : ((5 * n ^ 2 + 2 * n : ℕ) : ℝ) = 5 * (n : ℝ) ^ 2 + 2 * (n : ℝ) := by
        push_cast
        ring
      have hcast_r : (((2 * m - n + 1) ^ 2 : ℕ) : ℝ) = ((2 * m - n + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast
        ring
      have hnat : 5 * n ^ 2 + 2 * n < (2 * m - n + 1) ^ 2 := by
        have h2 : ((5 * n ^ 2 + 2 * n : ℕ) : ℝ) < (((2 * m - n + 1) ^ 2 : ℕ) : ℝ) := by
          rw [hcast_l, hcast_r]
          linarith
        exact_mod_cast h2
      omega
    have hlt_sq : (2 * m - n - 1) ^ 2 < 5 * n ^ 2 + 2 * n + 1 := by
      have h1 : ((2 * m - n - 1 : ℕ) : ℝ) ^ 2 < 5 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1 / 5 := by
        have hp : 0 ≤ ((2 * m - n - 1 : ℕ) : ℝ) := by positivity
        nlinarith [hsq_rhs]
      have hcast_l : (((2 * m - n - 1) ^ 2 : ℕ) : ℝ) = ((2 * m - n - 1 : ℕ) : ℝ) ^ 2 := by
        push_cast
        ring
      have hcast_r : ((5 * n ^ 2 + 2 * n + 1 : ℕ) : ℝ) = 5 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1 := by
        push_cast
        ring
      have h2 : (((2 * m - n - 1) ^ 2 : ℕ) : ℝ) < ((5 * n ^ 2 + 2 * n + 1 : ℕ) : ℝ) := by
        rw [hcast_l, hcast_r]
        linarith
      exact_mod_cast h2
    refine ⟨?_, ?_⟩
    · rw [mem_threshold_iff n (m - n + 1) hn]
      refine ⟨by omega, ?_⟩
      have heq : 2 * (m - n + 1) + n - 1 = 2 * m - n + 1 := by omega
      rw [heq]
      exact hge_sq
    · intro j' hj'
      rw [mem_threshold_iff n j' hn] at hj'
      by_contra hnot
      have hlt_j : j' ≤ m - n := by omega
      have hle_lin : 2 * j' + n - 1 ≤ 2 * m - n - 1 := by omega
      have hsq_le : (2 * j' + n - 1) ^ 2 ≤ (2 * m - n - 1) ^ 2 := Nat.pow_le_pow_left hle_lin 2
      omega
  · intro m'
    have hj_add : m - n + 1 + n - 1 = m := by omega
    rw [hj_add]
    have heq := A249115_eq_A005206 n hn
    change A249115 m = A005206 (A003231 n) at heq
    rw [← heq]
    exact A249115_strictMono.injective.eq_iff
