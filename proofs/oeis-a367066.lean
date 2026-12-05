import OMAStatements.S_oeis_a367066
import Mathlib

namespace OMA.S_oeis_a367066.Proof

private lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt5_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  have h : (2 : ℝ) ^ 2 < 5 := by norm_num
  have h2 : Real.sqrt ((2 : ℝ) ^ 2) < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) h
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h2

private lemma sqrt5_lt_three : Real.sqrt 5 < (3 : ℝ) := by
  have h : (5 : ℝ) < (3 : ℝ) ^ 2 := by norm_num
  have h2 : Real.sqrt 5 < Real.sqrt ((3 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] at h2

private lemma phi_gt_one : (1 : ℝ) < phi := by
  unfold phi; linarith [sqrt5_gt_two]

private lemma phi_lt_two : phi < (2 : ℝ) := by
  unfold phi; linarith [sqrt5_lt_three]

private lemma phi_pos : (0 : ℝ) < phi := by
  linarith [phi_gt_one]

private lemma phi_ne_zero : phi ≠ 0 :=
  ne_of_gt phi_pos

private lemma phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  nlinarith [sqrt5_sq]

private lemma phi_inv : phi⁻¹ = phi - 1 := by
  have h : phi * (phi - 1) = 1 := by linarith [phi_sq]
  exact inv_eq_of_mul_eq_one_right h

private lemma phi_inv_pos : (0 : ℝ) < phi⁻¹ :=
  inv_pos.mpr phi_pos

private lemma phi_inv_lt_one : phi⁻¹ < 1 := by
  rw [phi_inv]; linarith [phi_lt_two]

private lemma phi_inv_cube : 1 / phi ^ 3 = 2 * phi - 3 := by
  have h : phi ^ 3 * (2 * phi - 3) = 1 := by
    have h3 : phi ^ 3 = 2 * phi + 1 := by
      calc phi ^ 3 = phi * phi ^ 2 := by ring
        _ = phi * (phi + 1) := by rw [phi_sq]
        _ = phi ^ 2 + phi := by ring
        _ = 2 * phi + 1 := by linarith [phi_sq]
    rw [h3]
    nlinarith [phi_sq]
  have hp3 : phi ^ 3 ≠ 0 := pow_ne_zero 3 phi_ne_zero
  rw [one_div]
  exact inv_eq_of_mul_eq_one_right h

private lemma expr_eq (n : ℕ) :
    (n : ℝ) / phi + 1 / phi ^ 3 = ((n + 2 : ℕ) : ℝ) / phi - 1 := by
  rw [phi_inv_cube, div_eq_mul_inv, div_eq_mul_inv, phi_inv]
  push_cast; ring

private lemma nat_mul_phi_nonneg (k : ℕ) : (0 : ℝ) ≤ (k : ℝ) * phi :=
  mul_nonneg (Nat.cast_nonneg k) (le_of_lt phi_pos)

private lemma phi_mul_ne_int (k : ℕ) (hk : 1 ≤ k) (m : ℤ) : (k : ℝ) * phi ≠ (m : ℝ) := by
  intro h
  have hirr : Irrational (Real.sqrt 5) := Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq : Real.sqrt 5 = (((2 * m - (k : ℤ) : ℚ) / (k : ℚ) : ℚ) : ℝ) := by
    push_cast
    unfold phi at h
    field_simp [hk_ne]
    linarith
  exact hirr ⟨(2 * m - (k : ℤ) : ℚ) / (k : ℚ), hsq.symm⟩

private lemma phi_sq_mul_ne_int (k : ℕ) (hk : 1 ≤ k) (m : ℤ) : (k : ℝ) * phi ^ 2 ≠ (m : ℝ) := by
  intro h
  rw [phi_sq] at h
  have h2 : (k : ℝ) * phi = ((m - (k : ℤ) : ℤ) : ℝ) := by push_cast; linarith
  exact phi_mul_ne_int k hk (m - k) h2

private lemma fib_mul_phi : ∀ k : ℕ,
    (Nat.fib k : ℝ) * phi = (Nat.fib (k + 1) : ℝ) - (-phi⁻¹) ^ k
  | 0 => by simp
  | 1 => by simp [phi_inv]
  | k + 2 => by
    have h1 := fib_mul_phi k
    have h2 := fib_mul_phi (k + 1)
    have hf1 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    have hf2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    have hinv2 : (-phi⁻¹) ^ 2 = 1 - phi⁻¹ := by
      rw [neg_sq, inv_pow, show phi ^ 2 = phi + 1 from phi_sq]
      have h1' : (phi + 1) * (1 - phi⁻¹) = 1 := by
        rw [phi_inv]; nlinarith [phi_sq]
      exact inv_eq_of_mul_eq_one_right h1'
    have hpow : (-phi⁻¹) ^ (k + 2) = (-phi⁻¹) ^ k * (1 - phi⁻¹) := by
      rw [pow_add, hinv2]
    rw [hf1, hf2]
    push_cast
    rw [hpow]
    linear_combination h1 + h2

private lemma fib_even_mul_phi (j : ℕ) (hj : 1 ≤ j) :
    ⌊(Nat.fib (2 * j) : ℝ) * phi⌋₊ = Nat.fib (2 * j + 1) - 1 := by
  have h := fib_mul_phi (2 * j)
  have hev : (-phi⁻¹) ^ (2 * j) = (phi⁻¹) ^ (2 * j) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [hev] at h
  have hpos : (0 : ℝ) < (phi⁻¹) ^ (2 * j) := pow_pos phi_inv_pos _
  have hlt1 : (phi⁻¹) ^ (2 * j) < 1 := pow_lt_one₀ (le_of_lt phi_inv_pos) phi_inv_lt_one (by omega)
  have hf_pos : 1 ≤ Nat.fib (2 * j + 1) := Nat.fib_pos.mpr (by omega)
  rw [Nat.floor_eq_iff (nat_mul_phi_nonneg _)]
  rw [h, Nat.cast_sub hf_pos, Nat.cast_one]
  constructor <;> linarith

private lemma fib_even_mul_phi_sq (j : ℕ) (hj : 1 ≤ j) :
    ⌊(Nat.fib (2 * j) : ℝ) * phi ^ 2⌋₊ = Nat.fib (2 * j + 2) - 1 := by
  have h := fib_mul_phi (2 * j)
  have hev : (-phi⁻¹) ^ (2 * j) = (phi⁻¹) ^ (2 * j) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [hev] at h
  have h2 : (Nat.fib (2 * j) : ℝ) * phi ^ 2 = (Nat.fib (2 * j + 2) : ℝ) - (phi⁻¹) ^ (2 * j) := by
    have hf : Nat.fib (2 * j + 2) = Nat.fib (2 * j) + Nat.fib (2 * j + 1) := Nat.fib_add_two
    rw [phi_sq, hf]; push_cast; linarith
  have hpos : (0 : ℝ) < (phi⁻¹) ^ (2 * j) := pow_pos phi_inv_pos _
  have hlt1 : (phi⁻¹) ^ (2 * j) < 1 := pow_lt_one₀ (le_of_lt phi_inv_pos) phi_inv_lt_one (by omega)
  have hf_pos : 1 ≤ Nat.fib (2 * j + 2) := Nat.fib_pos.mpr (by omega)
  rw [Nat.floor_eq_iff (by positivity)]
  rw [h2, Nat.cast_sub hf_pos, Nat.cast_one]
  constructor <;> linarith

private lemma fib_ge_of_ge : ∀ a b : ℕ, a ≤ b → Nat.fib a ≤ Nat.fib b :=
  fun _ _ h => Nat.fib_mono h

private lemma fib_strictMono_from_two {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) :
    Nat.fib a < Nat.fib b := by
  have hstep : ∀ k : ℕ, 2 ≤ k → Nat.fib k < Nat.fib (k + 1) := by
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.fib_add_two]
      have : 0 < Nat.fib k := Nat.fib_pos.mpr (by omega)
      omega
  have h1 := hstep a ha
  have h2 := Nat.fib_mono (show a + 1 ≤ b by omega)
  omega

private lemma fib_even_gap {j1 j2 : ℕ} (h1 : 2 ≤ j1) (h12 : j1 < j2) :
    Nat.fib (2 * j1) + 2 ≤ Nat.fib (2 * j2) := by
  have h2 : Nat.fib (2 * j1 + 2) ≤ Nat.fib (2 * j2) := Nat.fib_mono (by omega)
  have h3 : Nat.fib (2 * j1 + 2) = Nat.fib (2 * j1) + Nat.fib (2 * j1 + 1) := Nat.fib_add_two
  have h4 : 2 ≤ Nat.fib (2 * j1 + 1) := by
    have := Nat.fib_mono (show 3 ≤ 2 * j1 + 1 by omega)
    simpa [Nat.fib] using this
  omega

private def isFibEvenM1 (m : ℕ) : Prop :=
  ∃ j : ℕ, 2 ≤ j ∧ m = Nat.fib (2 * j) - 1

private def isFibOdd (x : ℕ) : Prop :=
  ∃ j : ℕ, x = Nat.fib (2 * j + 1)

private noncomputable def T0 (m : ℕ) : ℕ :=
  ⌊((m + 1 : ℕ) : ℝ) * phi⌋₊ + 1

private noncomputable def Tf (m : ℕ) : ℕ := by
  classical
  exact T0 m + if isFibEvenM1 m then 1 else 0

private lemma T0_step_cases (m : ℕ) : T0 (m + 1) = T0 m + 1 ∨ T0 (m + 1) = T0 m + 2 := by
  unfold T0
  set q := ⌊((m + 1 : ℕ) : ℝ) * phi⌋₊
  have hlo : (q : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * phi := Nat.floor_le (nat_mul_phi_nonneg _)
  have hhi : ((m + 1 : ℕ) : ℝ) * phi < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : (q : ℝ) + 1 ≤ ((m + 2 : ℕ) : ℝ) * phi := by
    push_cast at hlo ⊢; linarith [phi_gt_one]
  have h2 : ((m + 2 : ℕ) : ℝ) * phi < (q : ℝ) + 3 := by
    push_cast at hhi ⊢; linarith [phi_lt_two]
  have hge : q + 1 ≤ ⌊((m + 2 : ℕ) : ℝ) * phi⌋₊ := by
    rw [Nat.le_floor_iff (nat_mul_phi_nonneg _)]; push_cast at h1 ⊢; linarith
  have hle : ⌊((m + 2 : ℕ) : ℝ) * phi⌋₊ < q + 3 := by
    rw [Nat.floor_lt (nat_mul_phi_nonneg _)]; push_cast at h2 ⊢; linarith
  rw [show m + 1 + 1 = m + 2 from rfl]
  omega

private lemma T0_step_one_iff (m : ℕ) (hm : 1 ≤ m) :
    T0 (m + 1) = T0 m + 1 ↔ ∃ k : ℕ, 1 ≤ k ∧ m + 1 = ⌊(k : ℝ) * phi ^ 2⌋₊ := by
  unfold T0
  set q := ⌊((m + 1 : ℕ) : ℝ) * phi⌋₊
  have hlo : (q : ℝ) < ((m + 1 : ℕ) : ℝ) * phi :=
    lt_of_le_of_ne (Nat.floor_le (nat_mul_phi_nonneg _)) (Ne.symm (phi_mul_ne_int (m + 1) (by omega) q))
  have hhi : ((m + 1 : ℕ) : ℝ) * phi < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hiff_lt : ⌊((m + 2 : ℕ) : ℝ) * phi⌋₊ + 1 = q + 1 + 1 ↔ ((m + 2 : ℕ) : ℝ) * phi < (q : ℝ) + 2 := by
    constructor
    · intro heq
      have hq : ⌊((m + 2 : ℕ) : ℝ) * phi⌋₊ = q + 1 := by omega
      have := Nat.lt_floor_add_one (((m + 2 : ℕ) : ℝ) * phi)
      rw [hq] at this; push_cast at this ⊢; linarith
    · intro hlt
      have h1 : (q : ℝ) + 1 ≤ ((m + 2 : ℕ) : ℝ) * phi := by push_cast at hlo ⊢; linarith [phi_gt_one]
      have hge : q + 1 ≤ ⌊((m + 2 : ℕ) : ℝ) * phi⌋₊ := by
        rw [Nat.le_floor_iff (nat_mul_phi_nonneg _)]; push_cast at h1 ⊢; linarith
      have hle : ⌊((m + 2 : ℕ) : ℝ) * phi⌋₊ < q + 2 := by
        rw [Nat.floor_lt (nat_mul_phi_nonneg _)]; push_cast at hlt ⊢; linarith
      omega
  rw [hiff_lt]
  have hphi2_inv : (2 - phi) * phi ^ 2 = 1 := by nlinarith [phi_sq]
  have h2mphi_pos : (0 : ℝ) < 2 - phi := by linarith [phi_lt_two]
  constructor
  · intro hlt
    have hq_le : q ≤ 2 * (m + 1) - 1 := by
      have : (q : ℝ) < ((m + 1 : ℕ) : ℝ) * 2 := by nlinarith [phi_lt_two]
      have : (q : ℝ) < ((2 * (m + 1) : ℕ) : ℝ) := by push_cast at this ⊢; linarith
      have : q < 2 * (m + 1) := by exact_mod_cast this
      omega
    refine ⟨2 * (m + 1) - q, by omega, ?_⟩
    symm
    rw [Nat.floor_eq_iff (by positivity)]
    have hk_cast : ((2 * (m + 1) - q : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) - (q : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hk_cast]
    constructor
    · have h1 : ((m + 1 : ℕ) : ℝ) * (2 - phi) < 2 * ((m + 1 : ℕ) : ℝ) - (q : ℝ) := by linarith
      nlinarith [hphi2_inv, phi_sq]
    · have h2 : 2 * ((m + 1 : ℕ) : ℝ) - (q : ℝ) < ((m + 2 : ℕ) : ℝ) * (2 - phi) := by
        push_cast at hlt ⊢; linarith
      have h3 : ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [h3]; nlinarith [hphi2_inv, phi_sq]
  · rintro ⟨k, hk1, hkm⟩
    have hk_lo : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) * phi ^ 2 := by
      rw [hkm]; exact Nat.floor_le (by positivity)
    have hk_hi : (k : ℝ) * phi ^ 2 < ((m + 1 : ℕ) : ℝ) + 1 := by
      rw [hkm]; exact Nat.lt_floor_add_one _
    have h1 : ((m + 1 : ℕ) : ℝ) * (2 - phi) ≤ (k : ℝ) := by nlinarith [hphi2_inv, h2mphi_pos]
    have h2 : (k : ℝ) < ((m + 2 : ℕ) : ℝ) * (2 - phi) := by
      have : ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [this] at hk_hi
      nlinarith [hphi2_inv, h2mphi_pos]
    have hlt1 : (q : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) - (k : ℝ) + 1 := by
      have : (q : ℝ) < ((m + 1 : ℕ) : ℝ) * phi := hlo
      have : ((m + 2 : ℕ) : ℝ) * phi < 2 * ((m + 2 : ℕ) : ℝ) - (k : ℝ) := by linarith
      push_cast at *; linarith [phi_gt_one]
    have hgt1 : 2 * ((m + 1 : ℕ) : ℝ) - (k : ℝ) - 1 < (q : ℝ) := by
      have : 2 * ((m + 1 : ℕ) : ℝ) - (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * phi := by linarith
      linarith
    have hkeq : (k : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) - (q : ℝ) := by
      have hkq : (k : ℤ) + (q : ℤ) = 2 * ((m + 1 : ℤ)) := by
        have hltz : (((k : ℤ) + (q : ℤ) : ℤ) : ℝ) < ((2 * ((m : ℤ) + 1) + 1 : ℤ) : ℝ) := by
          push_cast at hlt1 ⊢; linarith
        have hgtz : ((2 * ((m : ℤ) + 1) - 1 : ℤ) : ℝ) < (((k : ℤ) + (q : ℤ) : ℤ) : ℝ) := by
          push_cast at hgt1 ⊢; linarith
        have hlti : (k : ℤ) + q < 2 * ((m : ℤ) + 1) + 1 := by exact_mod_cast hltz
        have hgti : 2 * ((m : ℤ) + 1) - 1 < (k : ℤ) + q := by exact_mod_cast hgtz
        omega
      have hkq' : (k : ℝ) + (q : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hkq
      linarith
    rw [hkeq] at h2
    push_cast at h2 ⊢
    linarith

private lemma floor_mul_phi_sq (k : ℕ) :
    ⌊(k : ℝ) * phi ^ 2⌋₊ = ⌊(k : ℝ) * phi⌋₊ + k := by
  have h : (k : ℝ) * phi ^ 2 = (k : ℝ) * phi + (k : ℝ) := by rw [phi_sq]; ring
  rw [h, Nat.floor_add_natCast (nat_mul_phi_nonneg k)]

private lemma floor_phi_sq_step (k : ℕ) :
    ⌊(k : ℝ) * phi ^ 2⌋₊ + 2 ≤ ⌊((k + 1 : ℕ) : ℝ) * phi ^ 2⌋₊ := by
  have h1 : (⌊(k : ℝ) * phi ^ 2⌋₊ : ℝ) ≤ (k : ℝ) * phi ^ 2 := Nat.floor_le (by positivity)
  have h2 : (2 : ℝ) < phi ^ 2 := by rw [phi_sq]; linarith [phi_gt_one]
  have h3 : ((⌊(k : ℝ) * phi ^ 2⌋₊ + 2 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * phi ^ 2 := by
    push_cast; linarith
  exact Nat.le_floor h3

private lemma add_Tf_eq (r : ℕ) :
    r + Tf (r + 1) =
      ⌊((r + 2 : ℕ) : ℝ) * phi ^ 2⌋₊ - 1 + by classical exact if isFibEvenM1 (r + 1) then 1 else 0 := by
  classical
  unfold Tf T0
  have hfl := floor_mul_phi_sq (r + 2)
  have hpos : 1 ≤ ⌊((r + 2 : ℕ) : ℝ) * phi ^ 2⌋₊ := by
    have : ((1 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ) * phi ^ 2 := by
      have : (2 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r + 2 by omega)
      push_cast; nlinarith [phi_gt_one, phi_sq]
    exact Nat.le_floor this
  rw [show r + 1 + 1 = r + 2 from rfl]
  omega

private lemma add_Tf_strictMono : StrictMono (fun r : ℕ => r + Tf (r + 1)) := by
  classical
  refine strictMono_nat_of_lt_succ (fun r => ?_)
  unfold Tf
  have hstep := T0_step_cases (r + 1)
  split_ifs <;> omega

private def Uset (m : ℕ) : Prop :=
  m = 2 ∨ ∃ r : ℕ, m = r + Tf (r + 1)

private lemma not_isFibEvenM1_consec {m : ℕ} (h1 : isFibEvenM1 m) (h2 : isFibEvenM1 (m + 1)) : False := by
  rcases h1 with ⟨j1, hj1, hm1⟩
  rcases h2 with ⟨j2, hj2, hm2⟩
  have hf1 : 1 ≤ Nat.fib (2 * j1) := Nat.fib_pos.mpr (by omega)
  have hf2 : 1 ≤ Nat.fib (2 * j2) := Nat.fib_pos.mpr (by omega)
  rcases lt_trichotomy j1 j2 with hlt | rfl | hgt
  · have := fib_even_gap hj1 hlt; omega
  · omega
  · have := fib_even_gap hj2 hgt; omega

private lemma Tf_step (m : ℕ) (hm : 1 ≤ m) :
    Tf (m + 1) = Tf m + by classical exact if Uset m then 1 else 2 := by
  classical
  -- Helper: r = F_{2j} - 2 (j ≥ 2) gives r + Tf (r + 1) = F_{2j+2} - 1
  have hfib_emit : ∀ j : ℕ, 2 ≤ j →
      (Nat.fib (2 * j) - 2) + Tf (Nat.fib (2 * j) - 1) = Nat.fib (2 * (j + 1)) - 1 := by
    intro j hj
    have hf3 : 3 ≤ Nat.fib (2 * j) := by
      have := Nat.fib_mono (show 4 ≤ 2 * j by omega)
      simpa [Nat.fib] using this
    have hr1 : Nat.fib (2 * j) - 2 + 1 = Nat.fib (2 * j) - 1 := by omega
    have hr2 : Nat.fib (2 * j) - 2 + 2 = Nat.fib (2 * j) := by omega
    have hEq := add_Tf_eq (Nat.fib (2 * j) - 2)
    rw [hr1, hr2] at hEq
    have his : isFibEvenM1 (Nat.fib (2 * j) - 1) := ⟨j, hj, rfl⟩
    rw [if_pos his, fib_even_mul_phi_sq j (by omega)] at hEq
    have hf2 : 3 ≤ Nat.fib (2 * j + 2) := by
      have := Nat.fib_mono (show 4 ≤ 2 * j + 2 by omega)
      simpa [Nat.fib] using this
    have : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [this]; omega
  by_cases hnext : isFibEvenM1 (m + 1)
  · -- Case 1: m + 1 = F_{2j} - 1 (j ≥ 2), so m = F_{2j} - 2
    have hnotm : ¬ isFibEvenM1 m := fun hm' => not_isFibEvenM1_consec hm' hnext
    rcases hnext with ⟨j, hj, hm1⟩
    have hf3 : 3 ≤ Nat.fib (2 * j) := by
      have := Nat.fib_mono (show 4 ≤ 2 * j by omega)
      simpa [Nat.fib] using this
    have hm_eq : m = Nat.fib (2 * j) - 2 := by omega
    -- Show T0 (m + 1) = T0 m + 1
    have hT0_1 : T0 (m + 1) = T0 m + 1 := by
      rw [T0_step_one_iff m hm]
      by_cases hj2 : j = 2
      · subst hj2
        refine ⟨1, le_rfl, ?_⟩
        have hfl := fib_even_mul_phi_sq 1 (by omega)
        have hf2 : Nat.fib (2 * 1) = 1 := rfl
        have hf4 : Nat.fib (2 * 2) = 3 := rfl
        have hf4' : Nat.fib (2 * 1 + 2) = 3 := rfl
        rw [hf2, hf4'] at hfl
        rw [hf4] at hm1
        omega
      · refine ⟨Nat.fib (2 * (j - 1)), Nat.fib_pos.mpr (by omega), ?_⟩
        have hfl := fib_even_mul_phi_sq (j - 1) (by omega)
        have hidx : 2 * (j - 1) + 2 = 2 * j := by omega
        rw [hidx] at hfl
        rw [hm1, hfl]
    -- Show ¬ Uset m
    have hnotU : ¬ Uset m := by
      rintro (hm2 | ⟨r, hr⟩)
      · have hf4 : Nat.fib (2 * 2) = 3 := rfl
        by_cases hj2 : j = 2
        · subst hj2; omega
        · have := fib_even_gap (by omega : 2 ≤ 2) (by omega : 2 < j); omega
      · by_cases hj2 : j = 2
        · subst hj2
          have hf4 : Nat.fib (2 * 2) = 3 := rfl
          have hm1' : m = 1 := by omega
          have hge4 : 4 ≤ r + Tf (r + 1) := by
            have h0 : 0 + Tf (0 + 1) = 4 := by
              unfold Tf T0
              have hnot1 : ¬ isFibEvenM1 1 := by
                rintro ⟨j', hj', h1⟩
                have : 3 ≤ Nat.fib (2 * j') := by
                  have := Nat.fib_mono (show 4 ≤ 2 * j' by omega)
                  exact (by decide : 3 ≤ Nat.fib 4).trans this
                omega
              rw [zero_add, zero_add, if_neg hnot1, add_zero]
              have hfl : ⌊((1 + 1 : ℕ) : ℝ) * phi⌋₊ = 3 := by
                rw [Nat.floor_eq_iff (nat_mul_phi_nonneg _)]
                unfold phi; push_cast
                constructor <;> linarith [sqrt5_gt_two, sqrt5_lt_three]
              omega
            have := add_Tf_strictMono.monotone (Nat.zero_le r)
            omega
          omega
        · -- j ≥ 3: r = F_{2(j-1)} - 2 gives F_{2j} - 1 = m + 1 > m, and r - 1 gives ≤ m - 2 < m!
          set r0 := Nat.fib (2 * (j - 1)) - 2
          have hf_prev : 3 ≤ Nat.fib (2 * (j - 1)) := by
            have := Nat.fib_mono (show 4 ≤ 2 * (j - 1) by omega); simpa [Nat.fib] using this
          have hhi : r0 + Tf (r0 + 1) = m + 1 := by
            have := hfib_emit (j - 1) (by omega)
            have hidx : 2 * (j - 1 + 1) = 2 * j := by omega
            have hidx2 : Nat.fib (2 * (j - 1)) - 2 + 1 = Nat.fib (2 * (j - 1)) - 1 := by omega
            rw [hidx] at this
            dsimp only [r0]; rw [hidx2, this]; omega
          have hr_lt : r < r0 := by
            by_contra hge
            have := add_Tf_strictMono.monotone (show r0 ≤ r by omega)
            omega
          have hle_prev : r ≤ r0 - 1 := by omega
          have hprev_lt : (r0 - 1) + Tf (r0 - 1 + 1) < m := by
            have hnot_is : ¬ isFibEvenM1 (r0 - 1 + 1) := by
              have : (r0 - 1 + 1) + 1 = Nat.fib (2 * (j - 1)) - 1 := by omega
              exact fun h => not_isFibEvenM1_consec h ⟨j - 1, by omega, this⟩
            have hEq := add_Tf_eq (r0 - 1)
            rw [if_neg hnot_is, add_zero] at hEq
            have hidx : r0 - 1 + 2 = Nat.fib (2 * (j - 1)) - 1 := by omega
            rw [hidx] at hEq
            have hstep2 := floor_phi_sq_step (Nat.fib (2 * (j - 1)) - 1)
            rw [show Nat.fib (2 * (j - 1)) - 1 + 1 = Nat.fib (2 * (j - 1)) by omega,
              fib_even_mul_phi_sq (j - 1) (by omega), show 2 * (j - 1) + 2 = 2 * j by omega] at hstep2
            omega
          have hmono := add_Tf_strictMono.monotone hle_prev
          omega
    rw [if_neg hnotU]
    unfold Tf
    rw [if_pos ⟨j, hj, hm1⟩, if_neg hnotm, hT0_1]
  · by_cases hm_is : isFibEvenM1 m
    · -- Case 2: m = F_{2j} - 1 (j ≥ 2)
      rcases hm_is with ⟨j, hj, hm_eq⟩
      have hf3 : 3 ≤ Nat.fib (2 * j) := by
        have := Nat.fib_mono (show 4 ≤ 2 * j by omega)
        exact (by decide : 3 ≤ Nat.fib 4).trans this
      -- Show m ∈ Uset
      have hU : Uset m := by
        by_cases hj2 : j = 2
        · subst hj2; left; have : Nat.fib (2 * 2) = 3 := rfl; omega
        · right
          refine ⟨Nat.fib (2 * (j - 1)) - 2, ?_⟩
          have hf_prev : 3 ≤ Nat.fib (2 * (j - 1)) := by
            have := Nat.fib_mono (show 4 ≤ 2 * (j - 1) by omega)
            exact (by decide : 3 ≤ Nat.fib 4).trans this
          have := hfib_emit (j - 1) (by omega)
          have hidx : 2 * (j - 1 + 1) = 2 * j := by omega
          have hidx2 : Nat.fib (2 * (j - 1)) - 2 + 1 = Nat.fib (2 * (j - 1)) - 1 := by omega
          rw [hidx] at this; rw [hidx2, this, hm_eq]
      -- Show T0 (m + 1) = T0 m + 2 (i.e. m + 1 = F_{2j} is NOT ⌊k * phi^2⌋₊)
      have hT0_2 : T0 (m + 1) = T0 m + 2 := by
        rcases T0_step_cases m with h1 | h2
        · exfalso
          rcases (T0_step_one_iff m hm).mp h1 with ⟨k, hk1, hkm⟩
          have hfl_prev := fib_even_mul_phi_sq (j - 1) (by omega)
          have hidx : 2 * (j - 1) + 2 = 2 * j := by omega
          rw [hidx] at hfl_prev
          set k0 := Nat.fib (2 * (j - 1))
          have hstep2 := floor_phi_sq_step k0
          rcases lt_trichotomy k k0 with hlt | rfl | hgt
          · have hmono : ⌊(k : ℝ) * phi ^ 2⌋₊ ≤ ⌊(k0 : ℝ) * phi ^ 2⌋₊ :=
              Nat.floor_mono (by nlinarith [show (k : ℝ) ≤ (k0 : ℝ) by exact_mod_cast le_of_lt hlt, phi_sq, phi_pos])
            omega
          · omega
          · have hmono : ⌊((k0 + 1 : ℕ) : ℝ) * phi ^ 2⌋₊ ≤ ⌊(k : ℝ) * phi ^ 2⌋₊ :=
              Nat.floor_mono (by nlinarith [show ((k0 + 1 : ℕ) : ℝ) ≤ (k : ℝ) by exact_mod_cast hgt, phi_sq, phi_pos])
            omega
        · exact h2
      rw [if_pos hU]
      unfold Tf
      rw [if_neg hnext, if_pos ⟨j, hj, hm_eq⟩, hT0_2]
    · -- Case 3: neither m nor m + 1 is in isFibEvenM1
      have hU_iff : Uset m ↔ ∃ k : ℕ, 1 ≤ k ∧ m + 1 = ⌊(k : ℝ) * phi ^ 2⌋₊ := by
        constructor
        · rintro (rfl | ⟨r, hr⟩)
          · exfalso; exact hm_is ⟨2, le_rfl, rfl⟩
          · by_cases hr_is : isFibEvenM1 (r + 1)
            · exfalso
              rcases hr_is with ⟨j, hj, hr1⟩
              have hf3 : 3 ≤ Nat.fib (2 * j) := by
                have := Nat.fib_mono (show 4 ≤ 2 * j by omega)
                exact (by decide : 3 ≤ Nat.fib 4).trans this
              have hr_eq : r = Nat.fib (2 * j) - 2 := by omega
              have hemit := hfib_emit j hj
              rw [← hr_eq, ← hr1] at hemit
              exact hm_is ⟨j + 1, by omega, hr.trans hemit⟩
            · have hEq := add_Tf_eq r
              rw [if_neg hr_is, add_zero] at hEq
              refine ⟨r + 2, by omega, ?_⟩
              have hpos : 1 ≤ ⌊((r + 2 : ℕ) : ℝ) * phi ^ 2⌋₊ := by
                have : ((1 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ) * phi ^ 2 := by
                  have : (2 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r + 2 by omega)
                  push_cast; nlinarith [phi_gt_one, phi_sq]
                exact Nat.le_floor this
              omega
        · rintro ⟨k, hk1, hkm⟩
          by_cases hk_eq1 : k = 1
          · subst hk_eq1
            exfalso
            have hfl := fib_even_mul_phi_sq 1 (by omega)
            have hf2 : Nat.fib (2 * 1) = 1 := rfl
            have hf4 : Nat.fib (2 * 1 + 2) = 3 := rfl
            rw [hf2, hf4] at hfl
            have : m + 1 = 2 := by rw [hkm, hfl]
            exact hnext ⟨2, le_rfl, by have : Nat.fib (2 * 2) = 3 := rfl; omega⟩
          · right
            refine ⟨k - 2, ?_⟩
            have hnot_is : ¬ isFibEvenM1 (k - 2 + 1) := by
              rintro ⟨j, hj, hkj⟩
              have hf3 : 3 ≤ Nat.fib (2 * j) := by
                have := Nat.fib_mono (show 4 ≤ 2 * j by omega); simpa [Nat.fib] using this
              have hk_eq : k = Nat.fib (2 * j) := by omega
              rw [hk_eq, fib_even_mul_phi_sq j (by omega)] at hkm
              exact hnext ⟨j + 1, by omega, by rwa [show 2 * (j + 1) = 2 * j + 2 by omega]⟩
            have hEq := add_Tf_eq (k - 2)
            rw [if_neg hnot_is, add_zero, show k - 2 + 2 = k by omega] at hEq
            omega
      unfold Tf
      rw [if_neg hnext, if_neg hm_is, add_zero, add_zero]
      by_cases hU : Uset m
      · rw [if_pos hU]
        exact (T0_step_one_iff m hm).mpr (hU_iff.mp hU)
      · rw [if_neg hU]
        rcases T0_step_cases m with h1 | h2
        · exact absurd (hU_iff.mpr ((T0_step_one_iff m hm).mp h1)) hU
        · exact h2

private noncomputable def aPred (n : ℕ) : ℕ := by
  classical
  exact ⌊(n : ℝ) / phi + 1 / phi ^ 3⌋₊ - if isFibOdd (n + 2) then 1 else 0

private lemma aPred_one : aPred 1 = 0 := by
  classical
  unfold aPred
  have h1 : (1 : ℝ) / phi + 1 / phi ^ 3 < 1 := by
    have he := expr_eq 1
    rw [Nat.cast_one] at he
    rw [he, div_eq_mul_inv, phi_inv]; push_cast; unfold phi; nlinarith [sqrt5_sq, sqrt5_gt_two]
  have hfl : ⌊(1 : ℝ) / phi + 1 / phi ^ 3⌋₊ = 0 := by
    rw [Nat.floor_eq_zero]; exact h1
  rw [Nat.cast_one, hfl]; simp

private lemma T0_le_iff (n m : ℕ) (hn : 1 ≤ n) :
    T0 m ≤ n + 2 ↔ m ≤ ⌊(n : ℝ) / phi + 1 / phi ^ 3⌋₊ := by
  unfold T0
  rw [expr_eq n]
  have hpos_rhs : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) / phi - 1 := by
    have hn3 : (3 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ n + 2 by omega)
    rw [div_eq_mul_inv, phi_inv]; unfold phi; nlinarith [sqrt5_gt_two]
  rw [Nat.le_floor_iff hpos_rhs]
  have hpos_m : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * phi := mul_nonneg (Nat.cast_nonneg _) (le_of_lt phi_pos)
  have hlt : ⌊((m + 1 : ℕ) : ℝ) * phi⌋₊ + 1 ≤ n + 2 ↔ ((m + 1 : ℕ) : ℝ) * phi < ((n + 2 : ℕ) : ℝ) := by
    constructor
    · intro hle
      have h1 : ⌊((m + 1 : ℕ) : ℝ) * phi⌋₊ < n + 2 := by omega
      exact (Nat.floor_lt hpos_m).mp h1
    · intro hlt'
      have h1 : ⌊((m + 1 : ℕ) : ℝ) * phi⌋₊ < n + 2 := (Nat.floor_lt hpos_m).mpr hlt'
      omega
  rw [hlt]
  constructor
  · intro h
    have h1 : ((m + 1 : ℕ) : ℝ) < ((n + 2 : ℕ) : ℝ) / phi := (lt_div_iff₀ phi_pos).mpr h
    have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    linarith
  · intro h
    have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have h1 : ((m + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) / phi := by linarith
    have h2 : ((m + 1 : ℕ) : ℝ) * phi ≤ ((n + 2 : ℕ) : ℝ) := (le_div_iff₀ phi_pos).mp h1
    have hne : ((m + 1 : ℕ) : ℝ) * phi ≠ ((n + 2 : ℕ) : ℝ) := by
      simpa using phi_mul_ne_int (m + 1) (by omega) ((n + 2 : ℕ) : ℤ)
    exact lt_of_le_of_ne h2 hne

private lemma aPred_eq_iff (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    aPred n = m ↔ Tf m ≤ n + 2 ∧ n + 2 < Tf (m + 1) := by
  classical
  set m0 := ⌊(n : ℝ) / phi + 1 / phi ^ 3⌋₊
  -- First prove: T0 m0 ≤ n + 2 < T0 (m0 + 1)
  have hm0_le : T0 m0 ≤ n + 2 := (T0_le_iff n m0 hn).mpr le_rfl
  have hm0_lt : n + 2 < T0 (m0 + 1) := by
    by_contra hle
    have := (T0_le_iff n (m0 + 1) hn).mp (by omega)
    omega
  -- Check when isFibOdd (n + 2) holds:
  -- Claim: isFibOdd (n + 2) ↔ isFibEvenM1 m0 ∧ T0 m0 = n + 2
  have hfib_iff : isFibOdd (n + 2) ↔ isFibEvenM1 m0 ∧ T0 m0 = n + 2 := by
    constructor
    · rintro ⟨j, hj_eq⟩
      have hj2 : 2 ≤ j := by
        by_contra hlt
        interval_cases j <;> simp [Nat.fib] at hj_eq <;> omega
      have hT0_val : T0 (Nat.fib (2 * j) - 1) = n + 2 := by
        unfold T0
        have hf3 : 3 ≤ Nat.fib (2 * j) := by
          have := Nat.fib_mono (show 4 ≤ 2 * j by omega); simpa [Nat.fib] using this
        rw [show Nat.fib (2 * j) - 1 + 1 = Nat.fib (2 * j) by omega,
          fib_even_mul_phi j (by omega)]
        have hf_pos : 1 ≤ Nat.fib (2 * j + 1) := Nat.fib_pos.mpr (by omega)
        omega
      have hm0_eq : m0 = Nat.fib (2 * j) - 1 := by
        have hle1 : Nat.fib (2 * j) - 1 ≤ m0 := (T0_le_iff n _ hn).mp (le_of_eq hT0_val)
        have hlt1 : m0 < Nat.fib (2 * j) - 1 + 1 := by
          by_contra hge
          have hTle := (T0_le_iff n (Nat.fib (2 * j) - 1 + 1) hn).mpr (by omega)
          have hstep := T0_step_cases (Nat.fib (2 * j) - 1)
          omega
        omega
      exact ⟨⟨j, hj2, hm0_eq⟩, by rw [hm0_eq]; exact hT0_val⟩
    · rintro ⟨⟨j, hj2, hm0_eq⟩, hT0_eq⟩
      refine ⟨j, ?_⟩
      unfold T0 at hT0_eq
      have hf3 : 3 ≤ Nat.fib (2 * j) := by
        have := Nat.fib_mono (show 4 ≤ 2 * j by omega); simpa [Nat.fib] using this
      rw [hm0_eq, show Nat.fib (2 * j) - 1 + 1 = Nat.fib (2 * j) by omega,
        fib_even_mul_phi j (by omega)] at hT0_eq
      have hf_pos : 1 ≤ Nat.fib (2 * j + 1) := Nat.fib_pos.mpr (by omega)
      omega
  -- Also Tf is strictly increasing on m ≥ 1 (in fact on all m)!
  have hTf_mono : StrictMono Tf := by
    refine strictMono_nat_of_lt_succ (fun k => ?_)
    by_cases hk0 : k = 0
    · subst hk0
      unfold Tf
      have h0 : ¬ isFibEvenM1 0 := by
        rintro ⟨j, hj, h⟩
        have : 3 ≤ Nat.fib (2 * j) := by
          have := Nat.fib_mono (show 4 ≤ 2 * j by omega)
          exact (by decide : 3 ≤ Nat.fib 4).trans this
        omega
      have h1 : ¬ isFibEvenM1 1 := by
        rintro ⟨j, hj, h⟩
        have : 3 ≤ Nat.fib (2 * j) := by
          have := Nat.fib_mono (show 4 ≤ 2 * j by omega)
          exact (by decide : 3 ≤ Nat.fib 4).trans this
        omega
      rw [if_neg h0, if_neg h1]
      have := T0_step_cases 0; omega
    · have := Tf_step k (by omega)
      split_ifs at this <;> omega
  -- Prove Tf (aPred n) ≤ n + 2 < Tf (aPred n + 1) whenever aPred n ≥ 1 (or n ≥ 2)
  have hTf_bounds : (aPred n = 0 → n + 2 < Tf 1) ∧
      (1 ≤ aPred n → Tf (aPred n) ≤ n + 2 ∧ n + 2 < Tf (aPred n + 1)) := by
    have ha_def : aPred n = m0 - if isFibOdd (n + 2) then 1 else 0 := rfl
    by_cases hodd : isFibOdd (n + 2)
    · rcases hfib_iff.mp hodd with ⟨hm0_is, hT0_eq⟩
      have hm0_ge2 : 2 ≤ m0 := by
        rcases hm0_is with ⟨j, hj, h⟩
        have : 3 ≤ Nat.fib (2 * j) := by
          have := Nat.fib_mono (show 4 ≤ 2 * j by omega)
          exact (by decide : 3 ≤ Nat.fib 4).trans this
        omega
      rw [ha_def, if_pos hodd]
      refine ⟨fun h => by omega, fun _ => ?_⟩
      have hnot_prev : ¬ isFibEvenM1 (m0 - 1) :=
        fun hp => not_isFibEvenM1_consec hp (by rwa [show m0 - 1 + 1 = m0 by omega])
      have hTf_prev : Tf (m0 - 1) = T0 (m0 - 1) := by unfold Tf; rw [if_neg hnot_prev, add_zero]
      have hTf_m0 : Tf m0 = T0 m0 + 1 := by unfold Tf; rw [if_pos hm0_is]
      have hstep := T0_step_cases (m0 - 1)
      rw [show m0 - 1 + 1 = m0 by omega] at hstep
      rw [hTf_prev, show m0 - 1 + 1 = m0 by omega, hTf_m0]
      omega
    · rw [ha_def, if_neg hodd, Nat.sub_zero]
      by_cases hm0_zero : m0 = 0
      · refine ⟨fun _ => ?_, fun h => by omega⟩
        have hT0_1 : T0 1 = 4 := by
          unfold T0
          have hfl : ⌊((1 + 1 : ℕ) : ℝ) * phi⌋₊ = 3 := by
            rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) (le_of_lt phi_pos))]
            unfold phi; push_cast
            constructor <;> linarith [sqrt5_gt_two, sqrt5_lt_three]
          omega
        have hTf_1 : Tf 1 = 4 := by
          unfold Tf
          have hnot1 : ¬ isFibEvenM1 1 := by
            rintro ⟨j, hj, h⟩
            have : 3 ≤ Nat.fib (2 * j) := by
              have := Nat.fib_mono (show 4 ≤ 2 * j by omega)
              exact (by decide : 3 ≤ Nat.fib 4).trans this
            omega
          rw [if_neg hnot1, add_zero, hT0_1]
        rw [hm0_zero, zero_add] at hm0_lt
        rw [hTf_1]; omega
      · refine ⟨fun h => by omega, fun _ => ?_⟩
        have hle_Tf : Tf m0 ≤ n + 2 := by
          unfold Tf
          by_cases hm0_is : isFibEvenM1 m0
          · rw [if_pos hm0_is]
            have hne : T0 m0 ≠ n + 2 := fun heq => hodd (hfib_iff.mpr ⟨hm0_is, heq⟩)
            omega
          · rw [if_neg hm0_is, add_zero]; exact hm0_le
        have hlt_Tf : n + 2 < Tf (m0 + 1) := by
          unfold Tf; split_ifs <;> omega
        exact ⟨hle_Tf, hlt_Tf⟩
  constructor
  · rintro rfl
    exact hTf_bounds.2 hm
  · rintro ⟨hle, hlt⟩
    by_cases ha0 : aPred n = 0
    · have := hTf_bounds.1 ha0
      have := hTf_mono.monotone hm
      omega
    · rcases hTf_bounds.2 (by omega) with ⟨ha_le, ha_lt⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have := hTf_mono.monotone (show aPred n + 1 ≤ m by omega); omega
      · have := hTf_mono.monotone (show m + 1 ≤ aPred n by omega); omega

private lemma Tf_one : Tf 1 = 4 := by
  classical
  unfold Tf T0
  have hnot1 : ¬ isFibEvenM1 1 := by
    rintro ⟨j, hj, h⟩
    have : 3 ≤ Nat.fib (2 * j) := by
      have := Nat.fib_mono (show 4 ≤ 2 * j by omega)
      exact (by decide : 3 ≤ Nat.fib 4).trans this
    omega
  rw [if_neg hnot1, add_zero]
  have hfl : ⌊((1 + 1 : ℕ) : ℝ) * phi⌋₊ = 3 := by
    rw [Nat.floor_eq_iff (mul_nonneg (by positivity) (le_of_lt phi_pos))]
    unfold phi; push_cast
    constructor <;> linarith [sqrt5_gt_two, sqrt5_lt_three]
  omega

private lemma Tf_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : Tf a ≤ Tf b := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hs := Tf_step (a + d) (by omega)
    rw [← add_assoc]
    split_ifs at hs <;> omega

private lemma aPred_two : aPred 2 = 1 := by
  have hT2 : Tf 2 = 6 := by
    have hstep := Tf_step 1 le_rfl
    have hnotU : ¬ Uset 1 := by
      rintro (h | ⟨r, hr⟩)
      · omega
      · have h0 := add_Tf_strictMono.monotone (Nat.zero_le r)
        have hT1 : 0 + Tf (0 + 1) = 4 := by rw [zero_add, zero_add, Tf_one]
        omega
    classical
    rw [if_neg hnotU, Tf_one] at hstep
    exact hstep
  exact (aPred_eq_iff 2 1 (by omega) le_rfl).mpr (by rw [Tf_one, hT2]; omega)

private lemma aPred_pos_of_ge_two {n : ℕ} (hn : 2 ≤ n) : 1 ≤ aPred n := by
  classical
  by_contra h0
  have ha0 : aPred n = 0 := by omega
  have hfl_ge : 1 ≤ ⌊(n : ℝ) / phi + 1 / phi ^ 3⌋₊ := by
    rw [← T0_le_iff n 1 (by omega)]
    unfold T0
    have hfl : ⌊((1 + 1 : ℕ) : ℝ) * phi⌋₊ = 3 := by
      rw [Nat.floor_eq_iff (mul_nonneg (by positivity) (le_of_lt phi_pos))]
      unfold phi; push_cast
      constructor <;> linarith [sqrt5_gt_two, sqrt5_lt_three]
    omega
  unfold aPred at ha0
  by_cases hodd : isFibOdd (n + 2)
  · rw [if_pos hodd] at ha0
    have hm0_eq1 : ⌊(n : ℝ) / phi + 1 / phi ^ 3⌋₊ = 1 := by omega
    rcases hodd with ⟨j, hj_eq⟩
    have hj2 : 2 ≤ j := by
      by_contra hlt; interval_cases j <;> simp [Nat.fib] at hj_eq <;> omega
    have hge5 : 5 ≤ n + 2 := by
      rw [hj_eq]
      exact (by decide : 5 ≤ Nat.fib 5).trans (Nat.fib_mono (by omega))
    have hT0_2 : T0 2 = 5 := by
      unfold T0
      have hfl : ⌊((2 + 1 : ℕ) : ℝ) * phi⌋₊ = 4 := by
        rw [Nat.floor_eq_iff (mul_nonneg (by positivity) (le_of_lt phi_pos))]
        unfold phi; push_cast
        constructor <;> nlinarith [sqrt5_sq, sqrt5_gt_two, sqrt5_lt_three]
      omega
    have := (T0_le_iff n 2 (by omega)).mp (by omega)
    omega
  · rw [if_neg hodd] at ha0; omega

private lemma aPred_step (n : ℕ) (hn : 1 ≤ n) :
    aPred (n + 1) = aPred n ∨ aPred (n + 1) = aPred n + 1 := by
  by_cases hn1 : n = 1
  · subst hn1; right; rw [aPred_one, aPred_two]
  · have hm : 1 ≤ aPred n := aPred_pos_of_ge_two (by omega)
    rcases (aPred_eq_iff n (aPred n) hn hm).mp rfl with ⟨hle, hlt⟩
    by_cases hlt' : n + 1 + 2 < Tf (aPred n + 1)
    · left; exact (aPred_eq_iff (n + 1) (aPred n) (by omega) hm).mpr ⟨by omega, hlt'⟩
    · right
      have hstep := Tf_step (aPred n + 1) (by omega)
      classical
      have hgt : Tf (aPred n + 1) < Tf (aPred n + 1 + 1) := by split_ifs at hstep <;> omega
      exact (aPred_eq_iff (n + 1) (aPred n + 1) (by omega) (by omega)).mpr ⟨by omega, by omega⟩

private lemma aPred_mono {x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) : aPred x ≤ aPred y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc]
    rcases aPred_step (x + d) (by omega) with h | h <;> omega

private lemma aPred_le_self (n : ℕ) (hn : 1 ≤ n) : aPred n ≤ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rw [aPred_one]; omega
    | succ n =>
      have := ih (by omega)
      rcases aPred_step (n + 1) (by omega) with h | h <;> omega

private noncomputable def bPred (n : ℕ) : ℕ :=
  if n = 1 then 2
  else if aPred n = aPred (n - 1) then aPred (n - 1)
  else aPred (n - 1) + n + 2

private lemma bPred_lt_next (n i : ℕ) (hn : 1 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    bPred i < aPred n + (n + 3) := by
  unfold bPred
  by_cases hi_one : i = 1
  · rw [if_pos hi_one]; omega
  · rw [if_neg hi_one]
    have hale : aPred (i - 1) ≤ aPred n := aPred_mono (by omega) (by omega)
    split_ifs <;> omega

private lemma aPred_mem_image_bPred_iff (n : ℕ) (hn : 2 ≤ n) :
    aPred n ∈ (Finset.Icc 1 n).image bPred ↔ aPred (n + 1) = aPred n + 1 := by
  set m := aPred n
  have hm : 1 ≤ m := aPred_pos_of_ge_two hn
  rcases (aPred_eq_iff n m (by omega) hm).mp rfl with ⟨hle_m, hlt_m⟩
  by_cases hprev : aPred (n - 1) = m
  · have hmem : m ∈ (Finset.Icc 1 n).image bPred := by
      rw [Finset.mem_image]
      refine ⟨n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
      unfold bPred
      rw [if_neg (by omega), if_pos hprev.symm, hprev]
    have hnext : aPred (n + 1) = m + 1 := by
      have hprev_le : Tf m ≤ n - 1 + 2 := ((aPred_eq_iff (n - 1) m (by omega) hm).mp hprev).1
      have hstep := Tf_step m hm
      classical
      have hTf_le : Tf (m + 1) ≤ Tf m + 2 := by split_ifs at hstep <;> omega
      have hstep2 := Tf_step (m + 1) (by omega)
      have hTf_lt : Tf (m + 1) < Tf (m + 1 + 1) := by split_ifs at hstep2 <;> omega
      exact (aPred_eq_iff (n + 1) (m + 1) (by omega) (by omega)).mpr ⟨by omega, by omega⟩
    exact ⟨fun _ => hnext, fun _ => hmem⟩
  · have hprev_lt : aPred (n - 1) < m := by
      have := aPred_mono (show 1 ≤ n - 1 by omega) (show n - 1 ≤ n by omega); omega
    have hn_eq_Tf : n + 2 = Tf m := by
      by_cases hprev0 : aPred (n - 1) = 0
      · have hn2 : n = 2 := by
          by_contra hne
          have := aPred_pos_of_ge_two (show 2 ≤ n - 1 by omega)
          omega
        subst hn2
        have hm1 : m = 1 := aPred_two
        rw [hm1, Tf_one]
      · have hprev_bounds := (aPred_eq_iff (n - 1) (aPred (n - 1)) (by omega) (by omega)).mp rfl
        have hprev_eq : aPred (n - 1) + 1 = m := by
          have hs := aPred_step (n - 1) (by omega)
          rw [show n - 1 + 1 = n by omega] at hs
          omega
        rw [hprev_eq] at hprev_bounds
        omega
    have hmem_iff_U : m ∈ (Finset.Icc 1 n).image bPred ↔ Uset m := by
      constructor
      · intro hmem
        rcases Finset.mem_image.mp hmem with ⟨i, hi, hbi⟩
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
        unfold bPred at hbi
        by_cases hi_one : i = 1
        · rw [if_pos hi_one] at hbi; left; exact hbi.symm
        · rw [if_neg hi_one] at hbi
          by_cases hsame : aPred i = aPred (i - 1)
          · rw [if_pos hsame] at hbi
            have : aPred (i - 1) ≤ aPred (n - 1) := aPred_mono (by omega) (by omega)
            omega
          · rw [if_neg hsame] at hbi
            right
            refine ⟨aPred (i - 1), ?_⟩
            have hstep_i := aPred_step (i - 1) (by omega)
            rw [show i - 1 + 1 = i by omega] at hstep_i
            have hi_eq : aPred i = aPred (i - 1) + 1 := by omega
            have hi_Tf : i + 2 = Tf (aPred (i - 1) + 1) := by
              have hb1 := (aPred_eq_iff i (aPred (i - 1) + 1) (by omega) (by omega)).mp hi_eq
              by_cases h0 : aPred (i - 1) = 0
              · have hi2 : i = 2 := by
                  by_contra hne
                  have := aPred_pos_of_ge_two (show 2 ≤ i - 1 by omega); omega
                subst hi2; rw [h0, zero_add, Tf_one]
              · have hb0 := (aPred_eq_iff (i - 1) (aPred (i - 1)) (by omega) (by omega)).mp rfl
                omega
            omega
      · rintro (hm2 | ⟨r, hr⟩)
        · rw [Finset.mem_image]
          exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by unfold bPred; simp [hm2]⟩
        · have hTf_ge4 : 4 ≤ Tf (r + 1) := by
            have := Tf_mono le_rfl (show 1 ≤ r + 1 by omega)
            rw [Tf_one] at this; exact this
          set i := Tf (r + 1) - 2
          have hi2 : 2 ≤ i := by omega
          have hi_lt : Tf (r + 1) < Tf m := by
            have hTf_lt_self : ∀ k : ℕ, 1 ≤ k → k < Tf k := by
              intro k hk
              classical
              unfold Tf T0
              have : (k : ℝ) < ((k + 1 : ℕ) : ℝ) * phi := by push_cast; nlinarith [phi_gt_one]
              have : k ≤ ⌊((k + 1 : ℕ) : ℝ) * phi⌋₊ := Nat.le_floor (le_of_lt this)
              split_ifs <;> omega
            have := hTf_lt_self m hm
            omega
          have hin : i ≤ n := by omega
          have hai : aPred i = r + 1 := by
            have hs := Tf_step (r + 1) (by omega)
            classical
            have hgt : Tf (r + 1) < Tf (r + 1 + 1) := by split_ifs at hs <;> omega
            exact (aPred_eq_iff i (r + 1) (by omega) (by omega)).mpr ⟨by omega, by omega⟩
          have hai_prev : aPred (i - 1) = r := by
            cases r with
            | zero =>
              have hi_eq2 : i = 2 := by dsimp only [i]; rw [Tf_one]
              rw [hi_eq2]; exact aPred_one
            | succ r' =>
              have hs := Tf_step (r' + 1) (by omega)
              classical
              have hle' : Tf (r' + 1) ≤ i - 1 + 2 := by split_ifs at hs <;> omega
              exact (aPred_eq_iff (i - 1) (r' + 1) (by omega) (by omega)).mpr ⟨hle', by omega⟩
          rw [Finset.mem_image]
          refine ⟨i, Finset.mem_Icc.mpr ⟨by omega, hin⟩, ?_⟩
          unfold bPred
          rw [if_neg (by omega), if_neg (by omega), hai_prev]
          omega
    rw [hmem_iff_U]
    have hstep := Tf_step m hm
    classical
    by_cases hU : Uset m
    · rw [if_pos hU] at hstep
      have hstep2 := Tf_step (m + 1) (by omega)
      have hgt : Tf (m + 1) < Tf (m + 1 + 1) := by split_ifs at hstep2 <;> omega
      have hnext : aPred (n + 1) = m + 1 :=
        (aPred_eq_iff (n + 1) (m + 1) (by omega) (by omega)).mpr ⟨by omega, by omega⟩
      exact ⟨fun _ => hnext, fun _ => hU⟩
    · rw [if_neg hU] at hstep
      have hnext : aPred (n + 1) = m :=
        (aPred_eq_iff (n + 1) m (by omega) hm).mpr ⟨by omega, by omega⟩
      exact ⟨fun h => absurd h hU, fun h => by omega⟩

private lemma az2State_eq : ∀ n : ℕ, 1 ≤ n →
    az2State n = (bPred n, (n + 2) * aPred n + 2, (Finset.Icc 1 n).image bPred)
  | 0, hn => by omega
  | 1, _ => by
    unfold az2State bPred
    rw [aPred_one]
    simp
  | n + 2, _ => by
    have ih := az2State_eq (n + 1) (by omega)
    have hdef : az2State (n + 2) =
        let st := az2State (n + 1)
        let x := nextAZ2 (n + 2) st.2.1 st.2.2
        (x, st.2.1 + x, insert x st.2.2) := rfl
    rw [hdef, ih]
    dsimp only
    set S := (n + 1 + 2) * aPred (n + 1) + 2
    set used := (Finset.Icc 1 (n + 1)).image bPred
    -- Show nextAZ2 (n + 2) S used = bPred (n + 2)
    have hnext : nextAZ2 (n + 2) S used = bPred (n + 2) := by
      have hlt_a : aPred (n + 1) < n + 4 := by
        have := aPred_le_self (n + 1) (by omega); omega
      -- Compute r = (2 + (n + 4) - S % (n + 4)) % (n + 4) = aPred (n + 1)
      have hr_eq : (2 + (n + 2 + 2) - S % (n + 2 + 2)) % (n + 2 + 2) = aPred (n + 1) := by
        cases ha0 : aPred (n + 1) with
        | zero =>
          have hS2 : S = 2 := by dsimp only [S]; rw [ha0]; ring
          rw [hS2, Nat.mod_eq_of_lt (by omega : 2 < n + 2 + 2)]
          rw [show 2 + (n + 2 + 2) - 2 = n + 2 + 2 by omega, Nat.mod_self]
        | succ m' =>
          have hS_rew : S = m' * (n + 4) + (n + 4 - (m' + 1) + 2) := by
            dsimp only [S]; rw [ha0]
            zify [show m' + 1 ≤ n + 4 by omega]; ring
          have hSmod : S % (n + 2 + 2) = if m' + 1 ≤ 2 then 2 - (m' + 1) else n + 4 - (m' + 1) + 2 := by
            rw [show n + 2 + 2 = n + 4 by omega, hS_rew, Nat.mul_add_mod_self_right]
            split_ifs with hle
            · have : n + 4 - (m' + 1) + 2 = (n + 4) + (2 - (m' + 1)) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            · exact Nat.mod_eq_of_lt (by omega)
          rw [hSmod]
          split_ifs with hle
          · have : 2 + (n + 2 + 2) - (2 - (m' + 1)) = (n + 2 + 2) + (m' + 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          · have : 2 + (n + 2 + 2) - (n + 4 - (m' + 1) + 2) = m' + 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
      unfold nextAZ2
      dsimp only
      rw [hr_eq]
      cases n with
      | zero =>
        have hb2 : bPred 2 = 4 := by
          unfold bPred; rw [if_neg (by decide), show 2 - 1 = 1 by rfl, aPred_two, aPred_one]; decide
        have hused1 : used = {2} := by
          dsimp only [used]
          have : Finset.Icc 1 1 = {1} := rfl
          rw [this, Finset.image_singleton]
          simp [bPred]
        rw [aPred_one, if_pos rfl, hb2, hused1]
        decide
      | succ n' =>
        set m := aPred (n' + 2)
        have hm1 : 1 ≤ m := aPred_pos_of_ge_two (by omega)
        rw [if_neg (by omega : m ≠ 0)]
        have hmem_iff := aPred_mem_image_bPred_iff (n' + 2) (by omega)
        have hused_card_pos : 1 ≤ used.card := by
          refine Finset.card_pos.mpr ⟨bPred 1, Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩⟩
        rcases aPred_step (n' + 2) (by omega) with hsame | hinc
        · have hb_eq : bPred (n' + 3) = m := by
            unfold bPred
            rw [if_neg (by omega), show n' + 3 - 1 = n' + 2 by omega, if_pos hsame]
          have hnotmem : m ∉ used := fun hm_in => by have := hmem_iff.mp hm_in; omega
          rw [hb_eq, firstUnusedStep, if_neg hnotmem]
        · have hb_eq : bPred (n' + 3) = m + (n' + 5) := by
            unfold bPred
            have hne_a : aPred (n' + 3) ≠ m := by
              change aPred (n' + 2 + 1) ≠ aPred (n' + 2); rw [hinc]; omega
            rw [if_neg (by omega), show n' + 3 - 1 = n' + 2 by omega, if_neg hne_a]
            omega
          have hmem : m ∈ used := hmem_iff.mpr hinc
          have hnotmem : m + (n' + 5) ∉ used := by
            intro hm_in
            rcases Finset.mem_image.mp hm_in with ⟨i, hi, hbi⟩
            have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
            have hin : i ≤ n' + 2 := (Finset.mem_Icc.mp hi).2
            have hlt := bPred_lt_next (n' + 2) i (by omega) hi1 hin
            omega
          rw [hb_eq, firstUnusedStep, if_pos hmem]
          obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' hused_card_pos
          rw [hc, firstUnusedStep, show m + (n' + 1 + 2 + 2) = m + (n' + 5) by omega, if_neg hnotmem]
    rw [hnext]
    have hsum : S + bPred (n + 2) = (n + 2 + 2) * aPred (n + 2) + 2 := by
      unfold bPred
      rw [if_neg (by omega), show n + 2 - 1 = n + 1 by omega]
      rcases aPred_step (n + 1) (by omega) with h | h
      · rw [if_pos h, h]; dsimp only [S]; ring
      · have hne_a : aPred (n + 2) ≠ aPred (n + 1) := by
          change aPred (n + 1 + 1) ≠ aPred (n + 1); rw [h]; omega
        rw [if_neg hne_a, h]; dsimp only [S]; ring
    have himg : insert (bPred (n + 2)) used = (Finset.Icc 1 (n + 2)).image bPred := by
      have hIcc : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.image_insert]
    rw [hsum, himg]

private lemma sum_b_eq (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, b i = (az2State n).2.1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [b, az2State]
    | succ n =>
      have hIcc : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : n + 2 ∉ Finset.Icc 1 (n + 1) := by simp
      rw [hIcc, Finset.sum_insert hnot, ih (by omega), add_comm]
      rfl

open Classical in
private lemma main_proof :
    ∀ n : ℕ, 1 ≤ n →
      (a n : ℤ) =
        ⌊(n : ℝ) / phi + 1 / phi ^ 3⌋ -
          if ∃ j : ℕ, n + 2 = Nat.fib (2 * j + 1) then 1 else 0 := by
  intro n hn
  unfold a
  rw [sum_b_eq n hn, az2State_eq n hn]
  dsimp only
  have hdiv : ((n + 2) * aPred n + 2 - 2) / (n + 2) = aPred n := by
    rw [Nat.add_sub_cancel, Nat.mul_div_right _ (by omega)]
  rw [hdiv]
  unfold aPred
  have hnonneg : (0 : ℝ) ≤ (n : ℝ) / phi + 1 / phi ^ 3 := by
    rw [expr_eq n, div_eq_mul_inv, phi_inv]
    have : (3 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ n + 2 by omega)
    unfold phi; nlinarith [sqrt5_gt_two]
  have hfl_cast : (⌊(n : ℝ) / phi + 1 / phi ^ 3⌋₊ : ℤ) = ⌊(n : ℝ) / phi + 1 / phi ^ 3⌋ :=
    Int.natCast_floor_eq_floor hnonneg
  by_cases hodd : isFibOdd (n + 2)
  · have hge1 : 1 ≤ ⌊(n : ℝ) / phi + 1 / phi ^ 3⌋₊ := by
      rcases hodd with ⟨j, hj⟩
      have hj2 : 2 ≤ j := by
        by_contra hlt; interval_cases j <;> simp [Nat.fib] at hj <;> omega
      have hge5 : 5 ≤ n + 2 := by
        rw [hj]
        exact (by decide : 5 ≤ Nat.fib 5).trans (Nat.fib_mono (by omega))
      rw [← T0_le_iff n 1 hn]
      unfold T0
      have hfl : ⌊((1 + 1 : ℕ) : ℝ) * phi⌋₊ = 3 := by
        rw [Nat.floor_eq_iff (mul_nonneg (by positivity) (le_of_lt phi_pos))]
        unfold phi; push_cast
        constructor <;> linarith [sqrt5_gt_two, sqrt5_lt_three]
      omega
    rw [if_pos hodd, if_pos (show ∃ j : ℕ, n + 2 = Nat.fib (2 * j + 1) from hodd),
      Nat.cast_sub hge1, hfl_cast, Nat.cast_one]
  · rw [if_neg hodd, if_neg (show ¬ ∃ j : ℕ, n + 2 = Nat.fib (2 * j + 1) from hodd),
      Nat.sub_zero, hfl_cast, sub_zero]

end OMA.S_oeis_a367066.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a367066.main :=
  OMA.S_oeis_a367066.Proof.main_proof
