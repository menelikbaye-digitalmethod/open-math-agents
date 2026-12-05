import OMAStatements.S_oeis_a262242
import Mathlib

/-!
Reduction R1 for OEIS A262242 (Triangular numbers representable as 2^x + 2^y).

Following Szalay (2002) and Scott (2006/2023), the classification of all solutions to
`k * (k + 1) / 2 = 2 ^ x + 2 ^ y` splits cleanly into:
* `H1`: an elementary 2-adic reduction showing every solution `(x, y, k)` with `x ≤ y`
  is either `(1, 2, 3)`, `(1, 6, 11)`, in the infinite family `(x, 2*x + 1, 2^(x + 1))`,
  or satisfies `1 ≤ x`, `6 * x + 7 ≤ y`, and `(2 * k + 1)^2 = 2^(y + 3) + 2^(x + 3) + 1`.
* `H2`: the non-elementary Diophantine bound (Beukers 1981 / Bauer-Bennett 2002) ruling out
  odd exponents `a = 2 * m + 1 ≥ 6 * b - 8` in `2 ^ a + 2 ^ b + 1 = z ^ 2` for `b ≥ 4`.

This file proves the even-`a` elimination, the exact enumeration of `S` via `Nat.nth`,
Colin Barker's closed form for `n ≥ 6`, the linear recurrence for `n ≥ 8`, and the
rational generating function identity in `PowerSeries ℚ`.
-/

namespace OMA.R_oeis_a262242_R1

/-- Elementary 2-adic reduction of `k * (k + 1) = 2 ^ (x + 1) + 2 ^ (y + 1)` for `x ≤ y`. -/
def H1 : Prop :=
  ∀ x y k : ℕ, x ≤ y → k * (k + 1) = 2 ^ (x + 1) + 2 ^ (y + 1) →
    (x = 1 ∧ y = 2 ∧ k = 3) ∨
    (x = 1 ∧ y = 6 ∧ k = 11) ∨
    (y = 2 * x + 1 ∧ k = 2 ^ (x + 1)) ∨
    (1 ≤ x ∧ 6 * x + 7 ≤ y ∧ (2 * k + 1) ^ 2 = 2 ^ (y + 3) + 2 ^ (x + 3) + 1)

/-- Non-elementary hypergeometric/Baker Diophantine bound for odd `a = 2 * m + 1`. -/
def H2 : Prop :=
  ∀ m b z : ℕ, 4 ≤ b → 6 * b - 8 ≤ 2 * m + 1 → 2 ^ (2 * m + 1) + 2 ^ b + 1 ≠ z ^ 2

lemma two_mul_eq_of_mem_S {t k x y : ℕ}
    (hk : t = k * (k + 1) / 2) (hxy : t = 2 ^ x + 2 ^ y) :
    k * (k + 1) = 2 ^ (x + 1) + 2 ^ (y + 1) := by
  have heven : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
  have hmul : 2 * t = k * (k + 1) := by
    rw [hk]
    exact Nat.mul_div_cancel' heven
  calc
    k * (k + 1) = 2 * t := hmul.symm
    _ = 2 * (2 ^ x + 2 ^ y) := by rw [hxy]
    _ = 2 ^ (x + 1) + 2 ^ (y + 1) := by ring

lemma no_even_large_gap {m x k : ℕ} (hx : 1 ≤ x) (hgap : 6 * x + 7 ≤ 2 * m - 3)
    (hz : (2 * k + 1) ^ 2 = 2 ^ (2 * m) + 2 ^ (x + 3) + 1) : False := by
  have hm_ge : 3 * x + 5 ≤ m := by omega
  have hpow_lt : (2 ^ m) ^ 2 < (2 * k + 1) ^ 2 := by
    have hpow2 : 2 ^ (2 * m) = (2 ^ m) ^ 2 := by ring
    have hpos : 0 < 2 ^ (x + 3) + 1 := Nat.succ_pos _
    omega
  have hlt : 2 ^ m < 2 * k + 1 := by
    by_contra hle
    push Not at hle
    have : (2 * k + 1) ^ 2 ≤ (2 ^ m) ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  have hdiff_ge : 1 ≤ (2 * k + 1) - 2 ^ m := Nat.sub_pos_of_lt hlt
  have hprod : ((2 * k + 1) - 2 ^ m) * ((2 * k + 1) + 2 ^ m) = 2 ^ (x + 3) + 1 := by
    zify [hlt.le]
    zify at hz
    linear_combination hz
  have hsum_gt : 2 ^ (m + 1) < (2 * k + 1) + 2 ^ m := by
    have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega
  have hle_prod : (2 * k + 1) + 2 ^ m ≤ ((2 * k + 1) - 2 ^ m) * ((2 * k + 1) + 2 ^ m) :=
    Nat.le_mul_of_pos_left _ hdiff_ge
  have hm_exp : x + 4 ≤ m + 1 := by omega
  have hpow_le : 2 ^ (x + 4) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) hm_exp
  have hpow_gt : 2 ^ (x + 3) + 1 < 2 ^ (x + 4) := by
    have h1 : 2 ^ (x + 4) = 2 ^ (x + 3) + 2 ^ (x + 3) := by ring
    have h2 : 1 < 2 ^ (x + 3) := one_lt_pow₀ (by decide) (by omega)
    omega
  omega

lemma mem_S_iff_explicit (h1 : H1) (h2 : H2) (t : ℕ) :
    t ∈ OMA.S_oeis_a262242.S ↔
      t = 6 ∨ t = 66 ∨ ∃ x : ℕ, t = 2 ^ x + 2 ^ (2 * x + 1) := by
  constructor
  · rintro ⟨⟨k, hk⟩, ⟨x, y, hxy⟩⟩
    have heq := two_mul_eq_of_mem_S hk hxy
    have hcases : (∀ x' y' : ℕ, x' ≤ y' → k * (k + 1) = 2 ^ (x' + 1) + 2 ^ (y' + 1) →
        t = 2 ^ x' + 2 ^ y' →
        t = 6 ∨ t = 66 ∨ ∃ u : ℕ, t = 2 ^ u + 2 ^ (2 * u + 1)) := by
      intro x' y' hle heq' ht'
      rcases h1 x' y' k hle heq' with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨hx1, hgap, hz⟩
      · left; norm_num [ht']
      · right; left; norm_num [ht']
      · right; right; exact ⟨x', ht'⟩
      · exfalso
        rcases Nat.even_or_odd (y' + 3) with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hm2 : y' + 3 = 2 * m := by omega
          rw [hm2] at hz
          have hgap' : 6 * x' + 7 ≤ 2 * m - 3 := by omega
          exact no_even_large_gap hx1 hgap' hz
        · rw [hm] at hz
          have hb : 4 ≤ x' + 3 := by omega
          have hgap' : 6 * (x' + 3) - 8 ≤ 2 * m + 1 := by omega
          exact h2 m (x' + 3) (2 * k + 1) hb hgap' hz.symm
    rcases le_total x y with hle | hle
    · exact hcases x y hle heq hxy
    · exact hcases y x hle (by omega) (by omega)
  · rintro (rfl | rfl | ⟨x, rfl⟩)
    · exact ⟨⟨3, by norm_num⟩, ⟨1, 2, by norm_num⟩⟩
    · exact ⟨⟨11, by norm_num⟩, ⟨1, 6, by norm_num⟩⟩
    · refine ⟨⟨2 ^ (x + 1), ?_⟩, ⟨x, 2 * x + 1, rfl⟩⟩
      have heven : 2 ∣ 2 ^ (x + 1) * (2 ^ (x + 1) + 1) :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      have hmul : 2 * (2 ^ x + 2 ^ (2 * x + 1)) = 2 ^ (x + 1) * (2 ^ (x + 1) + 1) := by ring
      omega

lemma seq_strictMono :
    StrictMono (fun i : ℕ =>
      if i = 0 then 3
      else if i = 1 then 6
      else if i = 2 then 10
      else if i = 3 then 36
      else if i = 4 then 66
      else 2 ^ (i - 2) + 2 ^ (2 * i - 3)) := by
  intro i j hij
  have hstep : ∀ n : ℕ,
      (if n = 0 then 3 else if n = 1 then 6 else if n = 2 then 10
       else if n = 3 then 36 else if n = 4 then 66
       else 2 ^ (n - 2) + 2 ^ (2 * n - 3)) <
      (if n + 1 = 0 then 3 else if n + 1 = 1 then 6 else if n + 1 = 2 then 10
       else if n + 1 = 3 then 36 else if n + 1 = 4 then 66
       else 2 ^ (n + 1 - 2) + 2 ^ (2 * (n + 1) - 3)) := by
    intro n
    rcases n with _ | _ | _ | _ | _ | n
    · decide
    · decide
    · decide
    · decide
    · decide
    · simp only [↓reduceIte,
        show n + 5 ≠ 0 by omega, show n + 5 ≠ 1 by omega, show n + 5 ≠ 2 by omega,
        show n + 5 ≠ 3 by omega, show n + 5 ≠ 4 by omega,
        show n + 6 ≠ 0 by omega, show n + 6 ≠ 1 by omega, show n + 6 ≠ 2 by omega,
        show n + 6 ≠ 3 by omega, show n + 6 ≠ 4 by omega]
      change 2 ^ (n + 5 - 2) + 2 ^ (2 * (n + 5) - 3) < 2 ^ (n + 6 - 2) + 2 ^ (2 * (n + 6) - 3)
      have h1 : 2 ^ (n + 5 - 2) < 2 ^ (n + 6 - 2) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      have h2 : 2 ^ (2 * (n + 5) - 3) < 2 ^ (2 * (n + 6) - 3) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      omega
  exact strictMono_nat_of_lt_succ hstep hij

lemma nth_S_eq (h1 : H1) (h2 : H2) (i : ℕ) :
    Nat.nth (· ∈ OMA.S_oeis_a262242.S) i =
      (if i = 0 then 3
       else if i = 1 then 6
       else if i = 2 then 10
       else if i = 3 then 36
       else if i = 4 then 66
       else 2 ^ (i - 2) + 2 ^ (2 * i - 3)) := by
  let f : ℕ → ℕ := fun i =>
    if i = 0 then 3
    else if i = 1 then 6
    else if i = 2 then 10
    else if i = 3 then 36
    else if i = 4 then 66
    else 2 ^ (i - 2) + 2 ^ (2 * i - 3)
  have hmaps : ∀ n : ℕ, f n ∈ OMA.S_oeis_a262242.S := by
    intro n
    rw [mem_S_iff_explicit h1 h2]
    rcases n with _ | _ | _ | _ | _ | n
    · right; right; exact ⟨0, by norm_num [f]⟩
    · left; rfl
    · right; right; exact ⟨1, by norm_num [f]⟩
    · right; right; exact ⟨2, by norm_num [f]⟩
    · right; left; rfl
    · right; right; refine ⟨n + 3, ?_⟩
      change 2 ^ (n + 5 - 2) + 2 ^ (2 * (n + 5) - 3) = 2 ^ (n + 3) + 2 ^ (2 * (n + 3) + 1)
      rw [show n + 5 - 2 = n + 3 by omega, show 2 * (n + 5) - 3 = 2 * (n + 3) + 1 by omega]
  have hsurj : ∀ t ∈ OMA.S_oeis_a262242.S, ∃ n : ℕ, f n = t := by
    intro t ht
    rw [mem_S_iff_explicit h1 h2] at ht
    rcases ht with rfl | rfl | ⟨x, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨4, rfl⟩
    · rcases x with _ | _ | _ | x
      · exact ⟨0, by norm_num [f]⟩
      · exact ⟨2, by norm_num [f]⟩
      · exact ⟨3, by norm_num [f]⟩
      · refine ⟨x + 5, ?_⟩
        change (if x + 5 = 0 then 3 else if x + 5 = 1 then 6 else if x + 5 = 2 then 10
          else if x + 5 = 3 then 36 else if x + 5 = 4 then 66
          else 2 ^ (x + 5 - 2) + 2 ^ (2 * (x + 5) - 3)) = 2 ^ (x + 3) + 2 ^ (2 * (x + 3) + 1)
        simp only [show x + 5 ≠ 0 by omega, show x + 5 ≠ 1 by omega, show x + 5 ≠ 2 by omega,
          show x + 5 ≠ 3 by omega, show x + 5 ≠ 4 by omega, ↓reduceIte]
        rw [show x + 5 - 2 = x + 3 by omega, show 2 * (x + 5) - 3 = 2 * (x + 3) + 1 by omega]
  have hinf : (Set.ofPred (· ∈ OMA.S_oeis_a262242.S)).Infinite := by
    refine Set.infinite_of_injective_forall_mem seq_strictMono.injective hmaps
  have heqOn := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn f
    (fun t ht => by
      rcases hsurj t ht with ⟨n, hn⟩
      exact ⟨n, fun hf => False.elim (hinf hf), hn⟩)
    (fun n _ => hmaps n)
    (fun x _ y _ hxy => seq_strictMono hxy)
  exact (heqOn (fun hf => False.elim (hinf hf))).symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262242.main := by
  intro h1 h2
  have ha : ∀ n : ℕ, 1 ≤ n →
      OMA.S_oeis_a262242.a n =
        (if n = 1 then 3
         else if n = 2 then 6
         else if n = 3 then 10
         else if n = 4 then 36
         else if n = 5 then 66
         else 2 ^ (n - 5) * (2 ^ n + 4)) := by
    intro n hn
    change Nat.nth (· ∈ OMA.S_oeis_a262242.S) (n - 1) = _
    rw [nth_S_eq h1 h2 (n - 1)]
    rcases n with _ | _ | _ | _ | _ | _ | n
    · omega
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp only [show n + 6 ≠ 1 by omega, show n + 6 ≠ 2 by omega, show n + 6 ≠ 3 by omega,
        show n + 6 ≠ 4 by omega, show n + 6 ≠ 5 by omega,
        show n + 6 - 1 ≠ 0 by omega, show n + 6 - 1 ≠ 1 by omega, show n + 6 - 1 ≠ 2 by omega,
        show n + 6 - 1 ≠ 3 by omega, show n + 6 - 1 ≠ 4 by omega, ↓reduceIte]
      have hsub1 : n + 6 - 1 - 2 = n + 3 := by omega
      have hsub2 : 2 * (n + 6 - 1) - 3 = 2 * n + 7 := by omega
      have hsub3 : n + 6 - 5 = n + 1 := by omega
      rw [hsub1, hsub2, hsub3]
      calc
        2 ^ (n + 3) + 2 ^ (2 * n + 7) = 2 ^ (n + 1) * 2 ^ 2 + 2 ^ (n + 1) * 2 ^ (n + 6) := by
          rw [← pow_add, ← pow_add]
          ring_nf
        _ = 2 ^ (n + 1) * (2 ^ (n + 6) + 4) := by ring
  have hclosed : ∀ n : ℕ, 6 ≤ n → OMA.S_oeis_a262242.a n = 2 ^ (n - 5) * (2 ^ n + 4) := by
    intro n hn
    rw [ha n (by omega)]
    simp only [show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
      show n ≠ 4 by omega, show n ≠ 5 by omega, ↓reduceIte]
  have hrec : ∀ n : ℕ, 8 ≤ n →
      (OMA.S_oeis_a262242.a n : ℤ) =
        6 * OMA.S_oeis_a262242.a (n - 1) - 8 * OMA.S_oeis_a262242.a (n - 2) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [hclosed (8 + m) (by omega), hclosed (8 + m - 1) (by omega), hclosed (8 + m - 2) (by omega)]
    rw [show 8 + m - 5 = (m + 1) + 2 by omega,
        show 8 + m - 1 - 5 = (m + 1) + 1 by omega, show 8 + m - 1 = (m + 6) + 1 by omega,
        show 8 + m - 2 - 5 = m + 1 by omega, show 8 + m - 2 = m + 6 by omega,
        show 8 + m = (m + 6) + 2 by omega]
    push_cast
    ring
  refine ⟨hclosed, hrec, ?_⟩
  ext k
  have hcoeff_prod : ∀ (F : PowerSeries ℚ),
      PowerSeries.coeff k (F * ((2 * PowerSeries.X - 1) * (4 * PowerSeries.X - 1))) =
        PowerSeries.coeff k F -
          (if k = 0 then 0 else 6 * PowerSeries.coeff (k - 1) F) +
          (if k < 2 then 0 else 8 * PowerSeries.coeff (k - 2) F) := by
    intro F
    have hpoly : (2 * PowerSeries.X - 1) * (4 * PowerSeries.X - 1) =
        (8 : PowerSeries ℚ) * PowerSeries.X ^ 2 - (6 : PowerSeries ℚ) * PowerSeries.X + 1 := by
      ring
    rw [hpoly, mul_add, mul_sub, mul_one, map_add, map_sub]
    have hX1 : PowerSeries.coeff k (F * (6 * PowerSeries.X)) =
        if k = 0 then 0 else 6 * PowerSeries.coeff (k - 1) F := by
      have : F * (6 * PowerSeries.X) = (6 : ℚ) • (F * PowerSeries.X) := by
        rw [Algebra.smul_def, map_ofNat]
        ring
      rw [this, map_smul, smul_eq_mul]
      rcases k with _ | k
      · simp
      · simp
    have hX2 : PowerSeries.coeff k (F * (8 * PowerSeries.X ^ 2)) =
        if k < 2 then 0 else 8 * PowerSeries.coeff (k - 2) F := by
      have : F * (8 * PowerSeries.X ^ 2) = (8 : ℚ) • ((F * PowerSeries.X) * PowerSeries.X) := by
        rw [Algebra.smul_def, map_ofNat]
        ring
      rw [this, map_smul, smul_eq_mul]
      rcases k with _ | _ | k
      · simp
      · simp
      · simp
    rw [hX1, hX2]
    ring
  rw [hcoeff_prod]
  have hrhs : PowerSeries.coeff k
      ((PowerSeries.X : PowerSeries ℚ) * (240 * PowerSeries.X ^ 6 + 28 * PowerSeries.X ^ 5 -
        70 * PowerSeries.X ^ 4 + 24 * PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ 2 -
        12 * PowerSeries.X + 3)) =
      if k = 1 then 3 else if k = 2 then -12 else if k = 3 then -2
      else if k = 4 then 24 else if k = 5 then -70 else if k = 6 then 28
      else if k = 7 then 240 else 0 := by
    have hexp : (PowerSeries.X : PowerSeries ℚ) * (240 * PowerSeries.X ^ 6 + 28 * PowerSeries.X ^ 5 -
        70 * PowerSeries.X ^ 4 + 24 * PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ 2 -
        12 * PowerSeries.X + 3) =
        (240 : ℚ) • PowerSeries.X ^ 7 + (28 : ℚ) • PowerSeries.X ^ 6 -
          (70 : ℚ) • PowerSeries.X ^ 5 + (24 : ℚ) • PowerSeries.X ^ 4 -
          (2 : ℚ) • PowerSeries.X ^ 3 - (12 : ℚ) • PowerSeries.X ^ 2 +
          (3 : ℚ) • PowerSeries.X ^ 1 := by
      simp only [Algebra.smul_def, map_ofNat]
      ring
    rw [hexp]
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;>
      simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_X]
  rw [hrhs]
  have hval1 : OMA.S_oeis_a262242.a 1 = 3 := by rw [ha 1 (by omega)]; rfl
  have hval2 : OMA.S_oeis_a262242.a 2 = 6 := by rw [ha 2 (by omega)]; rfl
  have hval3 : OMA.S_oeis_a262242.a 3 = 10 := by rw [ha 3 (by omega)]; rfl
  have hval4 : OMA.S_oeis_a262242.a 4 = 36 := by rw [ha 4 (by omega)]; rfl
  have hval5 : OMA.S_oeis_a262242.a 5 = 66 := by rw [ha 5 (by omega)]; rfl
  have hval6 : OMA.S_oeis_a262242.a 6 = 136 := by rw [hclosed 6 (by omega)]; norm_num
  have hval7 : OMA.S_oeis_a262242.a 7 = 528 := by rw [hclosed 7 (by omega)]; norm_num
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  · simp [PowerSeries.coeff_mk]
  · simp [PowerSeries.coeff_mk, hval1]
  · simp [PowerSeries.coeff_mk, hval1, hval2]; norm_num
  · simp [PowerSeries.coeff_mk, hval1, hval2, hval3]; norm_num
  · simp [PowerSeries.coeff_mk, hval2, hval3, hval4]; norm_num
  · simp [PowerSeries.coeff_mk, hval3, hval4, hval5]; norm_num
  · simp [PowerSeries.coeff_mk, hval4, hval5, hval6]; norm_num
  · simp [PowerSeries.coeff_mk, hval5, hval6, hval7]; norm_num
  · have hre := hrec (k + 8) (by omega)
    have hq : (OMA.S_oeis_a262242.a (k + 8) : ℚ) -
        6 * (OMA.S_oeis_a262242.a (k + 7) : ℚ) +
        8 * (OMA.S_oeis_a262242.a (k + 6) : ℚ) = 0 := by
      have hre_q : ((OMA.S_oeis_a262242.a (k + 8) : ℤ) : ℚ) =
          ((6 * OMA.S_oeis_a262242.a (k + 8 - 1) -
            8 * OMA.S_oeis_a262242.a (k + 8 - 2) : ℤ) : ℚ) := by
        exact_mod_cast hre
      push_cast at hre_q
      linarith
    simp [PowerSeries.coeff_mk]
    exact hq

end OMA.R_oeis_a262242_R1
