import OMAStatements.S_oeis_a365892

/-!
Proof of OEIS A365892: characterization of admissible m as |1 - r| + 2 * r ^ 2 for r != 1,
strict monotonicity of the ordered enumeration, and agreement with Nat.nth.
-/

namespace OMA.P_oeis_a365892

open OMA.S_oeis_a365892

private lemma admissible_iff (m : ℕ) :
    Admissible m ↔ ∃ r : ℤ, r ≠ 1 ∧ |1 - r| + 2 * r ^ 2 = (m : ℤ) := by
  constructor
  · rintro ⟨u, v, w, hu, hgcd, hm, x₁, x₂, hpoly, hsumprod, z, hz⟩
    have h0 : (w : ℝ) = (u : ℝ) * x₁ * x₂ := by
      simpa using hpoly 0
    have h1 : (u : ℝ) + (v : ℝ) + (w : ℝ) =
        (u : ℝ) - (u : ℝ) * (x₁ + x₂) + (u : ℝ) * x₁ * x₂ := by
      have := hpoly 1
      linarith
    have hm1 : (u : ℝ) - (v : ℝ) + (w : ℝ) =
        (u : ℝ) + (u : ℝ) * (x₁ + x₂) + (u : ℝ) * x₁ * x₂ := by
      have := hpoly (-1)
      linarith
    have hvwR : (w : ℝ) = (-v : ℤ) := by
      push_cast
      have hvR : (v : ℝ) = -(u : ℝ) * (x₁ + x₂) := by linarith
      have hwR : (w : ℝ) = (u : ℝ) * (x₁ + x₂) := by
        rw [h0, mul_assoc, ← hsumprod]
      linarith
    have hw : w = -v := Int.cast_injective hvwR
    have hpolyz : (u : ℝ) * (z : ℝ) ^ 2 + (v : ℝ) * (z : ℝ) + (w : ℝ) = 0 := by
      have h := hpoly (z : ℝ)
      rcases hz with rfl | rfl <;> simpa using h
    have hpolyzZ : u * z ^ 2 + v * z + w = 0 := by
      exact_mod_cast hpolyz
    have hquad : u * z ^ 2 = v * (1 - z) := by
      rw [hw] at hpolyzZ
      linarith
    have hz1 : z ≠ 1 := by
      intro h
      subst h
      simp at hquad
      exact hu hquad
    have huv : Int.gcd u v = 1 := by
      have h : Nat.gcd (Int.gcd u v) w.natAbs = 1 := hgcd
      rw [hw, Int.natAbs_neg] at h
      unfold Int.gcd at h ⊢
      rwa [Nat.gcd_eq_left (Nat.gcd_dvd_right u.natAbs v.natAbs)] at h
    have hcop_uv : IsCoprime u v := by
      refine ⟨Int.gcdA u v, Int.gcdB u v, ?_⟩
      have h := Int.gcd_eq_gcd_ab u v
      rw [huv] at h
      norm_num at h
      linarith
    have hcop_z : IsCoprime (1 - z) (z ^ 2) := ⟨1 + z, 1, by ring⟩
    have hu_dvd : u ∣ 1 - z := hcop_uv.dvd_of_dvd_mul_left ⟨z ^ 2, hquad.symm⟩
    have hz_dvd : 1 - z ∣ u := hcop_z.dvd_of_dvd_mul_right ⟨v, by linarith⟩
    rcases hu_dvd with ⟨a, ha⟩
    rcases hz_dvd with ⟨b, hb⟩
    have hab : a * b = 1 := by
      have h : u * (a * b) = u * 1 := by
        calc u * (a * b) = (u * a) * b := by ring
          _ = (1 - z) * b := by rw [ha]
          _ = u := hb.symm
          _ = u * 1 := (mul_one u).symm
      exact mul_left_cancel₀ hu h
    have hv_eq : v = z ^ 2 * b := by
      have h : u * z ^ 2 = u * (v * a) := by
        calc u * z ^ 2 = v * (1 - z) := hquad
          _ = v * (u * a) := by rw [ha]
          _ = u * (v * a) := by ring
      have hz2 : z ^ 2 = v * a := mul_left_cancel₀ hu h
      calc v = v * 1 := (mul_one v).symm
        _ = v * (a * b) := by rw [hab]
        _ = (v * a) * b := by ring
        _ = z ^ 2 * b := by rw [hz2]
    have hb_abs : |b| = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
    have hu_abs : |u| = |1 - z| := by
      rw [hb, abs_mul, hb_abs, mul_one]
    have hv_abs : |v| = z ^ 2 := by
      rw [hv_eq, abs_mul, hb_abs, mul_one, abs_of_nonneg (sq_nonneg z)]
    have hw_abs : |w| = z ^ 2 := by
      rw [hw, abs_neg, hv_abs]
    refine ⟨z, hz1, ?_⟩
    linarith [hm, hu_abs, hv_abs, hw_abs]
  · rintro ⟨r, hr, hm⟩
    refine ⟨1 - r, r ^ 2, -(r ^ 2), sub_ne_zero.mpr hr.symm, ?_, ?_,
        (r : ℝ), (r : ℝ) / ((r : ℝ) - 1), ?_, ?_, r, Or.inl rfl⟩
    · have hgcd1 : Int.gcd (1 - r) (r ^ 2) = 1 := by
        apply Nat.dvd_one.mp
        rw [← Int.natCast_dvd_natCast]
        have h1 : ((Int.gcd (1 - r) (r ^ 2) : ℕ) : ℤ) ∣ 1 - r := Int.gcd_dvd_left _ _
        have h2 : ((Int.gcd (1 - r) (r ^ 2) : ℕ) : ℤ) ∣ r ^ 2 := Int.gcd_dvd_right _ _
        simpa [show (1 - r) * (1 + r) + r ^ 2 = 1 by ring] using
          dvd_add (dvd_mul_of_dvd_left h1 (1 + r)) h2
      have hgcd2 : Nat.gcd (Int.gcd (1 - r) (r ^ 2)) (-(r ^ 2)).natAbs = 1 := by
        rw [hgcd1, Nat.gcd_one_left]
      exact hgcd2
    · rw [abs_neg, abs_of_nonneg (sq_nonneg r)]
      linarith
    · intro t
      have hrR : (r : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr)
      push_cast
      field_simp [hrR]
      ring
    · have hrR : (r : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr)
      field_simp [hrR]
      ring

private def rSeq : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    if n % 2 = 0 then -((n / 2 : ℕ) : ℤ) - 1
    else ((n / 2 : ℕ) : ℤ) + 2

private lemma rSeq_ne_one (n : ℕ) : rSeq n ≠ 1 := by
  cases n with
  | zero => decide
  | succ n =>
    simp only [rSeq]
    split_ifs <;> omega

private lemma rSeq_surj {r : ℤ} (hr : r ≠ 1) : ∃ n : ℕ, rSeq n = r := by
  by_cases h0 : r = 0
  · exact ⟨0, by simp [rSeq, h0]⟩
  · by_cases hpos : 2 ≤ r
    · refine ⟨2 * (r - 2).toNat + 2, ?_⟩
      simp only [rSeq]
      have hmod : (2 * (r - 2).toNat + 1) % 2 ≠ 0 := by omega
      rw [if_neg hmod]
      have hdiv : (2 * (r - 2).toNat + 1) / 2 = (r - 2).toNat := by omega
      rw [hdiv]
      omega
    · refine ⟨2 * (-r - 1).toNat + 1, ?_⟩
      simp only [rSeq]
      have hmod : (2 * (-r - 1).toNat) % 2 = 0 := by omega
      rw [if_pos hmod]
      have hdiv : (2 * (-r - 1).toNat) / 2 = (-r - 1).toNat := by omega
      rw [hdiv]
      omega

private def f (n : ℕ) : ℕ :=
  (1 - rSeq n).natAbs + 2 * (rSeq n).natAbs ^ 2

private lemma f_cast (n : ℕ) :
    (f n : ℤ) = |1 - rSeq n| + 2 * (rSeq n) ^ 2 := by
  simp only [f, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
    Int.natCast_natAbs, sq_abs]

private lemma f_zero : f 0 = 1 := by
  decide

private lemma f_odd (k : ℕ) : f (2 * k + 1) = 2 * k ^ 2 + 5 * k + 4 := by
  have hZ : (f (2 * k + 1) : ℤ) = (2 * k ^ 2 + 5 * k + 4 : ℕ) := by
    rw [f_cast]
    simp only [rSeq]
    have hmod : (2 * k) % 2 = 0 := by omega
    rw [if_pos hmod]
    have hdiv : (2 * k) / 2 = k := by omega
    rw [hdiv]
    have hnonneg : 0 ≤ 1 - (-((k : ℤ)) - 1) := by omega
    rw [abs_of_nonneg hnonneg]
    push_cast
    ring
  exact Int.ofNat.inj hZ

private lemma f_even_succ (k : ℕ) : f (2 * k + 2) = 2 * k ^ 2 + 9 * k + 9 := by
  have hZ : (f (2 * k + 2) : ℤ) = (2 * k ^ 2 + 9 * k + 9 : ℕ) := by
    rw [f_cast]
    simp only [rSeq]
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [if_neg hmod]
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    have hnonpos : 1 - ((k : ℤ) + 2) ≤ 0 := by omega
    rw [abs_of_nonpos hnonpos]
    push_cast
    ring
  exact Int.ofNat.inj hZ

private lemma f_strictMono : StrictMono f := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  cases n with
  | zero =>
    rw [show (0 + 1 : ℕ) = 2 * 0 + 1 by rfl, f_zero, f_odd]
    omega
  | succ m =>
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k + 1 = 2 * k + 1 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by omega,
        f_odd, f_even_succ]
      omega
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega,
        show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega, f_even_succ, f_odd]
      nlinarith

private lemma admissible_iff_range (m : ℕ) : Admissible m ↔ ∃ n : ℕ, f n = m := by
  rw [admissible_iff]
  constructor
  · rintro ⟨r, hr, hm⟩
    rcases rSeq_surj hr with ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    exact_mod_cast (by rw [f_cast, hm] : (f n : ℤ) = (m : ℤ))
  · rintro ⟨n, rfl⟩
    exact ⟨rSeq n, rSeq_ne_one n, (f_cast n).symm⟩

private lemma nth_admissible_eq (n : ℕ) : Nat.nth Admissible n = f n := by
  have hinf : (Set.ofPred Admissible).Infinite := by
    have hset : Set.ofPred Admissible = Set.range f := by
      ext m
      exact admissible_iff_range m
    rw [hset]
    exact Set.infinite_range_of_injective f_strictMono.injective
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h1 := Nat.isLeast_nth_of_infinite hinf n
    have h2 : IsLeast {x | Admissible x ∧ ∀ k < n, Nat.nth Admissible k < x} (f n) := by
      refine ⟨⟨(admissible_iff_range (f n)).mpr ⟨n, rfl⟩, fun k hk => ?_⟩, ?_⟩
      · rw [ih k hk]
        exact f_strictMono hk
      · rintro x ⟨hx, hlt⟩
        rcases (admissible_iff_range x).mp hx with ⟨i, rfl⟩
        have hle : n ≤ i := by
          by_contra hlt_i
          have hi : i < n := Nat.not_le.mp hlt_i
          have hcontra := hlt i hi
          rw [ih i hi] at hcontra
          exact lt_irrefl _ hcontra
        exact f_strictMono.monotone hle
    exact h1.unique h2

theorem proof_main : a 1 = 1 ∧
    ∀ n : ℕ, 2 ≤ n → (a n : ℤ) = (((n : ℤ) + 1) ^ 2 - (-1) ^ n * ((n : ℤ) - 1)) / 2 := by
  constructor
  · change Nat.nth Admissible (1 - 1) = 1
    rw [Nat.sub_self, nth_admissible_eq, f_zero]
  · intro n hn
    change (Nat.nth Admissible (n - 1) : ℤ) = _
    rw [nth_admissible_eq]
    rcases Nat.even_or_odd (n - 2) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hn_eq : n = 2 * k + 2 := by omega
      subst hn_eq
      rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, f_odd]
      have hpow : (-1 : ℤ) ^ (2 * k + 2) = 1 := by
        rw [pow_add, pow_mul]
        norm_num
      rw [hpow]
      push_cast
      have hnum : ((2 * (k : ℤ) + 2 + 1) ^ 2 - 1 * (2 * (k : ℤ) + 2 - 1)) =
          2 * (2 * (k : ℤ) ^ 2 + 5 * (k : ℤ) + 4) := by ring
      rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num)]
    · have hn_eq : n = 2 * k + 3 := by omega
      subst hn_eq
      rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega, f_even_succ]
      have hpow : (-1 : ℤ) ^ (2 * k + 3) = -1 := by
        rw [pow_add, pow_mul]
        norm_num
      rw [hpow]
      push_cast
      have hnum : ((2 * (k : ℤ) + 3 + 1) ^ 2 - (-1) * (2 * (k : ℤ) + 3 - 1)) =
          2 * (2 * (k : ℤ) ^ 2 + 9 * (k : ℤ) + 9) := by ring
      rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num)]

end OMA.P_oeis_a365892

theorem OMA.solution : type_of% @OMA.S_oeis_a365892.main :=
  OMA.P_oeis_a365892.proof_main
