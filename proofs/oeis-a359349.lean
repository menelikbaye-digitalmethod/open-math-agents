import OMAStatements.S_oeis_a359349

/-!
# Proof of OEIS A359349 (Schoenfield 2-adic odd-product congruence)

For `k ≥ 2` and any `a` with `2^k ∣ a`, write `H a k := oddProd (a + 1) (a + 2^k - 1)`.
Pairing `a + 2^(k-1) - (2j + 1)` with `a + 2^(k-1) + (2j + 1)` for `j < 2^(k-2)` expresses
`H a k = ∏_{j < 2^(k-2)} b_j` with `b_j = (a + 2^(k-1))^2 - (2j + 1)^2` and
`H (a + 2^k) k = ∏_j (b_j + Δ)` where `Δ = 2 * 2^k * (a + 2^k)` satisfies `2^(2k+1) ∣ Δ`.
Expanding modulo `Δ^2` leaves the linear term `Δ * ∑_j ∏_{w ≠ j} b_w`; modulo `2^(k-2)`,
`b_j ≡ -(2j + 1)^2` and summing inverse odd squares over `(ZMod (2^(k-1)))ˣ` equals the sum of
odd squares, which is divisible by `2^(k-2)` via `3 * ∑_{j < N} (2j + 1)^2 = N * (4 N^2 - 1)`.
Hence `H (a + 2^k) k ≡ H a k (mod 2^(3k-1))`, so `H a (k + 1) ≡ (H a k)^2 (mod 2^(3k-1))`.
Lifting powers of 2 from `k = d` up to `e - 1` yields the congruence modulo `2^(2d + e - 3)`,
and `2d + e - 3 ≥ B`.
-/

namespace OMA.OeisA359349Proof

open OMA.S_oeis_a359349

private def H (a k : ℕ) : ℕ :=
  oddProd (a + 1) (a + 2 ^ k - 1)

private lemma odd_oddProd (lo hi : ℕ) : Odd (oddProd lo hi) := by
  unfold oddProd
  refine Finset.prod_induction id Odd (fun _ _ ha hb => ha.mul hb) odd_one ?_
  intro x hx
  exact (Finset.mem_filter.mp hx).2

private lemma odd_H (a k : ℕ) : Odd (H a k) :=
  odd_oddProd _ _

private lemma modEq_sq_of_odd {x y r : ℕ} (hx : Odd x) (hy : Odd y) (h : x ≡ y [MOD 2 ^ r]) :
    x ^ 2 ≡ y ^ 2 [MOD 2 ^ (r + 1)] := by
  rw [← Int.natCast_modEq_iff] at h ⊢
  rw [Int.modEq_iff_dvd] at h ⊢
  have hsum : (2 : ℤ) ∣ ((y : ℤ) + (x : ℤ)) := by
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    refine ⟨(a : ℤ) + (b : ℤ) + 1, ?_⟩
    push_cast
    ring
  have hmul : ((2 : ℤ) ^ r) * 2 ∣ ((y : ℤ) - (x : ℤ)) * ((y : ℤ) + (x : ℤ)) :=
    mul_dvd_mul h hsum
  have hring : ((y : ℤ) - (x : ℤ)) * ((y : ℤ) + (x : ℤ)) = (y : ℤ) ^ 2 - (x : ℤ) ^ 2 := by ring
  rw [hring] at hmul
  simpa [pow_succ, Nat.cast_pow, Nat.cast_ofNat] using hmul

private lemma modEq_pow_two_pow_of_odd {x y r : ℕ} (m : ℕ) (hx : Odd x) (hy : Odd y)
    (h : x ≡ y [MOD 2 ^ r]) :
    x ^ (2 ^ m) ≡ y ^ (2 ^ m) [MOD 2 ^ (r + m)] := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have hpow : ∀ z : ℕ, z ^ (2 ^ (m + 1)) = (z ^ (2 ^ m)) ^ 2 := fun z => by
      rw [pow_succ, pow_mul]
    rw [hpow x, hpow y, ← Nat.add_assoc]
    exact modEq_sq_of_odd (hx.pow) (hy.pow) ih

private lemma H_succ {a k : ℕ} (hk : 1 ≤ k) (ha : 2 ^ k ∣ a) :
    H a (k + 1) = H a k * H (a + 2 ^ k) k := by
  unfold H oddProd
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have h2k_even : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have ha_even : Even a := even_iff_two_dvd.mpr (dvd_trans (dvd_pow_self 2 (by omega)) ha)
  have hmid_even : Even (a + 2 ^ k) := ha_even.add h2k_even
  have hunion :
      (Finset.Icc (a + 1) (a + 2 ^ (k + 1) - 1)).filter Odd =
        (Finset.Icc (a + 1) (a + 2 ^ k - 1)).filter Odd ∪
          (Finset.Icc (a + 2 ^ k + 1) (a + 2 ^ k + 2 ^ k - 1)).filter Odd := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hodd⟩
      by_cases hx : x ≤ a + 2 ^ k - 1
      · exact Or.inl ⟨⟨hlo, hx⟩, hodd⟩
      · have hne : x ≠ a + 2 ^ k := by
          rintro rfl
          exact (Nat.not_odd_iff_even.mpr hmid_even) hodd
        exact Or.inr ⟨⟨by omega, by omega⟩, hodd⟩
    · rintro (⟨⟨hlo, hhi⟩, hodd⟩ | ⟨⟨hlo, hhi⟩, hodd⟩)
      · exact ⟨⟨hlo, by omega⟩, hodd⟩
      · exact ⟨⟨by omega, by omega⟩, hodd⟩
  have hdisj :
      Disjoint ((Finset.Icc (a + 1) (a + 2 ^ k - 1)).filter Odd)
        ((Finset.Icc (a + 2 ^ k + 1) (a + 2 ^ k + 2 ^ k - 1)).filter Odd) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
    omega
  rw [hunion, Finset.prod_union hdisj]

private lemma prod_add_linear_mod_sq {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (f : ι → R) (Δ : R) :
    ∃ q : R, ∏ j ∈ s, (f j + Δ) =
      (∏ j ∈ s, f j) + Δ * (∑ j ∈ s, ∏ w ∈ s.erase j, f w) + Δ ^ 2 * q := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    rcases ih with ⟨q, hq⟩
    let P : R := ∏ j ∈ s, f j
    let S : R := ∑ j ∈ s, ∏ w ∈ s.erase j, f w
    refine ⟨S + (f a + Δ) * q, ?_⟩
    rw [Finset.prod_insert ha, hq, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.erase_insert ha]
    have hsum :
        ∑ j ∈ s, ∏ w ∈ (insert a s).erase j, f w = f a * S := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ a := fun heq => ha (heq ▸ hj)
      rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha])]
    rw [hsum]
    change (f a + Δ) * (P + Δ * S + Δ ^ 2 * q) =
      f a * P + Δ * (P + f a * S) + Δ ^ 2 * (S + (f a + Δ) * q)
    ring

private lemma three_mul_sum_odd_sq (N : ℕ) :
    3 * ∑ j ∈ Finset.range N, ((2 * j + 1 : ℤ) ^ 2) = (N : ℤ) * (4 * (N : ℤ) ^ 2 - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma two_pow_dvd_sum_odd_sq (r : ℕ) :
    (2 ^ r : ℕ) ∣ ∑ j ∈ Finset.range (2 ^ r), (2 * j + 1) ^ 2 := by
  have hZ : ((2 ^ r : ℕ) : ℤ) ∣ 3 * ((∑ j ∈ Finset.range (2 ^ r), (2 * j + 1) ^ 2 : ℕ) : ℤ) := by
    have h := three_mul_sum_odd_sq (2 ^ r)
    push_cast at h ⊢
    exact ⟨4 * ((2 ^ r : ℕ) : ℤ) ^ 2 - 1, h⟩
  have hN : (2 ^ r : ℕ) ∣ 3 * ∑ j ∈ Finset.range (2 ^ r), (2 * j + 1) ^ 2 := by
    exact_mod_cast hZ
  have hcop : Nat.Coprime (2 ^ r) 3 := (by decide : Nat.Coprime 2 3).pow_left r
  exact hcop.dvd_of_dvd_mul_left hN

private lemma H_intCast_eq_prod_pairs {a k : ℕ} (hk : 2 ≤ k) (ha : 2 ^ k ∣ a) :
    (H a k : ℤ) =
      ∏ j ∈ Finset.range (2 ^ (k - 2)),
        ((a + 2 ^ (k - 1) : ℤ) ^ 2 - (2 * j + 1 : ℤ) ^ 2) := by
  unfold H oddProd
  let r := k - 2
  have hk_eq : k = r + 2 := by omega
  have hDhalf : 2 ^ (k - 1) = 2 * 2 ^ r := by
    rw [show k - 1 = r + 1 by omega, pow_succ']
  have hD : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, pow_succ']
  have ha_even : Even a := even_iff_two_dvd.mpr (dvd_trans (dvd_pow_self 2 (by omega)) ha)
  have hDh_even : Even (2 ^ (k - 1)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have hmid_even : Even (a + 2 ^ (k - 1)) := ha_even.add hDh_even
  let S := (Finset.Icc (a + 1) (a + 2 ^ k - 1)).filter Odd
  let S₁ := S.filter (· < a + 2 ^ (k - 1))
  let S₂ := S.filter (fun x => ¬ x < a + 2 ^ (k - 1))
  have hS_prod : ∏ x ∈ S, x = (∏ x ∈ S₁, x) * (∏ x ∈ S₂, x) := by
    exact (Finset.prod_filter_mul_prod_filter_not S (· < a + 2 ^ (k - 1)) id).symm
  have hS₁ : ∏ x ∈ S₁, x = ∏ j ∈ Finset.range (2 ^ r), (a + 2 ^ (k - 1) - (2 * j + 1)) := by
    symm
    refine Finset.prod_bij (fun j _ => a + 2 ^ (k - 1) - (2 * j + 1)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      have hlt : 2 * j + 1 < 2 ^ (k - 1) := by omega
      simp only [S₁, S, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      have hsub : (a + 2 ^ (k - 1) - (2 * j + 1)) + (2 * j + 1) = a + 2 ^ (k - 1) := by omega
      rcases hmid_even with ⟨t, ht⟩
      exact ⟨t - j - 1, by omega⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_range] at hj₁ hj₂
      omega
    · intro x hx
      simp only [S₁, S, Finset.mem_filter, Finset.mem_Icc] at hx
      rcases hx with ⟨⟨⟨hlo, _⟩, hodd⟩, hlt⟩
      have hdiff_odd : Odd (a + 2 ^ (k - 1) - x) := by
        rcases hmid_even with ⟨t, ht⟩
        rcases hodd with ⟨u, hu⟩
        exact ⟨t - u - 1, by omega⟩
      rcases hdiff_odd with ⟨j, hj⟩
      refine ⟨j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hS₂ : ∏ x ∈ S₂, x = ∏ j ∈ Finset.range (2 ^ r), (a + 2 ^ (k - 1) + (2 * j + 1)) := by
    symm
    refine Finset.prod_bij (fun j _ => a + 2 ^ (k - 1) + (2 * j + 1)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      simp only [S₂, S, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      exact hmid_even.add_odd ⟨j, rfl⟩
    · intro j₁ _ j₂ _ heq
      omega
    · intro x hx
      simp only [S₂, S, Finset.mem_filter, Finset.mem_Icc] at hx
      rcases hx with ⟨⟨⟨_, hhi⟩, hodd⟩, hge⟩
      have hne : x ≠ a + 2 ^ (k - 1) := by
        rintro rfl
        exact (Nat.not_odd_iff_even.mpr hmid_even) hodd
      have hdiff_odd : Odd (x - (a + 2 ^ (k - 1))) := by
        rcases hmid_even with ⟨t, ht⟩
        rcases hodd with ⟨u, hu⟩
        exact ⟨u - t, by omega⟩
      rcases hdiff_odd with ⟨j, hj⟩
      refine ⟨j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hNat :
      ∏ x ∈ S, x =
        ∏ j ∈ Finset.range (2 ^ r),
          ((a + 2 ^ (k - 1) - (2 * j + 1)) * (a + 2 ^ (k - 1) + (2 * j + 1))) := by
    rw [hS_prod, hS₁, hS₂, Finset.prod_mul_distrib]
  rw [show ∏ x ∈ (Finset.Icc (a + 1) (a + 2 ^ k - 1)).filter Odd, x = ∏ x ∈ S, x from rfl, hNat]
  push_cast
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hle : 2 * j + 1 ≤ a + 2 ^ (k - 1) := by
    dsimp only [r] at hDhalf
    omega
  rw [Nat.cast_sub hle]
  push_cast
  ring

private lemma sum_inv_odd_sq_eq_zero_zmod (r : ℕ) :
    ∀ (f : ℕ → ZMod (2 ^ r)),
      (∀ j ∈ Finset.range (2 ^ r), f j = -((2 * j + 1 : ZMod (2 ^ r)) ^ 2)) →
      ∑ j ∈ Finset.range (2 ^ r), ∏ w ∈ (Finset.range (2 ^ r)).erase j, f w = 0 := by
  intro f hf
  by_cases hr : r = 0
  · subst hr
    have h10 : (1 : ZMod (2 ^ 0)) = 0 := by decide
    simp [h10]
  · let M := 2 ^ (r + 1)
    let castR : ZMod M →+* ZMod (2 ^ r) := ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ r)) _
    have hcop : ∀ j : ℕ, Nat.Coprime (2 * j + 1) M := fun j =>
      ((Nat.coprime_two_left.mpr (by exact ⟨j, rfl⟩)).symm).pow_right (r + 1)
    let uM : ℕ → (ZMod M)ˣ := fun j => ZMod.unitOfCoprime (2 * j + 1) (hcop j)
    let uR : ℕ → (ZMod (2 ^ r))ˣ := fun j => Units.map castR.toMonoidHom (uM j)
    have huR_val : ∀ j, ((uR j : (ZMod (2 ^ r))ˣ) : ZMod (2 ^ r)) = (2 * j + 1 : ZMod (2 ^ r)) := by
      intro j
      change castR ((uM j : (ZMod M)ˣ) : ZMod M) = _
      rw [ZMod.coe_unitOfCoprime, map_natCast]
      push_cast
      rfl
    let P : ZMod (2 ^ r) := ∏ w ∈ Finset.range (2 ^ r), f w
    have hterm : ∀ j ∈ Finset.range (2 ^ r),
        ∏ w ∈ (Finset.range (2 ^ r)).erase j, f w =
          -P * ((((uR j)⁻¹ : (ZMod (2 ^ r))ˣ) : ZMod (2 ^ r)) ^ 2) := by
      intro j hj
      have hmul : (∏ w ∈ (Finset.range (2 ^ r)).erase j, f w) * f j = P :=
        Finset.prod_erase_mul (Finset.range (2 ^ r)) f hj
      have hfj : f j = -(((uR j : (ZMod (2 ^ r))ˣ) : ZMod (2 ^ r)) ^ 2) := by
        rw [hf j hj, huR_val]
      have hinv :
          (((uR j : (ZMod (2 ^ r))ˣ) : ZMod (2 ^ r)) ^ 2) *
            ((((uR j)⁻¹ : (ZMod (2 ^ r))ˣ) : ZMod (2 ^ r)) ^ 2) = 1 := by
        rw [← mul_pow]
        have h1 : ((uR j : (ZMod (2 ^ r))ˣ) : ZMod (2 ^ r)) *
            (((uR j)⁻¹ : (ZMod (2 ^ r))ˣ) : ZMod (2 ^ r)) = 1 := by
          exact_mod_cast Units.mul_inv (uR j)
        rw [h1, one_pow]
      calc
        ∏ w ∈ (Finset.range (2 ^ r)).erase j, f w
            = (∏ w ∈ (Finset.range (2 ^ r)).erase j, f w) *
                ((((uR j : (ZMod (2 ^ r))ˣ) : ZMod (2 ^ r)) ^ 2) *
                  ((((uR j)⁻¹ : (ZMod (2 ^ r))ˣ) : ZMod (2 ^ r)) ^ 2)) := by
              rw [hinv, mul_one]
        _ = -((∏ w ∈ (Finset.range (2 ^ r)).erase j, f w) * f j) *
              ((((uR j)⁻¹ : (ZMod (2 ^ r))ˣ) : ZMod (2 ^ r)) ^ 2) := by
              rw [hfj]
              ring
        _ = -P * ((((uR j)⁻¹ : (ZMod (2 ^ r))ˣ) : ZMod (2 ^ r)) ^ 2) := by
              rw [hmul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum_zero :
        ∑ j ∈ Finset.range (2 ^ r), ((((uR j)⁻¹ : (ZMod (2 ^ r))ˣ) : ZMod (2 ^ r)) ^ 2) = 0 := by
      have hcast_sum :
          ∑ j ∈ Finset.range (2 ^ r), ((((uR j)⁻¹ : (ZMod (2 ^ r))ˣ) : ZMod (2 ^ r)) ^ 2) =
            castR (∑ j ∈ Finset.range (2 ^ r), ((((uM j)⁻¹ : (ZMod M)ˣ) : ZMod M) ^ 2)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_pow]
        rfl
      rw [hcast_sum]
      have huM_inj : ∀ j₁ ∈ Finset.range (2 ^ r), ∀ j₂ ∈ Finset.range (2 ^ r),
          uM j₁ = uM j₂ → j₁ = j₂ := by
        intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_range] at hj₁ hj₂
        have hval : ((uM j₁ : (ZMod M)ˣ) : ZMod M) = ((uM j₂ : (ZMod M)ˣ) : ZMod M) :=
          congrArg Units.val heq
        rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime] at hval
        have hM2 : M = 2 * 2 ^ r := pow_succ' 2 r
        have hlt1 : 2 * j₁ + 1 < M := by omega
        have hlt2 : 2 * j₂ + 1 < M := by omega
        have h1 := congrArg ZMod.val hval
        rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at h1
        omega
      have huM_surj : ∀ u : (ZMod M)ˣ, u ∈ (Finset.univ : Finset (ZMod M)ˣ) →
          ∃ j, ∃ (_ : j ∈ Finset.range (2 ^ r)), uM j = u := by
        intro u _
        have hM_pos : 0 < M := Nat.two_pow_pos (r + 1)
        have : NeZero M := ⟨hM_pos.ne'⟩
        have hu_cop : Nat.Coprime (u : ZMod M).val M := by
          have hu_unit : IsUnit ((u : ZMod M).val : ZMod M) := by
            rw [ZMod.natCast_zmod_val]
            exact u.isUnit
          exact (ZMod.isUnit_iff_coprime _ _).mp hu_unit
        have hu_odd : Odd (u : ZMod M).val := by
          have h2 : Nat.Coprime (u : ZMod M).val 2 :=
            Nat.Coprime.coprime_dvd_right (dvd_pow_self 2 (Nat.succ_ne_zero r)) hu_cop
          exact Nat.coprime_two_right.mp h2
        rcases hu_odd with ⟨j, hj⟩
        have hj_lt : j < 2 ^ r := by
          have hlt : (u : ZMod M).val < M := ZMod.val_lt (u : ZMod M)
          have hM2 : M = 2 * 2 ^ r := pow_succ' 2 r
          omega
        refine ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
        apply Units.ext
        rw [ZMod.coe_unitOfCoprime, ← hj, ZMod.natCast_zmod_val]
      have hbij :
          ∑ j ∈ Finset.range (2 ^ r), ((((uM j)⁻¹ : (ZMod M)ˣ) : ZMod M) ^ 2) =
            ∑ u : (ZMod M)ˣ, ((((u⁻¹ : (ZMod M)ˣ) : ZMod M) ^ 2)) :=
        Finset.sum_bij (fun j _ => uM j) (fun _ _ => Finset.mem_univ _) huM_inj huM_surj
          (fun _ _ => rfl)
      rw [hbij]
      have hinv_eq :
          ∑ u : (ZMod M)ˣ, ((((u⁻¹ : (ZMod M)ˣ) : ZMod M) ^ 2)) =
            ∑ u : (ZMod M)ˣ, (((u : (ZMod M)ˣ) : ZMod M) ^ 2) :=
        Equiv.sum_comp (Equiv.inv (ZMod M)ˣ) (fun u : (ZMod M)ˣ => ((u : ZMod M) ^ 2))
      rw [hinv_eq]
      have hbij2 :
          ∑ u : (ZMod M)ˣ, (((u : (ZMod M)ˣ) : ZMod M) ^ 2) =
            ∑ j ∈ Finset.range (2 ^ r), ((2 * j + 1 : ZMod M) ^ 2) := by
        symm
        refine Finset.sum_bij (fun j _ => uM j) (fun _ _ => Finset.mem_univ _) huM_inj huM_surj ?_
        intro j _
        rw [ZMod.coe_unitOfCoprime]
        simp
      rw [hbij2]
      have hnat_sum :
          castR (∑ j ∈ Finset.range (2 ^ r), ((2 * j + 1 : ZMod M) ^ 2)) =
            ((∑ j ∈ Finset.range (2 ^ r), (2 * j + 1) ^ 2 : ℕ) : ZMod (2 ^ r)) := by
        rw [map_sum, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_pow, map_add, map_mul, map_one, map_ofNat, map_natCast]
        push_cast
        rfl
      rw [hnat_sum, ZMod.natCast_eq_zero_iff]
      exact two_pow_dvd_sum_odd_sq r
    rw [hsum_zero, mul_zero]

private lemma H_shift_modEq {a k : ℕ} (hk : 2 ≤ k) (ha : 2 ^ k ∣ a) :
    H (a + 2 ^ k) k ≡ H a k [MOD 2 ^ (3 * k - 1)] := by
  rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
  have ha' : 2 ^ k ∣ a + 2 ^ k := dvd_add ha (dvd_refl _)
  rw [H_intCast_eq_prod_pairs hk ha, H_intCast_eq_prod_pairs hk ha']
  let s := Finset.range (2 ^ (k - 2))
  let b : ℕ → ℤ := fun j => (a + 2 ^ (k - 1) : ℤ) ^ 2 - (2 * j + 1 : ℤ) ^ 2
  let Δ : ℤ := 2 * (2 ^ k : ℤ) * ((a + 2 ^ k : ℕ) : ℤ)
  have hshift : ∀ j : ℕ,
      ((a + 2 ^ k + 2 ^ (k - 1) : ℤ) ^ 2 - (2 * j + 1 : ℤ) ^ 2) = b j + Δ := by
    intro j
    have h2 : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ']
    dsimp [b, Δ]
    rw [h2]
    ring
  have hprod_eq :
      ∏ j ∈ s, (((a + 2 ^ k : ℕ) + 2 ^ (k - 1) : ℤ) ^ 2 - (2 * j + 1 : ℤ) ^ 2) =
        ∏ j ∈ s, (b j + Δ) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simpa [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hshift j
  rw [hprod_eq]
  rcases prod_add_linear_mod_sq s b Δ with ⟨q, hq⟩
  rw [hq]
  have hdiff :
      (∏ j ∈ s, b j) -
        ((∏ j ∈ s, b j) + Δ * (∑ j ∈ s, ∏ w ∈ s.erase j, b w) + Δ ^ 2 * q) =
        -(Δ * (∑ j ∈ s, ∏ w ∈ s.erase j, b w) + Δ ^ 2 * q) := by
    ring
  rw [hdiff]
  apply dvd_neg.mpr
  have hΔ_dvd : ((2 : ℤ) ^ (2 * k + 1)) ∣ Δ := by
    rcases ha' with ⟨m, hm⟩
    have hmZ : (a : ℤ) + (2 : ℤ) ^ k = (2 : ℤ) ^ k * (m : ℤ) := by exact_mod_cast hm
    refine ⟨(m : ℤ), ?_⟩
    dsimp [Δ]
    rw [hmZ]
    have : (2 : ℤ) ^ (2 * k + 1) = 2 * (2 : ℤ) ^ k * (2 : ℤ) ^ k := by
      rw [pow_succ', show 2 * k = k + k by omega, pow_add]
      ring
    rw [this]
    ring
  apply dvd_add
  · have hL_dvd : ((2 ^ (k - 2) : ℕ) : ℤ) ∣ ∑ j ∈ s, ∏ w ∈ s.erase j, b w := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hcast :
          ((∑ j ∈ s, ∏ w ∈ s.erase j, b w : ℤ) : ZMod (2 ^ (k - 2))) =
            ∑ j ∈ s, ∏ w ∈ s.erase j, (b w : ZMod (2 ^ (k - 2))) := by
        simp
      rw [hcast]
      refine sum_inv_odd_sq_eq_zero_zmod (k - 2) (fun w => (b w : ZMod (2 ^ (k - 2)))) ?_
      intro j _
      dsimp [b]
      have hdvd_mid : ((2 ^ (k - 2) : ℕ) : ℤ) ∣ ((a + 2 ^ (k - 1) : ℕ) : ℤ) := by
        have h1 : 2 ^ (k - 2) ∣ 2 ^ k := pow_dvd_pow 2 (by omega)
        have h2 : 2 ^ (k - 2) ∣ 2 ^ (k - 1) := pow_dvd_pow 2 (by omega)
        exact_mod_cast dvd_add (dvd_trans h1 ha) h2
      have hmid_zero : (((a + 2 ^ (k - 1) : ℕ) : ℤ) : ZMod (2 ^ (k - 2))) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_mid
      push_cast
      have hmid_zero' : ((a : ZMod (2 ^ (k - 2))) + 2 ^ (k - 1)) = 0 := by
        simpa using hmid_zero
      rw [hmid_zero']
      ring
    have hL_dvd' : ((2 : ℤ) ^ (k - 2)) ∣ ∑ j ∈ s, ∏ w ∈ s.erase j, b w := by
      simpa [Nat.cast_pow, Nat.cast_ofNat] using hL_dvd
    have hmul := mul_dvd_mul hΔ_dvd hL_dvd'
    have hexp : (2 * k + 1) + (k - 2) = 3 * k - 1 := by omega
    rw [← pow_add, hexp] at hmul
    simpa [Nat.cast_pow, Nat.cast_ofNat] using hmul
  · have hsq : ((2 : ℤ) ^ (4 * k + 2)) ∣ Δ ^ 2 := by
      have := pow_dvd_pow_of_dvd hΔ_dvd 2
      rw [← pow_mul] at this
      simpa [show (2 * k + 1) * 2 = 4 * k + 2 by omega] using this
    have hle : 3 * k - 1 ≤ 4 * k + 2 := by omega
    have hpow : ((2 : ℤ) ^ (3 * k - 1)) ∣ ((2 : ℤ) ^ (4 * k + 2)) := pow_dvd_pow 2 hle
    exact dvd_mul_of_dvd_left (dvd_trans (by simpa using hpow) hsq) q

end OMA.OeisA359349Proof

open OMA.S_oeis_a359349 OMA.OeisA359349Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a359349.main := by
  intro e B he heB hB3e
  let d := 2 + (B - e) / 2
  let M := 2 ^ (e - 1)
  have hd_ge : 2 ≤ d := by omega
  have hd_le : d ≤ e - 1 := by omega
  have hB_le : B ≤ 2 * d + e - 3 := by omega
  have hstep : ∀ k, d ≤ k → k ≤ e - 1 →
      H M k ^ (2 ^ (e - 1 - k)) ≡ H M d ^ (2 ^ (e - 1 - d)) [MOD 2 ^ B] := by
    intro k hdk
    induction k, hdk using Nat.le_induction with
    | base =>
      intro _
      exact Nat.ModEq.refl _
    | succ k hdk ih =>
      intro hk1
      have hkd : 2 ≤ k := by omega
      have hMk : 2 ^ k ∣ M := pow_dvd_pow 2 (by omega)
      have hshift : H (M + 2 ^ k) k ≡ H M k [MOD 2 ^ (3 * k - 1)] :=
        H_shift_modEq hkd hMk
      have hdoub : H M (k + 1) ≡ H M k ^ 2 [MOD 2 ^ (3 * k - 1)] := by
        rw [H_succ (by omega) hMk, sq]
        exact (Nat.ModEq.refl (H M k)).mul hshift
      have hlifted :=
        modEq_pow_two_pow_of_odd (e - 1 - (k + 1)) (odd_H M (k + 1)) ((odd_H M k).pow) hdoub
      have hpow_eq : (H M k ^ 2) ^ (2 ^ (e - 1 - (k + 1))) = H M k ^ (2 ^ (e - 1 - k)) := by
        rw [← pow_mul, ← pow_succ', show (e - 1 - (k + 1)) + 1 = e - 1 - k by omega]
      rw [hpow_eq] at hlifted
      have hexp : B ≤ (3 * k - 1) + (e - 1 - (k + 1)) := by omega
      have hmodB :
          H M (k + 1) ^ (2 ^ (e - 1 - (k + 1))) ≡ H M k ^ (2 ^ (e - 1 - k)) [MOD 2 ^ B] :=
        hlifted.of_dvd (pow_dvd_pow 2 hexp)
      exact hmodB.trans (ih (by omega))
  have hfinal := hstep (e - 1) hd_le (le_refl _)
  have hM2 : M + 2 ^ (e - 1) = 2 ^ e := by
    dsimp [M]
    rw [← two_mul, ← pow_succ', show (e - 1) + 1 = e by omega]
  simpa [H, M, d, hM2] using hfinal
